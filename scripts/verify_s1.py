#!/usr/bin/env python3
"""Validate and rerun the revised Grade 4 feasibility and realism gate."""

from collections import Counter
from contextlib import redirect_stdout
from dataclasses import replace
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import partial
from hashlib import sha256
from math import gcd, lcm
import json
from multiprocessing import get_context
from pathlib import Path
import platform
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

import ortools

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from mastery_dag import (
    Budgets, DEFAULT_PARAMS, ObjectiveWeights, ScopeDictionary, ScopedDAG, UnifiedEffort,
    observe, solve_unified_mip, synthesize_scopes, validate_unified_dag,
)
from mastery_dag.effort import Accounting
from mastery_dag.optimize import _indices
from mastery_dag.progressive import _culmination_ids, root_transfer_keys
from mastery_dag.solver_mip import _attainable
from verify_m4a import action_occurrences
from verify_m4a_transfer import add_columns, subtract_columns
from mastery_dag.probes import grade4_full

SEARCH_LIMIT = 0.8
EXTENDED_LIMIT = 8.0
RESULTS = Path("/tmp/s1_grade4_results.json")
BOUNDS_SHA256 = "2fa3a852a41ee7fd8086a6fcbbdd1268098217520d644519c0720389b003e484"
TARGET_BOUNDS = {
    "Add": "20",
    "Add (paper)": "31",
    "Add decimals": "36",
    "Add like-denominator fractions": "8",
    "Add mixed numbers": "26",
    "Adjacent angle sum": "21",
    "Angle type": "6",
    "Borrow across places": "6",
    "Compare decimals": "43/2",
    "Compare fractions": "37/2",
    "Compare numerals": "13/2",
    "Compatible-number quotient estimate": "28",
    "Consecutive positive-index multiples": "27",
    "Convert to a single fraction": "18",
    "Convert to mixed notation": "14",
    "Convert to smaller units": "47",
    "Decimal notation to fraction": "7",
    "Decimal notation to mixed number": "6",
    "Degrees in a fraction of a turn": "40",
    "Difference estimate": "30",
    "Digit value": "6",
    "Dividend from divisor, quotient and remainder": "27",
    "Equivalent fraction at stated scale": "13",
    "Expanded notation (paper)": "19",
    "Factor and multiple test": "14",
    "Fraction times whole number": "9",
    "Fraction to decimal notation": "6",
    "Generate a pattern": "24",
    "Greatest common factor": "54",
    "Identify a unit's quantity": "6",
    "Least common denominator": "33",
    "Least common multiple": "46",
    "Missing angle measure": "21",
    "Mixed number to decimal notation": "6",
    "Multiplicative comparison factor": "18",
    "Positive factors": "41",
    "Primality": "25",
    "Product estimate (paper)": "66",
    "Product nested in sum": "23",
    "Product with a quotient operand": "19",
    "Quadrilateral by parallel pairs, right angles and equal sides": "6",
    "Quotient and remainder (paper)": "47/2",
    "Quotient of a product": "31",
    "Recognize a constant difference or ratio": "31",
    "Recognize a fraction at or above one": "6",
    "Rectangle area": "30",
    "Rectangle perimeter": "23",
    "Remainder from a stated quotient": "27",
    "Rescale decimal fraction to hundredths": "6",
    "Round to decimal place": "21",
    "Side from rectangle area (paper)": "70",
    "Side from rectangle perimeter": "29",
    "Simplest-form fraction": "46",
    "Simplified fraction times whole number": "99/2",
    "Split a numerator into two parts": "20",
    "Subtract": "24",
    "Subtract (paper)": "39",
    "Subtract like-denominator fractions": "19",
    "Subtract mixed numbers": "41/2",
    "Sum estimate": "32",
    "Sum written terms (paper)": "71",
    "Three-term sum (paper)": "35",
    "Trailing-zero decomposition": "6",
    "Triangle by angle measures": "29",
    "Triangle by side lengths": "14",
    "Whole-number product (paper)": "36"
}
BALANCED = (1, 1, 1, 1)
SETTINGS = {"L": (1, 20, 0), "N": (0, 20, 0), "O": (0, 20, 16)}
REGIMES = {
    "full_only_82": (False, 82, BALANCED, False),
    "auto_82": (True, 82, BALANCED, False),
    "auto_379_4": (True, F(379, 4), BALANCED, False),
    "full_only_95": (False, 95, BALANCED, False),
    "auto_95": (True, 95, BALANCED, True),
    "full_only_105": (False, 105, BALANCED, False),
    "auto_105": (True, 105, BALANCED, True),
    "full_only_110": (False, 110, BALANCED, True),
    "auto_110": (True, 110, BALANCED, True),
    "full_only_120": (False, 120, BALANCED, True),
    "auto_120_balanced": (True, 120, BALANCED, True),
    "auto_120_fluency": (True, 120, (1, 1, 1, 10), True),
    "auto_120_compression": (True, 120, (100, 10, 1, 1), True),
}


def sweep(effort, threshold):
    """An upper bound on attainable labels when every raw helper comes earlier."""
    order = sorted(range(len(effort.candidates)), key=lambda i: (effort.candidates[i].rho, i))
    visited = reachable = 0
    for i in order:
        assert effort.order_support[i] & ~visited == 0
        visited |= 1 << i
        if effort.learning(i, reachable) <= threshold:
            reachable |= 1 << i
    return order, reachable


QUOTIENT = "Find a quotient digit"
BRING = "Bring down digits in long division"
LONG = "Use long division"
PARTIAL = "Accumulate place-valued partial quotients"
AUDITED = {QUOTIENT, BRING, LONG, PARTIAL}
COLUMNS = (grade4_full.ADD, grade4_full.SUB, grade4_full.ROW)


def label(dictionary, name):
    skill, = (s for s in dictionary.full.values() if s.schema.name == name)
    return skill


def fresh_cut(effort, full, limit):
    extension = frozenset(z for z, traces in effort.observed.replays[full.schema].items()
                          if min(Accounting.from_trace(trace, effort.params).work(()) for trace in traces) <= limit)
    stage, = (s for s in effort.dictionary.by_schema[full.schema] if s.contexts == extension)
    assert stage != full
    assert any(p.column is not None and p.column.kind == "work" and p.cut == limit
               for p in effort.dictionary.generators[stage])
    return stage


def seed_dag(effort, selected):
    """Retain all attainable savings, pruning maximal zero marginals in ID order."""
    dictionary = effort.dictionary
    order = sorted(effort.selected(selected), key=lambda s: (s.rho, dictionary.index[s]))
    predecessors, covers = {}, []
    for skill in order:
        s = dictionary.index[skill]
        before = support = effort.order_support[s] & selected
        for u in _indices(support):
            before |= predecessors[u]
        price = effort.learning(s, before)
        while True:
            maximal = before
            for u in _indices(before):
                maximal &= ~predecessors[u]
            for u in _indices(maximal):
                if effort.learning(s, before ^ (1 << u)) == price:
                    before ^= 1 << u
                    break
            else:
                break
        predecessors[s] = before
        covers.extend((dictionary.skills[u], skill) for u in _indices(maximal))
    return ScopedDAG(dictionary, order, covers)


def witness(effort, stages=()):
    full_only = set(effort.dictionary.full.values()) - {label(effort.dictionary, PARTIAL)}
    assert len(full_only) == 89
    return seed_dag(effort, effort.mask(full_only | set(stages)))


def missed_bounds(effort, selected, bounds):
    return {q.name: str(sol.worst) for q in effort.requests
            if (sol := effort.solve(q, selected)).worst > bounds[q]}


def sweep_certificate(effort, threshold, bounds):
    _, reached = sweep(effort, threshold)
    projected = effort.selected(reached) & set(effort.dictionary.full.values())
    failures = missed_bounds(effort, projected, bounds)
    row = {"threshold": str(threshold), "reached": list(_indices(reached)), "failed_bounds": failures}
    print(f"Rank sweep t={threshold} reached={reached.bit_count()} failed_bounds={failures}", flush=True)
    return row


def certify_lower_bounds(full, auto, bounds):
    dictionary = auto.dictionary
    q = next(q for q in auto.requests if q.name == "Quotient and remainder (paper)")
    runs = dict(zip((value.syntax for value in q.profile), auto.observed.target_runs[q]))
    for entry in (("603", "3"), ("1234", "5")):
        assert {t.attempts[-1].candidate.name for t in runs[entry] if t.answer is not None} == {LONG, PARTIAL}
    quotient, bring, long, partial = (label(dictionary, name) for name in (QUOTIENT, BRING, LONG, PARTIAL))
    fulls = set(dictionary.full.values())
    q32, q64, b128 = (fresh_cut(auto, skill, limit) for skill, limit in
                      ((quotient, 32), (quotient, 64), (bring, 128)))
    rows = []
    for stage, target, size, cost, fresh, helped in (
        (q32, quotient, 212, 20, 110, 95), (q64, quotient, 216, 38, 110, 95),
        (b128, bring, 132, 46, 97, F(379, 4)),
    ):
        lower = {s for s in fulls if s.schema.rank < target.schema.rank}
        assert (len(stage.contexts), auto.learn(stage, lower), auto.learn(target, lower),
                auto.learn(target, lower | {stage})) == (size, cost, fresh, helped)
        rows.append({"schema": target.schema.name, "id": dictionary.index[stage], "size": size,
                     "stage_price": str(cost), "fresh": str(fresh), "helped": str(helped)})

    # The 603 and 1234 requests force one of these full algorithms. Its full
    # certificate tests 540/30 independently of the target route for that input.
    long_trace, partial_trace = (next(t for t in runs["540", "30"] if
                                    t.attempts[-1].candidate == skill.schema) for skill in (long, partial))
    assert Accounting.from_trace(long_trace).work(s.schema for s in fulls) == 89
    assert Accounting.from_trace(partial_trace).work(s.schema for s in fulls) == 132
    context, = {frame.context for frame in long_trace.frames() if frame.candidate == quotient.schema
                and frame.context.argument.syntax == ("240", "30")}
    traces = auto.observed.replays[quotient.schema]
    critical, = traces[context]
    assert all(len(replays) == 1 for skill in (quotient, bring)
               for replays in auto.observed.replays[skill.schema].values())
    keys = action_occurrences(critical)
    other = frozenset().union(*(root_transfer_keys(t) for z, replays in traces.items()
                                if z != context for t in replays))
    assert Counter(k.kind for k in keys) == {"T": 10, "I": 8, "P": 8}
    assert len(keys) == 26 and sum(k in other for k in keys) == 20
    assert all(k in other for k in keys if k in auto._scoped.transfer_keys[q32])
    assert sum(k in auto._scoped.transfer_keys[q32] for k in keys) == 20
    assert Accounting.from_trace(critical).work(s.schema for s in fulls - {quotient}) == 110
    assert auto.learn(long, fulls - {long, bring}) >= 98
    assert 89 + len(keys) > 110
    sweeps = {}
    for name, effort, threshold, passes in (
        ("auto_379_4", auto, F(379, 4), False), ("auto_95", auto, 95, True),
        ("full_439_4", full, F(439, 4), False), ("full_110", full, 110, True),
    ):
        row = sweeps[name] = sweep_certificate(effort, threshold, bounds)
        assert bool(row["failed_bounds"]) != passes
        if not passes:
            assert all(effort.dictionary.index[label(effort.dictionary, algorithm)] not in row["reached"]
                       for algorithm in (LONG, PARTIAL))
    print(f"Division cuts {rows}; critical quotient entry matches 20 of 26 events", flush=True)
    return {"stages": rows, "sweeps": sweeps, "fully_automatic_540_30": [89, 132],
            "critical_entry": ["240", "30"], "direct_occurrences": 26, "maximum_matches": 20}, (q32, b128), q64


def reprice_columns(effort):
    dictionary = effort.dictionary
    eta = effort.params.procedural_residual
    rows = {}
    for op in COLUMNS:
        full, = (s for s in dictionary.full.values() if s.schema.operation is op)
        lower = {s for s in dictionary.full.values() if s.schema.rank < full.schema.rank}
        traces = effort.observed.replays[full.schema]
        signatures = {z: tuple(subtract_columns(z) if op is grade4_full.SUB
                               else add_columns(z, row=op is grade4_full.ROW)) for z in traces}
        extension = {z for z, columns in signatures.items() if len(columns) <= 2}
        width, = (s for s in dictionary.by_schema[full.schema] if s.contexts == extension)
        seen = {col for z in width.contexts for col in signatures[z]}
        base, after = [], []
        for z, (trace,) in traces.items():
            stats = Accounting.from_trace(trace)
            lower_schemas = {s.schema for s in lower}
            fresh = stats.work(lower_schemas)
            covered = stats.work(lower_schemas | {full.schema})
            saving = (fresh - covered) if z in width.contexts else (
                (1 - eta) * (2 if op is grade4_full.SUB else 1)
                * sum(col in seen for col in signatures[z])
            )
            base.append(fresh)
            after.append(fresh - saving)
            assert effort.work(trace, lower | {width}) == (after[-1], stats.peak(lower_schemas))
        maxima = max(base), max(after)
        assert maxima == (effort.learn(full, lower), effort.learn(full, lower | {width}))
        rows[op.name] = {"fresh": str(maxima[0]), "after_width": str(maxima[1]),
                         "width_price": str(effort.learn(width, lower))}
    return rows


def charge(params, load, reference):
    assert reference <= load
    return (params.routine_share * reference + load - reference
            + params.overload_slope * (max(0, load - params.comfort_load)
                                       - max(0, reference - params.comfort_load)))


def score(effort, dag, report, weights):
    assert report.admissible and report.covers == dag.edges
    for skill, load in report.step_costs.items():
        reference = report.reference_loads[skill]
        assert report.excess_loads[skill] == load - reference
        assert report.learning_charges[skill] == charge(effort.params, load, reference)
    D = sum((sol.mean for sol in report.task_solutions.values()), F())
    J = (weights.w_V * len(dag.vertices) + weights.w_R * len(dag.transitive_closure)
         + weights.w_L * report.Phi + weights.w_D * D)
    return D, J


def graph_metrics(effort, dag, budgets, units):
    report = validate_unified_dag(effort, dag, budgets)
    assert report.admissible and report.covers == dag.edges
    assert not (report.unsupported_covers or report.missing_culminations or report.non_preceding_stages)
    projection = dag.vertices & set(effort.dictionary.full.values())
    assert all(effort.solve(q, projection) == sol for q, sol in report.task_solutions.items())
    ids = effort.dictionary.index
    labels = {ids[s]: s for s in sorted(dag.vertices, key=ids.__getitem__)}
    edges = sorted((ids[u], ids[v]) for u, v in dag.edges)
    incoming = {i: [] for i in labels}
    outgoing = {i: [] for i in labels}
    for u, v in edges:
        incoming[v].append(u)
        outgoing[u].append(v)

    remaining = set(labels)
    component_sizes = []
    while remaining:
        pending = [min(remaining)]
        size = 0
        while pending:
            i = pending.pop()
            if i in remaining:
                remaining.remove(i)
                size += 1
                pending.extend(incoming[i] + outgoing[i])
        component_sizes.append(size)

    depths = {}
    for i in sorted(labels, key=lambda i: (len(dag.predecessors(labels[i])), i)):
        depths[i] = max((depths[u] + 1 for u in incoming[i]), default=0)
    depth = max(depths.values(), default=0)

    def longest(i):
        if depths[i] == 0:
            yield [i]
        for u in incoming[i]:
            if depths[u] + 1 == depths[i]:
                for path in longest(u):
                    yield [*path, i]

    def paths_to(start, end):
        if start == end:
            yield [end]
        else:
            for next_id in outgoing[start]:
                if next_id == end or labels[next_id] in dag.predecessors(labels[end]):
                    for path in paths_to(next_id, end):
                        yield [start, *path]

    max_out = max(map(len, outgoing.values()), default=0)
    max_in = max(map(len, incoming.values()), default=0)
    cross = []
    edge_rows = []
    for u, v in edges:
        source, head = labels[u], labels[v]
        without = effort.learn(head, dag.predecessors(head) - {source})
        saving = without - report.step_costs[head]
        assert saving > 0
        charge_saving = charge(effort.params, without, report.reference_loads[head]) - report.learning_charges[head]
        assert charge_saving > 0
        row = {"edge": [u, v], "raw_saving": str(saving), "charge_saving": str(charge_saving),
               "budget_necessary": without > budgets.learn_budget}
        edge_rows.append(row)
        if units[source.schema.operation] != units[head.schema.operation]:
            assert effort.order_support[v] & (1 << u)
            cross.append({**row, "units": [units[source.schema.operation], units[head.schema.operation]],
                          "assessment": "justified compression",
                          "reason": "A routine in the head's replay yields a strict certification saving."})

    stages = []
    for i, stage in labels.items():
        full = effort.dictionary.full[stage.schema]
        if stage == full:
            continue
        role = report.roles[stage]
        assert not role.target_necessary
        paths = list(paths_to(i, ids[full]))
        assert paths
        positive = any(row["edge"][0] == i for row in edge_rows)
        stages.append({"id": i, "paths": paths, "positive_saving": positive,
                       "budget_necessary": role.learning_necessary_in_order})
    entries = [{
        "id": i, "schema": s.schema.name, "operation": s.schema.operation.name,
        "unit": units[s.schema.operation], "contexts": len(s.contexts),
        "scope": "full" if s == effort.dictionary.full[s.schema] else "proper",
        "learning_effort": str(report.step_costs[s]),
        "reference_load": str(report.reference_loads[s]), "excess_load": str(report.excess_loads[s]),
        "learning_charge": str(report.learning_charges[s]),
        "target_necessary": report.roles[s].target_necessary,
        "learning_necessary_in_order": report.roles[s].learning_necessary_in_order,
        "non_blocking_augmentation": report.roles[s].non_blocking_augmentation,
    } for i, s in labels.items()]
    nonsinks = sum(bool(targets) for targets in outgoing.values())
    return report, {
        "n": len(labels), "e": len(edges), "r": len(dag.transitive_closure),
        "sum_l": str(report.total_learn_effort), "sum_R": str(report.total_reference_load),
        "sum_N": str(report.total_excess_load), "Phi": str(report.Phi),
        "depth_edges": depth, "weak_components": len(component_sizes), "component_sizes": component_sizes,
        "largest_component": max(component_sizes, default=0),
        "in_degree_histogram": {str(k): v for k, v in sorted(Counter(map(len, incoming.values())).items())},
        "out_degree_histogram": {str(k): v for k, v in sorted(Counter(map(len, outgoing.values())).items())},
        "max_in_degree": max_in, "max_out_degree": max_out,
        "fork_count": sum(len(xs) >= 2 for xs in outgoing.values()),
        "join_count": sum(len(xs) >= 2 for xs in incoming.values()),
        "mean_outdegree_nonsinks": str(F(len(edges), nonsinks) if nonsinks else F()),
        "unsupported_covers": 0, "missing_culminations": 0, "non_preceding_stages": 0,
        "cross_unit_covers": cross, "covers": edge_rows, "proper_stages": stages,
        "positive_saving_stages": sum(row["positive_saving"] for row in stages),
        "budget_necessary_stages": sum(row["budget_necessary"] for row in stages),
        "widest_forks": [[i, xs] for i, xs in outgoing.items() if len(xs) == max_out and max_out >= 2],
        "longest_paths": [path for i in labels if depths[i] == depth for path in longest(i)],
        "fork_audit": {"assessment": "justified compression",
                       "reason": "Each widest fork shares a routine with every listed child and each cover saves effort."},
        "path_audit": {"assessment": "justified compression",
                       "reason": "Each step certifies supported preparation; the paths compose these savings across routines."},
        "selected_skills": entries,
    }


UNIT_AUDIT = (
    ("justified compression", "Pattern generation and recognition reuse rules across finite numeric profiles."),
    ("external convention", "Base-ten conversion and rounding use declared place-value and tie conventions."),
    ("justified compression", "Column practice transfers measured edits and tests across matching width regimes."),
    ("justified compression", "Row and standard multiplication reuse digit work across widths, with a separately guarded power-of-ten method."),
    ("justified compression", "Division keeps distinct algorithms and prices quotient-digit and bring-down practice separately."),
    ("justified compression", "Fraction methods share exact conversion, reduction and common-denominator routines across numeric entries."),
    ("external convention", "Unit conversions and angle and shape classifications use supplied numeric conventions. Instrument use and visual data displays require separate evidence."),
)


def diagnostics(name, row, syllabus_counts):
    keys = ("n", "e", "r", "sum_l", "sum_R", "sum_N", "Phi", "D", "J", "depth_edges",
            "weak_components", "largest_component", "component_sizes",
            "in_degree_histogram", "out_degree_histogram", "max_in_degree", "max_out_degree", "fork_count",
            "join_count", "mean_outdegree_nonsinks", "positive_saving_stages", "budget_necessary_stages",
            "unsupported_covers", "missing_culminations", "non_preceding_stages")
    print(f"{name} {row['status']} J={row['J']} bound={row['best_bound']} gap={row['optimality_gap']} "
          f"source={row['incumbent_source']} seed={row['seed_objective']} outcome={row['seed_outcome']} "
          f"proofs={row['proven_optimal']}/{row['proven_full_key']} det={row['deterministic_time']:.9f} "
          f"size={row['variable_count']}/{row['constraint_count']} hinges={row['hinge_count']} cuts={row['cuts']}", flush=True)
    if not row["feasible"]:
        print(f"  {name} has no incumbent", flush=True)
        return
    labels = {s["id"]: s["schema"] for s in row["selected_skills"]}

    def path(ids):
        return " -> ".join(f"{i} {labels[i]}" for i in ids)

    print("  " + " ".join(f"{key}={row[key]}" for key in keys))
    for cover in row["cross_unit_covers"]:
        print(f"  Crossing {path(cover['edge'])} units={cover['units']} "
              f"raw saving={cover['raw_saving']} charge saving={cover['charge_saving']} "
              f"necessary={cover['budget_necessary']} ({cover['assessment']})")
    for stage in row["proper_stages"]:
        for chain in stage["paths"]:
            print(f"  Culmination {path(chain)} budget-necessary={stage['budget_necessary']}")
    for root, targets in row["widest_forks"]:
        print(f"  Widest fork ({row['fork_audit']['assessment']}) {path([root])} -> "
              + ", ".join(path([s]) for s in targets))
    for chain in row["longest_paths"]:
        print(f"  Longest path ({row['path_audit']['assessment']}) {path(chain)}")
    for unit, (classification, reason) in enumerate(UNIT_AUDIT, 1):
        print(f"  Unit {unit} {row['unit_counts'][unit - 1]}/{syllabus_counts[unit - 1]} "
              f"({classification}) {reason}", flush=True)


def scope_row(effort, provenance, skill):
    return {
        "id": effort.dictionary.index[skill], "schema": skill.schema.name,
        "scope_size": len(skill.contexts),
        "extension": [i for i, z in enumerate(effort.observed.contexts(skill.schema)) if z in skill.contexts],
        "predicates": [p.description for p in provenance[skill]],
    }


def insertions(effort, dag, budgets, weights, stage):
    """Enumerate one-label extensions preserving the induced order on existing labels."""
    full = effort.dictionary.full[stage.schema]
    if full not in dag.vertices:
        return {"feasible": False, "reason": "Full culmination is absent"}
    ids = effort.dictionary.index
    sid, fid = ids[stage], ids[full]
    selected = effort.mask(dag.vertices)
    ancestors = {ids[s]: effort.mask(dag.predecessors(s)) for s in dag.vertices}
    prior = {i: effort.learning(i, mask) for i, mask in ancestors.items()}
    references = tuple(effort.reference_load(s) for s in effort.candidates)
    prior_charges = {i: charge(effort.params, load, references[i]) for i, load in prior.items()}
    bit = 1 << sid
    successors = tuple(i for i in _indices(selected)
                       if effort.order_support[i] & bit and effort.learning(i, ancestors[i] | bit) < prior[i])
    below_full = ancestors[fid] | (1 << fid)
    if not any(below_full & (1 << i) for i in successors):
        return {"feasible": False, "reason": "No strict marginal on a path to full culmination"}

    def antichains(candidates, chosen=(), admitted=selected):
        if chosen and any(below_full & (1 << i) for i in chosen):
            yield chosen, admitted
        for j, i in enumerate(candidates):
            yield from antichains(tuple(k for k in candidates[j + 1:]
                                       if not ((ancestors[i] >> k | ancestors[k] >> i) & 1)),
                                 (*chosen, i), admitted & ancestors[i])

    def maximal(mask):
        result = mask
        for i in _indices(mask):
            result &= ~ancestors[i]
        return result

    support = effort.order_support[sid]
    best = None
    for heads, common in antichains(successors):
        # Every maximal predecessor must support the new lesson, and must
        # already precede each minimal successor to preserve the old order.
        new = {i for i in ancestors if i in heads or any(ancestors[i] & (1 << h) for h in heads)}
        revised = {i: effort.learning(i, ancestors[i] | bit) for i in new}
        delta_learning = sum(charge(effort.params, revised[i], references[i]) - prior_charges[i] for i in revised)
        lost = {i: sum(1 << u for u in _indices(maximal(ancestors[i]))
                       if effort.learning(i, (ancestors[i] | bit) ^ (1 << u)) <= revised[i]) for i in new}
        # A cover can disappear only at an immediate successor, and only
        # if its source is already below the inserted stage.
        if any(lost[i] for i in new.difference(heads)):
            continue
        required = 0
        for i in heads:
            required |= lost[i]
        parents = sorted(_indices(common & support), key=lambda i: (-ancestors[i].bit_count(), i))
        ideals = [ancestors[i] | (1 << i) for i in parents]
        remaining = [0] * (len(parents) + 1)
        for j in reversed(range(len(parents))):
            remaining[j] = remaining[j + 1] | ideals[j]
        fixed_score = weights.w_V + weights.w_R * len(new) + weights.w_L * delta_learning

        def search(j, before):
            nonlocal best
            possible = before | remaining[j]
            if required & ~possible:
                return
            optimistic = effort.learning(sid, possible)
            if optimistic > budgets.learn_budget:
                return
            lower = (fixed_score + weights.w_R * (before | required).bit_count()
                     + weights.w_L * charge(effort.params, optimistic, references[sid]))
            if best is not None and lower > best[0]:
                return
            if j < len(parents):
                search(j + 1, before)
                if not before & (1 << parents[j]):
                    search(j + 1, before | ideals[j])
                return
            incoming = tuple(_indices(maximal(before)))
            if any(effort.learning(sid, before ^ (1 << i)) <= optimistic for i in incoming):
                return
            choice = lower, incoming, heads
            if best is None or choice < best:
                best = choice

        search(0, 0)
    if best is None:
        return {"feasible": False, "reason": "No one-label order extension satisfies the step bound and every cover"}
    delta, parents, heads = best
    skills = effort.candidates
    edges = dag.edges | {(skills[i], stage) for i in parents} | {(stage, skills[i]) for i in heads}
    proposal = ScopedDAG(effort.dictionary, dag.vertices | {stage}, edges)
    proposal = ScopedDAG(effort.dictionary, proposal.vertices, proposal.hasse_edges)
    report = validate_unified_dag(effort, proposal, budgets)
    assert report.admissible and proposal.restrict(dag.vertices) == dag
    D_change = sum((sol.mean - effort.solve(q, dag.vertices).mean for q, sol in report.task_solutions.items()), F())
    assert D_change == 0
    _, J = score(effort, proposal, report, weights)
    assert delta == J - (weights.w_V * len(dag.vertices) + weights.w_R * len(dag.transitive_closure)
                         + weights.w_L * sum(prior_charges.values()) + weights.w_D * sum(
                             effort.solve(q, dag.vertices).mean for q in effort.requests))
    return {"feasible": True, "delta_J": str(delta), "parents": parents, "successors": heads,
            "raw_load": str(report.step_costs[stage]), "charge": str(report.learning_charges[stage])}


def audit_progression(effort, dag, row, budgets, weights, auto, provenance, units):
    automatic = effort.dictionary is auto.dictionary
    if not automatic:
        dag = ScopedDAG(auto.dictionary, dag.vertices, dag.edges)
    selected = {s["id"]: s for s in row["selected_skills"]}
    paths = {s["id"]: s for s in row["proper_stages"]}
    groups = []
    for full in auto.dictionary.full.values():
        unit = units[full.schema.operation]
        if (full.schema.name not in AUDITED and full.schema.operation not in COLUMNS
                and (unit not in (3, 4, 5) or len(auto.dictionary.by_schema[full.schema]) == 1)):
            continue
        group = {"schema": full.schema.name, "operation": full.schema.operation.name,
                 "unit": unit, "full_selected": full in dag.vertices, "stages": [],
                 "insertion_dictionary": "automatic", "full_scope": scope_row(auto, provenance, full)}
        if full in dag.vertices:
            load = auto.learn(full, dag.predecessors(full))
            group.update(full_load=str(load), full_charge=str(charge(auto.params, load, auto.reference_load(full))))
        print(f"  Progression {full.schema.name} ({full.schema.operation.name}) "
              f"full load={group.get('full_load')} full charge={group.get('full_charge')} insertion dictionary=automatic")
        for stage in auto.dictionary.by_schema[full.schema]:
            if stage == full:
                continue
            item = scope_row(auto, provenance, stage)
            i = item["id"]
            if stage in dag.vertices:
                path_edges = {(u, v) for path in paths[i]["paths"] for u, v in zip(path, path[1:])}
                item.update(paths[i], raw_load=selected[i]["learning_effort"], charge=selected[i]["learning_charge"],
                            selected=True,
                            cover_marginals=[e for e in row["covers"] if i in e["edge"] or tuple(e["edge"]) in path_edges])
            else:
                item.update(selected=False, insertion_admissible_in_regime=automatic,
                            insertion=insertions(auto, dag, budgets, weights, stage))
                item["insertion_admissible_in_regime"] &= item["insertion"]["feasible"]
            group["stages"].append(item)
            print(f"    {item}", flush=True)
        groups.append(group)
    return groups


def price_lattice(params):
    eta = params.procedural_residual
    base = [value for key, value in vars(params).items()
            if key not in {"procedural_residual", "routine_share", "comfort_load", "overload_slope"}]
    prices = [*base, *(a * share for a in (params.f, params.p, params.r, params.i, params.w)
                      for share in (eta, 1 - eta))]
    denominator = lcm(*(price.denominator for price in prices))
    multiples = [price * denominator for price in prices]
    assert all(x.denominator == 1 for x in multiples)
    return F(gcd(*(x.numerator for x in multiples)), denominator)


def comparison(name, primary, extended):
    fields = ("J", "incumbent_source", "best_bound", "optimality_gap", "proven_optimal", "proven_full_key",
              "variable_count", "constraint_count", "cuts", "deterministic_time")
    row = {key: [primary[key], extended[key]] for key in fields}
    row["gap_change"] = str(F(extended["optimality_gap"]) - F(primary["optimality_gap"]))
    print(f"Budget comparison {name} 0.8 vs 8.0 {row}", flush=True)
    timing = {key: [primary[key], extended[key]] for key in
              ("build_seconds", "search_seconds", "validation_seconds", "solve_seconds")}
    print(f"Timing comparison {name} {timing}", flush=True)
    return {**row, **timing}


def width_stage(effort, operation, width):
    full, = (s for s in effort.dictionary.full.values() if s.schema.operation is operation)
    decode = subtract_columns if operation is grade4_full.SUB else add_columns
    contexts = {z for z in full.contexts if len(tuple(decode(z))) <= width}
    stage, = (s for s in effort.dictionary.by_schema[full.schema] if s.contexts == contexts)
    return stage


def run_batches(batches, parallel):
    if not parallel:
        return {name: run() for name, run in batches.items()}
    # The frozen observations contain local functions. Fork shares them with
    # each independent batch without serializing or rebuilding the grammar.
    with TemporaryDirectory(prefix="s1_grade4_batches_") as directory:
        paths = {name: Path(directory) / name for name in batches}

        def execute(name, run):
            with paths[name].with_suffix(".log").open("w", buffering=1) as stream, redirect_stdout(stream):
                result = run()
            paths[name].with_suffix(".json").write_text(json.dumps(result))

        processes = []
        try:
            for name, run in batches.items():
                process = get_context("fork").Process(target=execute, args=(name, run), name=name)
                process.start()
                processes.append(process)
            results = {}
            for process in processes:
                process.join()
                path = paths[process.name]
                sys.stdout.write(path.with_suffix(".log").read_text())
                sys.stdout.flush()
                if process.exitcode:
                    raise RuntimeError(f"S1 batch {process.name} exited with code {process.exitcode}")
                results[process.name] = json.loads(path.with_suffix(".json").read_text())
            return results
        finally:
            for process in processes:
                if process.is_alive():
                    process.terminate()
                process.join()


def main(results_path=RESULTS, *, parallel=False, quick=False):
    start = perf_counter()
    syllabus = ROOT / "docs/research/responses/E3-grade4-math-academy-syllabus.md"
    grade4_full.validate_partition(syllabus.read_text())
    spec, units = grade4_full.build_with_units()
    observed = observe(spec)
    params = replace(DEFAULT_PARAMS, procedural_residual=F(1, 4))
    dictionary, provenance = synthesize_scopes(observed, params)
    full, auto = UnifiedEffort(ScopeDictionary(observed), params=params), UnifiedEffort(dictionary, params=params)
    profile_inputs = sum(len(q.profile) for q in spec.requests)
    assert (len(full.candidates), len(spec.requests), profile_inputs, set(units.values())) == (90, 66, 236, set(range(1, 8)))
    assert set(TARGET_BOUNDS) == {q.name for q in spec.requests}
    assert sha256(json.dumps(TARGET_BOUNDS, sort_keys=True, separators=(",", ":")).encode()).hexdigest() == BOUNDS_SHA256
    bounds = {q: F(TARGET_BOUNDS[q.name]) for q in spec.requests}
    syllabus_counts = [sum(topic.startswith(f"{unit}.") for topic in grade4_full.SYMBOLIC_IN_SCOPE)
                       for unit in range(1, 8)]
    assert sum(syllabus_counts) == 101
    assert platform.python_version_tuple()[:2] == ("3", "10") and ortools.__version__ == "9.8.3296"
    print(f"Python {platform.python_version()}, OR-Tools {ortools.__version__}, "
          f"one worker per solve, solver seed 0, deterministic budgets {SEARCH_LIMIT} and {EXTENDED_LIMIT}, "
          f"batch execution={'concurrent' if parallel else 'sequential'}")
    print(f"Frozen target bounds SHA-256 {BOUNDS_SHA256}; E3 symbolic topics {sum(syllabus_counts)}", flush=True)
    catalog = [scope_row(auto, provenance, s) for s in auto.candidates]
    for row, support in zip(catalog, auto.order_support):
        row["order_support"] = list(_indices(support))
    support_bits = sum(m.bit_count() for m in auto.order_support)
    assert (len(catalog), support_bits) == (296, 6889)
    lattice = price_lattice(params)
    print(f"Automatic dictionary {len(catalog)} labels, {support_bits} "
          f"projected learning support bits, price unit={lattice}", flush=True)
    certificate, stages, q64 = certify_lower_bounds(full, auto, bounds)
    full_seed, sharp_seed = witness(full), witness(auto, stages)
    witnesses = {}
    for name, effort, t, seed, count in (
        ("full_only_110", full, 110, full_seed, 89), ("auto_95", auto, 95, sharp_seed, 91),
        ("auto_95_alternate", auto, 95, witness(auto, (q64, stages[1])), 91),
    ):
        report, row = graph_metrics(effort, seed, Budgets(t, bounds), units)
        assert (len(seed.vertices), max(report.step_costs.values())) == (count, t)
        D = sum((sol.mean for sol in report.task_solutions.values()), F())
        assert D == F(89714, 105)
        row["D"] = str(D)
        witnesses[name] = row
        print(f"Independent witness {name} n={count} e={row['e']} r={row['r']} raw={row['sum_l']} D={D}", flush=True)
    for stage in stages:
        target = dictionary.full[stage.schema]
        assert stage in sharp_seed.predecessors(target)
        assert auto.learn(target, sharp_seed.predecessors(target) - {stage}) > 95
    auto_full_seed = ScopedDAG(dictionary, full_seed.vertices, full_seed.edges)
    column_prices = reprice_columns(auto)

    efforts = {setting: tuple(UnifiedEffort(effort.dictionary, params=replace(
        params, routine_share=rho, comfort_load=c, overload_slope=gamma,
    )) for effort in (full, auto)) for setting, (rho, c, gamma) in SETTINGS.items() if setting != "L"}
    efforts["L"] = full, auto
    overload = efforts["O"][1]
    order = sorted(range(len(dictionary.skills)), key=lambda i: (dictionary.skills[i].rho, i))
    culmination = _culmination_ids(dictionary)
    hinge_checks = {}
    for t, expected_allowed in ((95, 284), (105, 284), (110, 286), (120, 286)):
        allowed = _attainable(overload, F(t), order, culmination)
        hinges = sum(overload.reference_load(dictionary.skills[i]) < 20 < min(t, overload.learning(i, 0))
                     for i in _indices(allowed))
        assert (allowed.bit_count(), hinges) == (expected_allowed, 105)
        hinge_checks[t] = {"allowed": allowed.bit_count(), "hinges": hinges}
        print(f"O t={t} attainable heads={allowed.bit_count()} hinge heads={hinges}", flush=True)

    q32, b128 = stages
    a4, s2, s4 = (width_stage(auto, op, width) for op, width in
                  ((grade4_full.ADD, 4), (grade4_full.SUB, 2), (grade4_full.SUB, 4)))
    fourth = witness(auto, (a4, s2, s4, q32))
    fifth = witness(auto, (a4, s2, s4, q32, b128))
    for name, seed, t, expected in (("fourth", fourth, 105, (93, 116, 463, 2691, 97)),
                                    ("fifth", fifth, 95, (94, 117, 472, F(11223, 4), 95))):
        report, graph = graph_metrics(overload, seed, Budgets(t, bounds), units)
        assert (graph["n"], graph["e"], graph["r"], report.Phi, max(report.step_costs.values())) == expected
        assert score(overload, seed, report, ObjectiveWeights(*BALANCED))[0] == F(89714, 105)
        witnesses[f"O_{name}"] = graph

    if quick:
        for setting, (full_effort, auto_effort) in efforts.items():
            for t, effort, seed in ((110, full_effort, full_seed), (95, auto_effort, sharp_seed)):
                budgets, weights = Budgets(t, bounds), ObjectiveWeights(*BALANCED)
                report = validate_unified_dag(effort, seed, budgets)
                D, J = score(effort, seed, report, weights)
                assert max(report.step_costs.values()) == t and D == F(89714, 105)
                print(f"S1 {setting} t={t} n={len(seed.vertices)} Phi={report.Phi} D={D} J={J}", flush=True)
        return

    def run(name, effort, t, coefficients, expected, seed, cap, audit_auto=None, hinges=None, *,
            audit_provenance=provenance):
        budgets, weights = Budgets(t, bounds), ObjectiveWeights(*coefficients)
        result = solve_unified_mip(effort, budgets, weights, deterministic_time_limit=cap, full_key=True,
                                   num_workers=1, random_seed=0, initial_dag=seed)
        row = {key: getattr(result, key) for key in (
            "status", "feasible", "proven_optimal", "proven_full_key", "build_seconds", "search_seconds",
            "validation_seconds", "solve_seconds", "deterministic_time", "variable_count", "constraint_count",
            "incumbent_source", "hinge_count",
        )}
        row.update({
            "J": str(result.objective) if result.objective is not None else None,
            "best_bound": str(result.best_bound) if result.best_bound is not None else None,
            "optimality_gap": str(result.optimality_gap) if result.optimality_gap is not None else None,
            "cuts": {key: getattr(result, f"{key}_cuts")
                     for key in ("missing_path", "redundant_arc", "spurious_ancestry", "marginal")},
            "learn_budget": str(t), "weights": list(coefficients), "seed_objective": None, "seed_outcome": None,
            "deterministic_time_limit": cap, "eta": str(effort.params.procedural_residual),
        })
        assert result.deterministic_time <= cap + 1e-9, (name, result.deterministic_time)
        assert ((result.feasible or result.status == "UNKNOWN") if expected else not result.feasible), (
            f"Contradictory feasibility in {name}: {result.status}"
        )
        if hinges is not None:
            assert result.hinge_count == hinges, (name, result.hinge_count)
        if result.feasible:
            report, graph = graph_metrics(effort, result.dag, budgets, units)
            assert report == result.report
            D, exact = score(effort, result.dag, report, weights)
            assert result.objective == exact
            ids = effort.dictionary.index
            assert result.key == (exact, graph["n"], graph["r"], report.Phi, D, graph["e"],
                                  tuple(sorted(ids[s] for s in result.dag.vertices)),
                                  tuple(sorted((ids[u], ids[v]) for u, v in result.dag.edges)))
            assert result.optimality_gap == (exact - result.best_bound) / max(1, abs(exact))
            row.update(graph, D=str(D), unit_counts=[
                sum(s["unit"] == unit for s in graph["selected_skills"]) for unit in range(1, 8)
            ])
            row["tasks"] = {q.name: {"worst": str(sol.worst), "mean": str(sol.mean)}
                            for q, sol in report.task_solutions.items()}
            if seed is not None:
                validated = validate_unified_dag(effort, seed, budgets)
                projection = seed.vertices & set(effort.dictionary.full.values())
                assert all(effort.solve(q, projection) == sol for q, sol in validated.task_solutions.items())
                seed_D, seed_score = score(effort, seed, validated, weights)
                assert exact <= seed_score
                row["seed_objective"] = str(seed_score)
                row["seed"] = {
                    "n": len(seed.vertices), "e": len(seed.edges), "r": len(seed.transitive_closure),
                    "sum_l": str(validated.total_learn_effort), "sum_R": str(validated.total_reference_load),
                    "sum_N": str(validated.total_excess_load), "Phi": str(validated.Phi), "D": str(seed_D),
                    "J": str(seed_score), "proper_stages": sorted(ids[s] for s in seed.vertices if
                                                                   s != effort.dictionary.full[s.schema]),
                }
                if result.incumbent_source == "validated seed":
                    assert seed == result.dag and exact == seed_score
                    row["seed_outcome"] = "retained"
                else:
                    assert result.incumbent_source == "solver"
                    row["seed_outcome"] = "score improved" if exact < seed_score else "key improved at equal score"
            if audit_auto is not None and t == 95:
                assert all(any(s.schema.name == schema and s != effort.dictionary.full[s.schema]
                               for s in result.dag.vertices) for schema in (QUOTIENT, BRING))
        assert seed is None or result.feasible, name
        diagnostics(name, row, syllabus_counts)
        if audit_auto is not None and result.feasible:
            row["progression_audit"] = audit_progression(effort, result.dag, row, budgets, weights, audit_auto,
                                                         audit_provenance, units)
        print(f"Timing {name} build={result.build_seconds:.4f} search={result.search_seconds:.4f} "
              f"validation={result.validation_seconds:.4f} total={result.solve_seconds:.4f}", flush=True)
        digest = sha256(json.dumps(row, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        print(f"Result SHA-256 {name} {digest}", flush=True)
        return row

    def paired_setting(setting):
        current_full, current_auto = efforts[setting]
        runs, extended, comparisons = {}, {}, {}
        for name, (uses_auto, t, coefficients, expected) in REGIMES.items():
            effort = current_auto if uses_auto else current_full
            seed = None if not expected else (
                sharp_seed if t < 110 else auto_full_seed if uses_auto else full_seed
            )
            hinges = 105 if (setting == "O" and expected and uses_auto) else None
            tag = f"{setting} {name}"
            runs[name] = run(tag, effort, t, coefficients, expected, seed, SEARCH_LIMIT, current_auto, hinges)
            if expected and uses_auto:
                extended[name] = run(f"{tag} extended", effort, t, coefficients, expected, seed, EXTENDED_LIMIT,
                                     current_auto, hinges)
                comparisons[name] = comparison(tag, runs[name], extended[name])
        return {"regimes": runs, "extended_regimes": extended, "budget_comparisons": comparisons}

    def seeded_overload():
        return {str(t): {name: run(f"O witness t={t} {name}", overload, t, BALANCED, True,
                                  fifth if t == 95 else fourth, cap, overload, 105)
                         for name, cap in (("0.8", SEARCH_LIMIT), ("8.0", EXTENDED_LIMIT))}
                for t in (95, 105, 110, 120)}

    def sensitivity_checks():
        sensitivity = {}
        for eta, threshold in ((F(1, 2), 100), (F(3, 4), 105), (F(1), 110)):
            current = replace(params, procedural_residual=eta)
            d, current_provenance = synthesize_scopes(observed, current)
            assert d.skills == dictionary.skills
            effort = UnifiedEffort(d, params=current)
            assert threshold == 90 + 20 * eta
            proper = tuple(s for s in stages if effort.learn(d.full[s.schema], {
                k for k in d.full.values() if k.schema.rank < s.schema.rank
            }) > effort.learn(d.full[s.schema], {s} | {
                k for k in d.full.values() if k.schema.rank < s.schema.rank
            }))
            seed = witness(effort, proper)
            report = validate_unified_dag(effort, seed, Budgets(threshold, bounds))
            assert report.admissible and max(report.step_costs.values()) == threshold
            below = sweep_certificate(effort, threshold - price_lattice(current), bounds)
            assert below["failed_bounds"]
            columns = reprice_columns(effort)
            print(f"Sensitivity eta={eta} threshold={threshold} column prices={columns}", flush=True)
            row = sensitivity[str(eta)] = {"threshold": threshold, "below_threshold": below,
                                           "columns": columns, "regimes": {}}
            for t in (95, 105, 120):
                relax = sweep_certificate(effort, t, bounds)
                available = not relax["failed_bounds"]
                assert available == (t >= threshold)
                chosen = (ScopedDAG(d, full_seed.vertices, full_seed.edges) if t >= 110 else seed) if available else None
                row["regimes"][str(t)] = run(f"eta={eta} auto_{t}", effort, t, BALANCED, available, chosen,
                                             SEARCH_LIMIT, effort, audit_provenance=current_provenance)
        return sensitivity

    batches = {setting: partial(paired_setting, setting) for setting in SETTINGS}
    batches.update(overload_witness=seeded_overload, sensitivity=sensitivity_checks)
    outcomes = run_batches(batches, parallel)
    paired = {setting: outcomes[setting] for setting in SETTINGS}
    special, sensitivity = outcomes["overload_witness"], outcomes["sensitivity"]

    across_settings = {}
    fields = ("status", "n", "e", "r", "sum_l", "sum_R", "sum_N", "Phi", "D", "J", "best_bound",
              "optimality_gap", "incumbent_source", "proven_optimal", "proven_full_key")
    for group in ("regimes", "extended_regimes"):
        across_settings[group] = {}
        for name in paired["L"][group]:
            row = {setting: {field: paired[setting][group][name].get(field) for field in fields}
                   for setting in SETTINGS}
            across_settings[group][name] = row
            print(f"Paired {group} {name} {row}", flush=True)

    summary = {
        "python_version": platform.python_version(), "ortools_version": ortools.__version__,
        "target_bounds": TARGET_BOUNDS, "target_bounds_sha256": BOUNDS_SHA256,
        "schema_count": len(full.candidates), "request_count": len(spec.requests), "profile_inputs": profile_inputs,
        "unit_count": len(syllabus_counts), "automatic_dictionary": catalog,
        "terminal_supports": {q.name: list(_indices(mask)) for q, mask in zip(auto.requests, auto.supports)},
        "effort_params": {key: str(value) for key, value in vars(params).items()}, "price_lattice": str(lattice),
        "solver": {"workers": 1, "random_seed": 0, "deterministic_time_limit": SEARCH_LIMIT,
                   "extended_deterministic_time_limit": EXTENDED_LIMIT, "concurrent_batches": parallel},
        "e3_symbolic_unit_counts": syllabus_counts,
        "unit_audit": [{"unit": i, "assessment": classification, "reason": reason}
                       for i, (classification, reason) in enumerate(UNIT_AUDIT, 1)],
        "certificate": certificate, "witnesses": witnesses, "load_settings": SETTINGS,
        "hinge_checks": hinge_checks, "support_bits": support_bits, "paired_runs": paired,
        "paired_comparisons": across_settings, "overload_witness_runs": special, "sensitivity": sensitivity,
        "column_prices": column_prices, "realism_gate": "open", "total_seconds": perf_counter() - start,
    }
    results_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    unresolved = [name for name, row in (*((f"{setting} {name} {group}", row)
                  for setting, groups in paired.items() for group in ("regimes", "extended_regimes")
                  for name, row in groups[group].items()),
                  *((f"eta={eta} auto_{t}", run) for eta, row in sensitivity.items()
                    for t, run in row["regimes"].items())) if row["status"] == "UNKNOWN"]
    print(f"Validated S1 structural diagnostics; unresolved solver feasibility={unresolved}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=RESULTS)
    parser.add_argument("--parallel", action="store_true", help="Run independent experiment batches concurrently")
    parser.add_argument("--quick", action="store_true", help="Verify structural checks and baseline witnesses")
    args = parser.parse_args()
    main(args.results, parallel=args.parallel, quick=args.quick)
