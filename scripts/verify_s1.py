#!/usr/bin/env python3
"""Validate and rerun the revised Grade 4 feasibility and realism gate."""

from collections import Counter
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import platform
import sys
from time import perf_counter

import ortools

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from mastery_dag import (
    Budgets, DEFAULT_PARAMS, ObjectiveWeights, ScopeDictionary, ScopedDAG, UnifiedEffort,
    observe, solve_unified_mip, synthesize_scopes, validate_unified_dag,
)
from mastery_dag.optimize import _indices
from mastery_dag.probes import grade4_full

SEARCH_LIMIT = 0.8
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
REGIMES = {
    "full_only_82": (False, 82, BALANCED, False),
    "auto_82": (True, 82, BALANCED, False),
    "full_only_105": (False, 105, BALANCED, False),
    "auto_105": (True, 105, BALANCED, True),
    "full_only_110": (False, 110, BALANCED, True),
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


def seed_dag(effort, threshold):
    """Construct the deterministic §5 witness with strictly saving covers."""
    dictionary = effort.dictionary
    order, reachable = sweep(effort, threshold)
    full = effort.mask(dictionary.full.values())
    selected = reachable & full
    active = effort.selected(selected)
    for q in effort.requests:
        if any(not row.minima for row in effort.solve(q, active).inputs):
            return None

    def augment(s):
        if effort.learning(s, selected) <= threshold:
            return 0
        available = tuple(_indices(reachable & effort.order_support[s] & ~selected & ~full))
        for size in range(1, len(available) + 1):
            for addition in combinations(available, size):
                added = sum(1 << u for u in addition)
                if effort.learning(s, selected | added) <= threshold:
                    return added
        raise AssertionError(f"No reachable augmentation for {s}")

    for s in order:
        if not selected & (1 << s):
            continue
        pending = [s]
        while pending:
            added = augment(pending.pop())
            if added:
                selected |= added
                pending.extend(reversed(tuple(_indices(added))))

    predecessors, covers = {}, []
    for s in order:
        if not selected & (1 << s):
            continue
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
        covers.extend((dictionary.skills[u], dictionary.skills[s]) for u in _indices(maximal))
    return ScopedDAG(dictionary, effort.selected(selected), covers)


def certify_lower_bounds(full, auto):
    q = next(q for q in auto.requests if q.name == "Quotient and remainder (paper)")
    runs = auto.observed.target_runs[q]
    full_ids = {s.schema: auto.dictionary.index[s] for s in auto.dictionary.full.values()}
    for traces in (runs[3], runs[4]):
        assert sorted(full_ids[trace.attempts[-1].candidate] for trace in traces if trace.answer is not None) == [182, 190]
    ids = (168, 178, 182, 190)
    assert tuple(auto.learning(i, ((1 << len(auto.candidates)) - 1) ^ (1 << i))
                 for i in (182, 190)) == (89, 132)
    for effort, budget, expected in (
        (auto, F(209, 2), (105, 133, 134, 182)),
        (full, F(219, 2), (110, 145, 146, 192)),
    ):
        _, reached = sweep(effort, budget)
        labels = tuple(effort.dictionary.index[effort.dictionary.full[auto.candidates[i].schema]] for i in ids)
        assert not any(reached & (1 << i) for i in labels)
        assert tuple(effort.learning(i, reached) for i in labels) == expected
        active = effort.selected(reached) & set(effort.dictionary.full.values())
        assert all(not effort.solve(q, active).inputs[i].minima for i in (3, 4))
        print(f"Independent sweep at {budget}: missing full labels {ids}, prices {expected}", flush=True)

    _, reached = sweep(auto, 105)
    assert tuple(i for i in range(len(auto.candidates)) if not reached & (1 << i)) == (160, 161, 186, 188, 189, 190)
    assert auto.learning(182, reached & ~((1 << 182) | (1 << 168))) == 125
    assert auto.learning(168, reached & ~((1 << 168) | (1 << 167))) == 106
    assert all((2 * price).denominator == 1 for price in vars(auto.params).values())
    stage, target = auto.candidates[167:169]
    assert stage.schema == target.schema
    assert not any(stage.contexts < skill.contexts < target.contexts
                   for skill in auto.dictionary.by_schema[target.schema])
    fresh = frozenset(ctx for ctx, traces in auto.observed.replays[stage.schema].items()
                      if min(auto.work(trace)[0] for trace in traces) <= 79)
    assert stage.contexts == fresh
    return {"outer_alternatives": [182, 190], "fully_helped_prices": [89, 132],
            "sweep_thresholds": ["209/2", "219/2"], "forced_without_168": 125, "forced_without_167": 106}


def graph_metrics(effort, dag, budgets, units):
    report = validate_unified_dag(effort, dag, budgets)
    assert report.admissible and report.covers == dag.edges
    assert not (report.unsupported_covers or report.missing_culminations or report.non_preceding_stages)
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
        row = {"edge": [u, v], "saving": str(saving), "budget_necessary": without > budgets.learn_budget}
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
        "target_necessary": report.roles[s].target_necessary,
        "learning_necessary_in_order": report.roles[s].learning_necessary_in_order,
        "non_blocking_augmentation": report.roles[s].non_blocking_augmentation,
    } for i, s in labels.items()]
    nonsinks = sum(bool(targets) for targets in outgoing.values())
    return report, {
        "n": len(labels), "e": len(edges), "r": len(dag.transitive_closure),
        "L": str(report.total_learn_effort), "depth_edges": depth, "weak_components": len(component_sizes),
        "largest_component": max(component_sizes, default=0),
        "in_degree_histogram": dict(sorted(Counter(map(len, incoming.values())).items())),
        "out_degree_histogram": dict(sorted(Counter(map(len, outgoing.values())).items())),
        "max_in_degree": max_in, "max_out_degree": max_out,
        "fork_count": sum(len(xs) >= 2 for xs in outgoing.values()),
        "join_count": sum(len(xs) >= 2 for xs in incoming.values()),
        "mean_outdegree_nonsinks": str(F(len(edges), nonsinks) if nonsinks else F()),
        "unsupported_covers": 0, "missing_culminations": 0,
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
    ("unresolved structural failure", "Column and borrow replays cover widths, but the model has no evidence for transfer across repeated practice at new widths."),
    ("justified compression", "Row and standard multiplication reuse digit work across widths, with a separately guarded power-of-ten method."),
    ("justified compression", "Division retains different algorithm schemas. At 105 the quotient-digit practice reduces a 110-unit certification to 105."),
    ("justified compression", "Fraction methods share exact conversion, reduction and common-denominator routines across numeric entries."),
    ("external convention", "Unit conversions and angle and shape classifications use supplied numeric conventions. Instrument use and visual data displays require separate evidence."),
)


def diagnostics(name, row, syllabus_counts):
    keys = ("n", "e", "r", "L", "D", "J", "depth_edges", "weak_components", "largest_component",
            "in_degree_histogram", "out_degree_histogram", "max_in_degree", "max_out_degree", "fork_count",
            "join_count", "mean_outdegree_nonsinks", "positive_saving_stages", "budget_necessary_stages",
            "unsupported_covers", "missing_culminations")
    print(f"{name} {row['status']} J={row['J']} bound={row['best_bound']} gap={row['optimality_gap']} "
          f"proofs={row['proven_optimal']}/{row['proven_full_key']} det={row['deterministic_time']:.9f} "
          f"size={row['variable_count']}/{row['constraint_count']} cuts={row['cuts']}", flush=True)
    if not row["feasible"]:
        print(f"  {name} has no incumbent", flush=True)
        return
    labels = {s["id"]: s["schema"] for s in row["selected_skills"]}

    def path(ids):
        return " -> ".join(f"{i} {labels[i]}" for i in ids)

    print("  " + " ".join(f"{key}={row[key]}" for key in keys))
    for cover in row["cross_unit_covers"]:
        print(f"  Crossing {path(cover['edge'])} units={cover['units']} Δ={cover['saving']} "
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


def main(results_path=RESULTS):
    start = perf_counter()
    syllabus = ROOT / "docs/research/responses/E3-grade4-math-academy-syllabus.md"
    grade4_full.validate_partition(syllabus.read_text())
    spec, units = grade4_full.build_with_units()
    observed = observe(spec)
    dictionary, _ = synthesize_scopes(observed, DEFAULT_PARAMS)
    full, auto = UnifiedEffort(ScopeDictionary(observed)), UnifiedEffort(dictionary)
    profile_inputs = sum(len(q.profile) for q in spec.requests)
    assert (len(full.candidates), len(auto.candidates), len(spec.requests), profile_inputs) == (90, 309, 66, 236)
    assert set(TARGET_BOUNDS) == {q.name for q in spec.requests}
    assert sha256(json.dumps(TARGET_BOUNDS, sort_keys=True, separators=(",", ":")).encode()).hexdigest() == BOUNDS_SHA256
    bounds = {q: F(TARGET_BOUNDS[q.name]) for q in spec.requests}
    certificate = certify_lower_bounds(full, auto)
    syllabus_counts = [sum(topic.startswith(f"{unit}.") for topic in grade4_full.SYMBOLIC_IN_SCOPE)
                       for unit in range(1, 8)]
    assert sum(syllabus_counts) == 101
    assert platform.python_version_tuple()[:2] == ("3", "10") and ortools.__version__ == "9.8.3296"
    print(f"Python {platform.python_version()}, OR-Tools {ortools.__version__}, "
          f"one worker, solver seed 0, deterministic budget {SEARCH_LIMIT}")
    print(f"Frozen target bounds SHA-256 {BOUNDS_SHA256}; E3 symbolic topics {sum(syllabus_counts)}", flush=True)
    efforts = {False: full, True: auto}
    seeds = {}
    for uses_auto, t, _, expect in REGIMES.values():
        if expect and (uses_auto, t) not in seeds:
            effort = efforts[uses_auto]
            dag = seed_dag(effort, t)
            assert dag is not None
            report, row = graph_metrics(effort, dag, Budgets(t, bounds), units)
            row["D"] = str(sum((sol.mean for sol in report.task_solutions.values()), F()))
            seeds[uses_auto, t] = dag, row

    witness_fields = ("n", "e", "r", "L", "D", "depth_edges", "weak_components", "max_out_degree", "max_in_degree")
    witnesses = {}
    for name, auto_mode, t, expected in (
        ("full_only_110", False, 110, (89, 111, 376, "4249/2", "89714/105", 7, 13, 18, 4)),
        ("auto_105", True, 105, (90, 112, 404, "4333/2", "89714/105", 8, 13, 18, 4)),
    ):
        _, row = seeds[auto_mode, t]
        assert tuple(row[k] for k in witness_fields) == expected
        witnesses[name] = row
        print(f"Independent witness {name} {dict(zip(witness_fields, expected))}", flush=True)
    stage, target = auto.candidates[167:169]
    assert (len(stage.contexts), len(target.contexts), target.schema.name) == (217, 222, "Find a quotient digit")
    assert {"edge": [167, 168], "saving": "5", "budget_necessary": True} in witnesses["auto_105"]["covers"]

    runs = {}
    for name, (uses_auto, t, coefficients, expect) in REGIMES.items():
        effort = efforts[uses_auto]
        budgets, weights = Budgets(t, bounds), ObjectiveWeights(*coefficients)
        seed = seeds[uses_auto, t][0] if expect else None
        result = solve_unified_mip(effort, budgets, weights, deterministic_time_limit=SEARCH_LIMIT,
                                   num_workers=1, random_seed=0, initial_dag=seed)
        row = {key: getattr(result, key) for key in (
            "status", "feasible", "proven_optimal", "proven_full_key", "build_seconds", "search_seconds",
            "validation_seconds", "solve_seconds", "deterministic_time", "variable_count", "constraint_count",
        )}
        row.update({
            "J": str(result.objective) if result.objective is not None else None,
            "best_bound": str(result.best_bound) if result.best_bound is not None else None,
            "optimality_gap": str(result.optimality_gap) if result.optimality_gap is not None else None,
            "cuts": {key: getattr(result, f"{key}_cuts")
                     for key in ("missing_path", "redundant_arc", "spurious_ancestry", "marginal")},
            "learn_budget": t, "weights": list(coefficients), "seed_objective": None,
        })
        assert result.deterministic_time <= SEARCH_LIMIT + 1e-9, (name, result.deterministic_time)
        if result.feasible:
            report, graph = graph_metrics(effort, result.dag, budgets, units)
            assert report == result.report
            D = sum((sol.mean for sol in report.task_solutions.values()), F())
            exact = weights.w_V * graph["n"] + weights.w_R * graph["r"] + weights.w_L * F(graph["L"]) + weights.w_D * D
            assert result.objective == exact
            row.update(graph, D=str(D), unit_counts=[
                sum(s["unit"] == unit for s in graph["selected_skills"]) for unit in range(1, 8)
            ])
            row["tasks"] = {q.name: {"worst": str(sol.worst), "mean": str(sol.mean)}
                            for q, sol in report.task_solutions.items()}
            if seed is not None:
                row["incumbent_source"] = ("validated seed" if result.dag.vertices == seed.vertices
                                           and result.dag.edges == seed.edges else "solver")
                w = seeds[uses_auto, t][1]
                row["seed_objective"] = str(weights.w_V * w["n"] + weights.w_R * w["r"]
                                            + weights.w_L * F(w["L"]) + weights.w_D * F(w["D"]))
            if name == "auto_105":
                assert any(edge["edge"] == [167, 168] and edge["budget_necessary"] for edge in row["covers"])
        diagnostics(name, row, syllabus_counts)
        print(f"Timing {name} build={result.build_seconds:.4f} search={result.search_seconds:.4f} "
              f"validation={result.validation_seconds:.4f} total={result.solve_seconds:.4f}", flush=True)
        runs[name] = row
        assert result.status == "UNKNOWN" or result.feasible == expect, f"Contradictory feasibility in {name}"

    summary = {
        "python_version": platform.python_version(), "ortools_version": ortools.__version__,
        "target_bounds": TARGET_BOUNDS, "target_bounds_sha256": BOUNDS_SHA256,
        "request_count": len(spec.requests), "profile_inputs": profile_inputs,
        "effort_params": {key: str(value) for key, value in vars(DEFAULT_PARAMS).items()},
        "solver": {"workers": 1, "random_seed": 0, "deterministic_time_limit": SEARCH_LIMIT},
        "e3_symbolic_unit_counts": syllabus_counts,
        "unit_audit": [{"unit": i, "assessment": classification, "reason": reason}
                       for i, (classification, reason) in enumerate(UNIT_AUDIT, 1)],
        "certificate": certificate, "witnesses": witnesses, "regimes": runs,
        "realism_gate": "open", "total_seconds": perf_counter() - start,
    }
    results_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print("Validated S1 feasibility and structural diagnostics.")
    unresolved = [name for name, row in runs.items() if row["status"] == "UNKNOWN"]
    assert not unresolved, f"Solver feasibility unresolved for {unresolved}"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=RESULTS)
    main(parser.parse_args().results)
