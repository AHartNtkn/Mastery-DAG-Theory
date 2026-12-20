#!/usr/bin/env python3
"""Certify Grade 4 feasibility and compare supported DAGs on the M4a-domain pool."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from hashlib import sha256

from verify_m4a_domain import POOL_DIGEST, WITNESS_DIGEST, grade_domain
from verify_s1 import (
    BRING, PARTIAL, QUOTIENT, SETTINGS, TARGET_BOUNDS, charge, fresh_cut,
    graph_metrics, label, price_lattice, width_stage, witness,
)
from mastery_dag import (
    Accounting, Budgets, ObjectiveWeights, ScopeDictionary, ScopedDAG, UnifiedEffort,
    observe, refine_domain, synthesize_scopes,
)
from mastery_dag.effort import learning_charge
from mastery_dag.probes import grade4_full as grade

SLACK = 5
METRICS = (
    "n", "e", "r", "depth_edges", "weak_components", "fork_count", "join_count",
    "max_out_degree", "max_in_degree", "unsupported_covers", "missing_culminations",
)


def repertoire(effort):
    fulls = frozenset(effort.dictionary.full.values()) - {label(effort.dictionary, PARTIAL)}
    assert len(fulls) == 89
    return fulls


def refine(spec, domain, candidate):
    """Reproduce the original witness refinement; legacy bounds only audit its seed."""
    seed = tuple(domain.locate(q.name, v) for q in spec.requests for v in q.profile)
    legacy = Budgets(120, {q: F(TARGET_BOUNDS[q.name]) for q in spec.requests})
    result = refine_domain(domain, legacy, ObjectiveWeights(1, 1, 1, 1), seed=seed,
                           candidate=candidate, optimize=False)
    cert = result.certificate
    assert cert.pool_digest == domain.digest == POOL_DIGEST and len(domain.inputs) == 1980
    digest = sha256(repr([[v.syntax for v in q.profile] for q in result.effort.requests]).encode()).hexdigest()
    assert cert.witness_digest == digest == WITNESS_DIGEST and len(cert.witnesses) == 1708
    assert (len(cert.rounds), len(cert.rounds[0].batch), len(cert.rounds[-1].batch)) == (2, 1472, 0)
    assert len(result.effort.candidates) == len(result.population_effort.candidates) == 399
    audit = cert.rounds[0].audit
    assert audit is not None
    print(f"Pool 1980 inputs, 205 strata, SHA-256 {domain.digest}", flush=True)
    print(f"Witnesses 1708 inputs, 399 ambient labels, SHA-256 {digest}", flush=True)
    print(f"Legacy seed audit: peak {max(row[4] for row in audit.steps)}, "
          f"over-budget steps {len(audit.step_failures)}, unsupported covers {len(audit.unsupported)}, "
          f"requests failing bounds {len({point[0] for point, *_ in audit.input_failures})}", flush=True)
    return result


def calibration(pool):
    fulls = repertoire(pool)
    minima = {q.name: pool.solve(q, fulls) for q in pool.requests}
    assert len(minima) == 66
    bounds = {name: result.worst + SLACK for name, result in minima.items()}
    assert all(isinstance(b, F) for b in bounds.values())
    print(f"Calibration: b_q = pool worst with the 89 full certifications including fan + {SLACK}")
    for name, maximum in bounds.items():
        print(f"  {name}: b_q={maximum}, pool worst={minima[name].worst}, pool mean={minima[name].mean}")
    return bounds


def terminal_relaxation(effort, bounds):
    """Filter routes by the best possible work, and retain their required outer labels."""
    full = effort.dictionary.full
    points = []
    for q, groups in effort.observed.target_runs.items():
        for value, traces in zip(q.profile, groups):
            routes = tuple(
                effort.mask(full[a.candidate] for a in trace.attempts)
                for trace in traces if trace.answer is not None
                and Accounting.from_trace(trace, effort.params).work(full) <= bounds[q.name]
            )
            assert routes, (q.name, value.syntax, "all-automatic fan-free floor exceeds the bound")
            points.append((q.name, value.syntax, routes))
    return points


def reached_labels(effort, t):
    """Exact rank/size sweep with saturated descendant credit projected to full."""
    order = sorted(range(len(effort.candidates)), key=lambda i: (effort.candidates[i].rho, i))
    assert all(not records for records in effort.preparation.by_target.values())
    full = effort.dictionary.full
    scopes = {h: effort.mask(levels) for h, levels in effort.dictionary.by_schema.items()}
    visited = reached = active = 0
    for i in order:
        assert not (effort.order_support[i] & ~visited)
        bit = 1 << i
        visited |= bit
        if effort.learning(i, active) <= t:
            reached |= bit
            s = effort.candidates[i]
            if s == full[s.schema]:
                # Same-schema heads all precede full. Later heads can only use
                # this schema at descendants, where full subsumes every stage.
                active &= ~scopes[s.schema]
            active |= bit
    return reached


def sharp_lower_bound(effort, bounds, upper, name):
    """Find the first lattice point whose rank sweep passes the relaxed terminal test."""
    lattice = price_lattice(effort.params)
    points = terminal_relaxation(effort, bounds)

    def check(t):
        reached = reached_labels(effort, t)
        failure = next(((q, syntax) for q, syntax, routes in points
                        if all(route & ~reached for route in routes)), None)
        return reached, failure

    start = int(upper / lattice)
    assert start * lattice == upper and check(upper)[1] is None
    hi = start
    offset = 1
    while True:
        lo = max(-1, start - offset)
        if check(lo * lattice)[1] is not None:
            break
        hi = lo
        offset *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if check(mid * lattice)[1] is None:
            hi = mid
        else:
            lo = mid
    reached, failure = check(lo * lattice)
    assert failure is not None
    print(f"{name}: t={lo * lattice} reaches {reached.bit_count()} labels, "
          f"blocks {failure[0]} at {failure[1]!r}; first relaxed pass {hi * lattice}", flush=True)
    return hi * lattice


def rescue_stages(effort, t):
    """For each full head above t, reduce its attainable proper stages to a minimal set."""
    reachable = reached_labels(effort, t)
    fulls = repertoire(effort)
    stages = []
    for full in sorted(fulls, key=effort.dictionary.index.__getitem__):
        before = {s for s in fulls if s.schema.rank < full.schema.rank}
        if effort.learn(full, before) <= t:
            continue
        options = [s for s in effort.dictionary.by_schema[full.schema] if s != full
                   and reachable & (1 << effort.dictionary.index[s])]

        def fits(proper):
            return all(effort.learn(head, before | (set(proper) - {head})) <= t
                       for head in (*proper, full))

        assert fits(options), f"No reachable progression for {full.schema.name} at {t}"
        for stage in reversed(options.copy()):
            trial = [s for s in options if s != stage]
            if fits(trial):
                options = trial
        stages.extend(options)
    return tuple(stages)


def repricing(effort, report, row):
    D = sum((s.mean for s in report.task_solutions.values()), F())
    scores = {}
    for name, (rho, c, gamma) in SETTINGS.items():
        params = replace(effort.params, routine_share=rho, comfort_load=c, overload_slope=gamma)
        charges = []
        for s, load in report.step_costs.items():
            reference = report.reference_loads[s]
            assert report.excess_loads[s] == load - reference
            phi = learning_charge(load, reference, params)
            assert phi == charge(params, load, reference)
            charges.append(phi)
        Phi = sum(charges, F())
        scores[name] = Phi, row["n"] + row["r"] + Phi + D
    assert scores["L"][0] == report.Phi == report.total_learn_effort
    return D, scores


def audit(name, effort, dag, t, bounds, units, e3):
    budgets = Budgets(t, {q: bounds[q.name] for q in effort.requests})
    report, row = graph_metrics(effort, dag, budgets, units)
    assert len(report.task_solutions) == len(budgets.target_bounds) == 66
    assert all(sol.worst <= budgets.target_bounds[q] for q, sol in report.task_solutions.items())
    counts = Counter(s["unit"] for s in row["selected_skills"])
    print(f"{name}: t={t}, peak={max(report.step_costs.values())}, " +
          ", ".join(f"{key}={row[key]}" for key in METRICS) + ", exact Hasse covers, 66/66 bounds")
    print(f"  Unit counts {tuple(counts[i] for i in range(1, 8))} vs E3 {e3} ({sum(e3)} symbolic)")

    def show(i):
        s = effort.candidates[i]
        if s == effort.dictionary.full[s.schema]:
            return s.schema.name
        p = effort.dictionary.generators[s][0]
        return f"{s.schema.name} [{p.description}, {len(s.contexts)} entries]"

    for source, targets in row["widest_forks"]:
        print(f"  Widest fork: {show(source)} -> " + "; ".join(map(show, targets)))
    path = row["longest_paths"][0]
    print(f"  Longest cover path ({len(row['longest_paths'])} tied): " + " -> ".join(map(show, path)))
    for stage in row["proper_stages"]:
        i = stage["id"]
        s = effort.candidates[i]
        full = effort.dictionary.full[s.schema]
        savings = [(show(v), edge["raw_saving"]) for edge in row["covers"] for u, v in (edge["edge"],)
                   if u == i]
        print(f"  Stage: {show(i)}, cost={report.step_costs[s]}, reference={report.reference_loads[s]}, "
              f"outgoing savings={savings}, culmination={full.schema.name}, "
              f"budget necessary in this order={stage['budget_necessary']}")
    D, scores = repricing(effort, report, row)
    print(f"  D={D}; " + "; ".join(f"{k}: Phi={p}, J={j}" for k, (p, j) in scores.items()), flush=True)
    return report, row, scores


def check_pool(name, effort, pool, dag, t, bounds, units, e3):
    report, row, scores = audit(name, effort, dag, t, bounds, units, e3)
    # The witness dictionary inherits the ambient indices. Transport the order itself.
    labels = {s: pool.candidates[effort.dictionary.index[s]] for s in dag.vertices}
    assert all(s.schema == p.schema for s, p in labels.items())
    transported = ScopedDAG(pool.dictionary, labels.values(), ((labels[u], labels[v]) for u, v in dag.edges))
    budgets = Budgets(t, {q: bounds[q.name] for q in pool.requests})
    ambient, metrics = graph_metrics(pool, transported, budgets, units)
    for key in METRICS:
        assert row[key] == metrics[key], (name, key)
    for s, p in labels.items():
        assert report.step_costs[s] == ambient.step_costs[p]
        assert report.reference_loads[s] == ambient.reference_loads[p]
    assert [e["raw_saving"] for e in row["covers"]] == [e["raw_saving"] for e in metrics["covers"]]
    worst_means = {q.name: sol.coordinates for q, sol in report.task_solutions.items()}
    assert worst_means == {q.name: sol.coordinates for q, sol in ambient.task_solutions.items()}
    assert repricing(pool, ambient, metrics) == repricing(effort, report, row)
    print(f"  Pool parity: all 66 exact worst/mean pairs, capacities, references, cover marginals and scores",
          flush=True)
    return report, scores


def main():
    syllabus = grade.SYMBOLIC_IN_SCOPE
    e3 = tuple(sum(topic.startswith(f"{i}.") for topic in syllabus) for i in range(1, 8))
    assert sum(e3) == 101
    spec, units = grade.build_with_units()
    domain = grade_domain(spec)
    assert domain.digest == POOL_DIGEST
    assert len({(point[0], stratum) for point, stratum in domain.strata.items()}) == 205
    baseline = UnifiedEffort(synthesize_scopes(observe(spec))[0])
    base_graph = witness(baseline)
    print("Reconstructing the fixed Grade 4 pool and witness certificate", flush=True)
    result = refine(spec, domain, base_graph)
    pool, auto = result.population_effort, result.effort
    bounds = calibration(pool)
    full = UnifiedEffort(ScopeDictionary(auto.observed))
    pool_full = UnifiedEffort(ScopeDictionary(pool.observed))
    full_graph = witness(full)
    upper = max(full.learn(s, full_graph.predecessors(s)) for s in full_graph.vertices)
    full_t = sharp_lower_bound(full, bounds, upper, "Full-only witnesses")
    auto_t = sharp_lower_bound(auto, bounds, upper, "Automatic witnesses")
    assert full_t == sharp_lower_bound(pool_full, bounds, upper, "Full-only pool")
    assert auto_t == sharp_lower_bound(pool, bounds, upper, "Automatic pool")
    print(f"Sharp threshold candidates: full-only={full_t}, automatic={auto_t}", flush=True)
    sharp_graph = witness(auto, rescue_stages(auto, auto_t))
    full_report, full_scores = check_pool("Full-only sharp", full, pool_full, full_graph, full_t, bounds, units, e3)
    sharp_report, _ = check_pool("Automatic sharp", auto, pool, sharp_graph, auto_t, bounds, units, e3)
    assert max(full_report.step_costs.values()) == full_t
    assert max(sharp_report.step_costs.values()) == auto_t
    print(f"Certified sharp thresholds: full-only={full_t}, automatic={auto_t}", flush=True)

    overload_t = full_t + 20
    columns = tuple(width_stage(auto, op, width) for op, width in
                    ((grade.ADD, 4), (grade.SUB, 2), (grade.SUB, 4)))
    division = tuple(s for s in sharp_graph.vertices if s != auto.dictionary.full[s.schema])
    overload = witness(auto, (*columns, *division))
    _, scores = check_pool("Progressive overload", auto, pool, overload, overload_t, bounds, units, e3)
    # The same unsplit order passes at the relaxed cap and its score is independent of t.
    print(f"Overload comparison at t={overload_t}: full-only J_O={full_scores['O'][1]}, "
          f"progressive J_O={scores['O'][1]}, saving={full_scores['O'][1] - scores['O'][1]}", flush=True)

    legacy = {q.name: F(TARGET_BOUNDS[q.name]) for q in baseline.requests}
    base_stages = (fresh_cut(baseline, label(baseline.dictionary, QUOTIENT), 32),
                   fresh_cut(baseline, label(baseline.dictionary, BRING), 128))
    audit("236-input full-only", baseline, base_graph, F(110), legacy, units, e3)
    audit("236-input automatic", baseline, witness(baseline, base_stages), F(95), legacy, units, e3)
    print("PASS: supported culminating Hasse DAGs, certified thresholds and exact pool parity", flush=True)


if __name__ == "__main__":
    main()
