#!/usr/bin/env python3
"""Run the symbolic Grade 4 comparison and export the S1b audit data."""

from collections import Counter
import json
from math import inf
from pathlib import Path
import sys
from time import perf_counter

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from mastery_dag import (
    Budgets, DEFAULT_PARAMS, ObjectiveWeights, ScopeDictionary, ScopedDAG, UnifiedEffort,
    observe, solve_unified_mip, synthesize_scopes, validate_unified_dag,
)
from mastery_dag.optimize import _indices
from mastery_dag.probes import grade4_full

TIGHT = 82
MODERATE = 120
TASK_SLACK = 5
SEARCH_LIMIT = 0.8
RESULTS = Path("/tmp/s1_grade4_results.json")
REGIMES = {
    "full_only_balanced": (False, MODERATE, (1, 1, 1, 1)),
    "auto_tight_balanced": (True, TIGHT, (1, 1, 1, 1)),
    "auto_moderate_balanced": (True, MODERATE, (1, 1, 1, 1)),
    "auto_moderate_fluency": (True, MODERATE, (1, 1, 1, 10)),
    "auto_moderate_compression": (True, MODERATE, (100, 10, 1, 1)),
}
DETAILS = ("auto_tight_balanced", "auto_moderate_balanced", "auto_moderate_fluency")


def attainable(effort, threshold, order):
    """With descending calls and no preparation offers, one sweep closes learning."""
    selected = 0
    for i in order:
        if effort._background_cost(i, selected) <= threshold:
            selected |= 1 << i
    return selected


def seed_dag(effort, threshold):
    """Supply CP-SAT with an attainable starting point from the same dictionary."""
    dictionary = effort.dictionary
    order = sorted(range(len(dictionary.skills)), key=lambda i: (dictionary.skills[i].rho, i))
    reachable = attainable(effort, threshold, order)
    preferred = effort.mask(dictionary.full.values()) & reachable
    selected = preferred
    for request in effort.requests:
        for traces in effort.observed.target_runs[request]:
            routes = []
            for trace in traces:
                if trace.answer is None:
                    continue
                needed = 0
                for frame in trace.attempts:
                    covering = [dictionary.index[s] for s in dictionary.by_schema[frame.candidate]
                                if frame.context in s.contexts
                                and reachable & (1 << dictionary.index[s])]
                    if not covering:
                        break
                    if not any(selected & (1 << i) for i in covering):
                        needed |= 1 << covering[-1]
                else:
                    routes.append(needed)
            if not routes:
                return None
            selected |= min(routes, key=int.bit_count)

    for i in reversed(order):
        if not selected & (1 << i) or effort._background_cost(i, selected) <= threshold:
            continue
        added = reachable & effort._backgrounds[i] & ~selected
        for u in _indices(added):
            without = added ^ (1 << u)
            if effort._background_cost(i, selected | without) <= threshold:
                added = without
        selected |= added

    # A block may share any genuine potential execution or focal credit.
    groups = {i: {i} for i in _indices(selected)}
    for i in groups:
        for j in _indices(effort._backgrounds[i] & selected):
            left, right = groups[i], groups[j]
            if left is not right:
                left.update(right)
                for member in right:
                    groups[member] = left
    blocks = {}
    for i in order:
        if i in groups:
            blocks.setdefault(min(groups[i]), []).append(dictionary.skills[i])
    return ScopedDAG(dictionary, effort.selected(selected),
                     ((u, v) for block in blocks.values() for u, v in zip(block, block[1:])))


def skill_details(effort, report, dag, units, predicates):
    dictionary = effort.dictionary
    ordered = sorted(dag.vertices, key=dictionary.index.__getitem__)
    incoming = {skill: [] for skill in ordered}
    for u, v in sorted(report.covers, key=lambda edge: tuple(map(dictionary.index.__getitem__, edge))):
        incoming[v].append(dictionary.index[u])
    entries = []
    for skill in ordered:
        role = report.roles[skill]
        proper = skill != dictionary.full[skill.schema]
        improves = any(worst < 0 or mean < 0 for worst, mean in role.coordinate_deltas.values())
        primary_role = ("CORE" if role.target_necessary or role.learning_necessary_in_order else
                        "AUGMENTING" if role.non_blocking_augmentation and improves else "REDUNDANT")
        entries.append({
            "id": dictionary.index[skill],
            "operation": skill.schema.operation.name,
            "schema": skill.schema.name,
            "unit": units[skill.schema.operation],
            "scope": "proper" if proper else "full",
            "scope_contexts": len(skill.contexts),
            "applicability_guard": skill.schema.production.guard.name if skill.schema.production.guard else None,
            "predicates": [p.description for p in predicates[skill]] if predicates is not None else
                          ["at least one successful isolated replay (full applicability)"],
            "role": primary_role,
            "target_necessary": role.target_necessary,
            "learning_necessary_in_order": role.learning_necessary_in_order,
            "non_blocking_augmentation": role.non_blocking_augmentation,
            "progressive_stepping_stone": proper and role.learning_necessary_in_order,
            "direct_prerequisites": incoming[skill],
            "learning_effort": str(report.step_costs[skill]),
        })
    return entries


def metrics(effort, budgets, weights, result, units, predicates):
    base = {
        "status": result.status, "proven_optimal": result.proven_optimal,
        "best_bound": result.best_bound, "gap": result.optimality_gap,
        "solve_seconds": round(result.solve_seconds, 4),
        "J": str(result.objective) if result.objective is not None else None,
    }
    dag = result.dag
    if dag is None:
        return base
    report = validate_unified_dag(effort, dag, budgets)
    assert report.admissible and report.covers == dag.edges and report == result.report
    alphas = weights.weights_for(effort.observed)
    task_mean = sum(alphas[q] * solution.mean
                    for q, solution in report.task_solutions.items())
    assert result.objective == (weights.w_V * len(dag.vertices) + weights.w_E * len(report.covers)
                                + weights.w_L * report.total_learn_effort + weights.w_D * task_mean)
    depth = {}
    for skill in sorted(dag.vertices, key=lambda s: len(dag.predecessors(s))):
        depth[skill] = max((depth[u] + 1 for u in dag.predecessors(skill)), default=0)
    # The CP-SAT reconstruction is a disjoint union of chains.
    assert all(sum(u == skill for u, _ in report.covers) <= 1
               and sum(v == skill for _, v in report.covers) <= 1 for skill in dag.vertices)
    entries = skill_details(effort, report, dag, units, predicates)
    return {
        **base, "admissible": True, "vertices": len(dag.vertices), "covers": len(report.covers),
        "depth_edges": max(depth.values(), default=0), "components": len(dag.vertices) - len(report.covers),
        "roles": dict(Counter(row["role"] for row in entries)),
        "proper_subscopes": sum(row["scope"] == "proper" for row in entries),
        "progressive_stepping_stones": sum(row["progressive_stepping_stone"] for row in entries),
        "total_learning_effort": str(report.total_learn_effort), "weighted_task_mean": str(task_mean),
        "tasks": {q.name: {"worst": str(sol.worst), "mean": str(sol.mean)}
                  for q, sol in report.task_solutions.items()},
        "selected_skills": entries,
    }


def show_report(summary):
    print("\nE3 symbolic scope and generated skills")
    print("Unit  Symbolic   Visual F1  Verbal out  Observed  Candidates  Tight  Moderate  Fluency  Compression")
    for row in summary["units"]:
        print("{unit:4}  {symbolic:8}  {visual_f1:10}  {verbal_out:10}  {observed:8}  {candidates:10}"
              "  {tight:5}  {moderate:8}  {fluency:7}  {compression:11}".format(**row))
    totals = {key: sum(row[key] for row in summary["units"])
              for key in summary["units"][0] if key != "unit"}
    print(" All  {symbolic:8}  {visual_f1:10}  {verbal_out:10}  {observed:8}  {candidates:10}"
          "  {tight:5}  {moderate:8}  {fluency:7}  {compression:11}".format(**totals))
    print("\nRegime                           Status      Optimal      Gap    |V|  |E|  Depth  CC  Core  Proper  Steps  Aug  Red  Exact J")
    for name, row in summary["regimes"].items():
        if not row.get("admissible"):
            print(f"{name:32} {row['status']}")
            continue
        roles = row["roles"]
        print(f"{name:32} {row['status']:10} {str(row['proven_optimal']):>7}  {row['gap']:7.2%}"
              f"  {row['vertices']:4} {row['covers']:4} {row['depth_edges']:6} {row['components']:3}"
              f" {roles.get('CORE', 0):5} {row['proper_subscopes']:7} {row['progressive_stepping_stones']:6}"
              f" {roles.get('AUGMENTING', 0):4} {roles.get('REDUNDANT', 0):4}  {row['J']}")
    print(f"\nLearning thresholds are {TIGHT} (tight) and {MODERATE} (moderate).")
    print(f"Full-only at tight t={TIGHT}: {summary['full_only_at_tight']['status']}")
    for name in DETAILS:
        print(f"\n{name} skill and cover audit")
        entries = summary["regimes"][name].get("selected_skills", ())
        for unit in range(1, 8):
            print(f"  Unit {unit}")
            for row in entries:
                if row["unit"] == unit:
                    predecessors = ", ".join(map(str, row["direct_prerequisites"])) or "none"
                    step = ", stepping stone" if row["progressive_stepping_stone"] else ""
                    print(f"    [{row['id']}] {row['operation']} / {row['schema']} "
                          f"({row['scope']}, {row['role']}{step}, {row['scope_contexts']} entries)")
                    print(f"      {row['predicates'][0]} | direct prerequisites {predecessors}")
    for name, row in [*summary["regimes"].items(), ("full_only_at_tight", summary["full_only_at_tight"])]:
        print(f"Timing {name} solve_seconds={row['solve_seconds']:.4f}")
    print(f"Timing total_seconds={summary['total_seconds']:.4f}")


def main():
    start = perf_counter()
    syllabus = ROOT / "docs/research/responses/E3-grade4-math-academy-syllabus.md"
    grade4_full.validate_partition(syllabus.read_text())
    spec, units = grade4_full.build_with_units()
    observed = observe(spec)
    assert all(any(trace.answer is not None for trace in traces)
               for request in spec.requests for traces in observed.target_runs[request])
    dictionary, predicates = synthesize_scopes(observed, DEFAULT_PARAMS)
    full, auto = UnifiedEffort(ScopeDictionary(observed)), UnifiedEffort(dictionary)
    effort_by_auto = {False: full, True: auto}
    settings = dict.fromkeys((uses_auto, t) for uses_auto, t, _ in REGIMES.values())
    seeds = {(uses_auto, t): seed_dag(effort_by_auto[uses_auto], t) for uses_auto, t in settings}
    assert all(seeds.values())
    seed_costs = [
        {q: effort.solve(q, dag.vertices).worst for q in effort.requests}
        for (uses_auto, _), dag in seeds.items() for effort in (effort_by_auto[uses_auto],)
    ]
    bounds = {q: max(cost[q] for cost in seed_costs) + TASK_SLACK for q in spec.requests}
    assert all(value < inf for value in bounds.values())
    runs = {}
    for name, (uses_auto, t, coefficients) in REGIMES.items():
        effort = effort_by_auto[uses_auto]
        budgets, weights = Budgets(t, bounds), ObjectiveWeights(*coefficients)
        result = solve_unified_mip(effort, budgets, weights, deterministic_time_limit=SEARCH_LIMIT,
                                   initial_dag=seeds[uses_auto, t])
        row = metrics(effort, budgets, weights, result, units, predicates if uses_auto else None)
        print(f"Completed {name} {result.status}", flush=True)
        runs[name] = {**row, "learn_budget": t, "weights": list(coefficients)}
    tight_control = solve_unified_mip(full, Budgets(TIGHT, bounds), ObjectiveWeights(1, 1, 1, 1),
                                      deterministic_time_limit=SEARCH_LIMIT)
    control = metrics(full, Budgets(TIGHT, bounds), ObjectiveWeights(1, 1, 1, 1), tight_control, units, None)
    counts = []
    for unit in range(1, 8):
        counts.append({
            "unit": unit,
            **{label: sum(topic.startswith(f"{unit}.") for topic in ids)
               for label, ids in grade4_full.TOPIC_PARTITION.items()},
            "observed": sum(units[s.operation] == unit for s in observed.candidates),
            "candidates": sum(units[s.schema.operation] == unit for s in dictionary.skills),
            **{label: sum(s["unit"] == unit for s in runs[regime].get("selected_skills", ()))
               for label, regime in zip(("tight", "moderate", "fluency", "compression"), tuple(REGIMES)[1:])},
        })
    summary = {
        "topic_partition": {label: sorted(ids, key=lambda topic: tuple(map(int, topic.split("."))))
                            for label, ids in grade4_full.TOPIC_PARTITION.items()},
        "units": counts, "request_count": len(spec.requests),
        "profile_inputs": sum(len(request.profile) for request in spec.requests),
        "effort_params": {key: str(value) for key, value in vars(DEFAULT_PARAMS).items()},
        "target_bounds": {q.name: str(v) for q, v in bounds.items()},
        "task_bound_slack": TASK_SLACK, "search_deterministic_time_limit": SEARCH_LIMIT,
        "regimes": runs, "full_only_at_tight": {**control, "learn_budget": TIGHT},
        "total_seconds": round(perf_counter() - start, 4),
    }
    RESULTS.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    show_report(summary)
    assert all(row.get("admissible") for row in runs.values())
    assert control["status"] == "INFEASIBLE"
    assert any(row["scope"] == "proper" and (row["target_necessary"] or row["learning_necessary_in_order"])
               for row in runs["auto_tight_balanced"]["selected_skills"])
    print(f"Validated S1 results written to {RESULTS}")


if __name__ == "__main__":
    main()
