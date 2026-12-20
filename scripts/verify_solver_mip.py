#!/usr/bin/env python3
"""Compare CP-SAT with exhaustive M5 search and exercise a multi-unit curriculum."""

from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Acquire, Address, Apply, Budgets, Call, Contract, Cue, EffortParams, For, Format,
    Get, Guard, Match, Miss, ObjectiveWeights, Operation, Presentation, Primitive, Production, Ref, Request,
    Return, ScopeDictionary, ScopedDAG, ScopedPreparationRecord, Specification, Storage,
    Theory, UnifiedEffort, Update, combine_specifications, construct_optimal_unified_dag,
    observe, product, solve_unified_mip, synthesize_scopes, validate_unified_dag,
)
from mastery_dag.probes import words
from verify_m3 import PARAMS, REGIMES, WORD_TASKS, make_budgets
from verify_m4a import BALANCED, affine_profile, equal, scope, scoped, word_profile
from verify_m4b import COMPRESSION as VERTICES_ONLY
from verify_m4c import visual_parts
from verify_m5 import integrated_probe, lift_prepared, m4b_fraction, m4b_reciprocal, model, reversed_alignments


def exact_score(effort, dag, report, weights):
    alphas = weights.weights_for(effort.observed)
    return (
        weights.w_V * len(dag.vertices) + weights.w_E * len(report.covers)
        + weights.w_L * report.total_learn_effort
        + weights.w_D * sum(alphas[q] * sol.mean for q, sol in report.task_solutions.items())
    )


def check_incumbent(label, effort, budgets, weights, result):
    equal(f"{label} feasible", result.feasible, True)
    report = validate_unified_dag(effort, result.dag, budgets)
    equal(f"{label} M5 admissibility and covers", (report.admissible, result.dag.edges), (True, report.covers))
    equal(f"{label} fresh report", result.report, report)
    equal(f"{label} exact rational score", result.objective, exact_score(effort, result.dag, report, weights))
    if not isinstance(result.objective, F):
        raise AssertionError(f"{label}: objective must be a Fraction")
    if not (0 <= result.best_bound <= float(result.objective) and 0 <= result.optimality_gap <= 1):
        raise AssertionError(f"{label}: invalid bound or gap {result.best_bound}, {result.optimality_gap}")


def compare(label, effort, budgets, weights, expected):
    reference = construct_optimal_unified_dag(effort, budgets, weights)
    equal(f"{label} reference score", reference.objective, expected)
    result = solve_unified_mip(effort, budgets, weights, allow_near_optimal=False)
    equal(f"{label} scalar agreement", result.objective, reference.objective)
    if expected is None:
        equal(f"{label} infeasibility", (result.status, result.feasible, result.proven_optimal),
              ("INFEASIBLE", False, False))
        equal(f"{label} infeasible result fields", (result.dag, result.report, result.best_bound, result.optimality_gap),
              (None, None, None, None))
    else:
        check_incumbent(label, effort, budgets, weights, result)
        equal(f"{label} optimality", (result.status, result.proven_optimal, result.best_bound, result.optimality_gap),
              ("OPTIMAL", True, float(expected), 0.0))
    print(f"{label} {result.status} {result.objective}")
    return result


def verify_specializations():
    observed = observe(words.build())
    effort = UnifiedEffort(ScopeDictionary(observed), params=PARAMS)
    for (regime, weights), score in zip(REGIMES.items(), (400, 451, 761, 45)):
        compare(f"M3 Word {regime}", effort, make_budgets(observed, 36, WORD_TASKS), weights, score)

    observed, request = affine_profile()
    dictionary, _ = synthesize_scopes(observed)
    effort = UnifiedEffort(dictionary)
    for t, score in ((11, None), (12, 29), (31, 29)):
        compare(f"M4a Affine t={t} balanced", effort, Budgets(t, {request: 4}), BALANCED, score)
    for t, score in ((12, 210), (31, 100)):
        compare(f"M4a Affine t={t} compression", effort, Budgets(t, 4), REGIMES["C"], score)

    observed, encode, decode = word_profile()
    narrow = scope(observed, observed.candidates[0], "constant-letter Encode",
                   lambda z: len(set(z.argument.syntax)) == 1)
    manual = scoped(observed, narrow).dictionary
    automatic, _ = synthesize_scopes(observed)
    equal("M4a-auto Word dictionary size", len(automatic.skills), 5)
    for mode, dictionary in (("manual", manual), ("auto", automatic)):
        effort = UnifiedEffort(dictionary)
        for t in (15, 28):
            compare(f"M4a Word Encode {mode} t={t}", effort, Budgets(t, {encode: 1, decode: 8}), BALANCED, 57)

    effort = lift_prepared(m4b_reciprocal())
    for t, score in ((8, None), (12, 32)):
        compare(f"M4b Reciprocal t={t}", effort, Budgets(t, 7), BALANCED, score)
    effort = lift_prepared(m4b_fraction())
    for t, vertices in ((13, 2), (22, 1)):
        compare(f"M4b Fraction bridge t={t}", effort, Budgets(t, F(3, 2)), BALANCED, 23)
        compare(f"M4b Fraction t={t} vertex-only", effort, Budgets(t, F(3, 2)), VERTICES_ONLY, vertices)

    parts, bridge = visual_parts(False)
    joint = combine_specifications(parts, bridge)
    effort = lift_prepared(joint.effort)
    weights = joint.objective_weights(REGIMES["A"])
    result = compare("M4c Visual augmentation HVR", effort, joint.budgets, weights, 227)
    equal("M4c selected visual skills", {s.schema.name for s in result.dag.vertices}, {"H", "V", "R"})
    h, = (s for s in effort.candidates if s.schema.name == "H")
    direct = ScopedDAG(effort.dictionary, {h})
    report = validate_unified_dag(effort, direct, joint.budgets)
    equal("M4c H baseline", (report.admissible, exact_score(effort, direct, report, weights)), (True, 230))


def verify_integrated():
    dictionary, _, _, pairs = integrated_probe()
    narrow, _, _, model_skill = dictionary.skills
    rescue = ScopedPreparationRecord(narrow, {model_skill}, pairs, 3)
    reverse = ScopedPreparationRecord(model_skill, {narrow}, reversed_alignments(pairs), 4)
    baseline = model(dictionary, rescue)
    reciprocal = model(dictionary, rescue, reverse)
    compare("M5 Integrated rescue C", baseline, Budgets(9, 5), REGIMES["C"], 320)
    compare("M5 Integrated rescue A", baseline, Budgets(9, 5), REGIMES["A"], 161)
    compare("M5 Integrated reciprocal deadlock", reciprocal, Budgets(8, 5), REGIMES["A"], None)
    compare("M5 Integrated reciprocal cycle", reciprocal, Budgets(10, 5), REGIMES["A"], 160)


def curriculum(units, *, topics=3, include_shortcut=True):
    """Repeated addition units with local facts, progressive loops and guarded shortcuts."""
    natural = Format("natural", lambda n: type(n) is int and n >= 0)
    counts = Format("one to four steps", lambda n: type(n) is int and 1 <= n <= 4)
    inputs = product(natural, counts)
    indices = Format("loop indices", lambda xs: type(xs) is tuple)
    traversal = Primitive(Contract("trip indices", counts, indices, lambda n, xs: xs == tuple(range(n))),
                          "wire", lambda n: tuple(range(n)))
    short = Guard("single step", lambda args: args[1] == 1)
    normalize = Primitive(Contract("Read a five-cell chart", natural, natural,
                                   lambda n, y: y == n % 5), "P", lambda n: n % 5)
    operations, requests = [], []
    for unit in range(1, units + 1):
        increment = Contract(f"Add {unit}", natural, natural, lambda n, y, u=unit: y == n + u, rank=0)
        fact = Primitive(increment, "F", lambda n, u=unit: n + u)
        operations.append(Operation(increment, (Production("Recall increment", (Return(Apply(fact, Ref("input"))),)),)))
        for topic in range(1, topics + 1):
            def answer(args, u=unit, k=topic):
                return (args[0] + args[1] * u * k) % 5

            goal = Contract(f"Unit {unit} repeated addition by {topic} groups", inputs, natural,
                            lambda args, y, f=answer: y == f(args), rank=1)
            cue = Cue(goal.name)
            state = Address(Storage("running total", natural))
            start, trips = Get(Ref("input"), 0), Get(Ref("input"), 1)
            actions = tuple(Update(state, Apply(normalize, Call(increment, Access(state))))
                            for _ in range(topic))
            loop = Production("Accumulate", (
                Acquire(state, start), For("step", Apply(traversal, trips), trips, actions),
                Return(Access(state, "take")),
            ), cue=cue)
            jump = Primitive(goal, "F", answer)
            shortcut = Production("One-step shortcut", (
                Match(short, Ref("input"), (Return(Apply(jump, Ref("input"))),), (Miss(),)),
            ), guard=short, cue=cue)
            operations.append(Operation(goal, (loop, shortcut) if include_shortcut else (loop,)))
            requests.append(Request(goal.name, goal, tuple(inputs.represent((seed, n)) for n in (1, 4) for seed in range(5)),
                                    masses=(F(2, 15),) * 5 + (F(1, 15),) * 5))
    observed = observe(Specification(Theory(), Presentation(tuple(operations)), tuple(requests)))
    dictionary, _ = synthesize_scopes(observed)
    return UnifiedEffort(dictionary, params=EffortParams(lam=F(1, 2)))


def verify_component_tradeoffs():
    effort = curriculum(1, topics=2, include_shortcut=False)
    dictionary = ScopeDictionary(effort.observed)
    effort = UnifiedEffort(dictionary, params=effort.params)
    helper, first, second = effort.candidates
    bounds = dict(zip(effort.requests, (11, 19)))
    loose = Budgets(47, bounds)
    selected = {helper, first, second}
    savings = [effort.learn(s) - effort.learn(s, {helper}) for s in (first, second)]
    equal("two strict savings from one shared helper", savings, [8, 16])

    expensive = ObjectiveWeights(1, 17, 1, 0)
    result = compare("Optional merge with expensive covers", effort, loose, expensive, 80)
    equal("both learning savings cost more to connect", (result.dag.vertices, result.dag.edges), (selected, set()))
    large = 1 << 54
    result = compare("One-unit edge decision above double precision", effort, loose,
                     ObjectiveWeights(large, 17, 1, 0), 3 * large + 77)
    equal("one-unit penalty keeps the DAG disconnected", result.dag.edges, set())

    tight = Budgets(31, bounds)
    cheap = ObjectiveWeights(10, 2, 1, 0)
    result = compare("Two targets sharing one required helper", effort, tight, cheap, 87)
    equal("one component with one shared helper", (result.dag.vertices, len(result.dag.edges)), (selected, 2))
    equal("both targets receive the helper", all(helper in result.dag.predecessors(s) for s in (first, second)), True)


def verify_rational_scaling():
    observed, request = affine_profile()
    dictionary, _ = synthesize_scopes(observed)
    effort = UnifiedEffort(dictionary)
    budgets = Budgets(12, 4)
    weights = ObjectiveWeights(F(2, 7), F(3, 11), F(5, 13), F(7, 17), {request: F(11, 19)})
    score = 2 * weights.w_V + weights.w_E + 22 * weights.w_L + F(44, 19) * weights.w_D
    compare("Rational objective and task weights", effort, budgets, weights, score)

    # A large common factor cancels, while incompatible scales get a clear error.
    large = 10**30
    compare("Large reducible integer scale", effort, budgets, ObjectiveWeights(large, large, 0, 0), 3 * large)
    try:
        solve_unified_mip(effort, budgets, ObjectiveWeights(large, 1, 0, 0))
    except OverflowError:
        pass
    else:
        raise AssertionError("CP-SAT accepted an out-of-range exact scale")

    stopped = solve_unified_mip(effort, budgets, weights, time_limit_seconds=1e-9)
    equal("cutoff before search", (stopped.status, stopped.feasible, stopped.proven_optimal, stopped.dag),
          ("UNKNOWN", False, False, None))


def verify_scale():
    start = perf_counter()
    effort = curriculum(16)
    equal("scale dictionary", len(effort.candidates), 160)
    equal("scale tasks and empty offers", (len(effort.requests), effort.preparation.records), (48, ()))
    equal("scale acyclic sparse help and task supports",
          (effort.is_acyclic(), max(m.bit_count() for m in effort.helpers),
           max(m.bit_count() for m in effort.supports)), (True, 2, 4))
    bounds = {q: (12, 20, 28)[i % 3] for i, q in enumerate(effort.requests)}
    alphas = {q: (F(1), F(3, 2), F(5, 4))[i % 3] for i, q in enumerate(effort.requests)}
    weights = ObjectiveWeights(4, 3, 1, 3, alphas)
    budgets = Budgets(32, bounds)
    result = solve_unified_mip(effort, budgets, weights, time_limit_seconds=15)
    elapsed = perf_counter() - start
    check_incumbent("160-skill curriculum", effort, budgets, weights, result)
    equal("scale selected shortcut", any(s.schema.name == "One-step shortcut" for s in result.dag.vertices), True)
    equal("scale selected progressive scope",
          any(s != effort.dictionary.full[s.schema] for s in result.dag.vertices), True)
    equal("scale shared helper", any(
        s.schema.name == "Recall increment" and sum(s in result.dag.predecessors(t) for t in result.dag.vertices) >= 2
        for s in result.dag.vertices
    ), True)
    if elapsed >= 30:
        raise AssertionError(f"160-skill curriculum took {elapsed:.3f}s, expected under 30s")
    print(f"Scale {len(effort.candidates)} candidates, {len(result.dag.vertices)} selected, "
          f"{len(result.dag.edges)} covers, {result.status}, objective {result.objective}, "
          f"bound {result.best_bound:.9g}, gap {result.optimality_gap:.3%}")
    print(f"Scale timing {result.solve_seconds:.3f}s solver call, {elapsed:.3f}s including fixture", file=sys.stderr)


def main():
    verify_specializations()
    verify_integrated()
    verify_component_tradeoffs()
    verify_rational_scaling()
    verify_scale()
    print("M5 CP-SAT verification passed.")


if __name__ == "__main__":
    main()
