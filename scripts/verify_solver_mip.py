#!/usr/bin/env python3
"""Compare CP-SAT with exhaustive M5 search and exercise a multi-unit curriculum."""

from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Acquire, Address, Alignment, Apply, Bind, Budgets, Call, Choose, Contract, Cue, EffortParams, For, Format,
    Get, Guard, Literal, Match, Miss, ObjectiveWeights, Operation, Presentation, Primitive, Production, Ref, Release, Request,
    Return, ScopeDictionary, ScopedDAG, ScopedPreparationRecord, Specification, Storage,
    Theory, UnifiedEffort, Update, combine_specifications, construct_optimal_unified_dag,
    observe, product, replay, solve_unified_mip, synthesize_scopes, validate_unified_dag,
    verify_unified_infeasibility_certificate,
)
from mastery_dag.probes import arithmetic, words
from verify_m3 import ARITHMETIC_TASKS, PARAMS, REGIMES, WORD_TASKS, make_budgets
from verify_m4a import BALANCED, affine_profile, count_carries, equal, exhaustive, scope, scoped, subsets, word_profile
from verify_m4a_auto import identity_contract, identity_observations, new_context
from verify_m4b import COMPRESSION as VERTICES_ONLY
from verify_m4c import additive_parts, copy_parts, cue_parts, instance, joint, parity_parts, visual_parts
from verify_m5 import (
    integrated_probe, lift_prepared, m4b_fraction, m4b_reciprocal, model, reversed_alignments, tamper,
)
from verify_s1_revisions import audit, offer_fixture


def exact_score(effort, dag, report, weights):
    alphas = weights.weights_for(effort.observed)
    return (
        weights.w_V * len(dag.vertices) + weights.w_R * len(dag.transitive_closure)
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
    if not (0 <= result.best_bound <= result.objective and 0 <= result.optimality_gap <= 1):
        raise AssertionError(f"{label}: invalid bound or gap {result.best_bound}, {result.optimality_gap}")


def compare(label, effort, budgets, weights, expected, **options):
    reference = construct_optimal_unified_dag(effort, budgets, weights)
    equal(f"{label} reference score", reference.objective, expected)
    if len(effort.candidates) <= 5:
        equal(f"{label} independent order enumeration", exhaustive(effort, budgets, weights)[-1], reference.key)
    if expected is None:
        equal(f"{label} exhaustive certificate",
              verify_unified_infeasibility_certificate(effort, budgets, reference.certificate), True)
    for pricing in ("table", "trace"):
        result = solve_unified_mip(effort, budgets, weights, allow_near_optimal=False, full_key=True,
                                   pricing=pricing, **options)
        equal(f"{label} {pricing} scalar agreement", result.objective, reference.objective)
        equal(f"{label} {pricing} canonical key", result.key, reference.key)
        equal(f"{label} {pricing} full-key proof", result.proven_full_key, expected is not None)
        if expected is None:
            equal(f"{label} infeasibility", (result.status, result.feasible, result.proven_optimal),
                  ("INFEASIBLE", False, False))
            equal(f"{label} infeasible result fields", (result.dag, result.report, result.best_bound, result.optimality_gap),
                  (None, None, None, None))
        else:
            check_incumbent(label, effort, budgets, weights, result)
            equal(f"{label} optimality", (result.status, result.proven_optimal, result.best_bound, result.optimality_gap),
                  ("OPTIMAL", True, expected, 0))
        print(f"{label} {pricing} {result.status} {result.key}")
    return result


def verify_specializations():
    observed = observe(words.build())
    effort = UnifiedEffort(ScopeDictionary(observed), params=PARAMS)
    for (regime, weights), score in zip(REGIMES.items(), (400, 451, 761, 45)):
        compare(f"M3 Word {regime}", effort, make_budgets(observed, 36, WORD_TASKS), weights, score)

    observed = observe(arithmetic.build())
    effort = UnifiedEffort(ScopeDictionary(observed), params=PARAMS)
    for (regime, weights), score in zip(REGIMES.items(), (2080, 2372, 6877, 295)):
        compare(f"M3 Arithmetic {regime}", effort, make_budgets(observed, 60, ARITHMETIC_TASKS), weights, score)

    observed, request = affine_profile()
    dictionary, _ = synthesize_scopes(observed)
    effort = UnifiedEffort(dictionary)
    schema, = observed.candidates
    manual = scoped(observed, scope(observed, schema, "short affine",
                                    lambda z: z.argument.syntax[1] == 1)).dictionary
    for t, score in ((10, None), (11, F(111, 4)), (12, F(111, 4)), (31, F(111, 4))):
        compare(f"M4a Affine manual t={t}", UnifiedEffort(manual), Budgets(t, 4), BALANCED, score)
    for t, score in ((10, None), (11, F(111, 4)), (12, F(111, 4)), (31, F(111, 4))):
        compare(f"M4a Affine t={t} balanced", effort, Budgets(t, {request: 4}), BALANCED, score)
    for t, score in ((11, 210), (31, 100)):
        compare(f"M4a Affine t={t} compression", effort, Budgets(t, 4), REGIMES["C"], score)

    observed, encode, decode = word_profile()
    narrow = scope(observed, observed.candidates[0], "constant-letter Encode",
                   lambda z: len(set(z.argument.syntax)) == 1)
    manual = scoped(observed, narrow).dictionary
    automatic, _ = synthesize_scopes(observed)
    equal("M4a-auto Word dictionary size", len(automatic.skills), 5)
    for t, score in ((15, None), (17, None), (28, 58)):
        compare(f"M4a Word full-only t={t}", UnifiedEffort(ScopeDictionary(observed)),
                Budgets(t, {encode: 1, decode: 8}), BALANCED, score)
    for mode, dictionary in (("manual", manual), ("auto", automatic)):
        effort = UnifiedEffort(dictionary)
        for t, score in ((15, None), (17, F(235, 4)), (28, 58)):
            compare(f"M4a Word Encode {mode} t={t}", effort, Budgets(t, {encode: 1, decode: 8}), BALANCED, score)

    effort = lift_prepared(m4b_reciprocal())
    for t, score in ((8, None), (10, 32), (12, 32)):
        compare(f"M4b Reciprocal t={t}", effort, Budgets(t, 7), BALANCED, score)
    effort = lift_prepared(m4b_fraction())
    for t, vertices in ((13, 2), (22, 1)):
        compare(f"M4b Fraction bridge t={t}", effort, Budgets(t, F(3, 2)), BALANCED, 23)
        compare(f"M4b Fraction t={t} vertex-only", effort, Budgets(t, F(3, 2)), VERTICES_ONLY, vertices)

    for costly in (False, True):
        parts, bridge = visual_parts(costly)
        joint = combine_specifications(parts, bridge)
        effort = lift_prepared(joint.effort)
        for (regime, weights), score in zip(REGIMES.items(), (100, 110, 230 if costly else 227, 10)):
            result = compare(f"M4c Visual costly={costly} {regime}", effort, joint.budgets,
                             joint.objective_weights(weights), score)
            expected = {"H", "V", "R"} if not costly and regime == "A" else {"H"}
            equal("M4c selected visual skills", {s.schema.name for s in result.dag.vertices}, expected)


def verify_integrated():
    dictionary, _, _, pairs = integrated_probe()
    narrow, _, _, model_skill = dictionary.skills
    rescue = ScopedPreparationRecord(narrow, {model_skill}, pairs, 3)
    reverse = ScopedPreparationRecord(model_skill, {narrow}, reversed_alignments(pairs), 4)
    baseline = model(dictionary, rescue)
    reciprocal = model(dictionary, rescue, reverse)
    compare("M5 Integrated rescue C", baseline, Budgets(9, 5), REGIMES["C"], 330)
    compare("M5 Integrated rescue A", baseline, Budgets(9, 5), REGIMES["A"], F(655, 4))
    compare("M5 Integrated rescue without offers", UnifiedEffort(dictionary, params=baseline.params),
            Budgets(9, 5), REGIMES["C"], None)
    compare("M5 Integrated rescue with full labels", UnifiedEffort(ScopeDictionary(baseline.observed),
                                                                  params=baseline.params),
            Budgets(9, 5), REGIMES["C"], None)
    compare("M5 Integrated reciprocal deadlock", reciprocal, Budgets(8, 5), REGIMES["A"], None)
    cert = construct_optimal_unified_dag(reciprocal, Budgets(8, 5), REGIMES["A"]).certificate
    equal("Tampered deadlock certificate is rejected", verify_unified_infeasibility_certificate(
        reciprocal, Budgets(8, 5), replace(cert, root=tamper(cert.root))), False)
    compare("M5 Integrated reciprocal cycle", reciprocal, Budgets(10, 5), REGIMES["A"], F(643, 4))
    _, broad, visual, _ = dictionary.skills
    extra = ScopedDAG(dictionary, dictionary.skills, {(narrow, broad), (narrow, model_skill), (model_skill, visual)})
    report = validate_unified_dag(reciprocal, extra, Budgets(10, 5))
    equal("Reciprocal augmentation", (report.admissible, exact_score(reciprocal, extra, report, REGIMES["A"])),
          (True, F(651, 4)))
    saturated = model(dictionary, rescue, ScopedPreparationRecord(narrow, {model_skill}, pairs, 100))
    budgets = Budgets(9, 5)
    reference = exhaustive(saturated, budgets, BALANCED)[-1]
    compare("M5 saturated offers", saturated, budgets, BALANCED, reference[0])
    verify_mask_prices(saturated)
    verify_mask_prices(reciprocal)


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
    score = 2 * weights.w_V + weights.w_R + F(83, 4) * weights.w_L + F(44, 19) * weights.w_D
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

    incompatible = UnifiedEffort(dictionary, params=EffortParams(p=F(1, 2), procedural_residual=F(1, 2**60 + 1)))
    try:
        solve_unified_mip(incompatible, Budgets(100, 100), BALANCED, pricing="trace")
    except OverflowError:
        pass
    else:
        raise AssertionError("CP-SAT accepted overflowing product prices")

    op = identity_contract("Sentinel range")
    edit = Primitive(op, "P", lambda x: x)
    observed, _ = identity_observations(op, (Production(op.name, (Return(Apply(edit, Ref("input"))),)),), (1,))
    params = EffortParams(p=(1 << 62) - 2, d_W=1, d_R=1, lam=0, procedural_residual=1)
    sentinel = UnifiedEffort(ScopeDictionary(observed), params=params)
    try:
        solve_unified_mip(sentinel, Budgets(1 << 62, 1 << 62), BALANCED, pricing="trace")
    except OverflowError:
        pass
    else:
        raise AssertionError("CP-SAT accepted an overflowing illegal-route sentinel")

    stopped = solve_unified_mip(effort, budgets, weights, time_limit_seconds=1e-9)
    equal("cutoff before search", (stopped.status, stopped.feasible, stopped.proven_optimal, stopped.dag),
          ("UNKNOWN", False, False, None))


def verify_mask_prices(effort, extra_traces=()):
    """Pin each projected mask and compare exact replay and learning circuits."""
    from ortools.sat.python import cp_model

    from mastery_dag._mip_traces import TracePrices

    skills = effort.candidates
    budgets = Budgets(1000, 1000)
    for mastered in subsets(skills):
        cp = cp_model.CpModel()
        bits = [cp.NewBoolVar(f"mastered_{i}") for i in range(len(skills))]
        for s, bit in zip(skills, bits):
            cp.Add(bit == int(s in mastered))
        compiled = TracePrices(cp, effort, budgets, BALANCED, bits, effort.mask(skills))
        active = dict(enumerate(bits))
        checks = []
        for trace in (*extra_traces, *(t for h in effort.observed.candidates
                                       for replays in effort.observed.replays[h].values() for t in replays)):
            expression, _ = compiled._work(trace, active)
            checks.append((expression, effort.work(trace, mastered)[0]))
        for s in skills:
            if s in mastered:
                continue
            proper = {i: bit for i, bit in active.items()
                      if skills[i].schema == s.schema and skills[i].contexts < s.contexts}
            credit = compiled._credit(s, active)
            for z, traces in effort.observed.replays[s.schema].items():
                if z not in s.contexts:
                    continue
                for trace in traces:
                    prompted, upper = compiled._work(trace, active, proper)
                    automatic, auto_upper = compiled._work(trace, {**active, effort.dictionary.index[s]: 1})
                    final = compiled._extreme([automatic, prompted - credit], max(upper, auto_upper), maximum=True)
                    checks.append((final, effort.prepared_work(s, trace, mastered)))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 1
        equal("Pinned circuit solved", solver.Solve(cp), cp_model.OPTIMAL)
        for expression, expected in checks:
            equal("Exact price on pinned mask", F(solver.Value(expression)) / compiled.scale, expected)


def verify_transfer_cases():
    observed, _ = affine_profile()
    schema, = observed.candidates
    seed = scope(observed, schema, "seed zero only", lambda z: z.argument.syntax == (0, 1))
    params = EffortParams(p=F(1, 2), w=F(3, 2), procedural_residual=F(1, 4))
    effort = UnifiedEffort(scoped(observed, seed).dictionary, params=params)
    full = effort.dictionary.full[schema]
    equal("Exact eighths full certification", effort.learn(full, {seed}), F(55, 8))
    verify_mask_prices(effort)
    compare("Affine eighths pricing", effort, Budgets(7, F(5, 2)), BALANCED, F(147, 8))

    operation = identity_contract("Eight measured trips")
    indices = Format("Length-bound indices", lambda xs: isinstance(xs, tuple))
    traversal = Primitive(Contract("indices", operation.input, indices, lambda n, xs: xs == tuple(range(n))),
                          "wire", lambda n: tuple(range(n)))
    x = Ref("input")
    observed, _ = identity_observations(operation, (Production(operation.name, (
        For("trip", Apply(traversal, x), x, ()), Return(x),
    )),), range(1, 9))
    dictionary, _ = synthesize_scopes(observed)
    result = compare("Eight measured trips with dyadic cuts", UnifiedEffort(dictionary), Budgets(9, 1), BALANCED, 9)
    _, n, r, L, D, e, V, _ = result.key
    equal("Eight-trip exact metrics and first stage", ((n, e, r, L, D, result.objective), len(dictionary.skills[V[0]].contexts)),
          ((2, 1, 1, 5, 1, 9), 1))

    request = arithmetic.request(arithmetic.ADD, ("12", "26"), ("47", "86"), ("312", "126"))
    observed = observe(replace(arithmetic.build(), requests=(request,)))
    _, add = observed.candidates
    width = scope(observed, add, "width at most two", lambda z: max(map(len, z.argument.syntax)) <= 2)
    zero = scope(observed, add, "zero outgoing carries", lambda z: count_carries(z.argument.syntax) == 0)
    effort = UnifiedEffort(scoped(observed, width, zero).dictionary)
    verify_mask_prices(effort)
    compare("Mental Add overlapping scopes", effort, Budgets(13, 12), BALANCED,
            exhaustive(effort, Budgets(13, 12), BALANCED)[-1][0])

    operation = identity_contract("Applicability and tied peaks")
    applicable = Guard("accepted input", lambda n: n < 4)
    edit = Primitive(operation, "P", lambda n: n)
    shared, private = Address(Storage("shared", operation.output)), Address(Storage("private", operation.output, private=True))
    body = (
        Acquire(shared, x), Release(shared),
        For("trip", Literal((0, 1)), Literal(2), (
            Acquire(private, x), Bind("edit", Apply(edit, x)), Release(private),
        )),
        Match(applicable, x, (Return(x),), (Miss(),)),
    )
    observed, _ = identity_observations(operation, (
        Production("Guarded method", body, guard=applicable), Production("Fallback", (Return(x),)),
    ), (1, 2, 3, 4))
    schema, = (h for h in observed.candidates if h.name == "Guarded method")
    left = scope(observed, schema, "left and middle", lambda z: z.argument.syntax <= 2)
    right = scope(observed, schema, "middle and right", lambda z: z.argument.syntax >= 2)
    effort = UnifiedEffort(scoped(observed, left, right).dictionary)
    miss, = replay(observed.space, schema, new_context(operation, 4))
    verify_mask_prices(effort, (miss,))
    compare("Tied peaks and miss with overlapping scopes", effort, Budgets(10, 10), BALANCED,
            exhaustive(effort, Budgets(10, 10), BALANCED)[-1][0])


def verify_alternative_replays():
    operation = identity_contract("Variable traversal")
    x = Ref("input")
    choices = Format("Traversal choices", lambda xs: isinstance(xs, tuple))
    traversal = Primitive(Contract("Variable length", operation.input, choices, lambda n, xs: True),
                          "wire", lambda n: ((),) if n == 1 else ((), (0, 1, 2)))
    edit = Primitive(operation, "P", lambda n: n)
    observed, _ = identity_observations(operation, (Production(operation.name, (
        For("trip", Choose(Apply(traversal, x)), Literal(3), (Bind("edited", Apply(edit, x)),)),
        Return(x),
    )),), (1, 2))
    schema, = observed.candidates
    for name, transform in (("original", tuple), ("permuted", lambda ts: ts[::-1]),
                            ("duplicated", lambda ts: ts + ts)):
        replays = {z: transform(traces) for z, traces in observed.replays[schema].items()}
        current = replace(observed, replays={schema: replays})
        dictionary, _ = synthesize_scopes(current)
        effort = UnifiedEffort(dictionary)
        verify_mask_prices(effort)
        compare(f"Variable traversal {name} replays", effort, Budgets(1, 1), BALANCED, 3)

    flag = Format("flag", lambda x: type(x) is bool)
    branch = Contract("Choose a branch", flag, flag, lambda _, y: type(y) is bool, rank=0)
    goal = Contract("Return a flag", flag, flag, lambda _, y: y is True, rank=1)

    def hold(count):
        slots = tuple(Address(Storage(f"private {i}", flag, private=True)) for i in range(count))
        return (*(Acquire(slot, Literal(True)) for slot in slots), *(Release(slot) for slot in slots))

    parent = Production("return true", (
        Match(Guard("true branch", bool), Call(branch, x), (), hold(3)), Return(Literal(True)),
    ))
    alternatives = (
        Production("expensive branch", (*hold(2), Return(Literal(True)))),
        Production("cheap branch", (Return(Literal(False)),)),
    )
    request = Request("true", goal, (flag.represent(False),))
    observed = observe(Specification(Theory(), Presentation(
        (Operation(goal, (parent,)), Operation(branch, alternatives)),
    ), (request,)))
    dictionary = ScopeDictionary(observed)
    target, _, cheap = dictionary.skills
    offer = ScopedPreparationRecord(target, {cheap}, (Alignment(True, True, bool, bool),), 5)
    effort = model(dictionary, offer)
    verify_mask_prices(effort)
    equal("Offer floor stays with its replay", effort.learn(target, {cheap}), 6)
    compare("Crossing replay minima with same-replay floor", effort, Budgets(5, 2), BALANCED, None)
    budgets = Budgets(6, 2)
    compare("Crossing replay minima at threshold", effort, budgets, BALANCED,
            exhaustive(effort, budgets, BALANCED)[-1][0])


def verify_joint_cases():
    for name, parts, weights in (
        ("parity", parity_parts(6, 6, 1), REGIMES["L"]),
        ("loose cue", cue_parts(4), REGIMES["A"]),
        ("tight cue", cue_parts(1), REGIMES["A"]),
        ("Boolean copy", copy_parts(), REGIMES["C"]),
    ):
        _, combined = joint(parts)
        for i, oracle in enumerate((*map(instance, parts), combined)):
            effort = lift_prepared(oracle.effort)
            local_weights = replace(weights, task_weights=oracle.alphas)
            key = min((oracle.key(local_weights, row) for row in oracle.rows), default=None)
            result = compare(f"M4c {name} domain {i}", effort, oracle.budgets, local_weights,
                             key[0] if key is not None else None)
            equal("Independent M4c oracle full key", result.key, key)
    combined, oracle = joint(additive_parts())
    for (name, weights), score in zip(REGIMES.items(), (500, 557, 897, 51)):
        compare(f"M4c combined Word and fixed point {name}", lift_prepared(oracle.effort),
                oracle.budgets, combined.objective_weights(weights), score)


def verify_scale():
    start = perf_counter()
    effort = curriculum(16)
    equal("scale dictionary", len(effort.candidates), 160)
    equal("scale tasks and empty offers", (len(effort.requests), effort.preparation.records), (48, ()))
    equal("scale acyclic sparse help and task supports",
          (effort.is_acyclic(), max(m.bit_count() for m in effort.helpers),
           max(m.bit_count() for m in effort.supports)), (True, 2, 4))
    def policy(domain):
        bounds = {q: (12, 20, 28)[i % 3] for i, q in enumerate(domain.requests)}
        alphas = {q: (F(1), F(3, 2), F(5, 4))[i % 3] for i, q in enumerate(domain.requests)}
        return Budgets(32, bounds), ObjectiveWeights(4, 3, 1, 3, alphas)

    unit = curriculum(1)
    reference = construct_optimal_unified_dag(unit, *policy(unit))
    one = compare("Scale one-unit canonical key", unit, *policy(unit), reference.objective)
    equal("exhaustive single-unit optimum", one.key[-2:],
          ((0, 2, 5, 6, 7, 8, 9), ((0, 2), (0, 5), (0, 7), (7, 8))))
    budgets, weights = policy(effort)
    vertices, edges = one.key[-2:]
    union = ScopedDAG(
        effort.dictionary, (effort.candidates[10 * i + s] for i in range(16) for s in vertices),
        ((effort.candidates[10 * i + u], effort.candidates[10 * i + s])
         for i in range(16) for u, s in edges),
    )
    report = validate_unified_dag(effort, union, budgets)
    equal("independent disjoint-union certificate", (report.admissible, exact_score(effort, union, report, weights)),
          (True, 3822))
    for pricing in ("table", "trace"):
        result = solve_unified_mip(effort, budgets, weights, time_limit_seconds=15, pricing=pricing)
        check_incumbent(f"160-skill curriculum {pricing}", effort, budgets, weights, result)
        equal(f"160-skill {pricing} exact objective and proof", (result.objective, result.proven_optimal), (3822, True))
    elapsed = perf_counter() - start
    check_incumbent("160-skill curriculum", effort, budgets, weights, result)
    equal("scale exact coordinates", (result.key[1], result.key[5], result.key[2], *result.key[3:5],
                                      result.objective), (112, 64, 80, 1648, F(1486, 3), 3822))
    equal("scale proof", result.proven_optimal, True)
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
          f"bound {float(result.best_bound):.9g}, gap {float(result.optimality_gap):.3%}")
    print(f"Scale timing {result.solve_seconds:.3f}s solver call, {elapsed:.3f}s including fixture", file=sys.stderr)


def verify_closure_separation():
    from ortools.sat.python import cp_model

    from mastery_dag.solver_mip import _separate_closure

    model = cp_model.CpModel()
    arcs = ((0, 1), (0, 2), (1, 2), (2, 3))
    pairs = (*arcs, (0, 3), (1, 3))
    covers = {edge: model.NewBoolVar("") for edge in arcs}
    ancestors = {edge: model.NewBoolVar("") for edge in pairs}
    # One relaxed assignment includes a shortcut parallel to 0→1→2
    # and claims 1→3 even though the only bridge to 3 is absent.
    chosen = {(0, 1), (1, 2), (0, 2)}
    claimed = chosen | {(1, 3)}
    equal("separate redundant and spurious pairs",
          _separate_closure(model, covers, ancestors, chosen, claimed, 4), (0, 1, 1))
    equal("separate missing path",
          _separate_closure(model, covers, ancestors, chosen - {(0, 2)}, {(0, 1), (1, 2)}, 4),
          (1, 0, 0))
    model.Add(covers[0, 1] == 1)
    model.Add(covers[1, 2] == 1)
    model.Add(covers[2, 3] == 0)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    equal("closure cuts leave a solution", solver.Solve(model), cp_model.OPTIMAL)
    equal("closure cuts repair the assignment",
          (solver.Value(covers[0, 2]), solver.Value(ancestors[1, 3]), solver.Value(ancestors[0, 2])),
          (0, 0, 1))


def verify_direct_pricing_and_structure():
    # Conjunctive credit and a reciprocal offer give a cyclic support. The
    # required diamond must survive with the same key under either encoding.
    effort, labels = offer_fixture(
        {"D0": 1, "A": 2, "B": 2, "C": 3, "Z": 1},
        (("A", ("D0",), 1), ("B", ("D0",), 1), ("C", ("A", "B"), F(5, 2)),
         ("D0", ("C",), 1)),
    )
    reference = construct_optimal_unified_dag(effort, Budgets(1, 1), BALANCED)
    expected = {(labels[x], labels[y]) for x, y in (("D0", "A"), ("D0", "B"), ("A", "C"), ("B", "C"))}
    for closure in ("sparse", "lazy"):
        result = compare(f"Diamond {closure}", effort, Budgets(1, 1), BALANCED,
                         reference.objective, closure=closure)
        dag = result.dag
        audit(effort, dag, Budgets(1, 1))
        equal("diamond shape and isolates",
              (dag.edges, len(dag.transitive_closure), len(dag.ideals()), result.report.unsupported_covers),
              (expected, 5, 12, ()))
        depth = {}
        for s in sorted(dag.vertices, key=lambda s: len(dag.predecessors(s))):
            depth[s] = max((depth[u] + 1 for u, v in dag.edges if v == s), default=0)
        equal("diamond depth", max(depth.values()), 2)
        equal("conjunctive credit stops at the automatic floor",
              (effort.learn(labels["C"], {labels["A"]}),
               result.report.step_costs[labels["C"]]), (3, 1))

    observed, request = affine_profile()
    dictionary, _ = synthesize_scopes(observed)
    effort = UnifiedEffort(dictionary)
    trace = next(traces[0] for context, traces in observed.replays[effort.candidates[-1].schema].items()
                 if context.argument.syntax[1] == 8)
    loads = [shared + len(live) for shared, live in effort._scoped._trace(trace).loads]
    equal("affine replay has tied peak loads", loads.count(max(loads)) > 1, True)
    compare("Tied peak trace", effort, Budgets(12, 4), BALANCED, F(111, 4))

    spec = arithmetic.build()
    request = next(q for q in spec.requests if q.operation == arithmetic.COMPARE)
    observed = observe(replace(spec, requests=(request,)))
    guarded = UnifiedEffort(ScopeDictionary(observed), params=PARAMS)
    equal("guard miss with an accepted route exists",
          any(trace.answer is not None and any(f.outcome == "miss" for f in trace.attempts)
              for traces in observed.target_runs[request] for trace in traces), True)
    compare("Guard misses and direct pricing", guarded, Budgets(60, 11), REGIMES["A"], 341)

    # Distinct but substitutable preparations give zero marginal when both
    # covers are present. Verify the cut at that mask and a valid nearby mask.
    from ortools.sat.python import cp_model
    from mastery_dag.solver_mip import _separate_marginals

    effort, labels = offer_fixture({"A": 1, "B": 1, "C": 2},
                                   (("C", ("A",), 1), ("C", ("B",), 1)))
    result = compare("Substitute trace pricing at zero pair, learning and task prices",
                     effort, Budgets(1, 1), ObjectiveWeights(1, 0, 0, 0), 3, closure="lazy")
    equal("only one substitute can be a cover",
          result.dag.edges, {(labels["A"], labels["C"])})
    model = cp_model.CpModel()
    incoming = {(u, 2): model.NewBoolVar("") for u in (0, 1)}
    ancestry = {(u, 2): model.NewBoolVar("") for u in (0, 1)}
    equal("two zero marginals separated in one batch",
          _separate_marginals(model, effort, incoming, ancestry, set(incoming), set(ancestry),
                              effort.order_support), 2)
    for pair, cover in incoming.items():
        model.Add(cover == ancestry[pair])
    model.Add(sum(incoming.values()) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    equal("the zero-marginal cuts preserve an adjacent valid mask", solver.Solve(model), cp_model.OPTIMAL)
    equal("the original two-cover mask is excluded", sum(map(solver.Value, incoming.values())), 1)
    bad = ScopedDAG(effort.dictionary, labels.values(), {(labels["A"], labels["C"]), (labels["B"], labels["C"])})
    reject_seed(effort, Budgets(1, 1), BALANCED, bad)

    # A selected proper stage always needs literal culmination, even when
    # the other skills can already answer every terminal request.
    effort = curriculum(1)
    full = set(effort.dictionary.full.values())
    stage = next(s for s in effort.candidates if s not in full)
    loose = Budgets(100, 100)
    invalid = ScopedDAG(effort.dictionary, full | {stage})
    report = validate_unified_dag(effort, invalid, loose)
    equal("parallel stage passes budgets but fails F",
          (report.budget_feasible, report.admissible, bool(report.non_preceding_stages)), (True, False, True))
    reject_seed(effort, loose, BALANCED, invalid)

    long = scope(effort.observed, stage.schema, "four-step entries only",
                 lambda ctx: ctx.argument.syntax[1] == 4)
    effort = UnifiedEffort(scoped(effort.observed, long).dictionary, params=effort.params)
    partial = next(s for s in effort.candidates if s != effort.dictionary.full[s.schema])
    missing_full = (set(effort.dictionary.full.values()) - {effort.dictionary.full[partial.schema]}) | {partial}
    invalid = ScopedDAG(effort.dictionary, missing_full)
    report = validate_unified_dag(effort, invalid, loose)
    equal("scope gaming passes tasks and step budgets but lacks full certification",
          (report.budget_feasible, report.admissible, report.missing_culminations),
          (True, False, ((partial, effort.dictionary.full[partial.schema]),)))
    reject_seed(effort, loose, BALANCED, invalid)


def reject_seed(effort, budgets, weights, dag):
    try:
        solve_unified_mip(effort, budgets, weights, initial_dag=dag)
    except ValueError:
        return
    raise AssertionError("An invalid seed was accepted")


def verify_cutoff_with_seed():
    effort = curriculum(1, topics=2, include_shortcut=False)
    effort = UnifiedEffort(ScopeDictionary(effort.observed), params=effort.params)
    limits = Budgets(47, dict(zip(effort.requests, (11, 19))))
    weights = ObjectiveWeights(1, 17, 1, 0)
    helper, first, second = effort.candidates
    seed = ScopedDAG(effort.dictionary, effort.candidates, {(helper, first), (helper, second)})
    cutoff = dict(initial_dag=seed, time_limit_seconds=1e-9)
    result = solve_unified_mip(effort, limits, weights, **cutoff)
    check_incumbent("validated cutoff seed", effort, limits, weights, result)
    equal("unproved seed remains eligible", (result.status, result.proven_optimal, result.proven_full_key,
                                           result.objective), ("FEASIBLE", False, False, 90))
    try:
        solve_unified_mip(effort, limits, weights, allow_near_optimal=False, **cutoff)
    except TimeoutError:
        pass
    else:
        raise AssertionError("A requested proof was replaced with an unproved seed")
    print("Validated seed and early cutoff checks passed.")


def main():
    verify_specializations()
    verify_integrated()
    verify_joint_cases()
    verify_transfer_cases()
    verify_alternative_replays()
    verify_component_tradeoffs()
    verify_rational_scaling()
    verify_closure_separation()
    verify_direct_pricing_and_structure()
    verify_cutoff_with_seed()
    verify_scale()
    print("M5 CP-SAT verification passed.")


if __name__ == "__main__":
    main()
