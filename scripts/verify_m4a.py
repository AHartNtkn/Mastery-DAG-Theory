#!/usr/bin/env python3
"""Verify every M4a §4 probe, including an independent enumeration of orders."""

from dataclasses import replace
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product as choices
from math import inf
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Acquire, ActionKey, Address, Apply, Budgets, Contract, DEFAULT_PARAMS, EffortParams,
    For, Format, Get, HoldingKey, MasteryDAG, ObjectiveWeights, Operation, Presentation, Primitive,
    Production, Ref, Request, Return, ScopeDictionary, ScopedDAG, ScopedEffort, ScopedSkill,
    Specification, Storage, Theory, Update, construct_optimal_dag, construct_optimal_scoped_dag,
    learn, learning_space, observe, product, root_transfer_keys, scoped_learning_space, solve,
    validate_dag, validate_scoped_dag, verify_scoped_infeasibility_certificate,
)
from mastery_dag.probes import arithmetic, words

BALANCED = ObjectiveWeights(1, 1, 1, 1)
COMPRESSION = ObjectiveWeights(100, 10, 0, 0)


def equal(label, actual, expected):
    if actual != expected:
        raise AssertionError(f"{label}: expected {expected!r}, got {actual!r}")


def subsets(items):
    for size in range(len(items) + 1):
        for group in combinations(items, size):
            yield frozenset(group)


def scoped(observed, *extras):
    levels = {
        h: (*(s for s in extras if s.schema == h), frozenset(observed.contexts(h)))
        for h in observed.candidates
    }
    return ScopedEffort(ScopeDictionary(observed, levels))


def scope(observed, schema, name, predicate):
    return ScopedSkill(schema, frozenset(z for z in observed.contexts(schema) if predicate(z)), name)


def per_entry(effort, schema, mastered=()):
    rows = effort.dictionary.observed.replays[schema]
    return tuple(min(effort.work(trace, mastered)[0] for trace in traces) for traces in rows.values())


def unique_replays(observed, schema):
    for traces in observed.replays[schema].values():
        trace, = traces
        yield trace


def action_occurrences(trace):
    root, = trace.attempts
    return tuple(
        ActionKey(root.candidate, root.context.tool, event.site, event.declaration, event.operands, event.result)
        for event in root.events if event.kind in {"F", "P", "T"} and not event.coordination
    )


def metrics(result):
    return result.n, result.e, result.r, result.L, result.D, result.objective


def infeasible(effort, budgets, weights=BALANCED):
    result = construct_optimal_scoped_dag(effort, budgets, weights)
    equal("infeasible result", (result.feasible, result.dag, result.key), (False, None, None))
    equal("infeasibility certificate",
          verify_scoped_infeasibility_certificate(effort, budgets, result.certificate), True)
    return result


def check_winner(effort, budgets, weights, vertices, edges, expected):
    result = construct_optimal_scoped_dag(effort, budgets, weights)
    equal("feasible optimum", result.feasible, True)
    equal("winning vertices", result.dag.vertices, frozenset(vertices))
    equal("winning covers", result.dag.edges, frozenset(edges))
    equal("winning metrics (n,e,r,L,D,J)", metrics(result), expected)
    report = validate_scoped_dag(effort, result.dag, budgets)
    equal("validated optimum", (report.admissible, report), (True, result.report))
    equal("cover presentation", report.covers, result.dag.edges)
    return result


def strict_orders(vertices):
    pairs = tuple(combinations(vertices, 2))
    for directions in choices((0, 1, -1), repeat=len(pairs)):
        relation = frozenset(pair[::direction] for pair, direction in zip(pairs, directions) if direction)
        predecessors = {s: frozenset(x for x, y in relation if y == s) for s in vertices}
        if any(not predecessors[x] <= prep for prep in predecessors.values() for x in prep):
            continue
        covers = frozenset(
            (x, s) for x, s in relation if not any(x in predecessors[y] for y in predecessors[s])
        )
        yield relation, predecessors, covers


def exhaustive(effort, budgets, weights=BALANCED, compare_m2=False):
    """Enumerate each relation before applying terminal and per-frontier tests."""
    dictionary = effort.dictionary
    observed = dictionary.observed
    skills = dictionary.skills
    index = dictionary.index
    bounds = budgets.bounds_for(observed)
    alpha = weights.weights_for(observed)
    learn_cost = cache(effort.learn)
    total = passing = 0
    best = None
    for subset in subsets(skills):
        solutions = {q: effort.solve(q, subset) for q in bounds}
        target_passes = all(row.worst <= bounds[q] for q, row in solutions.items())
        D = sum((alpha[q] * row.mean for q, row in solutions.items()), F())
        for relation, preparations, covers in strict_orders(tuple(s for s in skills if s in subset)):
            total += 1
            prices = {s: learn_cost(s, prep) for s, prep in preparations.items()}
            passes = target_passes and all(cost <= budgets.learn_budget for cost in prices.values())
            if compare_m2:
                old_dag = MasteryDAG(observed, (s.schema for s in subset),
                                     ((x.schema, s.schema) for x, s in covers))
                old = validate_dag(observed, old_dag, budgets)
                equal("whole scope order agrees with M2", (passes, prices, solutions), (
                    old.budget_feasible, {dictionary.full[h]: cost for h, cost in old.step_costs.items()},
                    old.task_solutions,
                ))
            if not passes or any(
                s != dictionary.full[s.schema] and (s, dictionary.full[s.schema]) not in relation
                for s in subset
            ) or any(learn_cost(s, preparations[s] - {x}) <= prices[s] for x, s in covers):
                continue
            passing += 1
            n, e, r, L = len(subset), len(covers), len(relation), sum(prices.values(), F())
            J = weights.w_V * n + weights.w_R * r + weights.w_L * L + weights.w_D * D
            key = (J, n, r, L, D, e, tuple(sorted(index[s] for s in subset)),
                   tuple(sorted((index[x], index[s]) for x, s in covers)))
            best = key if best is None else min(best, key)
    return total, passing, best


def check_blocks(effort):
    dictionary = effort.dictionary
    for block in subsets(dictionary.skills):
        ordered = sorted(block, key=lambda s: (s.schema.rank, len(s.contexts), dictionary.index[s]))
        prep = frozenset()
        for s in ordered:
            equal("sorted chain attains individual block minimum",
                  effort.learn(s, prep), effort.learn(s, block - {s}))
            prep |= {s}


def affine_profile():
    residue = Format("residue modulo five", lambda x: type(x) is int and 0 <= x < 5)
    count = Format("bounded positive trip count", lambda n: type(n) is int and 1 <= n <= 8)
    inputs = product(residue, count)
    indices = Format("iteration indices", lambda xs: isinstance(xs, tuple) and all(type(i) is int for i in xs))

    def iterate(args):
        state, trips = args
        for _ in range(trips):
            state = (2 * state + 1) % 5
        return state

    update = Contract("Affine update", inputs, residue, lambda args, result: iterate(args) == result, rank=0)
    double = Primitive(Contract("Double mod 5", residue, residue, lambda x, y: y == (2 * x) % 5),
                       "P", lambda x: (2 * x) % 5)
    increment = Primitive(Contract("Add one mod 5", residue, residue, lambda x, y: y == (x + 1) % 5),
                          "P", lambda x: (x + 1) % 5)
    traversal = Primitive(Contract("Trip indices", count, indices, lambda n, xs: xs == tuple(range(n))),
                          "wire", lambda n: tuple(range(n)))
    state = Address(Storage("current residue", residue))
    scratch = Address(Storage("doubled residue", residue, private=True))
    seed, trips = Get(Ref("input"), 0), Get(Ref("input"), 1)
    body = (
        Acquire(state, seed),
        For("step", Apply(traversal, trips), trips, (
            Acquire(scratch, Apply(double, Access(state))),
            Update(state, Apply(increment, Access(scratch, "take"))),
        )),
        Return(Access(state, "take")),
    )
    profile = (*(inputs.represent((seed, 1)) for seed in range(5)), inputs.represent((0, 8)))
    request = Request(update.name, update, profile)
    return observe(Specification(Theory(), Presentation((Operation(update, (Production(update.name, body),)),)),
                                 (request,))), request


def verify_affine():
    observed, request = affine_profile()
    h, = observed.candidates
    equal("affine rank", h.rank, 0)
    a = scope(observed, h, "a", lambda z: z.argument.syntax[1] <= 1)
    graded = scoped(observed, a)
    whole = scoped(observed)
    b = graded.dictionary.full[h]
    equal("affine scope sizes", tuple(len(s.contexts) for s in graded.dictionary.skills), (5, 6))
    equal("affine fresh prices", per_entry(graded, h), (10,) * 5 + (31,))
    equal("affine practiced prices", tuple(graded.certification_costs(b, {a}).values()), (4,) * 5 + (12,))
    long = tuple(unique_replays(observed, h))[-1]
    events = tuple(event for event in long.attempts[0].events if event.kind == "P")
    equal("affine update inputs", tuple(event.operands for event in events[::2]), (0, 1, 3, 2) * 2)
    equal("affine long edit occurrences", len(events), 16)
    equal("affine long scratch lifetimes", len(long.attempts[0].holdings), 8)
    equal("affine long iterations", len(long.attempts[0].loop_iterations), 8)
    equal("affine practiced keys cover long replay", root_transfer_keys(long) <= graded.transfer_keys[a], True)
    equal("affine long fresh peak", graded.work(long), (31, 2))
    equal("affine long transfer peak", graded.work(long, {a}), (12, 1))
    for mask in subsets(graded.dictionary.skills):
        output = graded.solve(request, mask)
        if b in mask:
            equal("affine automatic minima", tuple(row.cost for row in output.inputs), (4,) * 6)
        else:
            equal("affine long input uncovered without full scope", output.inputs[-1].cost, inf)

    chain = {(a, b)}
    for threshold, count in ((12, 1), (31, 2)):
        budgets = Budgets(threshold, 4)
        result = check_winner(graded, budgets, BALANCED, (a, b), chain, (2, 1, 1, 22, 4, 29))
        equal("affine graded exhaustive enumeration", exhaustive(graded, budgets), (6, count, result.key))
    infeasible(whole, Budgets(12, 4))
    infeasible(graded, Budgets(11, 4))
    equal("affine reversed cover fails directional lesson",
          validate_scoped_dag(graded, ScopedDAG(graded.dictionary, {a, b}, {(b, a)}), Budgets(12, 4)).admissible,
          False)
    equal("affine exhaustive infeasibility at 11", exhaustive(graded, Budgets(11, 4)), (6, 0, None))
    budgets = Budgets(31, 4)
    check_winner(whole, budgets, BALANCED, (b,), (), (1, 0, 0, 31, 4, 36))
    for effort in (whole, graded):
        result = check_winner(effort, budgets, COMPRESSION, (b,), (), (1, 0, 0, 31, 4, 100))
        total, passing, key = exhaustive(effort, budgets, COMPRESSION)
        equal("affine compression full optimum key", key, result.key)
        equal("affine compression enumeration counts", (total, passing), (6, 2) if effort is graded else (2, 1))
    compressed = check_winner(graded, Budgets(12, 4), COMPRESSION, (a, b), chain, (2, 1, 1, 22, 4, 210))
    equal("affine tight compression oracle", exhaustive(graded, Budgets(12, 4), COMPRESSION),
          (6, 1, compressed.key))
    equal("affine strict savings on expansion", graded.learn(b) - graded.learn(b, {a}), 19)
    equal("affine directional narrow certification", graded.learn(a, {b}), 10)
    equal("affine unrestricted narrow credit", max(graded.work(trace, {b})[0]
          for trace in tuple(unique_replays(observed, h))[:5]), 4)
    equal("affine prep overhead for balanced split", BALANCED.w_V + BALANCED.w_R + graded.learn(a), 12)
    check_blocks(graded)
    singleton = scope(observed, h, "one seed", lambda z: z.argument.syntax == (0, 1))
    mismatch = scoped(observed, singleton)
    keys = mismatch.transfer_keys[singleton]
    equal("affine singleton transfer keys", (sum(isinstance(k, ActionKey) for k in keys),
          sum(isinstance(k, HoldingKey) for k in keys)), (2, 1))
    equal("affine mismatch matches two iterations", sum(key in keys for key in action_occurrences(long)), 4)
    equal("affine mismatch cost and peak", mismatch.work(long, {singleton}), (27, 2))
    print("A: fresh 10/31, practiced 4/12, mismatch 27 (peak 2), open 4.")
    print("A: balanced whole infeasible/36 and scoped 29/29 at t=12/31. Compression 100 vs chain 210.")
    print("A: 1/6 and 4/6 admissible at t=12/31. Certificates verified for whole t=12 and scoped t=11.")


def count_carries(inputs):
    digits = tuple(arithmetic.digits(n) for n in inputs)
    width = max(map(len, digits))
    total = carry = 0
    for i in range(width):
        carry = (carry + sum(ds[i] for ds in digits if i < len(ds))) // 10
        total += carry
    return total


def verify_add():
    request = arithmetic.request(arithmetic.ADD, ("12", "26"), ("47", "86"), ("312", "126"))
    observed = observe(replace(arithmetic.build(), requests=(request,)))
    digit, add = observed.candidates
    W = scope(observed, add, "W", lambda z: max(map(len, z.argument.syntax)) <= 2)
    Z = scope(observed, add, "Z", lambda z: count_carries(z.argument.syntax) == 0)
    effort = scoped(observed, W, Z)
    g, full = (effort.dictionary.full[h] for h in (digit, add))
    backgrounds = ((), (g,), (g, W), (g, Z), (g, full))
    results = []
    for value, trace in zip(request.profile, unique_replays(observed, add)):
        width, carries = max(map(len, value.syntax)), count_carries(value.syntax)
        peaks = tuple(effort.work(trace, M)[1] for M in backgrounds)
        equal("Add scopes leave peak unchanged", peaks, (peaks[0],) * 5)
        equal("Add has no transferable root keys", root_transfer_keys(trace), frozenset())
        prices = tuple(effort.work(trace, M)[0] for M in backgrounds)
        results.append((value.syntax, width, carries, peaks[0], *prices))
    expected = [
        (("12", "26"), 2, 0, 1, 13, 9, 7, 7, 7),
        (("47", "86"), 2, 2, 2, 16, 12, 10, 12, 10),
        (("312", "126"), 3, 0, 2, 21, 15, 15, 12, 12),
    ]
    equal("entire width and regrouping table", results, expected)
    equal("Add worst prompted for g, g+W, g+Z",
          tuple(effort.learn(full, M) for M in ((g,), (g, W), (g, Z))), (15, 15, 12))
    graph = ScopedDAG(effort.dictionary, {g, W, full}, {(g, W), (W, full)})
    report = validate_scoped_dag(effort, graph, Budgets(15, 12))
    equal("Add width cover has zero saving at the actual full predecessor ideal",
          tuple(d.edge for d in report.unsupported_covers if d.edge == (W, full)), ((W, full),))
    equal("Both Add trees open minima",
          tuple(row.cost for row in effort.solve(request, {g, full}).inputs), (7, 10, 12))
    equal("Both Add trees open coordinates", effort.solve(request, {g, full}).coordinates, (12, F(29, 3)))
    print("Add: fresh 13/16/21, +g 9/12/15, +g,W 7/10/15, +g,Z 7/12/12, full 7/10/12.")
    print("Add: shared peaks 1/2/2. Open (worst, mean) = (12, 29/3).")


def word_profile():
    spec = words.build()
    encode = replace(spec.requests[2], profile=tuple(map(words.WORD.represent, ("aa", "bb", "aabbaabb"))),
                     masses=None)
    decode = spec.requests[3]
    observed = observe(replace(spec, requests=(encode, decode)))
    return observed, encode, decode


def verify_words():
    observed, encode, decode = word_profile()
    enc, dec, em = observed.candidates
    a = scope(observed, enc, "a", lambda z: len(set(z.argument.syntax)) == 1)
    graded = scoped(observed, a)
    whole = scoped(observed)
    b, d, e = (graded.dictionary.full[h] for h in (enc, dec, em))
    equal("fresh Encode", per_entry(graded, enc), (10, 10, 28))
    equal("Encode after a", tuple(graded.certification_costs(b, {a}).values()), (1, 1, 15))
    long = tuple(unique_replays(observed, enc))[-1]
    equal("Encode practiced long peak", graded.work(long, {a}), (15, 1))
    events = long.attempts[0].events
    equal("Encode long direct events", tuple(sum(event.kind == k for event in events) for k in "PTI"),
          (8, 8, 8))
    uncredited = tuple(key for key in action_occurrences(long) if key not in graded.transfer_keys[a])
    equal("Encode exactly three changed-letter tests remain", tuple(k.primitive.kind for k in uncredited),
          ("T", "T", "T"))
    equal("Encode private runs cross iteration boundaries",
          all(u.crosses_loop for u in long.attempts[0].holdings), True)
    equal("Emit lesson", graded.learn(e), 2)
    equal("Decode costs fresh and with Emit", (per_entry(graded, dec), per_entry(graded, dec, {e})),
          ((18, 19), (14, 15)))
    for q, expected in ((encode, 1), (decode, 8)):
        solution = graded.solve(q, {b, d, e})
        equal("Word open minima", tuple(row.cost for row in solution.inputs), (expected,) * len(q.profile))
    edges = {(a, b), (e, d)}
    check_blocks(graded)
    check_blocks(whole)
    for threshold, graded_count, whole_count, states in ((15, 1, 0, 9), (28, 4, 2, 16)):
        budgets = Budgets(threshold, {encode: 1, decode: 8})
        result = check_winner(graded, budgets, BALANCED, (a, b, d, e), edges, (4, 2, 2, 42, 9, 57))
        equal("graded Word exhaustive optimum", exhaustive(graded, budgets), (318, graded_count, result.key))
        if threshold == 15:
            whole_result = infeasible(whole, budgets)
        else:
            whole_result = check_winner(whole, budgets, BALANCED, (b, d, e), {(e, d)}, (3, 1, 1, 45, 9, 58))
        equal("whole Word exhaustive optimum", exhaustive(whole, budgets, compare_m2=True),
              (32, whole_count, whole_result.key))
        check_identity(whole, budgets, (BALANCED,))
        native = scoped_learning_space(graded, result.dag.vertices, threshold)
        equal("Word native state count", len(native.states), states)
        equal("Word DAG ideal count", len(result.dag.ideals()), 9)
        if threshold == 15:
            equal("native states equal DAG ideals", native.states, result.dag.ideals())
            equal("canonical compulsory order", native.canonical_dag, result.dag)
            for skill, prep in ((a, frozenset()), (b, frozenset({a})),
                                (e, frozenset()), (d, frozenset({e}))):
                equal("unique native preparation clause", native.minimal_clauses(skill), {prep})
        else:
            equal("all Word subsets are native", native.states, frozenset(subsets(graded.dictionary.skills)))
    print("B: Encode 10/10/28, expanded 15. Emit 2. Decode 18/19 -> 14/15. Open D = 9.")
    print("B: scoped (4,2,2,42,9,57) at both budgets. Whole infeasible at 15 and (3,1,1,45,9,58) at 28.")
    print("B: scoped 1/318 and 4/318, whole 0/32 and 2/32 admissible at t=15/28.")
    print("B: 9 ideals = 9 native states at t=15. All 16 subsets native at t=28.")


def verify_reverse():
    spec = words.build()
    request = spec.requests[0]
    observed = observe(replace(spec, requests=(request,)))
    back, stack, emit = observed.candidates
    small = scope(observed, back, "short Backward", lambda z: len(z.argument.syntax) <= 2)
    effort = scoped(observed, small)
    b, s, e = (effort.dictionary.full[h] for h in (back, stack, emit))
    background = {small, b, e}
    routes = {trace.attempts[0].candidate: trace for trace in observed.target_runs[request][0] if trace.answer}
    no_competitor = effort.price_trace(routes[back], background)
    backward = effort.price_trace(routes[back], background | {s})
    stacked = effort.price_trace(routes[stack], background | {s})
    equal("Reverse bidirectional schema-level cue fan",
          tuple((p.A, p.G) for p in (no_competitor, backward, stacked)),
          ((4, 0), (4, F(1, 2)), (10, F(1, 2))))
    equal("short Backward can execute on ab", effort.solve(request, {small, e}).inputs[0].cost, 4)
    equal("short Backward cannot execute outside its scope",
          tuple(row.cost for row in effort.solve(request, {small, e}).inputs), (4, inf, inf))
    print("Reverse ab (A,G): Backward (4,0), with Stack (4,1/2), Stack (10,1/2).")


def check_identity(effort, budgets, regimes):
    dictionary = effort.dictionary
    observed = dictionary.observed

    def lift(state):
        return frozenset(dictionary.full[h] for h in state)

    for mask in subsets(observed.candidates):
        selected = lift(mask)
        for schema in set(observed.candidates) - mask:
            equal("whole-dictionary M1 certification",
                  effort.learn(dictionary.full[schema], selected), learn(observed, schema, mask))
        for request in observed.space.specification.requests:
            equal("whole-dictionary M1 solving", effort.solve(request, selected), solve(observed, request, mask))
        old = learning_space(observed, mask, budgets.learn_budget)
        new = scoped_learning_space(effort, selected, budgets.learn_budget)
        equal("whole-dictionary M2 native states", new.states, frozenset(map(lift, old.states)))
        for state in old.states:
            equal("whole-dictionary M2 fringes", new.outer_fringe(lift(state)), lift(old.outer_fringe(state)))
        if old.canonical_dag is not None:
            equal("whole-dictionary M2 canonical edges", new.canonical_dag.edges, frozenset(
                (dictionary.full[x], dictionary.full[s]) for x, s in old.canonical_dag.edges
            ))
        else:
            equal("whole-dictionary M2 canonical existence", new.canonical_dag, None)

    for weights in regimes:
        old = construct_optimal_dag(observed, budgets, weights)
        new = construct_optimal_scoped_dag(effort, budgets, weights)
        equal("whole-dictionary M3 exact key and bits", (new.feasible, new.key, new.bits),
              (old.feasible, old.key, old.bits))
        if not new.feasible:
            equal("whole-dictionary M3 certificate replay",
                  verify_scoped_infeasibility_certificate(effort, budgets, new.certificate), True)


def main():
    equal("M1 default prices", DEFAULT_PARAMS, EffortParams(2, 1, 1, 1, 3, F(1, 2), F(1, 2), 1, 1, 1, F(1, 2)))
    verify_affine()
    verify_add()
    verify_words()
    verify_reverse()
    original = observe(words.build())
    budgets = Budgets(36, {q: 8 if q.operation is not words.ENCODE else 1 for q in original.target_runs})
    check_identity(scoped(original), budgets, (
        BALANCED, COMPRESSION, ObjectiveWeights(100, 3, 1, 0),
        ObjectiveWeights(10, 3, 1, 30), ObjectiveWeights(0, 0, 1, 0),
    ))
    print("Whole-scope identity: M1 queries, M2 states/frontiers, and M3 complete keys match on both Word profiles.")
    print("M4a verification passed.")


if __name__ == "__main__":
    main()
