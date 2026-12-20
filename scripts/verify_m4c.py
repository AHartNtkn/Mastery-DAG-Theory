#!/usr/bin/env python3
"""Verify M4c's interactions with independent exhaustive order and price tables."""

from dataclasses import replace
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import inf
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Accounting, Acquire, Alignment, Bind, BridgeData, Budgets, Call, Contract, Cue, Format,
    Get, Guard, If, Law, Literal, MasteryDAG, Match, Miss, Operation, PreparationModel,
    PreparationRecord, PreparedDeadlock, PreparedEffort, Presentation, Production, Ref, Request,
    Return, Sort, Specification, SpecificationError, Symbol, Theory, TheoryComponent, check_fibre_soundness,
    check_separability, combine_specifications, construct_optimal_prepared_dag,
    enumerate_candidates, glue_disjoint_results, is_pareto_efficient_design, observe, subset_dp,
    validate_prepared_dag,
    verify_prepared_infeasibility_certificate,
)
from mastery_dag.probes import words
from mastery_dag.probes._syntax import BOOL, action, apply
from verify_m3 import PARAMS, REGIMES, WORD_TASKS
from verify_m4b import (
    ARC, BALANCED, CANONICAL_WORDS, DRAW, HISTORIES, SAME, W_ENTRANCE, W_EXIT, WIRING,
    arc_view, fixed_point, follow_strand, permutation_probe, position_swaps, reader, slot,
)

SOURCE = Ref("input")
CHECKS = 0


def equal(label, actual, expected):
    global CHECKS
    if actual != expected:
        raise AssertionError(f"{label}: expected {expected!r}, got {actual!r}")
    CHECKS += 1


def rejects(label, run):
    try:
        run()
    except SpecificationError:
        equal(label, True, True)
    else:
        raise AssertionError(f"{label}: expected SpecificationError")


def indices(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


@cache
def strict_orders(size):
    """Adjoin the last label above an ideal and below a compatible upper set."""
    if size == 0:
        return ((),)
    new = 1 << (size - 1)
    orders = []
    for parent in strict_orders(size - 1):
        ideals = tuple(mask for mask in range(new)
                       if all(not (parent[i] & ~mask) for i in indices(mask)))
        for lower in ideals:
            for complement in ideals:
                upper = (new - 1) ^ complement
                if lower & upper or any(lower & ~parent[i] for i in indices(upper)):
                    continue
                orders.append(tuple(pred | (new if upper & (1 << i) else 0)
                                    for i, pred in enumerate(parent)) + (lower,))
    return tuple(orders)


class Oracle:
    """Price observations without the optimizer, its cost cache, or its order reductions."""

    def __init__(self, effort, budgets, task_weights=None):
        self.effort, self.budgets = effort, budgets
        observed = effort.observed
        candidates = observed.candidates
        bounds = budgets.bounds_for(observed)
        self.alphas = (dict.fromkeys(bounds, F(1)) if task_weights is None else task_weights)
        replays = tuple(tuple(tuple(Accounting.from_trace(trace, effort.params) for trace in traces)
                              for traces in observed.replays[s].values()) for s in candidates)
        routes = {
            q: tuple(tuple((frozenset(f.candidate for f in trace.attempts),
                            Accounting.from_trace(trace, effort.params))
                           for trace in traces if trace.answer is not None)
                     for traces in observed.target_runs[q])
            for q in bounds
        }

        @cache
        def learning(i, predecessor_mask):
            skill = candidates[i]
            mastered = sets[predecessor_mask]
            offer = max((r.credit for r in effort.model.records
                         if r.target == skill and r.background <= mastered), default=F())
            return max(min(max(stats.work(mastered | {skill}), stats.work(mastered) - offer)
                           for stats in group) for group in replays[i])

        sets = tuple(frozenset(candidates[i] for i in indices(mask))
                     for mask in range(1 << len(candidates)))
        self.rows = []
        self.inputs = {}
        for mask, mastered in enumerate(sets):
            terminal = {q: tuple(min((stats.price(mastered).total for outer, stats in group
                                      if outer <= mastered), default=inf)
                                 for group in groups) for q, groups in routes.items()}
            self.inputs[mastered] = terminal
            if any(max(terminal[q]) > bound for q, bound in bounds.items()):
                continue
            D = sum((self.alphas[q] * sum(m * d for m, d in zip(q.masses, terminal[q]))
                     for q in bounds), F())
            vertices = indices(mask)
            local = tuple(sum(1 << vertices[i] for i in indices(p)) for p in range(1 << len(vertices)))
            for pred in strict_orders(len(vertices)):
                prices = tuple(learning(s, local[p]) for s, p in zip(vertices, pred))
                if any(price > budgets.learn_budget for price in prices):
                    continue
                covers = tuple(sorted(
                    (vertices[i], vertices[j]) for j, p in enumerate(pred) for i in indices(p)
                    if not any(pred[k] & (1 << i) for k in indices(p))
                ))
                if any(learning(y, local[pred[vertices.index(y)]] ^ (1 << x)) <= prices[vertices.index(y)]
                       for x, y in covers):
                    continue
                self.rows.append((len(vertices), len(covers), sum(p.bit_count() for p in pred),
                                  sum(prices, F()), D, vertices, covers))

    def best(self, label, weights):
        effort = self.effort
        weights = replace(weights, task_weights=self.alphas)
        result = construct_optimal_prepared_dag(effort, self.budgets, weights)
        equal(f"{label} feasible", result.feasible, bool(self.rows))
        if not self.rows:
            equal(f"{label} certificate replay",
                  verify_prepared_infeasibility_certificate(effort, self.budgets, result.certificate), True)
            return result
        key = min(self.key(weights, row) for row in self.rows)
        equal(f"{label} exact canonical key", result.key, key)
        equal(f"{label} reported metrics",
              (result.objective, result.n, result.r, result.L, result.D, result.e), key[:6])
        skills = effort.candidates
        equal(f"{label} graph", result.dag, MasteryDAG(
            effort.observed, (skills[i] for i in key[-2]), ((skills[i], skills[j]) for i, j in key[-1])))
        return result

    @staticmethod
    def key(weights, row):
        n, e, r, L, D, ids, edges = row
        return weights.w_V * n + weights.w_R * r + weights.w_L * L + weights.w_D * D, n, r, L, D, e, ids, edges

    def for_vertices(self, weights, vertices):
        identifiers = tuple(i for i, skill in enumerate(self.effort.candidates) if skill in vertices)
        return sorted(self.key(weights, row) for row in self.rows if row[-2] == identifiers)


def component(spec, steps, bounds, *, preparation=None, task_weights=None):
    return TheoryComponent(spec, Budgets(steps, bounds), preparation, task_weights)


def library(*operations):
    return Specification(Theory(), Presentation(operations), ())


def task(operations, goal, syntax, *, name=None, masses=None):
    return Specification(Theory(), Presentation(tuple(operations)), (
        Request(name or goal.name, goal, tuple(map(goal.input.represent, syntax)), masses=masses),
    ))


def instance(part):
    observed = observe(part.specification) if part.preparation is None else part.preparation.observed
    return Oracle(PreparedEffort(part.preparation or PreparationModel(observed), PARAMS),
                  part.budgets, part.task_weights)


def joint(parts, bridge=BridgeData()):
    merged = combine_specifications(parts, bridge, params=PARAMS)
    return merged, Oracle(merged.effort, merged.budgets, merged.task_weights)


def counts(label, expected, *instances):
    equal(label, tuple(len(item.rows) for item in instances), expected)


def budget_variant(oracle, steps, bounds):
    return Oracle(oracle.effort, Budgets(steps, bounds), oracle.alphas)


def inputs(oracle, selected, index=0):
    q = oracle.effort.requests[index]
    engine = oracle.effort.solve(q, selected)
    actual = tuple(entry.cost for entry in engine.inputs)
    equal(f"{q.name} independent input costs for {sorted(skill.name for skill in selected)}",
          actual, oracle.inputs[frozenset(selected)][q])
    return actual


def verify_amalgamation_inputs():
    boolean = Sort("Boolean values", BOOL.valid)
    goal = Contract("copy", BOOL, BOOL, lambda x, y: x == y)
    dormant = Contract("dormant", BOOL, BOOL, goal.relation)
    copy = action("Boolean move", "P", (BOOL,), BOOL, lambda x: x,
                  relation=lambda args, out: out == args[0])
    p = Production("copy", (Return(apply(copy, SOURCE)),))
    renamed = Production("renamed", (Return(apply(copy, Ref("original"))),), parameter="original")
    long = Production("long", (Bind("saved", SOURCE), Return(apply(copy, Ref("saved")))))
    first = task((Operation(goal, (p, long)), Operation(dormant, (long,))), goal, (False,))
    request, = first.requests
    first = replace(first, theory=Theory((boolean,)), presentation=replace(first.presentation, node_bound=4))
    second = replace(first, presentation=Presentation((Operation(goal, (renamed,)),)))
    constant = Symbol("false", (), boolean, lambda: False)
    law = Law("false is Boolean", (), lambda: boolean.contains(constant.interpret()))
    third = replace(library(), theory=Theory((boolean,), (constant,), (law,)))
    a = component(first, 2, 1, task_weights={request: F(3, 2)})
    b = component(second, 2, 2, task_weights={request: F(5, 2)})
    c = component(third, 2, {})
    merged, oracle = joint((a, b, c))
    q1, q2 = merged.specification.requests
    equal("tagged occurrences preserve identity and accounting",
          (q1 is request, q2 is request, q1 is q2, q2.profile,
           tuple(merged.budgets.target_bounds.values()), tuple(merged.task_weights.values())),
          (True, False, False, q1.profile, (1, 2), (F(3, 2), F(5, 2))))
    equal("canonical typed declarations", merged.specification.theory, Theory((boolean,), (constant,), (law,)))
    equal("stored production list and original limits",
          (merged.specification.presentation.operations[0].productions,
           merged.specification.presentation.operations[0].production_bounds),
          ((p, long, renamed), (4, 4, None)))
    equal("bounded dormant interface remains declared", enumerate_candidates(
        merged.specification).by_interface[dormant], ())
    equal("schema identity survives binder renaming inside Pack", tuple(
        s.name for s in merged.effort.candidates), ("copy",))
    equal("weighted task sum keeps both occurrences", oracle.best("tagged weighted sum", REGIMES["A"]).D, 4)
    nested_component = component(merged.specification, 2, merged.budgets.target_bounds,
                                 preparation=merged.effort.model, task_weights=merged.task_weights)
    nested, nested_oracle = joint((nested_component, c))
    equal("repeated amalgamation preserves candidate identity", nested.effort.candidates, merged.effort.candidates)
    equal("repeated amalgamation preserves optimum",
          nested_oracle.best("repeated amalgamation", REGIMES["A"]).key,
          oracle.best("flat amalgamation", REGIMES["A"]).key)
    rejects("mismatched learning ceilings", lambda: combine_specifications((a, component(second, 3, 2))))
    rejects("untyped theory symbol", lambda: combine_specifications((
        component(replace(third, theory=Theory(operations=(constant,))), 2, {}),)))
    rejects("law fails on a declared finite carrier", lambda: combine_specifications(
        (a,), BridgeData(theory=Theory(laws=(Law("all Booleans are false", (boolean,), lambda x: not x),)),
                         finite_carriers={boolean: (False, True)})))
    conflicting = Production("conflicting", (Return(apply(replace(copy, kind="F"), SOURCE)),))
    rejects("conflicting event kind at canonical primitive", lambda: combine_specifications(
        (a,), BridgeData(operations=(Operation(goal, (conflicting,)),))))
    calls_dormant = Production("call dormant", (Return(Call(dormant, SOURCE)),))
    calls_goal = Production("call goal", (Return(Call(goal, SOURCE)),))
    rejects("cycle assembled across bridge interfaces", lambda: combine_specifications(
        (a,), BridgeData(operations=(Operation(goal, (calls_dormant,)), Operation(dormant, (calls_goal,))))))
    print("Amalgamation validated tagged requests, unnormalized weights, production bounds, and cycle rejection.")


def additive_parts():
    word_spec = words.build()
    cf_spec = permutation_probe(("C_F",)).space.specification
    left = component(word_spec, 36, {q: WORD_TASKS[q.name][1] for q in word_spec.requests})
    right = component(cf_spec, 36, 4)
    return left, right


def verify_additivity():
    left, right = additive_parts()
    word, cycle = instance(left), instance(right)
    merged, together = joint((left, right))
    separate = (word.effort, cycle.effort)
    diagnostics = check_separability(separate, merged.effort)
    equal("additivity structural independence and (1)",
          (diagnostics.observation_stable, diagnostics.structurally_independent, diagnostics.separable),
          (True, True, True))
    counts("Word, C_F, combined orders", (8, 1, 8), word, cycle, together)
    for name, scores in zip(REGIMES, ((400, 100, 500), (451, 106, 557), (761, 136, 897), (45, 6, 51))):
        weights = REGIMES[name]
        a, b, c = (oracle.best(f"{label} {name}", weights)
                   for label, oracle in (("Word", word), ("C_F", cycle), ("union", together)))
        glued = glue_disjoint_results(merged, separate, (a, b), weights)
        equal(f"{name} literal vertex and cover union", (c.dag.vertices, c.dag.covers),
              (a.dag.vertices | b.dag.vertices, a.dag.covers | b.dag.covers))
        equal(f"{name} glued full key and graph", (glued.key, glued.dag), (c.key, c.dag))
        equal(f"{name} Word skills", {s.name for s in a.dag.vertices}, {"Backward", "Encode", "Decode", "Emit"})
        equal(f"{name} Word covers", {(x.name, y.name) for x, y in a.dag.covers},
              set() if name == "C" else {("Emit", "Backward"), ("Emit", "Decode")})
        equal(f"{name} C_F metrics", b.key[1:6], (1, 0, 6, 4, 0))
        equal(f"{name} joint metrics", c.key[1:6],
              (5, 0, 59, F(79, 3), 0) if name == "C" else (5, 2, 51, F(79, 3), 2))
        equal(f"{name} separate and joint scores", (a.objective, b.objective, c.objective), scores)
    print("§4.1 Word + C_F orders 8 / 1 / 8. C/L/A/R scores 500 / 557 / 897 / 51.")


SMALL = Format("naturals below 20", lambda x: type(x) is int and 0 <= x < 20)
DIGIT = Format("decimal digit", lambda x: type(x) is int and 0 <= x < 10)


def parity_parts(second, steps, second_bound, methods=("A", "B")):
    def even(x, result):
        return result == (x % 2 == 0)

    test = action("evenness test", "T", (SMALL,), BOOL, lambda x: x % 2 == 0,
                  relation=lambda args, result: even(args[0], result))
    units = action("units fact", "F", (SMALL,), DIGIT, lambda x: x % 10,
                   relation=lambda args, result: (args[0] - result) % 10 == 0)
    digit = action("digit parity fact", "F", (DIGIT,), BOOL, lambda x: x % 2 == 0,
                   relation=lambda args, result: even(args[0], result))
    h_a, h_b, goal = (Contract(name, SMALL, BOOL, even, rank=rank)
                      for name, rank in (("h_A", 0), ("h_B", 0), ("parity", 1)))
    a = Production("A", (Return(Call(h_a, SOURCE)),), cue=Cue("A"))
    b = Production("B", (Return(Call(h_b, SOURCE)),), cue=Cue("B"))
    units_slot = slot("units", DIGIT)
    width = Guard("two decimal digits", lambda x: x >= 10)
    op_a = Operation(h_a, (Production("h_A", (Return(apply(test, SOURCE)),)),))
    op_b = Operation(h_b, (Production("h_B", (
        Match(width, SOURCE, (
            Acquire(units_slot, apply(units, SOURCE)),
            Return(apply(digit, Access(units_slot, "take"))),
        ), (Return(apply(digit, apply(units, SOURCE))),)),
    )),))
    first = task((op_a, op_b, Operation(goal, tuple(p for p in (a, b) if p.name in methods))), goal, (6,))
    other = task((op_b,), h_b, (second,))
    return component(first, steps, 2), component(other, steps, second_bound)


def verify_shared_helper():
    parts = parity_parts(6, 6, 1)
    left, right = map(instance, parts)
    merged, both = joint(parts)
    effort = merged.effort
    ha, hb, a, b = effort.candidates
    equal("parity candidate order", tuple(s.name for s in effort.candidates), ("h_A", "h_B", "A", "B"))
    equal("fresh parity costs", tuple(effort.learn(s) for s in effort.candidates), (2, 5, 3, 6))
    equal("helped callers", (effort.learn(a, {ha}), effort.learn(b, {hb})), (2, 2))
    equal("guided prices", (inputs(both, {a}), inputs(both, {b})), ((3,), (6,)))
    diagnostic = check_separability((left.effort, right.effort), effort)
    equal("shared schema has identical contexts for each owner",
          (diagnostic.observation_stable, diagnostic.disjoint_candidates, diagnostic.separable),
          (True, False, False))
    counts("parity orders", (16, 1, 12), left, right, both)
    weights = REGIMES["L"]
    x, y, z = (oracle.best(label, weights)
               for label, oracle in (("parity left", left), ("parity right", right), ("parity union", both)))
    equal("standalone A wins", (x.dag.vertices, x.dag.covers, x.objective), ({a, ha}, set(), 205))
    equal("standalone B minimum", left.for_vertices(weights, {b, hb})[0][:3], (210, 2, 1))
    equal("standalone h_B", (y.dag.vertices, y.objective), ({hb}, 105))
    equal("glued antichain", both.for_vertices(weights, {ha, a, hb})[0][:3], (310, 3, 0))
    equal("joint method flip", (z.dag.vertices, z.dag.covers, z.key[:6]),
          ({hb, b}, {(hb, b)}, (210, 2, 1, 7, 3, 1)))
    a_saving = 205 + 105 - both.for_vertices(weights, {ha, a, hb})[0][0]
    b_saving = 210 + 105 - z.objective
    equal("method flip from differential sharing savings", (a_saving, b_saving, b_saving - a_saving > 210 - 205),
          (0, 105, True))
    b_only = parity_parts(6, 6, 1, ("B",))
    b_left, b_right = map(instance, b_only)
    _, b_joint = joint(b_only)
    b_scores = tuple(o.best("only B", weights).objective for o in (b_left, b_right, b_joint))
    equal("pure sharing without A", b_scores, (210, 105, 210))
    equal("strict pure sharing", b_scores[2] < sum(b_scores[:2]), True)

    expanded = parity_parts(16, 8, 4)
    e_left, e_right = map(instance, expanded)
    _, e_joint = joint(expanded)
    for oracle in (e_left, e_right):
        oracle.best("expanded parity separate", weights)
    h = e_joint.effort.candidates[1]
    equal("h_B expansion from both owners", check_separability(
        (e_left.effort, e_right.effort), e_joint.effort).context_changes, ((0, h), (1, h)))
    equal("h_B prices and new open cost",
          (e_left.effort.learn(h), e_joint.effort.learn(h), inputs(e_joint, {h}, 1)), (5, 8, (4,)))
    equal("expanded parity optimum", e_joint.best("expanded parity", weights).objective, 213)
    print("§4.2 Parity orders 16 / 1 / 12. Separate scores 205 + 105, joint 210, expanded 213.")


def cue_parts(bound):
    cue = Cue("shared zero/one cue")
    g = Contract("equals one", SMALL, BOOL, lambda x, result: result == (x == 1))
    other = Contract("equals zero", SMALL, BOOL, lambda x, result: result == (x == 0))
    one = action("one test", "T", (SMALL,), BOOL, lambda x: x == 1,
                 relation=lambda args, result: g.relation(args[0], result))
    zero = action("zero test", "T", (SMALL,), BOOL, lambda x: x == 0,
                  relation=lambda args, result: other.relation(args[0], result))
    positive = action("positivity test", "T", (SMALL,), BOOL, lambda x: x > 0,
                      relation=lambda args, result: result == (args[0] != 0))
    predecessor = action("predecessor", "P", (SMALL,), SMALL, lambda x: x - 1,
                         domain=lambda args: args[0] > 0,
                         relation=lambda args, result: result + 1 == args[0])
    saved = slot("predecessor", SMALL)
    u = Production("U", (Return(apply(one, SOURCE)),), cue=cue)
    z = Production("Z", (If(apply(positive, SOURCE), (
        Acquire(saved, apply(predecessor, SOURCE)),
        Return(apply(zero, Access(saved, "take"))),
    ), (Return(Literal(False)),)),), cue=Cue("positivity and predecessor"))
    v = Production("V", (Return(apply(zero, SOURCE)),), cue=cue)
    left = task((Operation(g, (u, z)),), g, (0, 1), masses=(F(4, 5), F(1, 5)))
    right = task((Operation(other, (v,)),), other, (0,))
    return component(left, 7, bound), component(right, 7, bound)


def verify_cue_interference():
    parts = cue_parts(4)
    left, right = map(instance, parts)
    merged, both = joint(parts)
    u, z, v = merged.effort.candidates
    equal("cue certificate bit order", tuple(s.name for s in (u, z, v)), ("U", "Z", "V"))
    equal("cue fresh", tuple(merged.effort.learn(s) for s in (u, z, v)), (2, 7, 2))
    diagnostic = check_separability((left.effort, right.effort), merged.effort)
    equal("only cue interference changes separation",
          (diagnostic.observation_stable, diagnostic.disjoint_candidates, diagnostic.cross_help,
           diagnostic.foreign_cues, diagnostic.foreign_frames, diagnostic.learning_mismatch,
           diagnostic.separable), (True, True, (), ((0, u, v), (1, v, u)), (), None, False))
    equal("first exact task-row mismatch has a half-unit fan",
          (diagnostic.task_mismatch.local, diagnostic.task_mismatch.joint), (1, F(3, 2)))
    counts("cue loose orders", (3, 1, 3), left, right, both)
    weights = REGIMES["A"]
    a, b, c = (oracle.best(label, weights)
               for label, oracle in (("U/Z", left), ("V", right), ("cue union", both)))
    equal("separate cue winners", (a.objective, b.objective, a.dag.vertices, b.dag.vertices),
          (42, 42, {u}, {v}))
    equal("UV per-input fan", (inputs(both, {u, v}), inputs(both, {u, v}, 1)),
          ((F(3, 2), F(3, 2)), (F(3, 2),)))
    uv = both.for_vertices(weights, {u, v})[0][0]
    equal("UV score", uv, 114)
    equal("ZV switch", (c.key[:6], c.dag.vertices, c.dag.covers),
          ((107, 2, 0, 9, F(13, 5), 0), {z, v}, set()))
    equal("ZV means", tuple(c.report.task_solutions[q].mean for q in both.effort.requests), (F(8, 5), 1))
    equal("cue strict score inequalities", a.objective + b.objective < c.objective < uv, True)
    equal("UZV minimum", both.for_vertices(weights, {u, z, v})[0][0], 119)

    tight = tuple(budget_variant(oracle, 7, 1) for oracle in (left, right, both))
    counts("cue tight orders", (2, 1, 0), *tight)
    tight[0].best("tight U/Z", weights)
    tight[1].best("tight V", weights)
    cert = tight[2].best("tight cue union", weights).certificate
    equal("cue projection support and masks", (both.effort.supports[1], cert.root.required, cert.root.allowed),
          (5, 4, 6))
    equal("cue closure follows the V task", cert.propagations[0].task, 1)
    equal("cue tight Z misses bound on 1", inputs(both, {v, z})[1], 4)
    equal("cue required-only repertoire has no answer", inputs(both, {v}), (inf, inf))
    equal("cue certificate invalid at four", verify_prepared_infeasibility_certificate(
        merged.effort, merged.budgets, cert), False)
    print("§4.3 Cue orders at bounds 4 and 1 are 3 / 1 / 3 and 2 / 1 / 0. Scores 84 < 107 < 114.")


def copy_parts():
    goal = Contract("Boolean copy", BOOL, BOOL, lambda x, result: result == x)
    copy = action("copy Boolean", "P", (BOOL,), BOOL, lambda x: x, relation=lambda args, result: result == args[0])
    guard = Guard("false only", lambda x: x is False)
    narrow = Production("false copy", (Match(guard, SOURCE, (Return(apply(copy, SOURCE)),), (Miss(),)),),
                        guard=guard, cue=Cue("false copy"))
    wide = Production("general copy", (Return(apply(copy, SOURCE)),), cue=Cue("general copy"))
    return tuple(component(task((Operation(goal, (production,)),), goal, (x,)), 2, 1)
                 for x, production in ((False, narrow), (True, wide)))


def verify_route_sharing():
    parts = copy_parts()
    left, right = map(instance, parts)
    merged, together = joint(parts)
    counts("copy route orders", (1, 1, 2), left, right, together)
    weights = REGIMES["C"]
    scores = tuple(o.best("Boolean copy", weights) for o in (left, right, together))
    skill = merged.effort.candidates[1]
    equal("copy one route serves both", (tuple(r.objective for r in scores), scores[-1].dag.vertices),
          ((100, 100, 100), {skill}))
    equal("copy context expansion keeps its price",
          (len(right.effort.observed.contexts(skill)), len(merged.effort.observed.contexts(skill)),
           right.effort.learn(skill), merged.effort.learn(skill)), (1, 2, 2, 2))
    diagnostic = check_separability((left.effort, right.effort), merged.effort)
    equal("copy accepted routes changed and (1) fails",
          (diagnostic.observation_stable, bool(diagnostic.foreign_frames),
           diagnostic.learning_mismatch, diagnostic.separable), (False, True, None, False))
    print("§4.4 Copy orders 1 / 1 / 2. Joint score 100 versus separate sum 200.")


def visual_parts(costly):
    goal = Contract("fixed point at strand one", WIRING, BOOL,
                    lambda word, answer: answer == fixed_point(word),
                    domain=lambda word: word in CANONICAL_WORDS, rank=1)
    arc_goal = Contract("read visible arc", ARC, BOOL, lambda arc, answer: answer == (arc[0] == arc[1]), rank=0)
    h = replace(reader("W_F"), name="H")
    r = Production("R", (Return(apply(SAME, Get(SOURCE, 0), Get(SOURCE, 1))),))
    nonempty = Guard("nonempty canonical word", lambda word: word in CANONICAL_WORDS and bool(word))
    one = Literal(1)
    if costly:
        entrance, exit_ = slot("entrance"), slot("exit")
        conversion = (
            Acquire(entrance, apply(W_ENTRANCE, SOURCE, one)),
            Acquire(exit_, apply(W_EXIT, SOURCE, Access(entrance))),
        )
        arg = apply(DRAW, Access(entrance, "take"), Access(exit_, "take"))
        visual = (*conversion, Return(Call(arc_goal, arg)))
    else:
        arc = slot("arc", ARC)
        visual = (Acquire(arc, apply(DRAW, one, apply(W_EXIT, SOURCE, one))),
                  Return(Call(arc_goal, Access(arc, "take"))))
    v = Production("V", (Match(nonempty, SOURCE, visual, (Miss(),)),), guard=nonempty, cue=h.cue)
    return (
        component(task((Operation(goal, (h,)),), goal, CANONICAL_WORDS), 12, 8),
        component(library(Operation(arc_goal, (r,))), 12, {}),
    ), BridgeData(operations=(Operation(goal, (v,)),))


def verify_visual_augmentation():
    parts, bridge = visual_parts(False)
    base = instance(parts[0])
    counts("direct H orders", (1,), base)
    for name, weights in REGIMES.items():
        base.best(f"base visual {name}", weights)
    view_words = CANONICAL_WORDS[1:]
    def visible(word):
        return (1, position_swaps(word)[0])

    fibres = check_fibre_soundness(view_words, visible, lambda w: (fixed_point(position_swaps(w)),))
    equal("visible arc determines the answer", (fibres.sound, dict(fibres.witness)),
          (True, {visible(w): visible(w)[0] == visible(w)[1] for w in view_words}))
    completions = tuple(permutations((1, 2, 3)))
    equal("visible loop test holds in every compatible completion", all(
        answer == fixed_point(ends) for arc, answer in fibres.witness
        for ends in completions if arc == (1, ends[0])), True)

    for costly in (False, True):
        if costly:
            parts, bridge = visual_parts(True)
        merged, oracle = joint(parts, bridge)
        h, v, r = merged.effort.candidates
        q, = merged.effort.requests
        equal("only one task and three visual probe labels", (tuple(s.name for s in (h, v, r)), q.masses),
              (("H", "V", "R"), (F(1, 5),) * 5))
        equal("fresh visual costs", tuple(merged.effort.learn(s) for s in (h, v, r)),
              (10, 12 if costly else 8, 2))
        counts("joint visual orders", (5,), oracle)
        for row in oracle.rows:
            n, e, pairs, L, D, vertex_ids, cover_ids = row
            coordinates = (n, pairs, L, D, e)
            dominated = any(
                alternative != coordinates and all(x <= y for x, y in zip(alternative, coordinates))
                for alternative in ((p[0], p[2], p[3], p[4], p[1]) for p in oracle.rows)
            )
            proposal = MasteryDAG(merged.observed, (merged.effort.candidates[i] for i in vertex_ids),
                                ((merged.effort.candidates[i], merged.effort.candidates[j]) for i, j in cover_ids))
            equal("Pareto test agrees with complete order oracle", is_pareto_efficient_design(
                merged.effort, merged.budgets, proposal, merged.task_weights), not dominated)
        for word, trials in zip(CANONICAL_WORDS, merged.effort.observed.target_runs[q]):
            visual = next(trace for trace in trials if trace.attempts[0].candidate == v)
            if not word:
                equal("V misses on empty input", (visual.answer, visual.attempts[0].outcome), (None, "miss"))
                continue
            converted = visual.attempts[0].attempts[0]
            equal("reader sees only the checked arc argument",
                  (converted.candidate, converted.argument.syntax, converted.answer.syntax),
                  (r, visible(word), fixed_point(position_swaps(word))))
            stats = Accounting.from_trace(visual, PARAMS)
            equal("visual shared peak and fan", (stats.peak({h, v, r}), stats.price({h, v, r}).G),
                  (2 if costly else 1, F(1, 2)))
            mastered = F(17, 2) if costly else F(11, 2)
            equal("mastered/guided visual route price even if dominated",
                  (stats.price({h, v, r}).total, stats.price({h, v}).total), (mastered, mastered + 1))
        equal("H direct opens", inputs(oracle, {h}), (7,) * 5)
        equal("H paid fan on the empty word", inputs(oracle, {h, v})[0], F(15, 2))
        outcomes = {name: oracle.best(f"visual costly={costly} {name}", weights)
                    for name, weights in REGIMES.items()}
        scores = tuple(result.objective for result in outcomes.values())
        equal("visual four regime scores", scores, (100, 110, 230 if costly else 227, 10))
        for name, result in outcomes.items():
            selected = {h, v, r} if not costly and name == "A" else {h}
            equal(f"visual {name} winning vertices and covers", (result.dag.vertices, result.dag.covers),
                  (selected, set()))
        weights = REGIMES["A"]
        if costly:
            equal("costly controls strictly prefer H", tuple(
                min(Oracle.key(w, row)[0] for row in oracle.rows if row[0] > 1) > scores[i]
                for i, w in enumerate(REGIMES.values())), (True,) * 4)
            continue

        equal("R helps V in learning", merged.effort.learn(v, {r}), 7)
        options = ({h}, {h, r}, {h, v}, {h, v, r})
        expected = ((10, 7, 7, 230), (12, 7, 7, 242),
                    (18, F(15, 2), F(67, 10), 239), (20, F(15, 2), F(59, 10), 227))
        for selected, row in zip(options, expected):
            J, _, _, L, D, e, _, covers = oracle.for_vertices(weights, selected)[0]
            equal("visual mask table", (L, max(inputs(oracle, selected)), D, J, e, covers), (*row, 0, ()))
        equal("actual cheapest visual use on every nonempty word",
              inputs(oracle, {h, v, r}), (F(15, 2),) + (F(11, 2),) * 4)
        dag = outcomes["A"].dag
        for extra in (v, r):
            equal("visual maximal", any(x == extra for x, _ in dag.transitive_closure), False)
            equal("visual individually non-blocking", validate_prepared_dag(
                merged.effort, dag.restrict(dag.vertices - {extra}), merged.budgets).admissible, True)
        equal("pure augmentation retains feasible base", dag.restrict({h}), base.best("pure base", weights).dag)
        by_mean = {row[-2]: row[4] for row in oracle.rows}
        equal("all other passing masks have strictly greater mean", all(
            mean > F(59, 10) for ids, mean in by_mean.items() if ids != (0, 1, 2)), True)
        equal("exact Pareto membership", is_pareto_efficient_design(
            merged.effort, merged.budgets, dag, merged.task_weights), True)
        equal("HR is Pareto dominated by H", is_pareto_efficient_design(
            merged.effort, merged.budgets, dag.restrict({h, r}), merged.task_weights), False)
        a = (F(15, 2),) * 5
        d = (F(7),) * 5
        v_cost = (inf,) + (F(11, 2),) * 4
        gain = sum((mass * ((max(ax - vx, 0) if vx < inf else F()) - (ax - dx))
                    for mass, ax, vx, dx in zip(q.masses, a, v_cost, d)), F())
        equal("equation (2) exact net gain", gain, F(11, 10))
        ratios = tuple(F(10 * (row[0] - 1) + 3 * row[1] + row[3] - 10, 7 - row[4])
                       for row in oracle.rows if row[0] > 1 and row[4] < 7)
        equal("global threshold over all extensions", min(ratios), F(300, 11))
        for fluency, expected_mask in ((F(300, 11), {h}), (F(301, 11), {h, v, r})):
            regime = replace(weights, w_D=fluency)
            direct = oracle.for_vertices(regime, {h})[0]
            augmented = min(Oracle.key(regime, row) for row in oracle.rows if row[0] > 1)
            equal("boundary score equality and strict win above",
                  augmented[0] - direct[0], 0 if fluency == F(300, 11) else F(-1, 10))
            equal("threshold full winner", oracle.best("visual threshold", regime).dag.vertices, expected_mask)
    print("§4.4 Visual orders 1 / 5 / 5. A scores H/HR/HV/HVR = 230 / 242 / 239 / 227.")
    print("§4.4 HVR Pareto efficient. Fluency threshold 300/11. Costly C/L/A/R = 100 / 110 / 230 / 10.")


def verify_preparation():
    def records(observed):
        wiring, cycle = observed.candidates
        paired = tuple(Alignment(word, arc_view(position_swaps(word)),
                                 lambda w: tuple(follow_strand(w, x) for x in (1, 2)),
                                 lambda arcs: tuple(y for _, y in arcs[:2])) for word in HISTORIES)
        reverse = tuple(Alignment(a.destination, a.source, a.destination_invariant, a.source_invariant)
                        for a in paired)
        return (PreparationRecord(wiring, {cycle}, reverse, 3),
                PreparationRecord(cycle, {wiring}, paired, 4))

    specs = tuple(permutation_probe((name,)).space.specification for name in ("W_I", "C_I"))
    parts = tuple(component(spec, 12, 7) for spec in specs)
    plain, unprepared = joint(parts)
    merged, together = joint(parts, BridgeData(preparation=records))
    w, c = merged.effort.candidates
    equal("reciprocal no execution changes", merged.effort.observed.target_runs, plain.effort.observed.target_runs)
    equal("reciprocal transitions are preparation only",
          (merged.effort.help_graph(), merged.effort.learn(w), merged.effort.learn(c),
           merged.effort.learn(w, {c}), merged.effort.learn(c, {w})),
          ({(w, c), (c, w)}, 10, 12, 7, 8))
    local_efforts = tuple(instance(part).effort for part in parts)
    diagnostic = check_separability(local_efforts, merged.effort)
    equal("foreign preparation changes only priced learning rows",
          (diagnostic.observation_stable, diagnostic.cross_help, diagnostic.task_mismatch,
           diagnostic.learning_mismatch.local, diagnostic.learning_mismatch.joint, diagnostic.separable),
          (True, ((0, c, w), (1, w, c)), None, 10, 7, False))
    inert, inert_oracle = joint(parts, BridgeData(preparation=lambda observed: (
        replace(record, credit=0) for record in records(observed)
    )))
    inert_report = check_separability(local_efforts, inert.effort)
    equal("an inert foreign offer leaves exact priced separation",
          (inert_report.structurally_independent, inert_report.separable), (False, True))
    equal("inert offer leaves the independent tie winner",
          inert_oracle.best("inert reciprocal R", REGIMES["R"]).dag.covers, set())
    carried, carried_oracle = joint((component(merged.specification, 12, 7, preparation=merged.effort.model),
                                    component(library(), 12, {})))
    equal("component preparation uses the final repertoire",
          all(record.target is carried.effort.candidates[i]
              for i, record in enumerate(carried.effort.model.records)), True)
    equal("carried preparation optimum", carried_oracle.best("carried reciprocal preparation", BALANCED).objective,
          32)
    equal("reciprocal separate scores", tuple(instance(p).best("separate inversion", BALANCED).objective
                                             for p in parts), (15, 20))
    counts("no-records independent R orders", (1,), unprepared)
    result = unprepared.best("unprepared R", REGIMES["R"])
    equal("unprepared supported antichain under R", (tuple(key[0] for key in unprepared.for_vertices(
        REGIMES["R"], {w, c})), result.dag.covers), ((22,), set()))
    unprepared_ten = budget_variant(unprepared, 10, 7)
    counts("unprepared at ten", (0,), unprepared_ten)
    unprepared_ten.best("unprepared at ten", BALANCED)
    for steps, expected_count, f in ((12, 3, 18), (10, 1, 18), (8, 0, inf)):
        oracle = together if steps == 12 else budget_variant(together, steps, 7)
        counts(f"prepared at {steps}", (expected_count,), oracle)
        result = oracle.best(f"prepared at {steps}", BALANCED)
        dp = subset_dp(merged.effort, {w, c}, steps)
        equal(f"exact F at {steps}", dp.cost, f)
        if steps == 12:
            scores = {key[-1]: key[0] for key in oracle.for_vertices(BALANCED, {w, c})}
            equal("antichain, wiring first, cycle first", tuple(scores[e] for e in ((), ((0, 1),), ((1, 0),))),
                  (35, 32, 33))
        if steps >= 10:
            equal("preparation winner", (result.key[:6], result.dag.covers, dp.witnessing_chain),
                  ((32, 2, 1, 18, 11, 1), {(w, c)}, (w, c)))
        else:
            cert = result.certificate
            equal("prepared deadlock masks and witness",
                  (cert.root.required, cert.root.allowed, cert.root.reason, set(dp.reachable_masks)),
                  (3, 3, PreparedDeadlock(frozenset({0})), {0}))
            equal("deadlock invalid at ten", verify_prepared_infeasibility_certificate(
                merged.effort, Budgets(10, 7), cert), False)
    print("§4.5 Reciprocal orders 3 / 1 / 0 at t=12/10/8. Scores 35 / 32 / 33 at t=12. F = 18 / 18 / inf.")


def main():
    equal("strict orders on 0–6 labels", tuple(len(strict_orders(n)) for n in range(7)),
          (1, 1, 3, 19, 219, 4231, 130023))
    print("Strict orders on 0–6 labels: 1 / 1 / 3 / 19 / 219 / 4,231 / 130,023.")
    verify_amalgamation_inputs()
    verify_additivity()
    verify_shared_helper()
    verify_cue_interference()
    verify_route_sharing()
    verify_visual_augmentation()
    verify_preparation()
    print(f"M4c verification passed ({CHECKS} checks).")


if __name__ == "__main__":
    main()
