#!/usr/bin/env python3
"""Verify M4b's finite views and prepared mastery orders with M1 traces."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, permutations, product as choices
from math import inf
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Accounting, Acquire, Address, Alignment, Budgets, Contract,
    Cue, Emit, Finish, Format, Get, Guard, If, Literal, MasteryDAG, Miss,
    ObjectiveWeights, Operation, Pack, PreparationModel, PreparationRecord, PreparedDeadlock,
    PreparedEffort, Presentation, Primitive, Production, Ref, Request, Return, Specification,
    Storage, Theory, Tool, Update, check_fibre_soundness, construct_optimal_dag,
    construct_optimal_prepared_dag, learn, learning_space, observe, prepared_learning_space,
    product, solve, subset_dp, validate_dag, validate_prepared_dag,
    verify_prepared_infeasibility_certificate,
)
from mastery_dag.probes import words
from mastery_dag.probes._syntax import BOOL, action, apply
from verify_m3 import REGIMES, WORD_TASKS, make_budgets

BALANCED = ObjectiveWeights(1, 1, 1, 1)
COMPRESSION = ObjectiveWeights(1, 0, 0, 0)
HISTORIES = ("", "s", "t", "ss", "st", "ts", "tt")
VERTICES = (1, 2, 3)
CANONICAL_WORDS = ("", "s", "t", "st", "ts")
SOURCE = Ref("input")
CHECKS = 0


def equal(label, actual, expected):
    global CHECKS
    if actual != expected:
        raise AssertionError(f"{label}: expected {expected!r}, got {actual!r}")
    CHECKS += 1


def rejects(label, operation):
    try:
        operation()
    except ValueError:
        equal(label, True, True)
    else:
        raise AssertionError(f"{label}: expected ValueError")


def subsets(items):
    for size in range(len(items) + 1):
        for group in combinations(items, size):
            yield frozenset(group)


def position_swaps(word):
    """Compose adjacent swaps directly on the tokens at each exit."""
    exits = list(VERTICES)
    for letter in word:
        offset = ("s", "t").index(letter)
        exits[offset:offset + 2] = reversed(exits[offset:offset + 2])
    return tuple(exits.index(token) + 1 for token in VERTICES)


def follow_strand(word, entrance):
    position = entrance
    for crossing in word:
        left = 1 if crossing == "s" else 2
        if position in (left, left + 1):
            position = 2 * left + 1 - position
    return position


def inversion(endpoints):
    return endpoints[0] > endpoints[1]


def fixed_point(endpoints):
    return endpoints[0] == 1


def verify_fibres():
    for word in HISTORIES:
        equal(f"independent swap composition {word!r}",
              tuple(follow_strand(word, source) for source in VERTICES), position_swaps(word))
    observations = tuple((follow_strand(word, 1), position_swaps(word).index(1) + 1) for word in HISTORIES)
    equal("forward trace and arrival at 1", observations, ((1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (2, 3), (1, 1)))
    equal("st endpoints", position_swaps("st"), (3, 1, 2))
    equal("ts endpoints", position_swaps("ts"), (2, 3, 1))
    projection = lambda word: (word.count("s"), word.count("t"))
    equal("shared count projection", (projection("st"), projection("ts")), ((1, 1), (1, 1)))
    for name, answer in (("endpoints", position_swaps), ("inversion at 1,2", lambda w: inversion(position_swaps(w)))):
        result = check_fibre_soundness(HISTORIES, projection, lambda word: (answer(word),))
        equal(f"counts cannot recover {name}", result.sound, False)
        equal(f"{name} conflicting fibre", (result.conflict.visible, result.conflict.sources), ((1, 1), ("st", "ts")))
        equal(f"{name} conflicting answers", result.conflict.answer_sets, ((answer("st"),), (answer("ts"),)))

    def orbit(word):
        endpoints = position_swaps(word)
        result, cursor = set(), 1
        while cursor not in result:
            result.add(cursor)
            cursor = endpoints[cursor - 1]
        return frozenset(result)

    equal("st and ts both have the full orbit of 1", (orbit("st"), orbit("ts")), (frozenset(VERTICES),) * 2)
    result = check_fibre_soundness(HISTORIES, projection, lambda word: (orbit(word),))
    equal("counts suffice for orbit membership on this profile", result.sound, True)
    equal("uniform orbit witness", tuple(dict(result.witness)[projection(word)] for word in HISTORIES),
          tuple(map(orbit, HISTORIES)))
    histories = check_fibre_soundness(HISTORIES, position_swaps, lambda word: (word,))
    equal("cycle view loses actual history", histories.conflict.sources, ("", "ss", "tt"))

    answers = {1: {1, 2}, 2: {2, 3}, 3: {1, 3}}
    equal("nonempty intersections for every pair", all(a & b for a, b in combinations(answers.values(), 2)), True)
    result = check_fibre_soundness(answers, lambda _: [], candidates=(1, 2, 3),
                                   accepts=lambda source, value: value in answers[source])
    equal("empty intersection of all three sets", result.sound, False)
    equal("relational conflicting fibre", result.conflict.sources, (1, 2, 3))
    equal("relational conflicting answers", tuple(map(set, result.conflict.answer_sets)), tuple(answers.values()))
    result = check_fibre_soundness((1, 2), lambda _: [], answers)
    equal("unhashable visible key with uniform relational answer", result.witness, (([], 2),))


VERTEX = Format("vertex", lambda x: type(x) is int and x in VERTICES)
ARC = product(VERTEX, VERTEX)
ARC_STREAM = Format("arc stream", lambda arcs: isinstance(arcs, tuple) and all(map(ARC.valid, arcs)))
WIRING = Format("ordered crossing layers", lambda word: isinstance(word, str) and all(c in "st" for c in word),
                position_swaps)
CYCLE = Format("directed arcs in source order", lambda arcs: isinstance(arcs, tuple) and len(arcs) == 3
               and all(map(ARC.valid, arcs)) and tuple(x for x, _ in arcs) == VERTICES
               and set(y for _, y in arcs) == set(VERTICES),
               lambda arcs: tuple(y for _, y in arcs))
CANONICAL = {position_swaps(word)[:2]: word for word in CANONICAL_WORDS}
ENDPOINT_IMAGES = tuple(dict.fromkeys(map(position_swaps, HISTORIES)))
PAIRED = product(WIRING, CYCLE)


def arc_view(endpoints):
    return tuple(zip(VERTICES, endpoints))


def locate_entrance(word, source):
    return source


def locate_vertex(arcs, source):
    return next(x for x, _ in arcs if x == source)


W_ENTRANCE = action("locate wiring entrance", "P", (WIRING, VERTEX), VERTEX, locate_entrance,
                    relation=lambda args, result: result == args[1])
W_EXIT = action("follow wiring strand to exit", "P", (WIRING, VERTEX), VERTEX, follow_strand,
                relation=lambda args, result: result == WIRING.decode(args[0])[args[1] - 1])
C_LOCATE = action("locate source vertex", "P", (CYCLE, VERTEX), VERTEX, locate_vertex,
                  relation=lambda args, result: result == args[1] and args[0][result - 1][0] == result)
C_FOLLOW = action("follow source arc", "P", (CYCLE, VERTEX), VERTEX, lambda arcs, source: arcs[source - 1][1],
                  relation=lambda args, result: (args[1], result) in args[0])
C_LOOP = action("test loop", "T", (CYCLE, VERTEX), BOOL, lambda arcs, source: (source, source) in arcs,
                relation=lambda args, result: result == (CYCLE.decode(args[0])[args[1] - 1] == args[1]))
GREATER = action("compare exit positions", "T", (VERTEX, VERTEX), BOOL, lambda x, y: x > y,
                 relation=lambda args, result: (not result) == (args[0] <= args[1]))
SAME = action("compare entrance and exit", "T", (VERTEX, VERTEX), BOOL, lambda x, y: x == y,
              relation=lambda args, result: (not result) == (args[0] != args[1]))
DRAW = action("construct directed arc", "P", (VERTEX, VERTEX), ARC, lambda x, y: (x, y),
              relation=lambda args, result: result == args)
ARC_FORMAT = Primitive(Contract("pack source-ordered arc stream", ARC_STREAM, CYCLE,
                                lambda arcs, out: arc_view(out) == arcs), "wire", tuple)
LOOKUP = action("lookup canonical crossing layers", "F", (VERTEX, VERTEX), WIRING,
                lambda x, y: CANONICAL[x, y], domain=lambda pair: pair in CANONICAL,
                relation=lambda args, out: out[:2] == args)
CUES = {name: Cue(name) for name in ("W_I", "C_I", "W_F", "C_F", "W -> C", "C -> W")}
ALL_VISIBLE = Guard("view in reader domain", lambda _: True)
FORWARD_GUARD = Guard("wiring word in conversion profile", lambda word: word in HISTORIES)
REVERSE_GUARD = Guard("cycle diagram in conversion image", lambda arcs: CYCLE.decode(arcs) in ENDPOINT_IMAGES)


def slot(name, fmt=VERTEX, *, private=False):
    return Address(Storage(name, fmt, private=private))


def reader(name, panel=SOURCE):
    first, second = slot("first vertex"), slot("second vertex", private=name == "W_I")
    one, two = Literal(1), Literal(2)
    take_first, take_second = Access(first, "take"), Access(second, "take")
    guard = ALL_VISIBLE
    if name == "W_I":
        body = (
            Acquire(first, apply(W_EXIT, panel, one)),
            Acquire(second, apply(W_EXIT, panel, two)),
            Return(apply(GREATER, take_first, take_second)),
        )
    elif name == "W_F":
        body = (
            Acquire(first, apply(W_ENTRANCE, panel, one)),
            Acquire(second, apply(W_EXIT, panel, Access(first))),
            Return(apply(SAME, take_first, take_second)),
        )
    elif name == "C_F":
        body = Acquire(first, apply(C_LOCATE, panel, one)), Return(apply(C_LOOP, panel, take_first))
    elif name == "W -> C":
        guard = FORWARD_GUARD
        body = tuple(stmt for source in VERTICES for stmt in (
            Acquire(first, apply(W_ENTRANCE, panel, Literal(source))),
            Acquire(second, apply(W_EXIT, panel, Access(first))),
            Emit(apply(DRAW, take_first, take_second)),
        )) + (Finish(ARC_FORMAT),)
    else:
        if name == "C -> W":
            guard = REVERSE_GUARD
        output = GREATER if name == "C_I" else LOOKUP
        body = (
            Acquire(first, apply(C_LOCATE, panel, one)),
            Update(first, apply(C_FOLLOW, panel, Access(first))),
            Acquire(second, apply(C_LOCATE, panel, two)),
            Update(second, apply(C_FOLLOW, panel, Access(second))),
            Return(apply(output, take_first, take_second)),
        )
    return Production(name, body, guard=guard, cue=CUES[name])


def permutation_probe(names, *, paired=False):
    operations, requests = [], []
    if paired:
        wiring, cycle = names
        predicate = inversion if wiring == "W_I" else fixed_point
        contract = Contract("paired comparison", PAIRED, BOOL,
                            lambda views, answer: answer == predicate(views[0]),
                            domain=lambda pair: WIRING.decode(pair[0]) == CYCLE.decode(pair[1]), rank=0)
        operations.append(Operation(contract, (reader(wiring, Get(SOURCE, 0)), reader(cycle, Get(SOURCE, 1)))))
        requests.append(Request(contract.name, contract, tuple(
            PAIRED.represent((word, arc_view(position_swaps(word)))) for word in HISTORIES
        )))
    else:
        for name in names:
            source = WIRING if name.startswith("W") else CYCLE
            profile = HISTORIES if source is WIRING else tuple(map(arc_view, ENDPOINT_IMAGES))
            output = {"W -> C": CYCLE, "C -> W": WIRING}.get(name, BOOL)
            predicate = inversion if name.endswith("_I") else fixed_point
            relation = (lambda source, answer: source == answer) if output is not BOOL else (
                lambda view, answer, test=predicate: answer == test(view)
            )
            normal = (lambda word: word in CANONICAL_WORDS) if name == "C -> W" else None
            contract = Contract(name, source, output, relation, form=normal, rank=0)
            operations.append(Operation(contract, (reader(name),)))
            requests.append(Request(name, contract, tuple(map(source.represent, profile))))
    return observe(Specification(Theory(), Presentation(tuple(operations)), tuple(requests)))


def expected_work(effort, target, trace, mastered):
    stats = Accounting.from_trace(trace, effort.params)
    offers = (record.credit for record in effort.model.records
              if record.target == target and record.background <= mastered)
    return max(stats.work(mastered | {target}), stats.work(mastered) - max(offers, default=F()))


def expected_learning(effort, target, mastered, contexts=None):
    groups = effort.observed.replays[target]
    if contexts is not None:
        groups = {context: groups[context] for context in contexts}
    return max(min(expected_work(effort, target, trace, mastered) for trace in traces)
               for traces in groups.values())


def check_dp(label, effort, budget):
    candidates = effort.candidates
    expected = {}
    for block in subsets(candidates):
        options = []
        for chain in permutations(block):
            prices = tuple(expected_learning(effort, skill, frozenset(chain[:i]))
                           for i, skill in enumerate(chain))
            if all(price <= budget for price in prices):
                options.append((sum(prices, F()), chain))
        mask = effort.mask(block)
        expected[mask] = min((price for price, _ in options), default=inf)
        result = subset_dp(effort, block, budget)
        equal(f"{label} DP cost at {mask}", result.cost, expected[mask])
        if options:
            equal(f"{label} DP realizing chain at {mask}", (result.cost, result.witnessing_chain) in options, True)
        else:
            equal(f"{label} no chain at {mask}", result.witnessing_chain, None)
        equal(f"{label} reachability at {mask}", frozenset(result.reachable_masks),
              frozenset(submask for submask, price in expected.items() if submask & mask == submask and price < inf))
    return expected


def exhaustive_orders(label, effort, budgets, weights):
    """Evaluate every labeled order for exactly two candidates independently."""
    observed = effort.observed
    u, v = observed.candidates
    proposed = [(block, ()) for block in subsets((u, v))]
    proposed.extend(((u, v), (edge,)) for edge in ((u, v), (v, u)))
    equal(f"{label} subset/order pairs", len(proposed), 6)
    solutions = {}
    bounds, alphas = budgets.bounds_for(observed), weights.weights_for(observed)
    ids = {skill: i for i, skill in enumerate(observed.candidates)}
    for block, edges in proposed:
        dag = MasteryDAG(observed, block, edges)
        prices = {s: expected_learning(effort, s, dag.predecessors(s)) for s in dag.vertices}
        for ideal in dag.ideals():
            frontier = frozenset(s for s in dag.vertices - ideal if dag.predecessors(s) <= ideal)
            equal(f"{label} permitted frontier", dag.frontier(ideal), frontier)
            for s in frontier:
                price = expected_learning(effort, s, ideal)
                equal(f"{label} ideal frontier price", effort.learn(s, ideal), price)
                equal(f"{label} predecessor maximum", price <= prices[s], True)
        opens = {q: solve(observed, q, dag.vertices) for q in bounds}
        report = validate_prepared_dag(effort, dag, budgets)
        equal(f"{label} predecessor tests", report.step_costs, prices)
        equal(f"{label} terminal route minima", report.task_solutions, opens)
        admissible = all(price <= budgets.learn_budget for price in prices.values()) and all(
            opens[q].worst <= bounds[q] for q in bounds
        )
        equal(f"{label} frontier and target admissibility", report.admissible, admissible)
        if admissible:
            n, e, r = len(dag.vertices), len(dag.covers), len(dag.transitive_closure)
            L = sum(prices.values(), F())
            D = sum((alphas[q] * opens[q].mean for q in opens), F())
            J = weights.w_V * n + weights.w_E * e + weights.w_L * L + weights.w_D * D
            key = (J, n, e, r, L, D, tuple(sorted(ids[s] for s in dag.vertices)),
                   tuple(sorted((ids[x], ids[s]) for x, s in dag.covers)))
            solutions[dag.vertices, dag.covers] = key
            space = prepared_learning_space(effort, dag.vertices, budgets.learn_budget)
            equal(f"{label} every ideal attainable", dag.ideals() <= space.states, True)
    result = construct_optimal_prepared_dag(effort, budgets, weights)
    equal(f"{label} constructor feasibility", result.feasible, bool(solutions))
    if solutions:
        pair = result.dag.vertices, result.dag.covers
        equal(f"{label} constructor full key", result.key, min(solutions.values()))
        equal(f"{label} constructor graph matches key", solutions[pair], result.key)
        equal(f"{label} constructor metrics",
              (result.objective, result.n, result.e, result.r, result.L, result.D), result.key[:6])
    else:
        equal(f"{label} certificate replay",
              verify_prepared_infeasibility_certificate(effort, budgets, result.certificate), True)
    check_dp(label, effort, budgets.learn_budget)
    return result, solutions


def verify_permutation_moves():
    names = tuple(CUES)
    observed = permutation_probe(names)
    equal("six permutation candidates", tuple(s.name for s in observed.candidates), names)
    effort = PreparedEffort(PreparationModel(observed))
    table = (
        ("PPT", (1, 1), 10, 4),
        ("PPPPT", (2, 0), 12, 7),
        ("PPT", (2, 0), 10, 7),
        ("PT", (1, 0), 6, 4),
        ("P" * 9, (2, 0), 16, 7),
        ("PPPPF", (2, 0), 13, 7),
    )
    results = {}
    for skill, request, (events, peak, learning, opening) in zip(observed.candidates, effort.requests, table):
        equal(f"{skill.name} learning", effort.learn(skill), learning)
        equal(f"{skill.name} request profile", len(request.profile), 7 if request.input is WIRING else 5)
        solution = effort.solve(request, {skill})
        equal(f"{skill.name} worst and mean", solution.coordinates, (opening, opening))
        results[skill.name] = {}
        for entry in solution.inputs:
            equal(f"{skill.name} per-input open cost", entry.cost, opening)
            equal(f"{skill.name} sole accepted trace", len(entry.minima), 1)
            trace = entry.minima[0].trace
            results[skill.name][entry.argument.syntax] = trace.answer.syntax
            stats = Accounting.from_trace(trace)
            equal(f"{skill.name} frame/tool/coordination", (skill.rank, trace.tool, stats.N, stats.J, stats.W, stats.R),
                  (0, Tool.MENTAL, 1, 0, 0, 0))
            equal(f"{skill.name} measured events", "".join(e.kind for e in trace.attempts[0].events if e.kind in "FPTI"), events)
            equal(f"{skill.name} peak holdings",
                  {(shared, sum(units for _, units in private)) for shared, private in stats.loads
                   if Accounting.load((shared, private), frozenset()) == sum(peak)}, {peak})
            equal(f"{skill.name} peak size", stats.peak(), sum(peak))
            equal(f"{skill.name} exact A and G", (entry.minima[0].price.A, entry.minima[0].price.G), (opening, 0))
            endpoints = entry.argument.decode()
            if skill.name.endswith("_I"):
                equal(f"{skill.name} independent inversion", trace.answer.syntax, inversion(endpoints))
            elif skill.name.endswith("_F"):
                equal(f"{skill.name} independent fixed point", trace.answer.syntax, fixed_point(endpoints))
            else:
                equal(f"{skill.name} preserves composition", trace.answer.decode(), endpoints)
    forward, reverse = results["W -> C"], results["C -> W"]
    for word in HISTORIES:
        normal_word = reverse[forward[word]]
        equal(f"wiring round trip {word!r}", normal_word, "" if word in ("ss", "tt") else word)
    for arcs, word in reverse.items():
        equal(f"cycle round trip {arcs}", forward[word], arcs)
    for names, singleton_scores, lower, budget, isolated in (
        (("W_I", "C_I"), (15, 20), 28, 10, "W_I"),
        (("W_F", "C_F"), (18, 11), 22, 6, "C_F"),
    ):
        effort = PreparedEffort(PreparationModel(permutation_probe(names, paired=True)))
        equal(f"{names} distinct cues", len({skill.cue for skill in effort.candidates}), 2)
        equal(f"{names} paired task support", effort.supports, (3,))
        equal(f"{names} no help", effort.help_graph(), frozenset())
        result, scores = exhaustive_orders(f"{names} paired", effort, Budgets(12, 7), BALANCED)
        equal(f"{names} paired singleton scores",
              tuple(scores[frozenset({s}), frozenset()][0] for s in effort.candidates), singleton_scores)
        equal(f"{names} cheapest paired score",
              min(key[0] for (vertices, _), key in scores.items() if len(vertices) == 2), lower)
        equal(f"{names} winning reader", {s.name for s in result.dag.vertices}, {isolated})
        for request in effort.requests:
            for traces in effort.observed.target_runs[request]:
                for trace in traces:
                    frame = trace.attempts[0]
                    panel_format = WIRING if frame.candidate.name.startswith("W") else CYCLE
                    for event in frame.events:
                        if event.kind in {"P", "T"} and event.declaration.contract.input.fields[0] in (WIRING, CYCLE):
                            equal(f"{names} reads own panel", event.declaration.contract.input.fields[0], panel_format)

        effort = PreparedEffort(PreparationModel(permutation_probe(names)))
        equal(f"{names} isolated affordability",
              {s.name for s, q in zip(effort.candidates, effort.requests)
               if effort.learn(s) <= budget and effort.solve(q, {s}).worst <= 7}, {isolated})
    print("M4b §5A fibres, six reader and conversion rows, and paired and isolated comparisons passed.")


def identity(value):
    return value


def verify_reciprocal():
    observed = permutation_probe(("W_I", "C_I"))
    u, v = observed.candidates
    alignments = tuple(Alignment(word, arc_view(position_swaps(word)),
                                 lambda word: tuple(follow_strand(word, x) for x in (1, 2)),
                                 lambda arcs: tuple(y for _, y in arcs[:2])) for word in HISTORIES)
    reverse = tuple(Alignment(a.destination, a.source, a.destination_invariant, a.source_invariant) for a in alignments)
    records = (PreparationRecord(u, {v}, reverse, 3), PreparationRecord(v, {u}, alignments, 4))
    effort = PreparedEffort(PreparationModel(observed, records))
    equal("reciprocal strict edges", effort.help_graph(), {(u, v), (v, u)})
    equal("reciprocal supports", effort.incoming_supports, {u: frozenset({v}), v: frozenset({u})})
    equal("reciprocal cycle", effort.is_acyclic(), False)
    equal("reciprocal single vertex acyclic", effort.is_acyclic({v}), True)
    equal("reciprocal task support masks", effort.supports, (1, 2))
    equal("reciprocal unprepared", (effort.learn(u), effort.learn(v)), (10, 12))
    equal("reciprocal helped", (effort.learn(u, {v}), effort.learn(v, {u})), (7, 8))
    equal("reciprocal D", sum(effort.solve(q, {u, v}).mean for q in effort.requests), 11)
    equal("reciprocal naive lower bound", effort.learn(u, {v}) + effort.learn(v, {u}), 15)

    for t, weights, count, expected, edges in (
        (8, BALANCED, 0, None, None),
        (12, BALANCED, 3, (32, 2, 1, 1, 18, 11), {(u, v)}),
        (10, BALANCED, 1, (32, 2, 1, 1, 18, 11), {(u, v)}),
        (12, COMPRESSION, 3, (2, 2, 0, 0, 22, 11), set()),
    ):
        label = f"reciprocal at {t}, learning weight {weights.w_L}"
        budgets = Budgets(t, 7)
        result, scores = exhaustive_orders(label, effort, budgets, weights)
        equal(f"{label} feasible orders", len(scores), count)
        dp = subset_dp(effort, (u, v), t)
        space = prepared_learning_space(effort, (u, v), t)
        equal(f"{label} native states", {effort.mask(state) for state in space.states}, set(dp.reachable_masks))
        if expected is None:
            equal("mutual-bootstrap only empty reachable", (dp.cost, dp.reachable_masks), (inf, {0}))
            equal("mutual-bootstrap individual minima pass", max(effort.learn(u, {v}), effort.learn(v, {u})) <= t, True)
            certificate = result.certificate
            equal("mutual-bootstrap frozen certificate", certificate.root.reason, PreparedDeadlock(frozenset({0})))
            equal("mutual-bootstrap certificate repertoire",
                  (certificate.root.required, certificate.root.allowed), (3, 3))
            equal("mutual-bootstrap certificate fails at feasible step budget",
                  verify_prepared_infeasibility_certificate(effort, Budgets(10, 7), certificate), False)
            damaged = replace(certificate, root=replace(certificate.root, reason=PreparedDeadlock(frozenset({0, 3}))))
            equal("mutual-bootstrap witness excludes repertoire",
                  verify_prepared_infeasibility_certificate(effort, budgets, damaged), False)
        else:
            equal(f"{label} winning metrics", result.key[:6], expected)
            equal(f"{label} winning covers", result.dag.covers, edges)
            if t == 12 and weights == BALANCED:
                equal("reciprocal DP entries", tuple(subset_dp(effort, s, t).cost for s in ((), (u,), (v,), (u, v))),
                      (0, 10, 12, 18))
                equal("reciprocal all three objective scores", tuple(
                    scores[frozenset({u, v}), frozenset(cover)][0] for cover in (((u, v),), ((v, u),), ())
                ), (32, 33, 35))
        if t == 10:
            equal("cyclic-help native order recovery", space.canonical_dag, result.dag)
            equal("cyclic-help unique preparation clauses", space.minimal_clauses(v), {frozenset({u})})

    rejects("bad alignment", lambda: PreparationRecord(u, {v}, (Alignment(1, 2, identity, identity),), 1))
    rejects("empty background", lambda: PreparationRecord(u, (), reverse, 1))
    rejects("self in background", lambda: PreparationRecord(u, {u}, reverse, 1))
    rejects("nonrational credit", lambda: PreparationRecord(u, {v}, reverse, 1.5))
    rejects("negative credit", lambda: PreparationRecord(u, {v}, reverse, -1))
    capped = PreparedEffort(PreparationModel(observed, (*records, PreparationRecord(u, {v}, reverse, 90))))
    equal("largest applicable credit", capped.model.credit(u, {v}), 90)
    equal("shared load and match survive credit", capped.learn(u, {v}), 4)
    equal("records leave open traces and prices unchanged", capped.solve(effort.requests[0], {u, v}),
          effort.solve(effort.requests[0], {u, v}))

    paired = permutation_probe(("W_I", "C_I"), paired=True)
    pu, pv = paired.candidates
    rejects("record background outside H", lambda: PreparationModel(
        paired, (PreparationRecord(pu, {v}, reverse, 3),),
    ))
    paired_effort = PreparedEffort(PreparationModel(paired, (
        PreparationRecord(pu, {pv}, reverse, 3), PreparationRecord(pv, {pu}, alignments, 4),
    )))
    budgets = Budgets(8, 7)
    result, scores = exhaustive_orders("reciprocal alternative readers at 8", paired_effort, budgets, BALANCED)
    equal("all six alternative-reader orders infeasible", scores, {})
    certificate = result.certificate
    equal("reciprocal alternative-reader certificate branches on first undecided bit",
          (certificate.root.required, certificate.root.allowed, certificate.root.reason.skill), (0, 3, 0))
    bad_branch = replace(certificate.root.reason, present=certificate.root.reason.absent)
    damaged = replace(certificate, root=replace(certificate.root, reason=bad_branch))
    equal("certificate cannot omit the present branch",
          verify_prepared_infeasibility_certificate(paired_effort, budgets, damaged), False)
    print("M4b §5A reciprocal DP, four exhaustive regimes, and deadlock certificate passed.")


def unit_grid(marks):
    length = len(marks)
    return tuple((F(i, length), F(i + 1, length), mark) for i, mark in enumerate(marks))


def bar(numerator, denominator):
    return unit_grid(tuple(i < numerator for i in range(denominator)))


def grid_valid(grid):
    return isinstance(grid, tuple) and bool(grid) and all(
        isinstance(cell, tuple) and len(cell) == 3 and type(cell[0]) is F and type(cell[1]) is F
        and type(cell[2]) is bool and 0 <= cell[0] < cell[1] <= 1 for cell in grid
    )


def positive(value):
    return type(value) is int and value > 0


POSITIVE = Format("positive integer", positive)
GRID = Format("labeled unit grid", grid_valid)
PRINTED = product(POSITIVE, POSITIVE, POSITIVE, POSITIVE)
PAPER_BARS = product(GRID, GRID)
OPTIONAL_BARS = Format("optional labeled unit bars", lambda bars: bars is None or PAPER_BARS.valid(bars))
PAIR = product(POSITIVE, POSITIVE)
PROMPT_FIELDS = product(PRINTED, OPTIONAL_BARS)
FRACTION_PROMPT = Format("printed fractions with optional bars", PROMPT_FIELDS.valid, lambda x: x[0],
                         fields=PROMPT_FIELDS.fields)


def has_bars(bars):
    return bars is not None


def aligned(printed, bars):
    a, b, c, d = printed
    return bars == (bar(a, b), bar(c, d))


def aligned_cells(printed, bars):
    if bars is None:
        return False
    a, b, c, d = printed
    return all(len(grid) == denominator and all(
        left * denominator == index and right * denominator == index + 1 and mark == (index < numerator)
        for index, (left, right, mark) in enumerate(grid)
    ) for grid, numerator, denominator in zip(bars, (a, c), (b, d)))


def grid_marks(grid):
    return sum(cell[2] for cell in grid)


def refine(grid, multiplier):
    return unit_grid(tuple(mark for _, _, mark in grid for _ in range(multiplier)))


def check_refinement(args, refined):
    grid, multiplier = args
    if len(refined) != len(grid) * multiplier:
        return False
    for index, (left, right, mark) in enumerate(grid):
        chunk = refined[index * multiplier:(index + 1) * multiplier]
        width = (right - left) / multiplier
        if any(lo != left + i * width or hi != left + (i + 1) * width or bit != mark
               for i, (lo, hi, bit) in enumerate(chunk)):
            return False
    return True


def join(left, right):
    count = grid_marks(left) + grid_marks(right)
    return bar(count, len(left))


def check_join(args, result):
    left, right = args
    n = len(left)
    return (
        len(right) == len(result) == n and grid_marks(result) == grid_marks(left) + grid_marks(right)
        and all((lo, hi) == left[i][:2] == right[i][:2] and mark == (i < grid_marks(result))
                for i, (lo, hi, mark) in enumerate(result))
    )


HAS_BARS = action("test optional bar presence", "T", (OPTIONAL_BARS,), BOOL, has_bars,
                  relation=lambda args, result: (not result) == (args[0] is None))
ALIGNED = action("test printed labels, common whole and equal cuts", "T", (PRINTED, OPTIONAL_BARS), BOOL,
                 aligned, relation=lambda args, result: result == aligned_cells(*args))
REFINE = action("subdivide marked and unmarked cells", "P", (GRID, POSITIVE), GRID, refine,
                relation=check_refinement)
JOIN = action("join shaded cells in one left-packed grid", "P", (GRID, GRID), GRID, join,
              domain=lambda grids: grid_marks(grids[0]) + grid_marks(grids[1]) <= len(grids[0]),
              relation=check_join)
READ = action("read marked count and grid length", "P", (GRID,), PAIR,
              lambda grid: (grid_marks(grid), len(grid)),
              relation=lambda args, out: out[1] == len(args[0]) and out[0] == sum(
                  (hi - lo) * out[1] for lo, hi, mark in args[0] if mark))
MULTIPLY = action("multiplication fact", "F", (POSITIVE, POSITIVE), POSITIVE, lambda x, y: x * y,
                  relation=lambda args, out: divmod(out, args[0]) == (args[1], 0))
DIVIDE = action("exact division fact", "F", (POSITIVE, POSITIVE), POSITIVE, lambda x, y: x // y,
                domain=lambda args: args[0] % args[1] == 0, relation=lambda args, out: args[1] * out == args[0])
ADD = action("addition fact", "F", (POSITIVE, POSITIVE), POSITIVE, lambda x, y: x + y,
             relation=lambda args, out: out - args[0] == args[1])


def addition_relation(printed, pair):
    a, b, c, d = printed
    numerator, denominator = pair
    return denominator == b * d and F(numerator, denominator) == F(a, b) + F(c, d)


def fraction_probe():
    printed, bars = Get(SOURCE, 0), Get(SOURCE, 1)
    a, b, c, d = (Get(printed, i) for i in range(4))
    left, right = slot("left grid", GRID, private=True), slot("right grid", GRID, private=True)
    h = slot("product denominator", POSITIVE, private=True)
    scaled_left = slot("left numerator", POSITIVE, private=True)
    scaled_right = slot("right numerator", POSITIVE, private=True)
    cue = Cue("addition")
    model = Production("Model", (
        If(apply(HAS_BARS, bars), (), (Miss(),)),
        If(apply(ALIGNED, printed, bars), (), (Miss(),)),
        Acquire(left, Get(bars, 0)), Acquire(right, Get(bars, 1)),
        Update(left, apply(REFINE, Access(left), d)),
        Update(right, apply(REFINE, Access(right), b)),
        Update(left, apply(JOIN, Access(left), Access(right, "take"))),
        Return(apply(READ, Access(left, "take"))),
    ), guard=Guard("aligned bars available", lambda prompt: aligned_cells(*prompt)), cue=cue)
    symbolic = Production("Symbolic", (
        Acquire(h, apply(MULTIPLY, b, d)),
        Acquire(scaled_left, apply(DIVIDE, Access(h), b)),
        Update(scaled_left, apply(MULTIPLY, a, Access(scaled_left))),
        Acquire(scaled_right, apply(DIVIDE, Access(h), d)),
        Update(scaled_right, apply(MULTIPLY, c, Access(scaled_right))),
        Return(Pack((apply(ADD, Access(scaled_left, "take"), Access(scaled_right, "take")), Access(h, "take")))),
    ), cue=cue)
    contract = Contract("product-grid fraction sum", FRACTION_PROMPT, PAIR, addition_relation, rank=0)
    illustrated = (((1, 2, 1, 3), (bar(1, 2), bar(1, 3))),)
    unfamiliar = (((2, 5, 1, 4), None), ((1, 3, 2, 7), None))
    requests = (
        Request("illustrated addition", contract, tuple(map(FRACTION_PROMPT.represent, illustrated))),
        Request("unfamiliar bare addition", contract, tuple(map(FRACTION_PROMPT.represent, unfamiliar))),
    )
    return observe(Specification(Theory(), Presentation((Operation(contract, (model, symbolic)),)), requests))


def check_fraction_trace(trace, candidate, events, peak, output):
    stats = Accounting.from_trace(trace)
    equal(f"{candidate.name} success output", trace.answer.syntax, output)
    equal(f"{candidate.name} one mental rank-zero frame",
          (tuple(frame.candidate for frame in trace.frames()), trace.tool, candidate.rank),
          ((candidate,), Tool.MENTAL, 0))
    equal(f"{candidate.name} successful frame events",
          tuple(event.kind for event in trace.attempts[0].events if event.kind in {"F", "P", "T", "I"}),
          tuple(events))
    equal(f"{candidate.name} peak split", {(a, b) for a, b in stats.loads
          if Accounting.load((a, b), frozenset()) == peak}, {(0, frozenset({(candidate, peak)}))})
    equal(f"{candidate.name} peak", stats.peak(), peak)
    equal(f"{candidate.name} automatic work", stats.work({candidate}), 1)


def verify_fraction_bridge():
    observed = fraction_probe()
    m, s = observed.candidates
    illustrated, bare = observed.space.specification.requests
    equal("bridge candidate names and shared cue", (m.name, s.name, m.cue is s.cue), ("Model", "Symbolic", True))
    equal("bridge exact profiles", tuple(tuple(value.decode() for value in q.profile) for q in (illustrated, bare)),
          (((1, 2, 1, 3),), ((2, 5, 1, 4), (1, 3, 2, 7))))
    model_trace, = next(iter(observed.replays[m].values()))
    check_fraction_trace(model_trace, m, "TTPPPP", 2, (5, 6))
    facts = tuple(event.result for event in observed.replays[s][observed.contexts(s)[0]][0].attempts[0].events
                  if event.kind == "F")
    equal("symbolic intermediate facts on illustrated prompt", facts, (6, 3, 3, 2, 2, 5))

    refines = [event for event in model_trace.attempts[0].events if event.declaration is REFINE]
    alignments = tuple(
        alignment
        for event, multiplier, numerator in zip(refines, (facts[1], facts[3]), (facts[2], facts[4]))
        for alignment in (
            Alignment(event, multiplier, lambda edit: len(edit.result) // len(edit.operands[0]), identity),
            Alignment(event.result, numerator, grid_marks, identity),
        )
    )
    equal("both subdivisions and marked counts aligned", len(alignments), 4)
    record = PreparationRecord(s, {m}, alignments, 18)
    effort = PreparedEffort(PreparationModel(observed, (record,)))
    zero = PreparedEffort(PreparationModel(observed, (PreparationRecord(s, {m}, alignments, 0),)))
    empty = PreparedEffort(PreparationModel(observed))
    equal("bridge help and support masks", (effort.help_graph(), effort.incoming_supports, effort.supports),
          ({(m, s)}, {m: frozenset(), s: frozenset({m})}, (3, 3)))
    equal("bridge acyclic", effort.is_acyclic(), True)
    equal("zero credit creates no help", zero.help_graph(), frozenset())
    equal("bridge learning", (effort.learn(m), effort.learn(s), effort.learn(s, {m})), (13, 22, 4))

    bare_contexts = tuple(context for context in observed.contexts(s) if context.argument in bare.profile)
    equal("symbolic has both bare contexts", len(bare_contexts), 2)
    equal("bare-only prompted prices", tuple(expected_learning(effort, s, prep, bare_contexts)
          for prep in (frozenset(), frozenset({m}))), (22, 4))
    bare_only = replace(observed, replays={m: observed.replays[m],
                        s: {context: observed.replays[s][context] for context in bare_contexts}})
    bare_effort = PreparedEffort(PreparationModel(bare_only, (record,)))
    equal("prepared engine prices over bare contexts only", (bare_effort.learn(s), bare_effort.learn(s, {m})), (22, 4))
    for traces, output in zip(observed.target_runs[bare], ((13, 20), (13, 21))):
        accepted = tuple(trace for trace in traces if trace.answer is not None)
        equal("one accepted bare trace", len(accepted), 1)
        for trace in accepted:
            check_fraction_trace(trace, s, "FFFFFF", 3, output)
            equal("symbolic prepared price on the same bare trace",
                  (effort.prepared_work(s, trace), effort.prepared_work(s, trace, {m})), (22, 4))
        misses = tuple(trace for trace in traces if trace.answer is None)
        equal("one bare model miss", len(misses), 1)
        equal("model miss stops after presence test",
              tuple(event.declaration for event in misses[0].attempts[0].events if event.kind == "T"),
              (HAS_BARS,))

    for q, outputs in ((illustrated, ((5, 6),)), (bare, ((13, 20), (13, 21)))):
        for repertoire in subsets(observed.candidates):
            solution = effort.solve(q, repertoire)
            equal(f"{q.name} invariant under zero credit", solution, zero.solve(q, repertoire))
            equal(f"{q.name} invariant under empty preparation", solution, empty.solve(q, repertoire))
            equal(f"{q.name} direct M1 solving", solution, solve(observed, q, repertoire))
        for repertoire, fan in (({s}, 0), ({m, s}, F(1, 2))):
            solution = effort.solve(q, repertoire)
            equal(f"{q.name} exact coordinates", solution.coordinates, (1 + fan, 1 + fan))
            for entry, expected in zip(solution.inputs, outputs):
                equal(f"{q.name} exact fan and per-input trace output",
                      {(item.price.A, item.price.G, item.trace.answer.syntax) for item in entry.minima},
                      {(1, fan, expected)})

    for t, bounds, weights, model_effort, expected, metrics, vertices, edges in (
        (13, F(3, 2), BALANCED, effort, (23,), (23, 2, 1, 1, 17, 3), {m, s}, {(m, s)}),
        (22, F(3, 2), BALANCED, effort, (23, 25, 40, 41), (23, 2, 1, 1, 17, 3), {m, s}, {(m, s)}),
        (22, F(3, 2), COMPRESSION, effort, (1, 2, 2, 2), (1, 1, 0, 0, 22, 2), {s}, set()),
        (13, F(3, 2), BALANCED, zero, (), None, None, None),
        (13, {illustrated: 1, bare: 1}, BALANCED, effort, (), None, None, None),
    ):
        label = f"fraction bridge t={t}, b={bounds if not isinstance(bounds, dict) else 1}, credit={model_effort.model.credit(s, {m})}, learning weight={weights.w_L}"
        budgets = Budgets(t, bounds)
        result, scores = exhaustive_orders(label, model_effort, budgets, weights)
        equal(f"{label} all feasible objective scores", tuple(sorted(key[0] for key in scores.values())), expected)
        if metrics:
            equal(f"{label} full winning metrics", result.key[:6], metrics)
            equal(f"{label} winning vertices and edges", (result.dag.vertices, result.dag.covers), (vertices, edges))
        else:
            equal(f"{label} certificate rejected under feasible inputs",
                  verify_prepared_infeasibility_certificate(effort, Budgets(13, F(3, 2)), result.certificate), False)

    equal("symbolic singleton step exceeds 13", effort.learn(s) > 13, True)
    chain = MasteryDAG(observed, (m, s), ((m, s),))
    tight = validate_prepared_dag(effort, chain, Budgets(13, 1))
    equal("tight target bounds leave prepared steps feasible", tight.step_failures, ())
    equal("both tight requests fail on fan", tuple((fail.request, fail.bound) for fail in tight.task_failures),
          ((illustrated, 1), (bare, 1)))
    print("M4b §5B fraction traces, five exhaustive regimes, and both infeasibility certificates passed.")


def verify_word_identity():
    observed = observe(words.build())
    effort = PreparedEffort(PreparationModel(observed))
    budgets = make_budgets(observed, 36, WORD_TASKS)
    for repertoire in subsets(observed.candidates):
        for skill in observed.candidates:
            if skill not in repertoire:
                equal("empty preparation equals M1 learning", effort.learn(skill, repertoire),
                      learn(observed, skill, repertoire))
        for request in effort.requests:
            equal("empty preparation equals M1 solving", effort.solve(request, repertoire),
                  solve(observed, request, repertoire))
    for request, support in zip(effort.requests, effort.supports):
        expected_support = frozenset(
            competitor for traces in observed.target_runs[request] for trace in traces if trace.answer is not None
            for frame in trace.frames() for competitor in observed.candidates if competitor.cue == frame.candidate.cue
        )
        equal(f"{request.name} support includes nested cue classes", effort.selected(support), expected_support)
        for repertoire in subsets(observed.candidates):
            equal(f"{request.name} projected task prices", effort.solve(request, repertoire).coordinates,
                  effort.solve(request, repertoire & expected_support).coordinates)
    equal("word help remains acyclic", effort.is_acyclic(), True)
    native = learning_space(observed, observed.candidates, budgets.learn_budget)
    prepared = prepared_learning_space(effort, observed.candidates, budgets.learn_budget)
    equal("empty preparation equals M2 learning space", prepared, native)
    equal("empty preparation word state count", len(prepared.states), 24)
    equal("empty preparation equals M2 canonical order", prepared.canonical_dag, native.canonical_dag)
    for name, weights in REGIMES.items():
        standard = construct_optimal_dag(observed, budgets, weights)
        result = construct_optimal_prepared_dag(effort, budgets, weights)
        equal(f"word {name} prepared optimum equals M3", (result.key, result.bits, result.dag, result.report),
              (standard.key, standard.bits, standard.dag, standard.report))
        equal(f"word {name} prepared M2 validation", result.report, validate_dag(observed, result.dag, budgets))
    print("Empty preparation reproduces Word M1 prices, M2 learning space, and all four M3 optima.")


def verify_three_skill_component():
    """Exercise cyclic partitioning, a two-edge tree, and rival native clauses."""
    observed = permutation_probe(("W_I", "W_F", "C_I"))
    u, v, w = observed.candidates
    alignment = (Alignment("st", arc_view(position_swaps("st")), position_swaps, CYCLE.decode),)
    effort = PreparedEffort(PreparationModel(observed, (
        PreparationRecord(u, {w}, alignment, 3),
        PreparationRecord(w, {u}, alignment, 2),
        PreparationRecord(w, {v}, alignment, 2),
        PreparationRecord(w, {u, v}, alignment, 5),
    )))
    equal("three-skill help with reciprocal and conjunctive offers", effort.help_graph(), {(w, u), (u, w), (v, w)})
    equal("each independent preparation offers 2", (effort.learn(w, {u}), effort.learn(w, {v})), (10, 10))
    equal("conjunctive offer reaches the shared-load floor", effort.learn(w, {u, v}), 7)
    check_dp("three-skill component", effort, 10)
    space = prepared_learning_space(effort, (u, v, w), 10)
    for state in space.states:
        equal("cyclic-help attainable states are accessible",
              not state or any(state - {s} in space.states for s in state), True)
        equal("cyclic-help attainable states are union-closed",
              all(state | other in space.states for other in space.states), True)
        equal("cyclic-help native fringe", space.outer_fringe(state),
              {s for s in space.subset - state if expected_learning(effort, s, state) <= 10})
    equal("rival native clauses", space.minimal_clauses(w), {frozenset({u}), frozenset({v})})
    equal("intersection of rival native states is unattainable", space.is_intersection_closed, False)
    equal("rival clauses have no canonical compulsory order", space.canonical_dag, None)

    budgets = Budgets(10, 7)
    orders = {}
    pairs = tuple(combinations(effort.candidates, 2))
    for directions in choices((0, 1, -1), repeat=len(pairs)):
        edges = tuple(pair if direction == 1 else pair[::-1]
                      for pair, direction in zip(pairs, directions) if direction)
        dag = MasteryDAG(observed, observed.candidates, edges)
        if dag.cycle is None:
            orders[dag.transitive_closure] = dag
    equal("all three-skill strict orders", len(orders), 19)
    for weights, expected in ((BALANCED, {(u, w), (v, w)}), (COMPRESSION, {(u, w)})):
        exact = []
        for dag in orders.values():
            prices = tuple(expected_learning(effort, s, dag.predecessors(s)) for s in effort.candidates)
            if max(prices) > budgets.learn_budget:
                continue
            n, e, r = 3, len(dag.covers), len(dag.transitive_closure)
            L = sum(prices, F())
            D = sum((solve(observed, q, dag.vertices).mean for q in effort.requests), F())
            ids = {s: i for i, s in enumerate(effort.candidates)}
            edge_ids = tuple(sorted((ids[x], ids[s]) for x, s in dag.covers))
            J = weights.w_V * n + weights.w_E * e + weights.w_L * L + weights.w_D * D
            exact.append((J, n, e, r, L, D, (0, 1, 2), edge_ids))
        result = construct_optimal_prepared_dag(effort, budgets, weights)
        equal("three-skill exhaustive optimum and covers", (result.key, result.dag.covers), (min(exact), expected))
    print("Cyclic three-skill tree, partition tie-break, and rival learning clauses passed.")


def main():
    verify_fibres()
    verify_permutation_moves()
    verify_reciprocal()
    verify_fraction_bridge()
    verify_word_identity()
    verify_three_skill_component()
    print(f"M4b verification passed ({CHECKS} checks).")


if __name__ == "__main__":
    main()
