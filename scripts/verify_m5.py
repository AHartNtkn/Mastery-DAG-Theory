#!/usr/bin/env python3
"""Verify the integrated M5 probe, exact search, and five specializations."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations
from math import inf
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Acquire, Address, Alignment, Apply, BridgeData, Budgets, Call, Contract, Cue,
    Format, Get, Guard, Literal, Match, Miss, Operation, Pack, Presentation, PreparedEffort,
    PreparationModel, PreparationRecord, Primitive, Production, Ref, Release, Request, Return,
    ScopeDictionary, ScopedDAG, ScopedPreparationModel, ScopedPreparationRecord,
    ScopedSkill, Specification, Storage, Theory, TheoryComponent, UnifiedDeadlock, UnifiedEffort,
    check_fibre_soundness, combine_specifications, construct_optimal_dag,
    construct_optimal_scoped_dag, construct_optimal_unified_dag, is_unified_pareto_efficient,
    learn, observe, product, root_transfer_keys, solve, unified_learning_space, unified_subset_dp,
    validate_unified_dag, verify_unified_infeasibility_certificate,
)
from mastery_dag.probes import words
from verify_m3 import REGIMES, WORD_TASKS, brute_force, make_budgets
from verify_m4a import (
    BALANCED, affine_profile, equal, exhaustive, metrics, scope, scoped, strict_orders, subsets,
    word_profile,
)
from verify_m4b import (
    COMPRESSION as VERTICES_ONLY, HISTORIES, REFINE, arc_view, exhaustive_orders, follow_strand,
    fraction_probe, grid_marks, identity, permutation_probe, position_swaps, rejects,
)
from verify_m4c import Oracle, additive_parts, copy_parts, cue_parts, instance, joint, parity_parts, visual_parts


BOARD = (1, 3, 0, 2, 4)


def integrated_probe():
    original, request = affine_profile()
    source = original.space.specification
    operation, = source.presentation.operations
    symbolic, = operation.productions
    cue = Cue("affine update")
    goal = replace(operation.contract, rank=1)
    residue = goal.output
    request = replace(
        request, operation=goal, profile=(*request.profile[:5], goal.input.represent((0, 4))),
        masses=None,
    )
    symbolic = replace(symbolic, cue=cue)
    diagram = product(Format("canonical board", lambda t: t == BOARD), residue)
    draw = Primitive(
        Contract("Draw", residue, diagram, lambda x, view: view == (BOARD, x)),
        "P", lambda x: (BOARD, x),
    )
    read = Contract("Read", diagram, residue, lambda view, y: view[0][view[1]] == y, rank=0)
    arg = Ref("input")
    mark = Primitive(Contract("Mark", diagram, residue, lambda view, x: view[1] == x),
                     "P", lambda view: view[1])
    follow = Primitive(
        Contract("Follow", product(diagram, residue), residue,
                 lambda args, head: args[0][0][args[1]] == head),
        "P", lambda args: args[0][0][args[1]],
    )
    tail, head = (Address(Storage(name, residue, private=True)) for name in ("tail", "head"))
    reader = Production("m", (
        Acquire(tail, Apply(mark, arg)),
        Acquire(head, Apply(follow, Pack((arg, Access(tail))))),
        Release(tail), Return(Access(head, "take")),
    ))
    short = Guard("one update", lambda args: args[1] == 1)
    bridge = Production("v", (
        Match(short, arg, (Return(Call(read, Apply(draw, Get(arg, 0)))),), (Miss(),)),
    ), guard=short, cue=cue)
    symbolic_part = Specification(source.theory, Presentation((Operation(goal, (symbolic,)),)), (request,))
    library_part = Specification(Theory(), Presentation((Operation(read, (reader,)),)), ())
    joint = combine_specifications(
        (TheoryComponent(symbolic_part, Budgets(9, 5)), TheoryComponent(library_part, Budgets(9, {}))),
        BridgeData(operations=(Operation(goal, (bridge,)),)),
    )
    observed = joint.observed
    h, v, m = observed.candidates
    a = scope(observed, h, "a", lambda z: short.applies(z.argument.syntax))
    b = ScopedSkill(h, frozenset(observed.contexts(h)), "b'")
    dictionary = ScopeDictionary(observed, {
        h: (a, b), v: (ScopedSkill(v, frozenset(observed.contexts(v)), "v"),),
        m: (ScopedSkill(m, frozenset(observed.contexts(m)), "m"),),
    })
    equal("integrated observed identity order", tuple(s.name for s in dictionary.skills), ("a", "b'", "v", "m"))
    equal("integrated scope sizes", tuple(len(s.contexts) for s in dictionary.skills), (5, 6, 5, 5))
    equal("integrated rank, tool, cap, masses and bound",
          (tuple(s.rank for s in observed.candidates), request.tool.value, request.limit,
           request.masses, joint.budgets.bounds_for(observed)[request]),
          ((1, 1, 0), "mental", 1, (F(1, 6),) * 6, 5))
    equal("board realizes all five one-step updates", BOARD, tuple((2 * x + 1) % 5 for x in range(5)))
    domain = tuple(request.profile[:5])
    fibres = check_fibre_soundness(
        domain, lambda source: (BOARD, source.syntax[0]), candidates=range(5),
        accepts=lambda source, answer: request.check(source, residue.represent(answer)).passed,
    )
    equal("all guarded answer fibres", fibres.witness, tuple(((BOARD, x), BOARD[x]) for x in range(5)))
    equal("fibre soundness", fibres.sound, True)
    rejects("invalid board", lambda: diagram.represent(((0,) * 5, 0)).decode())
    rejects("invalid address", lambda: diagram.represent((BOARD, 5)).decode())

    v, m = dictionary.skills[2:]
    direct = {}
    alignments = []
    for source, traces in zip(request.profile, observed.target_runs[request]):
        by_root = {trace.attempts[0].candidate: trace for trace in traces}
        direct_trace, visual_trace = by_root[h], by_root[v.schema]
        direct[source.syntax] = direct_trace
        if source not in domain:
            equal("bridge guard rejects long input", (visual_trace.answer, visual_trace.attempts[0].outcome),
                  (None, "miss"))
            continue
        child, = visual_trace.attempts[0].attempts
        seed = source.syntax[0]
        equal("reader receives only canonical marked board", (child.candidate, child.argument.syntax),
              (m.schema, (BOARD, seed)))
        equal("bridge and reader agree with the original source answer",
              (child.answer.syntax, visual_trace.answer, direct_trace.answer),
              (BOARD[seed], direct_trace.answer, residue.represent(BOARD[seed])))
        equal("one drawing edit and two reader edits", tuple(
            tuple(e.kind for e in frame.events if e.kind in "FPTI")
            for frame in visual_trace.frames()), (("P",), ("P", "P")))
        alignments.append(Alignment((child.argument.syntax[1], child.answer.syntax),
                                    (seed, direct_trace.answer.syntax), identity, identity))
    return dictionary, request, direct, tuple(alignments)


def model(dictionary, *records):
    return UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, records))


def reversed_alignments(pairs):
    return tuple(Alignment(a.destination, a.source, a.destination_invariant, a.source_invariant) for a in pairs)


def integrated_rows(effort, request, direct, narrow_credit=0, reverse_credit=0, bridge_credit=0):
    """Derive every row from the work, residual loads, and cue counts of the probe."""
    skills = effort.candidates
    b, v, m = skills[-3:]
    a = skills[0] if len(skills) == 4 else None
    learning = {}
    opens = {}
    for M in subsets(skills):
        fan = F(1, 2) if v in M and (a in M or b in M) else F()
        direct_short = 4 + fan if a in M or b in M else inf
        visual_short = (2 if m in M else 10) + fan if v in M else inf
        minima = (min(direct_short, visual_short),) * 5 + (4 + fan if b in M else inf,)
        solution = effort.solve(request, M)
        equal(f"open per-entry formula at {effort.mask(M)}", tuple(row.cost for row in solution.inputs), minima)
        equal("open worst, uniform mean, and terminal test", (*solution.coordinates, solution.worst <= 5),
              (max(minima), sum(minima, F()) / 6, b in M))
        opens[M] = {request: solution}

        for skill in skills:
            if skill in M:
                continue
            expected = {}
            for z, replays in effort.observed.replays[skill.schema].items():
                if z not in skill.contexts:
                    continue
                if skill in (a, b):
                    seed, n = z.argument.syntax
                    fresh = 1 + 3 * n + 6
                    prepared = fresh if skill == a or a not in M else (4 if n == 1 else 4 + (3 * n + 3) * F(1, 4))
                    floor = 4
                    discount = narrow_credit if skill == a and m in M else 0
                    if not M:
                        equal("fresh affine event and load price", effort.work(direct[seed, n]), (fresh, 2))
                elif skill == m:
                    prepared, floor = 1 + 2 + 3 * 2, 1
                    discount = reverse_credit if a in M else 0
                else:
                    guided = 0 if m in M else 2 + 3 * 2
                    floor = 2 + guided
                    prepared = floor + 1
                    discount = bridge_credit if a in M else 0
                expected[z] = max(floor, prepared - discount)
                for trace in replays:
                    equal("same-replay counterfactual floor", effort.work(trace, M | {skill})[0], floor)
                    equal("cap before replay and entry extrema", effort.prepared_work(skill, trace, M), expected[z])
            equal("every prompted entry row", effort.certification_costs(skill, M), expected)
            learning[skill, M] = max(expected.values())
            equal("each prompted skill price", effort.learn(skill, M), learning[skill, M])

    expected_edges = set()
    for (s, prep), before in learning.items():
        for x in set(skills) - prep - {s}:
            after = learning[s, prep | {x}]
            equal("every strict-help toggle", effort.learn(s, prep | {x}) < effort.learn(s, prep), after < before)
            equal("learn antitonicity", after <= before, True)
            if after < before:
                expected_edges.add((x, s))
    equal("exact help graph", effort.help_graph(), expected_edges)
    equal("exact incoming supports", effort.incoming_supports,
          {s: frozenset(x for x, y in expected_edges if y == s) for s in skills})
    for (s, prep), price in learning.items():
        equal("projected learning row", effort.learning(effort.dictionary.index[s], effort.mask(prep)), price)
    return learning, opens


def check_dp(effort, t, learning):
    """Enumerate every permutation of every block, independently of the DP."""
    costs = {}
    for block in subsets(effort.candidates):
        choices = {}
        for chain in permutations(block):
            prices = tuple(learning[s, frozenset(chain[:i])] for i, s in enumerate(chain))
            if all(price <= t for price in prices):
                choices[chain] = sum(prices, F())
        best = min(choices.values(), default=inf)
        result = unified_subset_dp(effort, block, t)
        costs[block] = best
        reachable = {effort.mask(M) for M, cost in costs.items() if M <= block and cost != inf}
        equal("every Held–Karp F, including unreachable blocks", result.cost, best)
        equal("DP witnessing permutation", choices.get(result.witnessing_chain, inf), best)
        equal("DP witness exists exactly when affordable", result.witnessing_chain is not None, best != inf)
        equal("exact set of reachable masks", frozenset(result.reachable_masks), reachable)
        space = unified_learning_space(effort, block, t)
        equal("native states match permutation reachability", {effort.mask(M) for M in space.states}, reachable)
        for M in space.states:
            equal("exact native fringe", space.outer_fringe(M), frozenset(s for s in block - M if learning[s, M] <= t))
    return costs


def order_oracle(effort, budgets, learning, opens):
    """Enumerate each subset and orientation of every unordered pair, with transitivity."""
    skills = effort.candidates
    bounds = budgets.bounds_for(effort.observed)
    total = 0
    passing = []
    for block in subsets(skills):
        ids = tuple(i for i, s in enumerate(skills) if s in block)
        for relation, prep, covers in strict_orders(tuple(skills[i] for i in ids)):
            total += 1
            prices = tuple(learning[s, P] for s, P in prep.items())
            if any(price > budgets.learn_budget for price in prices) or any(
                opens[block][q].worst > bound for q, bound in bounds.items()
            ):
                continue
            if any(s != effort.dictionary.full[s.schema] and (s, effort.dictionary.full[s.schema]) not in relation
                   for s in block) or any(learning[s, prep[s] - {x}] <= learning[s, prep[s]] for x, s in covers):
                continue
            edges = tuple(sorted((effort.dictionary.index[x], effort.dictionary.index[s]) for x, s in covers))
            passing.append((len(block), len(edges), len(relation), sum(prices, F()), ids, edges))
    return total, passing


def order_keys(effort, weights, passing, opens):
    alphas = weights.weights_for(effort.observed)
    keys = []
    for n, e, r, L, ids, edges in passing:
        block = frozenset(effort.candidates[i] for i in ids)
        D = sum((opens[block][q].mean * alpha for q, alpha in alphas.items()), F())
        score = weights.w_V * n + weights.w_R * r + weights.w_L * L + weights.w_D * D
        keys.append((score, n, r, L, D, e, ids, edges))
    return keys


def run_search(effort, budgets, weights, key):
    result = construct_optimal_unified_dag(effort, budgets, weights)
    equal("winner full key and feasibility", (result.key, result.feasible), (key, key is not None))
    if key is None:
        equal("replay unified infeasibility certificate",
              verify_unified_infeasibility_certificate(effort, budgets, result.certificate), True)
    else:
        _, _, _, _, _, _, ids, edges = key
        skills = effort.candidates
        equal("winner labeled covers and vertices", (result.dag.vertices, result.dag.edges),
              (frozenset(skills[i] for i in ids), frozenset((skills[i], skills[j]) for i, j in edges)))
        report = validate_unified_dag(effort, result.dag, budgets)
        equal("winner validation and cover presentation", (report.admissible, report, report.covers),
              (True, result.report, result.dag.edges))
        full_projection = result.dag.vertices & set(effort.dictionary.full.values())
        for q in effort.requests:
            equal("M5 terminal equality with full projection",
                  report.task_solutions[q], effort.solve(q, full_projection))
        for x, s in result.dag.edges:
            equal("M5 winning cover has a strict marginal",
                  effort.learn(s, result.dag.predecessors(s) - {x}) > report.step_costs[s], True)
        native = unified_learning_space(effort, result.dag.vertices, budgets.learn_budget)
        equal("winner ideals embed in native learning space", result.dag.ideals() <= native.states, True)
        for state in result.dag.ideals():
            for s in result.dag.frontier(state):
                equal("affordable at every permitted frontier", effort.learn(s, state) <= report.step_costs[s], True)
    return result


def check_pareto(effort, budgets, keys):
    skills = effort.candidates
    design_points = []
    for _, n, r, L, D, e, ids, edges in keys:
        block = frozenset(skills[i] for i in ids)
        means = tuple(effort.solve(q, block).mean for q in effort.requests)
        dag = ScopedDAG(effort.dictionary, block, ((skills[x], skills[y]) for x, y in edges))
        design_points.append((dag, (n, r, L, *means, e), (n, r, L, D)))
    for dag, detailed, priced in design_points:
        for primary, coordinate, point in ((False, 1, detailed), (True, 2, priced)):
            dominated = any(other != point and all(a <= b for a, b in zip(other, point))
                            for other in (row[coordinate] for row in design_points))
            equal("exact Pareto membership against all admissible orders",
                  is_unified_pareto_efficient(effort, budgets, dag, primary=primary), not dominated)


def deadlocks(node):
    if isinstance(node.reason, UnifiedDeadlock):
        yield node
    elif hasattr(node.reason, "absent"):
        yield from deadlocks(node.reason.absent)
        yield from deadlocks(node.reason.present)


def tamper(node):
    if isinstance(node.reason, UnifiedDeadlock):
        return replace(node, reason=UnifiedDeadlock(node.reason.reachable_masks | {node.allowed}))
    if hasattr(node.reason, "absent"):
        return replace(node, reason=replace(node.reason, absent=tamper(node.reason.absent),
                                            present=tamper(node.reason.present)))
    return node


def verify_integrated():
    dictionary, q, direct, pairs = integrated_probe()
    a, b, v, m = dictionary.skills
    rescue = ScopedPreparationRecord(a, {m}, pairs, 3)
    reverse = ScopedPreparationRecord(m, {a}, reversed_alignments(pairs), 4)
    saturated = ScopedPreparationRecord(a, {m}, pairs, 100)
    visual_cap = ScopedPreparationRecord(v, {a}, pairs, 100)
    baseline = model(dictionary, rescue)
    reciprocal = model(dictionary, rescue, reverse)
    empty = model(dictionary)
    whole = model(ScopeDictionary(dictionary.observed))
    capped = model(dictionary, rescue, saturated)
    bridge_capped = model(dictionary, rescue, visual_cap)

    table, opens = integrated_rows(baseline, q, direct, narrow_credit=3)
    explicit = {(m, a), (a, b), (m, v)}
    equal("baseline help and acyclicity", (baseline.help_graph(), baseline.is_acyclic()), (explicit, True))
    reciprocal_table, reciprocal_open = integrated_rows(reciprocal, q, direct, narrow_credit=3, reverse_credit=4)
    equal("reverse offer adds precisely one strict edge", reciprocal.help_graph(), explicit | {(a, m)})
    equal("reciprocal induced cycle", (reciprocal.is_acyclic(), reciprocal.is_acyclic({a, b, v})), (False, True))
    empty_table, empty_open = integrated_rows(empty, q, direct)
    whole_table, whole_open = integrated_rows(whole, q, direct)
    capped_table, capped_open = integrated_rows(capped, q, direct, narrow_credit=100)
    bridge_table, bridge_open = integrated_rows(bridge_capped, q, direct, narrow_credit=3, bridge_credit=100)
    for variant in (empty_open, capped_open, bridge_open, reciprocal_open):
        equal("open trace minima and prices invariant under offer changes at every mask", variant, opens)
    equal("full mastery open short and long minima",
          tuple(row.cost for row in opens[frozenset(dictionary.skills)][q].inputs),
          (F(5, 2),) * 5 + (F(9, 2),))
    equal("broad certification cannot substitute for narrow offer evidence",
          (baseline.learn(a, {b}), reciprocal.learn(m, {b})), (10, 9))
    equal("baseline prepared a, capped a, fresh m, and two visual floors",
          (baseline.learn(a, {m}), capped.learn(a, {m}), baseline.learn(m),
           bridge_capped.learn(v, {a}), bridge_capped.learn(v, {a, m})), (7, 4, 9, 10, 2))
    rejects("empty scoped alignments", lambda: ScopedPreparationRecord(a, {m}, (), 3))
    rejects("invalid scoped alignment",
            lambda: ScopedPreparationRecord(a, {m}, (Alignment(1, 2, identity, identity),), 3))
    rejects("scoped record with self in background", lambda: ScopedPreparationRecord(a, {a}, pairs, 3))
    rejects("scoped record with empty background", lambda: ScopedPreparationRecord(a, (), pairs, 3))
    rejects("scoped record with float credit", lambda: ScopedPreparationRecord(a, {m}, pairs, 3.0))
    rejects("scoped record with negative credit", lambda: ScopedPreparationRecord(a, {m}, pairs, -1))
    rejects("record with scope outside repertoire", lambda: model(whole.dictionary, rescue))
    joint_offer = model(dictionary, rescue, ScopedPreparationRecord(a, {m, v}, pairs, 5))
    equal("joint record requires its literal background and uses the maximum credit",
          (joint_offer.learn(a, {m}), joint_offer.learn(a, {v}), joint_offer.learn(a, {m, v})), (7, 10, 5))
    equal("joint offers preserve all open rows",
          {M: joint_offer.solve(q, M) for M in subsets(dictionary.skills)}, {M: rows[q] for M, rows in opens.items()})

    long = direct[0, 4]
    equal("all four doubling inputs were practiced",
          tuple(e.operands for e in long.attempts[0].events if e.kind == "P")[::2], (0, 1, 3, 2))
    equal("four iteration-local scratch lifetimes", len(long.attempts[0].holdings), 4)
    equal("long replay action and private holding keys covered", root_transfer_keys(long) <=
          frozenset().union(*(root_transfer_keys(direct[x, 1]) for x in range(5))), True)
    equal("long work and residual peak", tuple(baseline.work(long, M) for M in ((), (a,), (b,))),
          ((19, 2), (F(31, 4), F(5, 4)), (4, 1)))

    t9 = Budgets(9, 5)
    for effort, costs in ((baseline, table), (reciprocal, reciprocal_table),
                          (capped, capped_table), (bridge_capped, bridge_table)):
        check_dp(effort, 9, costs)
    for effort, costs, solutions, total in ((whole, whole_table, whole_open, 32), (empty, empty_table, empty_open, 318)):
        check_dp(effort, 9, costs)
        equal("control enumeration and infeasibility", order_oracle(effort, t9, costs, solutions), (total, []))
        run_search(effort, t9, REGIMES["C"], None)
    count, rows = order_oracle(baseline, t9, table, opens)
    equal("rescue enumeration", (count, len(rows), sum(r[0] == 4 for r in rows)), (318, 2, 1))
    for row in rows:
        dag = ScopedDAG(dictionary, (dictionary.skills[i] for i in row[-2]),
                        ((dictionary.skills[i], dictionary.skills[j]) for i, j in row[-1]))
        equal("all passing orders have the compulsory chain", {(m, a), (a, b), (m, b)} <= dag.transitive_closure, True)
    ck = order_keys(baseline, REGIMES["C"], rows, opens)
    ak = order_keys(baseline, REGIMES["A"], rows, opens)
    compression = run_search(baseline, t9, REGIMES["C"], min(ck))
    augmentation = run_search(baseline, t9, REGIMES["A"], min(ak))
    equal("rescue C metrics", metrics(compression), (3, 2, 3, F(95, 4), 4, 330))
    equal("rescue A metrics", metrics(augmentation), (4, 3, 4, F(107, 4), F(17, 6), F(655, 4)))
    equal("rescue A full covers", augmentation.dag.edges, {(m, a), (a, b), (m, v)})
    equal("chain score under A", next(key[0] for key in ak if key[-2] == compression.key[-2]), F(731, 4))
    role = augmentation.report.roles[v]
    equal("visual maximal, non-blocking augmentation", (role.target_necessary, role.learning_necessary_in_order,
                                                         role.non_blocking_augmentation), (False, False, True))
    equal("visual augmentation base is admissible", validate_unified_dag(
        baseline, augmentation.dag.restrict(augmentation.dag.vertices - {v}), t9).admissible, True)
    _, stronger = order_oracle(reciprocal, t9, reciprocal_table, reciprocal_open)
    equal("reciprocal credit preserves feasible graphs at t=9",
          {row[-2:] for row in rows} <= {row[-2:] for row in stronger}, True)
    check_pareto(baseline, t9, ak)
    print("M5 integrated rows and fibres passed. t=9 rescue 2/318, whole-only 0/32, no offer 0/318.")
    print("M5 t=9 C L=95/4, J=330. A with visual L=107/4, J=655/4.")

    t8 = Budgets(8, 5)
    ground = frozenset(dictionary.skills)
    equal("all fully helped prices at t=8", tuple(reciprocal.learn(s, ground - {s}) for s in dictionary.skills),
          (7, F(31, 4), 3, 5))
    check_dp(reciprocal, 8, reciprocal_table)
    equal("reciprocal t=8 enumeration", order_oracle(reciprocal, t8, reciprocal_table, reciprocal_open), (318, []))
    failed = run_search(reciprocal, t8, REGIMES["A"], None)
    cert = failed.certificate
    a_bit, b_bit, v_bit, m_bit = (1 << i for i in range(4))
    equal("projection forces b'", cert.root.required, b_bit)
    absent_a, present_a = cert.root.reason.absent, cert.root.reason.present
    equal("missing a makes b' cost 19", (absent_a.reason.skill, absent_a.reason.cost), (1, 19))
    for v_choice in (present_a.reason.absent, present_a.reason.present):
        without_m = v_choice.reason.absent.reason
        equal("missing m makes a cost 10", (without_m.skill, without_m.cost), (0, 10))
    remaining = a_bit | b_bit | m_bit
    equal("exact two reciprocal deadlock leaves",
          {(node.required, node.allowed, node.reason.reachable_masks) for node in deadlocks(cert.root)},
          {(remaining, remaining, frozenset({0})), (remaining | v_bit, remaining | v_bit, frozenset({0}))})
    equal("reject malformed reachable family",
          verify_unified_infeasibility_certificate(reciprocal, t8, replace(cert, root=tamper(cert.root))), False)
    t10 = Budgets(10, 5)
    equal("reject obsolete budget certificate",
          verify_unified_infeasibility_certificate(reciprocal, t10, cert), False)
    dp = check_dp(reciprocal, 10, reciprocal_table)
    equal("reciprocal F({a,m}) and F(H_uni)", (dp[frozenset({a, m})], dp[ground]), (15, F(103, 4)))
    count, rows = order_oracle(reciprocal, t10, reciprocal_table, reciprocal_open)
    equal("reciprocal t=10 enumeration", (count, len(rows)), (318, 7))
    ak = order_keys(reciprocal, REGIMES["A"], rows, reciprocal_open)
    winner = run_search(reciprocal, t10, REGIMES["A"], min(ak))
    equal("reciprocal optimum culminates directly", (winner.dag.edges, metrics(winner)),
          ({(a, b)}, (2, 1, 1, F(71, 4), 4, F(643, 4))))
    extra_edges = tuple(sorted((dictionary.index[x], dictionary.index[y]) for x, y in
                               ((a, b), (a, m), (m, v))))
    equal("indirect reciprocal augmentation pays for inherited a < v",
          next(key[0] for key in ak if key[-1] == extra_edges), F(651, 4))
    check_pareto(reciprocal, t10, ak)
    print("M5 reciprocal t=8 0/318, both {0} deadlocks certified and tampering rejected.")
    print("M5 reciprocal t=10 7/318, DP 15 and 103/4, A 643/4, augmentation 651/4.")


def verify_replay_floor():
    flag = Format("boolean", lambda x: type(x) is bool)
    branch = Contract("Choose a branch", flag, flag, lambda _, y: type(y) is bool, rank=0)
    goal = Contract("Return a flag", flag, flag, lambda _, y: y is True, rank=1)

    def hold(count):
        slots = tuple(Address(Storage(f"private {i}", flag, private=True)) for i in range(count))
        return (*(Acquire(slot, Literal(True)) for slot in slots), *(Release(slot) for slot in slots))

    expensive_child = Production("expensive branch", (*hold(2), Return(Literal(True))))
    cheap_child = Production("cheap branch", (Return(Literal(False)),))
    parent = Production("return true", (
        Match(Guard("true branch", lambda x: x is True), Call(branch, Ref("input")), (), hold(3)),
        Return(Literal(True)),
    ))
    request = Request("true", goal, (flag.represent(False),))
    observed = observe(Specification(Theory(), Presentation(
        (Operation(goal, (parent,)), Operation(branch, (expensive_child, cheap_child))),
    ), (request,)))
    dictionary = ScopeDictionary(observed)
    target, _, cheap = dictionary.skills
    credit = ScopedPreparationRecord(target, {cheap}, (Alignment(True, True, identity, identity),), 5)
    effort = model(dictionary, credit)
    replays, = observed.replays[target.schema].values()
    equal("crossing guided and automatic replay costs", {
        (effort.work(trace, {cheap})[0], effort.work(trace, {cheap, target})[0],
         effort.prepared_work(target, trace, {cheap}))
        for trace in replays
    }, {(8, 8, 8), (11, 2, 6)})
    equal("same-replay floor precedes replay minimization", effort.learn(target, {cheap}), 6)


def lift_prepared(old):
    dictionary = ScopeDictionary(old.observed)
    return model(dictionary, *(ScopedPreparationRecord(
        dictionary.full[r.target], (dictionary.full[s] for s in r.background), r.alignments, r.credit,
    ) for r in old.model.records))


def compare_rows(effort, lift, originals, old_learn, old_solve):
    table, opens = {}, {}
    for group in subsets(originals):
        M = frozenset(map(lift, group))
        for s in set(originals) - group:
            price = old_learn(s, group)
            equal("backward specialization learning row", effort.learn(lift(s), M), price)
            table[lift(s), M] = price
        opens[M] = {}
        for q in effort.requests:
            solution = old_solve(q, group)
            equal("backward specialization open row, including trace minima", effort.solve(q, M), solution)
            opens[M][q] = solution
    return table, opens


def verify_word_specializations():
    observed = observe(words.build())
    dictionary = ScopeDictionary(observed)
    effort = model(dictionary)
    budgets = make_budgets(observed, 36, WORD_TASKS)
    compare_rows(effort, dictionary.full.__getitem__, observed.candidates,
                 lambda s, M: learn(observed, s, M), lambda q, M: solve(observed, q, M))
    _, _, counts, keys, _ = brute_force(observed, budgets)
    equal("M3 Word passing orders", sum(counts.values()), 8)
    for name, score in zip(REGIMES, (400, 451, 761, 45)):
        weights = REGIMES[name]
        old = construct_optimal_dag(observed, budgets, weights)
        equal("M3 Word prior optimizer and oracle full key", (old.key, old.objective), (keys[name], score))
        result = run_search(effort, budgets, weights, old.key)
        equal("M3 Word winners", {s.schema.name for s in result.dag.vertices}, {"Backward", "Encode", "Decode", "Emit"})
        expected = set() if name == "C" else {("Emit", "Backward"), ("Emit", "Decode")}
        equal("M3 Word exact covers", {(x.schema.name, s.schema.name) for x, s in result.dag.edges}, expected)
    print("M5 M3 Word eight passing. C/L/A/R scores 400/451/761/45 and exact covers.")

    observed, encode, decode = word_profile()
    enc, dec, emit = observed.candidates
    narrow = scope(observed, enc, "constant-letter Encode", lambda z: len(set(z.argument.syntax)) == 1)
    for extras, expected_counts in (((narrow,), (0, 1, 4)), ((), (0, 0, 2))):
        old = scoped(observed, *extras)
        effort = model(old.dictionary)
        costs, opens = compare_rows(effort, identity, effort.candidates, old.learn, old.solve)
        for t, expected_count in zip((15, 17, 28), expected_counts):
            budgets = Budgets(t, {encode: 1, decode: 8})
            count, rows = order_oracle(effort, budgets, costs, opens)
            expected_key = min(order_keys(effort, BALANCED, rows, opens), default=None)
            equal("M4a Word original exhaustive results", exhaustive(old, budgets), (count, expected_count, expected_key))
            equal("M4a Word passing order totals", (count, len(rows)), (318 if extras else 32, expected_count))
            prior = construct_optimal_scoped_dag(old, budgets, BALANCED)
            equal("M4a Word prior optimizer key", prior.key, expected_key)
            result = run_search(effort, budgets, BALANCED, expected_key)
            check_dp(effort, t, costs)
            if extras and expected_count:
                full = effort.dictionary.full
                tight = t == 17
                edges = {(full[emit], full[dec])}
                expected = (3, 1, 1, 45, 9, 58)
                if tight:
                    edges.add((narrow, full[enc]))
                    expected = (4, 2, 2, F(175, 4), 9, F(235, 4))
                equal("M4a Word scoped winner", (metrics(result), result.dag.edges), (expected, edges))
                native = unified_learning_space(effort, effort.candidates, t)
                if tight:
                    equal("M4a Word recovered compulsory order", (native.states, native.canonical_dag),
                          (result.dag.ideals(), result.dag))
                else:
                    equal("M4a Word every subset attainable at t=28", native.states,
                          frozenset(subsets(effort.candidates)))
    print("M5 Word manual 0/1/4 of 318 at t=15/17/28. Balanced 235/4 and 58.")


def m4b_reciprocal():
    observed = permutation_probe(("W_I", "C_I"))
    wiring, cycle = observed.candidates
    pairs = tuple(Alignment(word, arc_view(position_swaps(word)),
                            lambda word: tuple(follow_strand(word, x) for x in (1, 2)),
                            lambda arcs: tuple(y for _, y in arcs[:2])) for word in HISTORIES)
    return PreparedEffort(PreparationModel(observed, (
        PreparationRecord(wiring, {cycle}, reversed_alignments(pairs), 3),
        PreparationRecord(cycle, {wiring}, pairs, 4),
    )))


def m4b_fraction():
    observed = fraction_probe()
    m, s = observed.candidates
    model_replay, = next(iter(observed.replays[m].values()))
    symbolic_replay, = observed.replays[s][observed.contexts(s)[0]]
    facts = tuple(event.result for event in symbolic_replay.attempts[0].events if event.kind == "F")
    refines = tuple(event for event in model_replay.attempts[0].events if event.declaration is REFINE)
    pairs = tuple(
        alignment
        for event, multiplier, numerator in zip(refines, (facts[1], facts[3]), (facts[2], facts[4]))
        for alignment in (
            Alignment(event, multiplier, lambda edit: len(edit.result) // len(edit.operands[0]), identity),
            Alignment(event.result, numerator, grid_marks, identity),
        )
    )
    equal("M4b Fraction observed alignments", len(pairs), 4)
    return PreparedEffort(PreparationModel(observed, (PreparationRecord(s, {m}, pairs, 18),)))


def check_prepared_regime(label, old, effort, costs, opens, budgets, weights, expected_count):
    original, scores = exhaustive_orders(label, old, budgets, weights)
    count, rows = order_oracle(effort, budgets, costs, opens)
    keys = order_keys(effort, weights, rows, opens)
    equal("backward per-order full keys and counts", (count, len(rows), sorted(keys)),
          (6, expected_count, sorted(scores.values())))
    return run_search(effort, budgets, weights, original.key)


def verify_m4b_specializations():
    old = m4b_reciprocal()
    effort = lift_prepared(old)
    costs, opens = compare_rows(effort, effort.dictionary.full.__getitem__, old.candidates, old.learn, old.solve)
    w, c = effort.candidates
    t8 = Budgets(8, 7)
    failed = check_prepared_regime("M4b reciprocal at 8", old, effort, costs, opens, t8, BALANCED, 0)
    equal("M4b reciprocal deadlock at t=8", failed.certificate.root.reason, UnifiedDeadlock(frozenset({0})))
    check_dp(effort, 8, costs)
    t12 = Budgets(12, 7)
    dp = check_dp(effort, 12, costs)
    equal("M4b reciprocal DP at 12", tuple(dp[frozenset(M)] for M in ((), (w,), (c,), (w, c))),
          (0, 10, 12, 18))
    winner = check_prepared_regime("M4b reciprocal at 12", old, effort, costs, opens, t12, BALANCED, 3)
    equal("M4b reciprocal canonical order", (winner.dag.edges, metrics(winner)),
          ({(w, c)}, (2, 1, 1, 18, 11, 32)))
    print("M5 M4b Reciprocal t=8 certified, t=12 DP (0, 10, 12, 18) and (2, 1, 1, 18, 11, 32).")

    old = m4b_fraction()
    effort = lift_prepared(old)
    costs, opens = compare_rows(effort, effort.dictionary.full.__getitem__, old.candidates, old.learn, old.solve)
    m, s = effort.candidates
    for t, count in ((13, 1), (22, 3)):
        budgets = Budgets(t, F(3, 2))
        result = check_prepared_regime(f"M4b Fraction at {t}", old, effort, costs, opens, budgets, BALANCED, count)
        equal("M4b Fraction balanced winner", (result.dag.edges, metrics(result)),
              ({(m, s)}, (2, 1, 1, 17, 3, 23)))
    result = check_prepared_regime("M4b Fraction vertex-only", old, effort, costs, opens,
                                   Budgets(22, F(3, 2)), VERTICES_ONLY, 3)
    equal("M4b Fraction vertex-only winner", (result.dag.vertices, result.dag.edges, metrics(result)),
          ({s}, set(), (1, 0, 0, 22, 2, 1)))
    for label, prior, budgets in (
        ("M4b Fraction zero credit", PreparedEffort(PreparationModel(old.observed, tuple(
            replace(r, credit=F(0)) for r in old.model.records
        ))), Budgets(13, F(3, 2))),
        ("M4b Fraction tight worst bounds", old, Budgets(13, 1)),
    ):
        alternative = lift_prepared(prior)
        rows, solutions = compare_rows(alternative, alternative.dictionary.full.__getitem__, prior.candidates,
                                      prior.learn, prior.solve)
        check_prepared_regime(label, prior, alternative, rows, solutions, budgets, BALANCED, 0)
    print("M5 M4b Fraction balanced (2, 1, 1, 17, 3, 23) at 13 and 22. Vertex-only Symbolic.")


def verify_joint_specializations():
    for label, parts, expected, weights in (
        ("parity", parity_parts(6, 6, 1), (16, 1, 12), REGIMES["L"]),
        ("loose cue", cue_parts(4), (3, 1, 3), REGIMES["A"]),
        ("tight cue", cue_parts(1), (2, 1, 0), REGIMES["A"]),
        ("Boolean copy", copy_parts(), (1, 1, 2), REGIMES["C"]),
    ):
        _, combined = joint(parts)
        for oracle, count in zip((*map(instance, parts), combined), expected):
            old = oracle.effort
            effort = lift_prepared(old)
            costs, opens = compare_rows(
                effort, effort.dictionary.full.__getitem__, old.candidates, old.learn, old.solve,
            )
            _, rows = order_oracle(effort, oracle.budgets, costs, opens)
            local_weights = replace(weights, task_weights=oracle.alphas)
            keys = order_keys(effort, local_weights, rows, opens)
            equal(f"M5 {label} counts and full keys", (len(rows), sorted(keys)),
                  (count, sorted(oracle.key(local_weights, row) for row in oracle.rows)))
            run_search(effort, oracle.budgets, local_weights, min(keys, default=None))

    combined, oracle = joint(additive_parts())
    effort = lift_prepared(oracle.effort)
    equal("combined Word and fixed point supported count", len(oracle.rows), 8)
    for name, score in zip(REGIMES, (500, 557, 897, 51)):
        weights = combined.objective_weights(REGIMES[name])
        key = min(oracle.key(weights, row) for row in oracle.rows)
        equal("M5 combined Word and fixed point score", run_search(effort, oracle.budgets, weights, key).objective,
              score)
    print("M5 joint specialization counts and optima agree with the exhaustive M4c oracle.")


def verify_visual_specialization():
    parts, bridge = visual_parts(False)
    joint = combine_specifications(parts, bridge)
    old = joint.effort
    effort = lift_prepared(old)
    costs, opens = compare_rows(effort, effort.dictionary.full.__getitem__, old.candidates, old.learn, old.solve)
    weights = joint.objective_weights(REGIMES["A"])
    count, rows = order_oracle(effort, joint.budgets, costs, opens)
    keys = order_keys(effort, weights, rows, opens)
    oracle = Oracle(old, joint.budgets, joint.task_weights)
    original = oracle.best("M4c visual under A", weights)
    equal("M4c visual per-order keys and counts", (count, len(rows), sorted(keys)),
          (32, 5, sorted(oracle.key(weights, row) for row in oracle.rows)))
    result = run_search(effort, joint.budgets, weights, original.key)
    equal("M4c Visual HVR antichain", (result.dag.vertices, result.dag.edges, metrics(result)),
          (set(effort.candidates), set(), (3, 0, 0, 20, F(59, 10), 227)))
    equal("M4c Visual H score", next(k[0] for k in keys if k[-2] == (0,)), 230)
    print("M5 M4c Visual five passing. HVR antichain 227 versus H 230.")


def main():
    verify_integrated()
    verify_replay_floor()
    verify_word_specializations()
    verify_m4b_specializations()
    verify_joint_specializations()
    verify_visual_specialization()
    print("M5 verification passed.")


if __name__ == "__main__":
    main()
