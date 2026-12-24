#!/usr/bin/env python3
"""Verify fixed automatic references and convex acquisition charges with exact oracles."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import inf

from verify_m4a import (
    BALANCED, COMPRESSION, affine_profile, count_carries, equal, scope, scoped, strict_orders, subsets,
    word_profile,
)
from mastery_dag import (
    Acquire, Address, Alignment, Apply, Bind, Budgets, Call, Choose, Contract, DEFAULT_PARAMS,
    For, Format, Guard, Literal, Match, Miss, Operation, PreparedEffort,
    PreparationModel, Presentation, Primitive, Production, Ref, Release, Request, Return,
    ScopeDictionary, ScopedDAG, ScopedEffort, ScopedPreparationModel, ScopedPreparationRecord,
    Specification, Storage, Theory, TheoryComponent, UnifiedEffort, automatic_entry_loads,
    check_separability, combine_specifications, construct_optimal_dag, construct_optimal_prepared_dag,
    construct_optimal_scoped_dag, construct_optimal_unified_dag, excess_load, glue_disjoint_results,
    is_pareto_efficient_design, is_unified_pareto_efficient, learning_charge, observe, replay,
    root_transfer_keys, solve_fixed_repertoire, subset_dp, synthesize_scopes, unified_subset_dp,
    validate_unified_dag, verify_unified_infeasibility_certificate,
)
from mastery_dag.probes import arithmetic
from reference_grade4 import grade4_full
from mastery_dag.optimize import _order_choices
from mastery_dag.progressive import _frame_keys
from verify_m3 import REGIMES
from verify_m4a_auto import identity_contract, identity_observations, new_context
from verify_m4a_transfer import add_columns, measure_columns, subtract_columns
from verify_m4c import additive_parts, instance
from verify_m5 import integrated_probe, integrated_rows, m4b_fraction, m4b_reciprocal, reversed_alignments, tamper
from verify_s1 import BRING, QUOTIENT, TARGET_BOUNDS, fresh_cut, label, witness
from verify_s1_revisions import offer_fixture


SETTINGS = ((1, 20, 0), (0, 20, 0), (0, 20, 16))


def with_load(params, setting):
    rho, comfort, slope = setting
    return replace(params, routine_share=rho, comfort_load=comfort, overload_slope=slope)


def charge(load, reference, params):
    """Independent form of the charge, using a difference of two hinges."""
    c = params.comfort_load
    return load - (1 - params.routine_share) * reference + params.overload_slope * (
        max(0, load - c) - max(0, reference - c)
    )


class ReplayOracle:
    """Apply per-occurrence prices to trace events and instants without the cost engine."""

    def __init__(self, effort):
        self.effort = effort
        self.observed = effort.observed
        self.dictionary = effort.dictionary
        self.params = effort.params
        self.full = frozenset(self.dictionary.full.values())
        self.traces = {}
        self.rows = {}
        self.terminal_rows = {}
        self.automatic = {}
        self.practice = {}

    def keys(self, skill):
        if skill not in self.practice:
            self.practice[skill] = frozenset().union(*(
                frozenset.intersection(*(root_transfer_keys(replay) for replay in group))
                for z, group in self.observed.replays[skill.schema].items() if z in skill.contexts
            ))
        return self.practice[skill]

    def covers(self, frame, selected):
        if frame.outcome == "miss":
            return self.dictionary.full[frame.candidate] in selected
        return frame.succeeded and any(
            skill.schema == frame.candidate and frame.context in skill.contexts for skill in selected
        )

    def work(self, trace, selected, focal=None):
        p = self.params
        if id(trace) not in self.traces:
            frames = tuple(trace.frames())
            transitions = tuple((a, b) for group in trace.attempt_lists() for a, b in zip(group, group[1:]))
            overhead = len(frames) * p.k + len(transitions) * p.c + sum(
                a.candidate != b.candidate for a, b in transitions
            ) * p.s
            paper = Counter(event.kind for frame in frames for event in frame.events)
            overhead += paper["W"] * p.d_W + paper["R"] * p.d_R
            event_prices = {"F": p.f, "P": p.p, "T": p.r, "I": p.i}
            occurrences = []
            for frame in frames:
                actions, holdings = _frame_keys(frame)
                direct = tuple((event_prices[event.kind], actions.get(i))
                               for i, event in enumerate(frame.events) if event.kind in event_prices)
                occurrences.append((frame, direct, {h.id: holdings.get(h.id) for h in frame.holdings}))
            self.traces[id(trace)] = trace, overhead, occurrences
        _, total, occurrences = self.traces[id(trace)]
        holding_weights = {}
        for frame, direct, holdings in occurrences:
            active = focal if focal is not None and frame is trace.attempts[0] else selected
            if self.covers(frame, active):
                holding_weights.update(dict.fromkeys(holdings, 0))
                continue
            practiced = frozenset().union(*(
                self.keys(skill) for skill in active if skill.schema == frame.candidate and frame.succeeded
            ))
            total += sum(value * (p.procedural_residual if key in practiced else 1) for value, key in direct)
            holding_weights.update({
                unit: p.procedural_residual if key in practiced else 1 for unit, key in holdings.items()
            })
        peak = max(instant.shared + sum(holding_weights[unit] for unit in instant.private_holdings)
                   for instant in trace.instants)
        return total + p.w * peak, peak

    def reference(self, head):
        minima = []
        for z, group in self.observed.replays[head.schema].items():
            if z in head.contexts:
                key = head.schema, z
                if key not in self.automatic:
                    self.automatic[key] = min(self.work(trace, self.full)[0] for trace in group)
                minima.append(self.automatic[key])
        return max(minima)

    def entries(self, head, selected, *, check_replays=False):
        proper = {s for s in selected if s.schema == head.schema and s.contexts < head.contexts}
        discount = max((r.credit for r in self.effort.preparation.records
                        if r.target == head and r.background <= selected), default=F())
        rows = {}
        for z, group in self.observed.replays[head.schema].items():
            if z not in head.contexts:
                continue
            costs = []
            for trace in group:
                guided = self.work(trace, selected, proper)[0]
                floor = self.work(trace, selected | {head})[0]
                value = max(floor, guided - discount)
                costs.append(value)
                if check_replays:
                    equal("independent same-replay floor and prepared work",
                          self.effort.prepared_work(head, trace, selected), value)
                    equal("independent unscreened work and peak",
                          self.effort.work(trace, selected), self.work(trace, selected))
            rows[z] = min(costs)
        return rows

    def raw(self, head, selected):
        key = head, selected
        if key not in self.rows:
            self.rows[key] = max(self.entries(head, selected).values())
        return self.rows[key]

    def terminal(self, selected, request):
        key = selected, request
        if key not in self.terminal_rows:
            schemas = {s.schema for s in selected}
            cues = Counter(h.cue for h in schemas)
            minima = tuple(min((
                self.work(trace, selected)[0] + self.params.lam * sum(
                    cues[f.candidate.cue] - (f.candidate in schemas) for f in trace.frames()
                )
                for trace in group
                if trace.answer is not None and all(self.covers(f, selected) for f in trace.attempts)
            ), default=inf) for group in self.observed.target_runs[request])
            self.terminal_rows[key] = minima
        return self.terminal_rows[key]


def check_settings():
    equal("exact default load setting", (
        DEFAULT_PARAMS.routine_share, DEFAULT_PARAMS.comfort_load, DEFAULT_PARAMS.overload_slope,
    ), SETTINGS[0])
    for name, invalid in (
        ("routine_share", (-1, F(4, 3))), ("comfort_load", (0, -1)), ("overload_slope", (-1,)),
    ):
        for val in (True, False, 1.0, "1", *invalid):
            try:
                replace(DEFAULT_PARAMS, **{name: val})
            except ValueError as e:
                assert name in str(e)
            else:
                raise AssertionError(f"{name} accepted {val!r}")
        assert type(getattr(replace(DEFAULT_PARAMS, **{name: 1}), name)) is F
    params = with_load(replace(DEFAULT_PARAMS, p=F(1, 2), w=F(3, 2)), (F(1, 3), F(13, 3), F(5, 7)))
    equal("slope below, at and above fractional kink", tuple(
        learning_charge(load, F(3), params) for load in (F(4), F(13, 3), F(14, 3))
    ), (2, F(7, 3), F(61, 21)))
    equal("reference above comfort and zero excess", tuple(
        learning_charge(load, F(5), params) for load in (F(5), F(11, 2))
    ), (F(5, 3), F(53, 21)))
    huge = F(1 << 100, 7)
    equal("core charge keeps arbitrary rational precision", learning_charge(huge, F(5), params),
          charge(huge, F(5), params))
    return params


def check_masks(oracle):
    effort = oracle.effort
    skills = effort.candidates
    references = {head: oracle.reference(head) for head in skills}
    for selected in subsets(skills):
        for q in effort.requests:
            equal("independent open input minima", tuple(row.cost for row in effort.solve(q, selected).inputs),
                  oracle.terminal(selected, q))
        for head in skills:
            if head in selected:
                continue
            entries = oracle.entries(head, selected, check_replays=True)
            load = oracle.raw(head, selected)
            reference = references[head]
            equal("independent certification rows", effort.certification_costs(head, selected), entries)
            equal("raw capacity and fixed reference at each mask",
                  (effort.learn(head, selected), effort.reference_load(head)), (load, reference))
            excess = load - reference
            assert effort.params.k <= reference <= load
            equal("exact nonnegative excess", excess_load(load, reference), excess)
            phi = charge(load, reference, effort.params)
            equal("independent acquisition price", effort.charge(effort.dictionary.index[head], load), phi)
            for other in set(skills) - selected - {head}:
                more = selected | {other}
                after = oracle.raw(head, more)
                after_phi = charge(after, reference, effort.params)
                assert 0 <= after - reference <= excess
                assert after <= load and after_phi <= phi
                equal("strict-drop equivalence", (after - reference < excess, after_phi < phi),
                      (after < load, after < load))
    cache = automatic_entry_loads(effort.observed, effort.params)
    assert cache is automatic_entry_loads(effort.observed, replace(effort.params))
    return references


@cache
def all_orders(skills):
    return tuple(row for block in subsets(skills) for row in strict_orders(tuple(s for s in skills if s in block)))


def order_keys(oracle, budgets, weights, total, passing):
    effort = oracle.effort
    ids, full = effort.dictionary.index, effort.dictionary.full
    bounds = budgets.bounds_for(effort.observed)
    alphas = weights.weights_for(effort.observed)
    keys = []
    orders = all_orders(effort.candidates)
    equal("strict-order universe size", len(orders), total)
    for relation, prep, covers in orders:
        selected = frozenset(prep)
        if any(s != full[s.schema] and (s, full[s.schema]) not in relation for s in selected):
            continue
        minima = {q: oracle.terminal(selected, q) for q in bounds}
        if any(max(minima[q]) > b for q, b in bounds.items()):
            continue
        raw = {s: oracle.raw(s, before) for s, before in prep.items()}
        if any(load > budgets.learn_budget for load in raw.values()) or any(
            oracle.raw(s, prep[s] - {x}) <= raw[s] for x, s in covers
        ):
            continue
        phi = sum((charge(load, oracle.reference(s), effort.params) for s, load in raw.items()), F())
        D = sum((alphas[q] * sum((mass * d for mass, d in zip(q.masses, minima[q])), F())
                 for q in bounds), F())
        n, r = len(prep), len(relation)
        J = weights.w_V * n + weights.w_R * r + weights.w_L * phi + weights.w_D * D
        keys.append((J, n, r, phi, D, len(covers), tuple(sorted(map(ids.__getitem__, selected))),
                     tuple(sorted((ids[x], ids[s]) for x, s in covers))))
    equal("independent admissible count", len(keys), passing)
    return sorted(keys)


def check_supported_orders(oracle, budgets, keys):
    effort = oracle.effort
    ids, full = effort.dictionary.index, effort.dictionary.full
    bounds = budgets.bounds_for(effort.observed)
    culmination = tuple((ids[s], ids[full[s.schema]]) for s in effort.candidates if s != full[s.schema])
    enumerated = set()
    for selected in subsets(effort.candidates):
        if any(max(oracle.terminal(selected, q)) > b for q, b in bounds.items()):
            continue
        vertices = tuple(sorted(ids[s] for s in selected))
        for r, phi, edges in _order_choices(
            effort.mask(selected), effort.order_support, effort.learning, budgets.learn_budget, culmination,
            charge=effort.charge,
        ):
            enumerated.add((vertices, r, phi, edges))
    equal("support-based enumeration agrees with every passing independent strict order", enumerated,
          {(vertices, r, phi, edges) for _, _, r, phi, _, _, vertices, edges in keys})


def check_order_search(oracle, budgets, weights, total, passing, expected, *, pareto=False):
    effort = oracle.effort
    keys = order_keys(oracle, budgets, weights, total, passing)
    check_supported_orders(oracle, budgets, keys)
    winner = construct_optimal_unified_dag(effort, budgets, weights)
    equal("canonical objective and full key", (winner.objective, winner.key),
          (expected, keys[0] if keys else None))
    if not keys:
        assert verify_unified_infeasibility_certificate(effort, budgets, winner.certificate)
        return winner, keys
    report = validate_unified_dag(effort, winner.dag, budgets)
    assert report.admissible and report == winner.report
    check_report(oracle, winner.dag, report)
    equal("result exposes raw total and charge separately", (winner.L, winner.Phi),
          (report.total_learn_effort, keys[0][3]))
    if not effort.preparation.records:
        scoped_result = construct_optimal_scoped_dag(ScopedEffort(effort.dictionary, effort.params), budgets, weights)
        equal("empty offers preserve scoped objective and raw total",
              (scoped_result.key, scoped_result.Phi, scoped_result.L), (winner.key, winner.Phi, winner.L))
    if pareto:
        points = []
        for _, n, r, phi, D, e, vertices, edges in keys:
            skills = effort.candidates
            selected = frozenset(skills[i] for i in vertices)
            means = tuple(sum((m * d for m, d in zip(q.masses, oracle.terminal(selected, q))), F())
                          for q in effort.requests)
            dag = ScopedDAG(effort.dictionary, selected, ((skills[i], skills[j]) for i, j in edges))
            points.append((dag, (n, r, phi, *means, e), (n, r, phi, D)))
        for dag, detailed, priced in points:
            for primary, point, index in ((False, detailed, 1), (True, priced, 2)):
                dominated = any(row[index] != point and all(x <= y for x, y in zip(row[index], point))
                                for row in points)
                equal("independent Pareto membership", is_unified_pareto_efficient(
                    effort, budgets, dag, primary=primary,
                ), not dominated)
    return winner, keys


def check_report(oracle, dag, report):
    raw = {s: oracle.raw(s, dag.predecessors(s)) for s in dag.vertices}
    references = {s: oracle.reference(s) for s in dag.vertices}
    excesses = {s: l - references[s] for s, l in raw.items()}
    charges = {s: charge(l, references[s], oracle.params) for s, l in raw.items()}
    equal("independently repriced head diagnostics",
          (report.step_costs, report.reference_loads, report.excess_loads, report.learning_charges),
          (raw, references, excesses, charges))
    equal("exact validation totals", (
        report.total_learn_effort, report.total_reference_load, report.total_excess_load, report.total_learning_charge,
    ), tuple(sum(row.values(), F()) for row in (raw, references, excesses, charges)))
    equal("validation Phi", report.Phi, sum(charges.values(), F()))


def check_dp(oracle, budget):
    effort = oracle.effort
    reachable = set()
    for block in subsets(effort.candidates):
        choices = {}
        for chain in permutations(block):
            raw = [oracle.raw(s, frozenset(chain[:i])) for i, s in enumerate(chain)]
            if all(load <= budget for load in raw):
                choices[chain] = sum((charge(load, oracle.reference(s), oracle.params)
                                      for s, load in zip(chain, raw)), F())
        if choices:
            reachable.add(effort.mask(block))
        dp = unified_subset_dp(effort, block, budget)
        equal("subset DP agrees with affordable permutations",
              (dp.cost, choices.get(dp.witnessing_chain, inf)),
              (min(choices.values(), default=inf),) * 2)
        equal("DP reachable submasks", set(dp.reachable_masks),
              {mask for mask in reachable if mask & ~effort.mask(block) == 0})


def hold(count, fmt, *, private):
    slots = tuple(Address(Storage(f"item {i}", fmt, private=private)) for i in range(count))
    return (*(Acquire(slot, Literal(True)) for slot in slots), *(Release(slot) for slot in slots))


def branch_probe(kind):
    flag = Format("load probe flag", lambda x: type(x) is bool)
    child = Contract("Child flag", flag, flag, lambda _, ans: type(ans) is bool, rank=0)
    goal = Contract("Produce true", flag, flag, lambda _, ans: ans is True, rank=1)
    edit = Primitive(child, "P", lambda x: x)
    x = Ref("input")
    true = Guard("true flag", bool)
    call = Call(child, x)
    entries = (False,)
    if kind == "joint":
        children = (Production("private child", (*hold(2, flag, private=True), Return(Literal(True)))),)
        body = Bind("flag", call), *hold(3, flag, private=True)
    elif kind == "switch":
        children = (
            Production("shared child", (*hold(2, flag, private=False), Return(Literal(True)))),
            Production("private child", (*hold(3, flag, private=True), Return(Literal(False)))),
        )
        body = (Match(true, call, (), tuple(Bind(f"edit {i}", Apply(edit, x)) for i in range(3))),)
    elif kind == "crossing":
        children = (
            Production("private child", (*hold(2, flag, private=True), Return(Literal(True)))),
            Production("cheap child", (Return(Literal(False)),)),
        )
        body = (Match(true, call, (), hold(3, flag, private=True)),)
    else:
        children = (Production("private child", (*hold(3, flag, private=True), Return(Literal(True)))),)
        body = (Match(true, x, (Bind("flag", call),), hold(2, flag, private=False)),)
        entries = False, True
    parent = Production("true parent", (*body, Return(Literal(True))))
    q = Request("true", goal, tuple(flag.represent(v) for v in entries))
    observed = observe(Specification(Theory(), Presentation(
        (Operation(goal, (parent,)), Operation(child, children)),
    ), (q,)))
    return ScopeDictionary(observed)


def ties_and_misses():
    operation = identity_contract("Tied shared and private peaks")
    x = Ref("input")
    guard = Guard("accepted input", lambda n: n < 4)
    edit = Primitive(operation, "P", lambda n: n)
    shared = Address(Storage("shared", operation.output))
    private = Address(Storage("private", operation.output, private=True))
    body = (
        Acquire(shared, x), Release(shared),
        For("trip", Literal((0, 1)), Literal(2), (
            Acquire(private, x), Bind("edit", Apply(edit, x)), Release(private),
        )),
        Match(guard, x, (Return(x),), (Miss(),)),
    )
    observed, _ = identity_observations(operation, (
        Production("Guarded", body, guard=guard), Production("Fallback", (Return(x),)),
    ), (1, 2, 3, 4))
    parent = Contract("Call guarded or fallback", operation.input, operation.output, lambda x, y: x == y, rank=1)
    caller = Operation(parent, (Production("Call lower", (Return(Call(operation, x, cap=2)),)),))
    spec = observed.space.specification
    observed = observe(replace(spec, presentation=Presentation((*spec.presentation.operations, caller)),
                               requests=(*spec.requests, Request("Call at four", parent, (parent.input.represent(4),)))))
    method, = (h for h in observed.candidates if h.name == "Guarded")
    left = scope(observed, method, "left and middle", lambda z: z.argument.syntax <= 2)
    right = scope(observed, method, "middle and right", lambda z: z.argument.syntax >= 2)
    return scoped(observed, left, right).dictionary, left, right


def check_adversarial(fractional):
    dictionaries = {kind: branch_probe(kind) for kind in ("joint", "switch", "crossing", "changing worst")}
    ties, left, right = ties_and_misses()
    dictionary = dictionaries["crossing"]
    head, private, cheap = dictionary.skills
    alignment = Alignment(True, True, bool, bool)
    offer = ScopedPreparationRecord(head, {cheap}, (alignment,), 5)
    prepared = ScopedPreparationModel(dictionary, (offer,))
    for params in (*[with_load(DEFAULT_PARAMS, setting) for setting in SETTINGS], fractional):
        for kind, dictionary in dictionaries.items():
            effort = UnifiedEffort(dictionary, prepared if kind == "crossing" else None, params)
            check_masks(ReplayOracle(effort))
        effort = UnifiedEffort(ties, params=params)
        oracle = ReplayOracle(effort)
        check_masks(oracle)
        full = ties.full[left.schema]
        miss, = replay(effort.observed.space, full.schema, new_context(full.schema.operation, 4))
        parent, = (s for s in effort.candidates if s.schema.name == "Call lower")
        nested, = (t for group in effort.observed.replays[parent.schema].values() for t in group
                   if any(f.outcome == "miss" for f in t.frames()))
        trace, = next(group for z, group in effort.observed.replays[full.schema].items()
                      if z.argument.syntax == 3)
        equal("overlapping scopes union to full success coverage", left.contexts | right.contexts, full.contexts)
        assert left.contexts & right.contexts and left.contexts != right.contexts
        for selected in subsets(effort.candidates):
            equal("exact miss and tied-peak work at every mask", (
                effort.work(miss, selected), effort.work(trace, selected),
            ), (oracle.work(miss, selected), oracle.work(trace, selected)))
        equal("a literal full certification removes direct work on a miss",
              (effort.work(miss, {left, right})[0] - effort.work(miss, {full})[0]), 2 * (params.i + params.p))
        equal("the same miss rule holds inside a successful isolated replay", (
            effort.work(nested, {left, right})[0] - effort.work(nested, {full})[0]
        ), 2 * (params.i + params.p))
        if params == fractional:
            equal("fractional replay peak and charge with nontrivial excess", (
                effort.work(trace), effort.work(trace, {left}), effort.reference_load(full),
                effort.charge(ties.index[full], effort.learn(full, {left})),
            ), ((F(11, 2), F(1)), (F(13, 4), F(1)), F(5, 2), F(19, 12)))

    effort = UnifiedEffort(dictionaries["joint"])
    head, child = effort.candidates
    trace, = next(iter(effort.observed.replays[head.schema].values()))
    pairs = tuple((effort.work(trace, M)[0], effort.work(trace, M | {head})[0])
                  for M in (frozenset(), frozenset({child})))
    equal("joint peak has unchanged attempt and increasing moving gap", (pairs, tuple(a - b for a, b in pairs)),
          (((11, 8), (11, 2)), (3, 9)))
    equal("joint peak fixed reference and excesses",
          (effort.reference_load(head), tuple(excess_load(a, effort.reference_load(head)) for a, _ in pairs)),
          (2, (9, 9)))

    effort = UnifiedEffort(dictionaries["switch"])
    head, shared, private = effort.candidates
    group, = effort.observed.replays[head.schema].values()
    pairs = tuple(tuple((effort.work(trace, M)[0], effort.work(trace, M | {head})[0]) for trace in group)
                  for M in (frozenset(), frozenset({private})))
    equal("replay switch pairs and moving minima gap", (pairs, tuple(min(a for a, _ in row) - min(b for _, b in row)
                                                                      for row in pairs)),
          ((((8, 8), (14, 11)), ((8, 8), (5, 2))), (0, 3)))
    equal("replay switch fixed reference and excesses", (
        effort.reference_load(head), tuple(effort.learn(head, M) - effort.reference_load(head) for M in ((), {private})),
    ), (2, (6, 3)))

    effort = UnifiedEffort(dictionaries["crossing"], prepared)
    head, _, cheap = effort.candidates
    group, = effort.observed.replays[head.schema].values()
    equal("M5 same-replay crossing with credit five", {
        (effort.work(t, {cheap})[0], effort.work(t, {head, cheap})[0], effort.prepared_work(head, t, {cheap}))
        for t in group
    }, {(8, 8, 8), (11, 2, 6)})
    equal("floor precedes replay minimum", effort.learn(head, {cheap}), 6)

    effort = UnifiedEffort(dictionaries["changing worst"])
    head, child = effort.candidates
    equal("the strict worst entry changes while the automatic reference stays fixed", (
        tuple(effort.certification_costs(head).values()), tuple(effort.certification_costs(head, {child}).values()),
        effort.reference_load(head),
    ), ((7, 11), (7, 2), 7))


def check_priced_separation():
    flag = Format("separation flag", lambda x: type(x) is bool)
    goal = Contract("Return input flag", flag, flag, lambda x, y: x is y)
    x = Ref("input")
    edit = Primitive(goal, "P", lambda x: x)
    body = Match(Guard("edits", bool), Choose(Literal((True, False))),
                 tuple(Bind(f"edit {i}", Apply(edit, x)) for i in range(3)), hold(1, flag, private=False))
    q = Request("flag", goal, (flag.represent(True),))
    observed = observe(Specification(Theory(), Presentation((
        Operation(goal, (Production("return flag", (body, Return(x))),)),
    )), (q,)))
    head, = observed.candidates
    z, = observed.contexts(head)
    edits, shared = observed.replays[head][z]
    # Pin the replay rows separately while holding the terminal rows and label identities fixed.
    local = replace(observed, replays={head: {z: (edits,)}})
    joint = replace(observed, replays={head: {z: (shared,)}})
    for i, setting in enumerate((*SETTINGS, (1, 3, 2))):
        params = with_load(DEFAULT_PARAMS, setting)
        before, after = (PreparedEffort(PreparationModel(o), params) for o in (local, joint))
        equal("identical raw rows with distinct automatic references",
              (before.learn(head), after.learn(head), before.reference_load(head), after.reference_load(head)),
              (4, 4, 1, 4))
        report = check_separability((before,), after)
        equal("raw head and terminal thresholds agree", (report.learning_mismatch, report.task_mismatch), (None, None))
        equal("separation also requires the reference constant", report.separable, i == 0)
        if i:
            equal("exact mismatch charge at equal raw load", (report.charge_mismatch.local, report.charge_mismatch.joint),
                  ((3, 0) if i < 3 else (6, 4)))


def check_affine():
    observed, _ = affine_profile()
    h, = observed.candidates
    stage = scope(observed, h, "short Affine", lambda z: z.argument.syntax[1] <= 1)
    for dictionary in (scoped(observed, stage).dictionary, synthesize_scopes(observed)[0]):
        short, full = dictionary.skills
        for setting, expected_phi, expected_score, full_score in zip(
            SETTINGS, (F(83, 4), F(51, 4), F(51, 4)), (F(111, 4), F(79, 4), F(79, 4)), (36, 32, 208),
        ):
            effort = UnifiedEffort(dictionary, params=with_load(DEFAULT_PARAMS, setting))
            oracle = ReplayOracle(effort)
            equal("Affine references and raw attempts", (
                check_masks(oracle), effort.learn(short), effort.learn(full), effort.learn(full, {short}),
            ), ({short: 4, full: 4}, 10, 31, F(43, 4)))
            for t, passing in ((10, 0), (11, 1), (12, 1), (31, 2)):
                budget = Budgets(t, 4)
                winner, keys = check_order_search(oracle, budget, BALANCED, 6, passing, expected_score if passing else None)
                if passing:
                    equal("Affine chain and exact charge", (winner.dag.edges, winner.Phi), ({(short, full)}, expected_phi))
                if t == 31:
                    equal("Affine full-only score", next(key[0] for key in keys if key[1] == 1), full_score)
                check_order_search(oracle, budget, COMPRESSION, 6, passing,
                                   (100 if t == 31 else 210) if passing else None)


def check_add():
    q = arithmetic.request(arithmetic.ADD, ("12", "26"), ("47", "86"), ("312", "126"))
    observed = observe(replace(arithmetic.build(), requests=(q,)))
    digit, add = observed.candidates
    width = scope(observed, add, "W", lambda z: max(map(len, z.argument.syntax)) <= 2)
    zero = scope(observed, add, "Z", lambda z: count_carries(z.argument.syntax) == 0)
    dictionary = scoped(observed, width, zero).dictionary
    g, full = dictionary.full[digit], dictionary.full[add]
    direct, via_width, via_zero = ({(g, full)}, {(g, width), (width, full)}, {(g, zero), (zero, full)})
    ids = dictionary.index

    def scores(keys):
        return tuple(next(key[0] for key in keys if set(key[-1]) == {(ids[x], ids[y]) for x, y in edges})
                     for edges in (direct, via_width, via_zero))

    for i, setting in enumerate(SETTINGS):
        effort = UnifiedEffort(dictionary, params=with_load(DEFAULT_PARAMS, setting))
        oracle = ReplayOracle(effort)
        equal("Mental Add reference map", check_masks(oracle), {g: 1, width: 10, zero: 12, full: 12})
        equal("Mental Add per-entry attempt and open costs", (
            *(tuple(effort.certification_costs(full, bg).values()) for bg in ({g}, {g, width}, {g, zero})),
            oracle.terminal(frozenset({g, full}), q),
        ), ((9, 12, 15), (7, 10, F(51, 4)), (7, 12, 12), (7, 10, 12)))
        expected = (F(92, 3), F(521, 12), F(137, 3)) if i == 0 else (F(53, 3), F(245, 12), F(62, 3))
        for t, passing in ((15, 3), (30, 8)):
            winner, keys = check_order_search(oracle, Budgets(t, 12), BALANCED, 318, passing, expected[0])
            equal("Mental Add wins by merging and keeps the same mean", (winner.dag.edges, winner.D), (direct, F(29, 3)))
            equal("Mental Add direct and both chains", scores(keys), expected)
        equal("Mental Add highest fresh load", max(effort.learn(s) for s in dictionary.skills), 21)
    for slope, expected, edges in (
        (0, F(53, 3), direct), (1, F(62, 3), direct), (F(11, 9), F(64, 3), direct), (2, F(263, 12), via_width),
    ):
        effort = UnifiedEffort(dictionary, params=with_load(DEFAULT_PARAMS, (0, 12, slope)))
        oracle = ReplayOracle(effort)
        check_masks(oracle)
        winner, keys = check_order_search(oracle, Budgets(30, 12), BALANCED, 318, 8, expected, pareto=True)
        equal("strict overload reversal and vertex tie-break", winner.dag.edges, edges)
        merge, split, via_z = scores(keys)
        equal("exact split objective difference", merge - split, (1 + 9 * slope) / F(4) - 3)
        if slope == 2:
            equal("reversal scores and raw sum", (split, merge, via_z, winner.L),
                  (F(263, 12), F(71, 3), F(80, 3), F(111, 4)))
            equal("a raw-sum dominator can lose on Phi",
                  sum((oracle.raw(s, bg) for s, bg in ((g, frozenset()), (full, frozenset({g})))), F()), 18)
    print("Affine and Mental Add exact orders passed. At gamma=2 the width chain scores 263/12 versus 71/3.")


def check_words():
    observed, encode, decode = word_profile()
    enc, dec, em = observed.candidates
    stage = scope(observed, enc, "short Encode", lambda z: len(set(z.argument.syntax)) == 1)
    for dictionary, total, counts in (
        (ScopeDictionary(observed), 32, (0, 0, 2)),
        (scoped(observed, stage).dictionary, 318, (0, 1, 4)),
        (synthesize_scopes(observed)[0], 5552, (0, 2, 10)),
    ):
        e, d, m = (dictionary.full[h] for h in (enc, dec, em))
        merge_edges = {(m, d)}
        split_edges = {(stage, e), *merge_edges}
        for i, setting in enumerate(SETTINGS):
            params = with_load(DEFAULT_PARAMS, setting)
            effort = UnifiedEffort(dictionary, params=params)
            oracle = ReplayOracle(effort)
            refs = check_masks(oracle)
            equal("Word full references and raw attempts", (
                refs[e], refs[d], refs[m], effort.learn(e), effort.learn(m), effort.learn(d, {m}),
            ), (1, 8, 1, 28, 2, 15))
            if total != 32:
                equal("Word staged Encode reference, attempts, and excesses", (
                    refs[stage], effort.learn(stage), effort.learn(e, {stage}),
                    tuple(excess_load(l, F(1)) for l in (F(10), F(28), F(67, 4))),
                ), (1, 10, F(67, 4), (9, 27, F(63, 4))))
                long, = (trace for z, group in observed.replays[enc].items()
                         if z.argument.syntax == "aabbaabb" for trace in group)
                keys, _ = _frame_keys(long.attempts[0])
                practiced = oracle.keys(stage)
                equal("long Encode practiced occurrence count", (len(keys), sum(k in practiced for k in keys.values())),
                      (24, 15))
                offer = ScopedPreparationRecord(e, {stage}, (Alignment("aa", "aa", str, str),), 1)
                prepared = UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, (offer,)), params)
                equal("unit offer on prepared Encode", prepared.learn(e, {stage}), F(63, 4))
                check_masks(ReplayOracle(prepared))
            split_score, merge_score = (F(235, 4), F(191, 4), F(191, 4))[i], (58, 48, 176)[i]
            for t, passing in zip((15, 17, 28), counts):
                split_wins = total != 32 and (t == 17 or i > 0)
                expected = (split_score if split_wins else merge_score) if passing else None
                winner, keys = check_order_search(
                    oracle, Budgets(t, {encode: 1, decode: 8}), BALANCED, total, passing, expected,
                )
                if passing:
                    equal("Word split versus merge and no Decode stage",
                          (winner.dag.edges, winner.n, winner.r, winner.e, winner.D),
                          (split_edges, 4, 2, 2, 9) if split_wins else (merge_edges, 3, 1, 1, 9))
                if t == 28:
                    equal("Word merged score under the same loose budget", next(key[0] for key in keys if key[1] == 3),
                          merge_score)
    print("Word exact orders passed. At t=28 the split wins under N and O, and the merge wins under L.")


def check_integrated():
    dictionary, q, direct, alignments = integrated_probe()
    a, b, v, m = dictionary.skills
    rescue = ScopedPreparationRecord(a, {m}, alignments, 3)
    reverse = ScopedPreparationRecord(m, {a}, reversed_alignments(alignments), 4)
    saturated = ScopedPreparationRecord(a, {m}, alignments, 100)
    bridge = ScopedPreparationRecord(v, {a}, alignments, 100)
    joint = ScopedPreparationRecord(a, {m, v}, alignments, 5)
    whole = ScopeDictionary(dictionary.observed)
    for i, setting in enumerate(SETTINGS):
        params = with_load(DEFAULT_PARAMS, setting)
        for records, discounts in (
            ((rescue,), (3, 0, 0)), ((rescue, reverse), (3, 4, 0)), ((rescue, saturated), (100, 0, 0)),
            ((rescue, bridge), (3, 0, 100)), ((rescue, joint), None), ((), (0, 0, 0)),
        ):
            effort = UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, records), params)
            oracle = ReplayOracle(effort)
            equal("M5 integrated references through all offer variants", check_masks(oracle), {a: 4, b: 4, v: 2, m: 1})
            if discounts is not None:
                integrated_rows(effort, q, direct, *discounts)
            else:
                equal("offers require literal joint backgrounds", tuple(
                    effort.learn(a, bg) for bg in ({m}, {v}, {m, v}, {b, v})
                ), (7, 10, 5, 10))
            if records == (rescue,):
                budgets = Budgets(9, 5)
                check_dp(oracle, 9)
                c, _ = check_order_search(oracle, budgets, REGIMES["C"], 318, 2, 330)
                equal("M5 compression shape and charge", (c.dag.edges, c.Phi, c.L),
                      ({(m, a), (a, b)}, F(95 if i == 0 else 59, 4), F(95, 4)))
                equal("M5 rescue exact attempts", tuple(c.report.step_costs[s] for s in (m, a, b)), (9, 7, F(31, 4)))
                result, _ = check_order_search(
                    oracle, budgets, REGIMES["A"], 318, 2, F(655 if i == 0 else 611, 4), pareto=True,
                )
                equal("M5 fluency adds bridge at its exact price and mean",
                      (result.dag.edges, result.report.step_costs[v], result.D),
                      ({(m, a), (a, b), (m, v)}, 3, F(17, 6)))
            elif records == (rescue, reverse):
                check_dp(oracle, 8)
                check_dp(oracle, 10)
                budgets = Budgets(8, 5)
                failed, _ = check_order_search(oracle, budgets, REGIMES["A"], 318, 0, None)
                cert = failed.certificate
                assert not verify_unified_infeasibility_certificate(effort, budgets, replace(cert, root=tamper(cert.root)))
                assert not verify_unified_infeasibility_certificate(effort, Budgets(10, 5), cert)
                result, keys = check_order_search(
                    oracle, Budgets(10, 5), REGIMES["A"], 318, 7, F(643 if i == 0 else 599, 4), pareto=True,
                )
                pair = {(a, b), (m, v)}
                equal("reciprocal winner shape", result.dag.edges, {(a, b)} if i == 0 else pair)
                for edges, score, pairs in (
                    ({(a, b)}, F(643 if i == 0 else 611, 4), 1),
                    (pair, F(643 if i == 0 else 599, 4), 2),
                    ({*pair, (a, m)}, F(651 if i == 0 else 607, 4), 4),
                ):
                    edge_ids = {(dictionary.index[x], dictionary.index[s]) for x, s in edges}
                    key = next(key for key in keys if set(key[-1]) == edge_ids)
                    equal("M5 reciprocal alternative score and compulsory pairs", (key[0], key[2]), (score, pairs))
            elif not records:
                check_order_search(oracle, Budgets(9, 5), REGIMES["C"], 318, 0, None)
        oracle = ReplayOracle(UnifiedEffort(whole, params=params))
        check_masks(oracle)
        check_order_search(oracle, Budgets(9, 5), REGIMES["C"], 32, 0, None)
    print("M5 rescue and reciprocal exact orders, affordable permutations, and tampered certificates passed.")


def check_diamond_and_pairs():
    required = {"D0": (), "A": ("D0",), "B": ("D0",), "C": ("A", "B")}
    for isolated in (False, True):
        parents = {**required, "Z": ()} if isolated else required
        base, labels = offer_fixture(
            {s: 1 + len(tails) for s, tails in parents.items()},
            [(s, group, len(group)) for s, tails in parents.items() for group in subsets(tails) if group],
        )
        expected_covers = {(labels[x], labels[s]) for s, tails in parents.items() for x in tails}
        a, b, c, d = (labels[s] for s in ("A", "B", "C", "D0"))
        linear = ScopedDAG(base.dictionary, labels.values(), {(d, a), (a, b), (b, c)})
        for i, setting in enumerate(SETTINGS):
            effort = UnifiedEffort(base.dictionary, base.preparation, with_load(base.params, setting))
            oracle = ReplayOracle(effort)
            assert set(check_masks(oracle).values()) == {1}
            expected = 17 + isolated * 3 if i == 0 else 13 + isolated * 2
            result, _ = check_order_search(oracle, Budgets(1, 1), BALANCED, 5552 if isolated else 318, 1, expected)
            equal("diamond exact order and ideals", (
                result.dag.edges, result.n, result.r, depth(result.dag), len(result.dag.ideals()), result.D,
            ), (expected_covers, 4 + isolated, 5, 2, 6 << isolated, 4 + isolated))
            report = validate_unified_dag(effort, linear, Budgets(1, 1))
            equal("linear extension fails the raw cover test at every setting",
                  (report.budget_feasible, report.admissible, tuple(row.edge for row in report.unsupported_covers)),
                  (True, False, ((a, b),)))
            check_order_search(oracle, Budgets(F(9, 10), 1), BALANCED, 5552 if isolated else 318, 0, None)
            cyclic = validate_unified_dag(effort, ScopedDAG(base.dictionary, {a, b}, {(a, b), (b, a)}), Budgets(1, 1))
            equal("cyclic proposals have no per-head learning accounting", (
                cyclic.reference_loads, cyclic.excess_loads, cyclic.learning_charges, cyclic.Phi,
                cyclic.total_reference_load, cyclic.total_excess_load,
            ), ({}, {}, {}, None, None, None))

    ancestry = tuple(f"ancestor {i:02}" for i in range(20))
    for shared in (False, True):
        fresh = {**dict.fromkeys(ancestry, 1), "U": 5, "V": 5 if shared else 4}
        rules = [("U", ancestry, 1)]
        rules.extend((("V", ancestry, 1), ("V", (*ancestry, "U"), 3)) if shared else (("V", ("U",), 2),))
        base, labels = offer_fixture(fresh, rules)
        u, v = labels["U"], labels["V"]
        ancestors = frozenset(labels[s] for s in ancestry)
        fixed = {(x, u) for x in ancestors}
        required = {(x, v) for x in ancestors} if shared else set()
        for setting in SETTINGS:
            effort = UnifiedEffort(base.dictionary, base.preparation, with_load(base.params, setting))
            oracle = ReplayOracle(effort)
            assert all(oracle.reference(s) == 1 for s in labels.values())

            def price(s, earlier):
                return oracle.raw(s, frozenset(earlier))

            # Every label is its own task. The raw bound forces all ancestors of U
            # and, in the shared case, of V. Only U < V can add a supported cover.
            equal("U requires its entire ancestry", (
                price(u, ancestors), {price(u, (ancestors - {x}) | {v}) for x in ancestors},
            ), (4, {5}))
            equal("V's only optional direct support is U", (
                price(v, ancestors), price(v, ancestors | {u}),
                {price(v, (ancestors - {x}) | {u}) for x in ancestors},
            ), (4, 2, {5 if shared else 2}))
            assert all(price(x, set(labels.values()) - {x}) == price(x, ()) == 1 for x in ancestors)
            without = ScopedDAG(base.dictionary, labels.values(), fixed | required)
            with_help = ScopedDAG(base.dictionary, labels.values(), fixed | {(u, v)})
            budgets = Budgets(4, 1)
            reports = tuple(validate_unified_dag(effort, dag, budgets) for dag in (without, with_help))
            assert all(report.admissible for report in reports)
            for dag, report in zip((without, with_help), reports):
                check_report(oracle, dag, report)
            pair_delta = len(with_help.transitive_closure) - len(without.transitive_closure)
            equal("pair tradeoff exact pair cost and charge saving", (
                pair_delta, reports[0].Phi - reports[1].Phi,
            ), (1 if shared else 21, 2))
            result = construct_optimal_unified_dag(effort, budgets, BALANCED)
            equal("pair tradeoff canonical result", result.dag, with_help if shared else without)
    print("S1 diamond, isolated label, raw cover checks, and pair tradeoff passed.")


def check_identities(fractional):
    params_list = (*[with_load(DEFAULT_PARAMS, setting) for setting in SETTINGS], fractional)
    for params in params_list:
        # Whole, prepared (with and without offers), and scoped prices on the same observations.
        for old in (m4b_reciprocal(), m4b_fraction()):
            observed = old.observed
            dictionary = ScopeDictionary(observed)
            budgets = Budgets(100, 100)
            for records in ((), old.model.records):
                prepared = PreparedEffort(PreparationModel(observed, records), params)
                part = TheoryComponent(observed.space.specification, budgets, preparation=prepared.model)
                single = combine_specifications((part,), params=params)
                offers = tuple(ScopedPreparationRecord(
                    dictionary.full[r.target], {dictionary.full[x] for x in r.background}, r.alignments, r.credit,
                ) for r in records)
                effort = UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, offers), params)
                oracle = ReplayOracle(effort)
                check_masks(oracle)
                unified = construct_optimal_unified_dag(effort, budgets, BALANCED)
                result = construct_optimal_prepared_dag(prepared, budgets, BALANCED)
                equal("full-scope prepared/unified exact keys and report totals",
                      (result.key, result.Phi, result.L), (unified.key, unified.Phi, unified.L))
                separated = construct_optimal_prepared_dag(single.effort, single.budgets, BALANCED)
                glued = glue_disjoint_results(single, (prepared,), (result,), BALANCED)
                equal("one summand and glued exact keys", (separated.key, glued.key), (result.key, result.key))
                assert is_pareto_efficient_design(prepared, budgets, result.dag)
                for block in subsets(observed.candidates):
                    labels = {dictionary.full[s] for s in block}
                    for s in set(observed.candidates) - block:
                        head = dictionary.full[s]
                        load = oracle.raw(head, frozenset(labels))
                        equal("full-scope rows match exact prepared prices",
                              (prepared.learn(s, block), prepared.reference_load(s), prepared.charge(
                                  prepared.candidates.index(s), load,
                              )), (load, oracle.reference(head), charge(load, oracle.reference(head), params)))
                    for q in effort.requests:
                        equal("full-scope terminal rows preserve trace minima",
                              prepared.solve(q, block), effort.solve(q, labels))
                    for t in (1, 9, 100):
                        dp, lifted = subset_dp(prepared, block, t), unified_subset_dp(effort, labels, t)
                        equal("prepared and unified DP identities", (dp.cost, set(dp.reachable_masks)),
                              (lifted.cost, set(lifted.reachable_masks)))
                if not records:
                    whole = construct_optimal_dag(observed, budgets, BALANCED, params)
                    fixed = solve_fixed_repertoire(observed, whole.dag.vertices, budgets, BALANCED, params)
                    equal("whole and fixed repertoire recover prepared exact keys",
                          (whole.key, fixed.key), (result.key, result.key))
        parts = additive_parts()
        combined = combine_specifications(parts, params=params)
        separate = tuple(PreparedEffort(PreparationModel(observe(part.specification)), params) for part in parts)
        optima = tuple(construct_optimal_prepared_dag(effort, part.budgets, BALANCED)
                       for effort, part in zip(separate, parts))
        glued = glue_disjoint_results(combined, separate, optima, BALANCED)
        joint = construct_optimal_prepared_dag(combined.effort, combined.budgets, BALANCED)
        equal("disjoint gluing adds revised objective and all numeric ties", glued.key, joint.key)
    print("Full-only, empty-offer, one-summand, and disjoint gluing identities passed at L, N, O and fractional prices.")


def depth(dag):
    @cache
    def visit(skill):
        return max((1 + visit(x) for x, s in dag.edges if s == skill), default=0)
    return max(map(visit, dag.vertices), default=0)


def check_grade4():
    observed = observe(grade4_full.build())
    dictionary, _ = synthesize_scopes(observed)
    efforts = tuple(UnifiedEffort(dictionary, params=with_load(DEFAULT_PARAMS, setting)) for setting in SETTINGS)
    base, _, overload = efforts
    oracle = ReplayOracle(base)
    scoped_effort = ScopedEffort(dictionary)
    equal("Grade 4 automatic observation size", (len(observed.candidates), len(dictionary.skills)), (90, 296))

    columns = {}
    for op in (arithmetic.ADD, arithmetic.SUB, arithmetic.ROW):
        h, = (s for s in observed.candidates if s.operation == op)
        signatures = {z: tuple(subtract_columns(z) if op is arithmetic.SUB else add_columns(z, row=op is arithmetic.ROW))
                      for z in observed.contexts(h)}
        full = dictionary.full[h]
        lower = {s for s in dictionary.full.values() if s.schema.rank < h.rank}
        limits = (2,) if op is arithmetic.ROW else (2, 4)
        stages = tuple(next(s for s in dictionary.by_schema[h] if s.contexts == {
            z for z, row in signatures.items() if len(row) <= width
        }) for width in limits)
        work, _, hits = measure_columns(scoped_effort, h, stages, signatures, 2 if op is arithmetic.SUB else 1, lower)
        for i, stage in enumerate(stages):
            columns[op, limits[i]] = stage, full, lower, (
                max(work[z][0] for z in stage.contexts), max(row[0] for row in work.values()),
                max(row[i + 2] for row in work.values()),
            )
        if op is arithmetic.ADD:
            z, = (z for z in signatures if z.argument.syntax == ("4925671", "1487659"))
            strings = tuple("".join(str(int(bit)) for bit in row[1:]) for row in signatures[z])
            equal("long paper Add decoded column cases and width-two hits",
                  (Counter(strings), hits[z][0]), ({"000100": 1, "011100": 5, "111000": 1}, 1))
        if op in (arithmetic.ADD, arithmetic.SUB):
            extension = {z for z, row in signatures.items() if not any(c[3 if op is arithmetic.SUB else 4] for c in row)}
            zero, = (s for s in dictionary.by_schema[h] if s.contexts == extension)
            equal("zero-carry or zero-deficiency cannot support a full-head cover",
                  base.learn(full, lower | {zero}), base.learn(full, lower))

    quotient, bring = (label(dictionary, name) for name in (QUOTIENT, BRING))
    q32, q64, b128 = (fresh_cut(base, s, lim) for s, lim in ((quotient, 32), (quotient, 64), (bring, 128)))
    local_rows = [
        columns[arithmetic.ADD, 2], columns[arithmetic.ADD, 4],
        columns[arithmetic.SUB, 2], columns[arithmetic.SUB, 4], columns[arithmetic.ROW, 2],
    ]
    for stage, full in ((q32, quotient), (q64, quotient), (b128, bring)):
        lower = frozenset(s for s in dictionary.full.values() if s.schema.rank < full.schema.rank)
        local_rows.append((stage, full, lower, (oracle.raw(stage, lower), oracle.raw(full, lower),
                                               oracle.raw(full, lower | {stage}))))
    expected_rows = (
        ((108, 147), (11, 26), (13, 33, F(129, 4)), (2, 119, F(425, 4)), (-F(49, 4), -F(5, 4), F(43, 4))),
        ((140, 147), (17, 26), (21, 33, F(57, 2)), (20, 119, F(85, 2)), (-F(33, 2), F(1, 2), F(113, 2))),
        ((70, 107), (13, 34), (17, 48, F(93, 2)), (4, 238, F(425, 2)), (-F(31, 2), -F(5, 2), F(43, 2))),
        ((105, 107), (22, 34), (28, 48, F(75, 2)), (102, 238, F(119, 2)), (-F(35, 2), F(9, 2), F(153, 2))),
        ((128, 141), (11, 15), (13, 18, F(63, 4)), (2, 3, F(3, 4)), (-F(43, 4), F(1, 4), F(1, 4))),
        ((212, 222), (9, 78), (20, 110, 95), (11, 544, 289), (-5, 4, 244)),
        ((216, 222), (21, 78), (38, 110, 95), (289, 544, 289), (-23, -2, -34)),
        ((132, 136), (37, 88), (46, 97, F(379, 4)), (153, 153, F(459, 4)), (-F(175, 4), -F(27, 4), -F(459, 4))),
    )
    for (stage, full, lower, raw), expected in zip(local_rows, expected_rows):
        refs = oracle.reference(stage), oracle.reference(full)
        equal("Grade 4 local library attempts", (base.learn(stage, lower), base.learn(full, lower),
                                                 base.learn(full, lower | {stage})), raw)
        equal("Grade 4 local library references", (base.reference_load(stage), base.reference_load(full)), refs)
        prices = tuple(tuple(charge(l, R, effort.params) for l, R in zip(raw, (refs[0], refs[1], refs[1])))
                       for effort in efforts)
        for effort, row in zip(efforts, prices):
            equal("Grade 4 library local acquisition prices", tuple(
                effort.charge(dictionary.index[s], l) for s, l in zip((stage, full, full), raw)
            ), row)
        equal("Grade 4 scope sizes, references, loads, overload prices and split gains", (
            (len(stage.contexts), len(full.contexts)), refs, raw, prices[2],
            tuple(v - u - helped for u, v, helped in prices),
        ), expected)

    a2, a4, s2, s4, row2, _, _, _ = (row[0] for row in local_rows)
    extras = ((), (q32, b128), (a4, s4, q32), (a4, s2, s4, q32), (a4, s2, s4, q32, b128))
    expected = (
        (89, 111, 376, 7, 11, 110, F(4249, 2), 275, 3115),
        (91, 113, 412, 8, 11, 95, F(8693, 4), F(1111, 4), F(11943, 4)),
        (92, 114, 431, 8, 12, 97, F(4327, 2), 266, 2738),
        (93, 116, 463, 8, 13, 97, F(4355, 2), 267, 2691),
        (94, 117, 472, 8, 13, 95, F(8885, 4), F(1095, 4), F(11223, 4)),
    )
    bounds = {q: F(TARGET_BOUNDS[q.name]) for q in base.requests}
    budgets = Budgets(120, bounds)
    dags, reports = [], []
    for stages, values in zip(extras, expected):
        dag = witness(base, stages)
        dags.append(dag)
        row = tuple(validate_unified_dag(effort, dag, budgets) for effort in efforts)
        reports.append(row)
        for effort, report in zip(efforts, row):
            assert report.admissible and report.covers == dag.edges
            assert not (report.unsupported_covers or report.missing_culminations or report.non_preceding_stages)
            full_projection = dag.vertices & set(dictionary.full.values())
            equal("Grade 4 terminal prices agree with full projection",
                  tuple(sol.mean for sol in report.task_solutions.values()),
                  tuple(effort.solve(q, full_projection).mean for q in effort.requests))
            equal("Grade 4 witness exact terminal mean sum", sum(sol.mean for sol in report.task_solutions.values()),
                  F(89714, 105))
            raw = {s: oracle.raw(s, dag.predecessors(s)) for s in dag.vertices}
            references = {s: oracle.reference(s) for s in dag.vertices}
            equal("Grade 4 witness independent replay accounting", (report.step_costs, report.reference_loads),
                  (raw, references))
            equal("Grade 4 witness independent charges", report.learning_charges,
                  {s: charge(l, references[s], effort.params) for s, l in raw.items()})
        outdegree = Counter(x for x, _ in dag.edges)
        indegree = Counter(s for _, s in dag.edges)
        equal("Grade 4 witness joins", sum(d > 1 for d in indegree.values()), 36 if len(dag.vertices) >= 93 else 35)
        equal("Grade 4 supported design shape, budget and all learning totals", (
            len(dag.vertices), len(dag.edges), len(dag.transitive_closure), depth(dag),
            sum(d > 1 for d in outdegree.values()), max(row[0].step_costs.values()), *(report.Phi for report in row),
        ), values)

    dag = dags[3]
    report = reports[3][2]
    add, subtract = dictionary.full[a4.schema], dictionary.full[s4.schema]
    marginal = {d.edge: d.saving for d in report.effort_redundant_covers}
    equal("Grade 4 fourth witness staged attempts and raw cover savings at t=120", (
        tuple(report.step_costs[s] for s in (s2, s4, subtract)),
        tuple(marginal[edge] for edge in ((s2, s4), (s4, subtract), (a4, add), (q32, quotient))),
    ), ((17, 25, F(75, 2)), (3, 9, F(9, 2), 15)))
    sharp = validate_unified_dag(overload, dags[4], Budgets(95, bounds))
    assert sharp.admissible
    equal("Bring-down stage gives the last raw saving at 95", (
        sharp.step_costs[bring], overload.learn(bring, dags[4].predecessors(bring) - {b128}),
    ), (F(379, 4), 97))
    equal("Grade 4 balanced O redesign savings", (
        expected[2][8] - expected[0][8], expected[3][8] - expected[2][8],
        expected[2][0] - expected[0][0] + expected[2][2] - expected[0][2] + expected[2][8] - expected[0][8],
    ), (-377, -47, -319))
    equal("Grade 4 balanced baseline redesign cost", (
        expected[2][0] - expected[0][0] + expected[2][2] - expected[0][2] + expected[2][6] - expected[0][6]
    ), 97)
    for stage, pairs, score in zip(
        (a2, a4, s2, s4, row2, q32, q64, b128), (32, 23, 31, 4, 4, 28, 28, 7),
        (F(89, 4), -F(65, 2), F(21, 2), -F(143, 2), F(19, 4), -215, 63, F(491, 4)),
    ):
        rebuilt = witness(overload, (stage,))
        report = validate_unified_dag(overload, rebuilt, budgets)
        assert report.admissible
        delta_r = len(rebuilt.transitive_closure) - expected[0][2]
        equal("Grade 4 rebuilt single-stage pair and balanced O score changes",
              (delta_r, 1 + delta_r + report.Phi - expected[0][8]), (pairs, score))
    baseline = dags[0]
    inserted = ScopedDAG(dictionary, baseline.vertices | {a2}, baseline.edges | {(a2, add)} |
                         {(x, a2) for x, s in baseline.edges if s == add})
    inserted = ScopedDAG(dictionary, inserted.vertices, inserted.hasse_edges)
    broken = validate_unified_dag(overload, inserted, budgets)
    equal("literal Add width-two insertion with inherited ancestry invalidates nine covers",
          (broken.budget_feasible, len(broken.unsupported_covers)), (True, 9))
    print("All eight Grade 4 local rows, five supported witnesses, and eight single-stage rebuilds passed.")


def main():
    fractional = check_settings()
    check_adversarial(fractional)
    check_priced_separation()
    print("Exact parameters, fixed-reference counterexamples, all-mask strict drops, and priced separation passed.")
    check_affine()
    check_add()
    check_words()
    check_integrated()
    check_diamond_and_pairs()
    check_identities(fractional)
    check_grade4()


if __name__ == "__main__":
    main()
