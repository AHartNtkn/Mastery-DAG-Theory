#!/usr/bin/env python3
"""Verify the executable M1 contract and the worked examples in §§4 and 7."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product as cartesian_product
from math import inf
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Access, Accounting, Acquire, Address, Advance, Apply, Bind, Call, Contract, Cue,
    DEFAULT_PARAMS, Format, Guard, Literal, Match, Miss, Operation,
    PaperRead, PaperWrite, Presentation, Primitive, Production, Ref, Request, Return,
    Specification, SpecificationError, Storage, Theory, Tool, direct_effort,
    enumerate_candidates, learn, learn_strictly_drops, observe, price_trace, solve,
)
from mastery_dag.probes import arithmetic as a, words as w


def eq(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: expected {expected!r}, got {actual!r}")


def require(condition, label):
    eq(bool(condition), True, label)


def rejects(action, diagnostic):
    try:
        action()
    except SpecificationError as error:
        require(diagnostic in str(error), str(error))
    else:
        raise AssertionError(f"Expected a specification error containing {diagnostic!r}")


def subsets(labels):
    labels = tuple(labels)
    return tuple(frozenset(group) for size in range(len(labels) + 1)
                 for group in combinations(labels, size))


def task(observed, operation, tool=Tool.MENTAL):
    request, = (q for q in observed.target_runs if q.operation is operation and q.tool is tool)
    return request


def candidate(observed, name):
    result, = (h for h in observed.candidates if h.name == name)
    return result


def routes(observed, operation, tool=Tool.MENTAL, *, name=None):
    return tuple(
        tuple(t for t in group if name is None or t.attempts[0].candidate.name == name)
        for group in observed.target_runs[task(observed, operation, tool)]
    )


def sole(groups):
    return tuple(trace for (trace,) in groups)


def accounting(traces):
    return tuple(map(Accounting.from_trace, traces))


def work(stats, mastered=()):
    return tuple(stat.work(mastered) for stat in stats)


def peaks(stats, mastered=()):
    return tuple(stat.peak(mastered) for stat in stats)


def local_counts(frame):
    return Counter(event.kind for event in frame.events if event.kind in {"F", "P", "T", "I"})


def before_storage(stat):
    return stat.work() - stat.params.w * stat.peak() - stat.params.d_W * stat.W - stat.params.d_R * stat.R


def check_contracts(arithmetic, words):
    f, m, e = a.FractionSyntax, a.MixedSyntax, a.Equation
    expected = {
        a.ADD: ("633", "1002", "438"), a.SUB: ("326", "246", "846"),
        a.MUL: ("322", "972"), a.DIVIDES: (True, False),
        a.REDUCE: (f("2", "3"), f("2", "3"), f("7", "4")),
        a.COMPARE: (-1, 1, 0), a.FRAC_SUM: (f("7", "12"), f("1", "2")),
        a.TO_MIXED: (m("1", "3", "4"), m("3", "2", "3")),
        a.TO_FRACTION: (f("7", "4"), f("11", "3")),
        a.ISOLATE: (e(1, 0, 4), e(1, 0, 3)),
        w.REVERSE: ("ba", "bbaa", "aaba"),
        w.ENCODE: ((("a", "||"), ("b", "||")), (("a", "|"), ("b", "|"), ("a", "||"))),
        w.DECODE: ("aabb", "abaa"),
    }
    counts = []
    for observed, size in ((arithmetic, 23), (words, 5)):
        eq(len(observed.candidates), size, "candidate count")
        eq(len({h.identity for h in observed.candidates}), size, "distinct identities")
        seen = set()
        attempts = 0
        for request, groups in observed.target_runs.items():
            eq(request.masses, (F(1, len(groups)),) * len(groups), "uniform probe mass")
            for group, answer in zip(groups, expected[request.operation], strict=True):
                eq({t.answer.syntax for t in group if t.answer is not None}, {answer}, request.name)
                for trace in group:
                    require(len(trace.attempts) <= request.limit, "outer bound")
                    check_transfers(trace)
                    for frame in trace.frames():
                        attempts += 1
                        contract = frame.candidate.operation
                        require(contract.accepts(frame.argument), "entry contract")
                        guard = frame.candidate.production.guard
                        if frame.succeeded:
                            require(contract.check(frame.argument, frame.answer).passed, "effect contract")
                            require(guard is None or guard.applies(frame.argument.syntax), "success guard")
                            seen.add(frame.candidate)
                        else:
                            eq(frame.outcome, "miss", "probe attempts have no exhausted children")
                            require(guard is not None and not guard.applies(frame.argument.syntax), "miss guard")
                            require(frame.answer is None, "no answer on miss")
                            before, after = trace.instants[frame.entry], trace.instants[frame.exit]
                            eq(before.internal, after.internal, "miss preserves internal items")
                            eq(before.paper, after.paper, "miss preserves paper")
                        require(all(child.candidate.rank < frame.candidate.rank for child in frame.attempts),
                                "strict rank descent")
                    for prior, next_frame in zip(trace.attempts, trace.attempts[1:]):
                        eq(next_frame.argument, prior.answer or prior.argument, "outer continuation")
                    if trace.answer is not None:
                        require(request.check(trace.argument, trace.answer).passed, "target contract")
                        eq((trace.instants[-1].shared, trace.instants[-1].paper), (0, ()), "empty terminal storage")
        eq(seen, set(observed.candidates), "H includes exactly observed successes")
        counts.append(attempts)

    add = candidate(arithmetic, "Add")
    eq({context.tool for context in arithmetic.contexts(add)}, set(Tool), "one Add across tools")
    require({len(context.argument.syntax[0]) for context in arithmetic.contexts(add)} >= {1, 2, 3},
            "one Add across widths")
    eq({len(ctx.argument.syntax[0]) - ctx.argument.syntax[1] for ctx in
        arithmetic.contexts(candidate(arithmetic, "AcrossZeros"))}, {2, 3}, "one scan across lengths")
    eq(len(arithmetic.space.by_interface[a.MUL]), 2, "two multiplication schemas")
    eq(len(arithmetic.space.by_interface[a.FRAC_SUM]), 1, "one fraction-sum schema")

    request = task(arithmetic, a.ADD)
    prompt = request.profile[0]
    for answer, result in (("0633", (False, False, False)), ("634", (True, True, False))):
        checks = request.check(prompt, a.NUMERAL.represent(answer))
        eq((checks.syntax, checks.normal, checks.semantics), result, "independent terminal checks")

    # Exercise errors through the executor as well as through the public predicates.
    integer = Format("integer", lambda x: type(x) is int)
    output = Format("nonnegative syntax", lambda x: type(x) is int, normal=lambda x: x >= 0)
    interface = Contract("check", integer, output, lambda x, y: abs(x) == abs(y), form=lambda _: True)
    q = Request("check", interface, (integer.represent(1),))
    for value, failure in (("1", "syntax=False"), (-1, "normal=False"), (2, "semantics=False")):
        rule = Production("invalid", (Return(Literal(value)),))
        rejects(lambda: observe(specification((Operation(interface, (rule,)),), (q,))), failure)
    print(f"§7 contracts passed: 23 arithmetic/algebra candidates, 5 word candidates; "
          f"{counts[0]} arithmetic and {counts[1]} word attempts validated.")


def check_transfers(trace):
    for index, instant in enumerate(trace.instants):
        if instant.kind not in ("W", "R"):
            continue
        eq(trace.tool, Tool.PAPER, "only paper traces transfer")
        following = trace.instants[index + 1]
        eq(following.kind, "after transfer", "paired transfer snapshots")
        pre, post = (instant, following) if instant.kind == "W" else (following, instant)
        internal_before, internal_after = dict(pre.internal), dict(post.internal)
        paper_before, paper_after = dict(pre.paper), dict(post.paper)
        moved, = internal_before.keys() - internal_after.keys()
        eq(paper_after.pop(moved), internal_before.pop(moved), "same represented item at both locations")
        eq(internal_before, internal_after, "other internal items preserved")
        eq(paper_before, paper_after, "other paper cells preserved")


def check_trace_math(*observations):
    checked = set()
    additions = 0
    for observed in observations:
        traces = [t for groups in observed.target_runs.values() for group in groups for t in group]
        traces += [t for contexts in observed.replays.values() for group in contexts.values() for t in group]
        for trace in traces:
            stat = Accounting.from_trace(trace)
            local = Counter()
            for label, cost in stat.local:
                local[label] += cost
            key = frozenset(local.items()), frozenset(stat.loads)
            if key in checked:
                continue
            checked.add(key)
            sets = subsets(local)
            costs = {m: (stat.work(m), stat.peak(m)) for m in sets}
            for before in sets:
                for label in local.keys() - before:
                    after = before | {label}
                    old_work, old_peak = costs[before]
                    new_work, new_peak = costs[after]
                    difference = stat.difference(before, after)
                    eq(old_work - new_work, difference, "trace work difference")
                    require(difference >= 0, "trace antitonicity")
                    eq(new_peak < old_peak, stat.peak_drops(before, after), "old-peak criterion")
                    additions += 1

    contexts_checked = 0
    for observed in observations:
        for h, contexts in observed.replays.items():
            unique = {}
            for group in contexts.values():
                stats = tuple(Accounting.from_trace(t) for t in group)
                # Replays with identical accounting have identical cost at every mastery set.
                signature = frozenset(
                    (frozenset(Counter(stat.local).items()), frozenset(stat.loads), stat.overhead)
                    for stat in stats
                )
                unique.setdefault(signature, stats)
            groups = tuple(unique.values())
            labels = set(label for group in groups for stat in group for label, _ in stat.local)
            sets = subsets(labels)
            costs = {m: tuple(min(stat.work(m) for stat in group) for group in groups) for m in sets}
            eq(max(costs[frozenset()]), learn(observed, h), "prompted minimax")
            for before in sets:
                old = costs[before]
                worst = max(old)
                for label in labels - before:
                    after = before | {label}
                    new = costs[after]
                    require(all(y <= x for x, y in zip(old, new)), "contextwise antitonicity")
                    strict = all(
                        any(stat.work(after) < worst for stat in group)
                        for cost, group in zip(old, groups) if cost == worst
                    )
                    eq(max(new) < worst, strict, "prompted strictness on all tied worst contexts")
                    contexts_checked += 1
            unrelated = set(observed.candidates) - labels
            eq(learn(observed, h, unrelated), learn(observed, h), "absent labels do not affect learning")
    return additions, contexts_checked


def specification(operations, requests):
    return Specification(Theory(), Presentation(tuple(operations)), tuple(requests))


def counterexamples():
    boolean = Format("Boolean", lambda x: type(x) is bool)
    facts = tuple(Contract(name, boolean, boolean, lambda x, y: x == y) for name in "abdh")
    root = Contract("Prompted root", boolean, boolean, lambda x, y: x == y)
    guard = Guard("first pair", lambda value: value is True)

    def leaf(contract, kind="F"):
        primitive = Primitive(contract, kind, lambda x: x)
        return Operation(contract, (Production(contract.name, (Return(Apply(primitive, Ref("input"))),)),))

    def branch(name, parameter, temporary):
        x = Ref(parameter)

        def arm(first, second):
            return Bind(temporary, Call(first, x)), Return(Call(second, Ref(temporary)))

        return Production(name, (Match(guard, x, arm(*facts[:2]), arm(*facts[2:])),), parameter=parameter)

    q = Request("Prompted", root, tuple(map(boolean.represent, (True, False))))
    grammar = Operation(root, (branch("first", "input", "temp"), branch("renamed", "arg", "other")))
    observed = observe(specification((*map(leaf, facts), grammar), (q,)))
    h, = observed.space.by_interface[root]
    aa, bb, dd, hh = (candidate(observed, name) for name in "abdh")
    for mastered in subsets((aa, bb, dd, hh)):
        g = 2 * max(len({aa, bb} - mastered), len({dd, hh} - mastered))
        eq(learn(observed, h, mastered), 5 + g, "prompted set function")

    def sides(cost, left, right):
        return cost(left) + cost(right), cost(left | right) + cost(left & right)

    g = lambda selected: learn(observed, h, selected) - 5
    eq(sides(g, {aa, bb}, {dd, hh}), (8, 4), "prompted non-supermodularity")
    eq(sides(g, {aa, dd}, {bb, dd}), (4, 6), "prompted non-submodularity")
    eq(learn_strictly_drops(observed, h, (), {aa}), False, "one worst context remains")
    eq(learn_strictly_drops(observed, h, (), {aa, dd}), True, "both worst contexts improve")

    chamber = Address(Storage("private item", boolean, private=True))
    stack_rules = []
    for operation, child in zip(facts, (facts[1], None, facts[3], None)):
        step = () if child is None else (Bind("child", Call(child, Ref("input"))),)
        stack_rules.append(Operation(operation, (Production(operation.name, (
            Acquire(chamber, Ref("input")), *step, Return(Access(chamber, "take")),
        )),)))
    stack_root = Operation(root, (Production("Stacked", (
        Bind("first", Call(facts[0], Ref("input"))), Return(Call(facts[2], Ref("first"))),
    )),))
    single_q = replace(q, profile=(q.profile[0],), masses=None)
    stacked = observe(specification((*stack_rules, stack_root), (single_q,)))
    trace, = stacked.target_runs[single_q][0]
    stacked_stats = Accounting.from_trace(trace)
    sa, sb, sd, sh = (candidate(stacked, name) for name in "abdh")
    for mastered in subsets((sa, sb, sd, sh)):
        eq(stacked_stats.peak(mastered), max(len({sa, sb} - mastered), len({sd, sh} - mastered)),
           "single-trace peak set function")
    eq(sides(stacked_stats.work, {sa, sb}, {sd, sh}), (26, 20), "peak non-supermodularity")
    eq(sides(stacked_stats.work, {sa, sd}, {sb, sd}), (20, 23), "peak non-submodularity")

    token = Format("tagged token", lambda x: x in (("prompt", "a"), ("middle", "a"), ("end", "a")),
                   lambda x: x[1])
    preserves = lambda x, y: x == y
    fact = Contract("Token fact", token, token, preserves, lambda x: x[0] == "prompt")
    initial = Contract("Token initial", token, token, preserves, lambda x: x[0] == "prompt")
    middle = Contract("Token middle", token, token, preserves, lambda x: x[0] == "middle")
    x = Ref("input")
    slot = Address(Storage("shared intermediate", token, workspace=True))
    terminal = Primitive(initial, "P", lambda value: ("end", value[1]))
    first_step = Primitive(initial, "P", lambda value: ("middle", value[1]))
    last_step = Primitive(middle, "P", lambda value: ("end", value[1]))
    plan = Production("Plan", (
        *(Bind(f"fact_{i}", Call(fact, x)) for i in range(6)),
        Return(Apply(terminal, Ref("fact_5"))),
    ), cue=Cue("plan"))
    direct = tuple(
        Production(name, (Return(Apply(terminal, x)),), cue=Cue(name)) for name in ("Direct A", "Direct B")
    )
    first = Production("First half", (
        Bind("tagged", Apply(first_step, x)), Acquire(slot, Ref("tagged")), Advance(Ref("tagged"), middle),
    ), cue=Cue("first half"))
    second = Production("Second half", (Return(Apply(last_step, Access(slot, "take"))),))
    q = Request("Singleton", initial, (token.represent(("prompt", "a")),), limit=2,
                form=lambda val: val[0] == "end")
    observed = observe(specification((
        leaf(fact), Operation(initial, (plan, *direct, first)), Operation(middle, (second,)),
    ), (q,)))
    background = {candidate(observed, label) for label in ("Plan", "Token fact")}
    direct_a, direct_b, first, second = (
        candidate(observed, label) for label in ("Direct A", "Direct B", "First half", "Second half")
    )

    def costs(added):
        result = solve(observed, q, background | added)
        eq(result.worst, result.mean, "singleton solve coordinates")
        return result.worst

    eq(costs(set()), 12, "automatic plan with six calls")
    eq(sides(costs, {direct_a}, {direct_b}), (2, 13), "singleton non-submodularity")
    eq(sides(costs, {first}, {second}), (24, 19), "singleton non-supermodularity")
    eq(len(solve(observed, q, background | {direct_a, direct_b}).inputs[0].minima), 2, "retained ties")


def check_search_guards():
    """Exercise lower retries, inaccessible storage, and rank failures off the probes."""
    integer = Format("small natural", lambda x: type(x) is int and x >= 0)
    identity = lambda x, y: x == y
    root = Contract("Root", integer, integer, identity)
    lower = Contract("Lower", integer, integer, identity)
    doomed = Contract("Never eligible", integer, integer, identity)
    zero = Guard("zero", lambda x: x == 0)
    nonzero = Guard("nonzero", lambda x: x != 0)
    x = Ref("input")

    def rule(name, guard):
        return Production(name, (Match(guard, x, (Return(x),), (Miss(),)),), guard)

    q = Request("Retry", root, tuple(map(integer.represent, (0, 1))))
    plan = Production("Retry", (Return(Call(lower, x, cap=2)),))
    spec = specification((Operation(root, (plan,)), Operation(lower, (rule("Zero", zero), rule("Nonzero", nonzero)))), (q,))
    observed = observe(spec)
    for input_index, successful in enumerate(("Zero", "Nonzero")):
        groups = observed.target_runs[q][input_index]
        eq(sorted((len(t.attempts[0].attempts), t.answer is not None) for t in groups),
           [(1, True), (2, False), (2, True)], "lower attempts bounded and independently selected")
        for trace in groups:
            children = trace.attempts[0].attempts
            if trace.answer is not None:
                eq(children[-1].candidate.name, successful, "retry ends in correct body")
            if len(children) == 2:
                eq(children[0].outcome, "miss", "retry follows a miss")
        replay_groups = observed.replays[candidate(observed, "Retry")]
        eq(sorted(len(t.attempts[0].attempts)
                  for z, group in replay_groups.items() if z.argument == q.profile[input_index] for t in group),
           [1, 2], "isolated lower retry")

    failed_request = Request("Incomplete", root, (integer.represent(0),), limit=2)
    incomplete = Production("Intermediate", (Advance(x, doomed),))
    impossible = Production("Only miss", (Miss(),), Guard("never", lambda _: False))
    incomplete_q = replace(failed_request, form=lambda _: False)
    o = observe(specification((Operation(root, (incomplete,)), Operation(doomed, (impossible,))), (incomplete_q,)))
    eq(tuple(h.name for h in o.candidates), ("Intermediate",), "success on incomplete path belongs to H")
    eq(solve(o, incomplete_q, o.candidates).worst, inf, "incomplete path stays uncovered")

    cell = Address(Storage("paper cell", integer))
    for statement in (PaperWrite(cell), PaperRead(cell)):
        bad = Production("Forbidden transfer", (Acquire(cell, x), statement, Return(x)))
        rejects(lambda: observe(specification((Operation(root, (bad,)),), (q,))), "Paper access in mental mode")

    cycle = Production("Cycle", (Return(Call(root, x)),))
    rejects(lambda: enumerate_candidates(specification((Operation(root, (cycle,)),), (q,))), "Cyclic")
    low_root = replace(root, rank=0)
    low_q = replace(q, operation=low_root)
    low = specification((Operation(low_root, (plan,)), Operation(lower, (rule("Zero", zero),))), (low_q,))
    rejects(lambda: enumerate_candidates(low), "do not descend")


def check_add(arithmetic):
    mental = accounting(sole(routes(arithmetic, a.ADD)))
    paper = accounting(sole(routes(arithmetic, a.ADD, Tool.PAPER)))
    for stats in (mental, paper):
        eq(tuple((s.N, s.J, s.S, before_storage(s)) for s in stats), ((4, 2, 0, 15),) * 3, "Add accounting")
    eq(peaks(mental), (3, 3, 2), "mental addition peaks")
    eq(peaks(paper), (2, 2, 1), "paper addition peaks")
    eq(work(mental), (24, 24, 21), "mental addition")
    eq(work(paper), (23, 23, 20), "paper addition")
    eq(tuple((s.W, s.R) for s in paper), ((2, 2),) * 3, "two buffered digits per paper Add")
    add, add_digit, sub_digit = (candidate(arithmetic, name) for name in ("Add", "AddDigit", "SubDigit"))
    for stats in (mental, paper):
        eq(tuple(x - y for x, y in zip(work(stats), work(stats, {add_digit}))), (6, 6, 6), "digit savings")
        eq(work(stats, {sub_digit}), work(stats), "unrelated mastery")
    eq(tuple(learn(arithmetic, add, m) for m in ((), {add_digit}, {sub_digit})), (24, 18, 24), "Add learnability")
    for context, traces in arithmetic.replays[add].items():
        width = max(map(len, context.argument.syntax))
        require(width <= 3 and all(s.peak() <= 3 for s in accounting(traces)), "bounded nested additions")
        for trace in traces:
            root = trace.attempts[0]
            eq(local_counts(root), {"I": width}, "Add loop iterations")
            eq(sum(local_counts(child)["F"] for child in root.attempts), width, "Add facts")


def check_borrow(arithmetic):
    mental = accounting(sole(routes(arithmetic, a.SUB)))
    paper = accounting(sole(routes(arithmetic, a.SUB, Tool.PAPER)))
    scan = candidate(arithmetic, "AcrossZeros")
    for stats in (mental, paper):
        eq(tuple(map(before_storage, stats)), (24, 29, 38), "borrow before storage")
        for stat, n, z in zip(stats, (3, 3, 4), (0, 1, 2)):
            delta = int(z > 0)
            eq((stat.N, stat.J, stat.S), (n + 2 + delta, n, 1), "borrow transitions")
            eq(sum(cost for _, cost in stat.local), 4 * n + 3 + delta * (3 * z + 1), "borrow local work")
    eq(peaks(mental), (2, 3, 4), "mental borrow peak")
    eq(work(mental), (30, 38, 50), "mental borrow total")
    eq(work(mental, {scan}), (30, 34, 43), "mental borrow with scan mastery")
    eq(peaks(paper), (1, 2, 2), "paper borrow peak")
    eq(tuple((s.W, s.R) for s in paper), ((4, 4), (5, 5), (7, 7)), "paper borrow pairs")
    eq(work(paper), (31, 40, 51), "paper borrow total")
    eq(peaks(paper, {scan}), (1, 1, 1), "paper borrow peak with scan mastery")
    eq(work(paper, {scan}), (31, 33, 41), "paper borrow with scan mastery")
    zero_lengths = set()
    for context, traces in arithmetic.replays[scan].items():
        for trace in traces:
            frame = trace.attempts[0]
            z = frame.answer.syntax - context.argument.syntax[1]
            eq(local_counts(frame), {"P": z, "I": z, "T": z + 1}, "zero scan events")
            if context.tool is Tool.PAPER:
                zero_lengths.add(z)
                stat = Accounting.from_trace(trace)
                eq((stat.W, stat.R), (z, 0), "scan writes, caller reads")
                eq(stat.work(), 1 + (3 * z + 1) + 6 + F(z, 2), "isolated paper scan")
                eq(stat.work({scan}), 1 + 3 + F(z, 2), "isolated automatic paper scan")
                require(trace.instants[-1].paper, "isolated scan hands back written corrections")
    eq(zero_lengths, {1, 2}, "both scan lengths verified")


def check_representations(arithmetic):
    reduce = sole(routes(arithmetic, a.REDUCE))
    mixed = sole(routes(arithmetic, a.TO_MIXED))
    eq(price_trace(reduce[-1]).A, 32, "7/4 Reduce")
    eq(price_trace(mixed[0]).A, 4, "7/4 ToMixed")
    gcd = reduce[-1].attempts[0].attempts[0]
    eq(local_counts(gcd), {"I": 3, "T": 4}, "7/4 Gcd loop")
    eq(len(gcd.attempts), 3, "7/4 Gcd facts")
    stats = Accounting.from_trace(reduce[-1])
    eq((stats.N, stats.J, stats.S, stats.peak()), (7, 4, 1, 1), "7/4 Reduce accounting")
    eq(direct_effort(gcd) + 1 + len(gcd.attempts) + 2 + sum(map(direct_effort, gcd.attempts)), 19,
       "7/4 Gcd cost before storage")
    eq(sum(map(direct_effort, reduce[-1].attempts[0].attempts[1:])), 4, "two final division facts")
    eq(tuple((s.N, sum(cost for _, cost in s.local), s.peak()) for s in accounting(mixed)),
       ((2, 2, 0), (2, 2, 0)), "ToMixed accounting")
    r, m = task(arithmetic, a.REDUCE), task(arithmetic, a.TO_MIXED)
    eq(reduce[-1].answer.decode(), mixed[0].answer.decode(), "different representations, same value")
    require(not r.check(r.profile[-1], mixed[0].answer).syntax, "Reduce rejects mixed form")
    require(not m.check(m.profile[0], reduce[-1].answer).syntax, "ToMixed rejects fraction form")
    checks = r.check(r.profile[0], a.FRACTION.represent(a.FractionSyntax("4", "6")))
    eq((checks.syntax, checks.normal, checks.semantics), (True, False, True), "unreduced output rejection")
    improper = routes(arithmetic, a.TO_FRACTION)
    for to_mixed, to_fractions in zip(mixed, improper):
        for back in to_fractions:
            eq(to_mixed.answer, back.argument, "mixed round-trip intermediate")
            eq(back.answer, to_mixed.argument, "both conversion round-trip endpoints")

    products = routes(arithmetic, a.MUL)
    eq(tuple(work(accounting(group)) for group in products), ((89, 68), (99, 70)), "multiply costs")
    for trace, expected, helper_cost, root_cost in zip(
        products[0], (("12", "80", "30", "200"), ("92", "230")), (54, 41), (46, 37),
    ):
        frames = tuple(trace.frames())
        h = frames[0].candidate
        proper = {f.candidate for f in frames[1:]}
        stat = Accounting.from_trace(trace)
        eq(stat.work(proper), helper_cost, "multiply helpers mastered")
        eq(stat.work(proper | {h}), root_cost, "multiply root and helpers mastered")
        adds = tuple(child for child in frames[0].attempts if child.candidate.operation is a.ADD)
        eq(tuple(child.argument.syntax[1] for child in adds), expected, "column summands")
        eq(any(frame.candidate.operation is a.ROW for frame in frames), h.name == "Standard", "Row only in Standard")
        if h.name == "Standard":
            adding = adds[-1]
            eq(adding.argument.syntax, ("92", "230"), "addition into the hundreds")
            eq(tuple(child.argument.syntax[2] for child in adding.attempts), (0, 0, 1), "carry at hundreds")
            eq(adding.answer.syntax, "322", "carried sum")
    eq(peaks(accounting(products[0])), (3, 4), "multiply peaks")
    for trace, expected in zip(products[0], ((7, 7, 8, 4, 9, 0), (3, 3, 4, 4, 5, 4))):
        root = trace.attempts[0]
        immediate = root.attempts
        digits = sum(frame.candidate.operation is a.D for frame in trace.frames())
        add_columns, row_columns = (
            sum(len(frame.attempts) for frame in trace.frames() if frame.candidate.operation is op)
            for op in (a.ADD, a.ROW)
        )
        eq((len(immediate) - 1, sum(x.candidate != y.candidate for x, y in zip(immediate, immediate[1:])),
            direct_effort(root), digits, add_columns, row_columns), expected, "multiply decomposition")
    for trace in products[0]:
        for frame in trace.frames():
            if frame.candidate.operation in (a.ADD, a.ROW):
                columns = len(frame.attempts)
                eq(direct_effort(frame) + sum(map(direct_effort, frame.attempts))
                   + 1 + columns + (columns - 1), 5 * columns, "Add or Row pre-storage work")

    h = candidate(arithmetic, "Fraction Sum")
    for group, base, reduce_cost in zip(routes(arithmetic, a.FRAC_SUM), (109, 91), (41, 23)):
        seen = set()
        for trace in group:
            root = trace.attempts[0]
            choices = tuple(child.candidate.name == "Standard" for child in root.attempts[:3])
            j = sum(choices)
            l = sum(x != y for x, y in zip(choices, choices[1:]))
            stat = Accounting.from_trace(trace)
            eq(stat.work(), base + 2 * j + l, "fraction-sum designed trace formula")
            eq(stat.peak(), 4, "fraction-sum held products")
            eq(tuple(child.candidate.operation for child in root.attempts),
               (a.MUL, a.MUL, a.MUL, a.ADD, a.REDUCE), "fraction-sum request order")
            if not any(choices):
                parts = []
                for frame in root.attempts:
                    children = tuple(frame.walk())
                    lists = tuple(f.attempts for f in children)
                    parts.append(sum(map(direct_effort, children)) + len(children)
                                 + sum(max(0, len(g) - 1) for g in lists)
                                 + sum(x.candidate != y.candidate for g in lists for x, y in zip(g, g[1:])))
                eq(parts, [13, 13, 18, 5, reduce_cost], "fraction-sum constituent costs before storage")
            seen.add(choices)
        eq(seen, set(cartesian_product((False, True), repeat=3)), "all eight independent choices")
    eq(learn(arithmetic, h), 109, "fraction-sum learn maximum of minima")


def check_comparison(arithmetic):
    c, h = (candidate(arithmetic, name) for name in ("Common Denominator", "Benchmark"))
    request = task(arithmetic, a.COMPARE)
    only_c, only_h, both = (solve(arithmetic, request, m) for m in ({c}, {h}, {c, h}))
    eq(tuple(entry.cost for entry in only_c.inputs), (16, 16, 16), "Common Denominator covers all")
    eq(tuple(entry.cost for entry in only_h.inputs), (11, inf, 11), "Benchmark misses the middle")
    for solution, root, shape in ((only_c, c, (4, 2, 1, 6, 1)), (only_h, h, (3, 1, 0, 4, 1))):
        for entry in solution.inputs:
            for minimum in entry.minima:
                stat = Accounting.from_trace(minimum.trace)
                residual = sum(cost for label, cost in stat.local if label != root)
                eq((stat.N, stat.J, stat.S, residual, stat.peak({root})), shape, "comparison decomposition")
    eq(tuple(entry.cost for entry in both.inputs), (F(23, 2), F(33, 2), F(23, 2)), "open minima with fan")
    eq(both.coordinates, (F(33, 2), F(79, 6)), "open comparison coordinates")
    for entry, expected_a in zip(both.inputs, (11, 16, 11)):
        for minimum in entry.minima:
            eq((minimum.price.A, minimum.price.G), (expected_a, F(1, 2)), "separate comparison A and G")
    miss, = (t for t in arithmetic.target_runs[request][1] if t.answer and len(t.attempts) == 2)
    eq(tuple(f.outcome for f in miss.attempts), ("miss", "success"), "explicit miss then C")
    eq(local_counts(miss.attempts[0]), {"T": 1}, "Benchmark tests but does not order on miss")
    stat = Accounting.from_trace(miss)
    eq((stat.price({c, h}).total, stat.peak()), (27, 1), "retry shares one peak")
    eq(only_c.mean - both.mean, F(17, 6), "optional mean improvement")
    eq(both.worst - only_c.worst, F(1, 2), "optional worst-cost increase")
    require(only_c.worst <= 16 < both.worst <= 17, "feasibility at 16 and 17")
    no_fan = solve(arithmetic, request, {c, h}, replace(DEFAULT_PARAMS, lam=0))
    eq(no_fan.coordinates, (16, F(38, 3)), "comparison lambda zero")

    # Projection is exact for every repertoire: only executing labels and cue competitors affect solve.
    executing = {f.candidate for group in arithmetic.target_runs[request] for t in group for f in t.frames()}
    cues = {label.cue for label in executing}
    relevant = {label for label in arithmetic.candidates if label.cue in cues}
    helpers = {candidate(arithmetic, name) for name in ("MulDigit", "CompareInt", "Half")}
    eq(relevant, helpers | {c, h}, "every globally relevant comparison label")
    points = set()
    for m in subsets(relevant):
        result = solve(arithmetic, request, m)
        if result.worst < inf:
            require(c in m, "every complete repertoire contains C")
            optimum = solve(arithmetic, request, m | helpers)
            require(all(left.cost >= right.cost for left, right in zip(result.inputs, optimum.inputs)),
                    "automatic background minimizes every component within its class")
            points.add(result.coordinates)
    frontier = {
        point for point in points
        if not any(other != point and all(x <= y for x, y in zip(other, point)) for other in points)
    }
    eq(frontier, {(10, 10), (F(21, 2), F(17, 2))}, "global Pareto frontier")
    with_h = solve(arithmetic, request, helpers | {c, h})
    eq(tuple(entry.cost for entry in with_h.inputs), (F(15, 2), F(21, 2), F(15, 2)), "Pareto components")
    require(all(worst <= 11 for worst, _ in frontier), "both Pareto points within 11")

    shift, scale = (candidate(arithmetic, name) for name in ("Shift", "Scale"))
    q = task(arithmetic, a.ISOLATE)
    result = solve(arithmetic, q, {shift, scale})
    eq(result.coordinates, (8, 8), "open equation costs")
    expected = ({("2x=8", "x=4"), ("x+3=7", "x=4")}, {("3x=9", "x=3")})
    for entry, paths in zip(result.inputs, expected):
        eq({tuple(str(f.answer.syntax) for f in m.trace.attempts) for m in entry.minima}, paths, "equation paths")
        for minimum in entry.minima:
            s = Accounting.from_trace(minimum.trace)
            eq((s.N, s.J, s.S, s.peak(), minimum.price.A, minimum.price.G), (2, 1, 1, 1, 7, 1), "equation effort")
    eq(tuple(solve(arithmetic, q, {move}).worst for move in (shift, scale)), (inf, inf), "singleton incompleteness")


def check_words(words):
    backward, stack, emit = (candidate(words, name) for name in ("Backward", "Stack", "Emit"))
    for tool, expected in ((Tool.MENTAL, (40, 24, F(41, 2))), (Tool.PAPER, (35, 19, F(31, 2)))):
        request = task(words, w.REVERSE, tool)
        short, pair, _ = routes(words, w.REVERSE, tool)
        left, right = accounting(pair)
        eq((left.work(), right.work(), right.work({stack})), (16, *expected[:2]), "aabb reversal effort")
        eq((left.price({backward, stack, emit}).total, right.price({backward, stack, emit}).total),
           (F(17, 2), expected[2]), "open reversal alternatives")
        eq((right.N, right.J, right.S), (5, 3, 0), "Stack attempts")
        eq(local_counts(pair[1].attempts[0]), {"I": 8, "P": 8}, "Stack direct work")
        eq((right.W, right.R, right.peak()), (0, 0, 4) if tool is Tool.MENTAL else (4, 4, 1), "Stack tool storage")
        eq(Accounting.from_trace(short[1]).peak(), 2 if tool is Tool.MENTAL else 1, "ab stack peak")
        old = solve(words, request, {backward, emit})
        new = solve(words, request, {backward, emit, stack})
        eq(tuple(y.cost - x.cost for x, y in zip(old.inputs, new.inputs)), (F(1, 2),) * 3, "fan raises every minimum")
        eq(new.mean - old.mean, F(1, 2), "fan raises mean")
    enc = sole(routes(words, w.ENCODE))
    dec = sole(routes(words, w.DECODE))
    eq((price_trace(enc[0]).A, price_trace(dec[0]).A), (16, 18), "aabb encoding and decoding")
    eq(local_counts(enc[0].attempts[0]), {"I": 4, "T": 4, "P": 4}, "Encode edits, tests and iterations")
    eq(local_counts(dec[0].attempts[0]), {"I": 6}, "Decode runs and marks")
    for forward, back in zip(enc, dec):
        eq((forward.answer, back.answer), (back.argument, forward.argument), "word round trips")
    splits = w.RUNS.represent((("a", "|"), ("a", "|"), ("b", "||")))
    checks = task(words, w.ENCODE).check(enc[0].argument, splits)
    eq((checks.syntax, checks.normal, checks.semantics), (True, False, True), "split-run rejection")


def main():
    arithmetic, words = observe(a.build()), observe(w.build())
    check_contracts(arithmetic, words)
    check_search_guards()
    additions, contexts = check_trace_math(arithmetic, words)
    counterexamples()
    check_add(arithmetic)
    print(f"§7.1 passed: {additions:,} trace and {contexts:,} prompted mastery additions; "
          "both set-function counterexamples, tools and preparation.")
    check_borrow(arithmetic)
    print("§7.2 passed: borrowing table, automatic scans and isolated paper replay.")
    check_representations(arithmetic)
    print("§7.3 passed: representation contracts, multiplication and all 16 fraction-sum traces.")
    check_comparison(arithmetic)
    print("§7.4 passed: open solving, global Pareto frontier and equation routes.")
    check_words(words)
    print("§7.5 passed: word control, storage, fan and round trips.")
    print("M1 verification passed.")


if __name__ == "__main__":
    main()
