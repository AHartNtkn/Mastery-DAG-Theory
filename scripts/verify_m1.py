#!/usr/bin/env python3
"""Execute the M1 probes and verify the numeric and structural claims in §§4 and 7."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain, combinations
from math import inf
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Apply, Bind, Call, Contract, EffortParams, Format, If, Operation, Pack, Presentation,
    Primitive, Production, Ref, Request, Return, Specification, Theory, direct_effort,
    execute, instance_effort, method_effort, observe, peak_holdings, product, scenarios,
    strict_improvement, target_coverage,
)
from mastery_dag.probes import arithmetic as a, words as w


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def runs(observed, operation, name=None, *, callee=None):
    request = next(req for req in observed.target_runs if req.operation is operation)
    return tuple(
        trace for trace in observed.target_runs[request]
        if (name is None or trace.root.candidate.production.name == name)
        and (callee is None or any(c.production.name == callee
                                   for c in trace.root.candidate.callees.values()))
    )


def helper(observed, operation):
    candidate, = (candidate for candidate in observed.candidates if candidate.operation is operation)
    return candidate


def proper(trace):
    return {frame.candidate for frame in trace.root.walk() if frame is not trace.root}


def breakdown(trace, mastered=()):
    lines = [f"{trace.root.candidate.production.name} on {trace.root.argument.syntax!r}"]
    for frame in trace.root.walk():
        counts = Counter(event.kind for event in frame.events)
        held = max(dict(t.holdings).get(frame.id, 0) for t in trace.instants)
        lines.append(
            f"  #{frame.id} {frame.candidate.operation.name} on {frame.argument.syntax!r}"
            f" — {dict(counts)}, local effort {direct_effort(frame)}, local peak {held}"
        )
    lines.append(f"  Stack peak {peak_holdings(trace)}, residual peak {peak_holdings(trace, mastered)}")
    return "\n".join(lines)


def expect_costs(traces, expected, mastered=()):
    require(len(traces) == len(expected), "Wrong number of traces for cost comparison")
    for trace, cost in zip(traces, expected):
        actual = instance_effort(trace, mastered)
        require(isinstance(actual, Fraction), "Instance effort must be exact")
        if actual != cost:
            raise AssertionError(
                f"Expected effort {cost}, got {actual}\n{breakdown(trace, mastered)}"
            )


def expect_peaks(traces, expected):
    actual = tuple(map(peak_holdings, traces))
    if actual != expected:
        raise AssertionError(
            f"Expected peaks {expected}, got {actual}\n"
            + "\n".join(map(breakdown, traces))
        )


def expect_answers(traces, expected):
    actual = tuple(trace.root.answer.syntax if trace.root.succeeded else None for trace in traces)
    require(actual == expected, f"Expected answers {expected!r}, got {actual!r}")


def profile_checks(observed, total_roots, total_runs, total_misses, expected):
    require(sum(map(len, observed.space.roots.values())) == total_roots, "Root expansion count")
    require(sum(map(len, observed.target_runs.values())) == total_runs, "Root run count")
    require(sum(not run.root.succeeded for group in observed.target_runs.values() for run in group)
            == total_misses, "Root miss count")
    for request, traces in observed.target_runs.items():
        for root in observed.space.roots[request]:
            root_runs = tuple(trace for trace in traces if trace.root.candidate == root)
            require(tuple(trace.root.argument for trace in root_runs) == request.profile,
                    f"Profile execution for {request.name}")
            answers = expected.get(root.production.name, expected[request.name])
            expect_answers(root_runs, answers)
            coverage = target_coverage(request, root, traces)
            require(coverage.compatible, "Compatible operation declaration")
            require(coverage.complete == all(answer is not None for answer in answers),
                    f"Complete coverage for {root.production.name}")
            require(tuple(entry.argument for entry in coverage.successes)
                    == tuple(trace.root.argument for trace in root_runs if trace.root.succeeded),
                    f"Successful subset for {root.production.name}")
            require(tuple(entry.cost for entry in coverage.successes)
                    == tuple(instance_effort(trace) for trace in root_runs if trace.root.succeeded),
                    f"Successful input costs for {root.production.name}")
            require(coverage.cost == (
                max(instance_effort(trace) for trace in root_runs) if coverage.complete else inf
            ), f"Full or infinite target cost for {root.production.name}")
            for trace in root_runs:
                for invocation in trace.invocations():
                    frame = invocation.root
                    contract = frame.candidate.operation
                    require(contract.accepts(frame.argument), f"{contract.name} input contract")
                    if frame.answer is None:
                        guard = frame.candidate.production.guard
                        require(guard is not None and not guard.applies(frame.argument.syntax),
                                "Miss must be the stated guard complement")
                    else:
                        checks = contract.check(frame.argument, frame.answer)
                        require(checks.syntax, f"{contract.name} output syntax")
                        require(checks.normal, f"{contract.name} required normal form")
                        require(checks.semantics, f"{contract.name} decoded semantics")


def check_scenarios(observed):
    additions = 0
    for candidate, profile in observed.profiles.items():
        full_scenarios = tuple(chain.from_iterable(map(scenarios, profile)))
        for trace in profile:
            require(instance_effort(trace) == max(j.cost() for j in scenarios(trace)),
                    "Scenario and peak formulas must agree on each observed input")
        identities = tuple(dict.fromkeys(
            identity for scenario in full_scenarios for term in scenario.terms for identity in term.path
        ))
        # Equal coefficients on each path give the same cost and loss for every mastery set.
        representatives = {}
        for scenario in full_scenarios:
            weights = defaultdict(Fraction)
            for term in scenario.terms:
                if term.weight:
                    weights[term.path] += term.weight
            representatives.setdefault(frozenset(weights.items()), scenario)
        distinct = tuple(representatives.values())
        subsets = [
            frozenset(group) for size in range(len(identities) + 1)
            for group in combinations(identities, size)
        ]
        costs = {mastered: tuple(j.cost(mastered) for j in distinct) for mastered in subsets}
        worst = {mastered: max(values) for mastered, values in costs.items()}
        require(worst[frozenset()] == method_effort(candidate, profile), "Method scenario maximum")
        for before in subsets:
            for identity in set(identities) - before:
                after = before | {identity}
                additions += 1
                drops = tuple(j.loss(before, after) for j in distinct)
                differences = tuple(x - y for x, y in zip(costs[before], costs[after]))
                require(drops == differences, "Exact scenario subtraction identity")
                require(all(drop >= 0 for drop in drops), "Scenario monotonicity")
                require(worst[after] <= worst[before], "Method monotonicity")
                strict = all(drop > 0 for cost, drop in zip(costs[before], drops)
                             if cost == worst[before])
                require(strict == (worst[after] < worst[before]), "Strictness criterion on all ties")
        outside = set(observed.candidates) - {
            frame.candidate for trace in profile for frame in trace.root.walk()
        }
        require(method_effort(candidate, profile, outside) == worst[frozenset()],
                "Mastery outside the occurring paths cannot help")
        require(method_effort(candidate, profile, {candidate}) == 0, "Self-mastery")
    return additions


def check_addition(arithmetic, word_control):
    addition = runs(arithmetic, a.ADD)
    add_root = addition[0].root.candidate
    carry_fact, subtraction_fact = helper(arithmetic, a.A), helper(arithmetic, a.S)
    require(all(trace.root.candidate == add_root for trace in addition), "Parameterized addition")
    expect_costs(addition, (13, 13, 11))
    expect_costs(addition[:1], (7,), {carry_fact})
    expect_costs(addition, (13, 13, 11), {subtraction_fact})
    expect_peaks(addition, (1, 1, 0))
    first = addition[0].root
    require(len(first.events) == 6 and direct_effort(first) == 5, "Addition root effort")
    require(sum(direct_effort(frame) for frame in list(first.walk())[1:]) == 6, "Addition fact effort")
    require(tuple(instance_effort(trace) for trace in addition).count(method_effort(add_root, addition))
            == 2, "Two maximal addition inputs")
    js = tuple(chain.from_iterable(map(scenarios, addition)))
    require(strict_improvement(js, (), {carry_fact}), "Strict addition savings by mastering A")
    require(not strict_improvement(js, (), {subtraction_fact}), "Unrelated mastery changes no tie")
    checks = check_scenarios(arithmetic) + check_scenarios(word_control)
    print(f"1. Monotonicity and strict savings passed ({checks:,} single additions).")


def check_borrow(arithmetic):
    traces = runs(arithmetic, a.SUB)
    borrow, zeros = helper(arithmetic, a.B), helper(arithmetic, a.Z)
    expect_costs(traces, (25, 37, 53))
    expect_peaks(traces, (1, 2, 3))
    expect_costs(traces[:2], (25, 24), {zeros})
    expect_costs(traces[:2], (18, 18), {borrow})
    z_frames = tuple(next(f for f in trace.root.walk() if f.candidate == zeros) for trace in traces[1:])
    require(tuple(direct_effort(trace.root) for trace in traces) == (12, 12, 16), "Subtraction roots")
    require(tuple(
        sum(direct_effort(frame) for frame in trace.root.walk() if frame.candidate == borrow)
        for trace in traces
    ) == (5, 4, 4), "Local effort of Borrow on each branch")
    require(tuple(
        sum(direct_effort(frame) for frame in trace.root.walk() if frame.candidate.operation is a.S)
        for trace in traces
    ) == (6, 6, 8), "Digit subtraction calls")
    require(tuple(direct_effort(f) for f in z_frames) == (11, 19), "Same Z, different direct effort")
    require(tuple(sum(event.kind == "P" for event in f.events) for f in z_frames) == (3, 5),
            "One push and one pop per zero, plus one decrement")
    require(tuple(sum(event.kind == "T" for event in f.events) for f in z_frames) == (2, 3),
            "While includes the final false test")
    print("2. Load and guarded reuse passed (subtraction costs 25, 37, 53).")


def check_representations(arithmetic):
    reduce = runs(arithmetic, a.REDUCE)
    to_mixed = runs(arithmetic, a.TO_MIXED)
    to_fraction = runs(arithmetic, a.TO_FRACTION)
    fraction = reduce[-1].root.answer
    mixed = to_mixed[0].root.answer
    expect_costs(reduce[-1:], (27,))
    expect_costs(to_mixed[:1], (2,))
    gcd = next(frame for frame in reduce[-1].root.walk() if frame.candidate.operation is a.GCD)
    require(sum(event.kind == "I" for event in gcd.events) == 3, "Three Euclidean iterations on 7/4")
    require(sum(event.declaration is a.DIV for event in reduce[-1].root.events) == 2,
            "Reduce calls Div directly on the numerator and denominator")
    require(fraction.decode() == mixed.decode() and fraction.format is not mixed.format,
            "Equal denotation, distinct formats")
    require(not a.REDUCE.check(reduce[-1].root.argument, mixed).syntax, "Reduce rejects mixed syntax")
    require(not a.TO_MIXED.check(to_mixed[0].root.argument, fraction).syntax,
            "Conversion rejects fraction syntax")
    unreduced = a.FRACTION.represent(a.FractionSyntax("4", "6"))
    checks = a.REDUCE.check(reduce[0].root.argument, unreduced)
    require(checks.syntax and checks.semantics and not checks.normal, "Reject equivalent 4/6")
    for trace in to_fraction:
        forward = execute(to_mixed[0].root.candidate, trace.root.answer)
        require(forward.root.answer == trace.root.argument, "Mixed → fraction → mixed")
    for forward in to_mixed:
        for candidate in {trace.root.candidate for trace in to_fraction}:
            backward = execute(candidate, forward.root.answer)
            require(backward.root.answer == forward.root.argument, "Fraction → mixed → fraction")
    request = next(req for req in arithmetic.target_runs if req.operation is a.TO_MIXED)
    coverage = target_coverage(request, reduce[-1].root.candidate, reduce)
    require(not coverage.compatible and coverage.cost == inf, "Equal values do not confer coverage")
    print("3. Representation separation and both round trips passed.")


def check_alternatives(arithmetic):
    half = runs(arithmetic, a.COMPARE, "Half benchmark")
    common = runs(arithmetic, a.COMPARE, "Common denominator", callee="Partial products")
    expect_costs(half[:1], (19,))
    expect_costs(common[:1], (26,))
    require(a.HALF in half[0].root.candidate.callees and a.MUL in common[0].root.candidate.callees,
            "Comparison alternatives call different operations")
    expect_answers(half, (-1, None, 0))
    require(half[1].root.events[-1].kind == "T" and half[1].root.events[-1].result is False,
            "Benchmark executed its failing guard")
    request = next(req for req in arithmetic.target_runs if req.operation is a.COMPARE)
    require(target_coverage(request, half[0].root.candidate, half, {half[0].root.candidate}).cost == inf,
            "A routine miss still leaves a target uncovered")
    partial = runs(arithmetic, a.MUL, "Partial products")
    standard = runs(arithmetic, a.MUL, "Standard")
    require(partial[0].root.candidate != standard[0].root.candidate, "Distinct multiplication expansions")
    expect_answers(partial[:1], ("322",))
    expect_answers(standard[:1], ("322",))
    expect_costs(partial[:1], (61,))
    expect_costs(standard[:1], (45,))
    expect_peaks((partial[0], standard[0]), (1, 2))
    for trace, summands, local, products, additions in (
        (partial[0], ("12", "80", "30", "200"), 19, 8, 32),
        (standard[0], ("92", "230"), 9, 14, 18),
    ):
        children = tuple(trace.invocations())[1:]
        calls = {event.child.id: event.declaration for event in trace.root.events if event.child}
        add_calls = tuple(child for child in children if calls.get(child.root.id) is a.ADD)
        product_calls = tuple(child for child in children if calls.get(child.root.id) in (a.D, a.ROW))
        require(tuple(child.root.argument.syntax[1] for child in add_calls) == summands, "Summand order")
        require(direct_effort(trace.root) == local, "Multiplication root effort")
        require(sum(direct_effort(frame) for child in product_calls for frame in child.root.walk())
                == products, "Digit or row effort before the shared peak charge")
        require(sum(direct_effort(frame) for child in add_calls for frame in child.root.walk())
                == additions, "Accumulation effort before the shared peak charge")
        carry_case = add_calls[2] if len(summands) == 4 else add_calls[1]
        expect_peaks((carry_case,), (0 if len(summands) == 4 else 1,))
    require(a.ROW not in partial[0].root.candidate.callees and a.ROW in standard[0].root.candidate.callees,
            "Only standard multiplication calls Row")
    for operation in (a.COMPARE, a.FRAC_SUM):
        for trace in runs(arithmetic, operation):
            multiplications = {frame.candidate for frame in trace.root.walk()
                               if frame.candidate.operation is a.MUL}
            require(len(multiplications) <= 1, "One shared multiplication production per expansion")
    print("4. Alternatives and partial coverage passed (comparison 19/26, multiplication 61/45).")
    return partial, standard


def check_constituents(arithmetic, partial, standard):
    for traces, rival, expected in ((partial, standard, 21), (standard, partial, 11)):
        root = traces[0].root.candidate
        expect_costs(traces[:1], (expected,), proper(traces[0]))
        expect_costs(traces, (0, 0), {root})
        expect_costs(traces, tuple(map(instance_effort, traces)), {rival[0].root.candidate})
    borrow = helper(arithmetic, a.B)
    require(method_effort(borrow, arithmetic.profiles[borrow], {borrow}) == 0, "Standalone Borrow")
    expect_costs(runs(arithmetic, a.SUB)[:2], (18, 18), {borrow})
    print("5. Constituent and self-mastery checks passed (multiplication roots retain 21/11).")


def check_words(words):
    prepend = runs(words, w.REVERSE, "Prepending")
    stack = runs(words, w.REVERSE, "Stack reversal")
    encode, decode = runs(words, w.ENCODE), runs(words, w.DECODE)
    append = helper(words, w.APPEND)
    expect_answers((prepend[1], stack[1]), ("bbaa", "bbaa"))
    require(prepend[1].root.candidate != stack[1].root.candidate, "Distinct reversal expansions")
    expect_costs((prepend[1], stack[1]), (11, 39))
    expect_costs(stack[1:2], (35,), {append})
    expect_costs(stack, (0, 0, 0), {stack[0].root.candidate})
    expect_costs(prepend, tuple(map(instance_effort, prepend)), {stack[0].root.candidate})
    expect_costs(prepend[1:2], (7,), proper(prepend[1]))
    expect_peaks(stack[:2], (2, 4))
    expect_costs((encode[0], decode[0]), (19, 13))
    expect_costs(decode[:1], (9,), {append})
    for forward, backward in zip(encode, decode):
        require(execute(backward.root.candidate, forward.root.answer).root.answer == forward.root.argument,
                "Word → runs → word")
        require(execute(forward.root.candidate, backward.root.answer).root.answer == backward.root.argument,
                "Normal runs → word → runs")
    split = w.RUNS.represent((("a", "|"), ("a", "|"), ("b", "||")))
    checks = w.ENCODE.check(encode[0].root.argument, split)
    require(checks.syntax and checks.semantics and not checks.normal, "Reject split equal runs")
    print("6. Shared word engine passed (reversal 11/39, encode 19, decode 13).")


def check_set_function():
    boolean = Format("Boolean", lambda value: type(value) is bool)
    integer = Format("integer", lambda value: type(value) is int)
    pair = product(integer, integer)
    atoms = tuple(Contract(name, boolean, integer, lambda _, value, n=n: value == n)
                  for n, name in enumerate(("a", "b", "d", "h")))
    operations = tuple(Operation(contract, (Production(contract.name, (
        Return(Apply(Primitive(contract, "F", lambda _, n=n: n), Ref("input"))),
    )),)) for n, contract in enumerate(atoms))
    root = Contract("two Boolean arms", boolean, pair,
                    lambda condition, value: value == ((0, 1) if condition else (2, 3)))
    test = Primitive(
        Contract("Boolean branch", boolean, boolean, lambda arg, out: arg == out), "T", lambda arg: arg,
    )

    def arm(pair, parameter, local):
        first, second = pair
        arg = Ref(parameter)
        return (Bind(local, Call(first, arg)), Return(Pack((Ref(local), Call(second, arg)))))

    def branch(name, parameter, local):
        return Production(name, (
            If(Apply(test, Ref(parameter)), arm(atoms[:2], parameter, local),
               arm(atoms[2:], parameter, local)),
        ), parameter=parameter)

    request = Request(root.name, root, (boolean.represent(True), boolean.represent(False)))
    grammar = Operation(root, (branch("first display name", "input", "local"),
                               branch("other display name", "argument", "renamed")))
    observed = observe(Specification(Theory(), Presentation((*operations, grammar)), (request,)))
    candidate, = observed.space.roots[request]
    aa, bb, dd, hh = (helper(observed, contract) for contract in atoms)

    def g(mastered):
        return method_effort(candidate, observed.profiles[candidate], mastered)

    def sides(left, right):
        return g(left) + g(right), g(left | right) + g(left & right)

    require(sides({aa, bb}, {dd, hh}) == (14, 10), "Counterexample to supermodularity")
    require(sides({aa, dd}, {bb, dd}) == (10, 12), "Counterexample to submodularity")
    rational = EffortParams(f=Fraction(3, 2), c=Fraction(1, 3), r=Fraction(1, 2))
    trace = observed.target_runs[request][0]
    require(instance_effort(trace, (), rational) == Fraction(25, 6), "Nonintegral exact prices")
    print("§4 counterexample passed (14 > 10 and 10 < 12), including alpha-renaming and fractional prices.")


def main():
    arithmetic, words = observe(a.build()), observe(w.build())
    f, m = a.FractionSyntax, a.MixedSyntax
    profile_checks(arithmetic, 14, 35, 1, {
        "Addition": ("633", "1002", "438"),
        "Subtraction": ("326", "246", "846"),
        "Multiplication": ("322", "972"),
        "Divisibility": (True, False),
        "Reduce": (f("2", "3"), f("2", "3"), f("2", "3"), f("7", "4")),
        "Comparison": (-1, 1, 0),
        "Half benchmark": (-1, None, 0),
        "Fraction sum": (f("7", "12"), f("1", "2")),
        "To mixed": (m("1", "3", "4"), m("3", "2", "3")),
        "To fraction": (f("7", "4"), f("11", "3")),
    })
    first_runs = (("a", "||"), ("b", "||"))
    second_runs = (("a", "|"), ("b", "|"), ("a", "||"))
    profile_checks(words, 4, 10, 0, {
        "Reversal": ("ba", "bbaa", "aaba"),
        "Encode": (first_runs, second_runs),
        "Decode": ("aabb", "abaa"),
    })
    print("Profiles passed. Arithmetic had 14 expansions, 35 runs, and 1 miss. "
          "Words had 4 expansions and 10 runs.")
    check_addition(arithmetic, words)
    check_borrow(arithmetic)
    check_representations(arithmetic)
    partial, standard = check_alternatives(arithmetic)
    check_constituents(arithmetic, partial, standard)
    check_words(words)
    check_set_function()
    print("M1 verification passed.")


if __name__ == "__main__":
    main()
