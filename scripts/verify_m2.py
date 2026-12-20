#!/usr/bin/env python3
"""Verify M2 §5 against the complete M1 probes with exact rational costs."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import inf
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Accounting, Budgets, DEFAULT_PARAMS, MasteryDAG, SpecificationError, Tool,
    classify_roles, learn, learning_space, observe, price_trace, solve, validate_dag,
)
from mastery_dag.probes import arithmetic as a, words as w


class Checks:
    def __init__(self):
        self.count = 0
        self.failures = []

    def equal(self, label, actual, expected):
        self.count += 1
        if actual != expected:
            self.failures.append(f"{label}: expected {expected!r}, got {actual!r}")

    def rejects(self, label, action, exception=ValueError):
        try:
            action()
        except ValueError as error:
            # A malformed M1 specification is distinct from invalid M2 inputs.
            self.equal(label, type(error), exception)
        else:
            self.equal(label, "accepted", exception.__name__)


def subsets(skills):
    skills = tuple(skills)
    return {
        frozenset(group) for size in range(len(skills) + 1)
        for group in combinations(skills, size)
    }


def prompted(observed, skill, preparation=(), *, tool=None, inputs=None):
    """Exact prompted minima in the selected entry contexts."""
    return tuple(
        min(Accounting.from_trace(trace).work(preparation) for trace in traces)
        for context, traces in observed.replays[skill].items()
        if (tool is None or context.tool is tool) and (inputs is None or context.argument.syntax in inputs)
    )


def exact_solution(checks, label, request, solution, costs):
    costs = tuple(costs)
    checks.equal(f"{label} profile order", tuple(entry.argument for entry in solution.inputs), request.profile)
    checks.equal(f"{label} input minima", tuple(entry.cost for entry in solution.inputs), costs)
    checks.equal(f"{label} worst and uniform mean", solution.coordinates,
                 (max(costs), sum(costs, F()) / len(costs)))
    checks.equal(f"{label} finite costs use fractions",
                 {type(cost) for cost in (*solution.coordinates, *(entry.cost for entry in solution.inputs))}, {F})


def failure_summary(report):
    return tuple((failure.skill.name, failure.cost, failure.foundation) for failure in report.step_failures)


def task_failure_summary(report):
    return {
        failure.request.name: (failure.bound, {entry.argument: entry.cost for entry in failure.offending_inputs})
        for failure in report.task_failures
    }


def role_flags(role):
    return role.target_necessary, role.learning_necessary_in_order, role.non_blocking_augmentation


def arithmetic_prompt_checks(checks, observed, skills):
    expected = dict.fromkeys(("AddDigit", "MulDigit", "SubDigit", "Div", "CompareInt", "Half"), 3)
    expected.update({
        "Add": 24, "AcrossZeros": 17, "Borrow": 24, "Subtract": 51,
        "Row": 16, "Standard": 70, "Gcd": 34, "Divisibility": 5, "Reduce": 44,
        "To mixed": 4, "To fraction": 24, "Common Denominator": 16, "Benchmark": 13,
        "Shift": 5, "Scale": 5, "Fraction Sum": 109,
        # The §5 table supplies 22 entries. The remaining value is from the M1 replay.
        "Partial Products": 99,
    })
    checks.equal("arithmetic candidate identities by name", set(skills), set(expected))
    empty = {skill: learn(observed, skill) for skill in skills.values()}
    for name, cost in expected.items():
        checks.equal(f"empty preparation for {name}", empty[skills[name]], cost)

    def accounting_for(name, tool, argument):
        trace, = (trace for context, traces in observed.replays[skills[name]].items()
                  if context.tool is tool and context.argument.syntax == argument for trace in traces)
        return Accounting.from_trace(trace), trace

    def breakdown(stats):
        return stats.overhead, tuple(cost for _, cost in stats.local), stats.peak()

    scan, _ = accounting_for("AcrossZeros", Tool.MENTAL, ((3, 0, 0, 1), 1))
    borrow, _ = accounting_for("Borrow", Tool.MENTAL, ((3, 0, 0, 1), 0))
    checks.equal("two-zero scan overhead, direct work and peak", breakdown(scan), (1, (7,), 3))
    checks.equal("two-zero borrow overhead, direct work and peak", breakdown(borrow), (2, (3, 7), 4))
    row, _ = accounting_for("Row", Tool.MENTAL, ("23", 4))
    checks.equal("Row's carry and result digit holdings", row.peak(), 2)
    for name in ("Shift", "Scale"):
        stats, _ = accounting_for(name, Tool.MENTAL, a.Equation(2, 6, 14))
        checks.equal(f"{name} shared equation holding", stats.loads, ((0, frozenset()), (1, frozenset())))
    gcd, trace = accounting_for("Gcd", Tool.MENTAL, ("7", "12"))
    checks.equal("Gcd on 7/12 overhead, direct work and peak", breakdown(gcd), (10, (11, 2, 2, 2, 2, 2), 1))
    checks.equal("Gcd on 7/12 Euclidean iterations", sum(event.kind == "I" for event in trace.attempts[0].events), 5)
    reduced, _ = accounting_for("Reduce", Tool.MENTAL, a.FractionSyntax("7", "12"))
    checks.equal("Reduce on 7/12 incremental effort over Gcd", reduced.work() - gcd.work(), 10)
    partial, _ = accounting_for("Partial Products", Tool.MENTAL, ("36", "27"))
    checks.equal("Partial Products maximum replay breakdown",
                 (partial.overhead, sum(cost for _, cost in partial.local), partial.peak()), (41, 49, 3))

    for context, traces in observed.replays[skills["To fraction"]].items():
        priced = [(Accounting.from_trace(trace), trace) for trace in traces]
        best, trace = min(priced, key=lambda pair: pair[0].work())
        root = trace.attempts[0]
        multiply, add = root.attempts
        checks.equal(f"To fraction cheapest product on {context.argument.syntax}", multiply.candidate.name,
                     "Partial Products")
        # Count the root match and its two transitions/switches separately
        # from the product and addition work before peak storage.
        nested = [Accounting.from_trace(replace(trace, attempts=(frame,), instants=())) for frame in (multiply, add)]
        nested_work = tuple(stats.overhead + sum(cost for _, cost in stats.local) for stats in nested)
        checks.equal("To fraction overhead, nested work and peak charge",
                     (best.overhead - sum(stats.overhead for stats in nested), *nested_work, 3 * best.peak()),
                     (3, 13, 5, 3))

    standard = skills["Standard"]
    large = {("23", "14"), ("36", "27")}
    costs = prompted(observed, standard, inputs=large)
    checks.equal("Standard's two large contexts", costs, (68, 70))
    for name, savings in (("AddDigit", (10, 12)), ("MulDigit", (8, 8)), ("Row", (4, 4))):
        prepared = prompted(observed, standard, {skills[name]}, inputs=large)
        checks.equal(f"Standard large context savings with {name}", tuple(x - y for x, y in zip(costs, prepared)),
                     savings)
    for preparation in (set(), {skills["AddDigit"]}, {skills["MulDigit"]}, {skills["Row"]},
                        {skills["MulDigit"], skills["Row"]}):
        small = {context.argument.syntax for context in observed.contexts(standard)} - large
        checks.equal("Standard's one-digit contexts cost less",
                     max(prompted(observed, standard, preparation, inputs=small))
                     < min(prompted(observed, standard, preparation, inputs=large)), True)

    helpers = ("Add", "AddDigit", "MulDigit", "Gcd", "Div", "Row", "Standard")
    for bits in product((0, 1), repeat=len(helpers)):
        add, digit, mul, gcd, div, row, std = bits
        preparation = {skills[name] for name, present in zip(helpers, bits) if present}
        expected = tuple(
            7 + 12 + 5 * (5 - add - 2 * digit) + 3 * (8 - 2 * mul + min(0, 2 - row - 2 * std))
            + 6 + 2 * iterations + (2 * iterations + 1) * (1 - gcd) + (2 * iterations + 4) * (1 - div)
            for iterations in (5, 2)
        )
        names = ", ".join(name for name, present in zip(helpers, bits) if present) or "empty"
        checks.equal(f"Fraction Sum prompted cost formula with {names}",
                     prompted(observed, skills["Fraction Sum"], preparation), expected)
        for context, traces in observed.replays[skills["Fraction Sum"]].items():
            minima = min(Accounting.from_trace(trace).work(preparation) for trace in traces)
            constant_choice = [
                trace for trace in traces
                if len({frame.candidate for frame in trace.attempts[0].attempts if frame.candidate.operation is a.MUL}) == 1
            ]
            checks.equal(f"Fraction Sum constant product choice with {names} on {context.argument.syntax}",
                         min(Accounting.from_trace(trace).work(preparation) for trace in constant_choice), minima)
    return empty


def divergence_checks(checks, observed, backbone, skills, learn_budget):
    digit, mul, row, standard = (skills[name] for name in ("AddDigit", "MulDigit", "Row", "Standard"))
    helpers = {digit, mul, row}
    subset = helpers | {standard}
    restricted = backbone.restrict(subset)
    native = learning_space(observed, subset, learn_budget)
    preparations = {frozenset({digit}), frozenset({mul, row})}
    checks.equal("Standard singleton preparation costs",
                 (learn(observed, standard, {mul}), learn(observed, standard, {row})), (62, 66))
    checks.equal("Standard minimal attainable preparations", native.minimal_clauses(standard), preparations)
    for helper in helpers:
        checks.equal(f"{helper.name} has an empty preparation", native.minimal_clauses(helper), {frozenset()})

    without_standard = subsets(helpers)
    with_standard = {state | {standard} for state in without_standard if any(p <= state for p in preparations)}
    expected_native = without_standard | with_standard
    checks.equal("arithmetic expected native states with and without Standard",
                 (len(with_standard), len(without_standard)), (5, 8))
    checks.equal("arithmetic native states", native.states, expected_native)
    checks.equal("arithmetic native state count", len(native.states), 13)
    checks.equal("arithmetic restricted ideal family",
                 restricted.ideals(), expected_native - {frozenset({mul, row, standard})})
    checks.equal("arithmetic restricted ideal count", len(restricted.ideals()), 12)
    checks.equal("arithmetic native intersection closure", native.is_intersection_closed, False)
    checks.equal("arithmetic native canonical DAG", native.canonical_dag, None)
    checks.equal("minimal Standard histories intersect in an unattainable singleton",
                 (frozenset({digit, standard}) & frozenset({mul, row, standard})) in native.states, False)

    for state in expected_native:
        native_next = {skill for skill in subset - state if state | {skill} in expected_native}
        checks.equal(f"arithmetic native next steps at {state_names(state)}", native.outer_fringe(state), native_next)
    for state in restricted.ideals():
        allowed = helpers - state
        if digit in state and standard not in state:
            allowed.add(standard)
        checks.equal(f"arithmetic DAG frontier at {state_names(state)}", restricted.frontier(state), allowed)
        omitted = {standard} if state == frozenset({mul, row}) else set()
        checks.equal(f"arithmetic frontier vs. readiness at {state_names(state)}",
                     native.outer_fringe(state) - restricted.frontier(state), omitted)

    unreachable = learning_space(observed, {standard}, learn_budget)
    checks.equal("unreachable skill has no clause", unreachable.minimal_clauses(standard), frozenset())
    checks.equal("singleton unattainable subset states", unreachable.states, {frozenset()})
    checks.equal("intersection closure on the reachable ground set", unreachable.is_intersection_closed, True)
    checks.equal("no compulsory DAG spanning unreachable skills", unreachable.canonical_dag, None)


def state_names(state):
    return ", ".join(sorted(skill.name for skill in state)) or "empty"


def arithmetic_negative_checks(checks, observed, s, backbone, augmented, budgets, bounds, base, aug, compare):
    vertices, edges = backbone.vertices, backbone.edges
    add_digit, add, std, fraction_sum, div, scale, shift = (
        s[name] for name in ("AddDigit", "Add", "Standard", "Fraction Sum", "Div", "Scale", "Shift")
    )

    def validate(dag, budget=budgets):
        return validate_dag(observed, dag, budget)

    cycle_dag = MasteryDAG(observed, vertices, edges | {(scale, shift), (shift, scale)})
    cycle = validate(cycle_dag)
    checks.equal("cycle rejection", cycle.budget_feasible, False)
    checks.equal("cycle witness", cycle.cycle in ((scale, shift, scale), (shift, scale, shift)), True)
    checks.equal("cycle stops predecessor pricing", (cycle.step_costs, cycle.total_learn_effort), ({}, None))
    checks.rejects("cyclic proposal has no strict closure", lambda: cycle_dag.transitive_closure)

    foundation = validate(MasteryDAG(observed, vertices, edges - {(add_digit, std)} | {(add_digit, fraction_sum)}))
    checks.equal("unlearnable foundation rejection", foundation.budget_feasible, False)
    checks.equal("sole foundation failure", failure_summary(foundation), (("Standard", 70, True),))
    checks.equal("Standard foundation preparation", tuple(f.preparation for f in foundation.step_failures),
                 (frozenset(),))
    checks.equal("no target failure for unlearnable foundation", foundation.task_failures, ())

    omitted_div = validate(MasteryDAG(observed, vertices, edges - {(div, fraction_sum)}))
    checks.equal("frontier preparation rejection", omitted_div.budget_feasible, False)
    checks.equal("sole non-foundation failure", failure_summary(omitted_div), (("Fraction Sum", 74, False),))
    checks.equal("frontier failure preparation", tuple(f.preparation for f in omitted_div.step_failures),
                 (backbone.predecessors(fraction_sum) - {div},))
    checks.equal("no target failure from missing Div edge", omitted_div.task_failures, ())

    isolate = next(q for q in bounds if q.operation is a.ISOLATE)
    no_scale = validate(backbone.restrict(vertices - {scale}))
    no_common = validate(augmented.restrict(augmented.vertices - {s["Common Denominator"]}))
    for label, report, expected in (
        ("omitted Scale", no_scale, {isolate.name: (8, dict.fromkeys(isolate.profile, inf))}),
        ("omitted Common Denominator", no_common, {compare.name: (11, {compare.profile[1]: inf})}),
    ):
        checks.equal(f"{label} rejected", report.budget_feasible, False)
        checks.equal(f"{label} target diagnostics", task_failure_summary(report), expected)
        checks.equal(f"{label} step diagnostics", report.step_failures, ())

    tight = Budgets(budgets.learn_budget, {**bounds, compare: 10})
    checks.equal("Compare bound 10 accepts backbone", validate(backbone, tight).budget_feasible, True)
    tight_aug = validate(augmented, tight)
    checks.equal("Compare bound 10 rejects augmentation", tight_aug.budget_feasible, False)
    checks.equal("augmentation fails only the middle comparison",
                 task_failure_summary(tight_aug), {compare.name: (10, {compare.profile[1]: F(21, 2)})})
    checks.equal("augmentation has no learning failures at Compare bound 10", tight_aug.step_failures, ())
    checks.equal("sole Compare violation comes from fan",
                 {(m.price.A, m.price.G) for m in tight_aug.task_solutions[compare].inputs[1].minima},
                 {(10, F(1, 2))})

    half_only = validate(MasteryDAG(observed, vertices | {s["Half"]}, edges))
    checks.equal("Half alone is admissible", half_only.budget_feasible, True)
    exact_solution(checks, "Half alone Compare", compare, half_only.task_solutions[compare], (10, 10, 10))

    loose = Budgets(budgets.learn_budget, {**bounds, compare: 12})
    without_cmp = vertices - {s["CompareInt"]}
    augmented_without_cmp = augmented.vertices - {s["CompareInt"]}
    checks.equal("CompareInt is the only remaining frontier skill",
                 augmented.frontier(augmented_without_cmp), {s["CompareInt"]})
    checks.equal("Compare at the intermediate backbone ideal",
                 solve(observed, compare, without_cmp).coordinates, (12, 12))
    intermediate = validate(augmented.restrict(augmented_without_cmp), loose)
    checks.equal("intermediate Compare costs before CompareInt",
                 intermediate.task_solutions[compare].worst, F(25, 2))
    checks.equal("intermediate ideal fails Compare bound 12", intermediate.budget_feasible, False)
    checks.equal("full augmentation passes Compare bound 12", validate(augmented, loose).budget_feasible, True)

    shortcut = (add_digit, fraction_sum)
    transitive = MasteryDAG(observed, vertices, edges | {shortcut})
    transitive_report = validate(transitive)
    checks.equal("shortcut graph is admissible", transitive_report.budget_feasible, True)
    checks.equal("shortcut closure", transitive.transitive_closure, backbone.transitive_closure)
    checks.equal("shortcut Hasse graph", transitive.hasse_edges, backbone.hasse_edges)
    checks.equal("shortcut transitive redundancy", transitive_report.transitively_redundant_edges, {shortcut})
    checks.equal("shortcut learning prices", transitive_report.step_costs, base.step_costs)
    checks.equal("shortcut terminal solutions", transitive_report.task_solutions, base.task_solutions)

    for label, edge, before, after, total, rank_violation in (
        ("useful", (add_digit, add), 24, 18, 396, False),
        ("zero saving", (scale, shift), 5, 5, 402, True),
    ):
        source, target = edge
        variant = MasteryDAG(observed, vertices, edges | {edge})
        report = validate(variant)
        checks.equal(f"{label} extra cover is admissible", report.budget_feasible, True)
        checks.equal(f"{label} extra cover changes the initial frontier",
                     backbone.frontier(()) - variant.frontier(()), {target})
        checks.equal(f"{label} extra cover learning cost", (base.step_costs[target], report.step_costs[target]),
                     (before, after))
        checks.equal(f"{label} extra cover total learning effort", report.total_learn_effort, total)
        checks.equal(f"{label} extra cover redundancy diagnostics",
                     tuple((r.edge, r.relaxed_cost, r.saving, r.zero_saving, r.rank_violation)
                           for r in report.effort_redundant_covers),
                     ((edge, before, before - after, before == after, rank_violation),))
        checks.equal(f"{label} extra cover terminal solutions", report.task_solutions, base.task_solutions)
        checks.equal(f"{label} extra cover relaxes to backbone", variant.relax_cover(source, target), backbone)

    chain = MasteryDAG(observed, vertices, edges | {(scale, shift), (shift, add)})
    relaxed = chain.relax_cover(scale, shift)
    checks.equal("relaxation removes exactly one comparable pair",
                 relaxed.transitive_closure, chain.transitive_closure - {(scale, shift)})
    checks.equal("relaxation preserves other predecessor sets",
                 {skill: relaxed.predecessors(skill) for skill in vertices - {shift}},
                 {skill: chain.predecessors(skill) for skill in vertices - {shift}})
    checks.equal("canonical relaxation introduces the exposed cover", relaxed.edges, edges | {(scale, add), (shift, add)})
    checks.equal("canonical relaxation is admissible", validate(relaxed).budget_feasible, True)
    checks.rejects("transitive pair cannot be relaxed as a cover", lambda: transitive.relax_cover(*shortcut))

    checks.equal("arithmetic backbone total learning effort", base.total_learn_effort, 402)
    checks.equal("arithmetic augmented total learning effort", aug.total_learn_effort, 418)

    unknown = replace(add_digit, identity=("unknown",))
    checks.rejects("unknown candidate identity", lambda: MasteryDAG(observed, vertices | {unknown}))
    checks.rejects("known candidate outside graph edge endpoints",
                   lambda: MasteryDAG(observed, vertices, edges | {(s["Half"], add)}))
    checks.rejects("unknown edge endpoint", lambda: MasteryDAG(observed, vertices, edges | {(unknown, add)}))
    checks.rejects("nonpositive learn budget", lambda: Budgets(0, bounds))
    checks.rejects("nonpositive scalar target bound", lambda: Budgets(60, -1))
    checks.rejects("nonpositive indexed target bound", lambda: Budgets(60, {**bounds, compare: 0}))
    checks.rejects("missing target bound", lambda: validate(
        backbone, Budgets(60, {q: bound for q, bound in bounds.items() if q is not compare})))
    checks.rejects("extra target bound", lambda: validate(backbone, Budgets(60, {**bounds, replace(compare): 11})))
    checks.rejects("task names cannot substitute for request identities", lambda: Budgets(60, {compare.name: 11}))
    checks.equal("scalar target bounds broadcast", Budgets(60, F(121, 2)).bounds_for(observed),
                 dict.fromkeys(bounds, F(121, 2)))
    checks.rejects("learning space rejects unknown candidate", lambda: learning_space(observed, {unknown}, 60))
    specification = observed.space.specification
    bad_request = replace(compare, profile=(compare.profile[0],) * 2, masses=None)
    checks.rejects("M1 duplicate profile input remains a specification error",
                   lambda: observe(replace(specification, requests=(bad_request,))), SpecificationError)


def verify_arithmetic(checks):
    observed = observe(a.build())
    s = {skill.name: skill for skill in observed.candidates}
    checks.equal("arithmetic candidate count", len(observed.candidates), 23)
    empty = arithmetic_prompt_checks(checks, observed, s)
    task_table = {
        "Add": ((15, 15, 12), 15), "Add (paper)": ((14, 14, 11), 14),
        "Subtract": ((15, 19, 24), 24), "Subtract (paper)": ((16, 18, 22), 22),
        "Multiply": ((37, 36), 37), "Divisibility": ((2, 2), 2), "Reduce": ((15, 15, 15), 15),
        "Compare": ((10, 10, 10), 11), "Fraction sum": ((60, 54), 60),
        "To mixed": ((2, 2), 2), "To fraction": ((15, 15), 15), "Isolate": ((8, 8), 8),
    }
    requests = observed.space.specification.requests
    checks.equal("arithmetic task index", {q.name for q in requests}, task_table.keys())
    bounds = {q: task_table[q.name][1] for q in requests}
    compare = next(q for q in requests if q.operation is a.COMPARE)
    budgets = Budgets(60, bounds)

    maximal_helpers = ("Standard", "Row", "MulDigit", "Add", "Div", "Gcd")
    digit, std, fraction_sum = s["AddDigit"], s["Standard"], s["Fraction Sum"]
    edges = {(digit, std), *((s[name], fraction_sum) for name in maximal_helpers)}
    vertices = frozenset(observed.candidates) - {s["Partial Products"], s["Half"], s["Benchmark"]}
    backbone = MasteryDAG(observed, vertices, edges)
    augmented = MasteryDAG(observed, vertices | {s["Half"], s["Benchmark"]}, edges)
    step_costs = {**{skill: empty[skill] for skill in vertices}, std: 58, fraction_sum: 60}
    checks.equal("arithmetic backbone size and cover count", (len(vertices), len(backbone.covers)), (20, 7))
    checks.equal("Standard predecessors", backbone.predecessors(std), {digit})
    checks.equal("Fraction Sum predecessors", backbone.predecessors(fraction_sum),
                 {digit, *(s[name] for name in maximal_helpers)})
    base = validate_dag(observed, backbone, budgets)
    aug = validate_dag(observed, augmented, budgets)
    for label, dag, report, expected_steps in (
        ("arithmetic backbone", backbone, base, step_costs),
        ("arithmetic augmentation", augmented, aug, {**step_costs, s["Half"]: 3, s["Benchmark"]: 13}),
    ):
        checks.equal(f"{label} admissibility", report.budget_feasible, True)
        checks.equal(f"{label} exact step costs", report.step_costs, expected_steps)
        checks.equal(f"{label} step and total costs use fractions",
                     {type(cost) for cost in (*report.step_costs.values(), report.total_learn_effort)}, {F})
        checks.equal(f"{label} foundations", dag.foundations, dag.vertices - {std, fraction_sum})
        checks.equal(f"{label} covers", report.covers, edges)
        checks.equal(f"{label} has no transitive edges", report.transitively_redundant_edges, frozenset())
        checks.equal(f"{label} has no effort-redundant covers", report.effort_redundant_covers, ())
        for q in requests:
            costs = (F(15, 2), F(21, 2), F(15, 2)) if dag is augmented and q is compare else task_table[q.name][0]
            exact_solution(checks, f"{label} {q.name}", q, report.task_solutions[q], costs)

    for source, target, expected in (
        (digit, std, 70), *((s[name], fraction_sum, cost)
                          for name, cost in zip(maximal_helpers, (63, 63, 66, 65, 74, 71))),
    ):
        prep = backbone.predecessors(target) - {source}
        actual = learn(observed, target, prep)
        checks.equal(f"omitting {source.name} from {target.name} preparation", actual, expected)
        checks.equal(f"{source.name} -> {target.name} cover indispensable", actual > budgets.learn_budget, True)

    for q in requests:
        if q is not compare:
            checks.equal(f"augmentation leaves {q.name} terminal coordinates fixed",
                         aug.task_solutions[q].coordinates, base.task_solutions[q].coordinates)
        if q.operation in (a.MUL, a.FRAC_SUM, a.TO_FRACTION):
            for item in base.task_solutions[q].inputs:
                product_names = {
                    frame.candidate.name for minimum in item.minima for frame in minimum.trace.frames()
                    if frame.candidate.operation is a.MUL
                }
                checks.equal(f"{q.name} uses Standard on {item.argument.syntax}", product_names, {"Standard"})
                checks.equal(f"{q.name} has zero competitor charge on {item.argument.syntax}",
                             {m.price.G for m in item.minima}, {0})
        if q.operation is a.ISOLATE:
            checks.equal("both first-equation routes tie at eight",
                         [(m.trace.attempts[0].candidate.name, m.price.total) for m in base.task_solutions[q].inputs[0].minima],
                         [("Shift", 8), ("Scale", 8)])

    base_roles = classify_roles(observed, backbone, budgets)
    aug_roles = classify_roles(observed, augmented, budgets)
    gatekeepers = {digit, *(s[name] for name in maximal_helpers)}
    checks.equal("arithmetic backbone roles index all skills", base_roles.keys(), vertices)
    checks.equal("arithmetic augmented roles index all skills", aug_roles.keys(), augmented.vertices)
    for skill in vertices:
        omission = vertices - {skill}
        checks.equal(f"single omission of {skill.name} fails terminal faithfulness",
                     any(solve(observed, q, omission).worst > bounds[q] for q in requests), True)
        for label, roles in (("backbone", base_roles), ("augmentation", aug_roles)):
            checks.equal(f"{label} role of {skill.name}", role_flags(roles[skill]), (True, skill in gatekeepers, False))
    for name, compare_delta in (("Half", (0, -2)), ("Benchmark", (F(1, 2), -F(3, 2)))):
        role = aug_roles[s[name]]
        checks.equal(f"augmentation role of {name}", role_flags(role), (False, False, True))
        checks.equal(f"coordinate deltas for {name}", role.coordinate_deltas,
                     {**dict.fromkeys(requests, (0, 0)), compare: compare_delta})

    divergence_checks(checks, observed, backbone, s, budgets.learn_budget)
    arithmetic_negative_checks(checks, observed, s, backbone, augmented, budgets, bounds, base, aug, compare)


def verify_words(checks):
    observed = observe(w.build())
    skills = {skill.name: skill for skill in observed.candidates}
    checks.equal("word candidate count", len(observed.candidates), 5)
    expected_empty = {"Emit": 2, "Backward": 16, "Encode": 16, "Decode": 19, "Stack": 40}
    checks.equal("word candidate names", skills.keys(), expected_empty.keys())
    for name, cost in expected_empty.items():
        checks.equal(f"word empty preparation for {name}", learn(observed, skills[name]), cost)

    emit, stack, backward = (skills[name] for name in ("Emit", "Stack", "Backward"))
    requests = observed.space.specification.requests
    target_costs = {w.REVERSE: F(17, 2), w.ENCODE: 1, w.DECODE: 8}
    budgets = Budgets(36, {q: target_costs[q.operation] for q in requests})
    vertices = frozenset(observed.candidates) - {stack}
    backbone = MasteryDAG(observed, vertices)
    added = MasteryDAG(observed, observed.candidates, {(emit, stack)})
    base = validate_dag(observed, backbone, budgets)
    augmented = validate_dag(observed, added, budgets)
    checks.equal("word backbone admissible", base.budget_feasible, True)
    checks.equal("word backbone edgeless", base.covers, frozenset())
    checks.equal("word backbone foundations", backbone.foundations, vertices)
    checks.equal("word backbone step costs", base.step_costs,
                 {skills[name]: expected_empty[name] for name in expected_empty if name != "Stack"})
    checks.equal("word augmentation admissible", augmented.budget_feasible, True)
    checks.equal("word augmentation sole cover", augmented.covers, {(emit, stack)})
    checks.equal("word Stack predecessor", added.predecessors(stack), {emit})
    checks.equal("word Stack learning cost in the DAG", augmented.step_costs[stack], 36)
    checks.equal("word Stack cover indispensable", augmented.effort_redundant_covers, ())

    decoder = skills["Decode"]
    longer_profile, = (traces for context, traces in observed.replays[decoder].items()
                       if len(context.argument.syntax) == 3)
    trace, = longer_profile
    stats = Accounting.from_trace(trace)
    local_decode = sum(cost for label, cost in stats.local if label == decoder)
    local_emit = sum(cost for label, cost in stats.local if label == emit)
    checks.equal("longer Decode replay accounting", (stats.N, stats.J, local_decode, local_emit, stats.work()),
                 (5, 3, 7, 4, 19))

    roles = classify_roles(observed, backbone, budgets)
    for name, operation in (("Emit", w.DECODE), ("Backward", w.REVERSE), ("Encode", w.ENCODE), ("Decode", w.DECODE)):
        skill = skills[name]
        remaining = vertices - {skill}
        request = next(q for q in requests if q.operation is operation)
        cost = solve(observed, request, remaining).worst
        checks.equal(f"word omission of {name} fails {request.name}",
                     cost > target_costs[operation], True)
        if name == "Emit":
            checks.equal("omitting Emit leaves Decode solvable above its bound", cost < inf, True)
        else:
            checks.equal(f"omitting {name} loses its outer target route", cost, inf)
        checks.equal(f"word backbone role of {name}", role_flags(roles[skill]), (True, False, False))

    for tool, old, new in ((Tool.MENTAL, 40, 36), (Tool.PAPER, 35, 31)):
        checks.equal(f"Stack {tool.value} maximum empty cost", max(prompted(observed, stack, tool=tool)), old)
        checks.equal(f"Stack {tool.value} maximum with Emit",
                     max(prompted(observed, stack, {emit}, tool=tool)), new)
    foundation = validate_dag(observed, MasteryDAG(observed, added.vertices), budgets)
    checks.equal("Stack as foundation rejected", foundation.budget_feasible, False)
    checks.equal("sole Stack foundation failure", failure_summary(foundation), (("Stack", 40, True),))
    checks.equal("Stack foundation leaves terminal faithfulness fixed", foundation.task_solutions, augmented.task_solutions)

    native = learning_space(observed, added.vertices, budgets.learn_budget)
    expected = subsets(vertices) | {state | {stack} for state in subsets(vertices) if emit in state}
    checks.equal("word native states", native.states, expected)
    checks.equal("word ideal family", added.ideals(), expected)
    checks.equal("word state counts", (len(native.states), len(added.ideals())), (24, 24))
    checks.equal("word native intersection closure", native.is_intersection_closed, True)
    checks.equal("word Stack minimal clause", native.minimal_clauses(stack), {frozenset({emit})})
    for skill in vertices:
        checks.equal(f"word foundation clause for {skill.name}", native.minimal_clauses(skill), {frozenset()})
    checks.equal("word canonical compulsory DAG", native.canonical_dag, added)
    for state in expected:
        next_skills = vertices - state
        if emit in state and stack not in state:
            next_skills |= {stack}
        checks.equal(f"word next steps at {state_names(state)}", native.outer_fringe(state), next_skills)
        checks.equal(f"word frontier at {state_names(state)}", added.frontier(state), next_skills)

    for q in requests:
        before, after = base.task_solutions[q], augmented.task_solutions[q]
        if q.operation is w.REVERSE:
            exact_solution(checks, f"word backbone {q.name}", q, before, (4, 8, 8))
            exact_solution(checks, f"word augmentation {q.name}", q, after, (F(9, 2), F(17, 2), F(17, 2)))
            checks.equal(f"{q.name} worst and mean change", (before.coordinates, after.coordinates),
                         ((8, F(20, 3)), (F(17, 2), F(43, 6))))
            for routes, item in zip(observed.target_runs[q], after.inputs):
                checks.equal(f"{q.name} Backward wins on {item.argument.syntax}",
                             {m.trace.attempts[0].candidate for m in item.minima}, {backward})
                checks.equal(f"{q.name} winning fan on {item.argument.syntax}", {m.price.G for m in item.minima}, {F(1, 2)})
                stack_trace, = (trace for trace in routes if trace.attempts[0].candidate == stack)
                checks.equal(f"{q.name} Stack loses on {item.argument.syntax}",
                             price_trace(stack_trace, added.vertices).total > item.cost, True)
        else:
            costs = (1, 1) if q.operation is w.ENCODE else (8, 8)
            exact_solution(checks, f"word backbone {q.name}", q, before, costs)
            exact_solution(checks, f"word augmentation {q.name}", q, after, costs)

    stack_role = classify_roles(observed, added, budgets)[stack]
    checks.equal("word Stack role", role_flags(stack_role), (False, False, True))
    checks.equal("word Stack coordinate deltas", stack_role.coordinate_deltas,
                 {q: (F(1, 2), F(1, 2)) if q.operation is w.REVERSE else (0, 0) for q in requests})


def main():
    checks = Checks()
    checks.equal("M2 effort parameters",
                 DEFAULT_PARAMS, type(DEFAULT_PARAMS)(2, 1, 1, 1, 3, F(1, 2), F(1, 2), 1, 1, 1, F(1, 2)))
    for probe, verify in (("Arithmetic and algebra", verify_arithmetic), ("Word control", verify_words)):
        before = checks.count
        failures_before = len(checks.failures)
        verify(checks)
        total = checks.count - before
        failed = len(checks.failures) - failures_before
        print(f"{probe}: {total - failed}/{total} checks passed.", flush=True)
    if checks.failures:
        for failure in checks.failures:
            print(failure, file=sys.stderr)
        raise SystemExit(f"M2 verification failed with {len(checks.failures)} discrepancies.")
    print("M2 §5 lists 22 arithmetic empty-preparation costs. M1 gives Partial Products = 99.")
    print(f"M2 verification passed ({checks.count} checks).")


if __name__ == "__main__":
    main()
