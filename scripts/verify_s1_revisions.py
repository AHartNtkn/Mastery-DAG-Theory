#!/usr/bin/env python3
"""Adversarial checks for supported covers, pair prices, and full culmination."""

from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Alignment, Apply, Bind, Budgets, Call, DEFAULT_PARAMS, Guard, Match, Miss, ObjectiveWeights,
    Operation, Presentation,
    Primitive, Production, Return, ScopeDictionary, ScopedDAG, ScopedPreparationModel,
    ScopedPreparationRecord, Specification, StructuralExhaustion, UnifiedEffort, construct_optimal_unified_dag,
    observe, synthesize_scopes, unified_learning_space, validate_unified_dag, verify_unified_infeasibility_certificate,
)
from mastery_dag.probes import arithmetic
from reference_grade4 import grade4_full
from verify_m3 import identity_contract, predecessors, request, token_schema
from verify_m4a import BALANCED, affine_profile, equal, scope, scoped, subsets, word_profile


def offer_fixture(fresh, rules):
    """One identity task per full label. Direct fact work sets its fresh price."""
    theory, fmt, source = token_schema()
    contracts = {name: identity_contract(name, fmt) for name in fresh}
    operations = []
    for name, price in fresh.items():
        op = contracts[name]
        action = Primitive(op, "F", lambda x: x)
        body = tuple(Bind(f"work{i}", Apply(action, source)) for i in range(price - 1))
        operations.append(Operation(op, (Production(name, (*body, Return(source))),)))
    observed = observe(Specification(theory, Presentation(tuple(operations)),
                                     tuple(request(op, "a") for op in contracts.values())))
    dictionary = ScopeDictionary(observed)
    labels = {s.name: dictionary.full[s] for s in observed.candidates}
    alignment = Alignment("a", "a", str, str)
    records = tuple(ScopedPreparationRecord(labels[head], {labels[x] for x in tails}, (alignment,), credit)
                    for head, tails, credit in rules)
    params = replace(DEFAULT_PARAMS, f=F(1), lam=F(0))
    return UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, records), params), labels


def audit(effort, dag, budgets, price=None):
    report = validate_unified_dag(effort, dag, budgets)
    equal("winner passes budgets, H, F and Hasse validation", report.admissible, True)
    before = predecessors(dag.vertices, dag.edges)
    covers = {(x, s) for s, prep in before.items() for x in prep if not any(x in before[m] for m in prep)}
    equal("independent Hasse covers", dag.edges, covers)
    equal("independent closure", dag.transitive_closure, {(x, s) for s, prep in before.items() for x in prep})
    for s, prep in before.items():
        expected = effort.learn(s, prep) if price is None else price(s, prep)
        equal("independent step price", report.step_costs[s], expected)
        for x in prep:
            if (x, s) in covers:
                without = effort.learn(s, prep - {x}) if price is None else price(s, prep - {x})
                equal("strict saving on each output cover", without > expected, True)
    projection = dag.vertices & set(effort.dictionary.full.values())
    for q in effort.requests:
        equal("terminal solution equals full projection", report.task_solutions[q], effort.solve(q, projection))
    return before


def verify_diamond():
    required = {"D0": (), "A": ("D0",), "B": ("D0",), "C": ("A", "B")}
    for isolated in (False, True):
        parents = {**required, "Z": ()} if isolated else required
        effort, labels = offer_fixture(
            {s: 1 + len(tails) for s, tails in parents.items()},
            [(s, subset, len(subset)) for s, tails in parents.items() for subset in subsets(tails) if subset],
        )
        needed = {labels[s]: {labels[x] for x in tails} for s, tails in parents.items()}
        expected = {(x, s) for s, tails in needed.items() for x in tails}

        def price(s, prep):
            return 1 + len(needed[s] - set(prep))

        budgets = Budgets(1, 1)
        for w_R in (0, 1):
            result = construct_optimal_unified_dag(effort, budgets, ObjectiveWeights(1, w_R, 1, 1))
            before = audit(effort, result.dag, budgets, price)
            equal("diamond exact shape", (result.dag.edges, result.e, result.r, len(result.dag.ideals()),
                                        result.report.unsupported_covers), (expected, 4, 5, 6 << isolated, ()))
            # Longest path in edges, counted without enumerating linear extensions.
            def longest(s):
                return max((1 + longest(x) for x, y in result.dag.edges if y == s), default=0)
            equal("diamond depth", max(map(longest, result.dag.vertices)), 2)
        a, b, c, d = (labels[s] for s in ("A", "B", "C", "D0"))
        chain = ScopedDAG(effort.dictionary, labels.values(), {(d, a), (a, b), (b, c), (a, c)})
        report = validate_unified_dag(effort, chain, budgets)
        equal("diamond linear extension fails structural validation",
              (report.budget_feasible, report.admissible, report.transitively_redundant_edges),
              (True, False, {(a, c)}))
        equal("unsupported cover in linear extension", tuple(row.edge for row in report.unsupported_covers), ((a, b),))


def verify_substitutes_and_reciprocity():
    effort, labels = offer_fixture({"A": 1, "B": 1, "C": 2},
                                   (("C", ("A",), 1), ("C", ("B",), 1)))
    a, b, c = (labels[s] for s in ("A", "B", "C"))
    budgets = Budgets(1, 1)
    fork = ScopedDAG(effort.dictionary, labels.values(), {(a, c), (b, c)})
    report = validate_unified_dag(effort, fork, budgets)
    equal("each substitute helps alone", (effort.learn(c), effort.learn(c, {a}), effort.learn(c, {b})), (2, 1, 1))
    equal("both substitute covers have zero marginal together",
          (report.budget_feasible, report.admissible, {row.edge for row in report.unsupported_covers}),
          (True, False, {(a, c), (b, c)}))
    result = construct_optimal_unified_dag(effort, budgets, ObjectiveWeights(1, 0, 0, 0))
    audit(effort, result.dag, budgets)
    equal("zero pair price still selects a single supported substitute", result.dag.edges, {(a, c)})

    effort, _ = offer_fixture({"A": 2, "B": 2}, (("A", ("B",), 1), ("B", ("A",), 1)))
    result = construct_optimal_unified_dag(effort, budgets, BALANCED)
    equal("reciprocal offers leave no affordable first step", result.feasible, False)
    equal("reciprocal deadlock certificate",
          verify_unified_infeasibility_certificate(effort, budgets, result.certificate), True)
    equal("reciprocal certificate rejected when the step budget changes",
          verify_unified_infeasibility_certificate(effort, Budgets(2, 1), result.certificate), False)


def verify_pair_tradeoff():
    ancestry = tuple(f"ancestor {i:02}" for i in range(20))
    for shared in (False, True):
        fresh = {**dict.fromkeys(ancestry, 1), "U": 5, "V": 5 if shared else 4}
        rules = [("U", ancestry, 1)]
        if shared:
            rules.extend((("V", ancestry, 1), ("V", (*ancestry, "U"), 3)))
        else:
            rules.append(("V", ("U",), 2))
        effort, labels = offer_fixture(fresh, rules)
        u, v = labels["U"], labels["V"]
        ancestors = {labels[x] for x in ancestry}
        fixed = {(x, u) for x in ancestors}
        direct = {(x, v) for x in ancestors} if shared else set()
        budgets = Budgets(4, 1)
        without = ScopedDAG(effort.dictionary, labels.values(), fixed | direct)
        with_help = ScopedDAG(effort.dictionary, labels.values(), fixed | {(u, v)})
        before = audit(effort, without, budgets)
        after = audit(effort, with_help, budgets)
        equal("optional tradeoff in actual ancestor pairs and head price",
              (len(with_help.transitive_closure) - len(without.transitive_closure),
               effort.learn(v, before[v]) - effort.learn(v, after[v])), (1 if shared else 21, 2))
        result = construct_optimal_unified_dag(effort, budgets, BALANCED)
        audit(effort, result.dag, budgets)
        equal("unit pair and learning prices buy only the shared-ancestry saving",
              result.dag, with_help if shared else without)


def verify_word_and_affine():
    observed, q = affine_profile()
    schema, = observed.candidates
    effort = UnifiedEffort(scoped(observed, scope(observed, schema, "short", lambda z: z.argument.syntax[1] <= 1)).dictionary)
    short, full = effort.candidates
    loose = Budgets(31, 4)
    report = validate_unified_dag(effort, ScopedDAG(effort.dictionary, (short, full)), loose)
    equal("parallel stage passes budgets but fails F",
          (report.budget_feasible, report.admissible, report.non_preceding_stages),
          (True, False, ((short, full),)))
    winner = construct_optimal_unified_dag(effort, Budgets(11, 4), BALANCED)
    audit(effort, winner.dag, Budgets(11, 4))
    equal("Affine intermediate mastery changes entry prices",
          effort.certification_costs(full, {short}) != effort.certification_costs(full), True)
    equal("Affine intermediate open query still lacks the full route", effort.solve(q, {short}).worst > 4, True)

    observed, encode, decode = word_profile()
    enc, dec, _ = observed.candidates
    extra = scope(observed, enc, "short Encode", lambda z: len(set(z.argument.syntax)) == 1)
    narrow_decode = scope(observed, dec, "short Decode", lambda z: len(z.argument.syntax) == 2)
    effort = UnifiedEffort(scoped(observed, extra, narrow_decode).dictionary)
    full_dec = effort.dictionary.full[dec]
    budgets = Budgets(28, {encode: 1, decode: 8})
    winner = construct_optimal_unified_dag(effort, budgets, BALANCED)
    audit(effort, winner.dag, budgets)
    forced = ScopedDAG(effort.dictionary, winner.dag.vertices | {narrow_decode},
                       winner.dag.edges | {(narrow_decode, full_dec)})
    report = validate_unified_dag(effort, forced, budgets)
    equal("two-run Decode stage supports the cover", report.admissible, True)
    predecessors = forced.predecessors(full_dec)
    equal("two-run Decode actual cover marginal",
          effort.learn(full_dec, predecessors - {narrow_decode}) - report.step_costs[full_dec], F(21, 4))
    equal("short Encode can execute before culmination",
          effort.solve(encode, {extra}).inputs[0].cost, 1)


def verify_grade4_scopes():
    observed = observe(grade4_full.build())
    dictionary, provenance = synthesize_scopes(observed)
    effort = UnifiedEffort(dictionary)
    full = set(dictionary.full.values())
    budgets = Budgets(10000, 10000)
    product = next(s for s in observed.candidates if s.name == "Use column multiplication")
    angle = next(s for s in observed.candidates if s.operation == grade4_full.ANGLE_CLASS)
    row = next(s for s in observed.candidates if s.operation == arithmetic.ROW)
    product_pair = {s for s in dictionary.by_schema[product] if len(s.contexts) in (6, 8)}
    equal("product fragments cover the full observed domain", set().union(*(s.contexts for s in product_pair)),
          dictionary.full[product].contexts)
    angle_pair = {
        next(s for s in dictionary.by_schema[angle] if s.contexts == frozenset(
            z for z in observed.contexts(angle) if (int(z.argument.syntax) <= 0) == zero))
        for zero in (False, True)
    }
    row_stage, = (s for s in dictionary.by_schema[row] if len(s.contexts) == 135)
    for schema, replacement in ((product, product_pair), (angle, angle_pair), (row, {row_stage})):
        dag = ScopedDAG(dictionary, (full - {dictionary.full[schema]}) | replacement)
        report = validate_unified_dag(effort, dag, budgets)
        equal("Grade 4 fragments fail F despite passing the terminal query",
              (report.budget_feasible, report.admissible, set(report.missing_culminations)),
              (True, False, {(s, dictionary.full[schema]) for s in replacement}))

    shortcut = next(s for s in full if s.schema.name == "Shift for a power of ten")
    q = next(q for q in effort.requests if q.operation == grade4_full.PRODUCT)
    # Every request has its full repertoire here, and the shortcut also works by itself on its guard.
    minima = effort.solve(q, {shortcut}).inputs
    equal("guarded shortcut serves exactly its three observed product inputs",
          sum(entry.cost <= 10000 for entry in minima), 3)
    equal("the guarded method has its own literal full certificate",
          (shortcut.schema.production.guard is not None, len(shortcut.contexts)), (True, 3))


    excluded = next(s for s in full if s.schema.name == "Accumulate place-valued partial quotients")
    quotient = next(s for s in full if s.schema.name == "Find a quotient digit")
    bring_down = next(s for s in full if s.schema.name == "Bring down digits in long division")

    def work_cut(head, cut):
        return next(s for s in dictionary.by_schema[head.schema]
                    if any(p.column is not None and p.column.kind == "work" and p.cut == cut
                           for p in provenance[s]))

    practice = work_cut(quotient, 64)
    bringing = work_cut(bring_down, 128)

    def witness(vertices):
        before, covers = {}, set()
        for s in sorted(vertices, key=lambda x: (x.rho, dictionary.index[x])):
            allowed = effort.selected(effort.order_support[dictionary.index[s]]) & vertices
            ancestors = set(allowed).union(*(before[u] for u in allowed))
            price = effort.learn(s, ancestors)
            while True:
                maximal = ancestors.difference(*(before[u] for u in ancestors))
                obsolete = next((u for u in sorted(maximal, key=dictionary.index.__getitem__)
                                 if effort.learn(s, ancestors - {u}) == price), None)
                if obsolete is None:
                    break
                ancestors.remove(obsolete)
            before[s] = ancestors
            covers.update((u, s) for u in maximal)
        return ScopedDAG(dictionary, vertices, covers)

    full_only = full - {excluded}
    dag = witness(full_only)
    before = audit(effort, dag, Budgets(110, 10000))
    report = validate_unified_dag(effort, dag, Budgets(110, 10000))
    equal("Grade 4 full-only witness",
          (len(dag.vertices), len(dag.edges), len(dag.transitive_closure), report.total_learn_effort),
          (89, 111, 376, F(4249, 2)))

    add = next(s for s in full if s.schema.operation is arithmetic.ADD)
    zero = next(s for s in dictionary.by_schema[add.schema] if len(s.contexts) == 115)
    rejected = ScopedDAG(dictionary, dag.vertices | {zero},
                         dag.edges | {(lower, zero) for lower in before[add]} | {(zero, add)})
    report = validate_unified_dag(effort, rejected, Budgets(110, 10000))
    equal("zero outgoing carry stage fails H at its full head",
          (report.budget_feasible, report.admissible, (zero, add) in {d.edge for d in report.unsupported_covers}),
          (True, False, True))

    for stage, stage_price in ((work_cut(quotient, 32), 20), (practice, 38)):
        dag = witness(full_only | {stage, bringing})
        budgets = Budgets(95, 10000)
        before = audit(effort, dag, budgets)
        report = validate_unified_dag(effort, dag, budgets)
        for narrow, head, narrow_price, price, bare in (
            (stage, quotient, stage_price, 95, 110),
            (bringing, bring_down, 46, F(379, 4), 97),
        ):
            equal("Grade 4 progression has a budget-necessary cover",
                  ((narrow, head) in dag.edges, report.step_costs[narrow], report.step_costs[head],
                   effort.learn(head, before[head] - {narrow})),
                  (True, narrow_price, price, bare))


def verify_easy_entry_and_structural_certificate():
    theory, fmt, source = token_schema()
    helper = identity_contract("helper", fmt)
    consumer = identity_contract("consumer", fmt)
    hard = Guard("hard entry", lambda x: x == "b")
    easy = Guard("easy entry", lambda x: x == "a")
    helper_fact = Primitive(helper, "F", lambda x: x)
    consumer_fact = Primitive(consumer, "F", lambda x: x)
    work = tuple(Bind(f"hard{i}", Apply(helper_fact, source)) for i in range(8))
    helper_request = request(helper, "b")
    consumer_request = request(consumer, "a")

    def observe_fixture(helper_body, consumer_body):
        return observe(Specification(theory, Presentation((
            Operation(helper, (Production("general helper", helper_body),
                               Production("guarded hard shortcut", (Match(hard, source, (Return(source),),
                                                                         (Miss(),)),), guard=hard))),
            Operation(consumer, (Production("use the easy entry", consumer_body, guard=easy),)),
        )), (helper_request, consumer_request)))

    observed = observe_fixture(
        (Match(hard, source, (*work, Return(source)), (Return(Apply(helper_fact, source)),)),),
        (Match(easy, source, (Return(Call(helper, source)),), (Miss(),)),),
    )
    h = next(s for s in observed.candidates if s.name == "general helper")
    shortcut = next(s for s in observed.candidates if s.name == "guarded hard shortcut")
    consumer_schema = next(s for s in observed.candidates if s.operation == consumer)
    stage = scope(observed, h, "easy helper entry", lambda z: z.argument.syntax == "a")
    dictionary = scoped(observed, stage).dictionary
    params = replace(DEFAULT_PARAMS, f=F(1), lam=F(0), s=F(0))
    effort = UnifiedEffort(dictionary, params=params)
    full, b, target = (dictionary.full[s] for s in (h, shortcut, consumer_schema))
    easy_execution = effort.solve(consumer_request, {stage, target}).worst
    equal("easy nested route benefits from the partial helper",
          easy_execution < effort.solve(consumer_request, {target}).worst, True)
    step = effort.learn(target, {stage})
    budgets = Budgets(step, {helper_request: 1, consumer_request: easy_execution})
    dag = ScopedDAG(dictionary, {stage, b, target}, {(stage, target)})
    report = validate_unified_dag(effort, dag, budgets)
    equal("easy used entry passes budgets but cannot stand in for the unreachable full helper",
          (report.budget_feasible, report.admissible, report.missing_culminations),
          (True, False, ((stage, full),)))
    equal("full helper fails even with every other label",
          effort.learn(full, set(dictionary.skills) - {full}) > step, True)
    failed = construct_optimal_unified_dag(effort, budgets, BALANCED)
    equal("unreachable full helper leaves no supported design", failed.feasible, False)
    equal("unreachable full helper certificate replays",
          verify_unified_infeasibility_certificate(effort, budgets, failed.certificate), True)

    # A one-entry offer is the only way to meet the consumer's step budget.
    # The stage and its full helper are each affordable, but there is no help path to full.
    observed = observe_fixture(
        (Return(source),),
        (Match(easy, source, (Return(Apply(consumer_fact, source)),), (Miss(),)),),
    )
    # The helper needs both entries to have a proper scope. Observe the easy entry as well.
    observed = observe(replace(observed.space.specification,
                               requests=(request(helper, "a", "b"), consumer_request)))
    h = next(s for s in observed.candidates if s.name == "general helper")
    stage = scope(observed, h, "easy entry", lambda z: z.argument.syntax == "a")
    dictionary = scoped(observed, stage).dictionary
    target = next(s for s in dictionary.skills if s.schema.operation == consumer)
    record = ScopedPreparationRecord(target, {stage}, (Alignment("a", "a", str, str),), 1)
    effort = UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, (record,)), params)
    budgets = Budgets(1, 1)
    selected = {stage, dictionary.full[h], target}
    equal("a native history learns every required label",
          selected in unified_learning_space(effort, selected, 1).states, True)
    failed = construct_optimal_unified_dag(effort, budgets, BALANCED)
    equal("native reachability does not certify a culmination path", failed.feasible, False)
    queue = [failed.certificate.root]
    structural_leaves = []
    while queue:
        node = queue.pop()
        if isinstance(node.reason, StructuralExhaustion):
            structural_leaves.append(node)
        elif hasattr(node.reason, "present"):
            queue.extend((node.reason.absent, node.reason.present))
    equal("certificate includes fixed-repertoire structural exhaustion", bool(structural_leaves), True)
    equal("structural exhaustion certificate replays",
          verify_unified_infeasibility_certificate(effort, budgets, failed.certificate), True)
    equal("structural exhaustion certificate rejects a reachable relaxed design",
          verify_unified_infeasibility_certificate(effort, Budgets(2, 1), failed.certificate), False)


def verify_scale_fixture():
    from verify_solver_mip import curriculum

    def policy(effort):
        bounds = {q: (12, 20, 28)[i % 3] for i, q in enumerate(effort.requests)}
        alphas = {q: (F(1), F(3, 2), F(5, 4))[i % 3] for i, q in enumerate(effort.requests)}
        return Budgets(32, bounds), ObjectiveWeights(4, 3, 1, 3, alphas)

    unit = curriculum(1)
    limits, weights = policy(unit)
    result = construct_optimal_unified_dag(unit, limits, weights)
    audit(unit, result.dag, limits)
    equal("exact single-unit optimum", (result.key[-2], result.key[-1]),
          ((0, 2, 5, 6, 7, 8, 9), ((0, 2), (0, 5), (0, 7), (7, 8))))
    joined = curriculum(16)
    limits, weights = policy(joined)
    local_ids, local_covers = result.key[-2:]
    dag = ScopedDAG(joined.dictionary, (joined.candidates[10 * i + j] for i in range(16) for j in local_ids),
                    ((joined.candidates[10 * i + x], joined.candidates[10 * i + y])
                     for i in range(16) for x, y in local_covers))
    audit(joined, dag, limits)
    report = validate_unified_dag(joined, dag, limits)
    n, e, r = len(dag.vertices), len(dag.edges), len(dag.transitive_closure)
    L = report.total_learn_effort
    D = sum((weights.task_weights[q] * row.mean for q, row in report.task_solutions.items()), F())
    J = 4 * n + 3 * r + L + 3 * D
    equal("exact disjoint union over sixteen units", (n, e, r, L, D, J),
          (112, 64, 80, 1648, F(1486, 3), 3822))

    effort = curriculum(1, topics=2, include_shortcut=False)
    effort = UnifiedEffort(ScopeDictionary(effort.observed), params=effort.params)
    helper, first, second = effort.candidates
    bounds = dict(zip(effort.requests, (11, 19)))
    large = 1 << 54
    for t, weights, score, edges in (
        (47, ObjectiveWeights(1, 17, 1, 0), 80, set()),
        (47, ObjectiveWeights(large, 17, 1, 0), 3 * large + 77, set()),
        (31, ObjectiveWeights(10, 2, 1, 0), 87, {(helper, first), (helper, second)}),
    ):
        budgets = Budgets(t, bounds)
        result = construct_optimal_unified_dag(effort, budgets, weights)
        audit(effort, result.dag, budgets)
        equal("exact shared-helper score and fork", (result.objective, result.dag.edges), (score, edges))


def main():
    verify_diamond()
    verify_substitutes_and_reciprocity()
    verify_pair_tradeoff()
    verify_word_and_affine()
    verify_grade4_scopes()
    verify_easy_entry_and_structural_certificate()
    verify_scale_fixture()
    print("S1 structural regressions passed.")


if __name__ == "__main__":
    main()
