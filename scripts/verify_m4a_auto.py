#!/usr/bin/env python3
"""Verify the six automatic scope discovery probes in M4a-auto §4."""

from dataclasses import replace
from fractions import Fraction as F
from functools import cache
import sys

sys.dont_write_bytecode = True

from verify_m4a import (
    BALANCED, COMPRESSION, action_occurrences, affine_profile, check_winner, equal, exhaustive, infeasible,
    metrics, per_entry, strict_orders, subsets, unique_replays, word_profile,
)
from mastery_dag import (
    Access, Acquire, Address, Alignment, Apply, Bind, Budgets, Call, Choose, Context, Contract,
    DEFAULT_PARAMS, For, Format, Guard, Literal, Match, Miss, ObjectiveWeights, Operation,
    Presentation, Primitive, Production, Ref, Request, Return, ScopeDictionary, ScopedDAG, ScopedEffort,
    ScopedPreparationModel, ScopedPreparationRecord, ScopedSkill, Specification, SpecificationError,
    Set, Storage, Theory, Tool, ToolIs, UnifiedEffort, While, construct_optimal_unified_dag, observe, product,
    root_transfer_keys, scope_columns, scoped_learning_space, synthesize_scopes,
    unified_learning_space, validate_scoped_dag, validate_unified_dag, verify_unified_infeasibility_certificate,
)
from mastery_dag.probes import arithmetic, words
from mastery_dag.progressive import _scope_rows


def discover(observed, params=DEFAULT_PARAMS):
    dictionary, provenance = synthesize_scopes(observed, params)
    equal("dictionary schema order", tuple(dictionary.by_schema), observed.candidates)
    equal("provenance label order", tuple(provenance), dictionary.skills)
    equal("M5 indices", tuple(dictionary.index.values()), tuple(range(len(dictionary.skills))))
    manual = ScopeDictionary(observed, dictionary.by_schema)
    equal("synthesized labels follow M5 order", dictionary.skills, manual.skills)
    for skill, predicates in provenance.items():
        equal("full iff applicability", predicates[0].column is None,
              skill == dictionary.full[skill.schema])
        equal("display uses first predicate", skill.name,
              f"{skill.schema.name}: {predicates[0].description}")
    return ScopedEffort(dictionary, params), provenance


def entry_indices(dictionary, schema):
    contexts = dictionary.observed.contexts(schema)
    return tuple(
        tuple(i for i, z in enumerate(contexts, 1) if z in skill.contexts)
        for skill in dictionary.by_schema[schema]
    )


def new_context(operation, syntax, tool=Tool.MENTAL):
    value = operation.input.represent(syntax)
    return Context(value, tool, value)


def fails_with(label, action, error_type, message):
    try:
        action()
    except error_type as error:
        equal(label, message in str(error), True)
    else:
        raise AssertionError(f"{label}: expected {error_type.__name__}")


def winner(effort, budgets, vertices, edges, expected, weights=BALANCED):
    result = check_winner(effort, budgets, weights, vertices, edges, expected)
    unified = UnifiedEffort(effort.dictionary, params=effort.params)
    m5 = construct_optimal_unified_dag(unified, budgets, weights)
    equal("M5 empty-offer optimum", (m5.feasible, m5.key, m5.bits, m5.dag),
          (True, result.key, result.bits, result.dag))
    report = validate_unified_dag(unified, m5.dag, budgets)
    equal("M5 winner validates", (report.admissible, report), (True, m5.report))
    return result, unified


def verify_affine():
    observed, request = affine_profile()
    effort, provenance = discover(observed)
    dictionary = effort.dictionary
    schema, = observed.candidates
    short, full = dictionary.skills
    equal("Affine extensions", entry_indices(dictionary, schema), ((1, 2, 3, 4, 5), tuple(range(1, 7))))
    equal("Affine ordered provenance", tuple((p.column.kind, p.cut) for p in provenance[short]),
          (("trips", F(1)), ("trips", F(2)), ("trips", F(4)), ("work", F(16))))
    equal("Affine fresh", per_entry(effort, schema), (10,) * 5 + (31,))
    equal("Affine expansion", tuple(effort.certification_costs(full, {short}).values()), (4,) * 5 + (F(43, 4),))
    long = tuple(unique_replays(observed, schema))[-1]
    equal("Affine long fresh and practiced work/peak", (effort.work(long), effort.work(long, {short})),
          ((31, 2), (F(43, 4), F(5, 4))))

    for threshold, passes in ((11, 1), (12, 1), (31, 2)):
        budgets = Budgets(threshold, 4)
        result, _ = winner(effort, budgets, (short, full), {(short, full)}, (2, 1, 1, F(83, 4), 4, F(111, 4)))
        equal("Affine independent oracle", exhaustive(effort, budgets), (6, passes, result.key))
    budgets = Budgets(10, 4)
    infeasible(effort, budgets)
    equal("Affine independent infeasibility", exhaustive(effort, budgets), (6, 0, None))
    unified = UnifiedEffort(dictionary)
    result = construct_optimal_unified_dag(unified, budgets, BALANCED)
    equal("Affine M5 infeasibility", (result.feasible, result.key), (False, None))
    equal("Affine M5 certificate replay",
          verify_unified_infeasibility_certificate(unified, budgets, result.certificate), True)

    tight = Budgets(12, 4)
    result, _ = winner(effort, tight, (short, full), {(short, full)}, (2, 1, 1, F(83, 4), 4, 210), COMPRESSION)
    equal("Affine tight compression oracle", exhaustive(effort, tight, COMPRESSION), (6, 1, result.key))
    budgets = Budgets(31, 4)
    result, _ = winner(effort, budgets, (full,), (), (1, 0, 0, 31, 4, 100), COMPRESSION)
    equal("Affine compression oracle", exhaustive(effort, budgets, COMPRESSION), (6, 2, result.key))
    print("Affine auto: 0/1/1/2 of 6 at t=10/11/12/31. Balanced 111/4. Compression 210/100.")


def verify_add():
    request = arithmetic.request(arithmetic.ADD, ("12", "26"), ("47", "86"), ("312", "126"))
    observed = observe(replace(arithmetic.build(), requests=(request,)))
    effort, provenance = discover(observed)
    dictionary = effort.dictionary
    digit, add = observed.candidates
    (g,), (first, width, zero, full) = dictionary.by_schema.values()
    equal("AddDigit full only", g, dictionary.full[digit])
    equal("Add ordered extensions", entry_indices(dictionary, add), ((1,), (1, 2), (1, 3), (1, 2, 3)))
    columns = scope_columns(add)
    equal("Add ordered columns", tuple((c.kind, c.field_index) for c in columns),
          (("trips", None), ("trips", None), ("returns", None),
           ("nonzero", 0), ("nonzero", 1), ("peak", None), ("work", None), ("variety", None)))
    equal("Add column values", tuple(_scope_rows(observed, add, columns, DEFAULT_PARAMS)),
          ((2, 1, 2, 2, 0, 1, F(13), 2), (2, 1, 2, 2, 2, 2, F(16), 2), (3, 2, 3, 3, 0, 2, F(21), 2)))
    for skill, column, cut in ((first, columns[5], 1), (width, columns[0], 2), (zero, columns[4], 0)):
        prediction = provenance[skill][0]
        equal("Add display predicate", (prediction.column, prediction.cut), (column, F(cut)))
    equal("Add outgoing cuts coalesce", tuple(p.cut for p in provenance[zero]), (0, 1))
    predicate = provenance[zero][0]
    equal("Add frozen zero carries on final carry and no carry",
          tuple(predicate.matches(new_context(add.operation, args)) for args in (("50", "50"), ("20", "30"))),
          (False, True))
    long = tuple(unique_replays(observed, add))[-1]
    equal("Add width matches all three measured columns",
          sum(key in effort.transfer_keys[width] for key in action_occurrences(long)), 3)
    equal("Add prompted entries", tuple(
        tuple(effort.certification_costs(full, preparation).values())
        for preparation in ({g}, {g, width}, {g, zero})
    ), ((9, 12, 15), (7, 10, F(51, 4)), (7, 12, 12)))
    open_run = effort.solve(request, {g, full})
    equal("Add open inputs", tuple(row.cost for row in open_run.inputs), (7, 10, 12))
    equal("Add open coordinates", open_run.coordinates, (12, F(29, 3)))
    print("Add: width {1,2}, zero outgoing carries {1,3}, peak {1}. AddDigit full only.")
    print("Add: prompted 9/12/15, 7/10/51/4, 7/12/12. Open (12, 29/3).")


def verify_word():
    observed, encode, decode = word_profile()
    effort, provenance = discover(observed)
    dictionary = effort.dictionary
    enc, dec, em = observed.candidates
    (short, full), (two_runs, decoded), (emit,) = dictionary.by_schema.values()
    equal("Encode ordered extensions", entry_indices(dictionary, enc), ((1, 2), (1, 2, 3)))
    equal("Encode short words", tuple(z.argument.syntax for z in observed.contexts(enc) if z in short.contexts),
          ("aa", "bb"))
    equal("Decode ordered extensions", entry_indices(dictionary, dec), ((1,), (1, 2)))
    equal("Emit full only", emit, dictionary.full[em])
    trips, _, _, _, true_tests, _, _, _ = provenance[short]
    equal("Encode generating descriptions in order", tuple(
        (p.column.kind, p.column.outcome, p.cut) for p in provenance[short]
    ), (("trips", None, 2), ("trips", None, 4), ("test", False, 1), ("test", False, 2),
        ("test", True, 1), ("test", True, 2), ("work", None, 16), ("variety", None, 8)))
    equal("Encode new-run operation", true_tests.column.operation, "new run")
    equal("Encode distinct predictions for coalesced extensions",
          tuple(tuple(p.matches(new_context(words.ENCODE, s)) for p in (trips, true_tests))
                for s in ("ab", "aaaa")), ((True, False), (False, True)))
    prediction = provenance[two_runs][0]
    equal("Decode outer-loop prediction", (prediction.column.kind, prediction.column.site, prediction.cut),
          ("trips", ("body", 0), F(2)))
    equal("Decode three-run cost with or without two-run scope", tuple(
        tuple(effort.certification_costs(decoded, background).values())[-1]
        for background in ((), (two_runs,), (emit,), (emit, two_runs))
    ), (19, F(55, 4), 15, F(39, 4)))
    equal("Encode expansion", tuple(effort.certification_costs(full, {short}).values()), (1, 1, F(67, 4)))
    long_decode = tuple(unique_replays(observed, dec))[-1]
    equal("Two-run Decode practices all seven measured occurrences",
          tuple(key.kind for key in action_occurrences(long_decode) if key in effort.transfer_keys[two_runs]),
          ("I",) * 7)
    equal("Decode strict marginal with Emit", effort.learn(decoded, {emit}) -
          effort.learn(decoded, {emit, two_runs}), F(21, 4))
    for threshold, passes in ((15, 0), (17, 2), (28, 10)):
        budgets = Budgets(threshold, {encode: 1, decode: 8})
        if passes:
            tight = threshold == 17
            result, unified = winner(
                effort, budgets, (short, full, decoded, emit) if tight else (full, decoded, emit),
                {(short, full), (emit, decoded)} if tight else {(emit, decoded)},
                (4, 2, 2, F(175, 4), 9, F(235, 4)) if tight else (3, 1, 1, 45, 9, 58),
            )
            native = scoped_learning_space(effort, result.dag.vertices, threshold)
            expected = result.dag.ideals() if tight else frozenset(subsets(result.dag.vertices))
            equal("Word exact native states", native.states, expected)
            equal("Word M5 native state agreement",
                  unified_learning_space(unified, result.dag.vertices, threshold).states, native.states)
        else:
            result = infeasible(effort, budgets)
        equal("Word independent oracle", exhaustive(effort, budgets), (5552, passes, result.key))

    # M5 accepts literal synthesized labels with validated alignments.
    alignment = Alignment("aa", "aa", str, str)
    offer = ScopedPreparationRecord(full, {short}, (alignment,), 1)
    model = ScopedPreparationModel(dictionary, (offer,))
    equal("Word valid offer", model.credit(full, {short}), 1)
    prepared = UnifiedEffort(dictionary, model)
    equal("Word valid offer affects certification", prepared.learn(full, {short}), F(63, 4))
    equal("Word offer leaves open execution", prepared.solve(encode, {full}), effort.solve(encode, {full}))
    unknown = ScopedSkill(enc, {observed.contexts(enc)[0]})
    bad_offer = ScopedPreparationRecord(full, {unknown}, (alignment,), 1)
    fails_with("Word unknown offer label", lambda: ScopedPreparationModel(dictionary, (bad_offer,)),
               ValueError, "belong to the joint scope dictionary")
    fails_with("Word unpaired invariant",
               lambda: ScopedPreparationRecord(full, {short}, (replace(alignment, destination="bb"),), 1),
               ValueError, "disagree on the invariant")
    print("Word auto: 0/2/10 of 5552 at t=15/17/28. Balanced 235/4 and 58. Unit offer 63/4.")


def identity_contract(name):
    tokens = Format("positive integer token", lambda value: type(value) is int and value > 0)
    return Contract(name, tokens, tokens, lambda source, answer: source == answer)


def identity_observations(contract, productions, inputs, lower=()):
    request = Request(contract.name, contract, tuple(map(contract.input.represent, inputs)))
    presentation = Presentation((Operation(contract, productions), *lower))
    return observe(Specification(Theory(), presentation, (request,))), request


def theorem_two():
    operation = identity_contract("Token identity")
    token = operation.input
    child = Contract("Child token identity", token, token, operation.relation)
    fact = Primitive(child, "F", lambda x: x)
    source = Ref("input")
    guarded = []
    for i in (1, 2):
        guard = Guard(f"token {i}", lambda x, i=i: x == i)
        guarded.append(Production(f"g{i}", (
            Match(guard, source, (Return(Apply(fact, source)),), (Miss(),)),
        ), guard=guard))
    slot = Address(Storage("shared input", token))
    h = Production("h", (Return(Call(child, source)),))
    d = Production("d", (Acquire(slot, source), Return(Access(slot, "take"))))
    presentation = Presentation((Operation(operation, (h, d)), Operation(child, tuple(guarded))))
    requests = tuple(Request(f"token {i}", operation, (token.represent(i),)) for i in (1, 2))
    return observe(Specification(Theory(), presentation, requests)), requests


@cache
def numbered_orders(size):
    """Reuse the independent strict-order oracle across reindexings of a given size."""
    return tuple(
        (len(relation), tuple(preparations.values()), tuple(covers))
        for relation, preparations, covers in strict_orders(tuple(range(size)))
    )


def ambient_key(key, dictionary, ambient):
    J, n, r, L, D, e, ids, covers = key
    index = tuple(ambient.index[s] for s in dictionary.skills)
    return (J, n, r, L, D, e, tuple(index[i] for i in ids),
            tuple((index[x], index[y]) for x, y in covers))


def bounded_oracle(effort, budgets, weights, ambient, max_size=5):
    """Scan all repertoires and strict orders up to the supplied size bound."""
    dictionary = effort.dictionary
    bounds = budgets.bounds_for(dictionary.observed)
    alpha = weights.weights_for(dictionary.observed)
    learn = cache(effort.learn)
    total, best = 0, None
    for subset in subsets(dictionary.skills):
        if len(subset) > max_size:
            continue
        vertices = tuple(s for s in dictionary.skills if s in subset)
        ids = tuple(ambient.index[s] for s in vertices)
        solutions = {q: effort.solve(q, subset) for q in bounds}
        target_passes = all(row.worst <= bounds[q] for q, row in solutions.items())
        if target_passes:
            D = sum((alpha[q] * row.mean for q, row in solutions.items()), F())
        for r, predecessors, covers in numbered_orders(len(vertices)):
            total += 1
            if not target_passes:
                continue
            prices = tuple(
                learn(skill, frozenset(vertices[i] for i in prep))
                for skill, prep in zip(vertices, predecessors)
            )
            if any(price > budgets.learn_budget for price in prices):
                continue
            if any(
                s != dictionary.full[s.schema] and (
                    dictionary.full[s.schema] not in subset
                    or i not in predecessors[vertices.index(dictionary.full[s.schema])]
                ) for i, s in enumerate(vertices)
            ) or any(
                learn(vertices[y], frozenset(vertices[i] for i in predecessors[y] if i != x)) <= prices[y]
                for x, y in covers
            ):
                continue
            n, e, L = len(vertices), len(covers), sum(prices, F())
            J = weights.w_V * n + weights.w_R * r + weights.w_L * L + weights.w_D * D
            edges = tuple(sorted((ids[x], ids[y]) for x, y in covers))
            key = J, n, r, L, D, e, ids, edges
            best = key if best is None else min(best, key)
    return total, best


def verify_unrestricted():
    observed, requests = theorem_two()
    params = replace(DEFAULT_PARAMS, w=F(2), lam=F(0))
    weights = ObjectiveWeights(1, 1, 0, 0)
    automatic, provenance = discover(observed, params)
    h, d, g1, g2 = observed.candidates
    equal("Oracle schema order", tuple(s.name for s in observed.candidates), ("h", "d", "g1", "g2"))
    ah, ad, child1, child2 = automatic.dictionary.skills
    equal("Oracle automatic full-only levels", (ah, ad, child1, child2),
          tuple(automatic.dictionary.full.values()))
    equal("Oracle full predicate with no successful replay",
          provenance[ah][0].matches(new_context(h.operation, 3)), False)
    equal("Oracle full predicate beyond the observed profile",
          provenance[ad][0].matches(new_context(d.operation, 3)), True)
    fails_with("Oracle full predicate propagates contract errors",
               lambda: provenance[ah][0].matches(new_context(h.operation, 0)),
               SpecificationError, "outside its contract")
    ambient = ScopeDictionary(observed, {
        schema: (scope for scope in subsets(observed.contexts(schema)) if scope)
        for schema in observed.candidates
    })
    h1, h2, full_h = ambient.by_schema[h]
    d1, d2, full_d = ambient.by_schema[d]
    unrestricted = ScopedEffort(ambient, params)
    equal("Oracle h and d have empty focal keys", tuple(
        unrestricted.transfer_keys[s] for s in (h1, h2, full_h, d1, d2, full_d)
    ), (frozenset(),) * 6)
    lower_backgrounds = tuple(subsets((child1, child2)))

    def price_vectors(schema):
        full = ambient.full[schema]
        return tuple(
            tuple(unrestricted.work(trace, background | credit)[0]
                  for credit in ({full}, set()) for background in lower_backgrounds)
            for trace in unique_replays(observed, schema)
        )

    vectors = {h: price_vectors(h), d: price_vectors(d)}
    equal("Oracle h vectors", vectors[h], ((4, 2, 4, 2) * 2, (4, 4, 2, 2) * 2))
    equal("Oracle equal d vectors", vectors[d], ((3,) * 8,) * 2)

    def below(left, right):
        return all(a <= b for a, b in zip(left, right))

    left, right = vectors[h]
    equal("Oracle h incomparable", (below(left, right), below(right, left)), (False, False))
    downsets = {}
    for schema, levels in ambient.by_schema.items():
        contexts = observed.contexts(schema)
        downsets[schema] = tuple(
            s for s in levels if schema not in vectors or all(
                y in s.contexts or z not in s.contexts or not below(v_y, v_z)
                for y, v_y in zip(contexts, vectors[schema]) for z, v_z in zip(contexts, vectors[schema])
            )
        )
    equal("Oracle d downsets", downsets[d], (full_d,))
    equal("Oracle h downsets", downsets[h], (h1, h2, full_h))
    reduced = ScopedEffort(ScopeDictionary(observed, downsets), params)
    star = (full_h, child1, child2), {(child1, full_h), (child2, full_h)}, (3, 2, 2, 8, 4, 5)
    for second_bound in (3, 2):
        budgets = Budgets(3, dict(zip(requests, (2, second_bound))))
        partial = ScopedDAG(unrestricted.dictionary, {h1, d2, child1}, {(child1, h1)})
        report = validate_scoped_dag(unrestricted, partial, budgets)
        equal("Partial h,d proposal fails full culmination", report.admissible, False)
        equal("Partial h,d missing full labels", set(report.missing_culminations),
              {(h1, full_h), (d2, full_d)})
        if second_bound == 3:
            equal("Partial h,d passes the original budget query", report.budget_feasible, True)
        results = []
        for effort, expected, count in (
            (unrestricted, star, 253423), (automatic, star, 318), (reduced, star, None)
        ):
            result, _ = winner(effort, budgets, *expected, weights)
            total, key = bounded_oracle(effort, budgets, weights, ambient)
            equal("Oracle complete key in ambient IDs", key, ambient_key(result.key, effort.dictionary, ambient))
            if count is not None:
                equal("Oracle scan size", total, count)
            results.append(key)
        equal("All dictionaries give the same key in ambient IDs", results, [results[0]] * 3)
    print("Oracle: 253423 unrestricted and 318 automatic pairs. All dictionaries score 5 at both bounds.")
    print("Oracle: h vectors incomparable. The partial h,d design fails culmination.")


def verify_variability():
    operation = identity_contract("Variable traversal")
    source = Ref("input")
    options = Format("traversal options", lambda xs: isinstance(xs, tuple))
    def traversals(x):
        return {1: ((),), 2: ((), (0, 1, 2)), 3: ((), (0, 1, 2, 3)), 4: ((0, 1, 2),)}[x]

    traversal = Primitive(Contract("Choose traversal", operation.input, options, lambda x, xs: True),
                          "wire", traversals)
    edit = Primitive(operation, "P", lambda x: x)
    production = Production(operation.name, (
        For("trip", Choose(Apply(traversal, source)), Literal(3), (Bind("edited", Apply(edit, source)),)),
        Return(source),
    ))
    observed, _ = identity_observations(operation, (production,), (1, 2))
    effort, provenance = discover(observed)
    schema, = observed.candidates
    short, full = effort.dictionary.skills
    columns = scope_columns(schema)
    equal("Variability columns", tuple(_scope_rows(observed, schema, columns, DEFAULT_PARAMS)),
          ((0, 0, F(1), 0), (3, 0, F(1), 2)))
    first, second = observed.replays[schema].values()
    empty, long = second
    equal("Variability actual traversal counts",
          tuple(len(trace.attempts[0].loop_iterations) for trace in (*first, empty, long)), (0, 0, 3))
    equal("Variability fresh prices", (effort.work(empty), effort.work(long)), ((1, 0), (7, 0)))
    equal("Variability individual keys",
          (len(root_transfer_keys(empty)), len(root_transfer_keys(long))), (0, 2))
    equal("Variability guaranteed keys", tuple(effort.transfer_keys.values()), (frozenset(),) * 2)
    predicate, *_, variety = provenance[short]
    equal("Variability trip and variety grids",
          tuple((p.column.kind, p.cut) for p in provenance[short]),
          (("trips", 0), ("trips", 1), ("trips", 2), ("variety", 0), ("variety", 1)))
    equal("Variability variety cut", (variety.column.kind, variety.cut), ("variety", F(1)))
    equal("Variety takes the maximum before intersection",
          tuple(variety.matches(new_context(operation, x)) for x in (1, 2, 4)), (True, False, False))
    equal("Variability cut", (predicate.column.kind, predicate.cut), ("trips", F(0)))
    equal("Variability predictions",
          tuple(predicate.matches(new_context(operation, x)) for x in (1, 2)), (True, False))
    equal("Variability full applicability", provenance[full][0].matches(new_context(operation, 2)), True)
    for rule in (predicate, provenance[full][0]):
        fails_with("Variability later replay error propagates",
                   lambda: rule.matches(new_context(operation, 3)), SpecificationError, "entry cap")
    for transform in (lambda traces: traces[::-1], lambda traces: traces + traces):
        changed = replace(observed, replays={
            schema: {z: transform(traces) for z, traces in observed.replays[schema].items()},
        })
        other, audit = discover(changed)
        equal("Variability invariant levels and provenance", (other.dictionary.skills, audit),
              (effort.dictionary.skills, provenance))
        equal("Variability invariant transferred keys", other.transfer_keys, effort.transfer_keys)

    extended, _ = identity_observations(operation, (production,), (1, 2, 4))
    other, audit = discover(extended)
    work_level = other.dictionary.skills[1]
    work_rule = next(p for p in audit[work_level] if p.column.kind == "work" and p.cut == 1)
    equal("Variability existential work cut", (work_rule.column.kind, work_rule.cut), ("work", F(1)))
    equal("Variability work separates mixed and long-only replay lists",
          tuple(work_rule.matches(new_context(operation, x)) for x in (2, 4)), (True, False))
    verify_context_columns()
    print("Variability: trips 0/3, minimum fresh work 1/1, empty guaranteed keys. Order and duplication invariant.")


def verify_context_columns():
    operation = identity_contract("Contextual identity")
    truth = Format("Boolean", lambda x: type(x) is bool)
    tag = Format("Boolean or integer", lambda x: type(x) in (bool, int))
    text = Format("integer text", lambda x: x == "5", int)
    packed = product(tag, text)
    child = Contract("Tagged result", truth, packed, lambda x, y: True)
    tagged = Primitive(child, "wire", lambda x: (True if x else 1, "5"))
    test_contract = Contract("Continue", truth, truth, lambda x, y: x == y)
    test = Primitive(test_contract, "T", lambda x: x)
    more = Ref("more")
    mental = ToolIs(Tool.MENTAL)
    production = Production(operation.name, (
        Bind("more", mental),
        While(Apply(test, more), Literal(1), (
            For("item", Literal((0,)), Literal(1), (), measured=False),
            Set("more", Literal(False)),
        )),
        Bind("tag", Call(child, mental)),
        Return(Ref("input")),
    ))
    value = operation.input.represent(1)
    requests = tuple(Request(tool.value, operation, (value,), tool=tool) for tool in (Tool.MENTAL, Tool.PAPER))
    presentation = Presentation((Operation(operation, (production,)), Operation(child, (
        Production(child.name, (Return(Apply(tagged, Ref("input"))),)),
    ))))
    observed = observe(Specification(Theory(), presentation, requests))
    effort, audit = discover(observed)
    schema, _ = observed.candidates
    columns = scope_columns(schema)
    equal("Context site order", tuple((c.kind, c.site, c.outcome, c.field_index) for c in columns), (
        ("trips", ("body", 1), None, None),
        ("trips", ("body", 1, "body", 0), None, None),
        ("test", ("body", 1, "test"), False, None),
        ("test", ("body", 1, "test"), True, None),
        ("returns", ("body", 2, "value"), None, None),
        ("nonzero", ("body", 2, "value"), None, 0),
        ("nonzero", ("body", 2, "value"), None, 1),
        ("peak", None, None, None), ("work", None, None, None), ("variety", None, None, None),
    ))
    equal("Context columns count unmeasured trips, coordination tests and exact integer tags",
          tuple(_scope_rows(observed, schema, columns, DEFAULT_PARAMS)),
          ((1, 1, 1, 1, 1, 0, 0, 0, F(5), 3), (0, 0, 1, 0, 1, 1, 0, 0, F(3), 1)))
    equal("Context same input gets distinct scopes in M5 order", entry_indices(effort.dictionary, schema),
          ((1,), (2,), (1, 2)))
    mental_level, paper_level, _ = effort.dictionary.by_schema[schema]
    for level, expected in ((mental_level, (True, False)), (paper_level, (False, True))):
        for rule in audit[level]:
            equal("Context stored predicates distinguish tool contexts",
                  tuple(rule.matches(z) for z in observed.contexts(schema)), expected)


def verify_scale():
    for kind, sizes in (("fact", (1, 64, 1024)), ("trips", (1, 8, 64, 1024))):
        operation = identity_contract(kind)
        source = Ref("input")
        if kind == "fact":
            body = (Return(Apply(Primitive(operation, "F", lambda x: x), source)),)
        else:
            sequence = Format("trip indices", lambda xs: isinstance(xs, tuple))
            indices = Primitive(Contract("Trip indices", operation.input, sequence,
                                         lambda n, xs: xs == tuple(range(n))), "wire", lambda n: tuple(range(n)))
            body = (For("trip", Apply(indices, source), source, ()), Return(source))
        for n in sizes:
            observed, _ = identity_observations(operation, (Production(kind, body),), range(1, n + 1))
            dictionary, provenance = synthesize_scopes(observed)
            effort = ScopedEffort(dictionary)
            schema, = observed.candidates
            full = dictionary.full[schema]
            columns = scope_columns(schema)
            cuts = sum(len(predicates) for predicates in provenance.values()) - 1
            trips = tuple(1 << i for i in range((n - 1).bit_length())) if kind == "trips" else ()
            work = tuple(1 << i for i in range(1, n.bit_length())) if kind == "trips" else ()
            cut_ranks = tuple(sorted(set(trips) | {cut - 1 for cut in work}))
            equal("Scale column and pre-dedup cut counts", (len(columns), cuts),
                  (3 if kind == "fact" else 4, len(trips) + len(work)))
            equal("Scale final size", len(dictionary.skills), 1 + len(cut_ranks))
            rows = tuple(_scope_rows(observed, schema, columns, DEFAULT_PARAMS))
            if kind == "fact":
                equal("Scale distinct transfer keys", len(effort.transfer_keys[full]), n)
                equal("Scale constant fact columns", rows, ((0, F(3), 0),) * n)
                budgets, expected = Budgets(3, 1), (1, 0, 0, 3, 1, 5)
            else:
                equal("Scale trip and price columns", rows, tuple((j, 0, F(1 + j), 1) for j in range(1, n + 1)))
                equal("Scale dyadic extension ranks", tuple(len(s.contexts) for s in dictionary.skills[:-1]),
                      cut_ranks)
                equal("Scale dyadic extension entries", entry_indices(dictionary, schema),
                      tuple(tuple(range(1, j + 1)) for j in (*cut_ranks, n)))
                for skill, rank in zip(dictionary.skills, cut_ranks):
                    equal("Scale coalesced cut provenance",
                          tuple((p.column.kind, p.cut) for p in provenance[skill]),
                          tuple((column, cut) for column, cut, all_cuts in
                                (("trips", rank, trips), ("work", rank + 1, work)) if cut in all_cuts))
                budgets, expected = Budgets(9, 1), (2, 1, 1, 5, 1, 9)
            result = None
            if kind == "fact" or n == 8:
                vertices, edges = (full,), ()
                if kind == "trips":
                    first = dictionary.skills[0]
                    vertices, edges = (first, full), {(first, full)}
                result, _ = winner(effort, budgets, vertices, edges, expected)
                if kind == "trips":
                    # Full culmination gives r >= n-1, each head costs at least
                    # its unit reference, and terminal work is at least one.
                    # Thus n >= 3 gives J >= 9 and loses the vertex-count tie.
                    assert all(effort.reference_load(s) == 1 for s in dictionary.skills)
                    assert effort.solve(next(iter(observed.target_runs)), {full}).mean == 1
                    equal("Scale bounded exhaustive oracle",
                          bounded_oracle(effort, budgets, BALANCED, dictionary, max_size=2)[1], result.key)
                else:
                    equal("Scale independent oracle", exhaustive(effort, budgets)[2], result.key)
                if kind == "trips":
                    equal("Scale N=8 only full covers the last entry",
                          tuple(s for s in dictionary.skills if observed.contexts(schema)[-1] in s.contexts), (full,))
                    equal("Scale N=8 full coordination work", effort.learn(full), 9)
            outcome = f", winner ({','.join(map(str, metrics(result)))})" if result is not None else ""
            print(f"Scale {kind} N={n}: {len(columns)} columns, {cuts} cuts before deduplication, "
                  f"{len(dictionary.skills)} final scopes{outcome}.")


def main():
    verify_affine()
    verify_add()
    verify_word()
    verify_unrestricted()
    verify_variability()
    verify_scale()
    print("M4a-auto verification passed.")


if __name__ == "__main__":
    main()
