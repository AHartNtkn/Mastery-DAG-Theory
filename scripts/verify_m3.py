#!/usr/bin/env python3
"""Verify the exact M3 §4 contract against M1, M2 and independent order enumeration."""

from dataclasses import replace
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys
from time import perf_counter
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag import (
    Apply, Bind, Budgets, Call, Contract, DEFAULT_PARAMS, EffortParams, Format, Guard,
    InfeasibilityCertificate, MasteryDAG, Match, Miss, ObjectiveWeights, Operation,
    Presentation, Primitive, Production, Ref, Request, Return, Sort, Specification, Theory,
    construct_optimal_dag, description_bits, learn, observe, solve, solve_fixed_repertoire,
    validate_dag, verify_infeasibility_certificate,
)
from mastery_dag import optimize
from mastery_dag.probes import arithmetic, words

PARAMS = EffortParams(2, 1, 1, 1, 3, F(1, 2), F(1, 2), 1, 1, 1, F(1, 2))
REGIMES = {
    "C": ObjectiveWeights(100, 10, 0, 0),
    "L": ObjectiveWeights(100, 3, 1, 0),
    "A": ObjectiveWeights(10, 3, 1, 30),
    "R": ObjectiveWeights(0, 0, 1, 0),
}
ARITHMETIC_TASKS = {
    "Add": ((15, 15, 12), 15), "Add (paper)": ((14, 14, 11), 14),
    "Subtract": ((15, 19, 24), 24), "Subtract (paper)": ((16, 18, 22), 22),
    "Multiply": ((37, 36), 37), "Divisibility": ((2, 2), 2),
    "Reduce": ((15, 15, 15), 15), "Compare": ((10, 10, 10), 11),
    "Fraction sum": ((60, 54), 60), "To mixed": ((2, 2), 2),
    "To fraction": ((15, 15), 15), "Isolate": ((8, 8), 8),
}
WORD_TASKS = {
    "Reverse": ((4, 8, 8), F(17, 2)), "Reverse (paper)": ((4, 8, 8), F(17, 2)),
    "Encode": ((1, 1), 1), "Decode": ((8, 8), 8),
}
COMPARE_COSTS = (
    (10, 10, 10), (10, 10, 10), (F(21, 2),) * 3, (F(15, 2), F(21, 2), F(15, 2)),
)


def equal(label, actual, expected):
    if actual != expected:
        raise AssertionError(f"{label}: expected {expected!r}, got {actual!r}")


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        for group in combinations(items, size):
            yield frozenset(group)


def make_budgets(observed, step, tasks):
    requests = observed.space.specification.requests
    equal("task names", {q.name for q in requests}, tasks.keys())
    return Budgets(step, {q: tasks[q.name][1] for q in requests})


def task_costs(label, solution, expected):
    equal(f"{label} input minima", tuple(entry.cost for entry in solution.inputs), expected)
    equal(f"{label} coordinates", solution.coordinates, (max(expected), sum(expected, F()) / len(expected)))
    for entry in solution.inputs:
        equal(f"{label} prices of minimizing traces", {m.price.total for m in entry.minima}, {entry.cost})


def score(weights, n, e, L, D):
    return weights.w_V * n + weights.w_E * e + weights.w_L * L + weights.w_D * D


def code_bits(h, n, e):
    # Compute the necessary power of two independently of the implementation.
    def width(count):
        capacity, bits = 1, 0
        while capacity < count:
            capacity *= 2
            bits += 1
        return bits

    return width(h + 1) + width(h * h + 1) + n * width(h) + 2 * e * width(n)


def check_result(label, observed, budgets, weights, result, vertices, edges, expected, tasks, params=PARAMS):
    equal(f"{label} feasible", result.feasible, True)
    equal(f"{label} certificate", result.certificate, None)
    dag = result.dag
    equal(f"{label} vertices", dag.vertices, vertices)
    equal(f"{label} edges", dag.edges, edges)
    fresh = validate_dag(observed, dag, budgets, params)
    equal(f"{label} M2 admissible", fresh.admissible, True)
    equal(f"{label} Hasse presentation", dag.edges, fresh.covers)
    equal(f"{label} returned report", result.report, fresh)
    n, e, r = len(dag.vertices), len(dag.edges), len(dag.transitive_closure)
    L = sum(fresh.step_costs.values(), F())
    equal(f"{label} consistent step costs", fresh.total_learn_effort, L)
    D = F()
    alpha = weights.weights_for(observed)
    for q, solution in fresh.task_solutions.items():
        equal(f"{label} {q.name} complete M1 solution", solution, solve(observed, q, vertices, params))
        equal(f"{label} {q.name} profile", tuple(entry.argument for entry in solution.inputs), q.profile)
        task_costs(f"{label} {q.name}", solution, tasks[q.name])
        D += alpha[q] * solution.mean
    J = score(weights, n, e, L, D)
    indices = {skill: i for i, skill in enumerate(observed.candidates)}
    key = (J, n, e, r, L, D, tuple(sorted(indices[s] for s in vertices)),
           tuple(sorted((indices[x], indices[s]) for x, s in edges)))
    equal(f"{label} canonical key", result.key, key)
    equal(f"{label} result metrics", (result.n, result.e, result.r, result.L, result.D, result.objective, result.bits),
          expected)
    equal(f"{label} recomputed metrics", (n, e, r, L, D, J, code_bits(len(indices), n, e)), expected)
    equal(f"{label} rational objective and effort types", tuple(type(x) for x in (result.objective, result.L, result.D)),
          (F, F, F))


def iteration_variant(observed, budgets):
    """Shuffle inputs whose iteration order is independent of the identity enumeration."""
    random = Random(41)

    def shuffled(entries):
        values = list(entries)
        random.shuffle(values)
        return values

    # Production names are display labels. Identity keys and declaration order stay fixed.
    original = tuple(skill.name for skill in observed.candidates)
    names = {id(skill.production): name for skill, name in zip(observed.candidates, shuffled(original))}
    spec = observed.space.specification
    presentation = replace(spec.presentation, operations=tuple(
        replace(operation, productions=tuple(
            replace(p, name=names.get(id(p), p.name)) for p in operation.productions
        ))
        for operation in spec.presentation.operations
    ))
    renamed = observe(replace(spec, presentation=presentation))
    variant = replace(
        renamed,
        space=replace(renamed.space, ranks=dict(shuffled(renamed.space.ranks.items()))),
        target_runs={
            request: tuple(tuple(shuffled(group)) for group in groups)
            for request, groups in shuffled(renamed.target_runs.items())
        },
        replays={
            skill: {context: tuple(shuffled(traces)) for context, traces in shuffled(contexts.items())}
            for skill, contexts in shuffled(renamed.replays.items())
        },
    )
    equal("stable identity indices", variant.candidates, observed.candidates)
    equal("display names permuted", tuple(skill.name for skill in variant.candidates) == original, False)
    return variant, Budgets(budgets.learn_budget, dict(shuffled(budgets.bounds_for(observed).items())))


def check_invariance(observed, budgets, results):
    variant, reordered = iteration_variant(observed, budgets)
    for name, weights in REGIMES.items():
        result = construct_optimal_dag(variant, reordered, weights, PARAMS)
        equal(f"{name} key after iteration and label changes", result.key, results[name].key)
        equal(f"{name} graph after iteration and label changes", result.dag, results[name].dag)


def task_support(observed, q):
    cues = {frame.candidate.cue for traces in observed.target_runs[q] for trace in traces
            if trace.answer is not None for frame in trace.frames()}
    return frozenset(skill for skill in observed.candidates if skill.cue in cues)


def passing_projections(observed, budgets):
    """Independently price and propagate task tables using solve directly."""
    required, allowed = frozenset(), frozenset(observed.candidates)
    bounds = budgets.bounds_for(observed)
    supports = {q: task_support(observed, q) for q in bounds}
    tables = {}
    for q in sorted(bounds, key=lambda q: len(supports[q])):
        support = supports[q]
        fixed = required & support
        tables[q] = rows = tuple(
            fixed | extra for extra in subsets((allowed & support) - fixed)
            if solve(observed, q, fixed | extra, PARAMS).worst <= bounds[q]
        )
        if not rows:
            return frozenset(), tables
        required |= frozenset.intersection(*rows)
        allowed -= support - frozenset.union(*rows)
    states = (required | extra for extra in subsets(allowed - required))
    return frozenset(
        state for state in states
        if all(state & supports[q] in rows for q, rows in tables.items())
        and all(learn(observed, s, state - {s}, PARAMS) <= budgets.learn_budget for s in state)
    ), tables


def named_edges(skills, edges):
    return frozenset((skills[x], skills[s]) for x, s in edges)


def partitions(atoms):
    if not atoms:
        yield ()
        return
    first, *rest = atoms
    for partition in partitions(rest):
        yield (first, *partition)
        for i, block in enumerate(partition):
            yield (*partition[:i], block | first, *partition[i + 1:])


def connected(block, links):
    provisional = {next(iter(block))}
    while True:
        reached = provisional | {v for x in provisional for v in links[x] if v in block}
        if reached == provisional:
            return reached == block
        provisional = reached


def arithmetic_partitions(observed, base, optional, skills):
    links = {s: set() for s in base | optional}
    for s in links:
        for traces in observed.replays[s].values():
            helpers = {frame.candidate for trace in traces for frame in trace.frames()} & links.keys() - {s}
            links[s].update(helpers)
            for helper in helpers:
                links[helper].add(s)
    root = skills["Fraction Sum"]
    helpers = ("AddDigit", "Add", "MulDigit", "Row", "Standard", "Gcd", "Div")
    equal("Fraction Sum omission prices",
          tuple(learn(observed, root, base - {root, skills[name]}, PARAMS) for name in helpers),
          (70, 65, 66, 63, 63, 71, 74))
    atom = frozenset({root, *(skills[name] for name in helpers)})
    main = set(atom)
    pending = list(atom)
    while pending:
        new = links[pending.pop()] - main
        main.update(new)
        pending.extend(new)
    equal("main support component's six outside vertices", len(main - atom), 6)
    atoms = (atom, *(frozenset({s}) for s in main - atom))
    quotient_edges = tuple((i, j) for i, left in enumerate(atoms) for j in range(i) if any(
        links[s] & atoms[j] for s in left
    ))
    equal("contracted support component is a tree", len(quotient_edges), 6)
    subtraction = tuple(frozenset({skills[s]}) for s in ("AcrossZeros", "Borrow", "Subtract", "SubDigit"))
    for label, blocks, count in (
        ("contracted arithmetic", atoms, 64),
        ("subtraction", subtraction, 10),
        ("optional pair", tuple(frozenset({s}) for s in optional), 2),
    ):
        equal(f"{label} connected partitions",
              sum(all(connected(block, links) for block in partition) for partition in partitions(blocks)), count)


def verify_arithmetic(observed, budgets):
    skills = {s.name: s for s in observed.candidates}
    half, benchmark = skills["Half"], skills["Benchmark"]
    optional = frozenset({half, benchmark})
    base = frozenset(observed.candidates) - optional - {skills["Partial Products"]}
    compare = next(q for q in budgets.bounds_for(observed) if q.operation is arithmetic.COMPARE)
    multiply = next(q for q in budgets.bounds_for(observed) if q.operation is arithmetic.MUL)
    repertoires = (base, base | {half}, base | {benchmark}, base | optional)
    passing, tables = passing_projections(observed, budgets)
    equal("all passing arithmetic repertoires", passing, frozenset(repertoires))
    equal("Multiply active identities", {s.name for s in task_support(observed, multiply)},
          {"AddDigit", "MulDigit", "Add", "Row", "Standard", "Partial Products"})
    equal("Multiply passing row", [{s.name for s in row} for row in tables[multiply]],
          [{"AddDigit", "MulDigit", "Add", "Row", "Standard"}])
    equal("Compare forced identities", {s.name for s in frozenset.intersection(*tables[compare])},
          {"Common Denominator", "MulDigit", "CompareInt"})

    edges_c = {("AddDigit", "Standard")} | {
        (s, "Fraction Sum") for s in ("Standard", "Row", "MulDigit", "Add", "Div", "Gcd")
    }
    edges_l = {
        ("AddDigit", "Add"), ("Add", "Standard"), ("Standard", "Fraction Sum"),
        ("MulDigit", "Row"), ("Row", "Standard"), ("Standard", "To fraction"),
        ("MulDigit", "Common Denominator"), ("Div", "Gcd"), ("Gcd", "Fraction Sum"),
        ("Gcd", "Reduce"), ("AcrossZeros", "Borrow"), ("Borrow", "Subtract"), ("SubDigit", "Subtract"),
    }
    edges_a = edges_l | {("Half", "Benchmark")}
    edges_r = edges_l | {("Div", "Divisibility"), ("Div", "To mixed"), ("CompareInt", "Common Denominator")}
    expected = {
        "C": (base, edges_c, (20, 7, 8, 402, F(421, 2), 2070, 185)),
        "L": (base, edges_l, (20, 13, 26, 301, F(421, 2), 2340, 245)),
        "A": (base | optional, edges_a, (22, 14, 27, 313, 209, 6845, 265)),
        "R": (base, edges_r, (20, 16, 29, 295, F(421, 2), 295, 275)),
    }
    results = {}
    with patch.object(optimize, "_tree_orientations", wraps=optimize._tree_orientations) as tree_search:
        for name, weights in REGIMES.items():
            vertices, edges, metrics = expected[name]
            result = construct_optimal_dag(observed, budgets, weights, PARAMS)
            check_result(f"arithmetic {name}", observed, budgets, weights, result, vertices,
                         named_edges(skills, edges), metrics, {
                             **{q: costs for q, (costs, _) in ARITHMETIC_TASKS.items()},
                             "Compare": COMPARE_COSTS[3 if name == "A" else 0],
                         })
            results[name] = result
        equal("arithmetic winning blocks use the unique-minimum shortcut", tree_search.call_count, 0)

    for q, solution in results["C"].report.task_solutions.items():
        if q.operation in (arithmetic.MUL, arithmetic.FRAC_SUM, arithmetic.TO_FRACTION):
            for entry in solution.inputs:
                equal(f"{q.name} uses Standard in all minimizing products",
                      {frame.candidate.name for m in entry.minima for frame in m.trace.frames()
                       if frame.candidate.operation is arithmetic.MUL}, {"Standard"})
                equal(f"{q.name} minimizing routes have no competitor charge", {m.price.G for m in entry.minima}, {0})
        if q.operation is arithmetic.ISOLATE:
            equal("both first-equation routes attain the minimum",
                  {m.trace.attempts[0].candidate.name for m in solution.inputs[0].minima}, {"Shift", "Scale"})

    checks_for_fixed = {q: costs for q, (costs, _) in ARITHMETIC_TASKS.items()}
    for vertices, minima, J in zip(repertoires, COMPARE_COSTS, (6855, 6868, 6893, 6845)):
        result = solve_fixed_repertoire(observed, reversed(tuple(vertices)), budgets, REGIMES["A"], PARAMS)
        equal("arithmetic fixed repertoire is M2-admissible", result.report.admissible, True)
        equal("arithmetic fixed repertoire", result.dag.vertices, vertices)
        equal("arithmetic fixed repertoire Hasse graph", result.dag.edges, result.report.covers)
        equal(f"arithmetic fixed A score for {sorted(s.name for s in vertices - base)}", result.objective, J)
        for q, solution in result.report.task_solutions.items():
            task_costs(f"arithmetic fixed A {q.name}", solution, minima if q is compare else checks_for_fixed[q.name])
    equal("A's pair acquisition cost",
          10 * (results["A"].n - results["L"].n) + 3 * (results["A"].e - results["L"].e)
          + results["A"].L - results["L"].L, 35)
    equal("A's pair fluency saving", 30 * (results["L"].D - results["A"].D), 45)

    def learning(edges):
        dag = MasteryDAG(observed, base, named_edges(skills, edges))
        return sum(learn(observed, s, dag.predecessors(s), PARAMS) for s in base)

    for extra in edges_r - edges_l:
        equal(f"individual learning saving for {extra}", results["L"].L - learning(edges_l | {extra}), 2)
    c_atom = {skills[s] for edge in edges_c for s in edge}
    mandatory = {(s, skills["Fraction Sum"]) for s in c_atom - {skills["Fraction Sum"]}}
    equal("C's seven mandatory pairs alone fail", validate_dag(
        observed, MasteryDAG(observed, base, mandatory), budgets, PARAMS
    ).admissible, False)
    extra_pairs = set()
    for x, s in product(c_atom, repeat=2):
        if x == s or (x, s) in mandatory:
            continue
        graph = MasteryDAG(observed, base, mandatory | {(x, s)})
        if graph.cycle is None and len(graph.transitive_closure) == 8 and all(
            learn(observed, v, graph.predecessors(v), PARAMS) <= budgets.learn_budget for v in c_atom
        ):
            extra_pairs.add((x, s))
    equal("C's unique admissible extra pair at closure size eight", extra_pairs,
          {(skills["AddDigit"], skills["Standard"])})
    equal("C's atom realizes the unique extra compulsory pair", results["C"].dag.transitive_closure - mandatory,
          extra_pairs)
    equal("L uses seven covers within the atom",
          sum(x in c_atom and s in c_atom for x, s in results["L"].dag.edges), 7)
    for s in c_atom:
        equal(f"L attains full preparation in the atom for {s.name}",
              results["L"].report.step_costs[s], learn(observed, s, c_atom - {s}, PARAMS))
    arithmetic_partitions(observed, base, optional, skills)
    bridged = edges_l | {("Scale", "Div")}
    equal("joining independent support components gives no learning saving", learning(bridged), results["L"].L)
    equal("joining independent support components adds a cover",
          len(MasteryDAG(observed, base, named_edges(skills, bridged)).covers), results["L"].e + 1)

    compressions = [solve_fixed_repertoire(observed, vertices, budgets, ObjectiveWeights(0, 1, 0, 0), PARAMS)
                    for vertices in repertoires]
    equal("arithmetic C simultaneously minimizes vertex and cover counts",
          (results["C"].n, results["C"].e), (min(r.n for r in compressions), min(r.e for r in compressions)))
    equal("arithmetic minimum description length", results["C"].bits, min(r.bits for r in compressions))
    check_invariance(observed, budgets, results)
    print("Arithmetic: C/L/A/R, four repertoires, partition counts and minimum description length passed.")
    return compare


def verify_words(observed, budgets):
    skills = {s.name: s for s in observed.candidates}
    stack, emit = skills["Stack"], skills["Emit"]
    base = frozenset(observed.candidates) - {stack}
    expected_edges = named_edges(skills, {("Emit", "Backward"), ("Emit", "Decode")})
    results = {}
    for name, J in zip(REGIMES, (400, 451, 761, 45)):
        weights = REGIMES[name]
        result = construct_optimal_dag(observed, budgets, weights, PARAMS)
        e, L, bits, edges = (0, 53, 20, frozenset()) if name == "C" else (2, 45, 28, expected_edges)
        check_result(f"words {name}", observed, budgets, weights, result, base, edges,
                     (4, e, e, L, F(67, 3), J, bits),
                     {q: costs for q, (costs, _) in WORD_TASKS.items()})
        results[name] = result
    for x, s in expected_edges:
        equal(f"word saving for {x.name} -> {s.name}", learn(observed, s) - learn(observed, s, {x}), 4)
    all_skills = base | {stack}
    equal("passing word repertoires", passing_projections(observed, budgets)[0], {base, all_skills})
    added = solve_fixed_repertoire(observed, all_skills, budgets, ObjectiveWeights(0, 1, 0, 0), PARAMS)
    equal("Stack requires Emit", added.dag.edges, {(emit, stack)})
    equal("best possible Stack learning cost", learn(observed, stack, base, PARAMS), 36)
    equal("Stack's raised aggregate open cost", added.D, F(70, 3))
    for s in base:
        equal(f"Stack saves nothing for {s.name}", learn(observed, s, base - {s}), learn(observed, s, all_skills - {s}))
    for q in added.report.task_solutions:
        if q.operation is words.REVERSE:
            solution = added.report.task_solutions[q]
            task_costs(q.name, solution, (F(9, 2), F(17, 2), F(17, 2)))
            for entry in solution.inputs:
                equal(f"{q.name} winning method and fan", {(m.trace.attempts[0].candidate, m.price.G) for m in entry.minima},
                      {(skills["Backward"], F(1, 2))})
    pure_d = construct_optimal_dag(observed, budgets, ObjectiveWeights(0, 0, 0, 1), PARAMS)
    equal("pure D also excludes Stack", (pure_d.dag.vertices, pure_d.D), (base, F(67, 3)))
    check_invariance(observed, budgets, results)
    print("Words: C/L/A/R, Stack effort and fan, pure D and iteration invariance passed.")
    return results


def verify_impossible_compare(observed, budgets, compare):
    bad = Budgets(budgets.learn_budget, {**budgets.bounds_for(observed), compare: 9})
    result = construct_optimal_dag(observed, bad, REGIMES["C"], PARAMS)
    equal("Compare at 9 infeasible", result.feasible, False)
    equal("Compare certificate type", isinstance(result.certificate, InfeasibilityCertificate), True)
    certificate = result.certificate
    equal("Compare certificate replay", verify_infeasibility_certificate(observed, bad, certificate, PARAMS), True)
    equal("Compare certificate rejected under original bounds",
          verify_infeasibility_certificate(observed, budgets, certificate, PARAMS), False)
    support = task_support(observed, compare)
    masks = tuple(subsets(support))
    equal("Compare active projected masks", len(masks), 32)
    equal("Compare failed masks", sum(solve(observed, compare, m, PARAMS).worst > 9 for m in masks), 32)
    projection = certificate.propagations[-1]
    expected_mask = sum(1 << i for i, skill in enumerate(observed.candidates) if skill in support)
    equal("Compare closed task projection",
          (observed.space.specification.requests[projection.task], projection.required, projection.allowed),
          (compare, 0, expected_mask))
    equal("middle Compare accepted routes",
          {trace.attempts[-1].candidate.name for trace in observed.target_runs[compare][1] if trace.answer is not None},
          {"Common Denominator"})
    equal("middle Compare minimum across all masks",
          min(solve(observed, compare, m, PARAMS).inputs[1].cost for m in masks), 10)
    print("Infeasibility: all 32 Compare masks failed at bound 9 and the certificate replayed.")


def token_schema():
    token = Sort("token", lambda value: value in ("a", "b", "c"))
    literal = Format("literal token", token.contains, sort=token)
    source = Ref("input")
    return Theory((token,), ()), literal, source


def identity_contract(name, literal):
    return Contract(name, literal, literal, lambda before, after: before == after)


def fact(contract, source, name=None, guard=None):
    body = (Return(Apply(Primitive(contract, "F", lambda x: x), source)),)
    if guard is not None:
        body = (Match(guard, source, body, (Miss(),)),)
    return Production(name or contract.name, body, guard)


def request(contract, *tokens):
    return Request(contract.name, contract, tuple(contract.input.represent(token) for token in tokens))


def predecessors(vertices, edges):
    """Reachability by graph traversal, independent of the optimizer's closure routine."""
    outgoing = {s: set() for s in vertices}
    found = {s: set() for s in vertices}
    for x, s in edges:
        outgoing[x].add(s)
    for x in vertices:
        pending = list(outgoing[x])
        visited = set()
        while pending:
            s = pending.pop()
            if s not in visited:
                visited.add(s)
                found[s].add(x)
                pending.extend(outgoing[s])
    return found


def hub_tree_counts():
    endpoints = tuple(range(6))
    required = set(product(range(3), range(3, 6)))
    valid = []
    for undirected in combinations(tuple(combinations(endpoints, 2)), 5):
        links = {v: set() for v in endpoints}
        for x, s in undirected:
            links[x].add(s)
            links[s].add(x)
        if not connected(frozenset(endpoints), links):
            continue
        for orientations in product((False, True), repeat=len(undirected)):
            edges = tuple(sorted((x, s) if forward else (s, x)
                                 for (x, s), forward in zip(undirected, orientations)))
            before = predecessors(endpoints, edges)
            if all(x in before[s] for x, s in required):
                valid.append((sum(map(len, before.values())), edges))
    return len(valid), sum(r == 11 for r, _ in valid), min(valid)


def verify_hub():
    theory, literal, source = token_schema()
    contracts = tuple(identity_contract(str(i), literal) for i in range(6)) + (identity_contract("z", literal),)
    facts = contracts[:3]
    operations = tuple(
        Operation(q, (Production(q.name, (
            *(Bind(f"fact{i}", Call(helper, source)) for i, helper in enumerate(facts)), Return(source)
        )),)) if q in contracts[3:6] else Operation(q, (fact(q, source),))
        for q in contracts
    )
    observed = observe(Specification(theory, Presentation(operations), tuple(request(q, "a") for q in contracts)))
    params = replace(PARAMS, lam=0)
    budgets = Budgets(8, 8)
    vertices = frozenset(observed.candidates)
    equal("hub identity index order", tuple(s.name for s in observed.candidates), ("0", "1", "2", "3", "4", "5", "z"))
    skills = {s.name: s for s in vertices}
    expected = ((0, 1), (1, 3), (1, 4), (1, 5), (2, 1))
    equal("independent hub oriented-tree counts and canonical minimum", hub_tree_counts(), (207, 6, (11, expected)))
    with patch.object(optimize, "_tree_orientations", wraps=optimize._tree_orientations) as general_search:
        result = construct_optimal_dag(observed, budgets, REGIMES["C"], params)
        equal("hub invokes the general six-endpoint tree search", general_search.call_args_list[0].args, (tuple(range(6)),))
    equal("hub optimum covers", result.dag.edges, named_edges(skills, {(str(x), str(s)) for x, s in expected}))
    equal("hub optimum", (result.n, result.e, result.r, result.L, result.D, result.objective), (7, 5, 11, 36, 28, 750))
    equal("isolated hub vertex z", all(skills["z"] not in edge for edge in result.dag.edges), True)
    for s in ("3", "4", "5"):
        for known in subsets(facts):
            preparation = {skills[q.name] for q in known}
            equal(f"hub caller {s} preparation size {len(known)}", learn(observed, skills[s], preparation, params),
                  8 + 2 * (3 - len(known)))
    alternatives = (
        ("via z", ({(x, "z") for x in ("0", "1", "2")} | {("z", s) for s in ("3", "4", "5")}), 6),
        ("increasing ranks", set(product(("0", "1", "2"), ("3", "4", "5"))), 9),
    )
    for label, edges, count in alternatives:
        graph = MasteryDAG(observed, vertices, named_edges(skills, edges))
        equal(f"hub alternative {label} admissible", validate_dag(observed, graph, budgets, params).admissible, True)
        equal(f"hub alternative {label} cover count", len(graph.covers), count)
        equal(f"hub alternative {label} loses", 100 * len(vertices) + 10 * count > result.objective, True)
    equal("hub optimum includes zero-saving non-rank-increasing covers",
          {(x.name, s.name) for diagnostic in result.report.effort_redundant_covers
           if diagnostic.rank_violation and diagnostic.zero_saving for x, s in (diagnostic.edge,)},
          {("0", "1"), ("2", "1")})
    print("Hub: 207 valid oriented trees, 6 at r=11, canonical 5-cover optimum passed.")


def verify_code_tradeoff():
    theory, literal, source = token_schema()
    compulsory = tuple(identity_contract(f"compulsory {i}", literal) for i in range(3))
    helper = identity_contract("helper", literal)
    alternative = identity_contract("alternative task", literal)
    caller = Production("caller", (Return(Call(helper, source)),))
    singletons = tuple(
        fact(alternative, source, f"singleton {token}", Guard(token, lambda x, token=token: x == token))
        for token in ("a", "b", "c")
    )
    operations = (
        *(Operation(q, (fact(q, source),)) for q in (*compulsory, helper)),
        Operation(alternative, (caller, *singletons)),
    )
    spec = Specification(theory, Presentation(operations), (
        *(request(q, "a") for q in compulsory), request(alternative, "a", "b", "c"),
    ))
    observed = observe(spec)
    equal("tradeoff dictionary size", len(observed.candidates), 8)
    params = replace(PARAMS, lam=0)
    budgets = Budgets(3, 2)
    fixed = {s for s in observed.candidates if s.operation in compulsory}
    skills = {s.name: s for s in observed.candidates}
    via_caller = fixed | {skills["helper"], skills["caller"]}
    via_singletons = fixed | {s for s in observed.candidates if s.name.startswith("singleton ")}
    expected = ((via_caller, 5, 1, 32), (via_singletons, 6, 0, 29))
    for vertices, n, e, bits in expected:
        result = solve_fixed_repertoire(observed, vertices, budgets, REGIMES["C"], params)
        equal("tradeoff route", (result.n, result.e, result.bits), (n, e, bits))
        equal("tradeoff independent prefix length", result.bits, code_bits(8, n, e))
    equal("tradeoff caller cost without and with helper",
          (learn(observed, skills["caller"], (), params),
           learn(observed, skills["caller"], {skills["helper"]}, params)), (4, 2))
    equal("tradeoff facts cost 3 prompted", {learn(observed, s, (), params) for s in fixed | {skills["helper"]}}, {3})
    solutions = []
    for vertices in subsets(observed.candidates):
        result = solve_fixed_repertoire(observed, vertices, budgets, REGIMES["C"], params)
        if result is not None:
            solutions.append(result)
            equal("passing tradeoff route contains a minimal repertoire",
                  via_caller <= vertices or via_singletons <= vertices, True)
    equal("tradeoff inclusion-minimal routes", {
        result.dag.vertices for result in solutions
        if not any(other.dag.vertices < result.dag.vertices for other in solutions)
    }, {frozenset(via_caller), frozenset(via_singletons)})
    equal("tradeoff minimum code length", min(r.bits for r in solutions), 29)
    equal("adding one skill and dropping one edge saves three bits",
          description_bits(8, 5, 1) - description_bits(8, 6, 0), 3)
    print("Description code: the 6-skill edgeless route saves 3 bits over the 5-skill route.")


def verify_branching_certificate():
    theory, literal, source = token_schema()
    contract = identity_contract("either implementation", literal)
    operations = (Operation(contract, (
        fact(contract, source, "first", Guard("first guard", lambda _: True)),
        fact(contract, source, "second", Guard("second guard", lambda _: True)),
    )),)
    observed = observe(Specification(theory, Presentation(operations), (request(contract, "a"),)))
    budgets = Budgets(1, 1)
    params = replace(PARAMS, lam=0)
    result = construct_optimal_dag(observed, budgets, REGIMES["C"], params)
    equal("branching decision tree infeasible", result.feasible, False)
    certificate = result.certificate
    root = certificate.root
    equal("branching certificate contains both binary branches",
          (root.skill, root.absent.skill, root.present.cost), (0, 1, 3))
    equal("branching certificate replay", verify_infeasibility_certificate(observed, budgets, certificate, params), True)
    altered = replace(certificate, root=replace(root, present=replace(root.present, cost=F(4))))
    equal("incorrect step witness rejected", verify_infeasibility_certificate(observed, budgets, altered, params), False)
    altered = replace(certificate, root=replace(root, absent=root.present))
    equal("incorrect absent branch rejected", verify_infeasibility_certificate(observed, budgets, altered, params), False)
    print("Decision tree: both branches replayed, with task and step failures and tampering checks passed.")


def brute_force(observed, budgets):
    """Enumerate each pair state and test transitivity and native M1 admissibility."""
    candidates = observed.candidates
    bounds = budgets.bounds_for(observed)

    @cache
    def learning(i, previous):
        return learn(observed, candidates[i], (candidates[x] for x in previous), PARAMS)

    @cache
    def terminal(indices):
        vertices = frozenset(candidates[i] for i in indices)
        solutions = {q: solve(observed, q, vertices, PARAMS) for q in bounds}
        return (all(solutions[q].worst <= bound for q, bound in bounds.items()),
                sum((solution.mean for solution in solutions.values()), F()))

    best = {}
    minimum_bits = None
    all_counts = dict.fromkeys(range(len(candidates) + 1), 0)
    admissible_counts = dict.fromkeys(all_counts, 0)
    for group in subsets(range(len(candidates))):
        indices = tuple(sorted(group))
        n = len(indices)
        task_passes, D = terminal(indices)
        pairs = tuple(combinations(indices, 2))
        for choices in product((0, 1, 2), repeat=len(pairs)):
            before = {i: set() for i in indices}
            for (x, s), orientation in zip(pairs, choices):
                if orientation == 1:
                    before[s].add(x)
                elif orientation == 2:
                    before[x].add(s)
            if any(before[x] - before[s] for s in indices for x in before[s]):
                continue
            all_counts[n] += 1
            if not task_passes:
                continue
            prices = tuple(learning(s, frozenset(before[s])) for s in indices)
            if any(price > budgets.learn_budget for price in prices):
                continue
            admissible_counts[n] += 1
            edges = tuple(sorted((x, s) for s in indices for x in before[s]
                                 if not any(x in before[middle] for middle in before[s])))
            e, r, L = len(edges), sum(map(len, before.values())), sum(prices, F())
            bits = code_bits(len(candidates), n, e)
            if minimum_bits is None or bits < minimum_bits:
                minimum_bits = bits
            for name, weights in REGIMES.items():
                key = score(weights, n, e, L, D), n, e, r, L, D, indices, edges
                if name not in best or key < best[name]:
                    best[name] = key
    return all_counts, {n: count for n, count in admissible_counts.items() if count}, best, minimum_bits


def verify_exhaustive(word_observed, word_budgets, word_results):
    spec = arithmetic.build()
    compare = next(q for q in spec.requests if q.operation is arithmetic.COMPARE)
    compare_spec = replace(spec, requests=(compare,))
    observed = observe(compare_spec)
    budgets = Budgets(60, {compare: 11})
    skills = {s.name: s for s in observed.candidates}
    trio = frozenset(skills[name] for name in ("Common Denominator", "MulDigit", "CompareInt"))
    covers_l = {("MulDigit", "Common Denominator")}
    compare_results = {}
    for name, metrics, edges in (
        ("C", (3, 0, 0, 22, 10, 300, 17), set()),
        ("L", (3, 1, 1, 18, 10, 321, 21), covers_l),
        ("A", (5, 2, 2, 30, F(17, 2), 341, 35), covers_l | {("Half", "Benchmark")}),
        ("R", (3, 2, 2, 16, 10, 16, 25), covers_l | {("CompareInt", "Common Denominator")}),
    ):
        weights = REGIMES[name]
        result = construct_optimal_dag(observed, budgets, weights, PARAMS)
        check_result(f"Compare-only {name}", observed, budgets, weights, result,
                     frozenset(observed.candidates) if name == "A" else trio,
                     named_edges(skills, edges), metrics, {"Compare": COMPARE_COSTS[3 if name == "A" else 0]})
        compare_results[name] = result
    for label, obs, limits, expected, total, results in (
        ("Words", word_observed, word_budgets, {4: 219, 5: 1224}, 1443, word_results),
        ("Compare-only", observed, budgets, {3: 19, 4: 438, 5: 4231}, 4688, compare_results),
    ):
        equal(f"{label} exhaustive dictionary size", len(obs.candidates), 5)
        orders, counts, keys, bits = brute_force(obs, limits)
        equal(f"{label} full-set orders", orders[5], 4231)
        equal(f"{label} admissible counts by size", counts, expected)
        equal(f"{label} total admissible", sum(counts.values()), total)
        equal(f"{label} global canonical optima for all four regimes", {name: r.key for name, r in results.items()}, keys)
        equal(f"{label} independently minimal code length under C", results["C"].bits, bits)
        print(f"{label} exhaustive: {orders[5]:,} full-set orders, {total:,} admissible, all four full keys matched.")


def verify_weights(observed, budgets):
    requests = observed.space.specification.requests
    alphas = {q: F(i, 3) for i, q in enumerate(requests, 1)}
    weights = ObjectiveWeights(F(1, 2), 0, 0, F(2, 3), alphas)
    result = construct_optimal_dag(observed, budgets, weights, PARAMS)
    expected_D = sum((alphas[q] * solve(observed, q, result.dag.vertices, PARAMS).mean for q in requests), F())
    equal("custom task weights", result.D, expected_D)
    equal("fractional objective weights", result.objective, result.n * F(1, 2) + expected_D * F(2, 3))
    for label, call in (
        ("all zero", lambda: ObjectiveWeights(0, 0, 0, 0)),
        ("negative", lambda: ObjectiveWeights(1, -1, 0, 0)),
        ("float", lambda: ObjectiveWeights(1.0, 0, 0, 0)),
        ("nonpositive task weight", lambda: ObjectiveWeights(1, 0, 0, 0, {requests[0]: 0})),
        ("missing requests", lambda: ObjectiveWeights(1, 0, 0, 0, {}).weights_for(observed)),
        ("extra request", lambda: ObjectiveWeights(1, 0, 0, 0, {
            **alphas, replace(requests[0]): 1,
        }).weights_for(observed)),
    ):
        try:
            call()
        except ValueError:
            pass
        else:
            raise AssertionError(f"Objective weight validation accepted {label}")


def main():
    start = perf_counter()
    equal("exact effort parameters", DEFAULT_PARAMS, PARAMS)
    arithmetic_observed = observe(arithmetic.build())
    word_observed = observe(words.build())
    arithmetic_budgets = make_budgets(arithmetic_observed, 60, ARITHMETIC_TASKS)
    word_budgets = make_budgets(word_observed, 36, WORD_TASKS)
    compare = verify_arithmetic(arithmetic_observed, arithmetic_budgets)
    word_results = verify_words(word_observed, word_budgets)
    verify_impossible_compare(arithmetic_observed, arithmetic_budgets, compare)
    verify_hub()
    verify_code_tradeoff()
    verify_branching_certificate()
    verify_exhaustive(word_observed, word_budgets, word_results)
    verify_weights(word_observed, word_budgets)
    print(f"M3 verification passed ({perf_counter() - start:.2f} s).")


if __name__ == "__main__":
    main()
