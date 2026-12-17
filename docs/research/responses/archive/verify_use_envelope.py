#!/usr/bin/env python3
"""Exhaustive finite checks for the sixth A1 use-universe construction.

The generic many-sorted first-order evaluator is one uniform recursive method.
The checks exercise finite orbit definability, all typed observation maps,
safe-fiber output selection, natural selectors, and Horn interpretation maps.
Finite checking does not prove the unrestricted mathematical theorems and does
not establish that any evaluated method or controller is automatic.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations, product
import json
from math import prod


@dataclass(frozen=True)
class Variable:
    name: str


@dataclass(frozen=True)
class Application:
    symbol: str
    arguments: tuple


@dataclass(frozen=True)
class Equal:
    left: object
    right: object


@dataclass(frozen=True)
class Predicate:
    symbol: str
    arguments: tuple


@dataclass(frozen=True)
class Negate:
    body: object


@dataclass(frozen=True)
class Conjoin:
    bodies: tuple


@dataclass(frozen=True)
class Disjoin:
    bodies: tuple


@dataclass(frozen=True)
class Exists:
    variable: str
    sort: str
    body: object


@dataclass(frozen=True)
class Forall:
    variable: str
    sort: str
    body: object


@dataclass
class FunctionTable:
    inputs: tuple[str, ...]
    output: str
    values: dict[tuple, object]


@dataclass
class RelationTable:
    inputs: tuple[str, ...]
    true_tuples: frozenset[tuple]


@dataclass
class Structure:
    domains: dict[str, tuple]
    functions: dict[str, FunctionTable]
    relations: dict[str, RelationTable]


def validate_structure(model: Structure) -> None:
    for domain in model.domains.values():
        if len(domain) != len(set(domain)):
            raise TypeError("A sort has duplicate element records")
    for function in model.functions.values():
        expected = set(product(*(model.domains[s] for s in function.inputs)))
        if set(function.values) != expected:
            raise TypeError("A function table is not total on its declared sorts")
        if any(value not in model.domains[function.output]
               for value in function.values.values()):
            raise TypeError("A function result has the wrong sort")
    for relation in model.relations.values():
        expected = set(product(*(model.domains[s] for s in relation.inputs)))
        if not relation.true_tuples <= expected:
            raise TypeError("A relation tuple has the wrong sorts")


def term_sort(model: Structure, term, context: dict[str, str]) -> str:
    if isinstance(term, Variable):
        if term.name not in context:
            raise TypeError("A term uses an undeclared variable")
        return context[term.name]
    if isinstance(term, Application):
        if term.symbol not in model.functions:
            raise TypeError("An unknown function symbol was used")
        function = model.functions[term.symbol]
        actual = tuple(term_sort(model, arg, context) for arg in term.arguments)
        if actual != function.inputs:
            raise TypeError("Function argument sorts do not match")
        return function.output
    raise TypeError("Unknown term constructor")


def validate_formula(model: Structure, formula, context: dict[str, str]) -> None:
    if isinstance(formula, Equal):
        if term_sort(model, formula.left, context) != term_sort(
                model, formula.right, context):
            raise TypeError("Equality operands have different sorts")
    elif isinstance(formula, Predicate):
        if formula.symbol not in model.relations:
            raise TypeError("An unknown relation symbol was used")
        relation = model.relations[formula.symbol]
        actual = tuple(term_sort(model, arg, context)
                       for arg in formula.arguments)
        if actual != relation.inputs:
            raise TypeError("Relation argument sorts do not match")
    elif isinstance(formula, Negate):
        validate_formula(model, formula.body, context)
    elif isinstance(formula, (Conjoin, Disjoin)):
        for body in formula.bodies:
            validate_formula(model, body, context)
    elif isinstance(formula, (Exists, Forall)):
        if formula.sort not in model.domains:
            raise TypeError("A quantifier names an unknown sort")
        extended = dict(context)
        extended[formula.variable] = formula.sort
        validate_formula(model, formula.body, extended)
    else:
        raise TypeError("Unknown formula constructor")


def evaluate_term(model: Structure, term, environment: dict[str, object]):
    if isinstance(term, Variable):
        return environment[term.name]
    if isinstance(term, Application):
        arguments = tuple(evaluate_term(model, arg, environment)
                          for arg in term.arguments)
        return model.functions[term.symbol].values[arguments]
    raise TypeError("Unknown term constructor")


def evaluate_unchecked(model: Structure, formula,
                       environment: dict[str, object]) -> bool:
    if isinstance(formula, Equal):
        return evaluate_term(model, formula.left, environment) == evaluate_term(
            model, formula.right, environment)
    if isinstance(formula, Predicate):
        arguments = tuple(evaluate_term(model, arg, environment)
                          for arg in formula.arguments)
        return arguments in model.relations[formula.symbol].true_tuples
    if isinstance(formula, Negate):
        return not evaluate_unchecked(model, formula.body, environment)
    if isinstance(formula, Conjoin):
        return all(evaluate_unchecked(model, body, environment)
                   for body in formula.bodies)
    if isinstance(formula, Disjoin):
        return any(evaluate_unchecked(model, body, environment)
                   for body in formula.bodies)
    if isinstance(formula, (Exists, Forall)):
        extended = dict(environment)
        if isinstance(formula, Exists):
            for value in model.domains[formula.sort]:
                extended[formula.variable] = value
                if evaluate_unchecked(model, formula.body, extended):
                    return True
            return False
        for value in model.domains[formula.sort]:
            extended[formula.variable] = value
            if not evaluate_unchecked(model, formula.body, extended):
                return False
        return True
    raise TypeError("Unknown formula constructor")


def evaluate(model: Structure, formula, environment: dict[str, object],
             context: dict[str, str]) -> bool:
    validate_formula(model, formula, context)
    if set(environment) != set(context):
        raise TypeError("The supplied environment does not match its declaration")
    if any(environment[name] not in model.domains[sort]
           for name, sort in context.items()):
        raise TypeError("A supplied variable value has the wrong sort")
    return evaluate_unchecked(model, formula, environment)


def all_solutions(model: Structure, formula,
                  supplied: dict[str, object], supplied_sorts: dict[str, str],
                  requested: tuple[tuple[str, str], ...]) -> frozenset[tuple]:
    if len({name for name, _ in requested}) != len(requested):
        raise TypeError("Requested variables must be distinct")
    if set(supplied) != set(supplied_sorts):
        raise TypeError("Supplied variables lack declared sorts")
    if any(name in supplied for name, _ in requested):
        raise TypeError("A requested variable is already supplied")
    context = dict(supplied_sorts)
    context.update(requested)
    validate_formula(model, formula, context)
    if any(supplied[name] not in model.domains[sort]
           for name, sort in supplied_sorts.items()):
        raise TypeError("A supplied variable value has the wrong sort")
    answers = set()
    for values in product(*(model.domains[sort] for _, sort in requested)):
        environment = dict(supplied)
        environment.update(zip((name for name, _ in requested), values))
        if evaluate_unchecked(model, formula, environment):
            answers.add(values)
    return frozenset(answers)


def permutation_compose(left: tuple[int, ...], right: tuple[int, ...]):
    return tuple(left[right[i]] for i in range(len(left)))


def tuple_action(permutation: tuple[int, ...], values: tuple[int, ...]):
    return tuple(permutation[value] for value in values)


def orbits(values: tuple, actions: tuple) -> tuple[frozenset, ...]:
    pending = set(values)
    result = []
    while pending:
        representative = min(pending)
        orbit = frozenset(action(representative) for action in actions)
        assert representative in orbit
        assert orbit <= pending
        result.append(orbit)
        pending.difference_update(orbit)
    return tuple(result)


def relation_structure(n: int, relation: frozenset[tuple]) -> Structure:
    model = Structure(
        {"A": tuple(range(n))}, {},
        {"R": RelationTable(("A", "A"), relation)},
    )
    validate_structure(model)
    return model


def automorphisms(n: int, relation: frozenset[tuple]):
    return tuple(permutation for permutation in permutations(range(n))
                 if frozenset(tuple_action(permutation, pair) for pair in relation)
                 == relation)


def orbit_formula(n: int, relation: frozenset[tuple], pointed: tuple):
    names = tuple(f"z{i}" for i in range(n))
    variables = tuple(Variable(name) for name in names)
    parts = [Negate(Equal(variables[i], variables[j]))
             for i in range(n) for j in range(i + 1, n)]
    parts.append(Forall("u", "A", Disjoin(tuple(
        Equal(Variable("u"), variable) for variable in variables))))
    for left in range(n):
        for right in range(n):
            atom = Predicate("R", (variables[left], variables[right]))
            parts.append(atom if (left, right) in relation else Negate(atom))
    for index, value in enumerate(pointed):
        parts.append(Equal(Variable(f"x{index}"), variables[value]))
    formula = Conjoin(tuple(parts))
    for name in reversed(names):
        formula = Exists(name, "A", formula)
    return formula


def mask_from_values(values: tuple, selected_values: frozenset) -> int:
    return sum(1 << index for index, value in enumerate(values)
               if value in selected_values)


def transform_relation_mask(values: tuple, mask: int,
                            permutation: tuple[int, ...]) -> int:
    index = {value: i for i, value in enumerate(values)}
    return sum(1 << index[tuple_action(permutation, value)]
               for i, value in enumerate(values) if mask & (1 << i))


def verify_orbit_definability() -> dict:
    stats = {"binary_relation_structures": 0, "tuple_sorts": 0,
             "orbit_formulas": 0, "formula_evaluations": 0,
             "invariant_relation_tables": 0,
             "by_size": []}
    for n in range(1, 4):
        pairs = tuple(product(range(n), repeat=2))
        count = 0
        for relation_mask in range(1 << len(pairs)):
            relation = frozenset(pair for i, pair in enumerate(pairs)
                                 if relation_mask & (1 << i))
            model = relation_structure(n, relation)
            group = automorphisms(n, relation)
            count += 1
            for arity in range(3):
                tuples = tuple(product(range(n), repeat=arity))
                actions = tuple((lambda value, g=g: tuple_action(g, value))
                                for g in group)
                tuple_orbits = orbits(tuples, actions)
                masks = []
                for orbit in tuple_orbits:
                    formula = orbit_formula(n, relation, min(orbit))
                    context = {f"x{i}": "A" for i in range(arity)}
                    validate_formula(model, formula, context)
                    satisfying = frozenset(
                        values for values in tuples
                        if evaluate_unchecked(model, formula,
                            {f"x{i}": values[i] for i in range(arity)}))
                    assert satisfying == orbit
                    masks.append(mask_from_values(tuples, satisfying))
                    stats["orbit_formulas"] += 1
                    stats["formula_evaluations"] += len(tuples)
                orbit_unions = {0}
                for mask in masks:
                    orbit_unions |= {current | mask for current in tuple(orbit_unions)}
                independently_invariant = {
                    mask for mask in range(1 << len(tuples))
                    if all(transform_relation_mask(tuples, mask, g) == mask
                           for g in group)
                }
                assert orbit_unions == independently_invariant
                stats["invariant_relation_tables"] += len(orbit_unions)
                stats["tuple_sorts"] += 1
        stats["binary_relation_structures"] += count
        stats["by_size"].append({"elements": n, "structures": count})
    return stats


def verify_uniform_formula_method() -> dict:
    stats = {"unary_algebra_relation_sources": 0,
             "uniform_property_formula_checks": 0,
             "uniform_evaluation_witness_checks": 0,
             "multisorted_and_constant_checks": 0}
    x, y = Variable("x"), Variable("y")
    property_formula = Forall("x", "A", Forall("y", "A", Disjoin((
        Negate(Predicate("R", (x, y))),
        Predicate("R", (Application("f", (x,)), Application("f", (y,)))),
    ))))
    evaluation_formula = Equal(Application("f", (x,)), y)
    for n in range(1, 4):
        pairs = tuple(product(range(n), repeat=2))
        for relation_mask in range(1 << len(pairs)):
            relation = frozenset(pair for i, pair in enumerate(pairs)
                                 if relation_mask & (1 << i))
            for function_values in product(range(n), repeat=n):
                model = relation_structure(n, relation)
                model.functions["f"] = FunctionTable(
                    ("A",), "A", {(i,): function_values[i] for i in range(n)})
                validate_structure(model)
                direct = all((function_values[a], function_values[b]) in relation
                             for a, b in relation)
                assert evaluate(model, property_formula, {}, {}) == direct
                stats["uniform_property_formula_checks"] += 1
                for value in range(n):
                    answers = all_solutions(model, evaluation_formula,
                        {"x": value}, {"x": "A"}, (("y", "A"),))
                    assert answers == frozenset({(function_values[value],)})
                    stats["uniform_evaluation_witness_checks"] += 1
                stats["unary_algebra_relation_sources"] += 1
    model = Structure(
        {"A": (0, 1), "B": ("u", "v")},
        {"f": FunctionTable(("A",), "B", {(0,): "u", (1,): "v"}),
         "c": FunctionTable((), "A", {(): 1})},
        {"P": RelationTable(("B",), frozenset({("v",)}))},
    )
    validate_structure(model)
    assert evaluate(model, Predicate("P", (Application("f", (
        Application("c", ()),)),)), {}, {})
    assert all_solutions(model, Predicate("P", (Application("f", (x,)),)),
                         {}, {}, (("x", "A"),)) == frozenset({(1,)})
    stats["multisorted_and_constant_checks"] += 2
    try:
        validate_formula(model, Equal(x, y), {"x": "A", "y": "B"})
    except TypeError:
        stats["multisorted_and_constant_checks"] += 1
    else:
        raise AssertionError("Ill-sorted equality was not rejected")
    return stats


def safe_sets(n: int, output_count: int, relation_mask: int,
              observation: tuple[int, ...], report_count: int):
    result = {}
    for report in range(report_count):
        fiber = tuple(x for x in range(n) if observation[x] == report)
        if fiber:
            result[report] = frozenset(
                y for y in range(output_count)
                if all(relation_mask & (1 << (x * output_count + y)) for x in fiber))
    return result


def verify_all_typed_boundaries() -> dict:
    stats = {"typed_observation_maps": 0, "contract_boundary_pairs": 0,
             "correct_selector_functions": 0,
             "boundary_recoding_checks": 0,
             "bijective_boundary_decoders": 0,
             "nonidentity_boundaries_reject_literal_return": 0}
    for n in range(1, 4):
        for report_count in range(1, 4):
            observations = tuple(product(range(report_count), repeat=n))
            stats["typed_observation_maps"] += len(observations)
            for output_count in range(1, 4):
                selectors = tuple(product(range(output_count), repeat=report_count))
                for relation_mask in range(1 << (n * output_count)):
                    for observation in observations:
                        safe = safe_sets(n, output_count, relation_mask,
                                         observation, report_count)
                        correct = tuple(selector for selector in selectors
                            if all(relation_mask & (1 << (
                                x * output_count + selector[observation[x]]))
                                for x in range(n)))
                        assert bool(correct) == all(safe.values())
                        expected_count = prod(len(safe[b]) for b in safe)
                        expected_count *= output_count ** (report_count - len(safe))
                        assert len(correct) == expected_count
                        stats["contract_boundary_pairs"] += 1
                        stats["correct_selector_functions"] += len(correct)
                        for recoding in permutations(range(report_count)):
                            recoded = tuple(recoding[report] for report in observation)
                            recoded_safe = safe_sets(n, output_count, relation_mask,
                                                    recoded, report_count)
                            assert all(recoded_safe[recoding[b]] == safe[b]
                                       for b in safe)
                            stats["boundary_recoding_checks"] += 1
        for encoding in permutations(range(n)):
            inverse = tuple(encoding.index(value) for value in range(n))
            assert all(inverse[encoding[x]] == x for x in range(n))
            stats["bijective_boundary_decoders"] += 1
            if encoding != tuple(range(n)):
                assert any(encoding[x] != x for x in range(n))
                stats["nonidentity_boundaries_reject_literal_return"] += 1
    return stats


def all_subgroups(n: int):
    full = tuple(permutations(range(n)))
    identity = tuple(range(n))
    for mask in range(1 << len(full)):
        group = frozenset(g for index, g in enumerate(full) if mask & (1 << index))
        if identity in group and all(permutation_compose(g, h) in group
                                     for g in group for h in group):
            yield tuple(sorted(group))


def quotient_action(group: tuple, observation: tuple[int, ...], reports: int):
    if set(observation) != set(range(reports)):
        return None
    induced = []
    for permutation in group:
        action = []
        for report in range(reports):
            images = {observation[permutation[x]] for x in range(len(observation))
                      if observation[x] == report}
            if len(images) != 1:
                return None
            action.append(next(iter(images)))
        assert sorted(action) == list(range(reports))
        induced.append(tuple(action))
    return tuple(induced)


def verify_natural_selectors() -> dict:
    stats = {"permutation_subgroups": 0, "equivariant_typed_boundaries": 0,
             "invariant_contract_boundary_pairs": 0,
             "equivariant_selector_functions": 0,
             "safe_nonempty_but_no_natural_selector": 0,
             "by_size": []}
    for n in range(1, 4):
        pairs = tuple(product(range(n), repeat=2))
        groups = tuple(all_subgroups(n))
        stats["permutation_subgroups"] += len(groups)
        stats["by_size"].append({"elements": n, "subgroups": len(groups)})
        for group in groups:
            invariant_relations = tuple(mask for mask in range(1 << (n * n))
                if all(transform_relation_mask(pairs, mask, g) == mask for g in group))
            for reports in range(1, n + 1):
                for observation in product(range(reports), repeat=n):
                    induced = quotient_action(group, observation, reports)
                    if induced is None:
                        continue
                    stats["equivariant_typed_boundaries"] += 1
                    report_orbits = orbits(tuple(range(reports)), tuple(
                        (lambda b, action=action: action[b]) for action in induced))
                    for mask in invariant_relations:
                        safe = safe_sets(n, n, mask, observation, reports)
                        fixed_safe = {}
                        for b in range(reports):
                            stabilizer = tuple(g for g, action in zip(group, induced)
                                               if action[b] == b)
                            fixed_safe[b] = frozenset(y for y in safe[b]
                                if all(g[y] == y for g in stabilizer))
                        for g, action in zip(group, induced):
                            assert all(frozenset(g[y] for y in safe[b]) == safe[action[b]]
                                       for b in range(reports))
                            assert all(bool(fixed_safe[b]) == bool(fixed_safe[action[b]])
                                       for b in range(reports))
                        correct = []
                        for selector in product(range(n), repeat=reports):
                            sound = all(selector[b] in safe[b] for b in range(reports))
                            natural = all(selector[action[b]] == g[selector[b]]
                                          for g, action in zip(group, induced)
                                          for b in range(reports))
                            if sound and natural:
                                correct.append(selector)
                        expected_count = prod(len(fixed_safe[min(orbit)])
                                              for orbit in report_orbits)
                        assert len(correct) == expected_count
                        assert bool(correct) == all(fixed_safe.values())
                        stats["invariant_contract_boundary_pairs"] += 1
                        stats["equivariant_selector_functions"] += len(correct)
                        if all(safe.values()) and not correct:
                            stats["safe_nonempty_but_no_natural_selector"] += 1
    return stats


def closure_table(n: int, rules: tuple[tuple[int, int], ...]):
    values = []
    for support in range(1 << n):
        state = support
        while True:
            previous = state
            for body, head in rules:
                if body & state == body:
                    state |= 1 << head
            if state == previous:
                break
        values.append(state)
    return tuple(values)


def image_mask(mask: int, mapping: tuple[int, ...]):
    result = 0
    for source in range(len(mapping)):
        if mask & (1 << source):
            result |= 1 << mapping[source]
    return result


def verify_collection_maps() -> dict:
    sources = []
    for n in range(3):
        rules = tuple((support, head) for support in range(1 << n)
                      for head in range(n) if not support & (1 << head))
        closures = {closure_table(n, tuple(rule for i, rule in enumerate(rules)
                                           if mask & (1 << i)))
                    for mask in range(1 << len(rules))}
        sources.extend((n, closure) for closure in sorted(closures))
    morphisms = []
    checked_maps = 0
    for i, (n, source) in enumerate(sources):
        for j, (m, target) in enumerate(sources):
            target_models = tuple(k for k in range(1 << m) if target[k] == k)
            for mapping in product(range(m), repeat=n):
                consequence_preserving = all(
                    image_mask(source[support], mapping) & target[image_mask(support, mapping)]
                    == image_mask(source[support], mapping)
                    for support in range(1 << n))
                pullback_preserving = True
                for model in target_models:
                    preimage = sum(1 << a for a in range(n)
                                   if model & (1 << mapping[a]))
                    if source[preimage] != preimage:
                        pullback_preserving = False
                        break
                assert consequence_preserving == pullback_preserving
                checked_maps += 1
                if consequence_preserving:
                    morphisms.append((i, j, mapping))
    morphism_set = set(morphisms)
    for i, (n, _) in enumerate(sources):
        assert (i, i, tuple(range(n))) in morphism_set
    compositions = 0
    distinct_arrow_pairs = 0
    for i, j, first in morphisms:
        for middle, k, second in morphisms:
            if j == middle:
                composite = tuple(second[first[a]] for a in range(len(first)))
                assert (i, k, composite) in morphism_set
                compositions += 1
            if i == middle and j == k and first != second:
                assert any(first[a] != second[a] for a in range(len(first)))
                distinct_arrow_pairs += 1
    return {"finite_horn_sources": len(sources),
            "sorted_atom_maps_tested": checked_maps,
            "consequence_preserving_maps": len(morphisms),
            "compositions_checked": compositions,
            "ordered_distinct_parallel_map_pairs_separated": distinct_arrow_pairs}


def main() -> None:
    result = {
        "status": "all assertions passed",
        "scope": "Finite checks do not prove universal theorems or automaticity.",
        "orbit_definability": verify_orbit_definability(),
        "uniform_formula_method": verify_uniform_formula_method(),
        "typed_boundaries": verify_all_typed_boundaries(),
        "natural_selectors": verify_natural_selectors(),
        "collection_relationships": verify_collection_maps(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
