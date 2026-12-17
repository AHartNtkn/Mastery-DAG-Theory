#!/usr/bin/env python3
"""Check a source-generated finite relational query calculus.

The calculus starts with the source's atomic relation tables and optionally
equality.  Boolean closure is represented exactly by a partition of each
finite assignment context.  Typed substitution and existential projection
refine those partitions until a fixed point.  No method is credited routine.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations, product
import json


@dataclass(frozen=True)
class Relation:
    sorts: tuple[str, ...]
    tuples: frozenset[tuple]


@dataclass
class Model:
    domains: dict[str, tuple]
    relations: dict[str, Relation]


def normalize(values):
    names = {}
    result = []
    for value in values:
        if value not in names:
            names[value] = len(names)
        result.append(names[value])
    return tuple(result)


def eval_formula(model: Model, formula, values: dict, sorts: dict) -> bool:
    kind = formula[0]
    if kind == "true":
        return True
    if kind == "false":
        return False
    if kind == "eq":
        left, right = formula[1:]
        if sorts[left] != sorts[right]:
            raise TypeError("Equality operands have different sorts")
        return values[left] == values[right]
    if kind == "atom":
        symbol, variables = formula[1:]
        relation = model.relations[symbol]
        if tuple(sorts[name] for name in variables) != relation.sorts:
            raise TypeError("Relation arguments have incorrect sorts")
        return tuple(values[name] for name in variables) in relation.tuples
    if kind == "not":
        return not eval_formula(model, formula[1], values, sorts)
    if kind == "and":
        return all(eval_formula(model, body, values, sorts) for body in formula[1])
    if kind == "or":
        return any(eval_formula(model, body, values, sorts) for body in formula[1])
    if kind in ("exists", "forall"):
        name, sort, body = formula[1:]
        if sort not in model.domains:
            raise TypeError("Unknown quantifier sort")
        extended_values = dict(values)
        extended_sorts = dict(sorts)
        extended_sorts[name] = sort
        reports = []
        for value in model.domains[sort]:
            extended_values[name] = value
            reports.append(eval_formula(model, body, extended_values, extended_sorts))
        return any(reports) if kind == "exists" else all(reports)
    raise TypeError("Unknown formula constructor")


class QueryCalculus:
    def __init__(self, models: tuple[Model, ...], budgets: dict[str, int]):
        if not models:
            raise ValueError("The source family must be nonempty")
        self.models = models
        self.sort_names = tuple(budgets)
        self.contexts = tuple(
            tuple(sort for sort, count in zip(self.sort_names, counts)
                  for _ in range(count))
            for counts in product(*(range(budgets[sort] + 1)
                                    for sort in self.sort_names)))
        self.states = {}
        self.indices = {}
        for context in self.contexts:
            states = tuple((model_index, assignment)
                           for model_index, model in enumerate(models)
                           for assignment in product(*(model.domains[sort]
                                                       for sort in context)))
            self.states[context] = states
            self.indices[context] = {state: index for index, state in enumerate(states)}
        self.atomic_without_equality = {}
        self.atomic_with_equality = {}
        reference_signature = {
            name: relation.sorts for name, relation in models[0].relations.items()}
        for model in models:
            if {name: relation.sorts for name, relation in model.relations.items()
                } != reference_signature:
                raise TypeError("All models must have the same typed signature")
        for context in self.contexts:
            atoms = []
            for name, argument_sorts in reference_signature.items():
                positions = tuple(tuple(i for i, sort in enumerate(context)
                                        if sort == required)
                                  for required in argument_sorts)
                for arguments in product(*positions):
                    atoms.append((name, arguments))
            without = []
            with_equality = []
            equality_positions = tuple((i, j) for i in range(len(context))
                                       for j in range(i + 1, len(context))
                                       if context[i] == context[j])
            for model_index, assignment in self.states[context]:
                model = models[model_index]
                labels = tuple(tuple(assignment[i] for i in arguments)
                               in model.relations[name].tuples
                               for name, arguments in atoms)
                without.append(labels)
                with_equality.append(labels + tuple(assignment[i] == assignment[j]
                                                     for i, j in equality_positions))
            self.atomic_without_equality[context] = normalize(without)
            self.atomic_with_equality[context] = normalize(with_equality)
        self.substitutions = []
        for source_context in self.contexts:
            for target_context in self.contexts:
                choices = tuple(tuple(i for i, sort in enumerate(target_context)
                                      if sort == required)
                                for required in source_context)
                observed_maps = set()
                for substitution in product(*choices):
                    mapping = tuple(self.indices[source_context][(
                        model_index,
                        tuple(assignment[i] for i in substitution))]
                        for model_index, assignment in self.states[target_context])
                    if mapping not in observed_maps:
                        observed_maps.add(mapping)
                        self.substitutions.append(
                            (source_context, target_context, mapping))
        self.projections = []
        for source_context in self.contexts:
            for removed in range(len(source_context)):
                target_context = source_context[:removed] + source_context[removed + 1:]
                fibers = [[] for _ in self.states[target_context]]
                for source_index, (model_index, assignment) in enumerate(
                        self.states[source_context]):
                    target_assignment = assignment[:removed] + assignment[removed + 1:]
                    target_index = self.indices[target_context][(
                        model_index, target_assignment)]
                    fibers[target_index].append(source_index)
                self.projections.append((source_context, target_context,
                                         tuple(tuple(fiber) for fiber in fibers)))

    def generate(self, equality: bool = True, existential: bool = True):
        initial = (self.atomic_with_equality if equality
                   else self.atomic_without_equality)
        labels = dict(initial)
        rounds = 0
        refinements = 0
        while True:
            changed = False
            rounds += 1
            for source_context, target_context, mapping in self.substitutions:
                source_labels = labels[source_context]
                target_labels = labels[target_context]
                refined = normalize((target_labels[i], source_labels[source_index])
                                    for i, source_index in enumerate(mapping))
                if refined != target_labels:
                    assert len(set(refined)) > len(set(target_labels))
                    labels[target_context] = refined
                    changed = True
                    refinements += 1
            if existential:
                for source_context, target_context, fibers in self.projections:
                    source_labels = labels[source_context]
                    target_labels = labels[target_context]
                    refined = normalize((target_labels[i], frozenset(
                        source_labels[source_index] for source_index in fiber))
                        for i, fiber in enumerate(fibers))
                    if refined != target_labels:
                        assert len(set(refined)) > len(set(target_labels))
                        labels[target_context] = refined
                        changed = True
                        refinements += 1
            if not changed:
                return labels, {"rounds": rounds, "refinements": refinements}

    def formula_truth(self, context: tuple[str, ...], formula,
                      variable_names: tuple[str, ...]):
        if len(context) != len(variable_names):
            raise TypeError("Variable context mismatch")
        sorts = dict(zip(variable_names, context))
        return tuple(eval_formula(self.models[model_index], formula,
                                  dict(zip(variable_names, assignment)), sorts)
                     for model_index, assignment in self.states[context])


def expressible(labels: tuple[int, ...], truth: tuple[bool, ...]) -> bool:
    observed = {}
    for label, value in zip(labels, truth):
        if label in observed and observed[label] != value:
            return False
        observed[label] = value
    return True


def separator(labels: tuple[int, ...], truth: tuple[bool, ...]):
    for left in range(len(labels)):
        for right in range(left + 1, len(labels)):
            if labels[left] == labels[right] and truth[left] != truth[right]:
                return left, right
    return None


def relation_model(n: int, extension: frozenset[tuple]) -> Model:
    return Model({"A": tuple(range(n))},
                 {"R": Relation(("A", "A"), extension)})


def isomorphisms(left: Model, right: Model):
    sorts = tuple(left.domains)
    if any(len(left.domains[sort]) != len(right.domains[sort]) for sort in sorts):
        return
    permutation_choices = tuple(tuple(permutations(right.domains[sort])) for sort in sorts)
    for choices in product(*permutation_choices):
        maps = {sort: dict(zip(left.domains[sort], values))
                for sort, values in zip(sorts, choices)}
        if all(frozenset(tuple(maps[sort][value] for sort, value in zip(relation.sorts, row))
                         for row in relation.tuples)
               == right.relations[name].tuples
               for name, relation in left.relations.items()):
            yield maps


def pointed_isomorphism_partition(calculus: QueryCalculus, context: tuple[str, ...]):
    states = calculus.states[context]
    parent = list(range(len(states)))

    def root(index):
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    for source_index, source in enumerate(calculus.models):
        for target_index, target in enumerate(calculus.models):
            for mapping in isomorphisms(source, target):
                for index, (model_index, assignment) in enumerate(states):
                    if model_index != source_index:
                        continue
                    image = tuple(mapping[sort][value]
                                  for sort, value in zip(context, assignment))
                    other = calculus.indices[context][(target_index, image)]
                    parent[root(index)] = root(other)
    return normalize(root(i) for i in range(len(states)))


def complete_pointed_diagram(model: Model, context: tuple[str, ...], assignment: tuple):
    names = {sort: {value: f"z_{sort}_{index}" for index, value in enumerate(domain)}
             for sort, domain in model.domains.items()}
    clauses = []
    bound_variables = []
    for sort, domain in model.domains.items():
        variables = tuple(names[sort][value] for value in domain)
        bound_variables.extend((variable, sort) for variable in variables)
        clauses.extend(("not", ("eq", variables[i], variables[j]))
                       for i in range(len(variables))
                       for j in range(i + 1, len(variables)))
        spare = f"u_{sort}"
        clauses.append(("forall", spare, sort,
                        ("or", tuple(("eq", spare, variable) for variable in variables))))
    for symbol, relation in model.relations.items():
        for row in product(*(model.domains[sort] for sort in relation.sorts)):
            atom = ("atom", symbol,
                    tuple(names[sort][value] for sort, value in zip(relation.sorts, row)))
            clauses.append(atom if row in relation.tuples else ("not", atom))
    clauses.extend(("eq", f"x{index}", names[sort][value])
                   for index, (sort, value) in enumerate(zip(context, assignment)))
    formula = ("and", tuple(clauses))
    for variable, sort in reversed(bound_variables):
        formula = ("exists", variable, sort, formula)
    return formula


def verify_individual_sources() -> dict:
    stats = {"sources": 0, "query_contexts": 0,
             "full_queries_match_pointed_orbits": 0,
             "no_existential_same_query_algebra": 0,
             "no_existential_strict_loss": 0,
             "no_equality_same_query_algebra": 0,
             "no_equality_strict_loss": 0}
    for n in range(1, 3):
        pairs = tuple(product(range(n), repeat=2))
        for mask in range(1 << len(pairs)):
            relation = frozenset(pair for i, pair in enumerate(pairs)
                                 if mask & (1 << i))
            model = relation_model(n, relation)
            calculus = QueryCalculus((model,), {"A": n + 3})
            full, _ = calculus.generate()
            no_exists, _ = calculus.generate(existential=False)
            no_equal, _ = calculus.generate(equality=False)
            exists_same = True
            equality_same = True
            for arity in range(3):
                context = ("A",) * arity
                expected = pointed_isomorphism_partition(calculus, context)
                assert full[context] == expected
                exists_same &= no_exists[context] == full[context]
                equality_same &= no_equal[context] == full[context]
                stats["query_contexts"] += 1
                stats["full_queries_match_pointed_orbits"] += 1
            stats["sources"] += 1
            stats["no_existential_same_query_algebra"] += int(exists_same)
            stats["no_existential_strict_loss"] += int(not exists_same)
            stats["no_equality_same_query_algebra"] += int(equality_same)
            stats["no_equality_strict_loss"] += int(not equality_same)
    return stats


def verify_uniform_family() -> dict:
    models = []
    for n in range(1, 3):
        pairs = tuple(product(range(n), repeat=2))
        for mask in range(1 << len(pairs)):
            relation = frozenset(pair for i, pair in enumerate(pairs)
                                 if mask & (1 << i))
            models.append(relation_model(n, relation))
    calculus = QueryCalculus(tuple(models), {"A": 5})
    full, full_run = calculus.generate()
    no_exists, no_exists_run = calculus.generate(existential=False)
    classifications = []
    uniform_formula_certificates = 0
    uniform_formula_evaluations = 0
    for arity in range(3):
        context = ("A",) * arity
        assert full[context] == pointed_isomorphism_partition(calculus, context)
        for label in sorted(set(full[context])):
            representative_index = full[context].index(label)
            model_index, assignment = calculus.states[context][representative_index]
            formula = complete_pointed_diagram(models[model_index], context, assignment)
            truth = calculus.formula_truth(context, formula,
                                            tuple(f"x{i}" for i in range(arity)))
            assert truth == tuple(value == label for value in full[context])
            uniform_formula_certificates += 1
            uniform_formula_evaluations += len(truth)
        classifications.append({
            "free_variables": arity,
            "source_assignment_pairs": len(calculus.states[context]),
            "full_query_atoms": len(set(full[context])),
            "without_existential_query_atoms": len(set(no_exists[context])),
        })
    return {"sources": len(models), "variable_budget": 5,
            "assignment_states_across_contexts": sum(map(len, calculus.states.values())),
            "typed_substitution_maps": len(calculus.substitutions),
            "typed_existential_projections": len(calculus.projections),
            "uniform_formula_certificates": uniform_formula_certificates,
            "uniform_formula_evaluations_across_family": uniform_formula_evaluations,
            "full_closure": full_run,
            "quantifier_free_closure": no_exists_run,
            "query_contexts": classifications}


def verify_omission_witnesses() -> dict:
    recognition = ("exists", "y", "A", ("atom", "R", ("x", "y")))
    asymmetric = relation_model(2, frozenset({(0, 1)}))
    calculus = QueryCalculus((asymmetric,), {"A": 5})
    full, _ = calculus.generate()
    no_exists, _ = calculus.generate(existential=False)
    truth = calculus.formula_truth(("A",), recognition, ("x",))
    assert truth == (True, False)
    assert expressible(full[("A",)], truth)
    assert not expressible(no_exists[("A",)], truth)
    witness = separator(no_exists[("A",)], truth)
    assert witness is not None

    empty = relation_model(2, frozenset())
    empty_calculus = QueryCalculus((empty,), {"A": 5})
    full_empty, _ = empty_calculus.generate()
    no_equal_empty, _ = empty_calculus.generate(equality=False)
    equality = ("eq", "x", "y")
    equality_truth = empty_calculus.formula_truth(("A", "A"), equality, ("x", "y"))
    assert expressible(full_empty[("A", "A")], equality_truth)
    assert not expressible(no_equal_empty[("A", "A")], equality_truth)
    equality_witness = separator(no_equal_empty[("A", "A")], equality_truth)
    assert equality_witness is not None

    diagonal = relation_model(2, frozenset({(0, 0), (1, 1)}))
    diagonal_calculus = QueryCalculus((diagonal,), {"A": 5})
    diagonal_full, _ = diagonal_calculus.generate()
    diagonal_no_equal, _ = diagonal_calculus.generate(equality=False)
    assert all(diagonal_full[("A",) * arity] == diagonal_no_equal[("A",) * arity]
               for arity in range(3))
    replacement = ("atom", "R", ("x", "y"))
    assert diagonal_calculus.formula_truth(("A", "A"), equality, ("x", "y")) == (
        diagonal_calculus.formula_truth(("A", "A"), replacement, ("x", "y")))
    return {
        "missing_recognition_query": {
            "source_relation": [[0, 1]],
            "formula": "exists y:A. R(x,y)",
            "query_values": list(truth),
            "reduct_identifies_inputs": list(witness),
        },
        "missing_identity_query": {
            "source_relation": [],
            "formula": "x = y",
            "query_values": list(equality_truth),
            "reduct_identifies_assignments": [
                list(empty_calculus.states[("A", "A")][index][1])
                for index in equality_witness],
        },
        "deleted_equality_name_without_loss": {
            "source_relation": [[0, 0], [1, 1]],
            "replacement_formula": "R(x,y)",
            "query_arities_with_equal_generated_algebras": [0, 1, 2],
        },
    }


def verify_typed_slots() -> dict:
    model = Model({"A": (0, 1), "B": ("p", "q")},
                  {"R": Relation(("A", "B"), frozenset({(0, "p")}))})
    calculus = QueryCalculus((model,), {"A": 1, "B": 1})
    full, _ = calculus.generate()
    no_exists, _ = calculus.generate(existential=False)
    formula = ("exists", "y", "B", ("atom", "R", ("x", "y")))
    truth = calculus.formula_truth(("A",), formula, ("x",))
    assert truth == (True, False)
    assert expressible(full[("A",)], truth)
    assert not expressible(no_exists[("A",)], truth)
    assert not any(source == ("A",) and target == ("B",)
                   for source, target, _ in calculus.substitutions)
    assert not any(source == ("B",) and target == ("A",)
                   for source, target, _ in calculus.substitutions)
    try:
        eval_formula(model, ("eq", "x", "y"), {"x": 0, "y": "p"},
                     {"x": "A", "y": "B"})
    except TypeError:
        pass
    else:
        raise AssertionError("Ill-sorted equality was accepted")
    return {"contexts": len(calculus.contexts),
            "typed_substitution_maps": len(calculus.substitutions),
            "typed_existential_projections": len(calculus.projections),
            "recognition_query_values": list(truth),
            "cross_sort_variable_substitutions": 0,
            "ill_sorted_equality_rejected": True}


def main():
    result = {
        "status": "all assertions passed",
        "scope": "Finite query coverage; no claim of routine or automatic execution.",
        "individual_sources": verify_individual_sources(),
        "one_uniform_source_family": verify_uniform_family(),
        "exact_omission_witnesses": verify_omission_witnesses(),
        "typed_quantifier_and_substitution_slots": verify_typed_slots(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
