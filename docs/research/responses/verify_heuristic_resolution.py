#!/usr/bin/env python3
"""Finite checks for the heuristic-method resolution; standard library only.

Run: python3 verify_heuristic_resolution.py

The assertions check finite instances.  They do not replace the proofs for
arbitrary presentations, partial maps, or choice families in the report.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations, product
import json


@dataclass(frozen=True)
class Edge:
    name: str
    source: int
    target: int
    body: tuple[str, ...]


@dataclass(frozen=True)
class Path:
    source: int
    word: tuple[str, ...]
    target: int


def all_paths(size: int, edges: tuple[Edge, ...]) -> frozenset[Path]:
    """Enumerate identities and all paths of an increasing typed multigraph."""
    outgoing: list[list[Edge]] = [[] for _ in range(size)]
    for edge in edges:
        assert 0 <= edge.source < edge.target < size
        outgoing[edge.source].append(edge)
    found = {Path(vertex, (), vertex) for vertex in range(size)}

    def extend(source: int, word: tuple[str, ...], current: int) -> None:
        for edge in outgoing[current]:
            new_word = word + (edge.name,)
            found.add(Path(source, new_word, edge.target))
            extend(source, new_word, edge.target)

    for source in range(size):
        extend(source, (), source)
    return frozenset(found)


def concatenate(first: Path, second: Path) -> Path:
    assert first.target == second.source
    return Path(first.source, first.word + second.word, second.target)


def expand(path: Path, definitions: dict[str, tuple[str, ...]]) -> Path:
    """Definitions here have already been flattened to base names."""
    return Path(
        path.source,
        tuple(base for name in path.word for base in definitions[name]),
        path.target,
    )


def supports(
    names: tuple[str, ...], paths: frozenset[Path]
) -> dict[str, frozenset[Path]]:
    return {
        name: frozenset(path for path in paths if name in path.word)
        for name in names
    }


def support_partition(
    table: dict[str, frozenset[Path]],
) -> frozenset[frozenset[str]]:
    grouped: dict[frozenset[Path], set[str]] = {}
    for name, support in table.items():
        if support:
            grouped.setdefault(support, set()).add(name)
    return frozenset(frozenset(group) for group in grouped.values())


def indecomposables(paths: frozenset[Path]) -> frozenset[Path]:
    nonidentities = frozenset(path for path in paths if path.word)
    decomposable: set[Path] = set()
    for first in nonidentities:
        for second in nonidentities:
            if first.target == second.source:
                composite = concatenate(first, second)
                assert composite in paths
                decomposable.add(composite)
    return nonidentities - decomposable


def verify_transparent_macros() -> dict[str, int]:
    counts = {
        "increasing_DAGs_zero_through_four_vertices": 0,
        "base_paths_including_identities": 0,
        "composite_path_macro_extensions": 0,
        "expanded_path_checks": 0,
        "expansion_composition_checks": 0,
        "normalized_support_preimage_checks": 0,
        "indecomposable_generator_checks": 0,
    }
    for size in range(5):
        pairs = tuple((a, b) for a in range(size) for b in range(a + 1, size))
        for mask in range(1 << len(pairs)):
            selected = tuple(pair for index, pair in enumerate(pairs) if mask & (1 << index))
            edges = tuple(
                Edge(f"r{index}", source, target, (f"r{index}",))
                for index, (source, target) in enumerate(selected)
            )
            names = tuple(edge.name for edge in edges)
            paths = all_paths(size, edges)
            nonempty = frozenset(path for path in paths if path.word)
            base_support = supports(names, nonempty)
            base_partition = support_partition(base_support)
            assert base_partition == frozenset(frozenset({name}) for name in names)
            generators = indecomposables(paths)
            expected_generators = frozenset(
                Path(edge.source, (edge.name,), edge.target) for edge in edges
            )
            assert generators == expected_generators
            counts["indecomposable_generator_checks"] += 1
            for body in nonempty:
                if len(body.word) < 2:
                    continue
                macro = Edge("macro", body.source, body.target, body.word)
                enlarged = edges + (macro,)
                definitions = {edge.name: edge.body for edge in enlarged}
                raw_paths = all_paths(size, enlarged)
                raw_nonempty = frozenset(path for path in raw_paths if path.word)
                normalized = {path: expand(path, definitions) for path in raw_paths}
                assert frozenset(normalized.values()) == paths
                assert all(path in paths for path in normalized.values())
                counts["expanded_path_checks"] += len(raw_paths)
                for first in raw_paths:
                    for second in raw_paths:
                        if first.target == second.source:
                            composite = concatenate(first, second)
                            assert composite in raw_paths
                            assert normalized[composite] == concatenate(
                                normalized[first], normalized[second]
                            )
                            counts["expansion_composition_checks"] += 1
                raw_support = supports(names + ("macro",), raw_nonempty)
                assert len(support_partition(raw_support)) == len(base_partition) + 1
                normalized_support = {
                    name: frozenset(
                        path for path in raw_nonempty if name in normalized[path].word
                    )
                    for name in names
                }
                for name in names:
                    expected_preimage = frozenset(
                        path for path in raw_nonempty if normalized[path] in base_support[name]
                    )
                    assert normalized_support[name] == expected_preimage
                    counts["normalized_support_preimage_checks"] += 1
                assert support_partition(normalized_support) == base_partition
                raw_macro = Path(body.source, ("macro",), body.target)
                assert raw_macro in indecomposables(raw_paths)
                quotient_paths = frozenset(normalized.values())
                assert indecomposables(quotient_paths) == generators
                assert normalized[raw_macro] not in indecomposables(quotient_paths)
                counts["indecomposable_generator_checks"] += 1
                counts["composite_path_macro_extensions"] += 1
            counts["increasing_DAGs_zero_through_four_vertices"] += 1
            counts["base_paths_including_identities"] += len(paths)
    assert counts["increasing_DAGs_zero_through_four_vertices"] == 76
    return counts


BOTTOM = -1
PartialMap = tuple[int, ...]


@lru_cache(maxsize=None)
def partial_maps(source_size: int, target_size: int) -> tuple[PartialMap, ...]:
    return tuple(product(range(BOTTOM, target_size), repeat=source_size))


def sequential(first: PartialMap, second: PartialMap) -> PartialMap:
    return tuple(BOTTOM if value == BOTTOM else second[value] for value in first)


def run_chain(value: int, methods: tuple[PartialMap, ...]) -> int:
    for method in methods:
        if value == BOTTOM:
            return BOTTOM
        value = method[value]
    return value


def verify_typed_contexts() -> dict[str, int]:
    """Test the stated finite algebra of ALL partial maps on sizes zero to two.

    A context applies a candidate to a named input and composes a partial map
    to a singleton observable set.  Definedness of that result separates any
    two unequal partial maps.  Pre- and postcomposition tests then compare
    the primitive table for a composite with its expanded two-call program.
    """
    counts = {
        "typed_partial_maps": 0,
        "contextual_equivalence_pair_checks": 0,
        "unequal_pairs_with_definedness_separators": 0,
        "expanded_composite_context_checks": 0,
    }
    for source_size in range(3):
        for target_size in range(3):
            maps = partial_maps(source_size, target_size)
            testers = partial_maps(target_size, 1)
            profiles = {
                method: tuple(
                    sequential(method, tester)[argument] != BOTTOM
                    for tester in testers
                    for argument in range(source_size)
                )
                for method in maps
            }
            for first in maps:
                for second in maps:
                    assert (profiles[first] == profiles[second]) == (first == second)
                    if first != second:
                        assert any(a != b for a, b in zip(profiles[first], profiles[second]))
                        counts["unequal_pairs_with_definedness_separators"] += 1
                    counts["contextual_equivalence_pair_checks"] += 1
            counts["typed_partial_maps"] += len(maps)
    for source_size in range(3):
        for middle_size in range(3):
            for target_size in range(3):
                for first in partial_maps(source_size, middle_size):
                    for second in partial_maps(middle_size, target_size):
                        composite = sequential(first, second)
                        assert composite in partial_maps(source_size, target_size)
                        for input_size in range(3):
                            for output_size in range(3):
                                for before in partial_maps(input_size, source_size):
                                    for after in partial_maps(target_size, output_size):
                                        atomic = sequential(sequential(before, composite), after)
                                        expanded = tuple(
                                            run_chain(argument, (before, first, second, after))
                                            for argument in range(input_size)
                                        )
                                        assert atomic == expanded
                                        counts["expanded_composite_context_checks"] += 1
    return counts


def all_relations(left_size: int, right_size: int) -> tuple[frozenset[tuple[int, int]], ...]:
    pairs = tuple(product(range(left_size), range(right_size)))
    return tuple(
        frozenset(pair for index, pair in enumerate(pairs) if mask & (1 << index))
        for mask in range(1 << len(pairs))
    )


def all_subsets(size: int) -> tuple[frozenset[int], ...]:
    return tuple(
        frozenset(value for value in range(size) if mask & (1 << value))
        for mask in range(1 << size)
    )


def domain(method: PartialMap) -> frozenset[int]:
    return frozenset(index for index, value in enumerate(method) if value != BOTTOM)


def realizations(
    size: int, admitted: frozenset[int], relation: frozenset[tuple[int, int]]
) -> tuple[PartialMap, ...]:
    return tuple(
        method
        for method in partial_maps(size, size)
        if domain(method) == admitted
        and all((argument, method[argument]) in relation for argument in admitted)
    )


def verify_choice_composition() -> dict[str, object]:
    """Every admissible selector is derived from the supplied finite relations."""
    size = 2
    counts = {
        "feasible_contract_pairs": 0,
        "realization_pairs": 0,
        "universal_composition_guard_checks": 0,
    }
    contracts = tuple(
        (admitted, relation, methods)
        for admitted in all_subsets(size)
        for relation in all_relations(size, size)
        if (methods := realizations(size, admitted, relation))
    )
    for first_domain, first_relation, first_methods in contracts:
        for second_domain, second_relation, second_methods in contracts:
            universal_guard = all(
                target in second_domain
                for source, target in first_relation
                if source in first_domain
            )
            all_composites_total_on_first_domain = True
            for first in first_methods:
                for second in second_methods:
                    composite = sequential(first, second)
                    expected_domain = frozenset(
                        argument
                        for argument in first_domain
                        if first[argument] in second_domain
                    )
                    assert domain(composite) == expected_domain
                    if domain(composite) != first_domain:
                        all_composites_total_on_first_domain = False
                    for argument in domain(composite):
                        value = composite[argument]
                        assert any(
                            (argument, middle) in first_relation
                            and (middle, value) in second_relation
                            for middle in range(size)
                        )
                    counts["realization_pairs"] += 1
            assert all_composites_total_on_first_domain == universal_guard
            counts["universal_composition_guard_checks"] += 1
            counts["feasible_contract_pairs"] += 1
    first_relation = frozenset({(0, 0), (0, 1)})
    first_domain = frozenset({0})
    second_relation = frozenset({(0, 0)})
    second_domain = frozenset({0})
    first_methods = realizations(size, first_domain, first_relation)
    second_methods = realizations(size, second_domain, second_relation)
    assert len(first_methods) == 2 and len(second_methods) == 1
    possible_domains = {
        domain(sequential(first, second))
        for first in first_methods
        for second in second_methods
    }
    assert possible_domains == {frozenset(), frozenset({0})}
    return {
        **counts,
        "witness": {
            "first_allowed_outputs_at_input_0": [0, 1],
            "second_admitted_inputs": [0],
            "possible_composite_domains": [[], [0]],
        },
    }


def verify_selector_symmetry() -> dict[str, object]:
    assignments = tuple(product(range(2), repeat=2))
    satisfies = lambda pair: (pair[0] + pair[1]) % 2 == 1
    swap = lambda pair: (pair[1], pair[0])
    assert all(satisfies(pair) == satisfies(swap(pair)) for pair in assignments)
    solutions = frozenset(pair for pair in assignments if satisfies(pair))
    assert solutions == frozenset({(0, 1), (1, 0)})
    assert frozenset(swap(pair) for pair in solutions) == solutions
    fixed_choices = frozenset(pair for pair in solutions if swap(pair) == pair)
    assert not fixed_choices
    return {
        "theory": "F_2",
        "task": "x + y = 1",
        "admissible_witnesses": [list(pair) for pair in sorted(solutions)],
        "fixed_witnesses_under_variable_swap": len(fixed_choices),
        "solution_family_is_invariant": True,
    }


class ProofError(ValueError):
    """A supplied term, premise, or proof certificate failed checking."""


@dataclass(frozen=True)
class FiniteMonoid:
    name: str
    table: tuple[tuple[int, ...], ...]
    identity: int

    def properties(self) -> dict[str, bool]:
        size = len(self.table)
        if not size or not 0 <= self.identity < size:
            raise ProofError("The structure needs a nonempty domain and a named identity.")
        if any(len(row) != size for row in self.table):
            raise ProofError("The operation table must be square.")
        if any(not 0 <= entry < size for row in self.table for entry in row):
            raise ProofError("Every table result must name a supplied element.")
        return {
            "associative": all(
                self.table[self.table[a][b]][c] == self.table[a][self.table[b][c]]
                for a, b, c in product(range(size), repeat=3)
            ),
            "identity": all(
                self.table[self.identity][a] == a == self.table[a][self.identity]
                for a in range(size)
            ),
            "left_cancellative": all(
                self.table[a][x] != self.table[a][y] or x == y
                for a, x, y in product(range(size), repeat=3)
            ),
        }


@dataclass(frozen=True)
class Variable:
    name: str


@dataclass(frozen=True)
class Element:
    index: int


@dataclass(frozen=True)
class Sum:
    left: Term
    right: Term


Term = Variable | Element | Sum


@dataclass(frozen=True)
class Equation:
    left: Term
    right: Term


@dataclass(frozen=True)
class Hypothesis:
    index: int


@dataclass(frozen=True)
class Reflexivity:
    term: Term


@dataclass(frozen=True)
class TableEquality:
    left: int
    right: int
    result: int


@dataclass(frozen=True)
class AddOnLeft:
    prefix: Term
    premise: Proof


@dataclass(frozen=True)
class CancelLeft:
    prefix: Term
    left: Term
    right: Term
    premise: Proof


Proof = Hypothesis | Reflexivity | TableEquality | AddOnLeft | CancelLeft


class EqualityKernel:
    """Check every constructor in this certificate language under assumptions.

    The finite structure is checked once.  Symbolic cancellation then checks a
    law instance and its supplied equality proof; it does not assign values to
    variables or evaluate the two symbolic sums.
    """

    def __init__(self, source: FiniteMonoid) -> None:
        self.source = source
        properties = source.properties()
        if not properties["associative"] or not properties["identity"]:
            raise ProofError("The supplied table is not a monoid.")
        self.left_cancellation_verified = properties["left_cancellative"]

    def check_term(self, term: Term) -> None:
        if isinstance(term, Variable):
            if not term.name:
                raise ProofError("A variable must have a name.")
        elif isinstance(term, Element):
            if not 0 <= term.index < len(self.source.table):
                raise ProofError("An element name lies outside the finite domain.")
        elif isinstance(term, Sum):
            self.check_term(term.left)
            self.check_term(term.right)
        else:
            raise ProofError("Unknown term constructor.")

    def check_equation(self, equation: Equation) -> None:
        self.check_term(equation.left)
        self.check_term(equation.right)

    def check(self, proof: Proof, assumptions: tuple[Equation, ...] = ()) -> Equation:
        if isinstance(proof, Hypothesis):
            if not 0 <= proof.index < len(assumptions):
                raise ProofError("The referenced hypothesis was not supplied.")
            conclusion = assumptions[proof.index]
            self.check_equation(conclusion)
            return conclusion
        if isinstance(proof, Reflexivity):
            self.check_term(proof.term)
            return Equation(proof.term, proof.term)
        if isinstance(proof, TableEquality):
            for index in (proof.left, proof.right, proof.result):
                self.check_term(Element(index))
            if self.source.table[proof.left][proof.right] != proof.result:
                raise ProofError("The claimed ground equality disagrees with the table.")
            return Equation(Sum(Element(proof.left), Element(proof.right)), Element(proof.result))
        if isinstance(proof, AddOnLeft):
            self.check_term(proof.prefix)
            premise = self.check(proof.premise, assumptions)
            return Equation(Sum(proof.prefix, premise.left), Sum(proof.prefix, premise.right))
        if isinstance(proof, CancelLeft):
            if not self.left_cancellation_verified:
                raise ProofError("This source does not verify left cancellation.")
            for term in (proof.prefix, proof.left, proof.right):
                self.check_term(term)
            premise = self.check(proof.premise, assumptions)
            required = Equation(Sum(proof.prefix, proof.left), Sum(proof.prefix, proof.right))
            if premise != required:
                raise ProofError("The supplied proof does not match this cancellation instance.")
            return Equation(proof.left, proof.right)
        raise ProofError("Unknown proof constructor.")


@dataclass(frozen=True)
class EvaluateCall:
    left: int
    right: int


@dataclass(frozen=True)
class CancelCall:
    prefix: Term
    left: Term
    right: Term
    evidence: Proof


@dataclass(frozen=True)
class EvaluationResult:
    value: int
    evidence: Proof


@dataclass(frozen=True)
class CancellationResult:
    evidence: Proof


class GroupedAdditionInterface:
    """The two tagged calls exported by one addition-associated vertex."""

    def __init__(self, source: FiniteMonoid) -> None:
        self.kernel = EqualityKernel(source)
        if not self.kernel.left_cancellation_verified:
            raise ProofError("The grouped cancellative interface requires its verified law.")
        self.numeric_evaluation_calls = 0

    def call(
        self, request: EvaluateCall | CancelCall, assumptions: tuple[Equation, ...] = ()
    ) -> EvaluationResult | CancellationResult:
        if isinstance(request, EvaluateCall):
            self.kernel.check_term(Element(request.left))
            self.kernel.check_term(Element(request.right))
            value = self.kernel.source.table[request.left][request.right]
            self.numeric_evaluation_calls += 1
            certificate = TableEquality(request.left, request.right, value)
            self.kernel.check(certificate)
            return EvaluationResult(value, certificate)
        if isinstance(request, CancelCall):
            certificate = CancelLeft(request.prefix, request.left, request.right, request.evidence)
            self.kernel.check(certificate, assumptions)
            return CancellationResult(certificate)
        raise ProofError("The call must identify an exported typed method port.")


def term_value(term: Term, source: FiniteMonoid, assignment: dict[str, int]) -> int:
    """Independent semantic evaluation used to test certificate soundness."""
    if isinstance(term, Variable):
        return assignment[term.name]
    if isinstance(term, Element):
        return term.index
    if isinstance(term, Sum):
        return source.table[term_value(term.left, source, assignment)][
            term_value(term.right, source, assignment)
        ]
    raise ProofError("Unknown term constructor.")


def equation_holds(equation: Equation, source: FiniteMonoid, assignment: dict[str, int]) -> bool:
    return term_value(equation.left, source, assignment) == term_value(equation.right, source, assignment)


def rename_term(term: Term, renaming: tuple[int, ...]) -> Term:
    if isinstance(term, Variable):
        return term
    if isinstance(term, Element):
        return Element(renaming[term.index])
    if isinstance(term, Sum):
        return Sum(rename_term(term.left, renaming), rename_term(term.right, renaming))
    raise ProofError("Unknown term constructor.")


def rename_proof(proof: Proof, renaming: tuple[int, ...]) -> Proof:
    if isinstance(proof, Hypothesis):
        return proof
    if isinstance(proof, Reflexivity):
        return Reflexivity(rename_term(proof.term, renaming))
    if isinstance(proof, TableEquality):
        return TableEquality(renaming[proof.left], renaming[proof.right], renaming[proof.result])
    if isinstance(proof, AddOnLeft):
        return AddOnLeft(rename_term(proof.prefix, renaming), rename_proof(proof.premise, renaming))
    if isinstance(proof, CancelLeft):
        return CancelLeft(
            rename_term(proof.prefix, renaming),
            rename_term(proof.left, renaming),
            rename_term(proof.right, renaming),
            rename_proof(proof.premise, renaming),
        )
    raise ProofError("Unknown proof constructor.")


def expect_proof_error(action) -> None:
    try:
        action()
    except ProofError:
        return
    raise AssertionError("An invalid certificate or invocation was accepted.")


def verify_grouped_addition_interface() -> dict[str, object]:
    cyclic = tuple(
        FiniteMonoid(f"C_{size}", tuple(tuple((a + b) % size for b in range(size)) for a in range(size)), 0)
        for size in range(1, 5)
    )
    permutations_of_three = tuple(permutations(range(3)))
    permutation_index = {permutation: index for index, permutation in enumerate(permutations_of_three)}
    permutation_group = FiniteMonoid(
        "S_3",
        tuple(
            tuple(permutation_index[tuple(first[second[i]] for i in range(3))] for second in permutations_of_three)
            for first in permutations_of_three
        ),
        permutation_index[(0, 1, 2)],
    )
    assert any(
        permutation_group.table[a][b] != permutation_group.table[b][a]
        for a, b in product(range(6), repeat=2)
    )
    sources = cyclic + (permutation_group,)
    a, x, y = Variable("a"), Variable("x"), Variable("y")
    assumptions = (Equation(Sum(a, x), Sum(a, y)),)
    expected_conclusion = Equation(x, y)
    evaluation_checks = 0
    assignment_checks = 0
    satisfying_assignments = 0
    for source in sources:
        interface = GroupedAdditionInterface(source)
        result = interface.call(CancelCall(a, x, y, Hypothesis(0)), assumptions)
        assert isinstance(result, CancellationResult)
        assert interface.kernel.check(result.evidence, assumptions) == expected_conclusion
        assert interface.numeric_evaluation_calls == 0
        for values in product(range(len(source.table)), repeat=3):
            assignment = dict(zip(("a", "x", "y"), values))
            if equation_holds(assumptions[0], source, assignment):
                assert equation_holds(expected_conclusion, source, assignment)
                satisfying_assignments += 1
            assignment_checks += 1
        for left, right in product(range(len(source.table)), repeat=2):
            evaluated = interface.call(EvaluateCall(left, right))
            assert isinstance(evaluated, EvaluationResult)
            conclusion = interface.kernel.check(evaluated.evidence)
            assert equation_holds(conclusion, source, {})
            assert evaluated.value == source.table[left][right]
            evaluation_checks += 1

    source = cyclic[2]
    interface = GroupedAdditionInterface(source)
    evaluated = interface.call(EvaluateCall(1, 2))
    assert isinstance(evaluated, EvaluationResult) and evaluated.value == 0
    supplied_sum_equality = AddOnLeft(a, evaluated.evidence)
    composite = interface.call(
        CancelCall(a, Sum(Element(1), Element(2)), Element(0), supplied_sum_equality)
    )
    assert isinstance(composite, CancellationResult)
    composite_conclusion = interface.kernel.check(composite.evidence)
    assert composite_conclusion == Equation(Sum(Element(1), Element(2)), Element(0))
    assert interface.numeric_evaluation_calls == 1
    for value in range(3):
        assert equation_holds(composite_conclusion, source, {"a": value})

    relabeling_checks = 0
    for renaming in permutations(range(3)):
        table = [[0] * 3 for _ in range(3)]
        for left, right in product(range(3), repeat=2):
            table[renaming[left]][renaming[right]] = renaming[source.table[left][right]]
        transported = FiniteMonoid("renamed_C_3", tuple(tuple(row) for row in table), renaming[source.identity])
        transported_interface = GroupedAdditionInterface(transported)
        for left, right in product(range(3), repeat=2):
            result = transported_interface.call(EvaluateCall(renaming[left], renaming[right]))
            assert isinstance(result, EvaluationResult)
            assert result.value == renaming[source.table[left][right]]
            relabeling_checks += 1
        transported_proof = rename_proof(composite.evidence, renaming)
        assert transported_interface.kernel.check(transported_proof) == Equation(
            rename_term(composite_conclusion.left, renaming),
            rename_term(composite_conclusion.right, renaming),
        )

    maximum = FiniteMonoid("max_on_0_1", ((0, 1), (1, 1)), 0)
    assert maximum.properties() == {"associative": True, "identity": True, "left_cancellative": False}
    counter_assignment = {"a": 1, "x": 0, "y": 1}
    assert equation_holds(assumptions[0], maximum, counter_assignment)
    assert not equation_holds(expected_conclusion, maximum, counter_assignment)
    invalid_actions = (
        lambda: interface.kernel.check(TableEquality(1, 2, 1)),
        lambda: interface.kernel.check(CancelLeft(a, x, Element(0), Hypothesis(0)), assumptions),
        lambda: interface.kernel.check(Hypothesis(1), assumptions),
        lambda: interface.call(EvaluateCall(3, 0)),
        lambda: EqualityKernel(maximum).check(CancelLeft(a, x, y, Hypothesis(0)), assumptions),
        lambda: GroupedAdditionInterface(maximum),
    )
    for action in invalid_actions:
        expect_proof_error(action)
    return {
        "verified_sources": [{"name": item.name, "elements": len(item.table)} for item in sources],
        "ground_evaluation_certificates_checked": evaluation_checks,
        "symbolic_cancellation_assignments_checked": assignment_checks,
        "assignments_satisfying_cancellation_premise": satisfying_assignments,
        "symbolic_cancel_requires_no_value_assignment": True,
        "evaluation_calls_during_symbolic_cancel": 0,
        "typed_composition": "Evaluate(1,2) in C_3; add symbolic a on both sides; cancel a",
        "evaluation_calls_in_that_composition": interface.numeric_evaluation_calls,
        "transported_evaluation_checks": relabeling_checks,
        "rejected_invalid_certificates_or_calls": len(invalid_actions),
        "noncancellative_countermodel": {"operation": "max", "domain": [0, 1], **counter_assignment},
    }


Word = tuple[str, ...]
Training = frozenset[Word]


def work_zero(word: Word, trained: Training) -> int:
    if word in trained:
        return 0
    return sum((letter,) not in trained for letter in word)


def work_one(word: Word, trained: Training) -> int:
    if word in trained:
        return 0
    return sum((letter,) not in trained for letter in word) + int(len(word) >= 2)


def execute_word(word: Word, initial: int) -> int:
    value = initial
    increments = {"a": 1, "b": 2}
    for letter in word:
        value = (value + increments[letter]) % 3
    return value


def verify_automaticity_independence() -> dict[str, object]:
    """Synthetic learning expansions, not estimates of human learning costs."""
    alphabet = ("a", "b")
    trainable = tuple(word for length in (1, 2) for word in product(alphabet, repeat=length))
    methods = ((),) + trainable
    training_sets = tuple(
        frozenset(trainable[index] for index in indices)
        for indices in all_subsets(len(trainable))
    )
    monotonicity_checks = 0
    own_training_checks = 0
    output_checks = 0
    for trained in training_sets:
        for word in methods:
            for work in (work_zero, work_one):
                assert work(word, trained) >= 0
                assert work(word, trained | {word}) == 0
                own_training_checks += 1
            for additional in trainable:
                if additional not in trained:
                    larger = trained | {additional}
                    for work in (work_zero, work_one):
                        assert work(word, larger) <= work(word, trained)
                        monotonicity_checks += 1
            for initial in range(3):
                execution_zero = (execute_word(word, initial), work_zero(word, trained))
                execution_one = (execute_word(word, initial), work_one(word, trained))
                expected_result = (initial + sum(1 if letter == "a" else 2 for letter in word)) % 3
                assert execution_zero[0] == execution_one[0] == expected_result
                output_checks += 1
    trained_letters = frozenset({("a",), ("b",)})
    composite = ("a", "a")
    assert work_zero(composite, trained_letters) == 0
    assert work_one(composite, trained_letters) == 1
    assert work_zero(composite, trained_letters | {composite}) == 0
    assert work_one(composite, trained_letters | {composite}) == 0
    assert all(execute_word(composite, value) == (value + 2) % 3 for value in range(3))
    return {
        "model_status": "Synthetic independence witnesses, not empirical estimates",
        "primitive_alphabet": list(alphabet),
        "trainable_nonempty_words_of_length_at_most_2": len(trainable),
        "training_subsets": len(training_sets),
        "methods_including_identity": len(methods),
        "monotonicity_checks": monotonicity_checks,
        "own_training_makes_work_zero_checks": own_training_checks,
        "identical_mathematical_output_checks": output_checks,
        "witness": {
            "trained": ["a", "b"],
            "composite": "aa",
            "work_zero": work_zero(composite, trained_letters),
            "work_one": work_one(composite, trained_letters),
            "both_costs_after_training_composite": [0, 0],
            "mathematical_output_in_both_models": "x + 2 modulo 3",
        },
    }


def main() -> None:
    result = {
        "status": "all assertions passed",
        "scope": "Finite instance checks; universal conclusions require the report's proofs.",
        "transparent_macros": verify_transparent_macros(),
        "typed_partial_functions": verify_typed_contexts(),
        "realization_choice_composition": verify_choice_composition(),
        "selector_symmetry": verify_selector_symmetry(),
        "grouped_addition_interface": verify_grouped_addition_interface(),
        "automaticity_independence": verify_automaticity_independence(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
