#!/usr/bin/env python3
"""Verify theory-derived local moves on finite exhaustive examples.

Run with Python 3; no external packages are needed.  These finite checks do
not replace the general proofs.  Candidate methods are GENERATED from Horn
closure or finite-algebra observation semantics; no method inventory is input.
"""

from __future__ import annotations

from itertools import permutations, product
import json


Rule = tuple[int, int]  # (bit mask of supplied evidence, output atom index)
Closure = tuple[int, ...]


def members(mask: int):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def horn_closure(size: int, clauses: tuple[Rule, ...]) -> Closure:
    result = []
    for supplied in range(1 << size):
        known = supplied
        while True:
            enlarged = known
            for support, output in clauses:
                if support & ~known == 0:
                    enlarged |= 1 << output
            if enlarged == known:
                break
            known = enlarged
        result.append(known)
    return tuple(result)


def canonical_moves(size: int, closure: Closure, feasible: tuple[bool, ...] | None = None) -> tuple[Rule, ...]:
    moves = []
    for support in range(1 << size):
        if feasible is not None and not feasible[support]:
            continue
        for output in members(closure[support] & ~support):
            if all(
                closure[support & ~(1 << premise)] & (1 << output) == 0
                for premise in members(support)
            ):
                moves.append((support, output))
    return tuple(moves)


def execute(rule: Rule, store: int) -> int | None:
    """Validity needs its evidence.  Already-known outputs remain valid."""
    support, output = rule
    if support & ~store:
        return None
    return store | (1 << output)


def recognize(moves: tuple[Rule, ...], store: int) -> tuple[Rule, ...]:
    return tuple(rule for rule in moves if rule[0] & ~store == 0)


def progressing(moves: tuple[Rule, ...], store: int) -> tuple[Rule, ...]:
    return tuple(
        rule for rule in recognize(moves, store)
        if store & (1 << rule[1]) == 0
    )


def moore_closure_tables(size: int) -> set[Closure]:
    """Independently enumerate every finite intersection-closed family."""
    stores = tuple(range(1 << size))
    top = (1 << size) - 1
    closures: set[Closure] = set()
    for family_mask in range(1 << len(stores)):
        if family_mask & (1 << top) == 0:
            continue
        family = tuple(store for store in stores if family_mask & (1 << store))
        if any(family_mask & (1 << (left & right)) == 0 for left in family for right in family):
            continue
        table = []
        for supplied in stores:
            closure = top
            for closed in family:
                if supplied & ~closed == 0:
                    closure &= closed
            table.append(closure)
        closures.add(tuple(table))
    return closures


def check_closure_axioms(size: int, closure: Closure) -> None:
    for left in range(1 << size):
        assert left & ~closure[left] == 0
        assert closure[closure[left]] == closure[left]
        for right in range(1 << size):
            if left & ~right == 0:
                assert closure[left] & ~closure[right] == 0


def renamed_mask(mask: int, renaming: tuple[int, ...]) -> int:
    return sum(1 << renaming[atom] for atom in members(mask))


def renamed_closure(closure: Closure, renaming: tuple[int, ...]) -> Closure:
    result = [0] * len(closure)
    for store, consequence in enumerate(closure):
        result[renamed_mask(store, renaming)] = renamed_mask(consequence, renaming)
    return tuple(result)


def progress_paths(size: int, moves: tuple[Rule, ...]) -> tuple[tuple[int, tuple[Rule, ...]], ...]:
    paths: list[tuple[int, tuple[Rule, ...]]] = []

    def extend(start: int, current: int, word: tuple[Rule, ...]) -> None:
        for rule in progressing(moves, current):
            successor = execute(rule, current)
            assert successor is not None
            assert successor.bit_count() == current.bit_count() + 1
            new_word = word + (rule,)
            paths.append((start, new_word))
            extend(start, successor, new_word)

    for start in range(1 << size):
        extend(start, start, ())
    return tuple(paths)


def verify_horn_class() -> dict[str, object]:
    counts = {
        "Horn_presentations": 0,
        "distinct_closure_operators": 0,
        "canonical_schemata": 0,
        "essential_premise_checks": 0,
        "store_consequence_queries": 0,
        "valid_already_known_applications": 0,
        "progress_application_edges": 0,
        "nonempty_progress_derivations": 0,
        "occurrence_contextual_pair_checks": 0,
        "relabeling_checks": 0,
        "redundant_clause_additions": 0,
        "redundant_clause_deletions": 0,
    }
    per_size = []
    for size in range(4):
        universe = tuple(
            (support, output)
            for output in range(size)
            for support in range(1 << size)
            if support & (1 << output) == 0
        )
        presentation_closures = []
        for presentation in range(1 << len(universe)):
            clauses = tuple(rule for index, rule in enumerate(universe) if presentation & (1 << index))
            presentation_closures.append(horn_closure(size, clauses))
        unique_closures = set(presentation_closures)
        assert unique_closures == moore_closure_tables(size)
        per_size.append({
            "atoms": size,
            "Horn_presentations": len(presentation_closures),
            "closure_operators": len(unique_closures),
        })
        counts["Horn_presentations"] += len(presentation_closures)
        counts["distinct_closure_operators"] += len(unique_closures)
        for closure in unique_closures:
            check_closure_axioms(size, closure)
            moves = canonical_moves(size, closure)
            assert horn_closure(size, moves) == closure
            counts["canonical_schemata"] += len(moves)
            for support, output in moves:
                assert support & (1 << output) == 0
                assert closure[support] & (1 << output)
                for premise in members(support):
                    reduced = support & ~(1 << premise)
                    assert closure[reduced] & (1 << output) == 0
                    assert closure[reduced] & (1 << premise) == 0
                    # A closed state verifies that the remaining evidence
                    # does not entail either the omitted premise or output.
                    assert closure[closure[reduced]] == closure[reduced]
                    counts["essential_premise_checks"] += 1
            for store in range(1 << size):
                enabled = recognize(moves, store)
                progress = progressing(moves, store)
                parallel_result = store
                for rule in enabled:
                    result = execute(rule, store)
                    assert result is not None
                    assert result & ~closure[store] == 0
                    parallel_result |= result
                    if store & (1 << rule[1]):
                        assert result == store
                        assert rule not in progress
                        counts["valid_already_known_applications"] += 1
                assert parallel_result == closure[store]
                for rule in progress:
                    result = execute(rule, store)
                    assert result is not None and result.bit_count() == store.bit_count() + 1
                    counts["progress_application_edges"] += 1
                for output in range(size):
                    supports = tuple(s for s, a in enabled if a == output)
                    # Given evidence is separate from recognition of a
                    # nontrivial inference schema for that same output.
                    obtained = bool(store & (1 << output)) or bool(supports)
                    assert obtained == bool(closure[store] & (1 << output))
                    for support in supports:
                        assert support & ~store == 0
                    counts["store_consequence_queries"] += 1
            paths = progress_paths(size, moves)
            counts["nonempty_progress_derivations"] += len(paths)
            supports = {
                rule: frozenset(index for index, (_, word) in enumerate(paths) if rule in word)
                for rule in moves
            }
            profiles = {
                rule: tuple(execute(rule, store) for store in range(1 << size))
                for rule in moves
            }
            for rule in moves:
                assert (rule[0], (rule,)) in paths
            for first in moves:
                for second in moves:
                    assert (supports[first] == supports[second]) == (first == second)
                    assert (profiles[first] == profiles[second]) == (first == second)
                    counts["occurrence_contextual_pair_checks"] += 1
            for renaming in permutations(range(size)):
                transported = renamed_closure(closure, renaming)
                expected_moves = {
                    (renamed_mask(support, renaming), renaming[output])
                    for support, output in moves
                }
                assert set(canonical_moves(size, transported)) == expected_moves
                for rule in moves:
                    translated_rule = (renamed_mask(rule[0], renaming), renaming[rule[1]])
                    for store in range(1 << size):
                        original = execute(rule, store)
                        translated = execute(translated_rule, renamed_mask(store, renaming))
                        assert translated == (
                            None if original is None else renamed_mask(original, renaming)
                        )
                counts["relabeling_checks"] += 1
        for presentation, closure in enumerate(presentation_closures):
            for index, (support, output) in enumerate(universe):
                bit = 1 << index
                if presentation & bit:
                    reduced = presentation_closures[presentation ^ bit]
                    if reduced[support] & (1 << output):
                        assert reduced == closure
                        counts["redundant_clause_deletions"] += 1
                elif closure[support] & (1 << output):
                    assert presentation_closures[presentation | bit] == closure
                    counts["redundant_clause_additions"] += 1
    assert [row["closure_operators"] for row in per_size] == [1, 2, 7, 61]
    assert counts["Horn_presentations"] == 4115
    assert counts["distinct_closure_operators"] == 71
    assert counts["redundant_clause_additions"] == counts["redundant_clause_deletions"]
    return {**counts, "by_number_of_atoms": per_size}


def term_functions(modulus: int, variable_count: int):
    assignments = tuple(product(range(modulus), repeat=variable_count))
    functions = {
        tuple(value for _ in assignments) for value in range(modulus)
    }
    functions.update(
        tuple(assignment[index] for assignment in assignments)
        for index in range(variable_count)
    )
    while True:
        old = frozenset(functions)
        functions.update(
            tuple((a + b) % modulus for a, b in zip(left, right))
            for left in old for right in old
        )
        if functions == old:
            break
    affine_tables = {
        tuple(
            (coefficients[0] + sum(c * x for c, x in zip(coefficients[1:], assignment))) % modulus
            for assignment in assignments
        )
        for coefficients in product(range(modulus), repeat=variable_count + 1)
    }
    assert functions == affine_tables
    return assignments, tuple(sorted(functions))


def equality_observations(functions: tuple[tuple[int, ...], ...]):
    """Preserve the pair of term-function addresses, not just its truth set."""
    addresses = tuple(product(range(len(functions)), repeat=2))
    truth_masks = tuple(
        sum(1 << assignment for assignment, (x, y) in enumerate(zip(functions[left], functions[right])) if x == y)
        for left, right in addresses
    )
    return addresses, truth_masks


def semantic_closure_table(model_count: int, truth_masks: tuple[int, ...]):
    attribute_count = len(truth_masks)
    full_attributes = (1 << attribute_count) - 1
    full_models = (1 << model_count) - 1
    row_masks = tuple(
        sum(1 << attribute for attribute, truth in enumerate(truth_masks) if truth & (1 << model))
        for model in range(model_count)
    )
    consequence_for_models = []
    for models in range(1 << model_count):
        consequence = full_attributes
        for model in members(models):
            consequence &= row_masks[model]
        consequence_for_models.append(consequence)
    matches = [0] * (1 << attribute_count)
    matches[0] = full_models
    closure = [0] * len(matches)
    closure[0] = consequence_for_models[full_models]
    for support in range(1, len(matches)):
        least = support & -support
        attribute = least.bit_length() - 1
        matches[support] = matches[support ^ least] & truth_masks[attribute]
        closure[support] = consequence_for_models[matches[support]]
    return tuple(closure), tuple(bool(match) for match in matches)


def verify_finite_algebra_bridge() -> dict[str, object]:
    # Exhaust the full one-variable context, including all ordered equality
    # addresses.  Impossible evidence stores are excluded from move application.
    assignments, functions = term_functions(2, 1)
    addresses, truths = equality_observations(functions)
    assert len(functions) == 4 and len(addresses) == 16
    closure, feasible = semantic_closure_table(len(assignments), truths)
    moves = canonical_moves(len(addresses), closure, feasible)
    query_count = 0
    for store, possible in enumerate(feasible):
        if not possible:
            continue
        enabled = recognize(moves, store)
        for output in range(len(addresses)):
            recoverable = bool(store & (1 << output)) or any(a == output for _, a in enabled)
            assert recoverable == bool(closure[store] & (1 << output))
            query_count += 1
        for support, output in enabled:
            assert feasible[support]
            assert closure[support] & (1 << output)
    for support, output in moves:
        assert feasible[support]
        assert all(
            closure[support & ~(1 << premise)] & (1 << output) == 0
            for premise in members(support)
        )

    # In a three-variable context generate all term functions, then verify the
    # specified cancellation and evaluation supports without claiming to
    # enumerate 2^256 possible supports in that larger context.
    large_assignments, large_functions = term_functions(2, 3)
    large_addresses, large_truths = equality_observations(large_functions)
    function_index = {table: index for index, table in enumerate(large_functions)}
    address_index = {pair: index for index, pair in enumerate(large_addresses)}
    constant_zero = tuple(0 for _ in large_assignments)
    constant_one = tuple(1 for _ in large_assignments)
    a = tuple(assignment[0] for assignment in large_assignments)
    x = tuple(assignment[1] for assignment in large_assignments)
    y = tuple(assignment[2] for assignment in large_assignments)
    add = lambda left, right: tuple((u + v) % 2 for u, v in zip(left, right))
    equation = lambda left, right: address_index[(function_index[left], function_index[right])]
    all_assignments_mask = (1 << len(large_assignments)) - 1

    def entailed(support: frozenset[int], output: int) -> bool:
        models = all_assignments_mask
        for premise in support:
            models &= large_truths[premise]
        return models & ~large_truths[output] == 0

    cancel_input = equation(add(a, x), add(a, y))
    cancel_output = equation(x, y)
    assert cancel_input != cancel_output
    assert large_truths[cancel_input] == large_truths[cancel_output]
    assert entailed(frozenset({cancel_input}), cancel_output)
    assert not entailed(frozenset(), cancel_output)
    assert large_truths[cancel_input]
    for variable in (a, x, y):
        for value in (constant_zero, constant_one):
            assert not entailed(frozenset({cancel_input}), equation(variable, value))
    evaluation_support = frozenset({equation(x, constant_one), equation(y, constant_one)})
    evaluation_output = equation(add(x, y), constant_zero)
    assert entailed(evaluation_support, evaluation_output)
    assert all(
        not entailed(evaluation_support - {premise}, evaluation_output)
        for premise in evaluation_support
    )
    return {
        "algebra": "C_2 with addition and parameter constants",
        "exhaustive_one_variable_context": {
            "assignments": len(assignments),
            "generated_term_functions": len(functions),
            "addressed_equalities": len(addresses),
            "evidence_sets_examined": len(feasible),
            "feasible_evidence_sets": sum(feasible),
            "canonical_feasible_moves": len(moves),
            "consequence_queries_checked": query_count,
        },
        "three_variable_checks": {
            "assignments": len(large_assignments),
            "generated_term_functions": len(large_functions),
            "addressed_equalities": len(large_addresses),
            "cancellation_distinct_addresses_equal_truth_conditions": True,
            "cancellation_needs_no_individual_value_data": True,
            "evaluation_support_is_essential": True,
            "all_supports_enumerated": False,
        },
    }


def main() -> None:
    print(json.dumps({
        "status": "all assertions passed",
        "scope": "Finite verification; the report supplies proofs for the general stated classes.",
        "Horn_theory_generation": verify_horn_class(),
        "finite_algebra_bridge": verify_finite_algebra_bridge(),
    }, indent=2))


if __name__ == "__main__":
    main()
