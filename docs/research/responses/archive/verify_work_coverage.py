#!/usr/bin/env python3
"""Finite checks of support recognition before selecting a Horn move.

Run with Python 3 and no external packages:
    python3 verify_work_coverage.py

For each antichain F of subsets of n <= 4 input atoms, the source theory has
exactly the rules A => head for A in F.  A store K supplies evidence for the
atoms in K.  Finder A returns those evidence references when A <= K, and
NotApplicable otherwise.  It does not return the entire store.

The two accounts differ only in the admitted routine adapters:
  * named finder calls on the original store;
  * those calls additionally transported by source automorphisms.

The script verifies observation-profile sufficiency and gives explicit
indistinguishable stores for each missing nonempty support.  It makes no
claim about human learning costs or about adapters outside these accounts.
"""

from __future__ import annotations

from itertools import permutations
import json


Support = frozenset[int]
Family = frozenset[Support]
Permutation = tuple[int, ...]
Receipt = tuple[int, ...] | None


def subsets(size: int) -> tuple[Support, ...]:
    return tuple(
        frozenset(atom for atom in range(size) if mask & (1 << atom))
        for mask in range(1 << size)
    )


def support_key(support: Support) -> tuple[int, tuple[int, ...]]:
    return len(support), tuple(sorted(support))


def ordered(family: Family) -> tuple[Support, ...]:
    return tuple(sorted(family, key=support_key))


def subfamilies(family: Family) -> tuple[Family, ...]:
    members = ordered(family)
    return tuple(
        frozenset(member for index, member in enumerate(members) if mask & (1 << index))
        for mask in range(1 << len(members))
    )


def antichains(size: int) -> tuple[Family, ...]:
    """Enumerate all antichains, including the two constant cases."""
    candidates = subsets(size)
    output: list[Family] = []

    def extend(index: int, selected: tuple[Support, ...]) -> None:
        if index == len(candidates):
            output.append(frozenset(selected))
            return
        extend(index + 1, selected)
        candidate = candidates[index]
        if all(not (candidate <= previous or previous <= candidate) for previous in selected):
            extend(index + 1, selected + (candidate,))

    extend(0, ())
    assert len(output) == len(set(output))
    return tuple(output)


def finder(support: Support, store: Support) -> Receipt:
    """A successful receipt identifies just the supplied premise evidence."""
    return tuple(sorted(support)) if support <= store else None


def opportunities(family: Family, store: Support) -> Family:
    return frozenset(support for support in family if finder(support, store) is not None)


def execute(support: Support, head: int, store: Support) -> Support | None:
    if finder(support, store) is None:
        return None
    return store | {head}


def profile(routine: Family, store: Support) -> tuple[Receipt, ...]:
    return tuple(finder(support, store) for support in ordered(routine))


def opportunity_answer_is_determined(
    family: Family, routine: Family, stores: tuple[Support, ...]
) -> bool:
    observed: dict[tuple[Receipt, ...], Family] = {}
    for store in stores:
        answers = profile(routine, store)
        expected = opportunities(family, store)
        if answers in observed and observed[answers] != expected:
            return False
        observed[answers] = expected
    return True


def reconstruct_opportunities(family: Family, routine: Family, store: Support) -> Family:
    """The successful decoder when every nonempty support is observable."""
    if not frozenset(support for support in family if support) <= routine:
        raise ValueError("An unobserved nonconstant support remains.")
    recovered = {
        support
        for support, receipt in zip(ordered(routine), profile(routine, store))
        if receipt is not None
    }
    # The empty antecedent needs no evidence query.  Its presence is source data.
    if frozenset() in family:
        recovered.add(frozenset())
    return frozenset(recovered)


def rename_support(support: Support, permutation: Permutation) -> Support:
    return frozenset(permutation[atom] for atom in support)


def inverse(permutation: Permutation) -> Permutation:
    result = [0] * len(permutation)
    for atom, renamed in enumerate(permutation):
        result[renamed] = atom
    return tuple(result)


def automorphisms(size: int, family: Family) -> tuple[Permutation, ...]:
    return tuple(
        permutation
        for permutation in permutations(range(size))
        if frozenset(rename_support(support, permutation) for support in family) == family
    )


def orbit_closure(routine: Family, group: tuple[Permutation, ...]) -> Family:
    return frozenset(
        rename_support(support, permutation)
        for support in routine
        for permutation in group
    )


def support_orbits(family: Family, group: tuple[Permutation, ...]) -> tuple[Family, ...]:
    remaining = set(family)
    result: list[Family] = []
    while remaining:
        member = min(remaining, key=support_key)
        orbit = frozenset(rename_support(member, permutation) for permutation in group)
        assert orbit <= family
        result.append(orbit)
        remaining.difference_update(orbit)
    assert sum(map(len, result)) == len(family)
    return tuple(result)


def transport_receipt(receipt: Receipt, permutation: Permutation) -> Receipt:
    return None if receipt is None else tuple(sorted(permutation[atom] for atom in receipt))


def verify_sources() -> dict[str, object]:
    counts = {
        "source_antichains": 0,
        "source_store_pairs": 0,
        "routine_subsets": 0,
        "named_profile_criteria_checked": 0,
        "named_missing_support_witnesses": 0,
        "named_full_answer_reconstructions": 0,
        "source_automorphisms": 0,
        "transported_finder_equations": 0,
        "symmetry_profile_criteria_checked": 0,
        "symmetry_missing_orbit_witnesses": 0,
        "symmetry_full_answer_reconstructions": 0,
        "one_representative_per_orbit_checks": 0,
        "constant_false_sources": 0,
        "constant_true_sources": 0,
    }
    counts_by_size: dict[str, int] = {}
    expected_antichains = (2, 3, 6, 20, 168)
    empty_store = frozenset()
    for size in range(5):
        stores = subsets(size)
        families = antichains(size)
        assert len(families) == expected_antichains[size]
        counts_by_size[str(size)] = len(families)
        for family in families:
            counts["source_antichains"] += 1
            # Recover the canonical minimal supports from the Horn closure.
            successful = frozenset(store for store in stores if opportunities(family, store))
            reconstructed_minima = frozenset(
                store
                for store in successful
                if not any(smaller < store for smaller in successful)
            )
            assert reconstructed_minima == family
            counts["source_store_pairs"] += len(stores)

            if not family:
                counts["constant_false_sources"] += 1
                assert all(opportunities(family, store) == frozenset() for store in stores)
                assert opportunity_answer_is_determined(family, frozenset(), stores)
            if empty_store in family:
                counts["constant_true_sources"] += 1
                assert family == frozenset({empty_store})
                assert all(opportunities(family, store) == family for store in stores)
                assert opportunity_answer_is_determined(family, frozenset(), stores)

            group = automorphisms(size, family)
            assert tuple(range(size)) in group
            group_set = set(group)
            assert all(inverse(permutation) in group_set for permutation in group)
            counts["source_automorphisms"] += len(group)
            orbits = support_orbits(family, group)
            nonempty_orbits = tuple(orbit for orbit in orbits if next(iter(orbit)))
            representatives = frozenset(min(orbit, key=support_key) for orbit in nonempty_orbits)
            available_from_representatives = orbit_closure(representatives, group)
            assert opportunity_answer_is_determined(family, available_from_representatives, stores)
            for representative in representatives:
                reduced = orbit_closure(representatives - {representative}, group)
                assert not opportunity_answer_is_determined(family, reduced, stores)
            counts["one_representative_per_orbit_checks"] += 1

            # This is an actual adapter equation, not just a set-orbit count.
            for permutation in group:
                backwards = inverse(permutation)
                for support in family:
                    transported_support = rename_support(support, permutation)
                    for store in stores:
                        transformed_input = rename_support(store, backwards)
                        received = finder(support, transformed_input)
                        assert transport_receipt(received, permutation) == finder(transported_support, store)
                        counts["transported_finder_equations"] += 1

            nonempty_supports = frozenset(support for support in family if support)
            for routine in subfamilies(family):
                counts["routine_subsets"] += 1
                determined = opportunity_answer_is_determined(family, routine, stores)
                assert determined == (nonempty_supports <= routine)
                counts["named_profile_criteria_checked"] += 1
                for missing in nonempty_supports - routine:
                    # Every other antichain member fails on both stores.
                    assert profile(routine, missing) == profile(routine, empty_store)
                    assert opportunities(family, missing) == frozenset({missing})
                    assert opportunities(family, empty_store) == frozenset()
                    counts["named_missing_support_witnesses"] += 1
                if determined:
                    for store in stores:
                        assert reconstruct_opportunities(family, routine, store) == opportunities(family, store)
                        counts["named_full_answer_reconstructions"] += 1

                transported_routine = orbit_closure(routine, group)
                symmetry_determined = opportunity_answer_is_determined(family, transported_routine, stores)
                orbit_coverage = all(bool(routine & orbit) for orbit in nonempty_orbits)
                assert symmetry_determined == orbit_coverage
                assert symmetry_determined == (nonempty_supports <= transported_routine)
                counts["symmetry_profile_criteria_checked"] += 1
                for orbit in nonempty_orbits:
                    if not routine & orbit:
                        missing = min(orbit, key=support_key)
                        assert profile(transported_routine, missing) == profile(transported_routine, empty_store)
                        assert opportunities(family, missing) != opportunities(family, empty_store)
                        counts["symmetry_missing_orbit_witnesses"] += 1
                if symmetry_determined:
                    for store in stores:
                        assert reconstruct_opportunities(family, transported_routine, store) == opportunities(family, store)
                        counts["symmetry_full_answer_reconstructions"] += 1
    assert counts["source_antichains"] == 199
    return {"antichains_by_number_of_inputs": counts_by_size, **counts}


def verify_shared_finders_and_effects() -> dict[str, object]:
    finder_pair_checks = 0
    shared_finder_store_checks = 0
    separated_head_effects = 0
    for size in range(5):
        supports = subsets(size)
        stores = subsets(size)
        finder_profiles = {
            support: tuple(finder(support, store) for store in stores)
            for support in supports
        }
        for first in supports:
            for second in supports:
                assert (finder_profiles[first] == finder_profiles[second]) == (first == second)
                finder_pair_checks += 1
        first_head, second_head = size, size + 1
        for support in supports:
            for store in stores:
                # The two source rules A=>head_1 and A=>head_2 need the same
                # evidence-location operation.  Rule application is separate.
                first_receipt = finder(support, store)
                second_receipt = finder(support, store)
                assert first_receipt == second_receipt
                shared_finder_store_checks += 1
                first_effect = execute(support, first_head, store)
                second_effect = execute(support, second_head, store)
                assert (first_effect is None) == (second_effect is None)
                if first_receipt is not None:
                    assert first_effect is not None and second_effect is not None
                    assert first_head in first_effect and first_head not in second_effect
                    assert second_head in second_effect and second_head not in first_effect
                    assert first_effect != second_effect
                    separated_head_effects += 1
    return {
        "finder_profile_equality_iff_same_support_checks": finder_pair_checks,
        "same_support_shared_finder_store_checks": shared_finder_store_checks,
        "different_head_execution_effect_separators": separated_head_effects,
        "interpretation": "Sharing the finder preserves evidence-location work; it does not identify the different rule effects.",
    }


def verify_symmetric_witness() -> dict[str, object]:
    p, q = frozenset({0}), frozenset({1})
    family = frozenset({p, q})
    stores = subsets(2)
    group = automorphisms(2, family)
    assert set(group) == {(0, 1), (1, 0)}
    named_sufficient = tuple(
        routine for routine in subfamilies(family)
        if opportunity_answer_is_determined(family, routine, stores)
    )
    symmetry_sufficient = tuple(
        routine for routine in subfamilies(family)
        if opportunity_answer_is_determined(family, orbit_closure(routine, group), stores)
    )
    assert named_sufficient == (family,)
    assert set(symmetry_sufficient) == {frozenset({p}), frozenset({q}), family}
    assert profile(frozenset({p}), q) == profile(frozenset({p}), frozenset())
    assert opportunities(family, q) != opportunities(family, frozenset())
    swapping = (1, 0)
    for store in stores:
        assert transport_receipt(finder(p, rename_support(store, swapping)), swapping) == finder(q, store)
    names = {0: "p", 1: "q"}

    def named_family(value: Family) -> list[list[str]]:
        return [[names[atom] for atom in sorted(support)] for support in ordered(value)]

    return {
        "source_rules": ["p => r", "q => r"],
        "given_before_selection": "An evidence-store handle, with no support already selected",
        "required_answer": "Every currently available support and its evidence references",
        "source_automorphisms": [[names[index] for index in permutation] for permutation in group],
        "named_port_account_sufficient_routine_families": [named_family(value) for value in named_sufficient],
        "symmetry_adapter_account_sufficient_routine_families": [named_family(value) for value in symmetry_sufficient],
        "minimum_named_finders_without_adapters": 2,
        "minimum_named_finders_with_adapters": 1,
        "missing_q_witness_without_adapters": {
            "routine_finders": ["p"],
            "indistinguishable_stores": [[], ["q"]],
            "different_opportunity_sets": [[], [["q"]]],
        },
        "scope_of_symmetry_result": "Only supplied source-automorphism transport adapters are treated as routine; arbitrary input recodings are not admitted.",
    }


def main() -> None:
    result = {
        "status": "all assertions passed",
        "scope": "Finite single-head Horn antichains, zero through four inputs; exact recognition profiles, not a model of acquiring automaticity.",
        "all_sources_and_routine_sets": verify_sources(),
        "shared_finder_distinct_execution": verify_shared_finders_and_effects(),
        "p_q_example": verify_symmetric_witness(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
