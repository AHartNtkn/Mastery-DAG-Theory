#!/usr/bin/env python3
"""Check all finite body-finder transfer policies through four input atoms.

Run:
    python3 verify_routine_transfer.py

Each source is an antichain F of supports A for clauses A => r.  The input
store is an unknown subset K of the input atoms.  A named finder returns a
packet with exactly A's evidence references when A <= K, and failure otherwise.
Failure reveals no partial packet.  Reversible adapters are permutations that
preserve F.  A policy credits a subgroup H of these adapters.  The supplied
finder library L then exports the finders H L by conjugation.

This program exhausts all antichains for 0 <= n <= 4, all their automorphism
subgroups, every L subset of F, and every input store.  The primary comparison
is the individually addressed task Find_B, not a request to report all moves.
The empty support has a known empty packet and needs no finding operation.

Subgroup enumeration is complete: starting with the identity subgroup, add
each possible next generator and close under products.  Any subgroup has a
finite generating sequence from its own elements, so it occurs in this search.
For groups of order at most six the enumeration is also checked by enumerating
every subset and testing the subgroup laws directly.

The checks certify this declared interface and credit policy.  They do not
claim that a mathematical adapter is automatically routine, or cover packet
finders outside F, arbitrary store inspection, or alternative skill palettes.
No external packages, network access, or random sampling are used.
"""

from __future__ import annotations

from functools import lru_cache
from itertools import permutations
import json


Permutation = tuple[int, ...]
Group = frozenset[Permutation]
Family = frozenset[int]
Partition = frozenset[Family]
Receipt = int | None


def require(condition: bool, message: str) -> None:
    """Keep verification enabled even when Python runs with -O."""
    if not condition:
        raise AssertionError(message)


def compose(left: Permutation, right: Permutation) -> Permutation:
    """Apply right first and then left."""
    return tuple(left[right[index]] for index in range(len(left)))


def inverse(permutation: Permutation) -> Permutation:
    result = [0] * len(permutation)
    for old, new in enumerate(permutation):
        result[new] = old
    return tuple(result)


@lru_cache(maxsize=None)
def rename_mask(mask: int, permutation: Permutation) -> int:
    result = 0
    for old, new in enumerate(permutation):
        if mask & (1 << old):
            result |= 1 << new
    return result


def rename_family(family: Family, permutation: Permutation) -> Family:
    return frozenset(rename_mask(mask, permutation) for mask in family)


def conjugate_group(group: Group, permutation: Permutation) -> Group:
    backwards = inverse(permutation)
    return frozenset(
        compose(compose(permutation, member), backwards) for member in group
    )


def powerset(members: tuple) -> tuple[frozenset, ...]:
    return tuple(
        frozenset(member for index, member in enumerate(members) if code & (1 << index))
        for code in range(1 << len(members))
    )


def antichains(size: int) -> tuple[Family, ...]:
    """Enumerate all incomparable support families, including constants."""
    result: list[Family] = []

    def visit(next_mask: int, selected: tuple[int, ...]) -> None:
        if next_mask == (1 << size):
            result.append(frozenset(selected))
            return
        visit(next_mask + 1, selected)
        if all(
            (next_mask & prior) != next_mask and (next_mask & prior) != prior
            for prior in selected
        ):
            visit(next_mask + 1, selected + (next_mask,))

    visit(0, ())
    require(len(result) == len(set(result)), "Duplicate antichain.")
    return tuple(result)


@lru_cache(maxsize=None)
def symmetric_group(size: int) -> Group:
    return frozenset(permutations(range(size)))


@lru_cache(maxsize=None)
def automorphisms(size: int, family: Family) -> Group:
    return frozenset(
        permutation
        for permutation in symmetric_group(size)
        if rename_family(family, permutation) == family
    )


def is_subgroup(candidate: Group, ambient: Group) -> bool:
    if not candidate or not candidate <= ambient:
        return False
    identity = tuple(range(len(next(iter(ambient)))))
    return (
        identity in candidate
        and all(inverse(member) in candidate for member in candidate)
        and all(compose(left, right) in candidate for left in candidate for right in candidate)
    )


def generated_subgroup(generators: Group, ambient: Group) -> Group:
    """Close a finite generator set by right multiplication by generators."""
    identity = tuple(range(len(next(iter(ambient)))))
    require(generators <= ambient, "Generator is outside the ambient group.")
    discovered = {identity}
    pending = [identity]
    while pending:
        current = pending.pop()
        for generator in generators:
            successor = compose(current, generator)
            if successor not in discovered:
                discovered.add(successor)
                pending.append(successor)
    result = frozenset(discovered)
    require(is_subgroup(result, ambient), "Product closure failed subgroup laws.")
    return result


@lru_cache(maxsize=None)
def all_subgroups(ambient: Group) -> tuple[Group, ...]:
    identity = tuple(range(len(next(iter(ambient)))))
    trivial = frozenset({identity})
    discovered = {trivial}
    pending = [trivial]
    while pending:
        subgroup = pending.pop()
        for generator in ambient - subgroup:
            enlarged = generated_subgroup(subgroup | {generator}, ambient)
            if enlarged not in discovered:
                discovered.add(enlarged)
                pending.append(enlarged)
    if len(ambient) <= 6:
        brute = {
            subset
            for subset in powerset(tuple(sorted(ambient)))
            if is_subgroup(subset, ambient)
        }
        require(discovered == brute, "Subgroup search disagrees with subset enumeration.")
    return tuple(sorted(discovered, key=lambda group: (len(group), tuple(sorted(group)))))


def closure(library: Family, group: Group) -> Family:
    return frozenset(
        rename_mask(support, permutation)
        for support in library
        for permutation in group
    )


def orbits(family: Family, group: Group) -> Partition:
    return frozenset(closure(frozenset({support}), group) for support in family)


def finder(support: int, store: int) -> Receipt:
    return support if (support & store) == support else None


def transport_receipt(receipt: Receipt, permutation: Permutation) -> Receipt:
    return None if receipt is None else rename_mask(receipt, permutation)


def observation_profile(available: Family, store: int) -> tuple[Receipt, ...]:
    return tuple(finder(support, store) for support in sorted(available))


def task_determined_by_profiles(size: int, available: Family, target: int) -> bool:
    """Check the actual single-target result on every pair of indistinguishable stores."""
    answers: dict[tuple[Receipt, ...], Receipt] = {}
    for store in range(1 << size):
        profile = observation_profile(available, store)
        expected = finder(target, store)
        if profile in answers and answers[profile] != expected:
            return False
        answers[profile] = expected
    return True


def applicable_supports(family: Family, store: int) -> Family:
    return frozenset(support for support in family if finder(support, store) is not None)


def received_references(profile: tuple[Receipt, ...]) -> int:
    references = 0
    for receipt in profile:
        if receipt is not None:
            references |= receipt
    return references


def any_opportunity_implementable(size: int, family: Family, available: Family) -> bool:
    """Each observation class must admit one valid, actually obtainable output.

    An output is one support packet, or None only when no support applies.
    The chosen packet must be constructible from received references; knowing
    its support's mathematical name alone is insufficient.
    """
    possible_by_profile: dict[tuple[Receipt, ...], set[Receipt]] = {}
    for store in range(1 << size):
        profile = observation_profile(available, store)
        applicable = applicable_supports(family, store)
        references = received_references(profile)
        possible: set[Receipt] = (
            {support for support in applicable if (support & references) == support}
            if applicable
            else {None}
        )
        if profile in possible_by_profile:
            possible_by_profile[profile].intersection_update(possible)
        else:
            possible_by_profile[profile] = possible
        if not possible_by_profile[profile]:
            return False
    return True


def all_opportunities_implementable(size: int, family: Family, available: Family) -> bool:
    """The complete answer must be determined and all its references obtainable."""
    answers: dict[tuple[Receipt, ...], Family] = {}
    for store in range(1 << size):
        profile = observation_profile(available, store)
        expected = applicable_supports(family, store)
        references = received_references(profile)
        if any((support & references) != support for support in expected):
            return False
        if profile in answers and answers[profile] != expected:
            return False
        answers[profile] = expected
    return True


def nonconstant_capability(library: Family, group: Group) -> Family:
    return closure(library, group) - {0}


def verify() -> dict[str, object]:
    counts = {
        "sources": 0,
        "constant_sources": 0,
        "source_automorphisms": 0,
        "source_subgroup_policies": 0,
        "group_elements_inverse_from_positive_powers": 0,
        "transport_equations": 0,
        "libraries": 0,
        "individual_task_criteria": 0,
        "any_opportunity_criteria": 0,
        "all_opportunities_criteria": 0,
        "minimal_library_transversal_checks": 0,
        "missing_target_separation_witnesses": 0,
        "routine_realizations": 0,
        "saturation_extensivity_and_idempotence": 0,
        "single_extension_monotonicity": 0,
        "naturality_equations": 0,
        "conjugated_policy_checks": 0,
        "policy_pair_equivalence_checks": 0,
        "orbit_profile_counts": 0,
        "bit_capacity_comparisons": 0,
        "exact_orbit_bit_decodings": 0,
    }
    sizes: dict[str, dict[str, int]] = {}
    profile_dimensions: dict[str, int] = {}

    for size in range(5):
        sources = antichains(size)
        expected_antichains = (2, 3, 6, 20, 168)
        require(len(sources) == expected_antichains[size], "Incorrect antichain count.")
        symmetries = symmetric_group(size)
        sizes[str(size)] = {
            "antichains": len(sources),
            "symmetric_group_order": len(symmetries),
            "symmetric_group_subgroups": len(all_subgroups(symmetries)),
            "source_subgroup_policies": 0,
        }

        for family in sources:
            counts["sources"] += 1
            if not family or family == frozenset({0}):
                counts["constant_sources"] += 1
            group = automorphisms(size, family)
            require(is_subgroup(group, symmetries), "Source automorphisms are not a group.")
            counts["source_automorphisms"] += len(group)
            subgroups = all_subgroups(group)
            libraries = powerset(tuple(sorted(family)))
            signatures: dict[Group, tuple[Family, ...]] = {}
            partitions: dict[Group, Partition] = {}

            # Actual packet transport, independently of any routine-credit claim.
            for permutation in group:
                backwards = inverse(permutation)
                for support in family:
                    target = rename_mask(support, permutation)
                    for store in range(1 << size):
                        seen = finder(support, rename_mask(store, backwards))
                        actual = transport_receipt(seen, permutation)
                        require(actual == finder(target, store), "Finder conjugacy failed.")
                        counts["transport_equations"] += 1

            for subgroup in subgroups:
                counts["source_subgroup_policies"] += 1
                sizes[str(size)]["source_subgroup_policies"] += 1
                nonconstant_orbits = orbits(family - {0}, subgroup)
                partitions[subgroup] = nonconstant_orbits
                ordered_orbits = tuple(sorted(nonconstant_orbits, key=lambda orbit: min(orbit)))
                require(frozenset().union(*ordered_orbits) == family - {0}, "Orbit union differs.")
                require(
                    sum(map(len, ordered_orbits)) == len(family - {0}),
                    "Orbits are not disjoint.",
                )

                identity = tuple(range(size))
                for member in subgroup:
                    power = member
                    predecessor = identity
                    for exponent in range(1, len(subgroup) + 1):
                        if power == identity:
                            require(predecessor == inverse(member), "Finite-power inverse failed.")
                            break
                        predecessor = power
                        power = compose(power, member)
                    else:
                        raise AssertionError("Finite-order member did not return to identity.")
                    counts["group_elements_inverse_from_positive_powers"] += 1

                conjugates: dict[Permutation, Group] = {}
                for renaming in symmetries:
                    renamed_source = rename_family(family, renaming)
                    conjugated = conjugate_group(subgroup, renaming)
                    require(
                        conjugated in all_subgroups(automorphisms(size, renamed_source)),
                        "Conjugated routine policy is not an admissible target policy.",
                    )
                    conjugates[renaming] = conjugated
                    counts["conjugated_policy_checks"] += 1

                profiles: set[Family] = set()
                profile_sequence: list[Family] = []
                bit_decoder: dict[tuple[bool, ...], Family] = {}
                for library in libraries:
                    counts["libraries"] += 1
                    available = closure(library, subgroup)
                    require(library <= available, "Closure is not extensive.")
                    require(closure(available, subgroup) == available, "Closure is not idempotent.")
                    counts["saturation_extensivity_and_idempotence"] += 1
                    for support in family - library:
                        enlarged = closure(library | {support}, subgroup)
                        require(available <= enlarged, "Closure is not monotone.")
                        require(
                            enlarged == available | closure(frozenset({support}), subgroup),
                            "Closure does not preserve unions.",
                        )
                        counts["single_extension_monotonicity"] += 1

                    capability = nonconstant_capability(library, subgroup)
                    covers_all = capability == family - {0}
                    require(
                        any_opportunity_implementable(size, family, available) == covers_all,
                        "Any-opportunity task disagrees with orbit coverage.",
                    )
                    counts["any_opportunity_criteria"] += 1
                    require(
                        all_opportunities_implementable(size, family, available) == covers_all,
                        "All-opportunities task disagrees with orbit coverage.",
                    )
                    counts["all_opportunities_criteria"] += 1
                    minimal_complete = covers_all and all(
                        nonconstant_capability(library - {support}, subgroup) != family - {0}
                        for support in library
                    )
                    transversal = (
                        0 not in library
                        and all(len(library & orbit) == 1 for orbit in ordered_orbits)
                    )
                    require(
                        minimal_complete == transversal,
                        "Minimal sufficient libraries are not exactly orbit transversals.",
                    )
                    counts["minimal_library_transversal_checks"] += 1
                    profiles.add(capability)
                    profile_sequence.append(capability)
                    bits = tuple(bool(library & orbit) for orbit in ordered_orbits)
                    decoded = frozenset().union(
                        *(orbit for bit, orbit in zip(bits, ordered_orbits) if bit)
                    )
                    require(decoded == capability, "Orbit status decoder changed capability.")
                    if bits in bit_decoder:
                        require(bit_decoder[bits] == capability, "Equal status bits changed capability.")
                    bit_decoder[bits] = capability
                    counts["exact_orbit_bit_decodings"] += 1

                    for target in family:
                        expected = target == 0 or target in available
                        actual = task_determined_by_profiles(size, available, target)
                        require(actual == expected, "Individual task criterion failed.")
                        counts["individual_task_criteria"] += 1
                        if not expected:
                            require(
                                observation_profile(available, target)
                                == observation_profile(available, 0),
                                "Missing-target stores are distinguishable.",
                            )
                            require(
                                finder(target, target) != finder(target, 0),
                                "Target does not separate its support from the empty store.",
                            )
                            counts["missing_target_separation_witnesses"] += 1
                        elif target:
                            source, adapter = next(
                                (source, adapter)
                                for source in library
                                for adapter in subgroup
                                if rename_mask(source, adapter) == target
                            )
                            for store in range(1 << size):
                                receipt = finder(source, rename_mask(store, inverse(adapter)))
                                require(
                                    transport_receipt(receipt, adapter) == finder(target, store),
                                    "Supplied finder and adapter did not realize the target.",
                                )
                            counts["routine_realizations"] += 1

                    for renaming, conjugated in conjugates.items():
                        require(
                            rename_family(available, renaming)
                            == closure(rename_family(library, renaming), conjugated),
                            "Routine capability does not transport naturally.",
                        )
                        counts["naturality_equations"] += 1

                signatures[subgroup] = tuple(profile_sequence)
                orbit_count = len(nonconstant_orbits)
                require(len(profiles) == 2 ** orbit_count, "Capability profile count is incorrect.")
                require(len(bit_decoder) == len(profiles), "Orbit bits fail to enumerate profiles.")
                require(len(set(bit_decoder.values())) == len(profiles), "Orbit bits are redundant.")
                counts["orbit_profile_counts"] += 1
                for proposed_bits in range(len(family - {0}) + 1):
                    enough_codes = (2 ** proposed_bits) >= len(profiles)
                    require(enough_codes == (proposed_bits >= orbit_count), "Bit lower bound failed.")
                    counts["bit_capacity_comparisons"] += 1

                dimension_key = f"supports={len(family - {0})},orbits={orbit_count}"
                profile_dimensions[dimension_key] = profile_dimensions.get(dimension_key, 0) + 1

            for left_index, left in enumerate(subgroups):
                for right in subgroups[left_index:]:
                    require(
                        (signatures[left] == signatures[right])
                        == (partitions[left] == partitions[right]),
                        "Task-equivalent policies do not match the orbit criterion.",
                    )
                    counts["policy_pair_equivalence_checks"] += 1

    return {
        "result": "all checks passed",
        "scope": {
            "input_atoms": [0, 1, 2, 3, 4],
            "sources": "all antichains of input supports with a distinct common conclusion",
            "tasks": "each addressed finder, any-opportunity selection, and all-opportunities reporting on every input store",
            "routines": "named body finders and explicitly credited automorphism adapters",
            "empty_support": "constant empty packet requires no finder",
            "excluded": [
                "automatic routine credit inferred from mathematical correctness alone",
                "additional packet finders or a general routine store reader",
                "acquisition of automaticity or a model of human effort",
            ],
        },
        "counts": counts,
        "by_input_size": sizes,
        "profile_dimension_counts": profile_dimensions,
        "proved_criteria_checked": [
            "Find_B is routine iff B is empty or B belongs to H L",
            "finding one opportunity and reporting all opportunities have exactly the same routine coverage: L meets every nonconstant support orbit",
            "minimal sufficient libraries for either opportunity task are exactly the orbit transversals",
            "all reversible adapter policies closed under identity and composition form subgroups",
            "two subgroup policies agree on all addressed finder tasks and libraries iff their support orbit partitions agree",
            "capability transports under a source renaming when the adapter subgroup is conjugated",
            "o nonconstant support orbits give exactly 2^o attainable capability profiles",
            "fixed static graph data plus k dynamic Boolean statuses cannot encode all profiles when k < o",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
