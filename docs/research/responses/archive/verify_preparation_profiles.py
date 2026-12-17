#!/usr/bin/env python3
"""Exhaustively verify canonical Horn preparation profiles on at most 3 atoms.

The program is standalone and uses only the Python standard library.  It
enumerates every closure operator through its intersection-closed family of
closed sets, derives every support-minimal nontrivial one-conclusion move,
and checks all initial evidence sets, targets, and mastery subsets.  It
separately checks materialized evidence and references actually obtained
through the opaque-store Inspect/Apply interface.

Run: python3 verify_preparation_profiles.py
"""

from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from typing import Iterator


def subsets(mask: int) -> Iterator[int]:
    """Yield every subset of a bit mask, including zero."""
    current = mask
    while True:
        yield current
        if current == 0:
            return
        current = (current - 1) & mask


def bit_indices(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def closure_operators(n: int) -> Iterator[tuple[int, ...]]:
    """Enumerate each closure operator exactly once via its fixed sets."""
    top = (1 << n) - 1
    # Every closed-set family includes top; all other subsets are optional.
    for optional in range(1 << top):
        closed = {top}
        closed.update(s for s in range(top) if optional & (1 << s))
        if any((a & b) not in closed for a in closed for b in closed):
            continue
        values: list[int] = []
        for initial in range(top + 1):
            result = top
            for candidate in closed:
                if initial & ~candidate == 0:
                    result &= candidate
            values.append(result)
        closure = tuple(values)
        assert {s for s in range(top + 1) if closure[s] == s} == closed
        for a in range(top + 1):
            assert a & ~closure[a] == 0
            assert closure[closure[a]] == closure[a]
            for b in range(top + 1):
                if a & ~b == 0:
                    assert closure[a] & ~closure[b] == 0
        yield closure


@dataclass(frozen=True)
class Move:
    premises: int
    head: int

    @property
    def conclusion(self) -> int:
        return 1 << self.head


def canonical_moves(n: int, closure: tuple[int, ...]) -> tuple[Move, ...]:
    result: list[Move] = []
    for head in range(n):
        bit = 1 << head
        for premises in range(1 << n):
            if premises & bit or not closure[premises] & bit:
                continue
            if any(
                proper != premises and closure[proper] & bit
                for proper in subsets(premises)
            ):
                continue
            result.append(Move(premises, head))
    return tuple(result)


@dataclass(frozen=True)
class Profile:
    allowed: int
    success: frozenset[int]
    covers: tuple[int, ...]
    useful: int
    # None is infeasibility, not a vacuous list of prerequisites.
    indispensable: int | None


def minimal_members(family: frozenset[int]) -> tuple[int, ...]:
    result: list[int] = []
    for member in sorted(family, key=lambda s: (s.bit_count(), s)):
        if not any(smaller & ~member == 0 for smaller in result):
            result.append(member)
    return tuple(result)


def verify_operator(n: int, closure: tuple[int, ...], counts: Counter) -> None:
    moves = canonical_moves(n, closure)
    full = (1 << len(moves)) - 1
    atom_sets = range(1 << n)
    counts["canonical_moves"] += len(moves)
    counts["max_moves_in_one_operator"] = max(
        counts["max_moves_in_one_operator"], len(moves)
    )

    @lru_cache(maxsize=None)
    def saturated(mastered: int, initial: int) -> int:
        known = initial
        while True:
            previous = known
            for i in bit_indices(mastered):
                move = moves[i]
                if move.premises & ~known == 0:
                    known |= move.conclusion
            if known == previous:
                return known

    @lru_cache(maxsize=None)
    def maximal_progress_outcomes(mastered: int, known: int) -> frozenset[int]:
        successors = {
            known | moves[i].conclusion
            for i in bit_indices(mastered)
            if moves[i].premises & ~known == 0
            and not known & moves[i].conclusion
        }
        if not successors:
            return frozenset({known})
        outcomes: set[int] = set()
        for successor in successors:
            assert successor.bit_count() > known.bit_count()
            outcomes.update(maximal_progress_outcomes(mastered, successor))
        return frozenset(outcomes)

    for initial in atom_sets:
        assert saturated(full, initial) == closure[initial]
        counts["full_family_reconstruction_checks"] += 1
        for mastered in subsets(full):
            expected = saturated(mastered, initial)
            assert maximal_progress_outcomes(mastered, initial) == {expected}
            counts["confluence_checks"] += 1
            assert initial & ~expected == 0
            assert expected & ~closure[initial] == 0
            # Every individually added available routine move is monotone.
            for i in bit_indices(full & ~mastered):
                more = saturated(mastered | (1 << i), initial)
                assert expected & ~more == 0
                counts["mastery_monotonicity_checks"] += 1

    profiles: dict[tuple[int, int], Profile] = {}
    for initial in atom_sets:
        for target_index, target in enumerate(moves):
            allowed = full & ~(1 << target_index)
            all_mastery_sets = tuple(subsets(allowed))
            success = frozenset(
                mastered
                for mastered in all_mastery_sets
                if target.premises & ~saturated(mastered, initial) == 0
            )
            covers = minimal_members(success)
            feasible = target.premises & ~closure[initial] == 0
            assert bool(covers) == feasible
            assert bool(success) == feasible
            assert all(not cover & (1 << target_index) for cover in covers)

            # Excluding the target itself does not change preparation feasibility.
            assert feasible == (
                target.premises & ~saturated(allowed, initial) == 0
            )
            if target.premises & ~initial == 0:
                assert covers == (0,)
                counts["already_prepared_profiles"] += 1
            elif not feasible:
                assert covers == ()
                counts["infeasible_profiles"] += 1
            else:
                assert all(covers)
                counts["feasible_nontrivial_profiles"] += 1

            useful = 0
            indispensable = allowed if covers else None
            for cover in covers:
                useful |= cover
                assert indispensable is not None
                indispensable &= cover

            # The antichain is a complete description of all sufficient sets.
            for mastered in all_mastery_sets:
                via_covers = any(cover & ~mastered == 0 for cover in covers)
                assert (mastered in success) == via_covers
                counts["antichain_recovery_checks"] += 1

            # A useful skill has an actual marginal-success context, and vice versa.
            for i in bit_indices(allowed):
                bit = 1 << i
                marginal = any(
                    not mastered & bit
                    and mastered not in success
                    and mastered | bit in success
                    for mastered in all_mastery_sets
                )
                assert bool(useful & bit) == marginal
                if covers:
                    assert indispensable is not None
                    necessary = not any(
                        mastered in success and not mastered & bit
                        for mastered in all_mastery_sets
                    )
                    assert bool(indispensable & bit) == necessary
                    assert necessary == (allowed & ~bit not in success)
                counts["contribution_checks"] += 1

            # No AND predecessor set represents an infeasible profile; otherwise
            # exact AND representation is equivalent to one minimal cover.
            exact_predecessor_sets = tuple(
                predecessor
                for predecessor in all_mastery_sets
                if all(
                    (mastered in success)
                    == (predecessor & ~mastered == 0)
                    for mastered in all_mastery_sets
                )
            )
            if len(covers) == 1:
                assert exact_predecessor_sets == covers
            else:
                assert exact_predecessor_sets == ()
            if len(covers) > 1:
                counts["alternative_cover_profiles"] += 1
            counts["and_representation_checks"] += 1

            profile = Profile(allowed, success, covers, useful, indispensable)
            profiles[(initial, target_index)] = profile
            counts["profiles"] += 1

    # Check the strengthened indispensability theorem, including partially
    # generating initial evidence and explicit infeasibility flags.
    for (initial, target_index), profile in profiles.items():
        if profile.indispensable is None:
            continue
        for supplier_index in bit_indices(profile.indispensable):
            supplier = moves[supplier_index]
            assert supplier.premises & ~initial == 0
            supplier_profile = profiles[(initial, supplier_index)]
            assert supplier_profile.covers == (0,)
            assert supplier_profile.indispensable == 0
            counts["indispensable_directness_checks"] += 1

        # Every potential length-two predecessor path has an empty first leg.
        for supplier_index in bit_indices(profile.indispensable):
            assert not profiles[(initial, supplier_index)].indispensable
        counts["no_two_edge_paths_checks"] += 1

    # Make the replacement proof's excluded-target case explicit.  For every
    # feasible, not-yet-prepared target, each missing premise admits a direct
    # canonical producer from a subset of the original evidence.  It cannot
    # be the target: its conclusion is one of the target's own premises.
    for (initial, target_index), profile in profiles.items():
        target = moves[target_index]
        if not profile.covers or target.premises & ~initial == 0:
            continue
        for premise in bit_indices(target.premises & ~initial):
            direct = [
                i
                for i, move in enumerate(moves)
                if move.head == premise and move.premises & ~initial == 0
            ]
            assert direct
            assert target_index not in direct
            counts["target_exclusion_witness_checks"] += 1

    @lru_cache(maxsize=None)
    def joint_terminal_outcomes(
        mastered: int, known: int, owned: int
    ) -> frozenset[tuple[int, int]]:
        """All terminal pairs under productive Inspect and valid Apply calls."""
        assert owned & ~known == 0
        successors: set[tuple[int, int]] = set()
        for i in bit_indices(mastered):
            move = moves[i]
            if move.premises & ~known == 0:
                after_inspection = (known, owned | move.premises)
                if after_inspection != (known, owned):
                    successors.add(after_inspection)
            if move.premises & ~owned == 0:
                after_application = (
                    known | move.conclusion,
                    owned | move.conclusion,
                )
                if after_application != (known, owned):
                    successors.add(after_application)
        if not successors:
            return frozenset({(known, owned)})
        outcomes: set[tuple[int, int]] = set()
        for next_known, next_owned in successors:
            assert (
                next_known.bit_count() + next_owned.bit_count()
                > known.bit_count() + owned.bit_count()
            )
            outcomes.update(
                joint_terminal_outcomes(mastered, next_known, next_owned)
            )
        return frozenset(outcomes)

    @lru_cache(maxsize=None)
    def joint_formula(mastered: int, initial: int, initially_owned: int) -> tuple[int, int]:
        known = saturated(mastered, initial)
        owned = initially_owned
        for i in bit_indices(mastered):
            move = moves[i]
            if move.premises & ~known == 0:
                owned |= move.premises | move.conclusion
        assert owned & ~known == 0
        return known, owned

    # The closed form is checked against every choice of next productive
    # phase call, not only against one particular scanning schedule.
    for initial in atom_sets:
        for initially_owned in subsets(initial):
            for mastered in subsets(full):
                expected_pair = joint_formula(mastered, initial, initially_owned)
                assert joint_terminal_outcomes(
                    mastered, initial, initially_owned
                ) == {expected_pair}
                counts["joint_phase_confluence_checks"] += 1
                for i in bit_indices(full & ~mastered):
                    more_pair = joint_formula(
                        mastered | (1 << i), initial, initially_owned
                    )
                    assert expected_pair[0] & ~more_pair[0] == 0
                    assert expected_pair[1] & ~more_pair[1] == 0
                    counts["joint_mastery_monotonicity_checks"] += 1

    reference_profiles: dict[tuple[int, int, int], Profile] = {}
    for initial in atom_sets:
        for initially_owned in subsets(initial):
            for target_index, target in enumerate(moves):
                allowed = full & ~(1 << target_index)
                all_mastery_sets = tuple(subsets(allowed))
                success = frozenset(
                    mastered
                    for mastered in all_mastery_sets
                    if target.premises
                    & ~joint_formula(mastered, initial, initially_owned)[1]
                    == 0
                )
                covers = minimal_members(success)
                useful = 0
                indispensable = allowed if covers else None
                for cover in covers:
                    useful |= cover
                    assert indispensable is not None
                    indispensable &= cover
                if target.premises & ~initially_owned == 0:
                    assert covers == (0,)
                    counts["reference_already_ready_profiles"] += 1
                elif not covers:
                    counts["reference_infeasible_profiles"] += 1
                else:
                    assert all(covers)
                    counts["reference_feasible_nontrivial_profiles"] += 1

                materialization = profiles[(initial, target_index)]
                assert success <= materialization.success
                for mastered in all_mastery_sets:
                    via_covers = any(cover & ~mastered == 0 for cover in covers)
                    assert (mastered in success) == via_covers
                    if mastered in materialization.success and mastered not in success:
                        counts["materialized_but_reference_missing_cases"] += 1
                    counts["reference_antichain_recovery_checks"] += 1

                for i in bit_indices(allowed):
                    bit = 1 << i
                    marginal = any(
                        not (mastered & bit)
                        and mastered not in success
                        and (mastered | bit) in success
                        for mastered in all_mastery_sets
                    )
                    assert bool(useful & bit) == marginal
                    if covers:
                        assert indispensable is not None
                        necessary = not any(
                            mastered in success and not (mastered & bit)
                            for mastered in all_mastery_sets
                        )
                        assert bool(indispensable & bit) == necessary
                    counts["reference_contribution_checks"] += 1

                exact_predecessor_sets = tuple(
                    predecessor
                    for predecessor in all_mastery_sets
                    if all(
                        (mastered in success)
                        == (predecessor & ~mastered == 0)
                        for mastered in all_mastery_sets
                    )
                )
                assert exact_predecessor_sets == (covers if len(covers) == 1 else ())
                if len(covers) > 1:
                    counts["reference_alternative_cover_profiles"] += 1
                counts["reference_and_representation_checks"] += 1
                reference_profiles[(initial, initially_owned, target_index)] = Profile(
                    allowed, success, covers, useful, indispensable
                )
                counts["reference_profiles"] += 1

    # In contrast to materialization, necessary reference-acquisition links
    # can be reciprocal.  Count actual directed two-cycle incidences.
    for (initial, initially_owned, target_index), profile in reference_profiles.items():
        if profile.indispensable is None:
            continue
        for supplier_index in bit_indices(profile.indispensable):
            supplier_profile = reference_profiles[
                (initial, initially_owned, supplier_index)
            ]
            if supplier_profile.indispensable is not None:
                if supplier_profile.indispensable & (1 << target_index):
                    counts["reference_two_cycle_directed_incidences"] += 1


def verify_shared_finder_witness() -> dict[str, object]:
    """Check the exact two-move cycle and a distinct sufficient factor graph."""
    # Atoms: p=0, a=1, b=2.  The source has p=>a and p=>b only.
    n = 3
    support = 1
    closure = tuple(known | 6 if known & support else known for known in range(8))
    moves = canonical_moves(n, closure)
    assert moves == (Move(support, 1), Move(support, 2))

    def run(mastered: int, use_finder: bool) -> tuple[int, int]:
        known, owned = support, 0
        while True:
            previous = known, owned
            if use_finder and support & ~known == 0:
                owned |= support
            for i in bit_indices(mastered):
                move = moves[i]
                if move.premises & ~known == 0:
                    owned |= move.premises
                if move.premises & ~owned == 0:
                    known |= move.conclusion
                    owned |= move.conclusion
            if (known, owned) == previous:
                return known, owned

    for target in range(2):
        other = 1 - target
        assert support & ~run(0, False)[0] == 0
        assert support & ~run(0, False)[1] != 0
        assert support & ~run(1 << other, False)[1] == 0
        assert run(0, True) == (support, support)
        # Capabilities are the other whole method and the shared finder.
        successful = frozenset(
            cap
            for cap in range(4)
            if support
            & ~run((1 << other) if cap & 1 else 0, bool(cap & 2))[1]
            == 0
        )
        assert minimal_members(successful) == (1, 2)
    return {
        "source": ["p => a", "p => b"],
        "initial_materialized": ["p"],
        "initial_references": [],
        "materialization_minimal_covers_for_each_target": [[]],
        "reference_minimal_cover_for_first_target": [["second move"]],
        "reference_minimal_cover_for_second_target": [["first move"]],
        "reference_necessity_graph": "two-cycle",
        "with_shared_finder_minimal_covers": [["other move"], ["shared finder"]],
        "shared_finder_effect": "obtains the p reference without producing a or b",
        "factor_edges": "shared finder -> each move is sufficient, not indispensable",
    }


def main() -> None:
    counts: Counter = Counter()
    operator_counts: dict[str, int] = {}
    for n in range(4):
        operators = tuple(closure_operators(n))
        assert len(operators) == (1, 2, 7, 61)[n]
        operator_counts[str(n)] = len(operators)
        for closure in operators:
            verify_operator(n, closure, counts)
    witness = verify_shared_finder_witness()
    assert counts["reference_two_cycle_directed_incidences"] > 0
    assert counts["materialized_but_reference_missing_cases"] > 0
    print(
        json.dumps(
            {
                "status": "passed",
                "atom_counts": [0, 1, 2, 3],
                "closure_operators_by_atom_count": operator_counts,
                "total_closure_operators": sum(operator_counts.values()),
                "checks": dict(sorted(counts.items())),
                "infeasible_profile": [],
                "already_prepared_profile": [[]],
                "shared_finder_witness": witness,
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
