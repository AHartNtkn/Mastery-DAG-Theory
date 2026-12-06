#!/usr/bin/env python3
"""Finite verification for the rival-move comparison.

Run with Python 3.10+ and no external dependencies.  These exhaustive finite
checks exercise, but do not prove, the general mathematical theorems.
"""

from __future__ import annotations

from collections import deque
from itertools import permutations
import json


Rule = tuple[int, int]  # demanded support mask, conclusion index
Closure = tuple[int, ...]


def bits(mask: int, n: int):
    return (i for i in range(n) if mask & (1 << i))


def apply_closure(n: int, rules: tuple[Rule, ...], initial: int) -> int:
    result = initial
    while True:
        previous = result
        for support, conclusion in rules:
            if support & result == support:
                result |= 1 << conclusion
        if result == previous:
            return result


def closure_table(n: int, rules: tuple[Rule, ...]) -> Closure:
    return tuple(apply_closure(n, rules, initial)
                 for initial in range(1 << n))


def selected(values: tuple, mask: int) -> tuple:
    return tuple(value for index, value in enumerate(values)
                 if mask & (1 << index))


def all_nonidentity_rules(n: int) -> tuple[Rule, ...]:
    return tuple((support, conclusion)
                 for support in range(1 << n)
                 for conclusion in range(n)
                 if not support & (1 << conclusion))


def sound_rules(n: int, closure: Closure) -> tuple[Rule, ...]:
    return tuple((support, conclusion)
                 for support, conclusion in all_nonidentity_rules(n)
                 if closure[support] & (1 << conclusion))


def prime_rules(n: int, closure: Closure) -> tuple[Rule, ...]:
    return tuple((support, conclusion)
                 for support, conclusion in sound_rules(n, closure)
                 if all(not closure[support ^ (1 << premise)]
                        & (1 << conclusion)
                        for premise in bits(support, n)))


def progress_edges(n: int, rules: tuple[Rule, ...]) -> set[tuple[int, int]]:
    return {(initial, initial | (1 << conclusion))
            for initial in range(1 << n)
            for support, conclusion in rules
            if support & initial == support
            and not initial & (1 << conclusion)}


def operation_profile(n: int, rule: Rule) -> tuple[int | None, ...]:
    support, conclusion = rule
    return tuple(initial | (1 << conclusion)
                 if support & initial == support else None
                 for initial in range(1 << n))


def all_bases(n: int, closure: Closure,
              primes: tuple[Rule, ...]) -> tuple[tuple[Rule, ...], ...]:
    generating = {
        mask for mask in range(1 << len(primes))
        if closure_table(n, selected(primes, mask)) == closure
    }
    return tuple(selected(primes, mask) for mask in sorted(generating)
                 if all(mask ^ (1 << index) not in generating
                        for index in range(len(primes))
                        if mask & (1 << index)))


def goal_distance(n: int, rules: tuple[Rule, ...],
                  initial: int, conclusion: int) -> int | None:
    target = 1 << conclusion
    queue = deque([(initial, 0)])
    visited = {initial}
    while queue:
        state, distance = queue.popleft()
        if state & target:
            return distance
        for support, head in rules:
            if support & state == support and not state & (1 << head):
                following = state | (1 << head)
                if following not in visited:
                    visited.add(following)
                    queue.append((following, distance + 1))
    return None


def transform_mask(mask: int, permutation: tuple[int, ...]) -> int:
    return sum(1 << permutation[i]
               for i in range(len(permutation)) if mask & (1 << i))


def transform_rule(rule: Rule, permutation: tuple[int, ...]) -> Rule:
    support, conclusion = rule
    return transform_mask(support, permutation), permutation[conclusion]


def transform_closure(closure: Closure,
                      permutation: tuple[int, ...]) -> Closure:
    result = [0] * len(closure)
    for support, consequence in enumerate(closure):
        result[transform_mask(support, permutation)] = transform_mask(
            consequence, permutation)
    return tuple(result)


def closed_family_tables(n: int) -> set[Closure]:
    """Independent construction from intersection-closed families."""
    universe = (1 << n) - 1
    result = set()
    for family_mask in range(1 << (1 << n)):
        if not family_mask & (1 << universe):
            continue
        family = tuple(i for i in range(1 << n)
                       if family_mask & (1 << i))
        family_set = set(family)
        if any(left & right not in family_set
               for left in family for right in family):
            continue
        table = []
        for support in range(1 << n):
            closure = universe
            for closed in family:
                if support & closed == support:
                    closure &= closed
            table.append(closure)
        result.add(tuple(table))
    return result


def verify_horn() -> tuple[dict, dict[int, dict[Closure, tuple]]]:
    stats = {
        "presentations": 0,
        "closure_operators": 0,
        "sound_rules": 0,
        "prime_rules": 0,
        "minimal_prime_bases": 0,
        "unique_basis_closures": 0,
        "multiple_basis_closures": 0,
        "raw_operation_pairs_distinguished": 0,
        "missing_prime_requires_intermediate_checks": 0,
        "relabelings": 0,
        "by_size": [],
    }
    cache = {}
    for n in range(4):
        possible = all_nonidentity_rules(n)
        presentations = 1 << len(possible)
        closures = {
            closure_table(n, selected(possible, mask))
            for mask in range(presentations)
        }
        assert closures == closed_family_tables(n)
        stats["presentations"] += presentations
        stats["closure_operators"] += len(closures)
        cache[n] = {}
        for closure in sorted(closures):
            sound = sound_rules(n, closure)
            primes = prime_rules(n, closure)
            bases = all_bases(n, closure, primes)
            cache[n][closure] = (sound, primes, bases)
            assert bases
            assert closure_table(n, primes) == closure
            assert progress_edges(n, sound) == progress_edges(n, primes)
            universe = (1 << n) - 1
            assert (sound == primes) == all(
                support == universe ^ (1 << conclusion)
                for support, conclusion in primes)
            for support, conclusion in sound:
                assert any(head == conclusion and body & support == body
                           for body, head in primes)
            profiles = [operation_profile(n, rule) for rule in sound]
            assert len(profiles) == len(set(profiles))
            stats["raw_operation_pairs_distinguished"] += (
                len(sound) * (len(sound) - 1) // 2)
            # Every rule has its own one-step invocation from its support.
            for support, conclusion in sound:
                assert operation_profile(n, (support, conclusion))[support] == (
                    support | (1 << conclusion))
                assert not support & (1 << conclusion)
            unavoidable = frozenset(
                rule for rule in primes
                if closure_table(n, tuple(other for other in primes
                                          if other != rule)) != closure)
            intersection = set(bases[0])
            for basis in bases[1:]:
                intersection.intersection_update(basis)
            assert unavoidable == intersection
            assert (closure_table(n, tuple(sorted(unavoidable))) == closure
                    ) == (len(bases) == 1)
            if len(bases) == 1:
                assert unavoidable == frozenset(bases[0])
                stats["unique_basis_closures"] += 1
            else:
                stats["multiple_basis_closures"] += 1
            for basis in bases:
                assert (progress_edges(n, basis) == progress_edges(n, primes)
                        ) == (basis == primes)
                for rule in set(primes) - set(basis):
                    support, conclusion = rule
                    distance = goal_distance(n, basis, support, conclusion)
                    assert distance is not None and distance >= 2
                    assert (support, support | (1 << conclusion)
                            ) not in progress_edges(n, basis)
                    stats["missing_prime_requires_intermediate_checks"] += 1
            stats["sound_rules"] += len(sound)
            stats["prime_rules"] += len(primes)
            stats["minimal_prime_bases"] += len(bases)
        for closure, (_, primes, bases) in cache[n].items():
            for permutation in permutations(range(n)):
                target = transform_closure(closure, permutation)
                _, target_primes, target_bases = cache[n][target]
                assert {transform_rule(rule, permutation) for rule in primes} == (
                    set(target_primes))
                mapped_bases = {
                    frozenset(transform_rule(rule, permutation) for rule in basis)
                    for basis in bases
                }
                assert mapped_bases == {frozenset(basis) for basis in target_bases}
                stats["relabelings"] += 1
        stats["by_size"].append({
            "atoms": n,
            "presentations": presentations,
            "closure_operators": len(closures),
        })
    return stats, cache


def strict_orders(n: int):
    pairs = tuple((left, right) for left in range(n)
                  for right in range(n) if left != right)
    for mask in range(1 << len(pairs)):
        relation = frozenset(selected(pairs, mask))
        if any((right, left) in relation for left, right in relation):
            continue
        if any((left, right) in relation and (right, last) in relation
               and (left, last) not in relation
               for left in range(n) for right in range(n)
               for last in range(n)):
            continue
        yield relation


def all_paths(edges: frozenset[tuple[int, int]], left: int, right: int):
    def extend(path: tuple[int, ...]):
        endpoint = path[-1]
        if endpoint == right:
            yield path
            return
        for source, following in sorted(edges):
            if source == endpoint:
                assert following not in path
                yield from extend(path + (following,))
    yield from extend((left,))


def verify_orders() -> dict:
    stats = {
        "labeled_strict_orders": 0,
        "comparable_pairs": 0,
        "cover_pairs": 0,
        "saturated_factorization_paths": 0,
        "noncover_macro_materialization_disagreements": 0,
        "parallel_factorization_endpoint_pairs": 0,
        "orders_with_faithful_path_to_contract_quotient": 0,
        "by_size": [],
    }
    for n in range(5):
        count = 0
        for relation in strict_orders(n):
            count += 1
            primes = tuple(sorted((1 << left, right) for left, right in relation))
            closure = closure_table(n, primes)
            assert prime_rules(n, closure) == primes
            covers = frozenset(
                (left, right) for left, right in relation
                if not any((left, middle) in relation and
                           (middle, right) in relation
                           for middle in range(n)))
            cover_rules = tuple(sorted((1 << left, right)
                                       for left, right in covers))
            assert closure_table(n, cover_rules) == closure
            assert all_bases(n, closure, primes) == (cover_rules,)
            assert (primes == cover_rules) == (not any(
                (left, middle) in relation and (middle, right) in relation
                for left in range(n) for middle in range(n)
                for right in range(n)))
            parallel_pairs = 0
            for left, right in sorted(relation):
                paths = tuple(all_paths(covers, left, right))
                assert paths
                assert len(paths) == len(set(paths))
                assert all(path[0] == left and path[-1] == right
                           for path in paths)
                if len(paths) > 1:
                    parallel_pairs += 1
                    stats["parallel_factorization_endpoint_pairs"] += 1
                for path in paths:
                    assert all((path[i], path[i + 1]) in covers
                               for i in range(len(path) - 1))
                    # All protocols export the same target judgment.
                    assert path[-1] == right
                    # If every intermediate is materialized publicly, any
                    # nontrivial expansion differs from the direct update.
                    macro_state = (1 << left) | (1 << right)
                    protocol_state = sum(1 << vertex for vertex in path)
                    assert (macro_state == protocol_state) == (len(path) == 2)
                    if len(path) > 2:
                        assert (left, right) not in covers
                        stats["noncover_macro_materialization_disagreements"] += 1
                stats["saturated_factorization_paths"] += len(paths)
            if not parallel_pairs:
                stats["orders_with_faithful_path_to_contract_quotient"] += 1
            stats["comparable_pairs"] += len(relation)
            stats["cover_pairs"] += len(covers)
        stats["labeled_strict_orders"] += count
        stats["by_size"].append({"atoms": n, "strict_orders": count})
    return stats


def verify_selector_obstruction(cache: dict[int, dict[Closure, tuple]]) -> dict:
    n = 3
    universe = (1 << n) - 1
    closure = tuple(0 if support == 0 else universe
                    for support in range(1 << n))
    _, primes, bases = cache[n][closure]
    assert len(primes) == n * (n - 1)
    assert all(support.bit_count() == 1 for support, _ in primes)
    automorphisms = tuple(permutations(range(n)))
    assert all(transform_closure(closure, permutation) == closure
               for permutation in automorphisms)
    invariant_subsets = []
    for mask in range(1 << len(primes)):
        subset = frozenset(selected(primes, mask))
        if all(frozenset(transform_rule(rule, permutation) for rule in subset)
               == subset for permutation in automorphisms):
            invariant_subsets.append(subset)
    assert set(invariant_subsets) == {frozenset(), frozenset(primes)}
    assert not any(frozenset(basis) in invariant_subsets for basis in bases)
    unavoidable = tuple(
        rule for rule in primes
        if closure_table(n, tuple(other for other in primes
                                  if other != rule)) != closure)
    assert unavoidable == ()
    assert closure_table(n, unavoidable) != closure
    return {
        "atoms": n,
        "prime_rules": len(primes),
        "minimal_prime_bases": len(bases),
        "basis_cardinalities": sorted(len(basis) for basis in bases),
        "automorphisms": len(automorphisms),
        "invariant_prime_subsets": len(invariant_subsets),
        "invariant_minimal_bases": 0,
        "unavoidable_primes": len(unavoidable),
    }


def finder_implementable(n: int, available: tuple[int, ...],
                        target: int, supplied: int) -> bool:
    """Independent finite observation-and-reference criterion.

    Calling every read-only finder obtains at least the observations and
    references obtainable by any adaptive sequence of those same finders.
    A private-boundary implementation exists exactly when identical complete
    response profiles demand identical target reports and every successful
    target packet can be assembled from the references actually returned.
    """
    report_by_profile = {}
    for store in range(1 << n):
        if supplied & store != supplied:
            continue
        profile = tuple(support if support & store == support else None
                        for support in available)
        target_success = target & store == target
        if profile in report_by_profile:
            if report_by_profile[profile] != target_success:
                return False
        else:
            report_by_profile[profile] = target_success
        if target_success:
            references = supplied
            for returned in profile:
                if returned is not None:
                    references |= returned
            if target & references != target:
                return False
    return True


def verify_packet_finders() -> dict:
    stats = {
        "support_families": 0,
        "target_and_supplied_reference_profiles": 0,
        "implementable_profiles": 0,
        "complete_private_packet_families": 0,
        "unique_minimal_basis_by_size": [],
    }
    for n in range(4):
        supports = tuple(range(1 << n))
        singleton_family = frozenset(1 << atom for atom in range(n))
        complete_families = []
        for family_mask in range(1 << len(supports)):
            available = selected(supports, family_mask)
            stats["support_families"] += 1
            for supplied in supports:
                for target in supports:
                    public_boundary = target | supplied
                    covered = supplied
                    for support in available:
                        if support & public_boundary == support:
                            covered |= support
                    predicted = target & covered == target
                    observed = finder_implementable(
                        n, available, target, supplied)
                    assert predicted == observed
                    stats["target_and_supplied_reference_profiles"] += 1
                    stats["implementable_profiles"] += int(observed)
            complete = all(finder_implementable(n, available, target, 0)
                           for target in supports)
            assert complete == singleton_family.issubset(available)
            if complete:
                complete_families.append(frozenset(available))
                stats["complete_private_packet_families"] += 1
        minimal = tuple(family for family in complete_families
                        if not any(other < family for other in complete_families))
        assert minimal == (singleton_family,)
        stats["unique_minimal_basis_by_size"].append({
            "judgments": n,
            "nonempty_packet_candidates": (1 << n) - 1,
            "singleton_basis_size": n,
        })
    return stats


def main() -> None:
    horn, cache = verify_horn()
    orders = verify_orders()
    selector = verify_selector_obstruction(cache)
    finders = verify_packet_finders()
    print(json.dumps({
        "status": "all assertions passed",
        "scope": "Finite checks support but do not prove the general theorems.",
        "horn": horn,
        "acyclic_unary_orders": orders,
        "natural_basis_selector_obstruction": selector,
        "packet_finder_factorization": finders,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
