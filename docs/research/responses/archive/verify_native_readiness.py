#!/usr/bin/env python3
"""Finite checks of native specialization and same-entry readiness gluing.

The exhaustive check quantifies over logical readiness predicates satisfying
supplied guarantees. It does not assert that every such predicate is an actual
human mastery state. No packages or network access are required.
"""

from dataclasses import dataclass, field
from itertools import permutations
import json


@dataclass(frozen=True)
class Entry:
    native_id: str
    input_format: str
    report_contract: str
    control_contract: str
    external_requests: tuple[str, ...] = ()
    label: str = field(default="", compare=False)


@dataclass(frozen=True)
class Use:
    entry: Entry
    domain: frozenset[int]


@dataclass(frozen=True)
class Guarantee:
    preparation: str
    use: Use


def native_specialization(left: Use, right: Use) -> bool:
    return left.entry == right.entry and left.domain <= right.domain


def guaranteed_frames(records: tuple[Guarantee, ...], preparation: str, entry: Entry):
    result: set[int] = set()
    for record in records:
        if record.preparation == preparation and record.use.entry == entry:
            result.update(record.use.domain)
    return frozenset(result)


def subsets(items: tuple):
    for mask in range(1 << len(items)):
        yield frozenset(items[i] for i in range(len(items)) if mask & (1 << i))


def verify():
    entry = Entry("common-entry", "native-complete-frame", "full-report", "same-control")
    counts = {
        "preorder_triples": 0,
        "guarantee_families": 0,
        "entailment_queries": 0,
        "monotonicity_checks": 0,
        "idempotence_checks": 0,
        "renaming_checks": 0,
        "boundary_counterexamples": 0,
    }

    for n in range(4):
        frames = tuple(range(n))
        domains = tuple(subsets(frames))
        uses = tuple(Use(entry, domain) for domain in domains)
        for u in uses:
            assert native_specialization(u, u)
            for v in uses:
                assert (
                    native_specialization(u, v) and native_specialization(v, u)
                ) == (u.domain == v.domain)
                for w in uses:
                    if native_specialization(u, v) and native_specialization(v, w):
                        assert native_specialization(u, w)
                    counts["preorder_triples"] += 1

        for family in subsets(domains):
            records = tuple(Guarantee("one-state", Use(entry, domain)) for domain in family)
            union = guaranteed_frames(records, "one-state", entry)
            satisfying_predicates = tuple(
                predicate for predicate in domains
                if all(domain <= predicate for domain in family)
            )
            assert satisfying_predicates
            for query in domains:
                entailed = all(query <= predicate for predicate in satisfying_predicates)
                assert entailed == (query <= union)
                counts["entailment_queries"] += 1
            closed_family = frozenset(domain for domain in domains if domain <= union)
            closed_records = tuple(
                Guarantee("one-state", Use(entry, domain)) for domain in closed_family
            )
            assert guaranteed_frames(closed_records, "one-state", entry) == union
            counts["idempotence_checks"] += 1
            for added in domains:
                enlarged = records + (Guarantee("one-state", Use(entry, added)),)
                assert union <= guaranteed_frames(enlarged, "one-state", entry)
                counts["monotonicity_checks"] += 1
            for permutation in permutations(frames):
                def rename(domain):
                    return frozenset(permutation[i] for i in domain)
                renamed_records = tuple(
                    Guarantee("renamed-state", Use(entry, rename(domain)))
                    for domain in family
                )
                assert guaranteed_frames(renamed_records, "renamed-state", entry) == rename(union)
                counts["renaming_checks"] += 1
            counts["guarantee_families"] += 1

    # The same actual entry can glue its guarantees without choosing a case.
    first, second, both = frozenset({0}), frozenset({1}), frozenset({0, 1})
    same_state = (
        Guarantee("same-state", Use(entry, first)),
        Guarantee("same-state", Use(entry, second)),
    )
    assert guaranteed_frames(same_state, "same-state", entry) == both

    # Separate potential-state witnesses do not provide one joint guarantee.
    different_states = (
        Guarantee("state-a", Use(entry, first)),
        Guarantee("state-b", Use(entry, second)),
    )
    assert guaranteed_frames(different_states, "state-a", entry) == first
    assert guaranteed_frames(different_states, "state-b", entry) == second
    counts["boundary_counterexamples"] += 1

    # A closed-case interface does not supply the common parameterized entry.
    case_a = Entry("closed-a", "fixed-a-frame", "full-report", "case-a-control")
    case_b = Entry("closed-b", "fixed-b-frame", "full-report", "case-b-control")
    closed_cases = (
        Guarantee("one-state", Use(case_a, first)),
        Guarantee("one-state", Use(case_b, second)),
    )
    assert not guaranteed_frames(closed_cases, "one-state", entry)
    counts["boundary_counterexamples"] += 1

    # A supplied mode tag is part of the native frame, even with the same name.
    tagged = Entry("common-entry", "mode-tag-plus-frame", "full-report", "same-control")
    assert not native_specialization(Use(entry, first), Use(tagged, both))
    counts["boundary_counterexamples"] += 1

    # Neither an input decoder nor a result projection is introduced for free.
    encoded = Entry("common-entry", "encoded-frame", "full-report", "same-control")
    projected = Entry("common-entry", "native-complete-frame", "projected-report", "same-control")
    assert not native_specialization(Use(entry, first), Use(encoded, both))
    assert not native_specialization(Use(projected, first), Use(entry, both))
    counts["boundary_counterexamples"] += 2

    # Equal final results do not erase a different endogenous-control protocol.
    asks_control = Entry("common-entry", "native-complete-frame", "full-report",
                         "requests-next-method", ("next-method",))
    assert not native_specialization(Use(entry, first), Use(asks_control, both))
    counts["boundary_counterexamples"] += 1

    # A transparent alias is the same entry, with all native contracts intact.
    alias = Entry("common-entry", "native-complete-frame", "full-report", "same-control", label="alias")
    assert native_specialization(Use(entry, first), Use(alias, both))

    # Potential qualification alone does not require separating partial states.
    correlated_states = (frozenset(), frozenset({"u", "v"}))
    assert any("u" in state for state in correlated_states)
    assert any("v" in state for state in correlated_states)
    assert not any("u" in state and "v" not in state for state in correlated_states)
    counts["boundary_counterexamples"] += 1

    return {
        "status": "passed",
        "counts": counts,
        "scope": "exact logical consequences of same-state, same-native-entry readiness guarantees",
        "not_claimed": "realizability of every logical readiness predicate as a human mastery state",
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
