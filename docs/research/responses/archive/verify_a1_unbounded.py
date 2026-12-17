#!/usr/bin/env python3
"""A uniform, unbounded-memory premise-record finder and finite checks.

Input: a finite closure table C on J={0,...,n-1} and a finite input stream.
Output: every minimal-support witness mapping each required judgment to an
exact index of a supplied record. Each witness is exported while processing
its greatest selected index, before the next input record is requested.
Empty supports are exported initially.

The executable method accepts arbitrary finite stream lengths and source
sizes. The exhaustive tests below have explicit finite bounds; the separate
latest-index invariant proves soundness, completeness, and no duplication
without an input-length bound. A transcript records source tests, record
reads, position-list lookups, index choices, exports, and stored records.

The supplied table, numeric encoding of judgments, and traversal orders are
explicit computational choices. No claim of routine cognitive effort is made.

Run with: python3 verify_a1_unbounded.py
"""

from collections import Counter
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True, order=True)
class Witness:
    premises: int
    conclusion: int
    references: tuple


def members(mask, n):
    return tuple(j for j in range(n) if mask & (1 << j))


def source_rule_events(n, closure):
    """Compute minimal-premise rules, yielding each source test as it happens."""
    if n < 0 or len(closure) != (1 << n):
        raise ValueError("The closure table must have exactly 2**n entries.")
    top = (1 << n) - 1
    if any(not isinstance(value, int) or value < 0 or value > top
           for value in closure):
        raise ValueError("Every closure-table entry must encode a subset of J.")
    for premises in range(1 << n):
        for conclusion in range(n):
            bit = 1 << conclusion
            conclusion_is_new = not bool(premises & bit)
            yield ("test_new_conclusion", premises, conclusion, conclusion_is_new)
            if not conclusion_is_new:
                continue
            entailed = bool(closure[premises] & bit)
            yield ("source_lookup", premises, conclusion, entailed)
            if not entailed:
                continue
            minimal = True
            # For a monotone closure, testing each one-element deletion suffices.
            for atom in members(premises, n):
                smaller = premises & ~(1 << atom)
                still_entailed = bool(closure[smaller] & bit)
                yield ("source_lookup", smaller, conclusion, still_entailed)
                if still_entailed:
                    minimal = False
                    break
            if minimal:
                yield ("accept_prime_rule", premises, conclusion)


def premise_record_events(n, closure, stream):
    """Online algorithm for every finite source size and every stream length.

    Preconditions: closure is extensive, monotone, and idempotent. Numeric atom
    order, rule order (premise bitmask then conclusion), and increasing record
    order are the carried traversal choices. The stream supplies only judgment
    symbols; this method assigns record indices as they arrive. It neither
    receives the final length nor reads ahead. Each yielded witness can be used
    immediately, and the generator can be suspended, resumed, or closed there.
    """
    rules = []
    for event in source_rule_events(n, closure):
        if event[0] == "accept_prime_rule":
            rules.append((event[1], event[2]))
        yield event
    positions = [[] for _ in range(n)]

    for premises, conclusion in rules:
        if premises == 0:
            yield ("emit_witness", Witness(premises, conclusion, ()))

    last_index = 0
    for index, atom in enumerate(stream, start=1):
        if not isinstance(atom, int) or not 0 <= atom < n:
            raise ValueError("A supplied record names a judgment outside J.")
        last_index = index
        yield ("read_record", index, atom)
        for premises, conclusion in rules:
            required = bool(premises & (1 << atom))
            yield ("test_support_membership", atom, premises, required)
            if not required:
                continue
            domains = []
            for required_atom in members(premises, n):
                if required_atom == atom:
                    choices = (index,)
                    yield ("bind_current_record", atom, index)
                else:
                    choices = tuple(positions[required_atom])
                    yield ("lookup_position_list", required_atom, choices)
                domains.append((required_atom, choices))

            # Explicit stack implements depth-first Cartesian-product search.
            # No recursive Python call stack or fixed input-size bound is used.
            stack = [(0, ())]
            while stack:
                depth, chosen = stack.pop()
                yield ("visit_assignment", depth, chosen)
                if depth == len(domains):
                    yield ("emit_witness", Witness(premises, conclusion, chosen))
                    continue
                required_atom, choices = domains[depth]
                yield ("enumerate_indices", required_atom, choices)
                # Reverse stack pushes preserve increasing-index visit order.
                for position in reversed(choices):
                    extended = chosen + ((required_atom, position),)
                    stack.append((depth + 1, extended))
                    yield ("schedule_index", required_atom, position)
        positions[atom].append(index)
        yield ("store_position", atom, index)
    yield ("end", last_index)


def find_premise_records(n, closure, stream):
    """Collect the online events for verification, without changing the method."""
    transcript = tuple(premise_record_events(n, closure, stream))
    emitted = tuple(event[1] for event in transcript if event[0] == "emit_witness")
    return emitted, transcript


def submasks(mask):
    value = mask
    while True:
        yield value
        if value == 0:
            return
        value = (value - 1) & mask


def closure_systems(n):
    """Every intersection-closed family containing the full judgment set."""
    top = (1 << n) - 1
    for code in range(1 << (1 << n)):
        if not ((code >> top) & 1):
            continue
        family = tuple(k for k in range(1 << n) if (code >> k) & 1)
        family_set = set(family)
        if all((a & b) in family_set for a in family for b in family):
            yield family


def closure_table(n, family):
    top = (1 << n) - 1
    values = []
    for supplied in range(1 << n):
        value = top
        for closed in family:
            if supplied & ~closed == 0:
                value &= closed
        values.append(value)
    return tuple(values)


def independent_rules(n, closure):
    """Reference definition checks ALL proper subsets, independently of finder."""
    rules = []
    for premises in range(1 << n):
        for conclusion in range(n):
            bit = 1 << conclusion
            if premises & bit or not (closure[premises] & bit):
                continue
            if all(not (closure[smaller] & bit)
                   for smaller in submasks(premises) if smaller != premises):
                rules.append((premises, conclusion))
    return tuple(rules)


def expected_witnesses(n, rules, word):
    """Brute-force ALL maps from support judgments to full-word indices."""
    expected = set()
    for premises, conclusion in rules:
        required = members(premises, n)
        for indices in product(range(1, len(word) + 1), repeat=len(required)):
            if all(word[index - 1] == atom
                   for atom, index in zip(required, indices)):
                expected.add(Witness(premises, conclusion,
                                     tuple(zip(required, indices))))
    return expected


def validate_transcript(n, closure, rules, word, actual, transcript):
    """Independently check references, timing, source tests, and position reads."""
    rule_set = set(rules)
    supplied = []
    position_lists = [[] for _ in range(n)]
    exported = []
    counts = Counter()
    for event in transcript:
        tag = event[0]
        counts[tag] += 1
        if tag == "source_lookup":
            _, premises, conclusion, answer = event
            assert answer == bool(closure[premises] & (1 << conclusion))
        elif tag == "test_new_conclusion":
            _, premises, conclusion, answer = event
            assert answer == (not bool(premises & (1 << conclusion)))
        elif tag == "accept_prime_rule":
            assert (event[1], event[2]) in rule_set
        elif tag == "read_record":
            _, index, atom = event
            assert index == len(supplied) + 1
            assert word[index - 1] == atom
            supplied.append(atom)
        elif tag == "test_support_membership":
            _, atom, premises, answer = event
            assert answer == bool(premises & (1 << atom))
        elif tag == "bind_current_record":
            _, atom, index = event
            assert index == len(supplied)
            assert supplied[-1] == atom
        elif tag == "lookup_position_list":
            _, atom, positions = event
            assert positions == tuple(position_lists[atom])
            assert all(supplied[position - 1] == atom for position in positions)
            assert all(position < len(supplied) for position in positions)
        elif tag == "emit_witness":
            witness = event[1]
            assert (witness.premises, witness.conclusion) in rule_set
            assert tuple(atom for atom, _ in witness.references) == members(
                witness.premises, n)
            assert all(1 <= index <= len(supplied)
                       and supplied[index - 1] == atom
                       for atom, index in witness.references)
            if witness.references:
                assert max(index for _, index in witness.references) == len(supplied)
            else:
                assert len(supplied) == 0
            exported.append(witness)
        elif tag == "store_position":
            _, atom, index = event
            assert index == len(supplied)
            assert supplied[-1] == atom
            position_lists[atom].append(index)
        elif tag == "end":
            assert event[1] == len(word) == len(supplied)
    assert tuple(exported) == actual
    assert len(actual) == len(set(actual))
    return counts


def check_small_sources_and_words(max_atoms=3, max_length=5):
    totals = Counter()
    rows = []
    for n in range(max_atoms + 1):
        source_count = 0
        word_cases = 0
        output_count = 0
        for family in closure_systems(n):
            source_count += 1
            closure = closure_table(n, family)
            rules = independent_rules(n, closure)
            for length in range(max_length + 1):
                for word in product(range(n), repeat=length):
                    actual, transcript = find_premise_records(n, closure, iter(word))
                    assert set(actual) == expected_witnesses(n, rules, word)
                    totals.update(validate_transcript(
                        n, closure, rules, word, actual, transcript))
                    word_cases += 1
                    output_count += len(actual)
        rows.append((n, source_count, word_cases, output_count))
        totals["theories"] += source_count
        totals["word_cases"] += word_cases
        totals["witnesses"] += output_count
    assert [row[1] for row in rows] == [1, 2, 7, 61]
    print("Exhaustive finite checks (n, closure theories, word cases, witnesses):")
    for row in rows:
        print(" ", row)
    print(f"  Word-length bound: {max_length}")
    print("  Total theories:", totals["theories"])
    print("  Total theory/word cases:", totals["word_cases"])
    print("  Total exported witnesses:", totals["witnesses"])
    print("  Source lookup events:", totals["source_lookup"])
    print("  Position-list lookup events:", totals["lookup_position_list"])
    print("  Enumerated assignment states:", totals["visit_assignment"])
    print("  Index scheduling events:", totals["schedule_index"])
    return totals


def check_growing_witness_families(max_repetitions=8):
    """Check finite instances of the generic proof of infinitely many residuals."""
    target_rules = 0
    checked_words = 0
    for n in range(4):
        for family in closure_systems(n):
            closure = closure_table(n, family)
            for premises, conclusion in independent_rules(n, closure):
                required = members(premises, n)
                if len(required) < 2:
                    continue
                target_rules += 1
                repeated = required[0]
                suffix = required[1:]
                for repetitions in range(max_repetitions + 1):
                    word = (repeated,) * repetitions + suffix
                    actual, _ = find_premise_records(n, closure, iter(word))
                    selected = tuple(w for w in actual
                                     if (w.premises, w.conclusion)
                                     == (premises, conclusion))
                    assert len(selected) == repetitions
                    assert ({dict(w.references)[repeated] for w in selected}
                            == set(range(1, repetitions + 1)))
                    checked_words += 1
    print("Growing families for every checked minimal support of size >=2:")
    print("  Target rules:", target_rules)
    print("  Repetition counts checked: 0..", max_repetitions, sep="")
    print("  Theory/rule/word cases:", checked_words)


def check_online_exports():
    """Target the delivery/suspension property, not another broad sample suite."""
    class CountingInput:
        def __init__(self, values):
            self.values = iter(values)
            self.read_count = 0

        def __iter__(self):
            return self

        def __next__(self):
            value = next(self.values)
            self.read_count += 1
            return value

    # A fact's empty witness is available before even the first input pull.
    fact_input = CountingInput((0,))
    fact_events = premise_record_events(1, (1, 1), fact_input)
    first_witness = next(event[1] for event in fact_events
                         if event[0] == "emit_witness")
    assert first_witness == Witness(0, 0, ())
    assert fact_input.read_count == 0
    fact_events.close()
    assert fact_input.read_count == 0

    # Choose a target from the enumerated theories; no special example is assumed.
    candidates = (
        (closure_table(3, family), premises, conclusion)
        for family in closure_systems(3)
        for premises, conclusion in independent_rules(3, closure_table(3, family))
        if len(members(premises, 3)) >= 2
    )
    closure, premises, conclusion = next(candidates)
    required = members(premises, 3)
    word = required + (required[0],)
    stream = CountingInput(word)
    events = premise_record_events(3, closure, stream)
    prefix = []
    for event in events:
        prefix.append(event)
        if (event[0] == "emit_witness"
                and (event[1].premises, event[1].conclusion)
                == (premises, conclusion)):
            break
    else:
        raise AssertionError("The target support witness was not exported.")
    assert stream.read_count == len(required)
    assert stream.read_count < len(word)
    # The caller can use this witness now; the final record remains unread.
    transcript = tuple(prefix) + tuple(events)
    assert stream.read_count == len(word)
    actual = tuple(event[1] for event in transcript if event[0] == "emit_witness")
    rules = independent_rules(3, closure)
    assert set(actual) == expected_witnesses(3, rules, word)
    validate_transcript(3, closure, rules, word, actual, transcript)
    print("Online delivery checks: facts before input; support before unread "
          "suffix; suspension and resumption preserve the complete transcript.")


def main():
    check_small_sources_and_words()
    check_growing_witness_families()
    check_online_exports()
    print("PASS: all finite checks completed. The algorithm has no stream-length "
          "bound; the all-length correctness argument is the latest-index proof.")


if __name__ == "__main__":
    main()
