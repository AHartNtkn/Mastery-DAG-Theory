#!/usr/bin/env python3
"""Finite checks for A1 source-equivalence claims (Python standard library).

These exhaustive checks corroborate the stated finite examples and bounds.
They do not replace the general proofs or establish claims outside those bounds.
Run with: python3 verify_a1_finite.py
"""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product


def subsets(mask):
    """All submasks, including zero and mask."""
    result = mask
    while True:
        yield result
        if result == 0:
            return
        result = (result - 1) & mask


def closure_systems(n):
    """Enumerate every intersection-closed family containing the full set."""
    top = (1 << n) - 1
    for code in range(1 << (1 << n)):
        if not (code >> top) & 1:
            continue
        family = tuple(a for a in range(1 << n) if (code >> a) & 1)
        member = set(family)
        if all((a & b) in member for a in family for b in family):
            yield family


def closure_table(n, family):
    top = (1 << n) - 1
    result = []
    for premise in range(1 << n):
        value = top
        for closed in family:
            if premise & ~closed == 0:
                value &= closed
        result.append(value)
    return tuple(result)


def check_closures():
    counts = []
    new_entailments = 0
    entailment_cases = 0
    prime_rule_count = 0
    for n in range(4):
        count = 0
        for family in closure_systems(n):
            count += 1
            closure = closure_table(n, family)
            domain = range(1 << n)
            assert all(k & ~closure[k] == 0 for k in domain)
            assert all(closure[closure[k]] == closure[k] for k in domain)
            assert all(closure[k] & ~closure[l] == 0
                       for k in domain for l in domain if k & ~l == 0)
            primes = []
            for p in domain:
                for q in range(n):
                    bit = 1 << q
                    if p & bit or not (closure[p] & bit):
                        continue
                    if all(not (closure[s] & bit)
                           for s in subsets(p) if s != p):
                        primes.append((p, q))
            prime_rule_count += len(primes)
            for k in domain:
                for q in range(n):
                    entailment_cases += 1
                    bit = 1 << q
                    entailed = bool(closure[k] & bit)
                    countermodels = tuple(f for f in family
                                          if k & ~f == 0 and not (f & bit))
                    assert (not entailed) == bool(countermodels)
                    if not entailed:
                        assert closure[k] in countermodels
                    if entailed and not (k & bit):
                        new_entailments += 1
                        witnesses = [(p, r) for p, r in primes
                                     if r == q and p & ~k == 0]
                        assert witnesses
                        assert all(closure[p] & bit for p, _ in witnesses)
            # Every closed-set presentation determines exactly this closure.
            assert {k for k in domain if closure[k] == k} == set(family)
        counts.append(count)
    assert counts == [1, 2, 7, 61]
    print("Closure operators for n=0,1,2,3:", counts)
    print("  Entailment/countermodel cases:", entailment_cases)
    print("  Newly entailed conclusions with minimal-support witnesses:",
          new_entailments)
    print("  Minimal-premise rules checked:", prime_rule_count)


@lru_cache(maxsize=None)
def partitions(n):
    """Canonical partitions of {0,...,n-1}; blocks are nonzero bitmasks."""
    if n == 0:
        return ((),)
    last = 1 << (n - 1)
    answer = set()
    for previous in partitions(n - 1):
        answer.add(tuple(sorted(previous + (last,))))
        for i in range(len(previous)):
            new = list(previous)
            new[i] |= last
            answer.add(tuple(sorted(new)))
    return tuple(sorted(answer))


def cell(partition, x):
    bit = 1 << x
    return next(block for block in partition if block & bit)


def refines(finer, coarser):
    return all(any(block & ~large == 0 for large in coarser)
               for block in finer)


def joint_partition(n, tests):
    answer = ((1 << n) - 1,)
    for test in tests:
        answer = tuple(sorted(a & b for a in answer for b in test if a & b))
    return answer


def adaptive_test_possible(initial, tests, target):
    """Exhaustive decision-tree existence, independent of joint refinement."""
    @lru_cache(maxsize=None)
    def solve(worlds, remaining):
        if any(worlds & ~answer == 0 for answer in target):
            return True
        for index in remaining:
            branches = tuple(worlds & block for block in tests[index]
                             if worlds & block)
            if len(branches) <= 1:
                continue
            later = tuple(i for i in remaining if i != index)
            if all(solve(branch, later) for branch in branches):
                return True
        return False

    return all(solve(worlds, tuple(range(len(tests)))) for worlds in initial)


def check_partitions_and_protocols():
    partition_counts = [len(partitions(n)) for n in range(1, 5)]
    assert partition_counts == [1, 2, 5, 15]
    partition_pairs = 0
    observation_functions = 0
    for n in range(1, 5):
        all_parts = partitions(n)
        top = (1 << n) - 1
        for partition in all_parts:
            assert sum(partition) == top
            assert all(not (a & b) for a, b in combinations(partition, 2))
            assert refines(partition, partition)
        for finer in all_parts:
            for coarser in all_parts:
                partition_pairs += 1
                by_indistinguishability = all(
                    cell(finer, x) != cell(finer, y)
                    or cell(coarser, x) == cell(coarser, y)
                    for x in range(n) for y in range(n))
                assert refines(finer, coarser) == by_indistinguishability
        # Every observation X -> A, |A| <= |X|, has a partition quotient.
        for size in range(1, n + 1):
            for outputs in product(range(size), repeat=n):
                observation_functions += 1
                fibers = tuple(sorted(
                    sum(1 << x for x in range(n) if outputs[x] == y)
                    for y in set(outputs)))
                assert fibers in all_parts
                quotient_output = {
                    block: outputs[next(x for x in range(n) if block & (1 << x))]
                    for block in fibers
                }
                assert len(set(quotient_output.values())) == len(fibers)
                assert all(quotient_output[cell(fibers, x)] == outputs[x]
                           for x in range(n))

    protocol_cases = 0
    for n in range(1, 4):
        all_parts = partitions(n)
        for selected in range(1 << len(all_parts)):
            tests = tuple(p for i, p in enumerate(all_parts)
                          if (selected >> i) & 1)
            for initial in all_parts:
                joint = joint_partition(n, (initial,) + tests)
                for target in all_parts:
                    protocol_cases += 1
                    tree_exists = adaptive_test_possible(initial, tests, target)
                    condition = refines(joint, target)
                    assert tree_exists == condition
                    indistinguishable_condition = all(
                        cell(initial, x) != cell(initial, y)
                        or any(cell(test, x) != cell(test, y) for test in tests)
                        or cell(target, x) == cell(target, y)
                        for x in range(n) for y in range(n))
                    assert condition == indistinguishable_condition
    print("Partitions for |X|=1,2,3,4:", partition_counts)
    print("  Partition-refinement pairs checked:", partition_pairs)
    print("  Observation-function quotient factorizations checked:",
          observation_functions)
    print("  Protocol/initial-information/target cases checked:", protocol_cases)


def query_method(premises, supports):
    """Search ordered supports; cache both positive and negative answers."""
    trace = []
    answers = {}
    for support in supports:
        applicable = True
        for atom in support:
            if atom not in answers:
                answers[atom] = bool(premises & (1 << atom))
                trace.append(("ask", atom, answers[atom]))
            if not answers[atom]:
                applicable = False
                break
        if applicable:
            support_mask = sum(1 << atom for atom in support)
            trace.append(("offer_support", support_mask, "d"))
            trace.append(("assert", "d"))
            trace.append(("assert", "e"))
            return True, tuple(trace)
    trace.append(("not_entailed", "e"))
    return False, tuple(trace)


def check_same_input_methods():
    query_counts = []
    for premises in range(8):
        left, trace_left = query_method(premises, ((0, 1), (1, 2)))
        right, trace_right = query_method(premises, ((2, 1), (1, 0)))
        entailed = bool((premises & 3) == 3 or (premises & 6) == 6)
        assert left == right == entailed
        assert trace_left != trace_right
        count_left = sum(event[0] == "ask" for event in trace_left)
        count_right = sum(event[0] == "ask" for event in trace_right)
        query_counts.append((premises, count_left, count_right))
    assert query_counts == [(0, 2, 2), (1, 2, 2), (2, 3, 3), (3, 2, 3),
                            (4, 2, 2), (5, 2, 2), (6, 3, 2), (7, 2, 2)]
    # Merely knowing that e is entailed does not select a valid support.
    positive_worlds = (3, 6, 7)
    assert not any(all(support & ~w == 0 for w in positive_worlds)
                   for support in (3, 6))

    # Horn theory ab=>d, bc=>d, d=>e; ab=>e is also minimal-premise.
    # Bit positions 0..4 name a,b,c,d,e respectively.
    def horn_closure(k):
        if k & 3 == 3 or k & 6 == 6:
            k |= 8
        if k & 8:
            k |= 16
        return k

    def run(steps):
        known = 3
        states = [known]
        for premises, conclusion in steps:
            assert premises & ~known == 0
            assert horn_closure(premises) & conclusion
            assert not (known & conclusion)
            assert all(not (horn_closure(s) & conclusion)
                       for s in subsets(premises) if s != premises)
            known |= conclusion
            states.append(known)
        return tuple(states)

    direct_first = run(((3, 16), (3, 8)))
    intermediate_first = run(((3, 8), (8, 16)))
    assert direct_first == (3, 19, 27)
    assert intermediate_first == (3, 11, 27)
    assert direct_first[0] == intermediate_first[0]
    assert direct_first[-1] == intermediate_first[-1]
    assert direct_first[1] != intermediate_first[1]
    print("Same-input support-search query counts (premise bitmask, L, R):",
          query_counts)
    print("  Same-endpoint Horn proof-state traces:",
          direct_first, intermediate_first)


def validate_stream_machine(n, closure, order):
    """Check one uniform finite-state method on ALL finite words over J.

    Explicit choices: the supplied closure table and the supplied scan order.
    The program scans once before reading, then again after every Read event.
    For every q it records the test q in C(seen). A positive test permits a
    separate Assert event if q has neither been supplied nor emitted earlier.
    End is accepted only after a completed scan; it returns seen | emitted.

    The reference semantics separately tracks supplied and known judgments.
    Breadth-first exploration visits the complete finite product of reachable
    machine and reference states, including loops for arbitrarily long words.
    This is finite-state verification, not enumeration of words up to a bound.
    """
    # State: machine_seen, machine_emitted, scan_index, pending_assert,
    #        reference_supplied, reference_known.
    initial = (0, 0, 0, False, 0, 0)
    reachable = {initial}
    queue = deque((initial,))
    counts = Counter()
    while queue:
        state = queue.popleft()
        seen, emitted, index, pending, supplied, known = state
        assert seen == supplied
        assert known == (seen | emitted)
        assert known & ~closure[supplied] == 0
        successors = []
        if index == n:
            assert not pending
            # End uses the program's stored data, independently checked against C.
            returned = seen | emitted
            assert returned == closure[supplied]
            counts["end_checks"] += 1
            for atom in range(n):
                bit = 1 << atom
                successors.append((
                    ("read", atom),
                    (seen | bit, emitted, 0, False,
                     supplied | bit, known | bit)))
        elif pending:
            atom = order[index]
            bit = 1 << atom
            assert not (known & bit)
            assert closure[supplied] & bit
            assert closure[known] & bit
            successors.append((
                ("assert", atom),
                (seen, emitted | bit, index + 1, False,
                 supplied, known | bit)))
        else:
            atom = order[index]
            bit = 1 << atom
            answer = bool(closure[seen] & bit)
            assert answer == bool(closure[supplied] & bit)
            new_assertion = answer and not ((seen | emitted) & bit)
            successors.append((
                ("test_entails", atom, answer),
                (seen, emitted, index if new_assertion else index + 1,
                 bool(new_assertion), supplied, known)))
        for event, target in successors:
            counts[event[0]] += 1
            counts["transitions"] += 1
            if target not in reachable:
                reachable.add(target)
                queue.append(target)
    counts["states"] = len(reachable)
    # Each non-ready internal path advances its scan after at most two steps.
    # Hence every reachable state reaches a ready/End state without a new Read.
    assert all(0 <= state[2] <= n for state in reachable)
    return counts


def check_uniform_stream_methods():
    totals = Counter()
    per_size = []
    for n in range(4):
        size_totals = Counter()
        for family in closure_systems(n):
            closure = closure_table(n, family)
            for order in permutations(range(n)):
                size_totals.update(validate_stream_machine(n, closure, order))
                size_totals["instances"] += 1
        per_size.append((n, size_totals["instances"], size_totals["states"],
                         size_totals["transitions"], size_totals["end_checks"]))
        totals.update(size_totals)
    assert totals["instances"] == 383
    assert totals["transitions"] == (totals["read"] + totals["test_entails"]
                                      + totals["assert"])
    print("Uniform stream method, all finite words, all scan orders:")
    print("  (n, theory/order pairs, reachable product states, transitions, "
          "End checks):", per_size)
    print("  Totals:", dict(sorted(totals.items())))
    print("  Each product is completely explored; no word-length cutoff is used.")


def compose(p, q):
    return tuple(p[q[x]] for x in range(len(p)))


def power(p, exponent):
    result = tuple(range(len(p)))
    for _ in range(exponent):
        result = compose(p, result)
    return result


def cyclic_actions(order, size):
    identity = tuple(range(size))
    return tuple(tuple(power(p, i) for i in range(order))
                 for p in permutations(range(size))
                 if power(p, order) == identity)


def symmetric_three_actions(size):
    """All S3 actions via r^3=s^2=1 and s*r*s=r^-1."""
    identity = tuple(range(size))
    result = set()
    for r in permutations(range(size)):
        if power(r, 3) != identity:
            continue
        for s in permutations(range(size)):
            if power(s, 2) != identity:
                continue
            if compose(s, compose(r, s)) != power(r, 2):
                continue
            # All actions use this same ordering of abstract group elements.
            result.add(tuple(compose(power(r, i), power(s, j))
                             for j in range(2) for i in range(3)))
    return tuple(sorted(result))


def relation_orbits(action_x, action_y):
    nx, ny = len(action_x[0]), len(action_y[0])
    unused = set(range(nx * ny))
    result = []
    while unused:
        point = min(unused)
        x, y = divmod(point, ny)
        orbit = {gx[x] * ny + gy[y] for gx, gy in zip(action_x, action_y)}
        assert point in orbit
        assert orbit <= unused
        unused -= orbit
        result.append(sum(1 << p for p in orbit))
    return tuple(result)


def check_selector_criterion():
    groups = (
        ("C2", lambda size: cyclic_actions(2, size)),
        ("C3", lambda size: cyclic_actions(3, size)),
        ("S3", symmetric_three_actions),
    )
    total_relations = 0
    for name, actions_for_size in groups:
        actions = [(size, action) for size in range(1, 4)
                   for action in actions_for_size(size)]
        relation_count = 0
        for nx, action_x in actions:
            for ny, action_y in actions:
                orbits = relation_orbits(action_x, action_y)
                equivariant_graphs = []
                for values in product(range(ny), repeat=nx):
                    if all(values[gx[x]] == gy[values[x]]
                           for gx, gy in zip(action_x, action_y)
                           for x in range(nx)):
                        equivariant_graphs.append(
                            sum(1 << (x * ny + values[x]) for x in range(nx)))
                stabilizer_fixed = []
                for x in range(nx):
                    stable = [y for y in range(ny)
                              if all(gx[x] != x or gy[y] == y
                                     for gx, gy in zip(action_x, action_y))]
                    stabilizer_fixed.append(stable)
                for selection in range(1 << len(orbits)):
                    relation_count += 1
                    relation = 0
                    for i, orbit in enumerate(orbits):
                        if (selection >> i) & 1:
                            relation |= orbit
                    selector_exists = any(graph & ~relation == 0
                                          for graph in equivariant_graphs)
                    fixed_point_condition = all(
                        any(relation & (1 << (x * ny + y))
                            for y in stabilizer_fixed[x])
                        for x in range(nx))
                    assert selector_exists == fixed_point_condition
        total_relations += relation_count
        print(f"{name} selector checks: {len(actions)} actions of sizes 1..3, "
              f"{relation_count} invariant relations")
    # A one-point domain with trivial C2 action cannot select from a free pair.
    trivial = cyclic_actions(2, 1)[0]
    free_pair = next(a for a in cyclic_actions(2, 2) if a[1] == (1, 0))
    assert all(not all(f[trivial[g][0]] == free_pair[g][f[0]]
                       for g in range(2))
               for f in product(range(2), repeat=1))
    print("  Total invariant-relation selector cases:", total_relations)


def main():
    check_closures()
    check_partitions_and_protocols()
    check_same_input_methods()
    check_uniform_stream_methods()
    check_selector_criterion()
    print("PASS: all finite checks completed; the bounds above are explicit.")


if __name__ == "__main__":
    main()
