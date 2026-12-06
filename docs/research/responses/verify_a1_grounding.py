#!/usr/bin/env python3
"""Independent finite checks of the A1 grounding theorems; stdlib only."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import inf


def subsets_mask(n):
    return range(1 << n)


def partitions(n):
    """Each partition of range(n) once, using sorted block bitmasks."""
    if n == 0:
        yield ()
        return
    bit = 1 << (n - 1)
    for p in partitions(n - 1):
        yield tuple(sorted((*p, bit)))
        for i in range(len(p)):
            yield tuple(sorted((*p[:i], p[i] | bit, *p[i + 1:])))


def possible_answers(s, rows):
    out = (1 << max(r.bit_length() for r in rows)) - 1
    for i, r in enumerate(rows):
        if s & (1 << i):
            out &= r
    return out


def split(s, p):
    return tuple(sorted(s & block for block in p if s & block))


def optimal(rows, interface):
    @lru_cache(None)
    def solve(s):
        if possible_answers(s, rows):
            return 0
        return min(
            (1 + max(solve(b) for b in blocks)
             for p in interface if len(blocks := split(s, p)) > 1),
            default=inf,
        )
    return solve


def brute_winning_sets(rows, interface):
    """Independent bounded-policy reachability, allowing uninformative queries."""
    n = len(rows)
    all_states = set(range(1, 1 << n))
    win = {s for s in all_states if any(
        all(not (s & (1 << i)) or rows[i] & (1 << y) for i in range(n))
        for y in range(max(r.bit_length() for r in rows))
    )}
    distance = {s: 0 for s in win}
    depth = 0
    while True:
        new = set(win)
        for s in all_states - win:
            for p in interface:
                if all(not (s & b) or (s & b) in win for b in p):
                    new.add(s)
                    break
        if new == win:
            return distance
        depth += 1
        distance.update({s: depth for s in new - win})
        win = new


def joint_cells(n, interface):
    signatures = {}
    for i in range(n):
        sig = tuple(next(j for j, b in enumerate(p) if b & (1 << i)) for p in interface)
        signatures[sig] = signatures.get(sig, 0) | (1 << i)
    return tuple(signatures.values())


def verify_partitions():
    counts = []
    instances = states = 0
    for n in range(1, 5):
        ps = list(partitions(n))
        assert len(ps) == len(set(ps))
        counts.append(len(ps))
        # Exhaust all interfaces for n<=3. For n=4 use all singleton and
        # two-query interfaces, the empty interface, and the full interface.
        if n <= 3:
            interfaces = [tuple(p for i, p in enumerate(ps) if mask & (1 << i))
                          for mask in subsets_mask(len(ps))]
        else:
            interfaces = [(), tuple(ps)]
            interfaces += [(p,) for p in ps]
            interfaces += list(combinations(ps, 2))
        for rows in product((1, 2, 3), repeat=n):
            for u in interfaces:
                solve = optimal(rows, u)
                brute = brute_winning_sets(rows, u)
                cells = joint_cells(n, u)
                for s in range(1, 1 << n):
                    d = solve(s)
                    assert d == brute.get(s, inf), (n, rows, u, s, d)
                    suff = all(possible_answers(s & b, rows) for b in cells if s & b)
                    assert suff == (d < inf)
                    states += 1
                instances += 1
    assert counts == [1, 2, 5, 15]
    return counts, instances, states


def verify_linear():
    checked = 0
    for n in range(1, 5):
        size = 1 << n
        xs = range(size)
        full = (1 << size) - 1
        points = tuple((1 << v, full ^ (1 << v)) for v in xs)
        linear = []
        for a in range(1, size):
            zero = sum(1 << v for v in xs if (a & v).bit_count() % 2 == 0)
            assert zero.bit_count() == size // 2
            linear.append((zero, full ^ zero))
        assert len(joint_cells(size, points)) == size
        assert len(joint_cells(size, linear)) == size
        for a in range(1, size):
            rows = tuple(1 << ((a & v).bit_count() % 2) for v in xs)
            assert optimal(rows, tuple(linear))(full) == 1
            assert optimal(rows, points)(full) == size // 2
            checked += 1
    return checked


def verify_boolean_codes():
    count = 0
    for n in range(5):
        for f in product((0, 1), repeat=n):
            def enc(x, b):
                return (x, b ^ f[x])
            domain = set(product(range(n), (0, 1)))
            assert {enc(*z) for z in domain} == domain
            for x, b in domain:
                assert enc(*enc(x, b)) == (x, b)
                _, t = enc(x, b)
                assert (t ^ f[x]) == b
                assert enc(x, 0)[1] == f[x]
            count += 1
        # Independent classification: all fiber permutations are choices
        # of identity or transposition, and all are distinct.
        perms = list(permutations((0, 1)))
        fiber_maps = {tuple(p[b] for p in family for b in (0, 1))
                      for family in product(perms, repeat=n)}
        code_maps = {tuple(b ^ f[x] for x in range(n) for b in (0, 1))
                     for f in product((0, 1), repeat=n)}
        assert fiber_maps == code_maps
    return count


def verify_relation_codes():
    relations = cases = 0
    # Every relation with at most 3 input values and 3 witness names.
    for n in range(1, 4):
        for m in range(4):
            for rows in product(range(1 << m), repeat=n):
                for x in range(n):
                    outputs = tuple(y for y in range(m) if rows[x] & (1 << y))
                    decode_zero = 0 ^ rows[x]
                    assert tuple(y for y in range(m) if decode_zero & (1 << y)) == outputs
                    for e in subsets_mask(m):
                        coded = e ^ rows[x]
                        decoded = coded ^ rows[x]
                        assert decoded == e
                        cases += 1
                relations += 1
    return relations, cases


def verify_parity():
    cases = 0
    # Explicit indistinguishable pairs after omitting any input bit.
    for n in range(1, 10):
        for x in range(1 << n):
            for i in range(n):
                y = x ^ (1 << i)
                assert x & ~(1 << i) == y & ~(1 << i)
                assert x.bit_count() % 2 != y.bit_count() % 2
                cases += 1
    return cases


def main():
    ps, instances, states = verify_partitions()
    print(f'Partitions by size 1..4: {ps}')
    print(f'Finite task/interface instances: {instances}; residual states: {states}')
    print(f'Linear-versus-point target cases: {verify_linear()}')
    print(f'Boolean fiberwise encodings: {verify_boolean_codes()}')
    relations, cases = verify_relation_codes()
    print(f'Relational encodings: {relations}; input/row decoding cases: {cases}')
    print(f'Parity indistinguishability cases: {verify_parity()}')
    print('All assertions passed.')


if __name__ == '__main__':
    main()
