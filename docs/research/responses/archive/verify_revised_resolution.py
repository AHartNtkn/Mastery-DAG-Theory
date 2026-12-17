"""Independent checks for the finite unary sources in the second A1–A2 response."""
from collections import Counter
from itertools import combinations, product


def closure(edges):
    reached = set(edges)
    while True:
        extended = reached | {(a, c) for a, b in reached for x, c in edges if b == x}
        if extended == reached:
            return reached
        reached = extended


def roles(atoms, relation):
    groups = {}
    for a in atoms:
        before = frozenset(x for x, y in relation if y == a)
        after = frozenset(y for x, y in relation if x == a)
        groups.setdefault((before, after), set()).add(a)
    return {frozenset(group) for group in groups.values()}


def subsets(items):
    for size in range(len(items) + 1):
        yield from map(frozenset, combinations(items, size))


def graph(blocks, reached):
    order = {(target, source) for source in blocks for target in blocks
             if any((a, b) in reached for a in source for b in target)}
    indirect = {(a, c) for a, b in order for x, c in order if x == b}
    return blocks, order - indirect


def check_source(atoms, edges, counts):
    reached = closure(edges)
    assumptions = list(subsets(atoms))
    closed = [s for s in assumptions if all(a not in s or b in s for a, b in edges)]
    primitive = roles(atoms, edges)
    consequence_graph = graph(roles(atoms, reached), reached)
    rows = {a: {y for x, y in edges if x == next(iter(block))}
            for block in primitive for a in block}
    assert {(a, b) for a, targets in rows.items() for b in targets} == edges

    for blocks in (primitive, consequence_graph[0]):
        _, covers = graph(blocks, reached)
        paths = closure(covers)
        address = {a: block for block in blocks for a in block}
        for a, b in product(atoms, repeat=2):
            assert ((a, b) in reached) == ((address[b], address[a]) in paths)
        for pre, dep in product(blocks, repeat=2):
            necessary = all(not dep <= s or pre <= s for s in closed)
            assert necessary == (pre == dep or (pre, dep) in paths)
            counts['prerequisite comparisons'] += 1
        for s in assumptions:
            predicted = s | {b for b in atoms if any((address[b], address[a]) in paths for a in s)}
            expected = frozenset.intersection(*(k for k in closed if s <= k))
            assert predicted == expected
    counts['queries per construction'] += len(atoms) * len(assumptions)

    for pair in reached - edges:
        expanded = closure(edges | {pair})
        assert graph(roles(atoms, expanded), expanded) == consequence_graph
        counts['additions'] += 1
    for pair in edges:
        reduced = closure(edges - {pair})
        if pair in reduced:
            assert graph(roles(atoms, reduced), reduced) == consequence_graph
            counts['deletions'] += 1
    counts['sources'] += 1


def main():
    atoms = tuple('vuxyz')
    edges = {('v', 'u'), ('u', 'x'), ('u', 'y'), ('x', 'z'), ('y', 'z')}
    shortcut = edges | {('v', 'x')}
    assert len(roles(atoms, edges)) == 4 and len(roles(atoms, shortcut)) == 5
    for rules in (edges, shortcut):
        assert roles(atoms, closure(rules)) == roles(atoms, edges)
    assert ('v', 'x') not in edges and {('v', 'u'), ('u', 'x')} <= edges
    assert ('v', 'x') in shortcut

    counts = Counter()
    for size in range(6):
        atoms = tuple(range(size))
        for edges in subsets(tuple(combinations(atoms, 2))):
            check_source(atoms, edges, counts)
    assert counts == {'sources': 1100, 'queries per construction': 168146,
                      'prerequisite comparisons': 45614, 'additions': 1225, 'deletions': 1225}
    for name, value in counts.items():
        print(f'{name}: {value}')


if __name__ == '__main__':
    main()
