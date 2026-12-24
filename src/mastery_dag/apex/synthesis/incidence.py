"""Bounded condition splitting for fixed-incidence output leaves."""

from collections import defaultdict

from . import structure
from .scan import Code, L, O, r


def _conditions(rows):
    public = tuple(dict(structure.paths(raw, raw.entries[0])) for raw, _ in rows)
    union = set().union(*public)
    common = set.intersection(*(set(row) for row in public))
    seen = set()

    def split(path, label, cases):
        if len(cases) < 2 or len(rows) - len(cases) < 2:
            return
        # Equivalent observed partitions don't add evidence for a new branch.
        signature = cases if 0 in cases else frozenset(range(len(rows))) - cases
        if signature not in seen:
            seen.add(signature)
            yield path, label, cases

    for path in sorted(union - common):
        if path[:-1] in common:
            yield from split(path, None, frozenset(i for i, row in enumerate(public)
                                                   if path in row))
    for path in sorted(common - {()}):
        groups = defaultdict(set)
        for i, (raw, _) in enumerate(rows):
            groups[raw.labels[public[i][path]]].add(i)
        for label, cases in sorted(groups.items()):
            yield from split(path, label, frozenset(cases))


def _plan(rows, depth):
    leaf = next(structure.fixed(rows), None)
    if leaf:
        yield leaf[:2]
        return
    shapes = {answers[0].links for _, answers in rows}
    if not depth or len(shapes) > 2 ** depth:
        return
    for path, label, cases in _conditions(rows):
        positive = tuple(row for i, row in enumerate(rows) if i in cases)
        negative = tuple(row for i, row in enumerate(rows) if i not in cases)
        if all({answers[0].links for _, answers in arm} == shapes for arm in (positive, negative)):
            continue
        # Fit both branches to their whole support before emitting a program.
        left = next(_plan(positive, depth - 1), None)
        if left:
            right = next(_plan(negative, depth - 1), None)
            if right:
                yield f'B split {path} {label}: {left[0]} / {right[0]}', (path, label, left[1], right[1])


def generate(rows):
    def emit(plan):
        if not isinstance(plan, tuple):
            for instruction in plan.code:
                code.emit(instruction.op, *instruction.args)
            return
        path, label, positive, negative = plan
        code.path(1, 0, path)
        if label is None:
            branch = code.emit(O.EQ, r[1], L(None), 0)
        else:
            code.emit(O.READ, r[1], r[1])
            branch = code.emit(O.NE, r[1], L(label), 0)
        emit(positive)
        code.patch(branch)
        emit(negative)

    if len({answers[0].links for _, answers in rows}) < 2:
        return
    for description, plan in _plan(rows, 2):
        code = Code()
        emit(plan)
        yield description, code.done(), set()
