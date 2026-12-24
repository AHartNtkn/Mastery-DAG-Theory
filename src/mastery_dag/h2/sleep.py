"""Relation-certified compression proposals for H2 Sleep."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from ..h1 import Box, Clause, Def, GuardKind, Library, Op, Table
from ..h1.syntax import _clause_types, constructors, enum_size


@dataclass(frozen=True)
class Arm:
    definition: int
    clause: int
    arity: int
    body: Clause
    sorts: dict

    @property
    def position(self):
        return self.definition, self.clause

    def label(self, index):
        box = self.body.boxes[index]
        return box.op, box.auxiliary, tuple(self.sorts[w] for w in box.wires)


@dataclass(frozen=True)
class Cut:
    arm: Arm
    indices: tuple

    @property
    def position(self):
        return (*self.arm.position, self.indices)

    @property
    def boxes(self):
        return tuple(self.arm.body.boxes[index] for index in self.indices)

    def disjoint(self, other):
        return (self.arm.position != other.arm.position
                or not set(self.indices).intersection(other.indices))

    def outside(self, removed):
        yield from range(self.arm.arity)
        yield from self.arm.body.guard.wires
        for index, box in enumerate(self.arm.body.boxes):
            if index not in removed:
                yield from box.wires


def _arms(library, signature):
    tags = constructors(library)
    tables = tuple(table.sorts for table in library.tables)
    heads = tuple(definition.sorts for definition in library.definitions)
    return tuple(
        Arm(di, ai, len(definition.sorts), clause,
            _clause_types(library, definition.sorts, clause, tags, tables, heads, signature))
        for di, definition in enumerate(library.definitions)
        for ai, clause in enumerate(definition.clauses)
    )


def _connected(items):
    if not items:
        return False
    outstanding = list(map(set, items[1:]))
    reached = set(items[0])
    while outstanding:
        adjacent = [item for item in outstanding if not item.isdisjoint(reached)]
        if not adjacent:
            return False
        for item in adjacent:
            reached.update(item)
            outstanding.remove(item)
    return True


def _vectors(cuts):
    return tuple(tuple(zip(*(box.wires for box in boxes)))
                 for boxes in zip(*(cut.boxes for cut in cuts)))


def _replace(library, replacements, *, helper=None, table=None):
    definitions = []
    for di, definition in enumerate(library.definitions):
        clauses = []
        for ai, clause in enumerate(definition.clauses):
            changes = replacements.get((di, ai), {})
            boxes = tuple(changes.get(i, box) for i, box in enumerate(clause.boxes))
            clauses.append(Clause(clause.guard, tuple(box for box in boxes if box is not None)))
        definitions.append(Def(definition.sorts, clauses))
    if helper is not None:
        definitions.append(helper)
    tables = library.tables if table is None else (*library.tables, table)
    return Library(library.sorts, tables, definitions, library.entry)


def _boundary(cuts, vectors):
    variables = tuple(dict.fromkeys(vector for ports in vectors for vector in ports))
    exposed = set()
    removed = defaultdict(set)
    for cut in cuts:
        removed[cut.arm.position].update(cut.indices)
    for site, cut in enumerate(cuts):
        outside = set(cut.outside(cut.indices))
        collisions = defaultdict(list)
        for vector in variables:
            wire = vector[site]
            if wire in outside:
                exposed.add(vector)
            collisions[wire].append(vector)
        for aliases in collisions.values():
            if len(aliases) > 1:
                exposed.update(aliases)
    ordered = {}
    for site, cut in enumerate(cuts):
        for wire in cut.outside(removed[cut.arm.position]):
            for vector in variables:
                if vector in exposed and vector[site] == wire:
                    ordered[vector] = None
    for vector in variables:
        if vector in exposed:
            ordered[vector] = None
    return tuple(ordered)


def _factor(library, cuts, work):
    work.charge()
    vectors = _vectors(cuts)
    if not _connected(vectors):
        return None
    boundary = _boundary(cuts, vectors)
    if len(boundary) > 8:
        return None
    numbers = {vector: i for i, vector in enumerate(boundary)}
    template = tuple(
        Box(box.op, tuple(numbers.setdefault(vector, len(numbers)) for vector in ports),
            box.auxiliary)
        for box, ports in zip(cuts[0].boxes, vectors)
    )
    helper = Def(tuple(cuts[0].arm.sorts[vector[0]] for vector in boundary), (Clause(boxes=template),))
    replacements = defaultdict(dict)
    fresh = defaultdict(dict)
    for site, cut in enumerate(cuts):
        local = fresh[cut.arm.position]
        outside = set(cut.outside(cut.indices))
        start = max(cut.arm.sorts, default=-1) + 1
        actuals = tuple(vector[site] if vector[site] in outside
                        else local.setdefault(vector[site], start + len(local))
                        for vector in boundary)
        changes = replacements[cut.arm.position]
        changes.update(dict.fromkeys(cut.indices))
        changes[cut.indices[0]] = Box(Op.CALL, actuals, len(library.definitions))

        # Inlining may rename private wires, but must preserve every port incidence.
        expanded = dict(enumerate(actuals))
        original = {}
        backwards = {}
        for old_box, new_box in zip(cut.boxes, template):
            if (old_box.op, old_box.auxiliary) != (new_box.op, new_box.auxiliary):
                return None
            for source, port in zip(old_box.wires, new_box.wires):
                target = expanded.setdefault(port, (site, port))
                if source in outside and source != target:
                    return None
                if (original.setdefault(source, target) != target
                        or backwards.setdefault(target, source) != source):
                    return None
    return _replace(library, replacements, helper=helper)


def _pairs(first, second, size, seeds, seen, work):
    left, right = seeds
    pairs = tuple(sorted(zip(left, right)))
    if pairs in seen:
        return
    work.charge()
    seen.add(pairs)
    a = Cut(first, left)
    b = Cut(second, right)
    if not a.disjoint(b):
        return
    if len(left) == size:
        yield a, b
        return
    a_boxes, b_boxes = first.body.boxes, second.body.boxes
    attempts = set()
    for ai, bi in pairs:
        for aw, bw in zip(a_boxes[ai].wires, b_boxes[bi].wires):
            for port in range(8):
                for ax, a_box in enumerate(a_boxes):
                    if ax in left or port >= len(a_box.wires) or a_box.wires[port] != aw:
                        continue
                    for bx, b_box in enumerate(b_boxes):
                        if (bx in right or port >= len(b_box.wires) or b_box.wires[port] != bw
                                or (ax, bx) in attempts):
                            continue
                        attempts.add((ax, bx))
                        work.charge()
                        if (first.label(ax) == second.label(bx)
                                and all((i < ax) == (j < bx) for i, j in pairs)):
                            yield from _pairs(first, second, size,
                                              (tuple(sorted((*left, ax))),
                                               tuple(sorted((*right, bx)))), seen, work)


def _families(family, arms, work):
    previous = family[-1]
    pattern = tuple(family[0].arm.label(i) for i in family[0].indices)
    for arm in arms:
        if arm.position < previous.arm.position:
            continue
        eligible = tuple(i for i in range(len(arm.body.boxes))
                         if all(cut.arm.position != arm.position or i not in cut.indices
                                for cut in family))
        for indices in _subsets(eligible, len(pattern), work):
            work.charge()
            cut = Cut(arm, indices)
            if (cut.position > previous.position
                    and tuple(arm.label(i) for i in indices) == pattern
                    and _connected(_vectors((*family, cut)))):
                yield from _families((*family, cut), arms, work)
    yield family


def _factor_moves(library, arms, work):
    occurrences = tuple((arm, i) for arm in arms for i in range(len(arm.body.boxes)))
    emitted = set()
    for size in range(max((len(arm.body.boxes) for arm in arms), default=0), 0, -1):
        seen = defaultdict(set)
        for (a, ai), (b, bi) in combinations(occurrences, 2):
            work.charge()
            if (len(a.body.boxes) < size or len(b.body.boxes) < size
                    or (a.position == b.position and len(a.body.boxes) < 2 * size)
                    or a.label(ai) != b.label(bi)):
                continue
            for pair in _pairs(a, b, size, ((ai,), (bi,)), seen[a.position, b.position], work):
                pair = tuple(sorted(pair, key=lambda cut: cut.position))
                for cuts in _families(pair, arms, work):
                    key = tuple(cut.position for cut in cuts)
                    if key in emitted:
                        continue
                    emitted.add(key)
                    candidate = _factor(library, cuts, work)
                    if candidate is not None:
                        yield candidate


def factor(library, signature, work):
    yield from _factor_moves(library, _arms(library, signature), work)


def _permutations(left, right, work, *, fixed=()):
    if len(left) != len(right):
        return

    def visit(prefix):
        port = len(prefix)
        if port == len(left):
            yield prefix
            return
        for other, sort in enumerate(right):
            work.charge()
            if (sort == left[port] and other not in prefix
                    and (port not in fixed or port == other)):
                yield from visit((*prefix, other))

    yield from visit(())


def _same_table(left, right, permutation):
    return set(left.rows) == {tuple(row[i] for i in permutation) for row in right.rows}


def _bind(mapping, source, target):
    mapping = mapping.copy()
    for left, right in zip(source, target):
        if left in mapping:
            if mapping[left] != right:
                return None
        elif right in mapping.values():
            return None
        else:
            mapping[left] = right
    return mapping


def _equations(library, left, right, permutation, split_targets, work):
    def choices(i, j):
        length = len(library.definitions[i].sorts)
        fixed = range(length) if library.entry in (i, j) else ()
        if not fixed and (i in split_targets or j in split_targets):
            fixed = (length - 1,)
        yield from _permutations(library.definitions[i].sorts, library.definitions[j].sorts,
                                 work, fixed=fixed)

    def include(i, j, ports, paired, bindings):
        work.charge()
        key = i, j
        if key in paired:
            if paired[key] == ports:
                return paired, bindings, ()
            return None
        inverse = [0] * len(ports)
        for p, q in enumerate(ports):
            inverse[q] = p
        if (j, i) in paired and paired[j, i] != tuple(inverse):
            return None
        left_def, right_def = library.definitions[i], library.definitions[j]
        if len(left_def.clauses) != len(right_def.clauses):
            return None
        paired = {**paired, key: ports}
        bindings = bindings.copy()
        pending = []
        for ai, (a, b) in enumerate(zip(left_def.clauses, right_def.clauses)):
            if (a.guard.kind != b.guard.kind or a.guard.auxiliary != b.guard.auxiliary
                    or tuple(ports[w] for w in a.guard.wires) != b.guard.wires
                    or len(a.boxes) != len(b.boxes)):
                return None
            clause = i, j, ai
            bindings[clause] = dict(enumerate(ports))
            pending.extend((a_box, b_box, clause) for a_box, b_box in zip(a.boxes, b.boxes))
        return paired, bindings, tuple(pending)

    def advance(paired, bindings, pending):
        left_box, right_box, clause = pending[0]
        remaining = pending[1:]
        if left_box.op != right_box.op:
            return
        op = left_box.op
        a, b = left_box.auxiliary, right_box.auxiliary
        if op in (Op.CALL, Op.SPLIT):
            permutations = (paired[a, b],) if (a, b) in paired else choices(a, b)
        elif op == Op.TABLE:
            lhs, rhs = library.tables[a], library.tables[b]
            permutations = (ports for ports in _permutations(lhs.sorts, rhs.sorts, work)
                            if _same_table(lhs, rhs, ports))
        elif a == b:
            permutations = (tuple(range(len(left_box.wires))),)
        else:
            return
        for ports in permutations:
            work.charge()
            mapping = _bind(bindings[clause], left_box.wires,
                            (right_box.wires[p] for p in ports))
            if mapping is None:
                continue
            updated = {**bindings, clause: mapping}
            if op in (Op.CALL, Op.SPLIT):
                linked = include(a, b, ports, paired, updated)
                if linked is not None:
                    equations, scope, boxes = linked
                    yield equations, scope, (*boxes, *remaining)
            else:
                yield paired, updated, remaining

    initial = include(left, right, permutation, {}, {})
    if initial is None:
        return False
    agenda = [iter((initial,))]
    while agenda:
        state = next(agenda[-1], None)
        if state is None:
            agenda.pop()
        elif not state[2]:
            return True
        else:
            agenda.append(advance(*state))
    return False


def _merge(library, left, right, ports, *, table=False):
    def relocated(index):
        if index == right:
            return left
        return index - (index > right)

    def rewrite(box):
        if box.op not in ((Op.TABLE,) if table else (Op.CALL, Op.SPLIT)):
            return box
        actuals = box.wires if box.auxiliary != right else tuple(box.wires[p] for p in ports)
        return Box(box.op, actuals, relocated(box.auxiliary))

    definitions = tuple(
        Def(definition.sorts, tuple(
            Clause(clause.guard, tuple(map(rewrite, clause.boxes))) for clause in definition.clauses
        ))
        for i, definition in enumerate(library.definitions) if table or i != right
    )
    tables = library.tables
    if table:
        tables = (*tables[:right], *tables[right + 1:])
    entry = library.entry if table else relocated(library.entry)
    return Library(library.sorts, tables, definitions, entry)


def consolidate(library, signature, work):
    split_targets = {box.auxiliary for definition in library.definitions
                     for clause in definition.clauses for box in clause.boxes
                     if box.op == Op.SPLIT}
    for i, j in combinations(range(len(library.definitions)), 2):
        work.charge()
        left, right = library.definitions[i], library.definitions[j]
        size = len(left.sorts)
        fixed = range(size) if library.entry in (i, j) else ()
        if not fixed and (i in split_targets or j in split_targets):
            fixed = (size - 1,)
        for ports in _permutations(left.sorts, right.sorts, work, fixed=fixed):
            if _equations(library, i, j, ports, split_targets, work):
                work.charge()
                yield _merge(library, i, j, ports)
    for i, j in combinations(range(len(library.tables)), 2):
        work.charge()
        left, right = library.tables[i], library.tables[j]
        for ports in _permutations(left.sorts, right.sorts, work):
            if _same_table(left, right, ports):
                work.charge()
                yield _merge(library, i, j, ports, table=True)


def _subsets(indices, size, work, prefix=()):
    if not size:
        yield prefix
        return
    for i in range(len(indices) - size + 1):
        work.charge()
        yield from _subsets(indices[i + 1:], size - 1, work, (*prefix, indices[i]))


def _enum_fragment(library, arms):
    """Mark enum-only, positive, acyclic call bodies in dependency order."""
    allowed_ops = {Op.EQUAL, Op.LITERAL, Op.TABLE, Op.CALL}
    bodies = defaultdict(list)
    dependencies = {}
    for arm in arms:
        bodies[arm.definition].append(arm)
    for index, rules in bodies.items():
        if all(arm.body.guard.kind in (GuardKind.TRUE, GuardKind.ATOM, GuardKind.ELSE)
               and all(enum_size(library, sort) for sort in arm.sorts.values())
               and all(box.op in allowed_ops for box in arm.body.boxes)
               for arm in rules):
            dependencies[index] = {box.auxiliary for arm in rules for box in arm.body.boxes
                                   if box.op == Op.CALL}
    certified = set()
    while ready := {i for i, deps in dependencies.items() if deps <= certified} - certified:
        certified.update(ready)
    return allowed_ops, certified, bodies


def _propagate(domains, boxes, tables):
    """Filter by supported rows, equalities and literals until no domain changes."""
    while True:
        changed = False
        for box in boxes:
            if box.op == Op.EQUAL:
                left, right = box.wires
                shared = domains[left] & domains[right]
                restrictions = ((left, shared), (right, shared))
            elif box.op == Op.LITERAL:
                wire, = box.wires
                restrictions = ((wire, domains[wire] & {box.auxiliary}),)
            else:
                positions = {}
                first = tuple(positions.setdefault(w, i) for i, w in enumerate(box.wires))
                rows = (row for row in tables[box.auxiliary].rows
                        if all(row[i] == row[j] and row[i] in domains[wire]
                               for i, (j, wire) in enumerate(zip(first, box.wires))))
                sets = [set() for _ in box.wires]
                for row in rows:
                    for support, value in zip(sets, row):
                        support.add(value)
                restrictions = zip(box.wires, sets)
            for wire, values in restrictions:
                if not values:
                    return False
                if values != domains[wire]:
                    domains[wire] = values
                    changed = True
        if not changed:
            return True


def _relation(library, cut, boundary, bodies, work):
    domains = {w: set(range(enum_size(library, cut.arm.sorts[w])))
               for w in dict.fromkeys((*boundary, *(w for box in cut.boxes for w in box.wires)))}
    positive = tuple(box for box in cut.boxes if box.op != Op.CALL)
    calls = tuple(box for box in cut.boxes if box.op == Op.CALL)

    def refinements(candidate, wire, boxes):
        for value in sorted(candidate[wire]):
            work.charge()
            restricted = {**candidate, wire: {value}}
            if _propagate(restricted, boxes, library.tables):
                yield restricted

    def branches(candidate, wires, boxes):
        agenda = [iter((candidate,))]
        while agenda:
            current = next(agenda[-1], None)
            if current is None:
                agenda.pop()
                continue
            wire = min((w for w in wires if len(current[w]) > 1),
                       key=lambda w: len(current[w]), default=None)
            if wire is None:
                yield current
            else:
                agenda.append(refinements(current, wire, boxes))

    def inline(candidate, boxes, pending):
        call = pending[0]
        rules = bodies[call.auxiliary]
        first = rules[0].body.guard
        explicit = {arm.body.guard.auxiliary for arm in rules
                    if arm.body.guard.kind == GuardKind.ATOM}
        for arm in rules:
            work.charge()
            guard = arm.body.guard
            domains = dict(candidate)
            if guard.kind != GuardKind.TRUE:
                operand = call.wires[first.wires[0]]
                allowed = (domains[operand] - explicit if guard.kind == GuardKind.ELSE
                           else domains[operand] & {guard.auxiliary})
                if not allowed:
                    continue
                domains[operand] = allowed
            wires = dict(enumerate(call.wires))
            next_wire = max(domains, default=-1) + 1
            inlined = []
            for box in arm.body.boxes:
                actuals = []
                for port in box.wires:
                    if port not in wires:
                        wires[port] = next_wire
                        domains[next_wire] = set(range(enum_size(library, arm.sorts[port])))
                        next_wire += 1
                    actuals.append(wires[port])
                inlined.append(Box(box.op, actuals, box.auxiliary))
            constraints = (*boxes, *(box for box in inlined if box.op != Op.CALL))
            next_calls = (*(box for box in inlined if box.op == Op.CALL), *pending[1:])
            if _propagate(domains, constraints, library.tables):
                yield domains, constraints, next_calls

    def expanded(candidate):
        agenda = [iter(((candidate, positive, calls),))]
        while agenda:
            state = next(agenda[-1], None)
            if state is None:
                agenda.pop()
            elif not state[2]:
                yield state[:2]
            else:
                agenda.append(inline(*state))

    if not _propagate(domains, positive, library.tables):
        return ()
    rows = []
    for assignment in branches(domains, boundary, positive):
        work.charge()
        for alternative, boxes in expanded(assignment):
            if next(branches(alternative, alternative, boxes), None) is not None:
                rows.append(tuple(next(iter(assignment[w])) for w in boundary))
                if len(rows) == 201:
                    return ()
                break
    return tuple(sorted(rows))


def _extract_moves(library, arms, work):
    allowed, certified, bodies = _enum_fragment(library, arms)
    for size in range(max((len(arm.body.boxes) for arm in arms), default=0), 0, -1):
        for arm in arms:
            eligible = tuple(index for index, box in enumerate(arm.body.boxes)
                             if box.op in allowed
                             and all(enum_size(library, arm.sorts[w]) for w in box.wires)
                             and (box.op != Op.CALL or box.auxiliary in certified))
            for indices in _subsets(eligible, size, work):
                cut = Cut(arm, indices)
                if not _connected(tuple(box.wires for box in cut.boxes)):
                    continue
                boundary = tuple(vector[0] for vector in _boundary((cut,), _vectors((cut,))))
                if not 1 <= len(boundary) <= 5:
                    continue
                rows = _relation(library, cut, boundary, bodies, work)
                if not rows:
                    continue
                sorts = tuple(arm.sorts[w] for w in boundary)
                proposal = Table(sorts, rows)
                index = next((i for i, tab in enumerate(library.tables)
                              if tab.sorts == sorts and tuple(sorted(tab.rows)) == rows),
                             len(library.tables))
                replacement = Box(Op.TABLE, boundary, index)
                if cut.boxes == (replacement,):
                    continue
                work.charge()
                changes = dict.fromkeys(indices)
                changes[indices[0]] = replacement
                yield _replace(library, {arm.position: changes},
                               table=proposal if index == len(library.tables) else None)


def extract(library, signature, work):
    yield from _extract_moves(library, _arms(library, signature), work)


def proposals(library, signature, work):
    """Generate only relation-certified moves; the learner checks formation and replay."""
    arms = _arms(library, signature)
    yield from _factor_moves(library, arms, work)
    yield from consolidate(library, signature, work)
    yield from _extract_moves(library, arms, work)
