"""Wake search over typed open H1 clauses."""

from copy import copy
from dataclasses import dataclass, replace
from itertools import combinations

from ..h1 import (
    BOOL, LABEL, REF, Box, Clause, Def, EnumDecl, Guard, GuardKind, Op, Table, Term, run,
)
from ..h1.syntax import constructors, enum_size

from .model import WorkLimit, read_spelling, row_key, spelling
from .reuse import illegal_split_callees, probe, wirings
from .joins import _encoded_size


def public_case(tasks, library, signature, work):
    """Return guards, task-to-arm positions and whether routing was truncated."""
    if len(tasks) == 1:
        return None, (), False
    tuples = [(i,) for i in range(len(signature.entries))]
    refs = [i for i, sort in enumerate(signature.entries) if sort == REF]
    tuples.extend(combinations(refs, 2))
    tags = constructors(library)
    best = None
    truncated = False
    try:
        for order, operands in enumerate(tuples):
            work.charge()
            left = operands[0]
            sort = signature.entries[left]
            if len(operands) == 2:
                right = operands[1]
                cells = [{row.prompt.entries[left] == row.prompt.entries[right]
                          for row in task.rows} for task in tasks]
                work.charge()
                if len(tasks) != 2 or any(len(cell) != 1 for cell in cells) or cells[0] == cells[1]:
                    continue
                guards = (Guard(GuardKind.SAME, operands), Guard(GuardKind.DIFFERENT, operands))
                arms = tuple(0 if True in cell else 1 for cell in cells)
                candidate = ((2, order, ()), guards, arms)
                if best is None or candidate[0] < best[0]:
                    best = candidate
                continue
            if sort == REF:
                continue
            if sort == LABEL:
                kind, domain = GuardKind.ATOM, signature.labels
            elif size := enum_size(library, sort):
                kind, domain = GuardKind.ATOM, range(size)
            else:
                kind = GuardKind.TAG
                domain = [tag for tag, (root, _) in enumerate(tags) if root == sort]
            values = [set(row.prompt.entries[left].tag if kind == GuardKind.TAG
                          else row.prompt.entries[left] for row in task.rows) for task in tasks]
            if sum(map(len, values)) != len(set.union(*values)):
                continue
            for exempt in (None, *range(len(tasks))):
                work.charge()
                named = [(next(iter(cell)), task) for task, cell in enumerate(values)
                         if task != exempt and len(cell) == 1]
                if (len(named) != len(tasks) - (exempt is not None) or not named
                        or any(atom >= 256 for atom, _ in named)):
                    continue
                named.sort()
                guards = tuple(Guard(kind, operands, atom) for atom, _ in named)
                arms = [0] * len(tasks)
                for arm, (_, task) in enumerate(named):
                    arms[task] = arm
                if len(named) != len(domain):
                    if exempt is not None:
                        arms[exempt] = len(guards)
                    guards += (Guard(GuardKind.ELSE),)
                guard_order = (-len(named), tuple(atom for atom, _ in named), kind)
                candidate = ((len(guards), order, guard_order), guards, tuple(arms))
                if len(guards) <= 10 and (best is None or candidate[0] < best[0]):
                    best = candidate
    except WorkLimit:
        truncated = True
    return (None, (), truncated) if best is None else (*best[1:], truncated)


def batch_key(prompt, inputs):
    return prompt.records, tuple(spelling(value) for value in inputs)


def choose_arm(guards, values):
    operands = guards[0].wires
    for index, guard in enumerate(guards):
        kind = guard.kind
        if kind in (GuardKind.TRUE, GuardKind.ELSE):
            return index
        left = values[operands[0]]
        if kind == GuardKind.TAG:
            fits = left.tag == guard.auxiliary
        elif kind == GuardKind.ATOM:
            fits = left == guard.auxiliary
        else:
            fits = (left == values[operands[1]]) == (kind == GuardKind.SAME)
        if fits:
            return index
    return None


@dataclass(frozen=True, slots=True)
class Wire:
    sort: int
    values: tuple
    depth: int = 0
    parent: int | None = None
    recursion_only: bool = False


@dataclass(frozen=True, slots=True)
class Producer:
    box: Box
    inputs: tuple
    outputs: tuple
    obligations: tuple = ()


@dataclass(frozen=True, slots=True)
class Posting:
    rows: tuple


@dataclass(frozen=True, slots=True)
class State:
    library: object
    rows: tuple
    wires: dict
    nodes: tuple = ()
    reserved: tuple = ()

    @property
    def next_wire(self):
        return max((*self.wires, *self.reserved,
                    *(wire for node in self.nodes for wire in node.box.wires)), default=-1) + 1

    def observations(self):
        """Hide duplicate projections kept solely for structural subterm provenance."""
        if any(wire.recursion_only for wire in self.wires.values()):
            return replace(self, wires={i: wire for i, wire in self.wires.items()
                                        if not wire.recursion_only})
        return self


def _same(values, wanted):
    return tuple(map(spelling, values)) == tuple(map(spelling, wanted))


def _tree_size(value):
    count = 0
    stack = [value]
    while stack:
        value = stack.pop()
        if isinstance(value, Term):
            count += 1
            stack.extend(value.fields)
    return count


def _vectors(options, work, prefix=()):
    if len(prefix) == len(options):
        yield prefix
        return
    for wire in options[len(prefix)]:
        work.charge()
        yield from _vectors(options, work, (*prefix, wire))


class Solver:
    def __init__(self, library, signature, profile, budget, work, modes, memo_rows,
                 *, guards=None, occupied=(), restart=()):
        self.signature = signature
        self.profile = profile
        self.budget = budget
        self.work = work
        self.modes = modes
        self.tags = constructors(library)
        self.base_definitions = len(library.definitions)
        self.base_tables = len(library.tables)
        self.guards = guards
        self.occupied = occupied
        self.restart = restart
        self.memo = {}
        self._remember(library, memo_rows)

    def _remember(self, library, rows):
        for row in rows:
            if row.solved is None:
                continue
            key = batch_key(row.prompt, row.prompt.entries)
            value = read_spelling(library, self.signature, row.solved)
            if key in self.memo:
                if (self.memo[key] is None
                        or spelling(self.memo[key][0]) != spelling(value)):
                    self.memo[key] = None
            else:
                self.memo[key] = value, row

    def initial(self, library, rows):
        return State(library, rows, {
            index: Wire(sort, tuple(row.prompt.entries[index] for row in rows))
            for index, sort in enumerate(self.signature.entries)
        }, reserved=(len(self.signature.entries),))

    def probe(self, state, box, inputs, outputs):
        body = (*self.emit(state, inputs), box)
        if not self._arm_fits(body) or not self._fits_image(state.library, body):
            return None
        values = []
        for index, row in enumerate(state.rows):
            status, output = probe(
                state.library, row.prompt, self.profile, (box,),
                {wire: state.wires[wire].values[index] for wire in inputs}, outputs)
            if status != "success":
                return None
            values.append(output)
        return tuple(zip(*values))

    def add(self, state, box, inputs, outputs, values, sorts, *, parent=None,
            obligations=(), recursive=False):
        depth = 1 + max((state.wires[i].depth for i in inputs), default=0)
        if depth > self.budget.d or not outputs or len(box.wires) > 8:
            return None
        wires = dict(state.wires)
        for output, values, sort in zip(outputs, values, sorts):
            if output in wires:
                return None
            wires[output] = Wire(sort, tuple(values), 0 if recursive else depth, parent)
        next_state = replace(state, wires=wires, nodes=(*state.nodes,
                             Producer(box, tuple(inputs), tuple(outputs), obligations)))
        body = self.emit(next_state, outputs)
        if (not self._arm_fits(body) or self.box_cost(state.library, body) > self.budget.g
                or not self._fits_image(state.library, body)):
            return None
        return next_state

    def _fits_image(self, library, body):
        # Charge the fixed reachable context and the required producer closure.
        return 8 * (4 + _encoded_size(library, self.signature, body, ())) <= self.profile.L

    @staticmethod
    def dependencies(state, roots):
        producer = {wire: node for node in state.nodes for wire in node.outputs}
        selected = {}

        def visit(wire):
            node = producer.get(wire)
            if node is None or id(node) in selected:
                return
            for inp in node.inputs:
                visit(inp)
            selected[id(node)] = node
        for wire in roots:
            visit(wire)
        return tuple(selected.values())

    def emit(self, state, roots, *, pinned=()):
        nodes = self.dependencies(state, roots)
        produced = {wire for node in nodes for wire in node.outputs}
        rename = {}
        copies = []
        for root, target in zip(roots, pinned):
            if root == target:
                continue
            if root in produced and root not in rename and target not in produced:
                rename[root] = target
            else:
                copies.append((root, target))
        return (*(
            Box(node.box.op, tuple(rename.get(wire, wire) for wire in node.box.wires),
                node.box.auxiliary)
            for node in nodes
        ), *(Box(Op.EQUAL, (rename.get(root, root), target)) for root, target in copies))

    def cost(self, state, roots, *, pinned=()):
        return self.box_cost(state.library, self.emit(state, roots, pinned=pinned))

    @staticmethod
    def _arm_fits(body, formals=()):
        return len(body) <= 16 and len(set(formals).union(
            wire for box in body for wire in box.wires)) <= 32

    def box_cost(self, library, boxes):
        return self._box_cost_visited(library, boxes)[0]

    def _box_cost_visited(self, library, boxes):
        visited = set()
        def count(body):
            total = len(body)
            for box in body:
                if (box.op in (Op.CALL, Op.SPLIT)
                        and box.auxiliary >= self.base_definitions
                        and box.auxiliary not in visited):
                    visited.add(box.auxiliary)
                    total += sum(count(arm.boxes) for arm in library.definitions[
                        box.auxiliary].clauses)
            return total
        return count(boxes), visited

    @staticmethod
    def _observations(state, inputs, outputs, values, sorts):
        ordinals = {wire: index for index, wire in enumerate(dict.fromkeys(inputs))}
        return (
            tuple(state.wires[wire].sort for wire in inputs),
            (1 << len(inputs)) - 1,
            tuple(ordinals[wire] for wire in inputs),
            tuple(sorts),
            tuple(tuple(map(spelling, row)) for row in zip(*values)),
        )

    def add_probed(self, state, box, inputs, outputs, sorts, *, parent=None):
        values = self.probe(state, box, inputs, outputs)
        if values is not None:
            return self.add(state, box, inputs, outputs, values, sorts, parent=parent)
        return None

    def install_definition(self, state, definition):
        definitions = state.library.definitions
        if (len(definition.clauses) > 10
                or any(not self._arm_fits(clause.boxes, range(len(definition.sorts)))
                       for clause in definition.clauses)):
            return None, None
        for index in range(1, len(definitions)):
            if definition == definitions[index]:
                return state.library, index
        if len(definitions) >= 255:
            return None, None
        return replace(state.library, definitions=(*definitions, definition)), len(definitions)

    def install_table(self, state, table):
        tables = state.library.tables
        try:
            return state.library, tables.index(table)
        except ValueError:
            if len(tables) >= 255:
                return None, None
            return replace(state.library, tables=(*tables, table)), len(tables)

    def direct(self, state, sort, wanted, *, pinned=None, fresh=()):
        if wanted is None or not enum_size(state.library, sort):
            return
        varying = len(set(wanted)) > 1
        sources = tuple(w for w, wire in state.wires.items()
                        if enum_size(state.library, wire.sort)
                        and (not varying or len(set(wire.values)) > 1))
        result = state.next_wire if pinned is None else pinned
        for size in range(int(varying), min(4, len(sources)) + 1):
            for inputs in combinations(sources, size):
                self.work.charge()
                if fresh and not any(w in fresh for w in inputs):
                    continue
                support = {}
                for key, answer in zip(zip(*(state.wires[w].values for w in inputs))
                                       if inputs else ((),) * len(wanted), wanted):
                    if support.setdefault(key, answer) != answer:
                        break
                else:
                    if len(support) > 200:
                        continue
                    table = Table((*[state.wires[w].sort for w in inputs], sort),
                                  sorted((*row, value) for row, value in support.items()))
                    library, index = self.install_table(state, table)
                    if library is None:
                        continue
                    box = Box(Op.TABLE, (*inputs, result), index)
                    candidate = self.add_probed(replace(state, library=library), box,
                                                inputs, (result,), (sort,))
                    if candidate is not None:
                        yield candidate, result

    def primitive_candidates(self, state, *, checks=False, projections=True):
        """Yield primitive syntax and its ground inputs and exposed outputs."""
        wires = tuple(sorted(state.wires))
        by_sort = {
            sort: tuple(w for w in wires if state.wires[w].sort == sort)
            for sort in dict.fromkeys(state.wires[w].sort for w in wires)
        }
        new = state.next_wire
        if checks:
            for left, right in combinations(wires, 2):
                self.work.charge()
                if state.wires[left].sort == state.wires[right].sort:
                    yield Box(Op.EQUAL, (left, right)), (left, right), (), ()
            atoms = {}
            for wire in wires:
                sort = state.wires[wire].sort
                values = (sorted(v for v in self.signature.labels if v < 256)
                          if sort == LABEL else range(enum_size(state.library, sort)))
                for atom in values:
                    atoms.setdefault(atom, []).append(wire)
            for atom in sorted(atoms):
                for wire in atoms[atom]:
                    self.work.charge()
                    yield Box(Op.LITERAL, (wire,), atom), (wire,), (), ()
        for tag, (sort, fields) in enumerate(self.tags):
            if checks:
                choices = tuple(by_sort.get(s, ()) for s in (sort, *fields))
                for ports in _vectors(choices, self.work):
                    yield Box(Op.CONSTRUCTOR, ports, tag), ports, (), ()
                continue
            if projections and fields:
                for parent in by_sort.get(sort, ()):
                    self.work.charge()
                    if all(value.tag == tag for value in state.wires[parent].values):
                        outputs = tuple(range(new, new + len(fields)))
                        yield Box(Op.CONSTRUCTOR, (parent, *outputs), tag), (parent,), outputs, fields
            for inputs in _vectors(tuple(by_sort.get(s, ()) for s in fields), self.work):
                if not fields:
                    self.work.charge()
                yield Box(Op.CONSTRUCTOR, (new, *inputs), tag), inputs, (new,), (sort,)
        refs = by_sort.get(REF, ())
        for op, auxiliaries, sort in (
            (Op.LABEL, range(1), LABEL),
            (Op.LINK, range(len(self.signature.slots)), REF),
        ):
            for aux in auxiliaries:
                for source in refs:
                    for out in by_sort.get(sort, ()) if checks else (new,):
                        self.work.charge()
                        ports = (source, out)
                        yield (Box(op, ports, aux), ports if checks else (source,),
                               () if checks else (out,), () if checks else (sort,))
        for left, right in combinations(refs, 2):
            for out in by_sort.get(BOOL, ()) if checks else (new,):
                self.work.charge()
                ports = (left, right, out)
                yield (Box(Op.IDENTITY, ports), ports if checks else (left, right),
                       () if checks else (out,), () if checks else (BOOL,))

    def recursive(self, state, sort, wanted, *, computed=False, pinned=None, fresh=(),
                  level=1):
        if (sort != self.signature.answer or self.guards is None
                or (level == 1 and self.guards == (Guard(),))):
            return
        queued = {}
        for node in state.nodes:
            for row in node.obligations:
                key = batch_key(row.prompt, row.prompt.entries)
                if key not in self.memo and key not in queued:
                    queued[key] = read_spelling(state.library, self.signature, row.solved), row
        source_sorts = self.signature.entries
        by_sort = {sort: tuple(w for w, wire in state.wires.items() if wire.sort == sort)
                   for sort in set(source_sorts)}
        original = tuple(range(len(source_sorts)))

        def subterm(wire, formal):
            parent = state.wires[wire].parent
            while parent is not None and parent != formal:
                parent = state.wires[parent].parent
            return parent == formal

        def inputs_in_order():
            if not computed:
                for index in reversed(original):
                    for wire in by_sort[source_sorts[index]]:
                        self.work.charge()
                        if subterm(wire, index):
                            yield (*original[:index], wire, *original[index + 1:])
            for actuals in _vectors(tuple(by_sort[s] for s in source_sorts), self.work):
                changed = tuple(i for i, wire in enumerate(actuals) if wire != i)
                if not changed:
                    continue
                if not computed and len(changed) == 1 and subterm(
                        actuals[changed[0]], changed[0]):
                    continue
                yield actuals

        def measure(inputs):
            return (sum(_tree_size(value) for value in inputs),
                    tuple(v for s, v in zip(source_sorts, inputs)
                          if enum_size(state.library, s)))
        grounded = tuple(measure(row.prompt.entries) for row in state.rows)
        for inputs in inputs_in_order():
            if fresh and not any(w in fresh for w in inputs):
                continue
            self.work.charge()
            values = []
            pending = {}
            used = {}
            for index, row in enumerate(state.rows):
                args = tuple(state.wires[w].values[index] for w in inputs)
                if measure(args) >= grounded[index]:
                    break
                key = batch_key(row.prompt, args)
                hit = self.memo.get(key, queued.get(key, pending.get(key)))
                if hit is None:
                    if key in self.memo:
                        break
                    if wanted is not None:
                        value = wanted[index]
                    elif pinned == len(self.signature.entries) and row.solved is not None:
                        value = read_spelling(state.library, self.signature, row.solved)
                    else:
                        break
                    target = choose_arm(self.guards, dict(enumerate(args)))
                    if target not in self.occupied:
                        break
                    obligation = replace(row, prompt=replace(row.prompt, entries=args),
                                         solved=spelling(value),
                                         accepts=lambda output, expected=spelling(value):
                                         output == expected)
                    pending[key] = value, obligation
                    hit = pending[key]
                value, witness = hit
                if wanted is not None and spelling(value) != spelling(wanted[index]):
                    break
                values.append(value)
                used[key] = witness
            else:
                result = state.next_wire if pinned is None else pinned
                box = Box(Op.CALL, (*inputs, result), 0)
                candidate = self.add(state, box, inputs, (result,), (values,), (sort,),
                                     recursive=True, obligations=tuple(used.values()))
                if candidate is not None:
                    yield candidate, result

    def posting(self, state, output):
        """Request an unwind before exploring later choices in an arm."""
        rows = tuple(row for row in state.nodes[-1].obligations
                     if batch_key(row.prompt, row.prompt.entries) not in self.memo)
        if any(choose_arm(self.guards, dict(enumerate(row.prompt.entries))) in self.restart
               for row in rows):
            return Posting(rows), None
        return state, output

    def _reuse(self, state, sort, match, *, pinned=None, fresh=()):
        result = state.next_wire if pinned is None else pinned
        sorts = {index: wire.sort for index, wire in state.wires.items()}
        sorts[result] = sort
        for box in wirings(state.library, sorts, tuple(state.wires), (result,), self.work,
                           self.modes, exclude=(0,)):
            locals_ = {}
            box = Box(box.op, tuple(w if w in sorts else locals_.setdefault(
                w, max(state.next_wire, result + 1) + len(locals_)) for w in box.wires),
                box.auxiliary)
            inputs = tuple(dict.fromkeys(w for w in box.wires if w in state.wires))
            if fresh and not any(w in fresh for w in inputs):
                continue
            candidate = self.add_probed(state, box, inputs, (result,), (sort,))
            if candidate is not None and match(candidate.wires[result].values):
                yield candidate, result

    def _projections(self, state, frontier):
        """Expose one breadth-first frontier with parents fixed as givens."""
        prior = {node.inputs[0] for node in state.nodes if node.box.op == Op.CONSTRUCTOR
                 and len(node.inputs) == 1 and node.box.wires[0] == node.inputs[0]}
        parents = tuple(w for w in frontier if w not in prior)
        expanded = state
        retained = []
        seen = set()
        for parent in parents:
            self.work.charge()
            wire = state.wires[parent]
            tag = wire.values[0].tag if isinstance(wire.values[0], Term) else None
            if tag is None or any(not isinstance(v, Term) or v.tag != tag for v in wire.values):
                continue
            _, fields = self.tags[tag]
            if not fields:
                continue
            outputs = tuple(range(expanded.next_wire, expanded.next_wire + len(fields)))
            box = Box(Op.CONSTRUCTOR, (parent, *outputs), tag)
            candidate = self.add_probed(expanded, box, (parent,), outputs, fields, parent=parent)
            if candidate is None:
                continue
            key = self._observations(
                expanded, (parent,), outputs, tuple(candidate.wires[w].values for w in outputs),
                fields)
            if wire.recursion_only or key in seen:
                if not any(sort in self.signature.entries or isinstance(
                        candidate.wires[output].values[0], Term)
                        for output, sort in zip(outputs, fields)):
                    continue
                candidate = replace(candidate, wires={
                    **candidate.wires,
                    **{output: replace(candidate.wires[output], recursion_only=True)
                       for output in outputs},
                })
            else:
                seen.add(key)
            expanded = candidate
            retained.extend(outputs)
        return expanded, tuple(retained)

    def _elementary(self, state, sort, match, *, pinned=None, fresh=()):
        def fitting_body(box, inputs):
            depth = 1 + max((state.wires[w].depth for w in inputs), default=0)
            if depth > self.budget.d:
                return None
            body = (*self.emit(state, inputs), box)
            if (self.box_cost(state.library, body) <= self.budget.g
                    and self._arm_fits(body) and self._fits_image(state.library, body)):
                return body
            return None

        result = state.next_wire if pinned is None else pinned
        if pinned is not None:
            for w in state.wires if not fresh else fresh:
                self.work.charge()
                wire = state.wires[w]
                if wire.sort == sort and match(wire.values):
                    box = Box(Op.EQUAL, (w, result))
                    if fitting_body(box, (w,)) is None:
                        continue
                    candidate = self.add_probed(state, box, (w,), (result,), (sort,))
                    if candidate is not None:
                        yield candidate, result
        chart = []
        for order, (box, inputs, outputs, sorts) in enumerate(self.primitive_candidates(
                state, projections=False)):
            if sort not in sorts:
                continue
            if fresh and not any(w in fresh for w in inputs):
                continue
            body = fitting_body(box, inputs)
            if body is None:
                continue
            size = _encoded_size(state.library, self.signature, body, sorts)
            chart.append((size, len(body), order, box, inputs, outputs, sorts))
        selected = []
        seen = set()
        for _, _, order, box, inputs, outputs, sorts in sorted(chart, key=lambda item: item[:3]):
            values = self.probe(state, box, inputs, outputs)
            if values is None:
                continue
            key = self._observations(state, inputs, outputs, values, sorts)
            if key in seen:
                continue
            candidate = self.add(state, box, inputs, outputs, values, sorts)
            if candidate is None:
                continue
            seen.add(key)
            for i, output in enumerate(outputs):
                if sorts[i] == sort and match(values[i]):
                    selected.append((order, candidate, output))
        for _, candidate, output in sorted(selected, key=lambda item: item[0]):
            yield candidate, output

    def _witness_sorts(self, library):
        yield library, BOOL, 2
        for sort in range(3, len(library.sorts) + 3):
            size = enum_size(library, sort)
            if 0 < size <= 10:
                yield library, sort, size
        if len(library.sorts) < 252:
            for size in range(1, 11):
                yield (replace(library, sorts=(*library.sorts, EnumDecl(size))),
                       len(library.sorts) + 3, size)

    def _cover(self, state, wanted, *, level, pinned=None, fresh=()):
        if (not self.budget.d or not self.budget.g or wanted is None or set(wanted) != {0, 1}
                or level >= self.budget.h):
            return
        chart = []
        sorts = {w: wire.sort for w, wire in state.wires.items()}
        output = state.next_wire if pinned is None else pinned
        base_paid = set(range(1, self.base_definitions))
        sort_limit = len(state.library.sorts) + 3
        min_witness = 1 if (len(state.library.sorts) < 252 or any(
            enum_size(state.library, s) == 1 for s in range(3, sort_limit)
        )) else 2

        def can_intern(box, inputs, paid_or_reached, min_clauses):
            for index in paid_or_reached:
                definition = state.library.definitions[index]
                witness = len(definition.sorts) - 1
                if witness < 1:
                    continue
                size = enum_size(state.library, definition.sorts[witness])
                if not min_clauses <= size == len(definition.clauses) <= 10:
                    continue
                if not all(clause.guard == Guard(GuardKind.ATOM, (witness,), value)
                           and len(clause.boxes) == 1
                           for value, clause in enumerate(definition.clauses)):
                    continue
                for clause in definition.clauses:
                    (body,) = clause.boxes
                    if (body.op == box.op and body.auxiliary == box.auxiliary
                            and len(body.wires) == len(box.wires)
                            and len(set(zip(box.wires, body.wires))) == len(inputs)
                            == len(set(body.wires))
                            and all(port < witness and sorts[w] == definition.sorts[port]
                                    for w, port in zip(box.wires, body.wires))):
                        return True
            return False

        def consider(box, inputs):
            inputs = tuple(dict.fromkeys(inputs))
            if len(inputs) > 7 or any(state.wires[w].depth >= self.budget.d for w in inputs):
                return
            prefix = self.emit(state, inputs)
            stub = (*prefix, Box(Op.SPLIT, (*inputs, output), 0))
            call_cost, visited = self._box_cost_visited(state.library, (*prefix, box))
            paid = base_paid | visited
            min_cost = call_cost + (0 if can_intern(box, inputs, paid, 1) else min_witness)
            if (not self._arm_fits(stub)
                    or not self._fits_image(state.library, stub)
                    or min_cost > self.budget.g):
                return
            size = _encoded_size(state.library, self.signature, (*prefix, box), ())
            chart.append((size, len(prefix) + 1, len(chart), inputs, box, call_cost, paid))

        for box, inputs, _, _ in self.primitive_candidates(state, checks=True):
            consider(box, inputs)
        for box in wirings(state.library, sorts, tuple(sorts), (), self.work, self.modes,
                           exclude=illegal_split_callees(state.library), ground_only=True):
            consider(box, box.wires)
        positive = frozenset(i for i, value in enumerate(wanted) if value)
        tests = {}
        for _, _, order, inputs, box, call_cost, paid in sorted(chart, key=lambda item: item[:3]):
            outcomes = tuple(probe(state.library, row.prompt, self.profile, (box,),
                                   {w: state.wires[w].values[i] for w in inputs}, ())[0]
                             for i, row in enumerate(state.rows))
            if any(outcomes[i] != "clash" for i in range(len(wanted)) if not wanted[i]):
                continue
            if "exhausted" in outcomes:
                continue
            support = frozenset(i for i in positive if outcomes[i] == "success")
            if (support != positive and min_witness < 2 and call_cost + 2 > self.budget.g
                    and not can_intern(box, inputs, paid, 2)):
                continue
            if support and outcomes not in tests:
                tests[outcomes] = order, support, box

        classes = sorted(tests.values(), key=lambda test: test[0])
        if not classes or frozenset.union(*(s for _, s, _ in classes)) != positive:
            return

        def place(library, witness_sort, size, source, boxes):
            definition = Def((*[sorts[w] for w in source], witness_sort), tuple(
                Clause(Guard(GuardKind.ATOM, (len(source),), value),
                       (boxes[min(value, len(boxes) - 1)],))
                for value in range(size)
            ))
            edited, index = self.install_definition(replace(state, library=library), definition)
            if edited is None:
                return None
            split = Box(Op.SPLIT, (*source, output), index)
            if self.box_cost(edited, (*self.emit(state, source), split)) > self.budget.g:
                return None
            return self.add_probed(replace(state, library=edited), split, source,
                                   (output,), (BOOL,))

        # Screen each combination once while allowing the first witness to yield early.
        valid_groups = {}

        def covering_groups(count):
            if count in valid_groups:
                yield from valid_groups[count]
                return
            groups = []
            for group in combinations(classes, count):
                self.work.charge()
                if frozenset.union(*(support for _, support, _ in group)) != positive:
                    continue
                source = tuple(dict.fromkeys(w for _, _, box in group for w in box.wires))
                if len(source) > 7 or (fresh and not any(w in fresh for w in source)):
                    continue
                numbers = {w: i for i, w in enumerate(source)}
                boxes = tuple(Box(box.op, tuple(numbers[w] for w in box.wires), box.auxiliary)
                              for _, _, box in group)
                groups.append((source, boxes))
                yield source, boxes
            valid_groups[count] = groups

        for library, witness_sort, size in self._witness_sorts(state.library):
            for count in range(1, min(size, len(classes)) + 1):
                for source, boxes in covering_groups(count):
                    self.work.charge()
                    candidate = place(library, witness_sort, size, source, boxes)
                    if candidate is not None and candidate.wires[output].values == wanted:
                        yield candidate, output

    def partitions(self, state, wanted, *, computed=None, fresh=()):
        """Generate occupied ground cases, preferring roots uniform per cell."""
        choices = []
        wires = tuple(state.wires)
        produced = {w for node in state.nodes for w in node.outputs}
        refs = []
        for index in wires:
            self.work.charge()
            wire = state.wires[index]
            sort = wire.sort
            if sort == REF:
                refs.append(index)
                continue
            if ((computed is not None and (index in produced) != computed)
                    or (fresh and index not in fresh)):
                continue
            enum = enum_size(state.library, sort)
            if sort == LABEL:
                domain = self.signature.labels
            elif enum:
                domain = range(enum)
            else:
                domain = tuple(tag for tag, (root, _) in enumerate(self.tags) if root == sort)
            kind = GuardKind.TAG if not enum and sort != LABEL else GuardKind.ATOM
            vector = tuple(v.tag if kind == GuardKind.TAG else v for v in wire.values)
            if len(set(vector)) > 1:
                choices.append(((index,), vector, kind, domain))
        for a, b in combinations(refs, 2):
            self.work.charge()
            if ((computed is not None and (a in produced or b in produced) != computed)
                    or (fresh and a not in fresh and b not in fresh)):
                continue
            vector = tuple(int(left != right)
                           for left, right in zip(state.wires[a].values, state.wires[b].values))
            if len(set(vector)) > 1:
                choices.append(((a, b), vector, GuardKind.SAME, (0, 1)))

        def key(choice):
            operands, vector, _, _ = choice
            uniform = True
            roots = {}
            for cell, value in zip(vector, wanted or ()):
                if isinstance(value, Term) and roots.setdefault(cell, value.tag) != value.tag:
                    uniform = False
            return (not uniform, -len(set(vector)),
                    max(state.wires[w].depth for w in operands), len(operands), operands)

        for operands, vector, kind, domain in sorted(choices, key=key):
            if kind == GuardKind.SAME:
                self.work.charge()
                yield ((Guard(kind, operands), Guard(GuardKind.DIFFERENT, operands)),
                       tuple(tuple(i for i, v in enumerate(vector) if v == cell)
                             for cell in (0, 1)))
                continue
            observed = set(vector)
            encodable = tuple(sorted(v for v in observed if v < 256))
            for count in range(min(10, len(encodable)), 0, -1):
                for named in combinations(encodable, count):
                    self.work.charge()
                    complement = set(domain) - set(named)
                    if count + bool(complement) > 10:
                        continue
                    guards = tuple(Guard(kind, operands, atom) for atom in named)
                    groups = tuple(tuple(i for i, v in enumerate(vector) if v == atom)
                                   for atom in named)
                    if complement:
                        guards += (Guard(GuardKind.ELSE),)
                        groups += (tuple(i for i, v in enumerate(vector) if v in complement),)
                    if sum(bool(group) for group in groups) > 1:
                        yield guards, groups

    def _arms(self, state, sort, wanted, match_rows, guards, groups, *, level, pinned):
        parent_obligations = tuple(row for node in state.nodes for row in node.obligations)

        def visit(index, library, arms, values, obligations):
            if index == len(groups):
                yield library, arms, values, obligations
                return
            guard, group = guards[index], groups[index]
            if not group:
                yield from visit(index + 1, library, (*arms, Clause(guard)),
                                 values, obligations)
                return
            rows = tuple(state.rows[i] for i in group)
            sources = {w: replace(wire, values=tuple(wire.values[i] for i in group))
                       for w, wire in state.wires.items()}
            subset = State(library, rows, sources, reserved=(*state.reserved, pinned))
            demands = None if wanted is None else tuple(wanted[i] for i in group)
            solver = copy(self)
            solver.memo = self.memo.copy()
            solver._remember(library, parent_obligations)
            solver._remember(library, obligations)
            for candidate, output in solver.solve(
                    subset, sort, demands, lambda values: match_rows(group, values),
                    level=level, pinned=pinned):
                if output is None:
                    yield candidate, None, None, None
                    continue
                body = self.emit(candidate, (output,), pinned=(pinned,))
                if not self._arm_fits(body):
                    continue
                replayed = dict(values)
                replayed.update(zip(group, candidate.wires[output].values))
                pending = (*obligations, *(row for node in self.dependencies(candidate, (output,))
                                           for row in node.obligations))
                yield from visit(index + 1, candidate.library, (*arms, Clause(guard, body)),
                                 replayed, pending)
        yield from visit(0, state.library, (), {}, ())

    def cases(self, state, sort, wanted, match, *, computed=False, pinned=None, level=1,
              fresh=(), partitions=None):
        if level >= self.budget.h:
            return
        result = state.next_wire if pinned is None else pinned
        if partitions is None:
            partitions = self.partitions(state, wanted, computed=True if computed else None,
                                         fresh=fresh)
        for guards, groups in partitions:
            def match_rows(group, values):
                return wanted is None or _same(values, tuple(wanted[i] for i in group))
            for library, arms, values, obligations in self._arms(
                    state, sort, wanted, match_rows, guards, groups, level=level + 1,
                    pinned=result):
                if arms is None:
                    yield library, None
                    continue
                value_vector = tuple(values[i] for i in range(len(state.rows)))
                if not match(value_vector):
                    continue
                context = dict.fromkeys(guards[0].wires)
                for clause in arms:
                    for box in clause.boxes:
                        for wire in box.wires:
                            if wire in state.wires:
                                context.setdefault(wire)
                if len(context) >= 8:
                    continue
                head = (*context, result)
                definition = Def((*[state.wires[w].sort for w in context], sort),
                                 _renumber_arms(arms, head))
                library, index = self.install_definition(replace(state, library=library),
                                                         definition)
                if library is None:
                    continue
                box = Box(Op.CALL, head, index)
                candidate = self.add(replace(state, library=library), box, tuple(context),
                                     (result,), (value_vector,), (sort,),
                                     obligations=obligations)
                if candidate is not None:
                    yield candidate, result

    def _tree_possible(self, state, target, limit):
        # With no applicable calls or partitions, projections and builds
        # bound the depth even if every atomic field is taken for free.
        available = {}
        stack = [(wire.values[0], wire.depth) for wire in state.wires.values()
                 if isinstance(wire.values[0], Term)]
        while stack:
            value, depth = stack.pop()
            if depth > limit:
                continue
            key = spelling(value)
            if key in available and available[key] <= depth:
                continue
            available[key] = depth
            stack.extend((field, depth + 1) for field in value.fields
                         if isinstance(field, Term))

        pending = [(target, limit)]
        while pending:
            value, depth = pending.pop()
            if not isinstance(value, Term) or available.get(spelling(value), limit + 1) <= depth:
                continue
            if depth == 0:
                return False
            pending.extend((field, depth - 1) for field in value.fields)
        return True

    def _construct(self, state, sort, wanted, *, level, pinned, pending):
        if (pending >= min(self.budget.d, self.budget.g, 16)
                or wanted is None or not isinstance(wanted[0], Term)):
            return
        tag = wanted[0].tag
        if any(not isinstance(v, Term) or v.tag != tag for v in wanted):
            return
        self.work.charge()
        _, fields = self.tags[tag]
        values = tuple(zip(*(v.fields for v in wanted)))
        def visit(index, current, sources):
            if index == len(fields):
                self.work.charge()
                result = current.next_wire if pinned is None else pinned
                box = Box(Op.CONSTRUCTOR, (result, *sources), tag)
                candidate = self.add(current, box, sources, (result,), (wanted,), (sort,))
                if candidate is not None:
                    yield candidate, result
                return
            for candidate, output in self.solve(
                    current, fields[index], values[index],
                    lambda observed: _same(observed, values[index]), level=level, pending=pending + 1):
                if output is None:
                    yield candidate, None
                    continue
                yield from visit(index + 1, candidate, (*sources, output))
        yield from visit(0, state, ())

    def solve(self, state, sort, wanted, match, *, pinned=None, level=1, phase=None, pending=0):
        """Solve a single result on the current environments, in agenda order."""
        if not self.budget.h or level > self.budget.h:
            return
        given = state.observations()
        if (pending and self.guards is None and len(state.library.definitions) == 1
                and len(state.rows) == 1 and wanted is not None
                and isinstance(wanted[0], Term)
                and not self._tree_possible(state, wanted[0],
                                            min(self.budget.d, self.budget.g, 16) - pending)):
            return
        if phase != "late":
            if pinned is None:
                for index, wire in given.wires.items():
                    self.work.charge()
                    if wire.sort == sort and match(wire.values):
                        yield given, index
            yield from self._reuse(given, sort, match, pinned=pinned)
            literals = (sorted(v for v in self.signature.labels if v < 256) if sort == LABEL
                        else range(enum_size(state.library, sort)))
            for literal in literals:
                self.work.charge()
                vector = (literal,) * len(state.rows)
                if match(vector):
                    result = state.next_wire if pinned is None else pinned
                    box = Box(Op.LITERAL, (result,), literal)
                    candidate = self.add(given, box, (), (result,), (vector,), (sort,))
                    if candidate is not None:
                        yield candidate, result
            yield from self._construct(given, sort, wanted, level=level, pinned=pinned, pending=pending)

            layer, frontier = state, tuple(state.wires)
            for depth in range(self.budget.d + 1):
                if depth:
                    layer, frontier = self._projections(layer, frontier)
                    if not frontier:
                        break
                    ordinary = layer.observations()
                    fresh = tuple(index for index in frontier if index in ordinary.wires)
                    if pinned is None:
                        for index in fresh:
                            wire = ordinary.wires[index]
                            if wire.sort == sort and match(wire.values):
                                yield ordinary, index
                    if fresh:
                        yield from self._reuse(ordinary, sort, match, pinned=pinned, fresh=fresh)
                else:
                    ordinary, fresh = given, ()
                for candidate, output in self.recursive(
                        layer, sort, wanted, pinned=pinned, fresh=frontier if depth else (),
                        level=level):
                    if match(candidate.wires[output].values):
                        yield self.posting(candidate, output)
                if depth and not fresh:
                    continue
                yield from self._elementary(ordinary, sort, match, pinned=pinned, fresh=fresh)
                for candidate, output in self.direct(ordinary, sort, wanted, pinned=pinned,
                                                     fresh=fresh):
                    if match(candidate.wires[output].values):
                        yield candidate, output
                if sort == BOOL:
                    yield from self._cover(ordinary, wanted, level=level, pinned=pinned,
                                           fresh=fresh)
            if phase is None:
                yield from self.cases(layer.observations(), sort, wanted, match,
                                      pinned=pinned, level=level)
        if phase != "early":
            from .joins import joins, lower
            yield from joins(self, given, sort, wanted, match, pinned, level)
            if sort == BOOL:
                yield from lower(self, given, sort, wanted, match, pinned, level)


def _renumber_arms(arms, formals):
    result = []
    for arm in arms:
        numbers = {w: i for i, w in enumerate(formals)}
        guard = arm.guard
        guard = Guard(guard.kind, tuple(numbers[wire] for wire in guard.wires), guard.auxiliary)
        boxes = tuple(
            Box(box.op, tuple(numbers.setdefault(w, len(numbers)) for w in box.wires),
                box.auxiliary)
            for box in arm.boxes
        )
        result.append(Clause(guard, boxes))
    return tuple(result)


def _install_entry(library, signature, arms):
    head = (*signature.entries, signature.answer)
    arms = _renumber_arms(arms, tuple(range(len(head))))
    return replace(library, definitions=(Def(head, arms), *library.definitions[1:]))


def _wanted(library, signature, rows):
    if all(row.solved is not None for row in rows):
        return tuple(read_spelling(library, signature, row.solved) for row in rows)
    return None


def synthesize(library, signature, profile, budget, work, rows, *, route=None,
               arm=None, memo_rows=(), modes=None):
    """Stream completed entry candidates for one fixed active batch."""
    rows = tuple(sorted(rows, key=row_key))
    sort = signature.answer
    pin = len(signature.entries)

    accepted = {}

    def body_match(rows, values):
        for row, value in zip(rows, values):
            output = spelling(value)
            key = id(row), output
            if key not in accepted:
                accepted[key] = row.accepts(output)
            if not accepted[key]:
                return False
        return True

    def solve_partition(guards, mutable, active, pending=None):
        initial = {batch_key(row.prompt, row.prompt.entries) for row in (*active, *memo_rows)
                   if row.solved is not None}
        base_arms = (library.definitions[0].clauses if arm is not None
                     else tuple(Clause(guard) for guard in guards))
        slots = {branch: slot for slot, branch in enumerate(mutable)}

        def slot_for(row):
            return slots.get(choose_arm(guards, dict(enumerate(row.prompt.entries))))

        def visit(index, edited, arms, used, pending, trail):
            if index == len(mutable):
                if pending.keys() - used:
                    return
                body = tuple(box for i in mutable for box in arms[i].boxes)
                check = Solver(library, signature, profile, budget, work, modes, ())
                if check.box_cost(edited, body) > budget.g:
                    return
                candidate = _install_entry(edited, signature, arms)
                for row in pending.values():
                    try:
                        result = run(candidate, row.prompt, profile=profile)
                    except ValueError:
                        return
                    if result.status != "success" or not row.accepts(result.output):
                        return
                yield candidate
                return
            branch = mutable[index]
            all_rows = (*active, *pending.values())
            batch = tuple(sorted((row for row in all_rows if slot_for(row) == index),
                                 key=row_key))
            solver = Solver(library, signature, profile, budget, work, modes,
                            (*memo_rows, *all_rows), guards=guards, occupied=mutable,
                            restart=mutable[:index + 1])
            draft = solver.initial(edited, batch)
            wanted = _wanted(edited, signature, batch)
            trail = (*trail, (edited, arms, used))
            for candidate, output in solver.solve(
                    draft, sort, wanted, lambda values: body_match(batch, values), pinned=pin):
                if output is None:
                    work.charge()
                    additions = {batch_key(row.prompt, row.prompt.entries): row
                                 for row in sorted(candidate.rows, key=row_key)}
                    restart = min(slot_for(row) for row in additions.values())
                    prior_library, prior_arms, prior_used = trail[restart]
                    yield from visit(restart, prior_library, prior_arms, prior_used,
                                     pending | additions, trail[:restart])
                    continue
                body = solver.emit(candidate, (output,), pinned=(pin,))
                if not solver._arm_fits(body, range(pin + 1)):
                    continue
                references = {}
                enlarged = dict(pending)
                for node in solver.dependencies(candidate, (output,)):
                    for row in node.obligations:
                        key = batch_key(row.prompt, row.prompt.entries)
                        previous = references.setdefault(key, row)
                        if previous.solved != row.solved:
                            break
                        if key in initial or key in enlarged:
                            continue
                        target = slot_for(row)
                        if target is None or target <= index:
                            break
                        enlarged[key] = row
                    else:
                        continue
                    break
                else:
                    if any(key in enlarged and enlarged[key].solved != row.solved
                           for key, row in references.items()):
                        continue
                    installed = (*arms[:branch], Clause(guards[branch], body), *arms[branch + 1:])
                    yield from visit(index + 1, candidate.library, installed,
                                     used | references.keys(), enlarged, trail)

        yield from visit(0, library, base_arms, set(), pending or {}, ())

    if route is not None:
        yield from solve_partition(route, (arm,), rows)
        return

    # Unpartitioned entry can recurse only through a guarded lift.
    solver = Solver(library, signature, profile, budget, work, modes, (*memo_rows, *rows))
    initial = solver.initial(library, rows)
    wanted = _wanted(library, signature, rows)
    match = lambda values: body_match(rows, values)
    for candidate, output in solver.solve(initial, sort, wanted, match, pinned=pin, phase="early"):
        body = solver.emit(candidate, (output,), pinned=(pin,))
        if (solver._arm_fits(body, range(pin + 1))
                and solver.box_cost(candidate.library, body) <= budget.g):
            yield _install_entry(candidate.library, signature, (Clause(boxes=body),))
    late = Solver(library, signature, profile, budget, work, modes, (*memo_rows, *rows),
                  guards=(Guard(),), occupied=(0,), restart=(0,))

    def complete(moves):
        for candidate, output in moves:
            if output is None:
                work.charge()
                pending = {batch_key(row.prompt, row.prompt.entries): row
                           for row in sorted(candidate.rows, key=row_key)}
                yield from solve_partition((Guard(),), (0,), rows, pending)
                continue
            body = late.emit(candidate, (output,), pinned=(pin,))
            if (late._arm_fits(body, range(pin + 1))
                    and late.box_cost(candidate.library, body) <= budget.g):
                yield _install_entry(candidate.library, signature, (Clause(boxes=body),))

    layer, frontier = initial, tuple(initial.wires)
    for _ in range(budget.d):
        layer, frontier = solver._projections(layer, frontier)
        if not frontier:
            break
    layer = layer.observations()
    for guards, groups in solver.partitions(layer, wanted):
        if all(wire in initial.wires for wire in guards[0].wires):
            mutable = tuple(i for i, group in enumerate(groups) if group)
            yield from solve_partition(guards, mutable, rows)
        else:
            yield from complete(late.cases(layer, sort, wanted, match, pinned=pin,
                                          partitions=((guards, groups),)))
    yield from complete(late.solve(initial, sort, wanted, match, pinned=pin, phase="late"))


def cegis(library, signature, profile, budget, work, training, requested,
          verify, counterexamples, *, route, arm, modes, memo_rows):
    """Rebuild on every new failing row, retaining the original Wake counter."""
    mutable = {index for index, (task, _, _) in enumerate(training) if task in requested}
    first = {}
    active = set()
    for index, (task, _, row) in enumerate(training):
        if index in mutable:
            key = row_key(row)
            if key == first.setdefault(task, key):
                active.add(index)

    while True:
        rows = tuple(training[index][2] for index in sorted(active))
        for candidate in synthesize(library, signature, profile, budget, work, rows,
                                    route=route, arm=arm, modes=modes, memo_rows=memo_rows):
            image, decoded, report = verify(candidate)
            if report is None:
                continue
            if not report.failures:
                return image, decoded, report
            new = sorted((set(report.failures) & mutable) - active)
            if new:
                work.charge()
                active.update(new)
                counterexamples(tuple(training[index][:2] for index in new))
                break
        else:
            return None
