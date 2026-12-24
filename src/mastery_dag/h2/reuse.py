"""One-box relational reuse and offline H1 fragment replay."""

from collections import defaultdict
from dataclasses import replace

from ..h1 import Box, Op, Term, canonical_skill
from ..h1.canonical import _order
from ..h1.runtime import _BOTTOM, _Exhausted, _Machine, _Node
from .model import ModeRecord, spelling, unfold


def probe(library, prompt, profile, boxes, givens, outputs):
    """Execute a fragment with exactly its distinct boundary wires pinned."""
    machine = _Machine(library, prompt, profile, False)

    try:
        machine.attention(0)
        machine.paper.allocate(9)
        machine.paper.allocate(len(prompt.entries))
        for _ in prompt.records:
            machine.paper.allocate(1 + len(prompt.signature.slots))
        raw = list(reversed(prompt.entries))
        while raw:
            value = raw.pop()
            if isinstance(value, Term):
                machine.paper.allocate(1 + len(value.fields))
                raw.extend(reversed(value.fields))
        root = machine.frame()
        boundary = sorted(set(givens) | set(outputs))
        cells = {wire: machine.cell(root, pinned=True) for wire in boundary}
        for wire, value in sorted(givens.items()):
            ground = machine.input_value(value)
            machine.bind(cells[wire], ground)
            machine.release(ground)
        for index, box in enumerate(boxes):
            ports = []
            for wire in box.wires:
                if wire not in cells:
                    cells[wire] = machine.cell(root)
                ports.append(cells[wire])
            machine.install(root, box, tuple(ports), 0, (-2, 0, index))
        frame = root
        while True:
            if not frame.clash and frame.queue:
                frame = machine.dispatch(frame)
            elif frame is not root:
                frame = machine.split_return(frame)
            elif frame.clash:
                return "clash", ()
            elif frame.boxes or any(cells[w].value is _BOTTOM for w in outputs):
                return "stuck", ()
            else:
                return "success", tuple(unfold(cells[w].value, _Node) for w in outputs)
    except _Exhausted:
        return "exhausted", ()


def record_key(library, kind, index):
    if kind == "table":
        table = library.tables[index]
        return table.sorts, tuple(sorted(table.rows))
    return canonical_skill(library, index), library.definitions[index].sorts


def observed_modes(library, image, rows, runs):
    by_def = {canonical: actual for actual, canonical in _order(library, library.entry)["def"].items()}
    witnesses = defaultdict(list)
    for row, result in zip(rows, runs):
        seen = dict.fromkeys(("definition", by_def[inv.definition], inv.mask)
                             for inv in result.invocations)
        for event in result.events:
            owner, arm, position = event.site
            # Synthetic child calls are offset by the arm's box cap.
            if owner < 0 or position >= 16 or event.kind != "dequeue":
                continue
            box = library.definitions[by_def[owner]].clauses[arm].boxes[position]
            if box.op == Op.TABLE:
                seen["table", box.auxiliary, event.mask] = None
        for mode in seen:
            witnesses[mode].append((row.prompt, result))
    return tuple(ModeRecord(kind, index, mask, image, tuple(p for p, _ in pairs),
                            tuple(r for _, r in pairs), record_key(library, kind, index))
                 for (kind, index, mask), pairs in sorted(witnesses.items()))


class ReuseIndex:
    def __init__(self, library, modes=(), *, exclude=()):
        self.records = {}
        self.masks = defaultdict(set)
        self.definitions = defaultdict(list)
        self.tables = defaultdict(list)
        for kind, records, index in (
            ("table", library.tables, self.tables),
            ("definition", library.definitions, self.definitions),
        ):
            for position, record in enumerate(records):
                if kind == "definition" and position in exclude:
                    continue
                key = record_key(library, kind, position)
                index[key].append(position)
                self.records[kind, position] = key
        for mode in modes:
            self.masks[mode.kind, mode.key].add(mode.mask)

    def observed(self, kind, index):
        return self.masks.get((kind, self.records.get((kind, index))), ())


def illegal_split_callees(library):
    """Exclude paths back to entry and callees that would add a third split."""
    edges = tuple(tuple((box.auxiliary, box.op == Op.SPLIT)
                        for clause in definition.clauses for box in clause.boxes
                        if box.op in (Op.CALL, Op.SPLIT))
                  for definition in library.definitions)
    depths = [0] * len(edges)
    depths[library.entry] = 2
    while True:
        updated = [min(2, max([depth, *(depths[target] + split for target, split in links)]))
                   for depth, links in zip(depths, edges)]
        if updated == depths:
            return frozenset(i for i, depth in enumerate(depths) if depth == 2)
        depths = updated


def wirings(library, sorts, sources, results, work, modes=None, *, exclude=(), ground_only=False):
    """Traverse both tiers lazily, charging each attempted compatible prefix."""
    sources, results = tuple(sources), tuple(results)
    if modes is None:
        modes = ReuseIndex(library, exclude=exclude)
    records = (
        ("table", Op.TABLE, library.tables),
        ("definition", Op.CALL, library.definitions),
    )
    start = max(sorts, default=-1) + 1

    def vectors(head, mask, tier, vector=(), locals_=()):
        port = len(vector)
        if port == len(head):
            if all(wire in vector for wire in results) and (
                tier == 1 or len(set(vector)) < port or locals_
            ):
                yield vector
            return
        grounded = bool(mask & (1 << port))
        sort = head[port]
        choices = sources if grounded else results
        for wire in choices:
            if sorts[wire] == sort:
                work.charge()
                if tier == 2 or wire not in vector:
                    yield from vectors(head, mask, tier, (*vector, wire), locals_)
        if tier == 2 and not grounded:
            for wire, local_sort in locals_:
                if sort == local_sort:
                    work.charge()
                    yield from vectors(head, mask, tier, (*vector, wire), locals_)
            if len(sorts) + len(locals_) < 32:
                work.charge()
                wire = start + len(locals_)
                yield from vectors(head, mask, tier, (*vector, wire), (*locals_, (wire, sort)))

    for tier in (1, 2):
        for kind, op, items in records:
            for index, record in enumerate(items):
                if op == Op.CALL and index in exclude:
                    continue
                work.charge()
                required = (sum(1 << w for w in record.clauses[0].guard.wires)
                            if op == Op.CALL else 0)
                if ground_only:
                    masks = ((1 << len(record.sorts)) - 1,)
                else:
                    observed = modes.observed(kind, index)
                    masks = sorted(range(1 << len(record.sorts)), key=lambda m: (m in observed, m))
                for mask in masks:
                    work.charge()
                    if mask & required != required:
                        continue
                    if len(record.sorts) - mask.bit_count() < len(results):
                        continue
                    for vector in vectors(record.sorts, mask, tier):
                        yield Box(op, vector, index)


def reuse(library, signature, profile, budget, work, rows, arm, modes):
    if budget.g == 0 or budget.h == 0 or budget.d == 0:
        return
    sorts = dict(enumerate((*signature.entries, signature.answer)))
    answer = len(signature.entries)
    sources = tuple(range(answer))
    entry = library.definitions[0]
    for box in wirings(library, sorts, sources, (answer,), work, modes, exclude=(0,)):
        for row in rows:
            status, values = probe(library, row.prompt, profile, (box,),
                                   dict(enumerate(row.prompt.entries)), (answer,))
            if status != "success" or not row.accepts(spelling(values[0])):
                break
        else:
            clauses = list(entry.clauses)
            index = 0 if arm is None else arm
            clauses[index] = replace(clauses[index], boxes=(box,))
            yield replace(library, definitions=(replace(entry, clauses=clauses),
                                                 *library.definitions[1:]))
