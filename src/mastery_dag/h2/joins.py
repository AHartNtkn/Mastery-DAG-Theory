"""Bounded open-clause joins and finite support search for H2."""

from dataclasses import replace
from heapq import heappop, heappush
from itertools import chain, combinations, count

from ..h1 import (
    BOOL, LABEL, REF, Box, Clause, Def, EnumDecl, Guard, GuardKind, Op, Table, TreeDecl,
)
from ..h1.syntax import box_types, constructors, enum_size
from .reuse import illegal_split_callees, probe


def _ordered_choices(options, work):
    """Generate vectors lazily and debit a choice before extending its prefix."""
    def visit(prefix):
        if len(prefix) == len(options):
            yield prefix
            return
        for value in options[len(prefix)]:
            work.charge()
            yield from visit((*prefix, value))

    yield from visit(())


def _functional(rows):
    outputs = {}
    return all(outputs.setdefault(row[:-1], row[-1]) == row[-1] for row in rows)


def _support_unions(domains, work):
    """Enumerate deterministic finite supports in increasing cardinality."""
    def refine(current, cap):
        while True:
            forced = {}
            for domain in current:
                if len(domain) == 1:
                    for row in domain[0]:
                        if forced.setdefault(row[:-1], row[-1]) != row[-1]:
                            return
            if len(forced) > cap:
                return
            reduced = tuple(tuple(
                choice for choice in domain
                if all(forced.get(row[:-1], row[-1]) == row[-1] for row in choice)
                and len(forced.keys() | {row[:-1] for row in choice}) <= cap
            ) for domain in current)
            if any(not domain for domain in reduced):
                return
            if reduced == current:
                break
            current = reduced
        pending = [i for i, domain in enumerate(current) if len(domain) > 1]
        if not pending:
            if len(forced) == cap:
                yield tuple(sorted((*inputs, output) for inputs, output in forced.items()))
            return
        branch = min(pending, key=lambda i: len(current[i]))
        for choice in current[branch]:
            work.charge()
            yield from refine((*current[:branch], (choice,), *current[branch + 1:]), cap)

    seen = set()
    for cap in range(1, min(200, 2 * len(domains)) + 1):
        work.charge()
        for rows in refine(domains, cap):
            if rows not in seen:
                seen.add(rows)
                yield rows


def latent_pairs(library, sorts, sources, environments, targets, result, latent, work, *, fresh=()):
    """Yield a shared table and the two ordered actual vectors it supports."""
    answer_sort = sorts[result]
    cardinality = enum_size(library, answer_sort)
    if not cardinality or any(type(value) is not int for value in targets):
        return
    sources = tuple(wire for wire in sources if enum_size(library, sorts[wire]))
    if not sources or (fresh and not any(w in fresh for w in sources)):
        return
    for width in range(2, 6):
        for first in _ordered_choices((sources,) * (width - 1), work):
            signature = tuple(sorts[wire] for wire in first)
            for position, sort in enumerate(signature):
                work.charge()
                if sort != answer_sort:
                    continue
                choices = tuple(
                    (latent,) if i == position else tuple(w for w in sources if sorts[w] == sort)
                    for i, sort in enumerate(signature)
                )
                for second in _ordered_choices(choices, work):
                    if fresh and not any(w in fresh for w in (*first, *second)):
                        continue
                    domains = []
                    for environment, target in zip(environments, targets):
                        inputs = tuple(environment[wire] for wire in first)
                        domain = []
                        for ordinal in range(cardinality):
                            work.charge()
                            intermediate = tuple(
                                ordinal if w == latent else environment[w] for w in second
                            )
                            required = ((*inputs, ordinal), (*intermediate, target))
                            if _functional(required):
                                domain.append(required)
                        if not domain:
                            break
                        domains.append(tuple(domain))
                    if len(domains) == len(targets):
                        for rows in _support_unions(tuple(domains), work):
                            yield (
                                Table((*signature, answer_sort), rows),
                                (*first, latent),
                                (*second, result),
                            )


def _subsets(values, work, prefix=()):
    for index, value in enumerate(values):
        work.charge()
        subset = (*prefix, value)
        yield subset
        if len(subset) < 10:
            yield from _subsets(values[index + 1:], work, subset)


def _lower_guards(library, signature, head, work):
    work.charge()
    yield (Guard(),)
    operands = [(i,) for i, sort in enumerate(head) if sort != REF]
    operands.extend(combinations((i for i, sort in enumerate(head) if sort == REF), 2))
    tags = constructors(library)
    for wires in sorted(operands):
        work.charge()
        if len(wires) == 2:
            yield (Guard(GuardKind.SAME, wires), Guard(GuardKind.DIFFERENT, wires))
            continue
        sort = head[wires[0]]
        kind = GuardKind.ATOM
        if sort == LABEL:
            domain = tuple(sorted(signature.labels))
        elif size := enum_size(library, sort):
            domain = tuple(range(size))
        else:
            kind = GuardKind.TAG
            domain = tuple(tag for tag, (root, _) in enumerate(tags) if root == sort)
        for names in _subsets(tuple(value for value in domain if value < 256), work):
            guards = tuple(Guard(kind, wires, value) for value in names)
            if len(names) < len(domain):
                guards += (Guard(GuardKind.ELSE),)
            if len(guards) <= 10:
                yield guards


def _arm_lengths(total, count, work):
    if count == 0:
        if total == 0:
            yield ()
        return
    lower, upper = max(0, total - 16 * (count - 1)), min(16, total)
    for length in range(lower, upper + 1):
        work.charge()
        for rest in _arm_lengths(total - length, count - 1, work):
            yield (length, *rest)


def _typed_boxes(library, signature, sorts, equalities, exclude, work):
    """One canonical extension, allowing locals whose type is anchored later."""
    tags = constructors(library)
    tables = tuple(table.sorts for table in library.tables)
    heads = tuple(definition.sorts for definition in library.definitions)
    enum_ordinals = range(min(256, max(
        enum_size(library, sort) for sort in range(BOOL, len(library.sorts) + 3)
    )))

    def anchor(current, wire, sort, links):
        affected = {wire}
        pending = [wire]
        while pending:
            for other in links.get(pending.pop(), ()):
                if other not in affected:
                    pending.append(other)
                    affected.add(other)
        if any(current[w] is not None and current[w] != sort for w in affected):
            return
        return tuple(sort if w in affected else old for w, old in enumerate(current))

    def ports(expected, current, prefix=()):
        if not expected:
            yield prefix, current
            return
        sort = expected[0]
        for wire in range(min(32, len(current) + 1)):
            work.charge()
            updated = (*current, None) if wire == len(current) else current
            if sort is not None:
                updated = anchor(updated, wire, sort, equalities)
            if updated is not None:
                yield from ports(expected[1:], updated, (*prefix, wire))

    choices = (
        (Op.EQUAL, (0,)),
        (Op.LITERAL, sorted({*enum_ordinals, *(value for value in signature.labels if value < 256)})),
        (Op.CONSTRUCTOR, range(len(tags))),
        (Op.LABEL, (0,)),
        (Op.LINK, range(len(signature.slots))),
        (Op.IDENTITY, (0,)),
        (Op.TABLE, range(len(tables))),
        (Op.CALL, (i for i in range(len(heads)) if i not in exclude)),
    )
    for op, auxiliaries in choices:
        for aux in auxiliaries:
            work.charge()
            if op == Op.LITERAL:
                for wire, sort in enumerate(sorts):
                    work.charge()
                    if sort is not None and (
                        (sort == LABEL and aux in signature.labels)
                        or (sort != LABEL and aux < enum_size(library, sort))
                    ):
                        yield Box(op, (wire,), aux), sorts, equalities
                continue
            expected = box_types(op, aux, tags, tables, heads)
            for wires, updated in ports(expected, sorts):
                links = equalities
                if op == Op.EQUAL:
                    left, right = wires
                    links = dict(equalities)
                    links[left] = (*links.get(left, ()), right)
                    links[right] = (*links.get(right, ()), left)
                    known = updated[left] if updated[left] is not None else updated[right]
                    if known is not None:
                        updated = anchor(updated, left, known, links)
                        if updated is None:
                            continue
                yield Box(op, wires, aux), updated, links


def _conjunctions(library, signature, head, count, exclude, work):
    def visit(prefix, sorts, equalities):
        if len(prefix) == count:
            if None not in sorts:
                yield prefix
            return
        for box, updated, links in _typed_boxes(
            library, signature, sorts, equalities, exclude, work
        ):
            yield from visit((*prefix, box), updated, links)

    yield from visit((), head, {})


def lower_definitions(library, signature, profile, sorts, sources, prompts, environments,
                      targets, work, max_boxes, *, exclude=()):
    """Yield lower heads after exact per-row, per-witness polarity probes."""
    if len(library.definitions) >= 255:
        return
    known = [i for i in range(3, len(library.sorts) + 3) if enum_size(library, i)]
    witnesses = [(library, sort) for sort in (BOOL, *known)]
    witnesses.extend(
        (replace(library, sorts=(*library.sorts, EnumDecl(size))), 3 + len(library.sorts))
        for size in range(1, 11) if len(library.sorts) < 252
    )
    for count in range(1, max_boxes + 1):
        for base, witness in witnesses:
            work.charge()
            for arity in range(min(7, len(sources)) + 1):
                for context in combinations(sources, arity):
                    work.charge()
                    head = (*(sorts[wire] for wire in context), witness)
                    actuals = tuple(range(len(head)))
                    call = Box(Op.CALL, actuals, len(base.definitions))

                    def clauses(guards, lengths, prefix=()):
                        i = len(prefix)
                        if i == len(guards):
                            yield prefix
                            return
                        for boxes in _conjunctions(
                            base, signature, head, lengths[i], exclude, work
                        ):
                            yield from clauses(guards, lengths, (*prefix, Clause(guards[i], boxes)))

                    for guards in _lower_guards(base, signature, head, work):
                        for lengths in _arm_lengths(count, len(guards), work):
                            for arms in clauses(guards, lengths):
                                work.charge()
                                candidate = replace(
                                    base, definitions=(*base.definitions, Def(head, arms))
                                )
                                valid = True
                                for prompt, environment, target in zip(
                                    prompts, environments, targets
                                ):
                                    values = tuple(environment[w] for w in context)
                                    statuses = [
                                        probe(candidate, prompt, profile, (call,),
                                              dict(enumerate((*values, atom))), ())[0]
                                        for atom in range(enum_size(candidate, witness))
                                    ]
                                    if ("exhausted" in statuses
                                        or (target == 1 and "success" not in statuses)
                                        or (target == 0 and any(s != "clash" for s in statuses))):
                                        valid = False
                                        break
                                if valid:
                                    yield candidate, context


def _extension_records(solver, state):
    library = state.library
    tags = constructors(library)
    literals = {
        sort: tuple(range(enum_size(library, sort)))
        for sort in range(2, len(library.sorts) + 3) if enum_size(library, sort)
    }
    literals[LABEL] = tuple(value for value in sorted(solver.signature.labels) if value < 256)
    for atom in sorted({value for values in literals.values() for value in values}):
        for sort, values in sorted(literals.items()):
            if atom in values:
                yield Op.LITERAL, atom, (sort,), (0,)
    for index, (sort, fields) in enumerate(tags):
        yield Op.CONSTRUCTOR, index, (sort, *fields), ()
    yield Op.LABEL, 0, (REF, LABEL), (1,)
    for index in range(len(solver.signature.slots)):
        yield Op.LINK, index, (REF, REF), (1,)
    yield Op.IDENTITY, 0, (REF, REF, BOOL), (3,)
    for index, table in enumerate(library.tables):
        yield Op.TABLE, index, table.sorts, ()
    for index, definition in enumerate(library.definitions):
        if index != library.entry:
            grounds = sum(1 << wire for wire in set(definition.clauses[0].guard.wires))
            yield Op.CALL, index, definition.sorts, (grounds,)


def _extensions(solver, state):
    available = {}
    for wire, cell in sorted(state.wires.items()):
        available.setdefault(cell.sort, []).append(wire)
    new = state.next_wire

    def choose(port_sorts, mask, prefix=(), locals_=()):
        i = len(prefix)
        if i == len(port_sorts):
            yield prefix, locals_
            return
        sort = port_sorts[i]
        if mask & (1 << i):
            domain = available.get(sort, ())
            for wire in domain:
                solver.work.charge()
                yield from choose(port_sorts, mask, (*prefix, wire), locals_)
        else:
            for offset, existing in enumerate(locals_):
                solver.work.charge()
                if existing == sort:
                    yield from choose(port_sorts, mask, (*prefix, new + offset), locals_)
            solver.work.charge()
            if len(state.wires.keys() | set(state.reserved)) + len(locals_) < 32:
                yield from choose(port_sorts, mask, (*prefix, new + len(locals_)),
                                  (*locals_, sort))

    def key(box, inputs, sorts):
        unknowns = {}
        ports = tuple(
            (False, wire) if wire in inputs else (True, unknowns.setdefault(wire, len(unknowns)))
            for wire in box.wires
        )
        return box.op, box.auxiliary, ports, tuple(sorts)

    seen = {
        key(node.box, node.inputs, (state.wires[w].sort for w in node.outputs))
        for node in state.nodes if all(w in state.wires for w in node.outputs)
    }
    for op, aux, port_sorts, minimum in _extension_records(solver, state):
        solver.work.charge()
        full = (1 << len(port_sorts)) - 1
        for mask in range(full):
            solver.work.charge()
            if op == Op.CONSTRUCTOR:
                if not mask & 1 and mask != full ^ 1:
                    continue
            elif minimum and (mask & minimum[0]) != minimum[0]:
                continue
            for wires, sorts in choose(port_sorts, mask):
                inputs = tuple(dict.fromkeys(w for w in wires if w < new))
                if 1 + max((state.wires[w].depth for w in inputs), default=0) > solver.budget.d:
                    continue
                box = Box(op, wires, aux)
                if key(box, inputs, sorts) not in seen:
                    yield box, inputs, tuple(range(new, new + len(sorts))), sorts, mask


def _encoded_size(library, signature, boxes, exposed_sorts):
    """Packed arm bytes plus the records reachable from the fixed context."""
    tags = constructors(library)
    seen_sorts = {REF, LABEL, BOOL}
    seen_tables = set()
    seen_defs = set()
    size = 0

    def sort(index):
        nonlocal size
        if index in seen_sorts:
            return
        seen_sorts.add(index)
        decl = library.sorts[index - 3]
        size += 2
        if isinstance(decl, TreeDecl):
            for variant in decl.variants:
                size += 1 + len(variant.sorts)
                for dependency in variant.sorts:
                    sort(dependency)

    def arm(body):
        nonlocal size
        size += (sum(16 + 5 * len(box.wires) for box in body) + 7) // 8
        for box in body:
            aux = box.auxiliary
            if box.op == Op.CONSTRUCTOR:
                sort(tags[aux][0])
            elif box.op == Op.TABLE and aux not in seen_tables:
                seen_tables.add(aux)
                table = library.tables[aux]
                width = len(table.sorts)
                size += 4 + width + (width * len(table.rows) + 1) // 2
                for column in table.sorts:
                    sort(column)
            elif box.op in (Op.CALL, Op.SPLIT):
                definition(aux)

    def definition(index):
        nonlocal size
        if index in seen_defs:
            return
        seen_defs.add(index)
        record = library.definitions[index]
        size += 4 + len(record.sorts) + 5 * len(record.clauses)
        for port in record.sorts:
            sort(port)
        for clause in record.clauses:
            arm(clause.boxes)

    for entry in (*signature.entries, signature.answer, *exposed_sorts):
        sort(entry)
    definition(library.entry)
    arm(boxes)
    return size


def _observe_prefix(solver, initial, state, box, outputs):
    prefix = state.nodes[len(initial.nodes):]
    body = (*(node.box for node in prefix
              if node.box.op != Op.CALL or node.box.auxiliary != state.library.entry), box)
    seeded = dict(initial.wires)
    for node in prefix:
        if node.box.op == Op.CALL and node.box.auxiliary == state.library.entry:
            seeded.update((wire, state.wires[wire]) for wire in node.outputs)
    used = {wire for item in body for wire in item.wires}
    before = tuple(wire for node in prefix for wire in node.outputs)
    vectors = []
    for index, row in enumerate(state.rows):
        givens = {wire: cell.values[index] for wire, cell in seeded.items()
                  if wire in used or wire in before}
        status, observed = probe(state.library, row.prompt, solver.profile, body,
                                 givens, (*before, *outputs))
        if status != "success":
            return None
        vectors.append(observed[len(before):])
    return tuple(zip(*vectors))


def _latent_completions(solver, state, sort, wanted, pinned, *, fresh=()):
    if wanted is None or 2 + len(state.wires) > 32:
        return
    sources = tuple(sorted(state.wires))
    latent = state.next_wire
    result = latent + 1 if pinned is None else pinned
    sorts = {wire: state.wires[wire].sort for wire in sources}
    sorts[result] = sort
    environments = tuple(
        {wire: state.wires[wire].values[i] for wire in sources}
        for i in range(len(state.rows))
    )
    for table, first, second in latent_pairs(
        state.library, sorts, sources, environments, wanted, result, latent, solver.work,
        fresh=fresh,
    ):
        library, index = solver.install_table(state, table)
        if library is None:
            continue
        boxes = (Box(Op.TABLE, first, index), Box(Op.TABLE, second, index))
        givens = set((*first[:-1], *second[:-1])) - {latent}
        observations = []
        for row, environment in zip(state.rows, environments):
            status, values = probe(library, row.prompt, solver.profile, boxes,
                                   {w: environment[w] for w in sorted(givens)}, (latent, result))
            if status != "success":
                break
            observations.append(values)
        else:
            intermediate, answers = zip(*observations)
            candidate = solver.add(
                replace(state, library=library), boxes[0], first[:-1],
                (latent,), (intermediate,), (sort,)
            )
            if candidate is not None:
                candidate = solver.add(
                    candidate, boxes[1], second[:-1], (result,), (answers,), (sort,)
                )
                if candidate is not None:
                    yield candidate, result


def _completions(solver, initial, state, sort, wanted, match, pinned, level):
    from .search import batch_key

    mandatory = state.nodes[len(initial.nodes):]
    mandatory_outputs = tuple(wire for node in mandatory for wire in node.outputs)
    mandatory_ids = {id(node) for node in mandatory}
    pinned_ports = () if pinned is None else (pinned,)
    minimum = solver.cost(state, mandatory_outputs)

    def existing():
        for wire, cell in sorted(state.wires.items()):
            if cell.sort == sort:
                solver.work.charge()
                yield state, wire

    def admissible_cost(candidate, wire):
        dependencies = solver.dependencies(candidate, (wire,))
        if not mandatory_ids.issubset(id(node) for node in dependencies):
            return None
        if (pinned is not None and pinned != wire
                and not any(wire in node.outputs for node in dependencies)
                and candidate.wires[wire].depth >= solver.budget.d):
            return None
        total = solver.cost(candidate, (wire,), pinned=pinned_ports)
        if total <= solver.budget.g:
            return total

    def finish(order, candidate, wire):
        if match(candidate.wires[wire].values):
            yield solver.posting(candidate, wire) if order == 1 else (candidate, wire)

    copy_floor = int(not mandatory and pinned is not None and pinned not in state.wires)
    stages = [(copy_floor, 0, existing())]
    if mandatory_outputs:
        stages.append((1, 1, solver.recursive(state, sort, wanted, computed=True,
                                              pinned=pinned, fresh=mandatory_outputs,
                                              level=level)))
    stages.extend((
        (1, 2, solver.direct(state, sort, wanted, pinned=pinned, fresh=mandatory_outputs)),
        (2, 3, _latent_completions(solver, state, sort, wanted, pinned, fresh=mandatory_outputs)),
    ))
    # A pinned copy can delay a shallow completion by one box.
    later = []
    serial = count()
    for extra, order, candidates in sorted(stages):
        floor = minimum + extra
        if floor > solver.budget.g:
            break
        while later and later[0][:2] < (floor, order):
            _, earlier, _, candidate, wire = heappop(later)
            yield from finish(earlier, candidate, wire)
        for candidate, wire in candidates:
            total = admissible_cost(candidate, wire)
            if total is None:
                continue
            if total == floor:
                yield from finish(order, candidate, wire)
            else:
                heappush(later, (total, order, next(serial), candidate, wire))
    while later:
        _, order, _, candidate, wire = heappop(later)
        yield from finish(order, candidate, wire)

    if not mandatory_outputs or level >= solver.budget.h or minimum >= solver.budget.g:
        return
    partitions = solver.partitions(state, wanted, computed=True, fresh=mandatory_outputs)
    first = next(partitions, None)
    if first is None:
        return
    # Recursive arm search can exhaust the work budget between successive lifts.
    postings = set()
    for candidate, wire in solver.cases(
            state, sort, wanted, match, computed=True, pinned=pinned, level=level,
            fresh=mandatory_outputs, partitions=chain((first,), partitions)):
        if wire is None:
            key = frozenset((batch_key(row.prompt, row.prompt.entries), row.solved)
                            for row in candidate.rows)
            if key not in postings:
                postings.add(key)
                yield candidate, None
        elif admissible_cost(candidate, wire) is not None:
            yield candidate, wire


def joins(solver, initial, sort, wanted, match, pinned, level):
    """Settle one forward queue and suspend it across completion backtracking."""
    from .search import spelling

    serial = count()
    queue = []
    settled = set()
    context = tuple(sorted(initial.wires))
    interface = tuple(initial.wires[wire].sort for wire in context)

    def enqueue(state, syntax, box=None, inputs=(), outputs=(), sorts=()):
        prefix = state.nodes[len(initial.nodes):]
        exposed = tuple(wire for node in prefix for wire in node.outputs)
        body = solver.emit(state, (*exposed, *inputs))
        if box is not None:
            body = (*body, box)
        if len(body) > 16 or solver.box_cost(state.library, body) > solver.budget.g:
            return
        exposed_sorts = (*(state.wires[w].sort for w in exposed), *sorts)
        size = _encoded_size(state.library, solver.signature, body, exposed_sorts)
        if (size + 4) * 8 > solver.profile.L:
            return
        key = (size, len(body), syntax)
        heappush(queue, (key, next(serial), state, box, inputs, outputs, sorts))

    def extend(state, syntax):
        exposed = tuple(wire for node in state.nodes[len(initial.nodes):]
                        for wire in node.outputs)
        if solver.cost(state, exposed) >= solver.budget.g:
            return
        for box, inputs, outputs, sorts, mask in _extensions(solver, state):
            order = (*syntax, (box.op, box.auxiliary, mask, box.wires, sorts))
            enqueue(state, order, box, inputs, outputs, sorts)
        if exposed:
            called = {node.inputs for node in state.nodes
                      if node.box.op == Op.CALL and node.box.auxiliary == 0}
            for candidate, wire in solver.recursive(
                state, solver.signature.answer, None, computed=True, fresh=exposed, level=level
            ):
                node = candidate.nodes[-1]
                if node.inputs in called:
                    continue
                mask = (1 << len(node.inputs)) - 1
                order = (*syntax, (node.box.op, node.box.auxiliary, mask, node.box.wires,
                                   (candidate.wires[wire].sort,)))
                enqueue(candidate, order)

    yield from _completions(solver, initial, initial, sort, wanted, match, pinned, level)
    extend(initial, ())
    while queue:
        key, _, state, box, inputs, outputs, sorts = heappop(queue)
        if box is not None:
            values = _observe_prefix(solver, initial, state, box, outputs)
            if values is None:
                continue
            state = solver.add(state, box, inputs, outputs, values, sorts)
            if state is None:
                continue
        produced = tuple(wire for node in state.nodes[len(initial.nodes):]
                         for wire in node.outputs)
        observations = (
            interface, (1 << len(interface)) - 1, tuple(range(len(interface))),
            tuple(state.wires[wire].sort for wire in produced),
            tuple(tuple(map(spelling, row)) for row in
                  zip(*(state.wires[wire].values for wire in produced))),
        )
        if observations in settled:
            continue
        settled.add(observations)
        yield from _completions(solver, initial, state, sort, wanted, match, pinned, level)
        extend(state, key[2])


def lower(solver, state, sort, wanted, match, pinned, level):
    """Try scoped witness-dependent bodies after the ordinary forward agenda."""
    if sort != BOOL or level >= solver.budget.h or solver.budget.g < 2 or not solver.budget.d:
        return
    sources = tuple(w for w in sorted(state.wires) if state.wires[w].depth < solver.budget.d)
    targets = wanted if wanted is not None else (None,) * len(state.rows)
    sorts = {wire: state.wires[wire].sort for wire in sources}
    environments = tuple(
        {wire: state.wires[wire].values[i] for wire in sources}
        for i in range(len(state.rows))
    )
    result = state.next_wire if pinned is None else pinned
    for candidate, context in lower_definitions(
        state.library, solver.signature, solver.profile, sorts, sources,
        tuple(row.prompt for row in state.rows), environments, targets, solver.work,
        solver.budget.g - 1, exclude=illegal_split_callees(state.library)
    ):
        latest = candidate.definitions[-1]
        library, index = solver.install_definition(
            replace(state, library=replace(candidate, definitions=candidate.definitions[:-1])),
            latest,
        )
        if library is None:
            continue
        placed = solver.add_probed(
            replace(state, library=library), Box(Op.SPLIT, (*context, result), index),
            context, (result,), (BOOL,)
        )
        if placed is not None and match(placed.wires[result].values):
            yield placed, result
