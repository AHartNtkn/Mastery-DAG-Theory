"""Fit stationary list recurrences over already certified word skills."""

from itertools import permutations, product
from typing import NamedTuple

from .expressions import compileexpr
from .scan import Code, CodeRef, L, N, O, c2, paths, r, slots


class ListShape(NamedTuple):
    tag: int
    head: int
    tail: int
    nil: int


class Step(NamedTuple):
    skill: str | None
    operands: tuple[int, ...] = ()


class Countdown(NamedTuple):
    skill: str
    count_port: int
    parameter: int
    terminal: int


_IDENTITY = Step(None)


def _at(graph, path):
    node, = graph.entries
    for slot in path:
        node = graph.links[node][slot]
        if node is None:
            return
    return node


def _word(graph, node):
    if not set(slots(graph, node)) - {N}:
        return paths(graph, node, word_limit=None).get(())


def _parse(graph, node, shape):
    pair = tuple(sorted((shape.head, shape.tail)))
    terms, seen = [], set()
    while graph.labels[node] == shape.tag and slots(graph, node) == pair:
        if node in seen:
            return
        seen.add(node)
        term = _word(graph, graph.links[node][shape.head])
        if not term:
            return
        terms.append(term)
        node = graph.links[node][shape.tail]
    if graph.labels[node] == shape.nil and not slots(graph, node):
        return tuple(terms)


def _lists(graphs, path=()):
    roots = [_at(graph, path) for graph in graphs]
    if any(root is None or len(slots(graph, root)) != 2 for graph, root in zip(graphs, roots)):
        return
    first, root = graphs[0], roots[0]
    for head, tail in permutations(slots(first, root)):
        node = root
        for _ in first.labels:
            child = first.links[node][tail]
            if child is None:
                break
            node = child
        else:
            continue
        shape = ListShape(first.labels[root], head, tail, first.labels[node])
        sequences = tuple(_parse(graph, node, shape) for graph, node in zip(graphs, roots))
        if all(seq and len(seq) >= 2 for seq in sequences):
            yield shape, sequences


def _steps(library, sequences, group, parameters=None):
    for skill, entry in library.items():
        if entry.ports != (None,):
            continue
        if entry.arity == 1 and parameters is None:
            choices = ((0,),)
        elif entry.arity == 2 and parameters is not None:
            choices = ((0, 1), (1, 0))
        else:
            continue
        for operands in choices:
            if all(entry.evaluate(tuple((state, None if parameters is None else parameters[i])[j]
                                        for j in operands)) == (expected,)
                   for i in group for state, expected in zip(sequences[i], sequences[i][1:])):
                yield Step(skill, operands)


def _unfold_steps(library, sequences, group, parameters):
    if all(len(set(sequences[i])) == 1 for i in group):
        yield _IDENTITY
    yield from _steps(library, sequences, group)
    if parameters is not None:
        yield from _steps(library, sequences, group, parameters)


def _countdowns(words, lengths, library, action_parameters):
    """Fit list lengths as distances along one verified word action's orbit."""
    longest = max(lengths)
    if longest > c2.MISS:
        return
    start = words[lengths.index(longest)]
    for skill, entry in library.items():
        if entry.arity != 2 or entry.ports != (None,):
            continue
        for fixed_port, symbols in enumerate(action_parameters(skill)):
            for symbol in symbols:
                fixed = (symbol,)
                chain, seen = [start], {start}
                for _ in range(longest - 1):
                    state = chain[-1]
                    result = entry.evaluate((fixed, state) if fixed_port == 0 else (state, fixed))
                    if not result or len(result[0]) != 1 or result[0] in seen:
                        break
                    chain.append(result[0])
                    seen.add(result[0])
                else:
                    if all(chain[longest - length] == word for word, length in zip(words, lengths)):
                        yield Countdown(skill, 1 - fixed_port, symbol, chain[-1][0])


def _unfold(shape, seed, parameter, count, countdown, reverse, guard, cases, library):
    deps = {step.skill for _, step in cases if step.skill is not None}
    deps.add(countdown.skill)
    writes = set().union(*(library[skill].writes for skill in deps))
    free = [register for register in range(14, 5, -1) if register not in writes]
    if len(free) < 2:
        return
    resume, frame = free[:2]
    state_slot, parameter_slot, count_slot, first_slot, last_slot, guard_slot = range(6)
    code = Code()
    emit = code.emit

    def put(slot, register):
        emit(O.LINK, r[frame], slot, r[register])

    def get(register, slot):
        code.path(register, frame, (slot,))

    def clone(register):
        code.path(2, frame, (7,))
        code.reverse(register, 2, 3)
        code.reverse(2, register, 3, False)

    emit(O.COPY, r[resume], r[15])
    emit(O.ALLOC, r[frame], L(0))
    for slot, source in ((state_slot, seed), (parameter_slot, parameter)):
        if type(source) is int:
            emit(O.ALLOC, r[1], L(source))
        elif source is None:
            continue
        else:
            code.path(1, 0, source)
            clone(1)
        put(slot, 1)
    if guard is not None:
        code.path(1, 0, guard)
        emit(O.READ, r[1], r[1])
        emit(O.ALLOC, r[1], r[1])
        put(guard_slot, 1)
    code.path(1, 0, count)
    code.path(2, 1, (N,))
    single = emit(O.EQ, r[2], L(None), 0)
    emit(O.FAIL)
    code.patch(single)
    emit(O.READ, r[1], r[1])
    emit(O.ALLOC, r[1], r[1])
    put(count_slot, 1)
    if reverse:
        emit(O.ALLOC, r[1], L(shape.nil))
        put(first_slot, 1)

    loop = code.here()
    get(0, state_slot)
    if any(step == _IDENTITY for _, step in cases):
        clone(0)
    emit(O.ALLOC, r[1], L(shape.tag))
    emit(O.LINK, r[1], shape.head, r[0])
    if reverse:
        get(2, first_slot)
        emit(O.LINK, r[1], shape.tail, r[2])
        put(first_slot, 1)
    else:
        get(2, last_slot)
        first_term = emit(O.EQ, r[2], L(None), 0)
        emit(O.LINK, r[2], shape.tail, r[1])
        remembered = emit(O.JUMP, 0)
        code.patch(first_term)
        put(first_slot, 1)
        code.patch(remembered)
        put(last_slot, 1)
    get(1, count_slot)
    code.path(2, 1, (N,))
    single = emit(O.EQ, r[2], L(None), 0)
    emit(O.FAIL)
    code.patch(single)
    emit(O.READ, r[2], r[1])
    done = emit(O.EQ, r[2], L(countdown.terminal), 0)
    emit(O.ALLOC, r[0], L(library[countdown.skill].tag))
    emit(O.LINK, r[0], countdown.count_port, r[1])
    emit(O.ALLOC, r[1], L(countdown.parameter))
    emit(O.LINK, r[0], 1 - countdown.count_port, r[1])
    emit(O.CALL, r[15], CodeRef(countdown.skill))
    put(count_slot, 0)
    for symbol, step in cases:
        if guard is not None:
            get(1, guard_slot)
            emit(O.READ, r[1], r[1])
            skip = emit(O.NE, r[1], L(symbol), 0)
        if step.skill is not None:
            emit(O.ALLOC, r[0], L(library[step.skill].tag))
            for port, source in enumerate(step.operands):
                get(1, source)
                emit(O.LINK, r[0], port, r[1])
            emit(O.CALL, r[15], CodeRef(step.skill))
            put(state_slot, 0)
        emit(O.JUMP, loop)
        if guard is not None:
            code.patch(skip)
    emit(O.FAIL)
    code.patch(done)
    if not reverse:
        get(2, last_slot)
        emit(O.ALLOC, r[1], L(shape.nil))
        emit(O.LINK, r[2], shape.tail, r[1])
    get(0, first_slot)
    emit(O.COPY, r[15], r[resume])
    label = (f'unfold(seed={seed}, count={count}, countdown={countdown}, '
             f'reverse={reverse}, guard={guard}, steps={cases})')
    return label, code.done(), deps


def _fit_unfold(outputs, columns, library, action_parameters):
    for shape, sequences in _lists(outputs):
        lengths = tuple(map(len, sequences))
        if len(set(lengths)) < 2:
            continue
        for count, words in columns.items():
            if any(len(word) != 1 for word in words):
                continue
            countdowns = tuple(_countdowns(words, lengths, library, action_parameters))
            if not countdowns:
                continue
            for reverse in (False, True):
                ordered = tuple(seq[::-1] for seq in sequences) if reverse else sequences
                starts = tuple(seq[0] for seq in ordered)
                seeds = [path for path, column in columns.items() if column == starts]
                if len(set(starts)) == 1 and len(starts[0]) == 1:
                    seeds.append(starts[0][0])
                for seed in seeds:
                    if all(len(set(seq)) == 1 for seq in ordered):
                        for countdown in countdowns:
                            candidate = _unfold(shape, seed, None, count, countdown, reverse,
                                                None, ((None, _IDENTITY),), library)
                            if candidate:
                                yield candidate
                        continue
                    for parameter in (None, *columns):
                        for guard in (None, *columns):
                            if guard is not None and (guard in (count, parameter, seed)
                                    or not 2 <= len(set(columns[guard])) <= 4
                                    or any(len(word) != 1 for word in columns[guard])):
                                continue
                            groups = {}
                            for index in range(len(ordered)):
                                flag = None if guard is None else columns[guard][index][0]
                                groups.setdefault(flag, []).append(index)
                            if any(len({lengths[index] for index in group}) < 2
                                   for group in groups.values()):
                                continue
                            options = [_unfold_steps(library, ordered, group, columns.get(parameter))
                                       for group in groups.values()]
                            for actions in product(*options):
                                if guard is not None and len(set(actions)) == 1:
                                    continue
                                if parameter is not None and not any(1 in step.operands for step in actions):
                                    continue
                                for countdown in countdowns:
                                    candidate = _unfold(shape, seed, parameter, count, countdown,
                                                        reverse, guard, tuple(zip(groups, actions)), library)
                                    if candidate:
                                        yield candidate


def _term(path, shape, index):
    return 'x', (*path, *((shape.tail,) * index), shape.head)


def _call(step, state, parameter):
    return ('c', step.skill, tuple((state, parameter)[index] for index in step.operands), None)


def _inverse_options(library, sequences, group, parameters, first, second):
    for skill, entry in library.items():
        if entry.arity != 2:
            continue
        for flip in (False, True):
            ports = (second, first) if flip else (first, second)
            values = [entry.evaluate(seq[:2][::-1] if flip else seq[:2]) for seq in sequences]
            for index, output in enumerate(entry.ports):
                if all(values[i] and values[i][index] == parameters[i] for i in group):
                    yield ('c', skill, ports, output), values, index


def _recognize(outputs, path, shape, sequences, library):
    fields = slots(outputs[0], outputs[0].entries[0])
    tag = outputs[0].labels[outputs[0].entries[0]]
    if len(fields) != 2 or any(slots(graph, graph.entries[0]) != fields or graph.labels[graph.entries[0]] != tag
                               for graph in outputs):
        return
    first, second, third = (_term(path, shape, index) for index in range(3))
    for label, value in permutations(fields):
        flags = tuple(_word(graph, graph.links[graph.entries[0]][label]) for graph in outputs)
        parameters = tuple(_word(graph, graph.links[graph.entries[0]][value]) for graph in outputs)
        if not all(parameters) or not all(flag and len(flag) == 1 for flag in flags) or len(set(flags)) != 2:
            continue
        choices = {}
        for flag in sorted(set(flags)):
            group = [index for index, observed in enumerate(flags) if observed == flag]
            if len({parameters[index] for index in group}) < 2:
                break
            forward = tuple(_steps(library, sequences, group, parameters))
            options = choices[flag] = []
            if not forward:
                continue
            for inverse, values, index in _inverse_options(library, sequences, group, parameters, first, second):
                body = 'g', tag, ((label, ('l', flag)), (value, inverse))
                options.append((body, None))
                if not all(values):
                    continue
                for step in forward:
                    predicted = [library[step.skill].evaluate(tuple((seq[1], result[index])[slot]
                                                                  for slot in step.operands))
                                 for seq, result in zip(sequences, values)]
                    if all(word and ((word == (seq[2],)) == (observed == flag))
                           for word, seq, observed in zip(predicted, sequences, flags)):
                        options.append((body, _call(step, second, inverse)))
        else:
            seen = set()
            for a, b in permutations(choices):
                for (yes, guard), (no, _) in product(choices[a], choices[b]):
                    if guard is None:
                        continue
                    candidate = compileexpr(('i', guard, third, yes, no), library)
                    if candidate and frozenset(candidate[2]) not in seen:
                        seen.add(frozenset(candidate[2]))
                        yield candidate


def generate(rows, library, action_parameters):
    if not rows:
        return
    inputs, outputs = zip(*((raw, answers[0]) for raw, answers in rows))
    observed = tuple(paths(graph, graph.entries[0], word_limit=None) for graph in inputs)
    common = sorted(set.intersection(*(set(row) for row in observed)) - {()})
    columns = {path: tuple(row[path] for row in observed) for path in common}
    yield from _fit_unfold(outputs, columns, library, action_parameters)

    targets = tuple(_word(graph, graph.entries[0]) for graph in outputs)
    for port in slots(inputs[0], inputs[0].entries[0]):
        path = (port,)
        for shape, sequences in _lists(inputs, path):
            length = len(sequences[0])
            if not all(len(seq) == length for seq in sequences):
                continue
            if not all(targets):
                if length >= 3:
                    yield from _recognize(outputs, path, shape, sequences, library)
                continue
            extended = tuple(seq + (target,) for seq, target in zip(sequences, targets))
            group = range(len(inputs))
            last = _term(path, shape, length - 1)
            parameters = ((parameter, column) for parameter, column in columns.items() if parameter[0] != port)
            for parameter, column in ((None, None), *parameters):
                for step in _steps(library, extended, group, column):
                    if step.skill is None:
                        continue
                    candidate = compileexpr(_call(step, last, ('x', parameter)), library)
                    if candidate:
                        yield candidate
            first, second = (_term(path, shape, index) for index in range(2))
            if length >= 3 and tuple(_steps(library, sequences, group, targets)):
                for inverse, _, _ in _inverse_options(library, sequences, group, targets, first, second):
                    candidate = compileexpr(inverse, library)
                    if candidate:
                        yield candidate
