"""Fit word spans and lower them to ordinary C2 graph walks."""

from itertools import islice, product
from typing import NamedTuple

from ..linkage import HEADER_BITS
from .scan import Code, L, N, O, c2, r


_WORD_INSTRUCTIONS = (c2.Limits().bits - HEADER_BITS) // 32
_SPAN_COLUMNS = 128
_EXPRESSION_SPANS = 24


class Span(NamedTuple):
    op: str
    path: tuple[int, ...]
    argument: object = None


class Piece(NamedTuple):
    span: Span | None
    symbol: int | None = None


def split(word, separator, side):
    """Select a nonempty side of the first internal separator."""
    try:
        index = word.index(separator)
    except ValueError:
        return
    if 0 < index < len(word) - 1:
        return word[:index] if side == 'before' else word[index + 1:]


def _separators(column):
    for symbol in sorted(set.intersection(*(set(word[1:-1]) for word in column))):
        if all(word.count(symbol) == 1 for word in column):
            left = tuple(split(word, symbol, 'before') for word in column)
            right = tuple(split(word, symbol, 'after') for word in column)
            if len(set(left)) >= 2 and len(set(right)) >= 2:
                yield symbol, left, right


def split_columns(sources):
    """Offer bounded, distinct fitting columns from recurring delimiters."""
    spans = {}
    seen = set(sources.values())
    for (_, path), column in sources.items():
        for symbol, left, right in _separators(column):
            for side, values in (('before', left), ('after', right)):
                if values not in seen:
                    spans['s', path, symbol, side] = values
                    seen.add(values)
                    if len(spans) == _EXPRESSION_SPANS:
                        return spans
    return spans


def _suffix_start(word, symbol):
    return next((index + 1 for index in range(len(word) - 1, -1, -1)
                 if word[index] != symbol), 0)


def _select(span, row):
    op, path, arg = span
    word = row[path]
    if op == 'all':
        return word
    if op in ('before', 'after'):
        return split(word, arg, op)
    if op == 'trim':
        symbol, fill = arg
        suffix = split(word, symbol, 'after')
        if suffix:
            start = next((index for index, label in enumerate(suffix) if label != fill), len(suffix) - 1)
            return suffix[start:]
        return
    if op == 'left':
        return word[arg:arg + 1]
    if op == 'right':
        return word[-arg - 1:len(word) - arg]
    if op == 'drop left':
        return word[arg:]
    if op == 'drop right':
        return word[:-arg]
    if op in ('head', 'tail'):
        width = len(row[arg]) - 1
        if 0 < width <= len(word):
            return word[:-width] if op == 'head' else word[-width:]
        return
    if op == 'pad':
        other, symbol = arg
        width = len(row[other]) - 1
        if width >= len(word):
            return (symbol,) * (width - len(word)) + word
        return
    start = _suffix_start(word, arg)
    return word[:start] if op == 'strip' else word[start:]


def _spans(columns, alphabet):
    for path in columns:
        yield Span('all', path)
    for path, column in columns.items():
        for symbol, _, suffixes in _separators(column):
            yield Span('before', path, symbol)
            yield Span('after', path, symbol)
            for fill in sorted({suffix[0] for suffix in suffixes if len(suffix) > 1}):
                yield Span('trim', path, (symbol, fill))
        symbol = column[0][-1]
        if all(word[-1] == symbol and 0 < _suffix_start(word, symbol) for word in column):
            yield Span('strip', path, symbol)
            yield Span('run', path, symbol)
    for path, column in columns.items():
        for other, widths in columns.items():
            if all(1 < len(reference) <= len(word) for word, reference in zip(column, widths)):
                yield Span('head', path, other)
                yield Span('tail', path, other)
            if (all(len(word) < len(reference) for word, reference in zip(column, widths))
                    and any(len(word) + 1 < len(reference) for word, reference in zip(column, widths))):
                for symbol in alphabet:
                    yield Span('pad', path, (other, symbol))
    widths = {path: min(map(len, column)) for path, column in columns.items()}
    for offset in range(min(max(widths.values()), _SPAN_COLUMNS)):
        for path, width in widths.items():
            if offset < width:
                yield Span('left', path, offset)
                yield Span('right', path, offset)
                if offset:
                    yield Span('drop left', path, offset)
                    yield Span('drop right', path, offset)


def _choices(spans, goal, values, matching):
    exact = matching(goal)
    if exact is not None:
        yield (Piece(exact),)
    if (len(set(goal)) > 1 and len(goal[0]) > 1
            and all(word[0] == goal[0][0] and set(word[1:]) == {goal[0][1]} for word in goal)):
        for span in spans:
            column = values(span)
            if all(len(word) + 1 == len(answer) for word, answer in zip(column, goal)):
                yield (Piece(None, goal[0][0]), Piece(span, goal[0][1]))
    for span in spans:
        column = values(span)
        if not all(len(word) < len(answer) and answer[:len(word)] == word
                   for word, answer in zip(column, goal)):
            continue
        rest = tuple(answer[len(word):] for word, answer in zip(column, goal))
        exact = matching(rest)
        if exact is not None:
            yield (Piece(span), Piece(exact))
        symbol = rest[0][0]
        if all(len(word) > 1 and word[0] == symbol for word in rest):
            suffix = tuple(word[1:] for word in rest)
            exact = matching(suffix)
            if exact is not None:
                yield (Piece(span), Piece(None, symbol), Piece(exact))


def _require(code, op, left, right):
    valid = code.emit(op, r[left], right, 0)
    code.emit(O.FAIL)
    code.patch(valid)


def _prepend(code, source):
    code.emit(O.ALLOC, r[3], source)
    code.emit(O.LINK, r[3], N, r[4])
    code.emit(O.COPY, r[4], r[3])


def _separator(code, symbol, after):
    emit = code.emit
    target = 1 if after else 2
    emit(O.READ, r[3], r[1])
    _require(code, O.NE, 3, L(symbol))
    emit(O.COPY, r[target], r[1])
    loop = code.here()
    emit(O.READ, r[3], r[target])
    stop = emit(O.EQ, r[3], L(symbol), 0)
    code.path(target, target, (N,))
    emit(O.JUMP, loop)
    code.patch(stop)
    code.path(3, target, (N,))
    _require(code, O.NE, 3, L(None))
    if after:
        emit(O.COPY, r[1], r[3])


def _append_span(code, paint=None):
    """Copy the half-open interval r1..r2 into the reversed accumulator r4."""
    emit = code.emit
    _require(code, O.NE, 1, r[2])
    loop = code.here()
    if paint is None:
        emit(O.READ, r[3], r[1])
    else:
        _require(code, O.NE, 1, L(None))
    _prepend(code, r[3] if paint is None else L(paint))
    code.path(1, 1, (N,))
    emit(O.NE, r[1], r[2], loop)


def emit_split(code, path, separator, side):
    """Copy an extracted word from the envelope in r0 back into r0."""
    code.path(1, 0, path)
    code.emit(O.ALLOC, r[4], L(0))
    code.path(4, 4, (N,))
    code.emit(O.COPY, r[2], r[4])
    code.emit(O.COPY, r[0], r[4])
    _separator(code, separator, side == 'after')
    _append_span(code)
    code.reverse(4, 0, 3, False)


def _bounds(code, span, paint):
    op, path, arg = span
    emit = code.emit
    code.path(1, 0, path)
    emit(O.COPY, r[2], r[9])
    if op in ('before', 'after', 'trim'):
        _separator(code, arg[0] if op == 'trim' else arg, op != 'before')
        if op == 'trim':
            loop = code.here()
            code.path(5, 1, (N,))
            last = emit(O.EQ, r[5], L(None), 0)
            emit(O.READ, r[3], r[1])
            done = emit(O.NE, r[3], L(arg[1]), 0)
            emit(O.COPY, r[1], r[5])
            emit(O.JUMP, loop)
            code.patch(last, done)
    elif op in ('strip', 'run'):
        emit(O.COPY, r[2], r[1])
        emit(O.COPY, r[5], r[1])
        loop = code.here()
        emit(O.READ, r[3], r[5])
        code.path(5, 5, (N,))
        same = emit(O.EQ, r[3], L(arg), 0)
        emit(O.COPY, r[2], r[5])
        code.patch(same)
        emit(O.NE, r[5], L(None), loop)
        if op == 'run':
            emit(O.COPY, r[1], r[2])
            emit(O.COPY, r[2], r[9])
    elif op in ('left', 'drop left'):
        code.path(1, 1, (N,) * arg)
    elif op in ('right', 'drop right', 'head', 'tail', 'pad'):
        target = 2 if op in ('drop right', 'head') else 1
        if op in ('right', 'drop right'):
            code.path(5, 1, (N,) * (arg + (op == 'right')))
        else:
            other = arg[0] if op == 'pad' else arg
            code.path(5, 0, (*other, N) if op == 'pad' else other)
            emit(O.COPY, r[6], r[1] if op == 'pad' else r[5])
            if op != 'pad':
                emit(O.COPY, r[5], r[1])
                code.path(6, 6, (N,))
            loop = code.here()
            done = emit(O.EQ, r[6], L(None), 0)
            code.path(5, 5, (N,))
            code.path(6, 6, (N,))
            emit(O.JUMP, loop)
            code.patch(done)
        emit(O.COPY, r[target], r[1])
        loop = code.here()
        done = emit(O.EQ, r[5], L(None), 0)
        code.path(5, 5, (N,))
        if op == 'pad':
            _prepend(code, L(arg[1] if paint is None else paint))
        else:
            code.path(target, target, (N,))
        emit(O.JUMP, loop)
        code.patch(done)
    if op in ('left', 'right'):
        code.path(2, 1, (N,))


def _lower(shape, fields):
    code = Code()
    emit = code.emit
    emit(O.ALLOC, r[9], L(0))
    code.path(9, 9, (N,))
    if shape:
        emit(O.ALLOC, r[8], L(shape[0]))
    for slot, field in zip(shape[1] if shape else (None,), fields):
        emit(O.COPY, r[4], r[9])
        for span, symbol in field:
            if span is None:
                _prepend(code, L(symbol))
            else:
                _bounds(code, span, symbol)
                _append_span(code, symbol)
        emit(O.COPY, r[7], r[9])
        code.reverse(4, 7, 3, False)
        if shape:
            emit(O.LINK, r[8], slot, r[7])
    emit(O.COPY, r[0], r[8 if shape else 7])
    if code.here() < _WORD_INSTRUCTIONS:
        return code.done()


def generate(sources, goals, shape):
    if not sources or not goals:
        return
    columns = {path: column for (_, path), column in sources.items()}
    column_paths = tuple(columns)
    rows = tuple(dict(zip(columns, row)) for row in zip(*columns.values()))
    alphabet = sorted({symbol for goal in goals.values() for word in goal for symbol in word})

    def values(span):
        return tuple(_select(span, row) for row in rows)

    # Keep span descriptors instead of materializing every slice of a long input.
    pool = {}
    size = 0

    def matching(column):
        return next((span for span in pool.get(hash(column), ()) if values(span) == column), None)

    for span in _spans(columns, alphabet):
        column = values(span)
        if not all(column):
            continue
        bucket = pool.setdefault(hash(column), [])
        existing = matching(column)
        if existing is None:
            bucket.append(span)
            size += 1
            if size == _SPAN_COLUMNS:
                break
        elif span.op == 'after' and existing.op == 'trim':
            # A pure split transfers to arbitrary symbols in the suffix.
            bucket[bucket.index(existing)] = span

    spans = tuple(span for bucket in pool.values() for span in bucket)
    choices = (_choices(spans, goal, values, matching) for goal in goals.values())
    for fields in islice(product(*choices), _SPAN_COLUMNS):
        if all(len(field) == 1 and field[0].span.op == 'all' for field in fields):
            continue
        body = _lower(shape, fields)
        if body is None:
            continue

        def evaluate(args, fields=fields):
            row = dict(zip(column_paths, args))
            result = []
            for field in fields:
                word = ()
                for span, symbol in field:
                    piece = (symbol,) if span is None else _select(span, row)
                    if not piece:
                        return
                    word += piece if span is None or symbol is None else (symbol,) * len(piece)
                result.append(word)
            return tuple(result)

        yield 'span ' + repr(fields), body, set(), evaluate
