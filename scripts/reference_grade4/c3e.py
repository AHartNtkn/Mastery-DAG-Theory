"""Whole-answer discovery for extremal divisibility and ordered lists."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from math import gcd, lcm
from types import MappingProxyType

from mastery_dag.c123 import c1, c2, c3a, c3b, c5
from . import c3c, c3d, grade4_c1 as grade4
from mastery_dag.c123.c2 import Op

_ARITHMETIC_TAGS = MappingProxyType({
    "Add": grade4.ADD_TAG, "Sub": grade4.SUBTRACT_TAG, "Mul": grade4.MUL_TAG,
    "DivRem": grade4.DIVIDE_REMAINDER, "ExactDiv": grade4.EXACT_DIVIDE,
    "GCF": grade4.GCF, "LCM": grade4.LCM, "Reduce": grade4.REDUCE,
})
TAGS = MappingProxyType({
    **_ARITHMETIC_TAGS, "Div": grade4.DIVISORS, "Batch": grade4.PRIMES_UP_TO,
})
_FAMILIES = {
    TAGS[skill]: grade4.BY_NAME[name] for skill, name in zip(TAGS, (
        "add", "subtract", "multiply", "divide_remainder", "exact_divide",
        "gcf", "lcm", "reduce_fraction", "divisors", "primes_up_to",
    ), strict=True)
}
_REQUESTS = {
    "GCF": ((48, 18), (84, 60)),
    "LCM": ((12, 18), (15, 20)),
    "Reduce": ((18, 24), (42, 56), (0, 8), (9, 10)),
}
_RECTANGLE = tuple(product(range(1, 7), repeat=2))
Word = c1.Word


def _held_out(skill):
    family = _FAMILIES[TAGS[skill]]
    cases = family.seed + family.held
    if skill == "Reduce":
        cases = tuple(record.fields for (record,) in cases)
    return (*cases, *_REQUESTS[skill])


def _training(skill):
    held = _held_out(skill)
    rectangle = _RECTANGLE
    if skill == "Reduce":
        rectangle += tuple((0, value) for value in range(1, 7))
    return tuple(pair for pair in rectangle if pair not in held)


def c3e_workload() -> dict[str, tuple[tuple[int, ...], ...]]:
    """The common 479-prompt workload, with exact divide in logical argument order."""
    return {
        "Add": _RECTANGLE, "Sub": tuple((a, b) for a, b in _RECTANGLE if a >= b),
        "Mul": _RECTANGLE, "DivRem": _RECTANGLE,
        "ExactDiv": tuple((a, b) for a, b in _RECTANGLE if a % b == 0),
        **{skill: (*_training(skill), *_held_out(skill)) for skill in _REQUESTS},
        "Div": tuple((n,) for n in range(1, 101)),
        "Batch": tuple((n,) for n in range(101)),
    }


def c3e_prompt(tag: int, *values: int, notation: c1.DecimalFormat = c1.DECIMAL) -> c1.Incidence:
    """Render public syntax, including diagnostic cases outside the C1 promise."""
    c3d._check_notation(notation)
    if tag not in _FAMILIES:
        raise ValueError(f"unsupported C3e tag {tag}")
    fields = tuple(map(notation.word, values))
    if tag == TAGS["Reduce"]:
        fields = (grade4.Form(grade4.FRACTION, fields),)
    elif tag == TAGS["ExactDiv"]:
        fields = fields[::-1]
    return grade4.render(grade4.Form(tag, fields))


def c3e_accepts(raw: c1.Incidence, answer: c1.Incidence | None,
                notation: c1.DecimalFormat = c1.DECIMAL) -> bool:
    """Grade using C1, with strictly increasing enumeration for the two list tags."""
    c3d._check_notation(notation)
    tag = raw.labels[raw.entries[0]]
    family = _FAMILIES.get(tag)
    if family is None or answer is None:
        return False
    if notation != c1.DECIMAL:
        decode = dict(zip(notation.digits, c1.DECIMAL.digits))

        def relabel(graph):
            return c1.Incidence(tuple(decode.get(label, label) for label in graph.labels),
                                graph.links, graph.entries, graph.vocabulary)

        raw, answer = relabel(raw), relabel(answer)
    if not family.accepts(raw, answer):
        return False
    if tag in (TAGS["Div"], TAGS["Batch"]):
        values = grade4._sequence(grade4._read(answer))
        return all(a < b for a, b in zip(values, values[1:]))
    return True


@dataclass(frozen=True)
class Preparation:
    notation: c1.DecimalFormat
    division: c3d.DivisionDiscovery
    multiplier: c3c.ArithmeticLibrary
    suffix: c2.Table
    rr: tuple[c2.Table, ...]

    @property
    def tables(self) -> tuple[c2.Table, ...]:
        return self.division.tables


def _prepare(notation):
    division = c3d.discover_division(notation)
    multiplier = c3c.prepare_arithmetic(notation)
    suffix = c3b._table({(digit, 0): (step, 0) for digit, step in multiplier.mul.suffix.items()})
    decision = c3a.fit_decision((
        (notation.word(n), c1.YES if c1._is_prime(n) else c1.NO) for n in range(101)
    ), c1.PRIME_TAG)
    rr = next(layout for layout in decision.layouts if layout.axes == "RR")
    return Preparation(notation, division, multiplier, suffix, rr.image.tables)


def _actions(preparation):
    codec, tables = preparation.division.codec, preparation.tables
    step = {op: c3b._WordAction(codec, tables[i:i + 2]) for op, i in (("F", 0), ("I", 2))}
    blank = (codec.blank,)
    fold = preparation.division.folds[0]

    @cache
    def box(operation, left, right, width):
        action = step[operation]
        if max(len(left), len(right)) > width:
            return None
        padded = action.run(left, right, width=width)
        return None if padded is None else codec.decode(padded)

    @cache
    def evaluator(width):
        return c3d._boxed_fold(codec, tables, width)[2]

    @cache
    def pair(left, right):
        if right == blank:
            return None
        return evaluator(max(len(left), len(right)))(fold, (left, right))

    @cache
    def apply(operation, left, right):
        if operation in ("F", "I"):
            return step[operation].run(left, right)
        if operation == "Mul":
            return preparation.multiplier.run(operation, left, right)
        result = pair(left, right)
        if result is None:
            return None
        quotient, remainder = result
        if operation == "ExactDiv":
            return quotient if remainder == blank else None
        return quotient if operation == "Q" else remainder

    return box, pair, apply


@dataclass(frozen=True, slots=True)
class Reduction:
    operation: str
    sources: tuple[int, int]
    test: int
    symbol: int
    result: int


def _reduce(plan, pair, apply, width=None):
    seen = set()
    left, right = plan.sources
    while pair not in seen:
        if pair[plan.test] == (plan.symbol,):
            return pair[plan.result]
        seen.add(pair)
        value = apply(plan.operation, pair[left], pair[right])
        if value is None or (width is not None and len(value) > width):
            return None
        pair = pair[1], value
    return None


def _fit_reduction(rows, alphabet, apply):
    trials = 0
    hits = []
    for operation, left, right, test, symbol, result in product(
        ("F", "I", "Mul", "Q", "R", "ExactDiv"), range(2), range(2), range(2), alphabet, range(2),
    ):
        plan = Reduction(operation, (left, right), test, symbol, result)
        trials += 1
        if all(_reduce(plan, pair, apply, width=2) == target for pair, target in rows):
            hits.append(plan)
    if len(hits) != 1:
        raise ValueError(f"C3e expected one reduction, found {len(hits)}")
    return hits[0], trials


@dataclass(frozen=True, slots=True)
class Composition:
    calls: tuple[tuple[str, int, int], ...]
    outputs: tuple[int, ...]
    rows: int
    retained: tuple[int, ...]
    hits: int


def _fit_composition(rows, apply):
    source, target = zip(*rows)
    inputs, outputs = tuple(zip(*source)), tuple(zip(*target))
    level = [((), inputs)]
    retained = []
    for depth in range(4):
        retained.append(len(level))
        hits = [(calls, tuple(columns.index(y) for y in outputs)) for calls, columns in level
                if all(y in columns for y in outputs)]
        if hits:
            calls, routing = hits[0]
            return Composition(calls, routing, len(rows), tuple(retained), len(hits))
        if depth == 3:
            break
        children = []
        for calls, columns in level:
            indices = range(len(columns))
            for name, left, right in product(("GCF", "ExactDiv", "Mul"), indices, indices):
                column = tuple(apply(name, a, b) for a, b in zip(columns[left], columns[right]))
                if None not in column and column not in columns:
                    children.append(((*calls, (name, left, right)), (*columns, column)))
        level = children
    raise ValueError("C3e has no composition at depths 0 through 3")


@dataclass(frozen=True, slots=True)
class ListPath:
    operation: str
    live: int
    literal: int
    stop: int


@dataclass(frozen=True, slots=True)
class Predicate:
    operation: str
    sources: tuple[int, int]
    projection: int
    symbol: int


@dataclass(frozen=True, slots=True)
class Marking:
    points: tuple[int, ...]
    walks: tuple[tuple[int, int], ...]
    gains: tuple[tuple[int, int], ...]


@dataclass(frozen=True, slots=True)
class ListFit:
    path: ListPath
    predicate: Predicate | None
    marking: Marking | None
    guard: bool
    path_trials: int
    predicate_trials: int
    pure_candidates: int


def _visit(path, word, box, width):
    visited = {}
    fixed = (path.literal,)
    while word != (path.stop,):
        if word is None or word in visited:
            return None
        visited[word] = None
        args = (word, fixed) if path.live == 0 else (fixed, word)
        word = box(path.operation, *args, width)
    return tuple(visited)


def _prefix(paths):
    longest = max(paths.values(), key=len)[::-1]
    return longest if all(path[::-1] == longest[:len(path)] for path in paths.values()) else None


def _paper_cover(paths, rows, box):
    domain = _prefix(paths)
    if domain is None:
        return None
    members = set().union(*rows.values())
    if any(tuple(x for x in path[::-1] if x in members) != rows[h] for h, path in paths.items()):
        return None
    ranks = {word: 1 << i for i, word in enumerate(domain)}
    omitted = sum(bit for word, bit in ranks.items() if word not in members)
    candidates = [c3b._OrbitCandidate(None, None, True, point, bit)
                  for point, bit in ranks.items() if bit & omitted]
    for op, parameter, seed in product(("F", "I"), domain, domain):
        support = 0
        word = box(op, parameter, seed, 2)
        while (bit := ranks.get(word, 0)) & omitted and not bit & support:
            support |= bit
            word = box(op, parameter, word, 2)
        if not bit and support:
            candidates.append(c3b._OrbitCandidate(op, parameter, True, seed, support))
    return domain, len(candidates), c3b._cover(tuple(candidates), omitted)


def _compile_ranks(domain, selected, paths, path, box):
    extension = _prefix(paths)
    if extension is None or extension[:len(domain)] != domain:
        return None
    ranks = {word: i for i, word in enumerate(extension, 1)}
    single = {i: word[0] for word, i in ranks.items() if len(word) == 1
              and _visit(path, word, box, 3) == extension[:i][::-1]}
    points, walks, gains = [], [], []
    covered = 0
    for atom in selected:
        seed = ranks[atom.destination]
        gains.append((atom.support.bit_count(), (atom.support & ~covered).bit_count()))
        covered |= atom.support
        if atom.operation is None:
            points.append(seed)
            continue
        images = tuple(ranks.get(box(atom.operation, atom.parameter, word, 3)) for word in extension)
        displacements = {j - i for i, j in enumerate(images, 1) if j is not None}
        if len(displacements) != 1:
            return None
        stride, = displacements
        if stride <= 0 or stride not in single or seed not in single:
            return None
        if any(j != (i + stride if i + stride <= len(extension) else None)
               for i, j in enumerate(images, 1)):
            return None
        walks.append((single[seed], single[stride]))
    return Marking(tuple(points), tuple(walks), tuple(gains))


def fit_list(preparation: Preparation, rows: Mapping[Word, Iterable[Word]],
             deployment: Iterable[Word]) -> ListFit:
    """Fit the path, both selectors and the rank certificate on specified slices."""
    rows = {h: tuple(answer) for h, answer in rows.items()}
    deployment = tuple(deployment)
    if not rows or not deployment:
        raise ValueError("C3e requires nonempty training and deployment slices")
    notation = preparation.notation
    if any(len(h) > 2 or notation.value(h) is None for h in rows):
        raise ValueError("C3e list fitting requires canonical inputs of width at most two")
    if any(len(h) > 3 or notation.value(h) is None for h in deployment):
        raise ValueError("C3e list deployment requires canonical inputs of width at most three")
    alphabet = notation.alphabet
    box, divide, _ = _actions(preparation)
    trials = 0
    survivors = []
    for op, live, literal, stop in product(("F", "I"), range(2), alphabet, alphabet):
        path = ListPath(op, live, literal, stop)
        trials += 1
        paths = {}
        for h, answer in rows.items():
            sequence = _visit(path, h, box, 2)
            if sequence is None:
                break
            ascending = iter(reversed(sequence))
            if any(word not in ascending for word in answer):
                break
            paths[h] = sequence
        else:
            survivors.append((path, paths))
    if len(survivors) != 1:
        raise ValueError(f"C3e expected one list path, found {len(survivors)}")
    path, paths = survivors[0]

    def rr(word):
        table = preparation.rr[int(len(word) > 1)]
        a, b = (word[0], 0) if len(word) == 1 else word[:2]
        i, j = a - table.row_origin, b - table.col_origin
        if 0 <= i < len(table.rows) and 0 <= j < len(table.rows[0]):
            pair = table.rows[i][j]
            return None if pair is None else pair[0]
        return None

    def test(predicate, h, x):
        if predicate.operation == "RR":
            value = rr(x)
        else:
            args = h, x
            pair = divide(*(args[i] for i in predicate.sources))
            value = None if pair is None else pair[predicate.projection]
        target = predicate.symbol if predicate.operation == "RR" else (predicate.symbol,)
        return None if value is None else value == target

    predicates = [Predicate("RR", (1, 1), 0, label) for label in (c1.NO, c1.YES)]
    predicates.extend(Predicate("DivRem", (left, right), index, label)
                      for left, right, index, label in product(range(2), range(2), range(2), alphabet))
    members = {h: frozenset(answer) for h, answer in rows.items()}
    hits = [p for p in predicates if all(test(p, h, x) == (x in members[h])
                                        for h, sequence in paths.items() for x in sequence)]
    if len(hits) > 1:
        raise ValueError("C3e list selector is ambiguous")
    extended = {h: _visit(path, h, box, 3) for h in deployment}
    if any(sequence is None for sequence in extended.values()):
        raise ValueError("C3e list path exceeds the certified deployment box")
    if hits and any(test(hits[0], h, x) is None for h, seq in extended.items() for x in seq):
        raise ValueError("C3e list predicate is partial on the deployment slice")
    cover = _paper_cover(paths, rows, box)
    count, marking = 0, None
    if cover is not None:
        domain, count, selected = cover
        marking = _compile_ranks(domain, selected, extended, path, box)
    return ListFit(path, hits[0] if hits else None, marking, (path.stop,) in extended,
                   trials, len(predicates), count)


@dataclass(frozen=True)
class C3eDiscovery:
    preparation: Preparation
    reduction: Reduction
    reduction_trials: int
    compositions: Mapping[str, Composition]
    lists: Mapping[int, ListFit]


def discover_c3e(notation: c1.DecimalFormat = c1.DECIMAL) -> C3eDiscovery:
    """Recover the audited C3e programs by searches over solved Grade 4 rows."""
    preparation = _prepare(notation)
    _, _, apply = _actions(preparation)
    word = notation.word
    reduction, trials = _fit_reduction(
        tuple(((word(a), word(b)), word(gcd(a, b))) for a, b in _training("GCF")),
        notation.alphabet, apply,
    )

    @cache
    def compose(operation, left, right):
        if operation != "GCF":
            return apply(operation, left, right)
        if left == right == word(0):
            return None
        return _reduce(reduction, (left, right), apply)

    compositions = {}
    for skill in ("LCM", "Reduce"):
        rows = []
        for a, b in _training(skill):
            if skill == "LCM":
                answer = (lcm(a, b),)
            else:
                divisor = gcd(a, b)
                answer = a // divisor, b // divisor
            rows.append(((word(a), word(b)), tuple(map(word, answer))))
        compositions[skill] = _fit_composition(rows, compose)

    div, batch = TAGS["Div"], TAGS["Batch"]
    divisors = {word(h): tuple(word(x) for x in range(1, h + 1) if h % x == 0)
                for h in range(2, 31) if h not in (12, 25)}
    primes = {word(h): tuple(word(x) for x in range(1, h + 1) if c1._is_prime(x))
              for h in range(100) if h not in (1, 30)}
    lists = {div: fit_list(preparation, divisors, map(word, range(1, 101))),
             batch: fit_list(preparation, primes, map(word, range(101)))}
    return C3eDiscovery(preparation, reduction, trials, MappingProxyType(compositions),
                        MappingProxyType(lists))


_R = tuple(map(c2.Reg, range(c2.DATA_WORDS)))
_NULL = c2.Lit(None)


class _Code(c3a._Assembler):
    def __init__(self):
        super().__init__()
        self.tables = {}

    def table(self, name, table):
        self.tables[name] = table

    def field(self, dest, source, slot):
        self.emit(Op.FOLLOW, _R[dest], _R[source], slot)

    def next(self, dest, source):
        self.field(dest, source, c1.NEXT)

    def probe(self, name, row, col, first, second):
        index = tuple(self.tables).index(name)
        self.emit(Op.PROBE, index, _R[row], col if isinstance(col, c2.Lit) else _R[col],
                  _R[first], _R[second])

    def build(self):
        image = c2.Image(self.instructions(), tuple(self.tables.values()))
        return c2.Image.from_bytes(image.canonical_bytes)


def _compile_arithmetic(fit):
    prep = fit.preparation
    blank, one = map(c2.Lit, prep.notation.digits[:2])
    reset = c2.Lit(0)
    if fit.reduction != Reduction("R", (0, 1), 1, blank.value, 0):
        raise ValueError("the two-word fit lacks the certified decreasing remainder step")

    code = _Code()
    r = _R
    e, mark = code.emit, code.mark
    for name, table in zip(("F0", "F1", "I0", "I1", "suffix"),
                           (*prep.tables, prep.suffix), strict=True):
        code.table(name, table)

    def push(head, symbol):
        e(Op.ALLOC, r[8], symbol)
        e(Op.LINK, r[8], c1.NEXT, r[head])
        e(Op.COPY, r[head], r[8])

    def reverse_copy(register):
        e(Op.COPY, r[6], r[register])
        e(Op.CALL, r[13], "reverse")
        e(Op.COPY, r[register], r[7])

    def finish(source, dest):
        e(Op.COPY, r[6], r[source])
        e(Op.CALL, r[13], "finish")
        e(Op.COPY, r[dest], r[7])

    saved = (12, 14)

    def load(head, target, source):
        if source >= 2:
            e(Op.COPY, r[target], r[saved[source - 2]])
        elif head == "Reduce":
            code.field(target, 0, 0)
            code.field(target, target, source)
        else:
            code.field(target, 0, 1 - source if head == "ExactDiv" else source)

    e(Op.READ, r[9], r[0])
    for head, tag in _ARITHMETIC_TAGS.items():
        entry = "Add" if head == "Sub" else head
        e(Op.EQ, r[9], c2.Lit(tag), f"task/{entry}")
    e(Op.FAIL)

    # Both column directions share loading, cursor motion and output.
    mark("task/Add")
    load("Add", 1, 0)
    load("Add", 2, 1)
    reverse_copy(1)
    reverse_copy(2)
    e(Op.COPY, r[9], reset)
    code.field(3, 1, 0)  # Empty field of a canonical word initializes the head.
    e(Op.READ, r[4], r[0])
    mark("column")
    e(Op.NE, r[1], _NULL, "column/body")
    e(Op.NE, r[2], _NULL, "column/body")
    e(Op.EQ, r[9], reset, "column/done")
    mark("column/body")
    for cursor, cue in ((1, 10), (2, 11)):
        skip = f"column/skip/{cursor}"
        e(Op.COPY, r[cue], blank)
        e(Op.EQ, r[cursor], _NULL, skip)
        e(Op.READ, r[cue], r[cursor])
        code.next(cursor, cursor)
        mark(skip)
    e(Op.EQ, r[4], c2.Lit(TAGS["Sub"]), "column/inverse")
    e(Op.CALL, r[13], "F")
    e(Op.JUMP, "column/append")
    mark("column/inverse")
    e(Op.CALL, r[13], "I")
    mark("column/append")
    push(3, r[10])
    e(Op.JUMP, "column")
    mark("column/done")
    e(Op.COPY, r[7], r[3])
    e(Op.CALL, r[13], "trim")
    e(Op.STOP, r[7])

    for head in ("Mul", "DivRem", "ExactDiv", "GCF", "LCM", "Reduce"):
        mark(f"task/{head}")
        plan = fit.compositions.get(head)
        calls = ((head, 0, 1),) if plan is None else plan.calls
        for index, (operation, left, right) in enumerate(calls):
            load(head, 1, left)
            load(head, 2, right)
            e(Op.CALL, r[12 if operation == "GCF" else 15], operation)
            if index + 1 < len(calls):
                e(Op.COPY, r[saved[index]], r[1])
        if head == "DivRem":
            e(Op.ALLOC, r[3], c2.Lit(grade4.PAIR))
            e(Op.LINK, r[3], 0, r[1])
            e(Op.LINK, r[3], 1, r[2])
            e(Op.STOP, r[3])
        elif head == "GCF":
            reverse_copy(1)
            finish(1, 1)
            e(Op.STOP, r[1])
        elif head == "Reduce":
            e(Op.ALLOC, r[3], c2.Lit(grade4.FRACTION))
            for slot, source in enumerate(plan.outputs):
                field = 1 if source == len(calls) + 1 else saved[source - 2]
                e(Op.LINK, r[3], slot, r[field])
            e(Op.STOP, r[3])
        else:
            if plan is not None and plan.outputs != (len(calls) + 1,):
                raise ValueError(f"unsupported result routing for {head}")
            e(Op.STOP, r[1])

    # GCF saves the old divisor in 14 across DivRem and returns through 12.
    mark("GCF")
    e(Op.READ, r[3], r[2])
    e(Op.NE, r[3], blank, "GCF/update")
    code.next(3, 2)
    e(Op.NE, r[3], _NULL, "GCF/update")
    e(Op.RETURN, r[12])
    mark("GCF/update")
    e(Op.COPY, r[14], r[2])
    e(Op.CALL, r[15], "DivRem")
    e(Op.COPY, r[1], r[14])
    e(Op.JUMP, "GCF")

    # Trial subtraction writes to the spare chain and commits only on reset.
    mark("ExactDiv")
    mark("DivRem")
    reverse_copy(2)
    for head in (3, 4, 5):
        code.field(head, 2, 0)
    mark("division/stage")
    e(Op.READ, r[10], r[1])
    code.next(1, 1)
    push(3, r[10])
    push(4, blank)
    push(5, blank)
    mark("division/trial")
    for dest, source in ((6, 3), (7, 2), (8, 4)):
        e(Op.COPY, r[dest], r[source])
    e(Op.COPY, r[9], reset)
    mark("division/subtract")
    e(Op.READ, r[10], r[6])
    code.next(6, 6)
    e(Op.COPY, r[11], blank)
    e(Op.EQ, r[7], _NULL, "division/inverse")
    e(Op.READ, r[11], r[7])
    code.next(7, 7)
    mark("division/inverse")
    e(Op.CALL, r[13], "I")
    e(Op.RELABEL, r[8], r[10])
    code.next(8, 8)
    e(Op.NE, r[6], _NULL, "division/subtract")
    e(Op.NE, r[7], _NULL, "division/failed")
    e(Op.NE, r[9], reset, "division/failed")
    for dest, source in ((6, 3), (3, 4), (4, 6)):
        e(Op.COPY, r[dest], r[source])
    e(Op.READ, r[10], r[5])
    e(Op.COPY, r[11], one)
    e(Op.CALL, r[13], "F")
    e(Op.RELABEL, r[5], r[10])
    e(Op.JUMP, "division/trial")
    mark("division/failed")
    e(Op.NE, r[1], _NULL, "division/stage")
    finish(5, 1)
    finish(3, 2)
    e(Op.RETURN, r[15])

    # Shift by pushing a blank, then add in place along the frozen suffix path.
    mark("Mul")
    reverse_copy(1)
    code.field(3, 1, 0)
    mark("multiply/letter")
    push(3, blank)
    e(Op.READ, r[4], r[2])
    code.next(2, 2)
    mark("multiply/path")
    e(Op.EQ, r[4], blank, "multiply/next")
    code.probe("suffix", 4, reset, 4, 10)
    e(Op.COPY, r[5], r[3])
    e(Op.COPY, r[6], r[1])
    e(Op.COPY, r[9], reset)
    mark("multiply/column")
    e(Op.NE, r[5], _NULL, "multiply/present")
    e(Op.NE, r[6], _NULL, "multiply/extend")
    e(Op.EQ, r[9], reset, "multiply/path")
    mark("multiply/extend")
    e(Op.ALLOC, r[5], blank)
    e(Op.LINK, r[7], c1.NEXT, r[5])
    mark("multiply/present")
    e(Op.READ, r[10], r[5])
    e(Op.COPY, r[11], blank)
    e(Op.EQ, r[6], _NULL, "multiply/forward")
    e(Op.READ, r[11], r[6])
    code.next(6, 6)
    mark("multiply/forward")
    e(Op.CALL, r[13], "F")
    e(Op.RELABEL, r[5], r[10])
    e(Op.COPY, r[7], r[5])
    code.next(5, 5)
    e(Op.JUMP, "multiply/column")
    mark("multiply/next")
    e(Op.NE, r[2], _NULL, "multiply/letter")
    finish(3, 1)
    e(Op.RETURN, r[15])

    for operation, row, col in (("F", 10, 11), ("I", 11, 10)):
        mark(operation)
        e(Op.EQ, r[9], reset, f"{operation}/reset")
        code.probe(f"{operation}1", row, col, 10, 9)
        e(Op.RETURN, r[13])
        mark(f"{operation}/reset")
        code.probe(f"{operation}0", row, col, 10, 9)
        e(Op.RETURN, r[13])

    mark("reverse")
    code.field(7, 6, 0)
    mark("reverse/copy")
    e(Op.READ, r[10], r[6])
    push(7, r[10])
    code.next(6, 6)
    e(Op.NE, r[6], _NULL, "reverse/copy")
    e(Op.RETURN, r[13])

    mark("finish")
    code.field(7, 6, 0)
    mark("reverse/in-place")
    code.next(8, 6)
    e(Op.LINK, r[6], c1.NEXT, r[7])
    e(Op.COPY, r[7], r[6])
    e(Op.COPY, r[6], r[8])
    e(Op.NE, r[6], _NULL, "reverse/in-place")
    mark("trim")
    e(Op.READ, r[10], r[7])
    e(Op.NE, r[10], blank, "arithmetic/return")
    code.next(8, 7)
    e(Op.EQ, r[8], _NULL, "arithmetic/return")
    e(Op.COPY, r[7], r[8])
    e(Op.JUMP, "trim")
    mark("arithmetic/return")
    e(Op.RETURN, r[13])
    image = code.build()
    return image, _arithmetic_support(image, code.labels)


def _arithmetic_support(image, labels):
    callees = {labels[name]: skill for name, skill in (
        ("F", "Add"), ("I", "Sub"), ("DivRem", "DivRem"), ("GCF", "GCF"), ("Mul", "Mul"),
    )}

    def calls(start, end):
        return frozenset(callees[entry.args[1]] for entry in image.code[labels[start]:labels[end]]
                         if entry.op == Op.CALL and entry.args[1] in callees)

    # The public wrappers share a body for DivRem and ExactDiv. An ExactDiv
    # call in a composition uses the quotient contract of that same entry.
    support = {
        "Add": frozenset(), "Sub": frozenset(),
        "Mul": calls("Mul", "F"),
        "DivRem": calls("DivRem", "Mul"),
        "ExactDiv": calls("task/ExactDiv", "task/GCF"),
        "GCF": calls("GCF", "DivRem"),
    }
    for head, end in (("LCM", "task/Reduce"), ("Reduce", "GCF")):
        used = calls(f"task/{head}", end)
        support[head] = frozenset("ExactDiv" if name == "DivRem" else name for name in used)
    return support


def _list_zero_test(code, blank, nonzero):
    for register in _R[4:7]:
        code.emit(Op.NE, register, blank, nonzero)


def _list_restart(code):
    for index in range(1, 4):
        code.emit(Op.COPY, _R[index + 3], _R[index])


def _emit_marking_setup(code, marking, blank):
    r, e, label = _R, code.emit, code.mark
    e(Op.ALLOC, r[15], c2.Lit(0))  # Upper boundary
    e(Op.COPY, r[7], r[15])
    label("paper/push")
    e(Op.ALLOC, r[8], c2.Lit(0))
    e(Op.LINK, r[7], 0, r[8])
    e(Op.LINK, r[8], 1, r[7])
    e(Op.COPY, r[7], r[8])
    _list_zero_test(code, blank, "paper/more")
    e(Op.JUMP, "paper/strike")
    label("paper/more")
    e(Op.CALL, r[13], "list/countdown")
    e(Op.JUMP, "paper/push")
    label("paper/strike")
    e(Op.COPY, r[14], c2.Lit(1))
    for index, rank in enumerate(marking.points):
        done = f"paper/point/{index}"
        for step in range(rank):
            code.field(8, 7 if step == 0 else 8, 1)
            if step + 1 < rank:
                e(Op.EQ, r[8], r[15], done)
        e(Op.RELABEL, r[8], r[14])
        label(done)
    for seed, stride in marking.walks:
        e(Op.COPY, r[9], c2.Lit(stride))
        if seed != stride:
            e(Op.COPY, r[11], c2.Lit(seed))
        e(Op.CALL, r[13], "paper/shared" if seed == stride else "paper/offset")
    _list_restart(code)
    code.field(15, 15, 0)


def _emit_marking_walks(code, walks, blank):
    if not walks:
        return
    r, e, label = _R, code.emit, code.mark
    shared = any(seed == stride for seed, stride in walks)
    if any(seed != stride for seed, stride in walks):
        label("paper/offset")
        e(Op.COPY, r[8], r[7])
        e(Op.CALL, r[10], "paper/walk")
        if shared:
            e(Op.JUMP, "paper/hit")
    if shared:
        label("paper/shared")
        e(Op.COPY, r[8], r[7])
        e(Op.CALL, r[10], "paper/step")
    label("paper/hit")
    e(Op.CALL, r[10], "paper/step")
    e(Op.RELABEL, r[8], r[14])
    e(Op.JUMP, "paper/hit")
    label("paper/step")
    e(Op.COPY, r[11], r[9])
    label("paper/walk")
    code.field(8, 8, 1)
    e(Op.EQ, r[8], r[15], "paper/end")
    code.probe("countdown", 11, c2.Lit(0), 11, 12)
    e(Op.NE, r[11], blank, "paper/walk")
    e(Op.RETURN, r[10])
    label("paper/end")
    e(Op.RETURN, r[13])


def _emit_residual_test(code, predicate, blank):
    # 7–9 are the last committed remainder, 10–12 the trial and 13 its borrow.
    r, e, label = _R, code.emit, code.mark
    left, right = (1 + 3 * slot for slot in predicate.sources)
    for offset in range(3):
        e(Op.COPY, r[7 + offset], r[left + offset])
    label("residual/trial")
    code.probe("I0", right, 7, 10, 13)
    for offset in (1, 2):
        reset, join = f"residual/reset/{offset}", f"residual/join/{offset}"
        e(Op.EQ, r[13], c2.Lit(0), reset)
        code.probe("I1", right + offset, 7 + offset, 10 + offset, 13)
        e(Op.JUMP, join)
        label(reset)
        code.probe("I0", right + offset, 7 + offset, 10 + offset, 13)
        label(join)
    e(Op.NE, r[13], c2.Lit(0), "residual/match")
    for register in range(7, 10):
        e(Op.COPY, r[register], r[register + 3])
    e(Op.JUMP, "residual/trial")
    label("residual/match")
    for register, symbol in zip(r[7:10], (c2.Lit(predicate.symbol), blank, blank), strict=True):
        e(Op.NE, register, symbol, "list/next")


def _emit_rr_test(code, symbol, blank):
    r, e, label = _R, code.emit, code.mark
    e(Op.NE, r[6], blank, "rr/long")
    e(Op.NE, r[5], blank, "rr/pair")
    code.probe("RR1", 4, c2.Lit(0), 7, 8)
    e(Op.JUMP, "rr/match")
    label("rr/long")
    code.probe("RR2", 6, 5, 7, 8)
    e(Op.JUMP, "rr/match")
    label("rr/pair")
    code.probe("RR2", 5, 4, 7, 8)
    label("rr/match")
    e(Op.NE, r[7], c2.Lit(symbol), "list/next")


def compile_list(preparation: Preparation, tag: int, fit: ListFit, *, mark: bool = False) -> c2.Image:
    """Lower a certified countdown with its chosen selector to a standalone C2 image."""
    path, predicate = fit.path, fit.predicate
    zero = preparation.notation.digits[0]
    if tag not in (TAGS["Div"], TAGS["Batch"]):
        raise ValueError("unsupported C3e list tag")
    if (path.operation, path.live, path.stop) != ("I", 1, zero):
        raise ValueError("C3e list lowering requires the certified inverse countdown")
    inverse_reset, inverse_borrow = preparation.tables[2:]
    countdown = inverse_reset.rows[path.literal]
    if (countdown != inverse_borrow.rows[zero]
            or inverse_reset.rows[zero] != tuple((digit, 0) for digit in range(10))):
        raise ValueError("countdown probe does not implement certified borrow propagation")
    code = _Code()
    code.table("countdown", c2.Table(0, 0, tuple((pair,) for pair in countdown)))
    marking = fit.marking if mark else None
    if mark:
        if marking is None:
            raise ValueError("C3e marking requires a certified positional cover")
    elif predicate is not None and predicate.operation == "DivRem" and predicate.projection == 1:
        code.table("I0", inverse_reset)
        code.table("I1", inverse_borrow)
    elif predicate is not None and predicate.operation == "RR":
        unary, binary = preparation.rr
        code.table("RR1", unary)
        code.table("RR2", binary)
    else:
        raise ValueError("unsupported C3e list selection predicate")

    r, e, label = _R, code.emit, code.mark
    blank = c2.Lit(zero)
    e(Op.READ, r[7], r[0])
    e(Op.EQ, r[7], c2.Lit(tag), "list/load")
    e(Op.FAIL)
    label("list/load")
    code.field(7, 0, 0)
    for register in r[1:4]:
        e(Op.COPY, register, blank)
    label("list/digit")
    e(Op.COPY, r[3], r[2])
    e(Op.COPY, r[2], r[1])
    e(Op.READ, r[1], r[7])
    code.next(7, 7)
    e(Op.NE, r[7], _NULL, "list/digit")
    e(Op.ALLOC, r[0], c2.Lit(grade4.NIL))
    _list_restart(code)
    if marking is not None:
        _emit_marking_setup(code, marking, blank)
    if fit.guard:
        _list_zero_test(code, blank, "list/test")
        e(Op.STOP, r[0])
    label("list/test")
    if marking is not None:
        e(Op.READ, r[8], r[15])
        code.field(15, 15, 0)
        e(Op.EQ, r[8], c2.Lit(1), "list/next")
    elif predicate.operation == "DivRem":
        _emit_residual_test(code, predicate, blank)
    else:
        _emit_rr_test(code, predicate.symbol, blank)

    # Allocate the surviving word from its low end, then prepend one CONS.
    e(Op.ALLOC, r[7], r[4])
    e(Op.NE, r[6], blank, "list/three")
    e(Op.EQ, r[5], blank, "list/cons")
    label("list/three")
    e(Op.ALLOC, r[8], r[5])
    e(Op.LINK, r[8], c1.NEXT, r[7])
    e(Op.COPY, r[7], r[8])
    e(Op.EQ, r[6], blank, "list/cons")
    e(Op.ALLOC, r[8], r[6])
    e(Op.LINK, r[8], c1.NEXT, r[7])
    e(Op.COPY, r[7], r[8])
    label("list/cons")
    e(Op.ALLOC, r[8], c2.Lit(grade4.CONS))
    e(Op.LINK, r[8], 0, r[7])
    e(Op.LINK, r[8], 1, r[0])
    e(Op.COPY, r[0], r[8])
    label("list/next")
    e(Op.CALL, r[13], "list/countdown")
    _list_zero_test(code, blank, "list/test")
    e(Op.STOP, r[0])
    label("list/countdown")
    for register in range(4, 7):
        code.probe("countdown", register, c2.Lit(0), register, 12)
        if register < 6:
            e(Op.EQ, r[12], c2.Lit(0), "list/return")
    label("list/return")
    e(Op.RETURN, r[13])
    if marking is not None:
        _emit_marking_walks(code, marking.walks, blank)
    return code.build()


@dataclass(frozen=True)
class CompiledC3e:
    arithmetic: c2.Image
    div: c2.Image
    filter: c2.Image
    mark: c2.Image
    support: Mapping[str, frozenset[str]]


def compile_c3e(fit: C3eDiscovery) -> CompiledC3e:
    """Lower the eight arithmetic entry points and three standalone list images."""
    div, batch = TAGS["Div"], TAGS["Batch"]
    arithmetic, support = _compile_arithmetic(fit)
    preparation = fit.preparation
    divisor_fit = fit.lists[div]
    if divisor_fit.predicate != Predicate("DivRem", (0, 1), 1, preparation.notation.digits[0]):
        raise ValueError("the Div selector lacks the certified inverse-column fit")
    return CompiledC3e(arithmetic, compile_list(preparation, div, divisor_fit),
                       compile_list(preparation, batch, fit.lists[batch]),
                       compile_list(preparation, batch, fit.lists[batch], mark=True),
                       MappingProxyType({
                           **support, "Div": frozenset({"Sub"}), "Batch": frozenset(),
                       }))


@dataclass(frozen=True)
class LinkedC3e:
    image: c2.Image
    support: Mapping[str, frozenset[str]]
    skill_bits: Mapping[str, int]


def link_c3e(compiled: CompiledC3e, *, marking: bool) -> LinkedC3e:
    """Share identical descriptor tables and link one list variant with arithmetic."""
    batch = compiled.mark if marking else compiled.filter
    components = compiled.arithmetic, compiled.div, batch
    r = _R
    div_entry = 4 + len(compiled.arithmetic.code)
    batch_entry = div_entry + 1 + len(compiled.div.code)
    code = [
        c2.ins(Op.READ, r[1], r[0]),
        c2.ins(Op.EQ, r[1], c2.Lit(TAGS["Batch"]), batch_entry),
        c2.ins(Op.EQ, r[1], c2.Lit(TAGS["Div"]), div_entry),
    ]
    tables = {}
    for component in components:
        code.append(c2.ins(Op.COPY, r[1], r[2]))  # R2 is initially null on every entry.
        base = len(code)
        indexes = tuple(tables.setdefault(table, len(tables)) for table in component.tables)
        for entry in component.code:
            op, args = entry.op, entry.args
            if op == Op.PROBE:
                args = (indexes[args[0]], *args[1:])
            elif op in (Op.CALL, Op.EQ, Op.NE, Op.JUMP):
                args = (*args[:-1], args[-1] + base)
            code.append(c2.ins(op, *args))

    image = c2.Image(tuple(code), tuple(tables))
    image = c2.Image.from_bytes(image.canonical_bytes)
    dispatch_bits = 32 * (len(code) - sum(len(part.code) for part in components))
    skill_bits = {head: compiled.arithmetic.bits + dispatch_bits for head in _ARITHMETIC_TAGS}
    skill_bits.update(Div=compiled.div.bits + dispatch_bits, Batch=batch.bits + dispatch_bits)
    return LinkedC3e(image, compiled.support, MappingProxyType(skill_bits))


@dataclass(frozen=True)
class C3eProfile:
    linked: LinkedC3e
    ticks: Mapping[str, int]
    paper: int
    clock: int


def profile_c3e(linked: LinkedC3e, notation: c1.DecimalFormat = c1.DECIMAL) -> C3eProfile:
    """Measure linked costs on the common workload, checking the C1 answers."""
    caps = c2.SkillLimits()
    if max(linked.skill_bits.values()) > caps.bits:
        raise ValueError("C3e component exceeds the per-skill storage limit")
    machine = c2.Machine(linked.image, c2.Limits(ticks=caps.ticks), skill_limits=None)
    totals = {}
    paper = clock = 0
    for head, cases in c3e_workload().items():
        ticks = 0
        for args in cases:
            prompt = c3e_prompt(TAGS[head], *args, notation=notation)
            replay = machine.run(prompt, submission=True)
            if replay.reason is not None or not c3e_accepts(prompt, replay.submission, notation):
                raise ValueError(f"C3e {head}{args} failed: {replay.reason or 'rejected'}")
            ticks += replay.ticks
            paper = max(paper, replay.paper)
            clock = max(clock, replay.ticks)
        totals[head] = ticks
    return C3eProfile(linked, MappingProxyType(totals), paper, clock)


def c3e_catalogue(profiles: Mapping[str, C3eProfile], *, limits: c2.Limits = c2.Limits(),
                  skill_limits: c2.SkillLimits = c2.SkillLimits()) -> c5.Catalogue:
    """Bind rehearsal and deployment schedules to one feasible linked atom."""
    if not profiles:
        raise ValueError("C3e requires at least one linked profile")
    terminals = tuple(f"task/{head}" for head in TAGS)
    rehearsals, deployments = [], []
    for name, profile in profiles.items():
        if (min(limits.attention, skill_limits.attention) < c2.ATTENTION
                or profile.paper > min(limits.paper, skill_limits.paper)
                or profile.clock > min(limits.ticks, skill_limits.ticks)
                or max(profile.linked.skill_bits.values()) > skill_limits.bits):
            continue
        for head, terminal in zip(TAGS, terminals, strict=True):
            price = profile.ticks[head]
            support = profile.linked.support[head]
            rehearsals.append(c5.Schedule(head, support, (name,), price, name))
            deployments.append(c5.Schedule(terminal, (head,), (name,), price, name))
    return c5.Catalogue(
        tuple(TAGS), terminals, {name: p.linked.image.bits for name, p in profiles.items()},
        tuple(rehearsals), tuple(deployments), limits.bits,
        incompatible=tuple(combinations(profiles, 2)),
    )
