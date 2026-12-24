"""C3d stopping-time discovery and linked C2 division controllers."""

from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
from itertools import product
from types import MappingProxyType

from mastery_dag.c123 import c1, c2, c3a, c3b, c5
from . import c3c, grade4_c1 as grade4
from mastery_dag.c123.c2 import Op

Word = c1.Word
_Words = tuple[Word, Word]
_Row = tuple[Word, Word, Word, Word]
_DIVISION_FAMILIES = {
    family.tag: family for family in (
        grade4.BY_NAME["divide_remainder"], grade4.BY_NAME["exact_divide"],
        grade4.BY_NAME["multiplicative_comparison"], grade4.BY_NAME["improper_to_mixed"],
    )
}
_FAMILIES = {
    **_DIVISION_FAMILIES,
    grade4.ADD_TAG: grade4.BY_NAME["add"],
    grade4.SUBTRACT_TAG: grade4.BY_NAME["subtract"],
}
_EXACT_TAGS = (grade4.EXACT_DIVIDE, grade4.MULTIPLICATIVE_COMPARISON)

DIVISION_REQUESTS = MappingProxyType({
    grade4.DIVIDE_REMAINDER: ((14, 3), (105, 8), (99, 9), (372, 6), (750, 15), (999, 7), (999, 1)),
    grade4.EXACT_DIVIDE: ((12, 3), (96, 4), (372, 6)),
    grade4.MULTIPLICATIVE_COMPARISON: ((12, 3), (96, 4), (372, 6)),
    grade4.IMPROPER_TO_MIXED: ((7, 5), (29, 4), (105, 8)),
})


def division_benchmarks() -> dict[int, tuple[tuple[int, int], ...]]:
    """Read every Grade 4 seed and held prompt in logical dividend, divisor order."""
    benchmarks = {}
    for tag, family in _DIVISION_FAMILIES.items():
        prompts = family.seed + family.held
        if tag in _EXACT_TAGS:
            benchmarks[tag] = tuple((n, d) for d, n in prompts)
        elif tag == grade4.IMPROPER_TO_MIXED:
            benchmarks[tag] = tuple(fraction.fields for (fraction,) in prompts)
        else:
            benchmarks[tag] = prompts
    return benchmarks


def _givens(tag, n, d):
    if tag in _EXACT_TAGS:
        return d, n
    if tag == grade4.IMPROPER_TO_MIXED:
        return (grade4.Form(grade4.FRACTION, (n, d)),)
    return n, d


def _check_notation(notation):
    if notation.alphabet != c1.DECIMAL.alphabet:
        raise ValueError("C3d requires a permutation of the Grade 4 digit labels")


def division_prompt(tag: int, n: int, d: int, notation: c1.DecimalFormat = c1.DECIMAL) -> c1.Incidence:
    """Render public givens in the tag's printed order, including off-promise inputs."""
    _check_notation(notation)
    if tag not in _FAMILIES:
        raise ValueError(f"unsupported C3d tag {tag}")
    left, right = notation.word(n), notation.word(d)
    return grade4.render(grade4.Form(tag, _givens(tag, left, right)))


def division_accepts(raw: c1.Incidence, answer: c1.Incidence | None,
                     notation: c1.DecimalFormat = c1.DECIMAL) -> bool:
    """Grade the public incidence through the existing Grade 4 relations."""
    _check_notation(notation)
    family = _FAMILIES.get(raw.labels[raw.entries[0]])
    if family is None or answer is None:
        return False
    if notation.digits != c1.DECIMAL.digits:
        decode = dict(zip(notation.digits, c1.DECIMAL.digits))

        def relabel(graph):
            return c1.Incidence(tuple(decode.get(label, label) for label in graph.labels),
                                graph.links, graph.entries, graph.vocabulary)

        raw, answer = relabel(raw), relabel(answer)
    return family.accepts(raw, answer)


@dataclass(frozen=True)
class DivisionAction:
    operation: str
    live: int
    literal: int | None  # None denotes the parameter word.


@dataclass(frozen=True)
class PairFit:
    driver: int
    remainder: int       # Index of the stopping word in printed answer order.
    first: DivisionAction
    second: DivisionAction
    seed: int


@dataclass(frozen=True)
class DivisionInsertion:
    side: int            # -1 prepends, 0 keeps the word, 1 appends.
    literal: int | None  # None denotes the arriving letter.


@dataclass(frozen=True)
class PrefixFit:
    pair: PairFit
    reverse: bool
    first: DivisionInsertion
    second: DivisionInsertion


@dataclass(frozen=True)
class DivisionRoute:
    paths: tuple[tuple[int, ...], ...]
    arguments: tuple[int, ...]
    outputs: tuple[int, ...]
    answer_tag: int | None
    rows: int
    supported: int
    direct_trials: int
    joined_trials: int


@dataclass(frozen=True)
class DivisionSearchStats:
    first_trials: int
    cyclic: int
    first_matches: int
    second_trials: int
    second_checks: int
    fold_trials: int
    fold_checks: int


@dataclass(frozen=True)
class DivisionDiscovery:
    notation: c1.DecimalFormat
    codec: c3a.Codec
    tables: tuple[c2.Table, ...]
    pairs: tuple[PairFit, ...]
    folds: tuple[PrefixFit, ...]
    routes: Mapping[int, DivisionRoute]
    stats: DivisionSearchStats
    training: tuple[tuple[int, int], ...]
    width: int

    def run_fold(self, fold: PrefixFit, givens: _Words) -> _Words | None:
        """Evaluate a fitted fold offline with a box large enough for the givens."""
        if fold not in self.folds or len(givens) != 2 or any(
            self.notation.value(word) is None for word in givens
        ):
            raise ValueError("fold evaluation requires a discovered fit and two canonical words")
        width = max(self.width, *map(len, givens))
        return _boxed_fold(self.codec, self.tables, width)[2](fold, givens)


def _certify_division_tables(notation, codec, tables):
    """Check the reset/overflow equations on all frozen forward and inverse cells."""
    _check_notation(notation)
    if codec != c3a.Codec(True, notation.digits[0]) or len(tables) != 4:
        raise ValueError("C3d requires two states per direction and a reverse blank codec")
    values = dict(zip(notation.digits, range(10)))
    for index, table in enumerate(tables):
        if (table.row_origin or table.col_origin or len(table.rows) != 10
                or len(table.rows[0]) != 10):
            raise ValueError("C3d requires dense 10-by-10 column actions")
        inverse, state = divmod(index, 2)
        for a, b in product(notation.alphabet, repeat=2):
            pair = table.rows[a][b]
            if pair is None or pair[0] not in values or pair[1] not in (0, 1):
                raise ValueError("C3d requires a symbol and state in every cell")
            emission, successor = pair
            left, right, output = values[a], values[b], values[emission]
            if inverse:
                valid = right - left - state == output - 10 * successor
            else:
                valid = left + right + state == output + 10 * successor
            if not valid:
                raise ValueError("C3d local extension equation failed")


def _boxed_fold(codec, tables, width):
    """Use the prepared table exits as partial steps in a fixed training box."""
    blank = codec.blank
    by_operation = {"F": tables[:2], "I": tables[2:]}

    def normalize(word):
        start = 0
        while start + 1 < len(word) and word[start] == blank:
            start += 1
        return word[start:]

    @cache
    def apply(action, word, parameter):
        fixed = parameter if action.literal is None else (action.literal,)
        first, second = (word, fixed) if action.live == 0 else (fixed, word)
        descriptors = by_operation[action.operation]
        state = 0
        result = []
        for a, b in zip(codec.encode(first, width), codec.encode(second, width)):
            digit, state = descriptors[state].rows[a][b]
            result.append(digit)
        return codec.decode(tuple(result)) if state == 0 else None

    @cache
    def orbit(action, word, parameter):
        seen = set()
        while word not in seen:
            seen.add(word)
            emitted = apply(action, word, parameter)
            if emitted is None:
                return word, len(seen) - 1
            word = emitted
        return None

    def advance(action, word, parameter, steps):
        for _ in range(steps):
            word = apply(action, word, parameter)
            if word is None:
                return None
        return word

    def insert(word, insertion, arriving):
        if insertion.side == 0:
            return word
        symbol = (arriving if insertion.literal is None else insertion.literal,)
        return normalize(symbol + word if insertion.side < 0 else word + symbol)

    def evaluate(fold, givens):
        pair = fold.pair
        driver, parameter = givens[pair.driver], givens[1 - pair.driver]
        first = ()
        second = (pair.seed,)
        for arriving in reversed(driver) if fold.reverse else driver:
            if first:
                first = insert(first, fold.first, arriving)
                second = insert(second, fold.second, arriving)
            else:
                first = (arriving,)
            if max(len(first), len(second)) > width:
                return None
            stop = orbit(pair.first, first, parameter)
            if stop is None:
                return None
            first, steps = stop
            second = advance(pair.second, second, parameter, steps)
            if second is None:
                return None
        return (first, second) if pair.remainder == 0 else (second, first)

    return orbit, advance, evaluate


def _fit_pairs(codec, tables, alphabet, rows: tuple[_Row, ...], width):
    orbit, advance, evaluate = _boxed_fold(codec, tables, width)
    actions = tuple(DivisionAction(*parts)
                    for parts in product(("F", "I"), (0, 1), (None, *alphabet)))
    guards = []
    cyclic = 0
    for driver, first in product((0, 1), actions):
        observed = tuple(orbit(first, row[driver], row[1 - driver]) for row in rows)
        if None in observed:
            cyclic += 1
            continue
        for output in (0, 1):
            if all(word == row[2 + output] for (word, _), row in zip(observed, rows)):
                guards.append((driver, output, first, observed))

    pairs = []
    second_checks = 0
    for (driver, output, first, observed), second, seed in product(guards, actions, alphabet):
        for (_, steps), row in zip(observed, rows):
            second_checks += 1
            if advance(second, (seed,), row[1 - driver], steps) != row[3 - output]:
                break
        else:
            pairs.append(PairFit(driver, output, first, second, seed))

    order = sorted(rows, key=lambda row: -max(map(len, row[:2])))
    insertions = (DivisionInsertion(0, None), *(DivisionInsertion(side, symbol)
                  for side, symbol in product((-1, 1), (None, *alphabet))))
    folds = []
    fold_checks = 0
    for parts in product(pairs, (False, True), insertions, insertions):
        fold = PrefixFit(*parts)
        for row in order:
            fold_checks += 1
            if evaluate(fold, row[:2]) != row[2:]:
                break
        else:
            folds.append(fold)
    stats = DivisionSearchStats(
        2 * len(actions), cyclic, len(guards), len(guards) * len(actions) * len(alphabet),
        second_checks, len(pairs) * 2 * len(insertions) ** 2, fold_checks,
    )
    return tuple(pairs), tuple(folds), stats


def _training_pairs():
    reserved = set().union(*division_benchmarks().values(), *DIVISION_REQUESTS.values())
    return tuple(
        (n, d) for n, d in product(range(31), range(1, 10))
        if all((int(str(n)[:i]), d) not in reserved for i in range(1, len(str(n)) + 1))
    )


def _target_rows(tag, training, notation):
    """Produce each target relation from its own semantic promise and output."""
    word = notation.word
    for n, d in training:
        arguments = _givens(tag, n, d)
        if not _DIVISION_FAMILIES[tag]._valid(arguments):
            continue
        quotient, remainder = divmod(n, d)
        if tag == grade4.IMPROPER_TO_MIXED:
            answer = grade4.Form(grade4.MIXED, (word(quotient), word(remainder), word(d)))
        else:
            answer = word(quotient)
        yield _givens(tag, word(n), word(d)), (answer,)


def _fit_route(rows, relation):
    paths, skeleton, examples = c3c._structured_rows(rows)
    targets = tuple(next(iter(answers)) for _, answers in examples)
    givens = tuple(words for words, _ in examples)
    arity = len(targets[0])
    hits = []
    supported = direct = joined = 0
    for sources in ((), *product(range(len(paths)), repeat=2)):
        candidates = givens
        if sources:
            keys = tuple(tuple(words[i] for i in sources) for words in givens)
            if any(key not in relation for key in keys):
                continue
            supported += 1
            candidates = tuple(words + relation[key] for words, key in zip(givens, keys))
        for outputs in product(range(len(candidates[0])), repeat=arity):
            if sources:
                joined += 1
            else:
                direct += 1
            if all(tuple(words[i] for i in outputs) == target
                   for words, target in zip(candidates, targets)):
                hits.append((sources, outputs))
    if len(hits) != 1 or not hits[0][0]:
        raise ValueError(f"C3d routing did not find one supported call plan: {hits}")
    args, outputs = hits[0]
    tag = skeleton[0] if isinstance(skeleton, tuple) else None
    return DivisionRoute(paths, args, outputs, tag, len(examples), supported, direct, joined)


def discover_division(notation: c1.DecimalFormat = c1.DECIMAL) -> DivisionDiscovery:
    """Refit C3a, discover the synchronized pair and fold, then join the target routes."""
    _check_notation(notation)
    layout = c3b.prepare_add(notation)
    codec = layout.codec
    if layout.vectors[1] != layout.vectors[2]:
        raise ValueError("the inverse C3a ports did not project to the same ordered cues")
    tables = tuple(layout.image.tables[i] for vector in layout.vectors[:2] for i in vector)
    _certify_division_tables(notation, codec, tables)

    training = _training_pairs()
    word = notation.word
    rows = tuple(tuple(map(word, (n, d, *divmod(n, d)))) for n, d in training)
    width = max(len(value) for row in rows for value in row[:2])
    pairs, folds, stats = _fit_pairs(codec, tables, notation.alphabet, rows, width)
    if not pairs or not folds:
        raise ValueError("C3d discovery did not fit both regimes")
    relation = {row[:2]: row[2:] for row in rows}
    routes = {
        grade4.DIVIDE_REMAINDER: DivisionRoute(
            ((0,), (1,)), (0, 1), (2, 3), grade4.PAIR, len(rows), 0, 0, 0,
        ),
        **{tag: _fit_route(_target_rows(tag, training, notation), relation)
           for tag in (*_EXACT_TAGS, grade4.IMPROPER_TO_MIXED)},
    }
    return DivisionDiscovery(notation, codec, tables, pairs, folds, MappingProxyType(routes),
                             stats, training, width)


@dataclass(frozen=True)
class LinkedC3d:
    """Canonical C2 image and direct skill calls in its linked code."""

    image: c2.Image
    tags: Mapping[str, int]
    routines: Mapping[int, str]
    support: Mapping[str, frozenset[str]]


(_ROOT, _DRIVER, _PARAMETER, _REMAINDER, _SPARE, _QUOTIENT, _CURSOR, _PARAM_CURSOR,
 _SCRATCH, _STATE, _RESULT, _CUE, _IDLE, _INNER, _TAG, _OUTER) = map(c2.Reg, range(16))
_NULL = c2.Lit(None)
_RESET = c2.Lit(0)
_ANSWER_SLOTS = (0, 1, 3)
_ADD, _SUB = c1.ADD_MODES[0].tag, c1.ADD_MODES[2].tag
_SKILL_TAGS = {
    "Add": _ADD,
    "Sub": _SUB,
    "DivRem": grade4.DIVIDE_REMAINDER,
    "ExactDiv": grade4.EXACT_DIVIDE,
    "ImproperToMixed": grade4.IMPROPER_TO_MIXED,
}
_LINKED_DIVISION_TAGS = (
    grade4.DIVIDE_REMAINDER,
    grade4.EXACT_DIVIDE,
    grade4.MULTIPLICATIVE_COMPARISON,
    grade4.IMPROPER_TO_MIXED,
)


class _DivisionCode(c3a._Assembler):
    def push(self, head, symbol):
        self.emit(Op.ALLOC, _SCRATCH, symbol)
        self.emit(Op.LINK, _SCRATCH, c1.NEXT, head)
        self.emit(Op.COPY, head, _SCRATCH)

    def reverse_input(self, source, target, label):
        e = self.emit
        self.mark(label)
        e(Op.EQ, source, _NULL, f"{label}/done")
        e(Op.READ, _RESULT, source)
        self.push(target, _RESULT)
        e(Op.FOLLOW, source, source, c1.NEXT)
        e(Op.JUMP, label)
        self.mark(f"{label}/done")

    def trim(self, head, successor, blank, scope):
        e = self.emit
        self.mark(f"{scope}/trim")
        e(Op.READ, _RESULT, head)
        e(Op.NE, _RESULT, blank, f"{scope}/trimmed")
        e(Op.FOLLOW, successor, head, c1.NEXT)
        e(Op.EQ, successor, _NULL, f"{scope}/trimmed")
        e(Op.COPY, head, successor)
        e(Op.JUMP, f"{scope}/trim")
        self.mark(f"{scope}/trimmed")


def _emit_arithmetic(code, blank):
    e = code.emit
    for tag, first, second in ((_ADD, 0, 1), (_SUB, 1, 0)):
        code.mark(f"task/{tag}")
        c3c._path(code, _DRIVER, (first,))
        c3c._path(code, _CURSOR, (second,))
        if tag == _ADD:
            e(Op.JUMP, "arithmetic")
    code.mark("arithmetic")
    code.reverse_input(_DRIVER, _PARAMETER, "reverse/add-first")
    code.reverse_input(_CURSOR, _REMAINDER, "reverse/add-second")
    e(Op.COPY, _STATE, _RESET)
    code.mark("column")
    e(Op.NE, _PARAMETER, _NULL, "arithmetic/body")
    e(Op.NE, _REMAINDER, _NULL, "arithmetic/body")
    e(Op.EQ, _STATE, _RESET, "arithmetic/trim")
    e(Op.NE, _TAG, c2.Lit(_ADD), "fail")
    code.mark("arithmetic/body")
    for cursor, cue in ((_PARAMETER, _RESULT), (_REMAINDER, _CUE)):
        skip = f"column/skip/{cursor.index}"
        e(Op.COPY, cue, blank)
        e(Op.EQ, cursor, _NULL, skip)
        e(Op.READ, cue, cursor)
        e(Op.FOLLOW, cursor, cursor, c1.NEXT)
        code.mark(skip)
    e(Op.EQ, _TAG, c2.Lit(_ADD), "add/column")
    e(Op.CALL, _INNER, "I")
    e(Op.JUMP, "column/emit")
    code.mark("add/column")
    e(Op.CALL, _INNER, "F")
    code.mark("column/emit")
    code.push(_QUOTIENT, _RESULT)
    e(Op.JUMP, "column")
    code.trim(_QUOTIENT, _CURSOR, blank, "arithmetic")
    e(Op.STOP, _QUOTIENT)


def _check_routes(routes):
    straight = ((0,), (1,))
    fraction = ((0, 0), (0, 1))
    shapes = {
        grade4.DIVIDE_REMAINDER: (straight, grade4.PAIR, 2),
        grade4.EXACT_DIVIDE: (straight, None, 1),
        grade4.MULTIPLICATIVE_COMPARISON: (straight, None, 1),
        grade4.IMPROPER_TO_MIXED: (fraction, grade4.MIXED, 3),
    }
    if routes.keys() != shapes.keys():
        raise ValueError("C3d requires a route for each public division tag")
    for tag, (paths, answer_tag, arity) in shapes.items():
        route = routes[tag]
        if (route.paths != paths or route.answer_tag != answer_tag
                or len(route.arguments) != len(paths) or set(route.arguments) != {0, 1}
                or len(route.outputs) != arity or len(set(route.outputs)) != arity
                or any(source not in range(len(paths) + 2) for source in route.outputs)):
            raise ValueError(f"unsupported C3d route shape for tag {tag}")


def _emit_routes(code, routes, pair):
    e = code.emit
    entries = {}
    for tag in _LINKED_DIVISION_TAGS:
        route = routes[tag]
        paths = route.paths
        key = (paths, route.arguments, route.outputs, route.answer_tag)
        if key in entries:
            code.labels[f"task/{tag}"] = entries[key]
            continue
        entries[key] = code.mark(f"task/{tag}")
        c3c._path(code, _DRIVER, paths[route.arguments[pair.driver]])
        c3c._path(code, _CURSOR, paths[route.arguments[1 - pair.driver]])
        e(Op.CALL, _OUTER, "core")
        results = (_REMAINDER, _QUOTIENT) if pair.remainder == 0 else (_QUOTIENT, _REMAINDER)
        if route.answer_tag is not None:
            e(Op.ALLOC, _SPARE, c2.Lit(route.answer_tag))
        for index, source in enumerate(route.outputs):
            if source < len(paths):
                c3c._path(code, _CURSOR, paths[source])
                e(Op.CALL, _INNER, "copy")
                field = _PARAM_CURSOR
            else:
                field = results[source - len(paths)]
            if route.answer_tag is None:
                e(Op.STOP, field)
            else:
                e(Op.LINK, _SPARE, _ANSWER_SLOTS[index], field)
        if route.answer_tag is not None:
            e(Op.STOP, _SPARE)


def _emit_core(code, blank, pair, fold):
    e = code.emit
    advance_live, advance_fixed = (_RESULT, _CUE) if pair.second.live == 0 else (_CUE, _RESULT)
    code.mark("core")
    code.reverse_input(_CURSOR, _PARAMETER, "reverse/parameter")
    code.push(_QUOTIENT, c2.Lit(pair.seed))
    code.mark("stage")
    e(Op.READ, _RESULT, _DRIVER)
    e(Op.FOLLOW, _DRIVER, _DRIVER, c1.NEXT)
    if fold is not None:
        e(Op.EQ, _REMAINDER, _NULL, "stage/first")
        code.push(_QUOTIENT, c2.Lit(fold.second.literal))
        code.mark("stage/first")
    code.push(_REMAINDER, _RESULT)
    code.push(_SPARE, blank)
    if fold is None:
        e(Op.NE, _DRIVER, _NULL, "stage")

    # A failed subtraction leaves the live remainder intact.
    code.mark("attempt")
    e(Op.COPY, _CURSOR, _REMAINDER)
    e(Op.COPY, _PARAM_CURSOR, _PARAMETER)
    e(Op.COPY, _SCRATCH, _SPARE)
    e(Op.COPY, _STATE, _RESET)
    code.mark("step")
    e(Op.EQ, _CURSOR, _NULL, "step/end")
    e(Op.READ, _CUE, _CURSOR)
    e(Op.COPY, _RESULT, blank)
    e(Op.EQ, _PARAM_CURSOR, _NULL, "step/invoke")
    e(Op.READ, _RESULT, _PARAM_CURSOR)
    e(Op.FOLLOW, _PARAM_CURSOR, _PARAM_CURSOR, c1.NEXT)
    code.mark("step/invoke")
    e(Op.CALL, _INNER, pair.first.operation)
    e(Op.RELABEL, _SCRATCH, _RESULT)
    e(Op.FOLLOW, _CURSOR, _CURSOR, c1.NEXT)
    e(Op.FOLLOW, _SCRATCH, _SCRATCH, c1.NEXT)
    e(Op.JUMP, "step")
    code.mark("step/end")
    e(Op.NE, _PARAM_CURSOR, _NULL, "core/exit")
    e(Op.NE, _STATE, _RESET, "core/exit")
    e(Op.COPY, _CURSOR, _REMAINDER)
    e(Op.COPY, _REMAINDER, _SPARE)
    e(Op.COPY, _SPARE, _CURSOR)

    # Advance Q once per committed step, extending the word on carry if needed.
    e(Op.COPY, _CURSOR, _QUOTIENT)
    e(Op.COPY, advance_fixed, c2.Lit(pair.second.literal))
    code.mark("advance")
    e(Op.READ, advance_live, _CURSOR)
    e(Op.CALL, _INNER, pair.second.operation)
    e(Op.RELABEL, _CURSOR, _RESULT)
    e(Op.EQ, _STATE, _RESET, "attempt")
    e(Op.COPY, advance_fixed, blank)
    e(Op.COPY, _PARAM_CURSOR, _CURSOR)
    e(Op.FOLLOW, _CURSOR, _CURSOR, c1.NEXT)
    e(Op.NE, _CURSOR, _NULL, "advance")
    e(Op.ALLOC, _CURSOR, blank)
    e(Op.LINK, _PARAM_CURSOR, c1.NEXT, _CURSOR)
    e(Op.JUMP, "advance")

    code.mark("core/exit")
    if fold is not None:
        e(Op.NE, _DRIVER, _NULL, "stage")
    for head in (_REMAINDER, _QUOTIENT):
        e(Op.COPY, _CURSOR, head)
        e(Op.CALL, _INNER, "finish")
        e(Op.COPY, head, _PARAM_CURSOR)
    e(Op.RETURN, _OUTER)


def _emit_helpers(code, blank):
    e = code.emit
    code.mark("finish")
    e(Op.COPY, _PARAM_CURSOR, _IDLE)
    code.mark("finish/reverse")
    e(Op.FOLLOW, _SCRATCH, _CURSOR, c1.NEXT)
    e(Op.LINK, _CURSOR, c1.NEXT, _PARAM_CURSOR)
    e(Op.COPY, _PARAM_CURSOR, _CURSOR)
    e(Op.COPY, _CURSOR, _SCRATCH)
    e(Op.NE, _CURSOR, _NULL, "finish/reverse")
    code.trim(_PARAM_CURSOR, _CURSOR, blank, "finish")
    e(Op.RETURN, _INNER)

    code.mark("copy")
    c3c._copy_word(code, _CURSOR, _PARAM_CURSOR, _SCRATCH, _CUE, "copy/next")
    e(Op.RETURN, _INNER)

    for operation, table in (("F", 0), ("I", 2)):
        code.mark(operation)
        e(Op.EQ, _STATE, _RESET, f"{operation}/reset")
        e(Op.PROBE, table + 1, _RESULT, _CUE, _RESULT, _STATE)
        e(Op.RETURN, _INNER)
        code.mark(f"{operation}/reset")
        e(Op.PROBE, table, _RESULT, _CUE, _RESULT, _STATE)
        e(Op.RETURN, _INNER)


def _linked_support(image, labels, routines):
    def callees(start, end):
        return frozenset(
            routines[entry.args[1]] for entry in image.code[start:end]
            if entry.op == Op.CALL and routines[entry.args[1]] in _SKILL_TAGS
        )

    core = labels["core"]
    entries = {labels[f"task/{tag}"] for tag in _LINKED_DIVISION_TAGS}
    support = {"Add": frozenset(), "Sub": frozenset()}
    for head in ("DivRem", "ExactDiv", "ImproperToMixed"):
        start = labels[f"task/{_SKILL_TAGS[head]}"]
        end = min(pc for pc in entries | {core} if pc > start)
        calls = callees(start, end)
        # DivRem owns the pair body, whose directional calls are prerequisites.
        if head == "DivRem" and head in calls:
            calls = (calls - {head}) | callees(core, labels["finish"])
        support[head] = calls
    return MappingProxyType(support)


def link_c3d(discovery: DivisionDiscovery, *, prefix: bool) -> LinkedC3d:
    """Lower the first fitted pair or printed traversal under its width certificate.

    A canonical parameter wider than the remainder exceeds it. Otherwise
    the checked inverse cells detect underflow in the last state. A
    successful inverse step advances the second word with the checked
    forward cells, extending it on carry. With the printed right insertions,
    each stage starts below ten times the parameter, so at most nine advances
    fit its new low quotient cell.
    """
    if not discovery.pairs or (prefix and not discovery.folds):
        raise ValueError("C3d requires a fitted stopping pair and the selected traversal")
    fold = discovery.folds[0] if prefix else None
    pair = discovery.pairs[0] if fold is None else fold.pair
    blank = discovery.codec.blank
    _certify_division_tables(discovery.notation, discovery.codec, discovery.tables)
    if (pair not in discovery.pairs
            or pair.driver not in (0, 1) or pair.remainder not in (0, 1)
            or pair.first.operation != "I" or pair.first.live != 1
            or pair.first.literal is not None or pair.second.operation != "F"
            or pair.second.live not in (0, 1)
            or pair.second.literal != discovery.notation.digits[1] or pair.seed != blank):
        raise ValueError("the stopping pair lacks the C3d width and carry certificate")
    if fold is not None and (
        fold.reverse or (fold.first.side, fold.first.literal) != (1, None)
        or (fold.second.side, fold.second.literal) != (1, blank)
    ):
        raise ValueError("C3d lowering requires the certified printed right insertions")
    _check_routes(discovery.routes)

    blank = c2.Lit(blank)
    code = _DivisionCode()
    e = code.emit
    e(Op.READ, _TAG, _ROOT)
    for tag in (_ADD, _SUB, *_LINKED_DIVISION_TAGS):
        e(Op.EQ, _TAG, c2.Lit(tag), f"task/{tag}")
    code.mark("fail")
    e(Op.FAIL)
    _emit_arithmetic(code, blank)
    _emit_routes(code, discovery.routes, pair)
    _emit_core(code, blank, pair, fold)
    _emit_helpers(code, blank)
    image = c2.Image(code.instructions(), discovery.tables)
    image = c2.Image.from_bytes(image.canonical_bytes)
    routines = MappingProxyType({
        code.labels[label]: name
        for label, name in (("F", "Add"), ("I", "Sub"), ("core", "DivRem"),
                            ("copy", "copy"), ("finish", "finish"))
    })
    return LinkedC3d(image, MappingProxyType(_SKILL_TAGS), routines,
                     _linked_support(image, code.labels, routines))


def c3d_catalogue(variants: Mapping[str, LinkedC3d], workloads: Mapping[str, c3c.Workload],
                  *, budget: int = c2.SkillLimits().bits) -> c5.Catalogue:
    """Replay a common skill-feasible workload and price each linked image as one atom."""
    if not variants or workloads.keys() != _SKILL_TAGS.keys():
        raise ValueError("C3d requires variants and a workload for each priced skill")
    skills = tuple(_SKILL_TAGS)
    terminals = tuple(f"task/{head}" for head in skills)
    fixed_work = {head: tuple(workloads[head]) for head in skills}
    if any(not workload for workload in fixed_work.values()):
        raise ValueError("C3d requires a nonempty workload per skill")
    rehearsals, deployments = [], []
    for name, linked in variants.items():
        machine = c2.Machine(linked.image)
        for head, terminal in zip(skills, terminals):
            ticks = 0
            for raw, accepts in fixed_work[head]:
                if raw.labels[raw.entries[0]] != linked.tags[head]:
                    raise ValueError(f"workload for {head} has the wrong public tag")
                replay = machine.run(raw, submission=True)
                if replay.reason is not None or not accepts(raw, replay.submission):
                    raise ValueError(f"{name} workload for {head} failed: {replay.reason or 'rejected'}")
                ticks += replay.ticks
            rehearsals.append(c5.Schedule(head, linked.support[head], (name,), ticks, name))
            deployments.append(c5.Schedule(terminal, (head,), (name,), ticks, name))
    return c5.Catalogue(skills, terminals, {name: linked.image.bits for name, linked in variants.items()},
                       tuple(rehearsals), tuple(deployments), budget)
