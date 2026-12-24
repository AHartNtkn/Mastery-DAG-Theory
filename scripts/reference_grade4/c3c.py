"""Finite relational scans and structured word composition on C2.

Discovery consumes solved observations offline. The compiled image sees only
public incidence, explicit labels and links, and its charged probe tables.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations, product
from types import MappingProxyType

from mastery_dag.c123 import c1, c2, c3a, c3b, c5
from . import grade4_c1
from mastery_dag.c123.c1 import Word
from mastery_dag.c123.c2 import Image, Lit, Machine, Op, Reg, Table


ScanAnswer = Word | int
ScanRow = tuple[tuple[Word, ...], ScanAnswer]
TransitionTable = Mapping[tuple[int, ...], tuple[int, int]]
_DIGITS = c1.DECIMAL.alphabet


def _scan_alphabet(alphabet):
    alphabet = tuple(alphabet)
    if (not alphabet or len(alphabet) > 16
            or any(type(symbol) is not int or symbol not in c1.PUBLIC.labels for symbol in alphabet)
            or alphabet != tuple(range(alphabet[0], alphabet[0] + len(alphabet)))):
        raise ValueError("scan requires a contiguous C2 alphabet of at most 16 symbols")
    return alphabet


@dataclass(frozen=True)
class Scan:
    """A dense folded scanner. State zero is the recurrent start and word reset."""

    alphabet: tuple[int, ...]
    arity: int
    reverse: bool
    blank: int
    prefix: int
    flush: int
    tables: tuple[TransitionTable, ...]
    initial: TransitionTable | None = None
    labels: tuple[int, ...] | None = None

    def __post_init__(self) -> None:
        alphabet = _scan_alphabet(self.alphabet)
        def freeze(table):
            return MappingProxyType({cue: tuple(pair) for cue, pair in table.items()})

        tables = tuple(freeze(table) for table in self.tables)
        initial = None if self.initial is None else freeze(self.initial)
        labels = None if self.labels is None else tuple(self.labels)
        if (type(self.arity) is not int or self.arity not in (1, 2)
                or type(self.reverse) is not bool or type(self.blank) is not int
                or self.blank not in alphabet
                or not 1 <= len(tables) <= 8):
            raise ValueError("invalid scan arity, codec, or recurrent state count")
        if (any(type(count) is not int or count < 0 for count in (self.prefix, self.flush))
                or self.prefix + self.flush > 2):
            raise ValueError("scan prefix and flush must total at most two events")
        if labels is not None and (
                self.prefix or self.flush or len(labels) != len(tables)
                or any(type(label) is not int or label not in c1.PUBLIC.labels for label in labels)):
            raise ValueError("classifier needs one C2 label per state and no word emissions")
        cues = set(product(alphabet, repeat=self.arity))
        payloads = alphabet if labels is None else c1.PUBLIC.labels
        for table in tables if initial is None else (*tables, initial):
            if table.keys() != cues:
                raise ValueError("each scan table requires a cell for every cue")
            if any(type(symbol) is not int or symbol not in payloads
                   or type(state) is not int or not 0 <= state < len(tables)
                   for symbol, state in table.values()):
                raise ValueError("invalid scan emission or successor state")
        blank_cue = (self.blank,) * self.arity
        stable = (tables[0][blank_cue] == (self.blank, 0) if labels is None else
                  all(table[blank_cue][1] == state for state, table in enumerate(tables)))
        if not stable:
            raise ValueError("recurrent scan does not stabilize blank cues")
        object.__setattr__(self, "alphabet", alphabet)
        object.__setattr__(self, "tables", tables)
        object.__setattr__(self, "initial", initial)
        object.__setattr__(self, "labels", labels)

    def run(self, words: tuple[Word, ...]) -> ScanAnswer | None:
        """Offline evaluation at actual input lengths, including the flush."""
        if len(words) != self.arity or not all(words):
            return None
        traversal = tuple(word[::-1] if self.reverse else word for word in words)
        emitted = [self.blank] * self.prefix
        state = 0
        for index in range(max(map(len, traversal)) + self.flush):
            cue = tuple(word[index] if index < len(word) else self.blank for word in traversal)
            table = self.initial if index == 0 and self.initial is not None else self.tables[state]
            pair = table.get(cue)
            if pair is None:
                return None
            symbol, state = pair
            emitted.append(symbol)
        if self.labels is not None:
            return self.labels[state]
        if state != 0:
            return None
        return c3a.Codec(self.reverse, self.blank).decode(tuple(emitted))


def _scan_cut(streams, state_bound):
    """Build supported edges by taking exact left derivatives at each cut."""
    sources = [0] * len(streams)
    widths = [1]
    edges = []
    horizon = len(streams[0][0])
    for depth in range(1, horizon + 1):
        cut = c3a.residual_quotient(
            (stream[:depth], (stream[depth:], label)) for stream, label in streams
        )
        width = len(cut.classes)
        if width > state_bound:
            return None
        widths.append(width)
        classes = {key: index for index, group in enumerate(cut.classes) for key in group}
        targets = [classes[stream[:depth]] for stream, _ in streams]
        edges.append(tuple(sorted({
            (source, stream[depth - 1], target)
            for source, (stream, _), target in zip(sources, streams, targets)
        })))
        sources = targets
    terminal = {target: label for target, (_, label) in zip(sources, streams)}
    return widths, edges, terminal


def _scan_fold(cut, alphabet, arity, blank, classifier, state_bound):
    widths, edges, terminal = cut
    density = len(alphabet) ** arity
    blank_cue = (blank,) * arity
    edge_count = sum(map(len, edges))
    for states in range(max(widths), state_bound + 1):
        if classifier and states != widths[-1]:
            continue
        for separate in (False, True):
            table_count = states + separate
            if edge_count < table_count * density:
                continue

            def assign(depth, left, used, tables):
                if depth == len(edges):
                    if any(len(table) != density for table in tables):
                        return None
                    labels = None
                    if classifier:
                        labels = tuple(terminal[left.index(state)] for state in range(states))
                    return tuple(tables[:states]), tables[-1] if separate else None, labels

                at_start = separate and depth == 0
                terminal_word = depth + 1 == len(edges) and not classifier
                choices = ((0,),) if terminal_word else permutations(range(states), widths[depth + 1])
                for right in choices:
                    fresh = tuple(state for state in right if state >= used)
                    if fresh != tuple(range(used, used + len(fresh))):
                        continue
                    updated = [table.copy() for table in tables]
                    for source, event, target in edges[depth]:
                        old, new = left[source], right[target]
                        cue = event[:arity]
                        pair = (0 if classifier else event[-1], new)
                        if cue == blank_cue and not at_start:
                            stable = new == old if classifier else old != 0 or pair == (blank, 0)
                            if not stable:
                                break
                        table = updated[-1 if at_start else old]
                        if table.setdefault(cue, pair) != pair:
                            break
                    else:
                        match = assign(depth + 1, right, used + len(fresh), updated)
                        if match is not None:
                            return match
                return None

            match = assign(0, (0,), 1, [{} for _ in range(table_count)])
            if match is not None:
                return match
    return None


def fit_scan(rows: Iterable[ScanRow], alphabet: tuple[int, ...] = _DIGITS,
             *, max_states: int = 8) -> Scan:
    """Fit the first complete scan that also agrees at unpadded row lengths."""
    rows, alphabet = tuple(rows), _scan_alphabet(alphabet)
    if type(max_states) is not int or not 1 <= max_states <= 8:
        raise ValueError("scan state bound must be between one and eight")
    if not rows:
        raise ValueError("scan requires solved rows")
    arity = len(rows[0][0])
    if arity not in (1, 2) or any(len(words) != arity for words, _ in rows):
        raise ValueError("scan requires a common arity of one or two")
    classifier = type(rows[0][1]) is int
    if classifier:
        valid_answers = all(type(answer) is int and answer in c1.PUBLIC.labels for _, answer in rows)
    else:
        valid_answers = all(type(answer) is tuple for _, answer in rows)
    if not valid_answers:
        raise ValueError("scan answers must all be words or all be C2 labels")
    givens = {word for words, _ in rows for word in words}
    answers = set() if classifier else {answer for _, answer in rows}
    alphabet_set = frozenset(alphabet)
    if any(not word or not alphabet_set.issuperset(word) for word in givens | answers):
        raise ValueError("scan words must be nonempty and use the common alphabet")
    width = max(map(len, givens))
    for reverse, blank in product((False, True), alphabet):
        codec = c3a.Codec(reverse, blank)
        for extra in range(1 if classifier else 3):
            for prefix in range(extra + 1):
                flush = extra - prefix
                horizon = width + flush
                if any(len(word) > horizon + prefix for word in answers):
                    continue
                inputs = {word: codec.encode(word, horizon) for word in givens}
                outputs = {word: codec.encode(word, horizon + prefix) for word in answers}
                if (any(codec.decode(word) != raw for raw, word in inputs.items())
                        or any(codec.decode(word) != raw or word[:prefix] != (blank,) * prefix
                               for raw, word in outputs.items())):
                    continue
                streams = []
                for words, answer in rows:
                    channels = tuple(inputs[word] for word in words)
                    if not classifier:
                        channels = (*channels, outputs[answer][prefix:])
                    streams.append((tuple(zip(*channels)), answer if classifier else None))
                cut = _scan_cut(streams, max_states)
                if cut is None:
                    continue
                tables = _scan_fold(cut, alphabet, arity, blank, classifier, max_states)
                if tables is None:
                    continue
                scan = Scan(alphabet, arity, reverse, blank, prefix, flush, *tables)
                if all(scan.run(words) == answer for words, answer in rows):
                    return scan
    raise ValueError("no complete scan fits the observations")


@dataclass(frozen=True)
class Multiplier:
    """Frozen forward column fold with one Add action per suffix step."""

    seed: int
    insert: int
    empty: int
    suffix: Mapping[int, int]

    def __post_init__(self) -> None:
        object.__setattr__(self, "suffix", MappingProxyType(dict(self.suffix)))


@dataclass(frozen=True)
class ArithmeticLibrary:
    add: Scan
    sub: Scan
    mul: Multiplier

    def run(self, name: str, first: Word | None, second: Word | None) -> Word | None:
        """Evaluate a frozen partial operation during column or tree discovery."""
        if not first or not second:
            return None
        if name == "Add":
            return self.add.run((first, second))
        if name == "Sub":
            return self.sub.run((first, second))
        if name != "Mul":
            raise ValueError(f"unknown arithmetic operation {name!r}")
        alphabet = self.add.alphabet
        if any(symbol not in alphabet for symbol in (*first, *second)):
            return None
        value = (self.mul.seed,)
        blank = (self.add.blank,)
        for index, digit in enumerate(second):
            if index and value != blank:
                value = (*value, self.mul.insert)
            while digit != self.mul.empty:
                value = self.add.run((value, first))
                digit = self.mul.suffix[digit]
        return value


def prepare_arithmetic(notation: c1.DecimalFormat = c1.DECIMAL) -> ArithmeticLibrary:
    """Refit C3a forward cells, invert their cue, and refit the C3b column fold."""
    alphabet = notation.alphabet
    forward, = c3b._certified_actions(c3b.prepare_add(notation), notation, 1)
    additions = tuple({
        (a, b): table.rows[a - table.row_origin][b - table.col_origin]
        for a, b in product(alphabet, repeat=2)
    } for table in forward.tables)
    differences = tuple({(z, a): (b, carry) for (a, b), (z, carry) in table.items()}
                        for table in additions)
    if any(len(table) != len(alphabet) ** 2 for table in differences):
        raise ValueError("the forward cells do not invert to dense difference tables")
    args = (alphabet, 2, forward.codec.reverse, forward.codec.blank, 0, 1)
    add = Scan(*args, additions)
    sub = Scan(*args, differences)
    subtraction = c1.ADD_MODES[2]
    verifier = c1.AddVerifier(2, subtraction, notation)
    if any(sub.run(prompt.words) != verifier.expected(prompt)
           for prompt in c1.add_slice(2, subtraction, notation)):
        raise ValueError("projected Sub does not fit the width-two promise")

    verifier = c3b.MulVerifier(2, notation)
    rows = tuple((*prompt.words, verifier.expected(prompt))
                 for prompt in c3b.mul_slice(2, notation))
    fold, *_ = c3b._column_folds(rows, forward, alphabet)
    paths = dict(fold.paths)
    by_path = {path: symbol for symbol, path in fold.paths}
    action = c3b.ColumnAction(True, None)
    blank = forward.codec.blank
    if (fold.driver != 1 or fold.reverse or fold.seed != (blank,)
            or fold.insertion != ("right", blank) or by_path.get(()) != blank
            or any(path != (action,) * notation.value((symbol,))
                   for symbol, path in paths.items())):
        raise ValueError("C3b's fitted fold does not certify the required multiplier")
    suffix = {symbol: by_path[path[1:]] for symbol, path in paths.items()}
    return ArithmeticLibrary(add, sub, Multiplier(fold.seed[0], fold.insertion[1], by_path[()], suffix))


@dataclass(frozen=True)
class ShortBlockCodec:
    """Canonicalize at an edge, with the original width as inverse context."""

    blank: int
    left: bool

    def normalize(self, word: Word) -> Word:
        if len(word) not in (1, 2):
            raise ValueError("a short block uses one or two symbols")
        # Codec trims at the end of traversal, so traverse backward for left trim.
        codec = c3a.Codec(self.left, self.blank)
        return codec.decode(codec.encode(word, len(word)))

    def fill(self, word: Word, width: int) -> Word:
        if not 1 <= len(word) <= width <= 2:
            raise ValueError("short block does not fit the requested width")
        padding = (self.blank,) * (width - len(word))
        return padding + word if self.left else word + padding


def fit_short_block(rows: Iterable[tuple[Word, Word]],
                    alphabet: tuple[int, ...] = _DIGITS) -> ShortBlockCodec:
    """Select the unique reversible left/right blank-strip codec."""
    rows = tuple(rows)
    if not rows:
        raise ValueError("short-block discovery requires solved rows")
    fits = []
    for left, blank in product((True, False), alphabet):
        codec = ShortBlockCodec(blank, left)
        if all(codec.normalize(word) == target and codec.fill(target, len(word)) == word
               for word, target in rows):
            fits.append(codec)
    if len(fits) != 1:
        raise ValueError("short-block observations do not identify one reversible codec")
    return fits[0]


Path = tuple[int, ...]
Skeleton = int | tuple[int, tuple["Skeleton", ...]]
StructuredRow = tuple[grade4_c1.Arguments, Iterable[grade4_c1.Value]]


def _flatten(value: grade4_c1.Value, path: Path, leaves: list[tuple[Path, Word]]) -> Skeleton:
    if isinstance(value, grade4_c1.Form):
        if len(value.fields) > len(_FIELDS):
            raise ValueError("too many public constructor fields")
        return value.tag, tuple(_flatten(child, (*path, slot), leaves)
                                for slot, child in zip(_FIELDS, value.fields))
    word = c1.DECIMAL.word(value) if isinstance(value, int) else value
    if not word:
        raise ValueError("public word leaves must be nonempty")
    leaves.append((path, word))
    return len(leaves) - 1


def _structured_rows(rows: Iterable[StructuredRow]):
    """Separate public skeletons from word leaves and keep joint spellings."""
    input_pattern = None
    output_pattern = None
    input_paths = ()
    data = []
    for args, options in rows:
        if not 1 <= len(args) <= len(_FIELDS):
            raise ValueError("structured rows require one to three public givens")
        leaves = []
        pattern = tuple(_flatten(value, (slot,), leaves) for slot, value in zip(_FIELDS, args))
        if not leaves:
            raise ValueError("structured rows require at least one input word")
        if input_pattern is None:
            input_pattern = pattern
            input_paths = tuple(path for path, _ in leaves)
        if pattern != input_pattern:
            raise ValueError("structured givens require one constructor skeleton")
        givens = tuple(word for _, word in leaves)
        answers = set()
        for answer in options:
            leaves = []
            pattern = _flatten(answer, (), leaves)
            if output_pattern is None:
                output_pattern = pattern
            if pattern != output_pattern or not leaves:
                raise ValueError("structured answers require one nonempty constructor skeleton")
            answers.add(tuple(word for _, word in leaves))
        if not answers:
            raise ValueError("every row requires an accepted spelling")
        data.append((givens, frozenset(answers)))
    if not data:
        raise ValueError("structured discovery requires solved rows")
    return input_paths, output_pattern, tuple(data)


@dataclass(frozen=True)
class Window:
    path: Path
    skip: int
    take: int
    pad: bool

    def run(self, word: Word, blank: int) -> Word | None:
        block = word[self.skip:self.skip + self.take]
        if not block:
            return None
        codec = ShortBlockCodec(blank, left=True)
        return codec.fill(block, self.take) if self.pad else codec.normalize(block)


_Route = tuple[Word, Window | None]


@dataclass(frozen=True)
class RoutingPlan:
    """Fixed shape with an optional split on one given word's length."""

    skeleton: Skeleton
    split: tuple[Path, int] | None
    blocks: tuple[tuple[_Route, ...], ...]
    blank: int


def fit_routing(rows: Iterable[StructuredRow], blank: int) -> RoutingPlan | None:
    """Fit literal and window routes against complete accepted answer tuples."""
    paths, skeleton, data = _structured_rows(rows)
    outputs = len(next(iter(data[0][1])))

    def block_plans(block):
        choices = []
        for leaf in range(outputs):
            allowed = tuple({answer[leaf] for answer in answers} for _, answers in block)
            literals = set.intersection(*allowed)
            prefixes = set.intersection(*(
                {word[:i] for word in options for i in range(min(2, len(word) - 1) + 1)}
                for options in allowed
            ))
            terms = [((word, None), (word,) * len(block)) for word in sorted(literals)]
            for prefix, (index, path), skip, take, pad in product(
                    sorted(prefixes), enumerate(paths), range(3), (1, 2), (False, True)):
                window = Window(path, skip, take, pad)
                column = []
                for (givens, _), options in zip(block, allowed):
                    suffix = window.run(givens[index], blank)
                    if suffix is None or prefix + suffix not in options:
                        break
                    column.append(prefix + suffix)
                else:
                    terms.append(((prefix, window), tuple(column)))
            choices.append(terms)
        for combination in product(*choices):
            terms, columns = zip(*combination)
            if all(value in answers for value, (_, answers) in zip(zip(*columns), block)):
                yield terms

    def partitions():
        yield None, (data,)
        for index, path in enumerate(paths):
            widths = sorted({len(givens[index]) for givens, _ in data})
            if len(widths) == 2:
                yield (path, widths[0]), tuple(
                    tuple(row for row in data if len(row[0][index]) == width) for width in widths
                )

    winner = None
    best = None
    for split, groups in partitions():
        if best is not None and len(groups) > best[0]:
            break
        for blocks in product(*(block_plans(group) for group in groups)):
            score = (len(blocks), sum(window is not None for block in blocks for _, window in block),
                     sum(len(prefix) for block in blocks for prefix, _ in block))
            if best is None or score < best:
                best = score
                winner = RoutingPlan(skeleton, split, blocks, blank)
    return winner


@dataclass(frozen=True)
class RecordPlan:
    """Straight-line arithmetic followed by a flat output constructor."""

    sources: tuple[tuple[str, Word | Path], ...]
    calls: tuple[tuple[str, int, int], ...]
    outputs: tuple[int, ...]
    tag: int


def fit_record(rows: Iterable[tuple[grade4_c1.Arguments,
                                    grade4_c1.Form | Iterable[grade4_c1.Form]]],
               library: ArithmeticLibrary) -> RecordPlan | None:
    """Enumerate zero to two calls and choose the first minimum-depth plan."""
    paths, skeleton, data = _structured_rows(
        (given, (output,) if isinstance(output, grade4_c1.Form) else output)
        for given, output in rows
    )
    if isinstance(skeleton, int) or any(type(child) is not int for child in skeleton[1]):
        raise ValueError("record arithmetic requires a flat output constructor")
    tag, leaves = skeleton
    sources = [("field", path) for path in paths]
    columns = list(zip(*(given for given, _ in data)))
    occurrences = Counter(
        word for given, answers in data
        for word in set(given).union(word for answer in answers for word in answer)
        if len(word) <= 2
    )
    for word in sorted(occurrences, key=lambda word: (len(word), word)):
        if occurrences[word] >= 2:
            sources.append(("lit", word))
            columns.append((word,) * len(data))
    initial_count = len(sources)
    allowed = tuple(
        tuple({answer[index] for answer in answers} for _, answers in data)
        for index in leaves
    )
    singleton = all(len(answers) == 1 for _, answers in data)
    targets = tuple(tuple(next(iter(options)) for options in leaf) for leaf in allowed) if singleton else ()
    apply = lru_cache(None)(library.run)

    def could_supply(column):
        return any(all(word in options for word, options in zip(column, leaf)) for leaf in allowed)

    def select(values):
        if singleton:
            return tuple(values.index(target) for target in targets) if all(
                target in values for target in targets) else None
        choices = tuple(tuple(index for index, column in enumerate(values)
                              if all(word in options for word, options in zip(column, leaf)))
                        for leaf in allowed)
        return next((refs for refs in product(*choices)
                     if all(words in answers for words, (_, answers) in
                            zip(zip(*(values[ref] for ref in refs)), data))), None)

    def schedules(calls, values, remaining):
        if not remaining:
            refs = select(values)
            if refs is not None:
                yield RecordPlan(tuple(sources), calls, refs, tag)
            return
        required = bool(calls) and not (
            values[initial_count] in targets if singleton else could_supply(values[initial_count])
        )
        for name, left, right in product(_ARITHMETIC, range(len(values)), range(len(values))):
            if required and initial_count not in (left, right):
                continue
            result = tuple(apply(name, x, y) for x, y in zip(values[left], values[right]))
            if None not in result:
                yield from schedules((*calls, (name, left, right)), (*values, result), remaining - 1)

    for depth in range(3):
        winner = None
        # Exhaust the first successful depth so plan selection does not alter that search.
        for plan in schedules((), tuple(columns), depth):
            if winner is None:
                winner = plan
        if winner is not None:
            return winner
    return None


def fit_tree(rows: Iterable[tuple[grade4_c1.Value, Word]], library: ArithmeticLibrary) -> dict[int, str]:
    """Bind observed binary constructor tags from root answers alone."""
    rows = tuple(rows)
    if not rows:
        raise ValueError("tree discovery requires solved rows")

    def tags(value):
        if not isinstance(value, grade4_c1.Form):
            return set()
        if len(value.fields) != 2:
            raise ValueError("tree discovery requires binary internal constructors")
        return {value.tag}.union(*(tags(child) for child in value.fields))

    observed = sorted(set().union(*(tags(tree) for tree, _ in rows)))
    fits = []
    for operations in product(_ARITHMETIC, repeat=len(observed)):
        binding = dict(zip(observed, operations))

        def visit(value):
            if isinstance(value, grade4_c1.Form):
                return library.run(binding[value.tag], *(visit(child) for child in value.fields))
            return c1.DECIMAL.word(value) if isinstance(value, int) else value

        if all(visit(tree) == answer for tree, answer in rows):
            fits.append(binding)
    if len(fits) != 1:
        raise ValueError("tree rows do not identify one binding")
    return fits[0]


# C2 lowering

# r0 retains the prompt, r12 is null, r1/r2 pass arguments, and r3 returns
# a fresh word. Calls preserve r13/r14. The outer return is in r15 and
# Mul's nested Add action returns through r11.
_FIELDS = (*c1.FIELD_SLOTS, 3)
_NEXT = c1.NEXT
_R = tuple(map(Reg, range(c2.DATA_WORDS)))
_NULL = _R[12]
_ARITHMETIC = ("Add", "Sub", "Mul")


class _Code(c3a._Assembler):
    """Resolve C2 labels and share physically identical descriptors."""

    def __init__(self):
        super().__init__()
        self.tables: list[Table] = []

    def probe(self, cells, row, col, payload, state):
        if col is None:
            cells = {(x, 0): pair for (x,), pair in cells.items()}
            col = Lit(0)
        table = c3b._table(cells)
        if table not in self.tables:
            self.tables.append(table)
        self.emit(Op.PROBE, self.tables.index(table), row, col, payload, state)

    def image(self) -> Image:
        image = Image(self.instructions(), tuple(self.tables))
        return Image.from_bytes(image.canonical_bytes)


def _dispatch(code, tags):
    code.emit(Op.READ, _R[1], _R[0])
    for tag in tags:
        code.emit(Op.EQ, _R[1], Lit(tag), f"task/{tag}")
    code.mark("fail")
    code.emit(Op.FAIL)


def _path(code, dest, slots):
    source = _R[0]
    for slot in slots:
        code.emit(Op.FOLLOW, dest, source, slot)
        source = dest


def _push(code, head, symbol):
    temp = _R[9]
    code.emit(Op.ALLOC, temp, symbol)
    code.emit(Op.LINK, temp, _NEXT, head)
    code.emit(Op.COPY, head, temp)


def _reverse_input(code, scope, cursor, head):
    e = code.emit
    loop, done = f"{scope}/reverse", f"{scope}/reversed"
    e(Op.COPY, head, _NULL)
    code.mark(loop)
    e(Op.EQ, cursor, _NULL, done)
    e(Op.READ, _R[6], cursor)
    _push(code, head, _R[6])
    e(Op.FOLLOW, cursor, cursor, _NEXT)
    e(Op.JUMP, loop)
    code.mark(done)


def _reverse_output(code, scope):
    head, reversed_head, successor = _R[3], _R[4], _R[6]
    e = code.emit
    e(Op.COPY, reversed_head, _NULL)
    loop = f"{scope}/reverse_output"
    code.mark(loop)
    e(Op.FOLLOW, successor, head, _NEXT)
    e(Op.LINK, head, _NEXT, reversed_head)
    e(Op.COPY, reversed_head, head)
    e(Op.COPY, head, successor)
    e(Op.NE, head, _NULL, loop)
    e(Op.COPY, head, reversed_head)


def _trim_output(code, scope, blank):
    head, symbol, successor = _R[3], _R[6], _R[9]
    e = code.emit
    loop, done = f"{scope}/trim", f"{scope}/trimmed"
    code.mark(loop)
    e(Op.READ, symbol, head)
    e(Op.NE, symbol, Lit(blank), done)
    e(Op.FOLLOW, successor, head, _NEXT)
    e(Op.EQ, successor, _NULL, done)
    e(Op.COPY, head, successor)
    e(Op.JUMP, loop)
    code.mark(done)


def _emit_scan(code, name, scan, inverse=None):
    """Emit a callable scan. Add and Sub share cursor and output control."""
    e, mark = code.emit, code.mark

    def pc(label):
        return f"{name}/{label}"

    mode, state, exhausted = _R[11], _R[8], _R[10]
    blank = Lit(scan.blank)
    word_output = scan.labels is None
    mark(name)
    if inverse is not None:
        if (scan.arity, scan.reverse, scan.blank, scan.prefix, scan.flush,
            scan.initial, scan.labels) != (
            inverse.arity, inverse.reverse, inverse.blank, inverse.prefix, inverse.flush,
            inverse.initial, inverse.labels
        ) or scan.flush == 2:
            raise ValueError("incompatible Add/Sub scan conventions")
        e(Op.COPY, mode, Lit(0))
        e(Op.JUMP, pc("start"))
        mark("Sub")
        e(Op.COPY, mode, Lit(1))
        mark(pc("start"))

    cursors = []
    for i in range(1, scan.arity + 1):
        if scan.reverse:
            _reverse_input(code, pc(f"input{i}"), _R[i], _R[i + 3])
        cursors.append(_R[i + 3] if scan.reverse else _R[i])
    if word_output:
        e(Op.COPY, _R[3], _NULL)
        for _ in range(scan.prefix):
            _push(code, _R[3], blank)
    e(Op.COPY, state, Lit(len(scan.tables) if scan.initial is not None else 0))
    if scan.flush == 2:
        e(Op.COPY, mode, Lit(0))

    mark(pc("loop"))
    if scan.flush:
        e(Op.COPY, exhausted, Lit(1))
    else:
        for cursor in cursors[:-1]:
            e(Op.NE, cursor, _NULL, pc("read"))
        e(Op.EQ, cursors[-1], _NULL, pc("exit"))
        mark(pc("read"))
    for j, cursor in enumerate(cursors):
        cue = _R[6 + j]
        e(Op.COPY, cue, blank)
        e(Op.EQ, cursor, _NULL, pc(f"skip{j}"))
        e(Op.READ, cue, cursor)
        e(Op.FOLLOW, cursor, cursor, _NEXT)
        if scan.flush:
            e(Op.COPY, exhausted, Lit(0))
        mark(pc(f"skip{j}"))

    if inverse is not None:
        e(Op.EQ, mode, Lit(1), pc("tables1"))
    variants = (scan,) if inverse is None else (scan, inverse)
    for variant, spec in enumerate(variants):
        mark(pc(f"tables{variant}"))
        tables = spec.tables + (() if spec.initial is None else (spec.initial,))
        for q in range(len(tables) - 1):
            e(Op.EQ, state, Lit(q), pc(f"state{variant}/{q}"))
        for q in reversed(range(len(tables))):
            mark(pc(f"state{variant}/{q}"))
            code.probe(tables[q], _R[6], _R[7] if scan.arity == 2 else None,
                       _R[6], state)
            if q or (inverse is not None and variant == 0):
                e(Op.JUMP, pc("emit"))

    mark(pc("emit"))
    if word_output:
        _push(code, _R[3], _R[6])
    if scan.flush:
        e(Op.EQ, exhausted, Lit(0), pc("loop"))
        if scan.flush == 2:
            e(Op.EQ, mode, Lit(1), pc("exit"))
            e(Op.COPY, mode, Lit(1))
            e(Op.JUMP, pc("loop"))
    else:
        e(Op.JUMP, pc("loop"))
    mark(pc("exit"))
    if word_output:
        e(Op.NE, state, Lit(0), "fail")
        _trim_output(code, name, scan.blank)
        if not scan.reverse:
            _reverse_output(code, name)
    else:
        code.probe({(q,): (label, 0) for q, label in enumerate(scan.labels)},
                   state, None, _R[6], state)
        e(Op.ALLOC, _R[3], _R[6])
    e(Op.RETURN, _R[15])


def _direct(code, name, arity, fixed=None):
    e = code.emit
    if fixed is not None:
        _path(code, _R[4], (_FIELDS[1],))
        for symbol in fixed:
            e(Op.READ, _R[5], _R[4])
            e(Op.NE, _R[5], Lit(symbol), "fail")
            e(Op.FOLLOW, _R[4], _R[4], _NEXT)
        e(Op.NE, _R[4], _NULL, "fail")
    for index in range(arity):
        _path(code, _R[1 + index], (_FIELDS[index],))
    e(Op.CALL, _R[15], name)


def compile_scan(tag: int, scan: Scan, *, fixed: Word | None = None) -> Image:
    """Lower a fitted scan, optionally checking the constant printed second field."""
    if fixed is not None and (scan.arity != 1 or not fixed):
        raise ValueError("a fixed second field requires a unary scan and a nonempty word")
    code = _Code()
    _dispatch(code, (tag,))
    code.mark(f"task/{tag}")
    _direct(code, "scan", scan.arity, fixed)
    code.emit(Op.STOP, _R[3])
    _emit_scan(code, "scan", scan)
    return code.image()


def _emit_multiplier(code, multiplier, add):
    """Fold printed driver digits using the certified in-place Add action."""
    e, mark = code.emit, code.mark
    blank, zero = Lit(add.blank), Lit(0)
    accum, multiplicand, digit = _R[3], _R[4], _R[5]
    mark("Mul")
    _reverse_input(code, "Mul", _R[1], multiplicand)
    e(Op.ALLOC, accum, Lit(multiplier.seed))
    e(Op.JUMP, "Mul/driver")
    mark("Mul/extend")
    _push(code, accum, Lit(multiplier.insert))
    mark("Mul/driver")
    e(Op.READ, digit, _R[2])
    e(Op.FOLLOW, _R[2], _R[2], _NEXT)
    mark("Mul/path")
    e(Op.EQ, digit, Lit(multiplier.empty), "Mul/next")
    code.probe({(k,): (v, 0) for k, v in multiplier.suffix.items()},
               digit, None, digit, _R[6])
    e(Op.CALL, _R[11], "AddAction")
    e(Op.JUMP, "Mul/path")
    mark("Mul/next")
    e(Op.NE, _R[2], _NULL, "Mul/extend")
    _reverse_output(code, "Mul")
    _trim_output(code, "Mul", add.blank)
    e(Op.RETURN, _R[15])

    left, right, tail, state, a, b = (_R[i] for i in (1, 6, 7, 8, 9, 10))
    mark("AddAction")
    e(Op.COPY, left, accum)
    e(Op.COPY, right, multiplicand)
    e(Op.COPY, state, zero)
    mark("AddAction/column")
    e(Op.NE, left, _NULL, "AddAction/read")
    e(Op.NE, right, _NULL, "AddAction/extend")
    e(Op.EQ, state, zero, "AddAction/return")
    mark("AddAction/extend")
    e(Op.ALLOC, left, blank)
    e(Op.LINK, tail, _NEXT, left)
    mark("AddAction/read")
    e(Op.READ, a, left)
    e(Op.COPY, b, blank)
    e(Op.EQ, right, _NULL, "AddAction/probe")
    e(Op.READ, b, right)
    e(Op.FOLLOW, right, right, _NEXT)
    mark("AddAction/probe")
    e(Op.EQ, state, zero, "AddAction/zero")
    code.probe(add.tables[1], a, b, a, state)
    e(Op.JUMP, "AddAction/store")
    mark("AddAction/zero")
    code.probe(add.tables[0], a, b, a, state)
    mark("AddAction/store")
    e(Op.RELABEL, left, a)
    e(Op.COPY, tail, left)
    e(Op.FOLLOW, left, left, _NEXT)
    e(Op.JUMP, "AddAction/column")
    mark("AddAction/return")
    e(Op.RETURN, _R[11])


def _emit_window(code, blank):
    """Normalize or fill a public short block in 20 C2 slots."""
    e, mark = code.emit, code.mark
    cursor, skip, take, width, result, first, second, temp = (
        _R[i] for i in (1, 2, 4, 5, 6, 7, 8, 9)
    )
    mark("window")
    e(Op.EQ, skip, Lit(0), "window/read")
    e(Op.FOLLOW, cursor, cursor, _NEXT)
    e(Op.EQ, skip, Lit(1), "window/read")
    e(Op.FOLLOW, cursor, cursor, _NEXT)
    mark("window/read")
    e(Op.READ, first, cursor)
    e(Op.EQ, take, Lit(1), "window/single")
    e(Op.FOLLOW, cursor, cursor, _NEXT)
    e(Op.EQ, cursor, _NULL, "window/single")
    e(Op.READ, second, cursor)
    e(Op.ALLOC, result, second)
    e(Op.NE, width, Lit(0), "window/prepend")
    e(Op.EQ, first, Lit(blank), "window/return")
    e(Op.JUMP, "window/prepend")
    mark("window/single")
    e(Op.ALLOC, result, first)
    e(Op.NE, width, Lit(2), "window/return")
    e(Op.COPY, first, Lit(blank))
    mark("window/prepend")
    e(Op.ALLOC, temp, first)
    e(Op.LINK, temp, _NEXT, result)
    e(Op.COPY, result, temp)
    mark("window/return")
    e(Op.RETURN, _R[15])


def compile_routing(tag: int, plan: RoutingPlan) -> Image:
    """Compile a fixed-shape plan with its optional public length split."""
    code = _Code()
    e = code.emit

    def build(tree, terms, depth=0):
        if isinstance(tree, int):
            prefix, window = terms[tree]
            if window is None:
                e(Op.ALLOC, _R[6], Lit(prefix[-1]))
                prefix = prefix[:-1]
            else:
                _path(code, _R[1], window.path)
                e(Op.COPY, _R[2], Lit(window.skip))
                e(Op.COPY, _R[4], Lit(window.take))
                e(Op.COPY, _R[5], Lit(window.take if window.pad else 0))
                e(Op.CALL, _R[15], "window")
            for symbol in reversed(prefix):
                e(Op.ALLOC, _R[7], Lit(symbol))
                e(Op.LINK, _R[7], _NEXT, _R[6])
                e(Op.COPY, _R[6], _R[7])
            return _R[6]
        label, children = tree
        registers = (3, 10, 11, 13, 14)
        if depth >= len(registers) or not 1 <= len(children) <= len(_FIELDS):
            raise ValueError("constructor shape exceeds the routing register layout")
        head = _R[registers[depth]]
        e(Op.ALLOC, head, Lit(label))
        for slot, child in zip(_FIELDS, children):
            e(Op.LINK, head, slot, build(child, terms, depth + 1))
        return head

    _dispatch(code, (tag,))
    code.mark(f"task/{tag}")
    if any(window is not None for block in plan.blocks for _, window in block):
        e(Op.JUMP, "routing/body")
        _emit_window(code, plan.blank)
        code.mark("routing/body")
    if plan.split is not None:
        path, short = plan.split
        _path(code, _R[1], path)
        for _ in range(short):
            e(Op.FOLLOW, _R[1], _R[1], _NEXT)
        e(Op.NE, _R[1], _NULL, "routing/long")
    for index, terms in enumerate(plan.blocks):
        if index:
            code.mark("routing/long")
        result = build(plan.skeleton, terms)
        if result != _R[3]:
            e(Op.COPY, _R[3], result)
        if plan.split is not None and index == 0:
            e(Op.JUMP, "routing/done")
    code.mark("routing/done")
    e(Op.STOP, _R[3])
    return code.image()


def _copy_word(code, source, dest, tail, temp, scope):
    e = code.emit
    e(Op.READ, temp, source)
    e(Op.ALLOC, dest, temp)
    e(Op.COPY, tail, dest)
    code.mark(scope)
    e(Op.FOLLOW, source, source, _NEXT)
    e(Op.EQ, source, _NULL, f"{scope}/done")
    e(Op.READ, temp, source)
    e(Op.ALLOC, temp, temp)
    e(Op.LINK, tail, _NEXT, temp)
    e(Op.COPY, tail, temp)
    e(Op.JUMP, scope)
    code.mark(f"{scope}/done")


def _emit_record(code, scope, plan, *, share_copy):
    e = code.emit
    count = len(plan.sources)
    computed = [i for i in plan.outputs if i >= count]
    if (len(plan.calls) > 2 or not 1 <= len(plan.outputs) <= len(_FIELDS)
            or len(set(computed)) != len(computed)):
        raise ValueError("record plan exceeds call, shape or ownership bounds")

    def load(dest, index):
        if index >= count:
            e(Op.COPY, dest, _R[13 + index - count])
        else:
            kind, value = plan.sources[index]
            if kind == "field":
                _path(code, dest, value)
            else:
                e(Op.ALLOC, dest, Lit(value[-1]))
                for symbol in reversed(value[:-1]):
                    _push(code, dest, Lit(symbol))

    for index, (op, left, right) in enumerate(plan.calls):
        if min(left, right) < 0 or max(left, right) >= count + index:
            raise ValueError("record operation references an unavailable source")
        load(_R[1], left)
        load(_R[2], right)
        e(Op.CALL, _R[15], op)
        e(Op.COPY, _R[13 + index], _R[3])
    e(Op.ALLOC, _R[3], Lit(plan.tag))
    for slot, index in zip(_FIELDS, plan.outputs):
        if not 0 <= index < count + len(plan.calls):
            raise ValueError("record output references an unavailable source")
        if index >= count:
            value = _R[13 + index - count]
        else:
            value = _R[1]
            load(value, index)
            if plan.sources[index][0] == "field":
                value = _R[4]
                if share_copy:
                    e(Op.CALL, _R[15], "copy")
                else:
                    _copy_word(code, _R[1], value, _R[5], _R[6], f"{scope}/copy{slot}")
        e(Op.LINK, _R[3], slot, value)


def _emit_tree(code, scope, binding):
    """Evaluate a binary expression with paper frames and a fixed control loop."""
    e, mark = code.emit, code.mark

    def pc(label):
        return f"{scope}/{label}"

    cursor, result, operator, frame, saved, top, bottom = (
        _R[i] for i in (1, 3, 4, 5, 6, 13, 14)
    )
    _path(code, cursor, (_FIELDS[0],))
    mark(pc("visit"))
    e(Op.READ, operator, cursor)
    for tag in binding:
        e(Op.EQ, operator, Lit(tag), pc("open"))
    _copy_word(code, cursor, result, frame, saved, pc("leaf"))

    mark(pc("bubble"))
    e(Op.EQ, top, _NULL, pc("ready"))
    e(Op.FOLLOW, cursor, top, 2)
    e(Op.EQ, cursor, _NULL, pc("right"))
    e(Op.READ, operator, top)
    e(Op.FOLLOW, top, top, 0)
    e(Op.COPY, _R[2], result)
    for tag in binding:
        e(Op.EQ, operator, Lit(tag), pc(f"apply{tag}"))
    e(Op.JUMP, "fail")
    for tag, operation in binding.items():
        mark(pc(f"apply{tag}"))
        e(Op.CALL, _R[15], operation)
        e(Op.JUMP, pc("bubble"))

    # Frame links 0/1/2 store the parent, next active frame and left value.
    mark(pc("open"))
    e(Op.ALLOC, frame, operator)
    e(Op.LINK, frame, 0, top)
    e(Op.NE, top, _NULL, pc("child"))
    e(Op.COPY, bottom, frame)
    e(Op.JUMP, pc("push"))
    mark(pc("child"))
    e(Op.LINK, top, 1, frame)
    mark(pc("push"))
    e(Op.COPY, top, frame)
    e(Op.FOLLOW, cursor, cursor, _FIELDS[0])
    e(Op.JUMP, pc("visit"))

    # Recover the right child by retracing the active path from the public root.
    mark(pc("right"))
    e(Op.LINK, top, 2, result)
    _path(code, cursor, (_FIELDS[0],))
    e(Op.COPY, frame, bottom)
    mark(pc("retrace"))
    e(Op.FOLLOW, saved, frame, 2)
    e(Op.EQ, saved, _NULL, pc("left"))
    e(Op.FOLLOW, cursor, cursor, _FIELDS[1])
    e(Op.JUMP, pc("down"))
    mark(pc("left"))
    e(Op.FOLLOW, cursor, cursor, _FIELDS[0])
    mark(pc("down"))
    e(Op.EQ, frame, top, pc("visit"))
    e(Op.FOLLOW, frame, frame, 1)
    e(Op.JUMP, pc("retrace"))
    mark(pc("ready"))


Task = str | RecordPlan | Mapping[int, str]
Workload = Iterable[tuple[c1.Incidence, Callable[[c1.Incidence, c1.Incidence | None], bool]]]


@dataclass(frozen=True)
class LinkedC3c:
    image: Image
    tags: Mapping[str, int]
    routines: Mapping[int, str]
    primitives: Mapping[str, str]


def link_c3c(library: ArithmeticLibrary, tasks: Mapping[int, tuple[str, Task]]) -> LinkedC3c:
    """Link primitive entries and fitted arithmetic controllers into one C2 image."""
    tags = {name: tag for tag, (name, _) in tasks.items()}
    if not tags or len(tags) != len(tasks):
        raise ValueError("linked tasks require distinct skill names")
    primitives = {body: name for name, body in tasks.values() if isinstance(body, str)}
    if len(primitives) != sum(isinstance(body, str) for _, body in tasks.values()):
        raise ValueError("a primitive may have one linked workload head")

    operations = set()
    copied_fields = 0
    for _, body in tasks.values():
        if isinstance(body, str):
            operations.add(body)
        elif isinstance(body, RecordPlan):
            operations.update(op for op, _, _ in body.calls)
            copied_fields += sum(0 <= index < len(body.sources)
                                 and body.sources[index][0] == "field" for index in body.outputs)
        else:
            operations.update(body.values())
    if operations.difference(_ARITHMETIC):
        raise ValueError("task calls an operation outside the frozen arithmetic library")

    code = _Code()
    _dispatch(code, tasks)
    share_copy = copied_fields > 1
    for tag, (_, body) in tasks.items():
        scope = f"task/{tag}"
        code.mark(scope)
        if isinstance(body, str):
            _direct(code, body, 2)
        elif isinstance(body, RecordPlan):
            _emit_record(code, scope, body, share_copy=share_copy)
        else:
            _emit_tree(code, scope, body)
        code.emit(Op.STOP, _R[3])
    if share_copy:
        code.mark("copy")
        _copy_word(code, _R[1], _R[4], _R[5], _R[6], "copy/word")
        code.emit(Op.RETURN, _R[15])
    if "Add" in operations:
        _emit_scan(code, "Add", library.add, library.sub if "Sub" in operations else None)
    elif "Sub" in operations:
        _emit_scan(code, "Sub", library.sub)
    if "Mul" in operations:
        _emit_multiplier(code, library.mul, library.add)

    routines = {code.labels[name]: name for name in (*_ARITHMETIC, "AddAction", "copy")
                if name in code.labels}
    return LinkedC3c(code.image(), MappingProxyType(tags), MappingProxyType(routines),
                     MappingProxyType(primitives))


@dataclass(frozen=True)
class C3cReplay:
    ticks: int
    peak_ticks: int
    peak_paper: int
    support: frozenset[str]
    calls: Mapping[str, int]


def _call_support(linked, trace, head, calls):
    """Account for direct dependencies using executed CALL and RETURN edges."""
    stack = []
    support = set()
    for event in trace:
        op = linked.image.code[event.pc].op
        if op == Op.CALL:
            callee = linked.routines[event.next_pc]
            calls[callee] += 1
            owner = stack[-1] if stack else None
            primitive = "Add" if callee == "AddAction" else callee
            if callee != "copy" and (owner is None or linked.primitives.get(owner) == head):
                required = linked.primitives.get(primitive)
                if required is None:
                    raise ValueError(f"{head} requires a linked workload for {primitive}")
                if required != head:
                    support.add(required)
            stack.append(callee)
        elif op == Op.RETURN:
            stack.pop()
    return support


def c3c_catalogue(linked: LinkedC3c, workloads: Mapping[str, Workload],
                  *, budget: int = 32768) -> tuple[c5.Catalogue, dict[str, C3cReplay]]:
    """Price and grade complete linked workloads under C2's per-skill limits."""
    if workloads.keys() != linked.tags.keys():
        raise ValueError("catalogue requires a workload for every linked skill")
    machine = Machine(linked.image)
    atom = frozenset(("joint",))
    profiles = {}
    rehearsals, deployments = [], []
    for head, tag in linked.tags.items():
        ticks = peak_ticks = peak_paper = 0
        calls = Counter()
        support = set()
        for raw, accepts in workloads[head]:
            if raw.labels[raw.entries[0]] != tag:
                raise ValueError(f"workload for {head} has the wrong public tag")
            replay = machine.run(raw, trace=True)
            if (replay.reason is not None or any(probe[-1] is None for probe in replay.probes)
                    or not accepts(raw, replay.submission)):
                raise ValueError(f"linked workload for {head} failed replay: {replay.reason}")
            ticks += replay.ticks
            peak_ticks = max(peak_ticks, replay.ticks)
            peak_paper = max(peak_paper, replay.paper)
            support.update(_call_support(linked, replay.trace, head, calls))
        if not ticks:
            raise ValueError(f"empty workload for {head}")
        profiles[head] = C3cReplay(ticks, peak_ticks, peak_paper, frozenset(support),
                                   MappingProxyType(dict(calls)))
        rehearsals.append(c5.Schedule(head, support, atom, ticks, "linked"))
        deployments.append(c5.Schedule(f"task/{head}", (head,), atom, ticks, "linked"))
    catalogue = c5.Catalogue(tuple(linked.tags), tuple(row.head for row in deployments),
                             {"joint": linked.image.bits}, tuple(rehearsals),
                             tuple(deployments), budget)
    return catalogue, profiles
