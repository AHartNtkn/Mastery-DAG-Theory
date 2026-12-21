"""C3a finite residual discovery and C2 compilation.

Fitting consumes solved finite rows. Offline acceptance is used only during
acquisition and replay. The compilers use symbolic labels without denotations.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations, product
from typing import Callable, Generic, Iterable, TypeVar

from .c1 import FIELD_SLOTS, NEXT, NO, YES, read_prompt, render_words
from .c2 import MISS, Image, ImageCapacityError, Limits, Lit, Machine, Op, Reg, SkillLimits, Table, ins

Word = tuple[int, ...]
Row = tuple[Word, Word, Word]
Event = tuple[int, int, int]
Edge = tuple[int, Event, int]
Cell = tuple[int, int]
K = TypeVar("K")
V = TypeVar("V")


@dataclass(frozen=True)
class Quotient(Generic[K, V]):
    """Supported keys grouped by their exact residual sets."""

    classes: tuple[tuple[K, ...], ...]
    residuals: tuple[frozenset[V], ...]

    @property
    def prefix_count(self):
        return sum(map(len, self.classes))


def residual_quotient(relation: Iterable[tuple[K, V]]) -> Quotient[K, V]:
    """Group keys by equal residual sets, in order of first key."""
    residuals = defaultdict(set)
    for key, value in relation:
        residuals[key].add(value)
    groups = {}
    for key in sorted(residuals):
        residual = frozenset(residuals[key])
        groups.setdefault(residual, []).append(key)
    return Quotient(tuple(tuple(group) for group in groups.values()), tuple(groups))


@dataclass(frozen=True)
class ChainMode:
    tag: int
    given_ports: tuple[int, int]
    open_port: int

    def __post_init__(self):
        if len(self.given_ports) != 2 or set((*self.given_ports, self.open_port)) != {0, 1, 2}:
            raise ValueError("given and open ports must partition the three relation ports")
        if not 0 <= self.tag < MISS:
            raise ValueError("mode tag must be a public symbol")


@dataclass(frozen=True)
class Acquisition:
    rows: tuple[Row, ...]
    answer_horizon: int
    horizon: int
    tests: tuple[int, ...]
    solved: int


class AcquisitionError(ValueError):
    """No admissible answer was found within the frozen search horizon."""


def _check_modes(modes):
    tags = {mode.tag for mode in modes}
    if not modes or len(tags) != len(modes):
        raise ValueError("modes must have distinct tags")


def _check_alphabet(alphabet):
    if (not 1 <= len(alphabet) <= 16 or alphabet[0] < 0 or alphabet[-1] >= MISS
            or tuple(range(alphabet[0], alphabet[0] + len(alphabet))) != alphabet):
        raise ValueError("expected a contiguous alphabet of 1 to 16 public symbols")


def acquire_chain(
    workload: Iterable[tuple[int, tuple[Word, Word]]],
    modes: tuple[ChainMode, ...],
    alphabet: tuple[int, ...],
    spellings: Callable[[int], Iterable[Word]],
    accepts: Callable[[int, tuple[Word, Word], Word], bool],
) -> Acquisition:
    """Test format spellings in shortlex order through max given width plus one."""
    _check_modes(modes)
    _check_alphabet(alphabet)
    examples = tuple(workload)
    mode_indices = {mode.tag: index for index, mode in enumerate(modes)}
    if not examples or any(len(givens) != 2 or not all(givens) for _, givens in examples):
        raise ValueError("expected a nonempty slice of pairs of nonempty given words")
    if any(symbol not in alphabet for _, givens in examples for word in givens for symbol in word):
        raise ValueError("given word uses a symbol outside the common alphabet")
    answer_horizon = max(len(word) for _, givens in examples for word in givens) + 1
    candidates = iter(spellings(answer_horizon))
    seen = []
    tests = [0] * len(modes)
    rows = set()
    covered = set()
    for tag, givens in examples:
        mode_index = mode_indices[tag]
        covered.add(tag)
        count = 0
        while True:
            if count == len(seen):
                candidate = next(candidates, None)
                if candidate is None:
                    raise AcquisitionError(f"no accepted spelling for mode {tag}, givens {givens}")
                if not 1 <= len(candidate) <= answer_horizon or any(d not in alphabet for d in candidate):
                    raise ValueError("answer enumerator exceeded the declared horizon or alphabet")
                seen.append(candidate)
            candidate = seen[count]
            count += 1
            if accepts(tag, givens, candidate):
                break
        tests[mode_index] += count
        ports = [candidate] * 3
        first, second = modes[mode_index].given_ports
        ports[first], ports[second] = givens
        rows.add(tuple(ports))
    if covered != mode_indices.keys():
        raise ValueError("each mode requires a nonempty training slice")
    horizon = max(len(word) for row in rows for word in row)
    return Acquisition(tuple(sorted(rows)), answer_horizon, horizon, tuple(tests), len(examples))


@dataclass(frozen=True)
class Codec:
    reverse: bool
    blank: int

    def encode(self, word: Word, length: int) -> Word:
        if not 1 <= len(word) <= length:
            raise ValueError("word does not fit codec length")
        traversed = word[::-1] if self.reverse else word
        return traversed + (self.blank,) * (length - len(word))

    def decode(self, emitted: Word) -> Word:
        end = len(emitted)
        while end > 1 and emitted[end - 1] == self.blank:
            end -= 1
        result = emitted[:end]
        return result[::-1] if self.reverse else result


@dataclass(frozen=True)
class CodecAnalysis:
    codec: Codec
    failed_word: Word | None
    cuts: tuple[Quotient, ...] = ()
    edges: tuple[tuple[Edge, ...], ...] = ()
    cut_bound_rejections: tuple[int, ...] = ()
    assignment_outcomes: tuple[tuple[tuple[tuple[int, ...], ...], str], ...] = ()
    capacity_rejections: tuple[tuple[tuple[tuple[int, ...], ...], tuple[int, ...], str], ...] = ()


def _cut_rows(rows: tuple[Row, ...], codec: Codec, horizon: int):
    streams = tuple(
        tuple(zip(*(codec.encode(word, horizon) for word in row))) for row in rows
    )
    cuts = tuple(
        residual_quotient((stream[:depth], stream[depth:]) for stream in streams)
        for depth in range(horizon + 1)
    )
    class_maps = tuple({
        prefix: index for index, group in enumerate(cut.classes) for prefix in group
    } for cut in cuts)
    edges = tuple(tuple(sorted({
        (class_maps[depth][stream[:depth]], stream[depth],
         class_maps[depth + 1][stream[:depth + 1]])
        for stream in streams
    })) for depth in range(horizon))
    return cuts, edges


def _impose_cells(edges, modes, assignment, alphabet, states, blank):
    """Return the dense logical tables or a named rejection."""
    cells = tuple({} for _ in modes)
    for depth, layer in enumerate(edges):
        for source, event, target in layer:
            old, new = assignment[depth][source], assignment[depth + 1][target]
            for mode, cells_by_mode in zip(modes, cells):
                i, j = mode.given_ports
                key = old, event[i], event[j]
                pair = event[mode.open_port], new
                if cells_by_mode.setdefault(key, pair) != pair:
                    return "conflict", ()
    if any(len(table) != states * len(alphabet) ** 2 for table in cells):
        return "unfilled", ()
    if any(table[0, blank, blank] != (blank, 0) for table in cells):
        return "unstable blank", ()
    return "fitted", cells


class _Assembler:
    """Resolve branch labels without adding machine slots."""

    def __init__(self):
        self.code = []
        self.labels = {}

    def mark(self, name):
        self.labels[name] = len(self.code)
        return len(self.code)

    def emit(self, op, *operands):
        self.code.append((op, operands))

    def instructions(self):
        return tuple(
            ins(op, *(self.labels[value] if isinstance(value, str) else value for value in operands))
            for op, operands in self.code
        )


@dataclass(frozen=True)
class ChainLayout:
    codec: Codec
    mask: tuple[int, ...]
    modes: tuple[ChainMode, ...]
    alphabet: tuple[int, ...]
    assignment: tuple[tuple[int, ...], ...]
    edges: tuple[tuple[Edge, ...], ...]
    image: Image
    vectors: tuple[tuple[int, ...], ...]
    probe_sites: tuple[tuple[int, tuple[int, ...], int], ...]
    entry_pc: int
    decode_pc: int
    guard_pcs: tuple[int, ...]
    fail_pc: int

    @property
    def register_readings(self):
        cursors = (4, 5) if self.codec.reverse else (2, 3)
        return ((1, "mode tag"), (cursors[0], "first physical cursor"),
                (cursors[1], "second physical cursor"), (10, "state"),
                (13, "head of the emitted prefix in reverse order"))

    @property
    def exit_readings(self):
        return (
            (self.entry_pc, "advanced cursors, prepended symbol and next state"),
            (self.decode_pc, "blank pair emitted and state reset to zero"),
            (self.fail_pc, "terminal event did not reset the state"),
        )

    def logical_cells(self):
        """Iterate mode, incoming state, cues in printed order, and pair."""
        for mode, swapped, vector in zip(self.modes, self.mask, self.vectors):
            for state, table_index in enumerate(vector):
                table = self.image.tables[table_index]
                for a, b in product(self.alphabet, repeat=2):
                    x, y = (b, a) if swapped else (a, b)
                    yield (mode.tag, state, a, b,
                           table.rows[x - table.row_origin][y - table.col_origin])


def _compile_chain(codec, mask, modes, alphabet, assignment, edges, cells):
    states = len(cells[0]) // len(alphabet) ** 2
    tables = []
    vectors = []
    for swapped, table_cells in zip(mask, cells):
        vector = []
        for state in range(states):
            rows = tuple(tuple(
                table_cells[state, b, a] if swapped else table_cells[state, a, b]
                for b in alphabet
            ) for a in alphabet)
            table = Table(alphabet[0], alphabet[0], rows)
            if table not in tables:
                tables.append(table)
            vector.append(tables.index(table))
        vectors.append(tuple(vector))

    root, tag, first, second, left, right, digit, scratch = map(Reg, range(8))
    cue_a, cue_b, state, symbol, empty, head = map(Reg, range(8, 14))
    null, zero, one, blank = Lit(None), Lit(0), Lit(1), Lit(codec.blank)
    asm = _Assembler()
    asm.emit(Op.READ, tag, root)
    guards = []
    for mode, swapped in zip(modes, mask):
        guards.append(len(asm.code))
        asm.emit(Op.EQ, tag, Lit(mode.tag), f"load{swapped}")
    fail = asm.mark("fail")
    asm.emit(Op.FAIL)
    loaders = tuple(dict.fromkeys(mask))
    for index, swapped in enumerate(loaders):
        asm.mark(f"load{swapped}")
        asm.emit(Op.FOLLOW, first, root, FIELD_SLOTS[swapped])
        asm.emit(Op.FOLLOW, second, root, FIELD_SLOTS[1 - swapped])
        if index + 1 < len(loaders):
            asm.emit(Op.JUMP, "init")
    asm.mark("init")
    if codec.reverse:
        for index, (cursor, stack) in enumerate(((first, left), (second, right))):
            start, end = f"stack{index}", f"stack_end{index}"
            asm.mark(start)
            asm.emit(Op.EQ, cursor, null, end)
            asm.emit(Op.READ, digit, cursor)
            asm.emit(Op.ALLOC, scratch, digit)
            asm.emit(Op.LINK, scratch, NEXT, stack)
            asm.emit(Op.COPY, stack, scratch)
            asm.emit(Op.FOLLOW, cursor, cursor, NEXT)
            asm.emit(Op.JUMP, start)
            asm.mark(end)
    else:
        left, right = first, second

    asm.emit(Op.COPY, state, zero)
    entry = asm.mark("loop")
    asm.emit(Op.COPY, empty, one)
    for index, (cursor, cue) in enumerate(((left, cue_a), (right, cue_b))):
        end = f"cue_end{index}"
        asm.emit(Op.COPY, cue, blank)
        asm.emit(Op.EQ, cursor, null, end)
        asm.emit(Op.READ, cue, cursor)
        asm.emit(Op.FOLLOW, cursor, cursor, NEXT)
        asm.emit(Op.COPY, empty, zero)
        asm.mark(end)

    by_vector = defaultdict(list)
    for mode, vector in zip(modes, vectors):
        by_vector[vector].append(mode.tag)
    groups = sorted(by_vector.items(), key=lambda item: len(item[1]))
    for index, (_, tags) in enumerate(groups[:-1]):
        for value in tags:
            asm.emit(Op.EQ, tag, Lit(value), f"group{index}")
    probe_sites = []
    for index in reversed(range(len(groups))):
        vector, tags = groups[index]
        asm.mark(f"group{index}")
        if states == 2:
            asm.emit(Op.EQ, state, zero, f"group{index}_zero")
        for q in reversed(range(states)):
            if q == 0:
                asm.mark(f"group{index}_zero")
            probe_sites.append((len(asm.code), tuple(tags), q))
            asm.emit(Op.PROBE, vector[q], cue_a, cue_b, symbol, state)
            if index != 0 or q != 0:
                asm.emit(Op.JUMP, "push")

    asm.mark("push")
    asm.emit(Op.ALLOC, scratch, symbol)
    asm.emit(Op.LINK, scratch, NEXT, head)
    asm.emit(Op.COPY, head, scratch)
    asm.emit(Op.EQ, empty, zero, "loop")
    asm.emit(Op.NE, state, zero, "fail")
    decode = asm.mark("trim")
    asm.emit(Op.READ, digit, head)
    finish = "stop" if codec.reverse else "reverse_init"
    asm.emit(Op.NE, digit, blank, finish)
    asm.emit(Op.FOLLOW, scratch, head, NEXT)
    asm.emit(Op.EQ, scratch, null, finish)
    asm.emit(Op.COPY, head, scratch)
    asm.emit(Op.JUMP, "trim")
    if not codec.reverse:
        asm.mark("reverse_init")
        asm.emit(Op.COPY, digit, Reg(14))  # Unmodified register holding null.
        asm.mark("reverse")
        asm.emit(Op.EQ, head, null, "stop")
        asm.emit(Op.FOLLOW, scratch, head, NEXT)
        asm.emit(Op.LINK, head, NEXT, digit)
        asm.emit(Op.COPY, digit, head)
        asm.emit(Op.COPY, head, scratch)
        asm.emit(Op.JUMP, "reverse")
        head = digit
    asm.mark("stop")
    asm.emit(Op.STOP, head)
    image = Image(asm.instructions(), tuple(tables))
    return ChainLayout(codec, mask, modes, alphabet, assignment, edges, image,
                       tuple(vectors), tuple(probe_sites), entry, decode, tuple(guards), fail)


@dataclass(frozen=True)
class ChainSearch:
    codecs: tuple[CodecAnalysis, ...]
    layouts: tuple[ChainLayout, ...]


def fit_chain(acquisition: Acquisition, modes: tuple[ChainMode, ...], alphabet: tuple[int, ...]):
    """Exhaust codecs, layer labellings and physical cue orders."""
    _check_alphabet(alphabet)
    _check_modes(modes)
    if not acquisition.rows:
        raise ValueError("no solved rows")
    rows, horizon = acquisition.rows, acquisition.horizon
    if any(len(row) != 3 or not all(row) for row in rows):
        raise ValueError("each solved row requires three nonempty words")
    words = sorted({word for row in rows for word in row})
    if max(map(len, words)) != horizon or not horizon <= acquisition.answer_horizon:
        raise ValueError("invalid acquisition horizon")
    if any(symbol not in alphabet for word in words for symbol in word):
        raise ValueError("training word uses a symbol outside the common alphabet")
    reports = []
    layouts = []
    for reverse, blank in product((False, True), alphabet):
        codec = Codec(reverse, blank)
        failed = next((word for word in words if codec.decode(codec.encode(word, horizon)) != word), None)
        if failed is not None:
            reports.append(CodecAnalysis(codec, failed))
            continue
        cuts, edges = _cut_rows(rows, codec, horizon)
        too_wide = []
        outcomes = []
        capacity = []
        for states in (1, 2):
            if any(len(cut.classes) > states for cut in cuts):
                too_wide.append(states)
                continue
            interiors = tuple(
                tuple(permutations(range(states), len(cut.classes))) for cut in cuts[1:-1]
            )
            for interior in product(*interiors):
                assignment = ((0,), *interior, (0,))
                outcome, cells = _impose_cells(edges, modes, assignment, alphabet, states, blank)
                outcomes.append((assignment, outcome))
                if cells:
                    for mask in product((0, 1), repeat=len(modes)):
                        try:
                            layout = _compile_chain(codec, mask, modes, alphabet, assignment, edges, cells)
                        except ImageCapacityError as error:
                            capacity.append((assignment, mask, str(error)))
                        else:
                            layouts.append(layout)
        reports.append(CodecAnalysis(codec, None, cuts, edges, tuple(too_wide),
                                     tuple(outcomes), tuple(capacity)))
    return ChainSearch(tuple(reports), tuple(layouts))


def verify_chain_certificate(
    layout: ChainLayout,
    local_cell: Callable[[int, int, int, int, int, int], bool] | None = None,
    *,
    acquisition: Acquisition | None = None,
):
    """Check the supported transfers, table routing and exact compiler schedule.

    Each supplied edge imposes the local state and output on every mode.
    Provide the original acquisition to rederive that support and check
    round trips. An independent equation can check every logical cell.
    """
    if (not layout.modes or len(layout.mask) != len(layout.modes)
            or len(layout.vectors) != len(layout.modes)
            or any(bit not in (0, 1) for bit in layout.mask)
            or not layout.edges or len(layout.assignment) != len(layout.edges) + 1):
        return False
    states = len(layout.vectors[0])
    if states not in (1, 2):
        return False
    for layer in layout.assignment:
        if not layer or len(set(layer)) != len(layer) or any(not 0 <= q < states for q in layer):
            return False
    if layout.assignment[0] != (0,) or layout.assignment[-1] != (0,):
        return False
    if acquisition is not None:
        for row in acquisition.rows:
            for word in row:
                if layout.codec.decode(layout.codec.encode(word, acquisition.horizon)) != word:
                    return False
        cuts, edges = _cut_rows(acquisition.rows, layout.codec, acquisition.horizon)
        if layout.edges != edges or any(
            len(layer) != len(cut.classes) for layer, cut in zip(layout.assignment, cuts)
        ):
            return False
    alphabet = set(layout.alphabet)
    for depth, edges in enumerate(layout.edges):
        seen = {}
        for source, event, target in edges:
            if (not 0 <= source < len(layout.assignment[depth])
                    or not 0 <= target < len(layout.assignment[depth + 1])
                    or len(event) != 3 or not set(event) <= alphabet
                    or seen.setdefault((source, event), target) != target):
                return False
    outcome, cells = _impose_cells(layout.edges, layout.modes, layout.assignment,
                                   layout.alphabet, states, layout.codec.blank)
    if outcome != "fitted":
        return False
    expected = _compile_chain(layout.codec, layout.mask, layout.modes, layout.alphabet,
                              layout.assignment, layout.edges, cells)
    if layout != expected:
        return False
    if local_cell is not None:
        return all(local_cell(tag, q, a, b, *pair) for tag, q, a, b, pair in layout.logical_cells())
    return True


@dataclass(frozen=True)
class AxisClasses:
    symbols: tuple[tuple[int, ...], ...]
    residuals: tuple[frozenset[tuple[int, int]], ...]
    constants: tuple[int | None, ...]

    @property
    def can_exit(self):
        return None in self.constants and any(value is not None for value in self.constants)


def _axis_classes(block, axis):
    other = 1 - axis
    quotient = residual_quotient((key[axis], (key[other], answer)) for key, answer in block.items())
    constant = []
    for residual in quotient.residuals:
        answers = {answer for _, answer in residual}
        constant.append(next(iter(answers)) if len(answers) == 1 else None)
    order = sorted(range(len(constant)), key=lambda index: constant[index] is not None)
    return AxisClasses(tuple(quotient.classes[index] for index in order),
                       tuple(quotient.residuals[index] for index in order),
                       tuple(constant[index] for index in order))


def _table(cells):
    row_values, col_values = zip(*cells)
    row, col = min(row_values), min(col_values)
    return Table(row, col, tuple(tuple(
        cells.get((x, y)) for y in range(col, max(col_values) + 1)
    ) for x in range(row, max(row_values) + 1)))


def _axis_map(classes, option):
    if option == "R":
        return {symbol: (symbol, None) for group in classes.symbols for symbol in group}
    return {
        symbol: (index, classes.constants[index] if option == "E" else None)
        for index, group in enumerate(classes.symbols) for symbol in group
    }


def _decision_tables(block, classes, axes):
    maps = tuple(_axis_map(group, option) for group, option in zip(classes, axes))
    remainder = {}
    for (a, b), answer in block.items():
        row, early_a = maps[0][a]
        col, early_b = maps[1][b]
        early = early_a if early_a is not None else early_b
        if early is not None:
            if early != answer or (early_a is not None and early_b is not None and early_a != early_b):
                raise ValueError("constant class disagrees with an observed answer")
        elif remainder.setdefault((row, col), (answer, 0)) != (answer, 0):
            raise ValueError("axis quotient does not preserve an observed answer")
    order = tuple(sorted(
        (axis for axis in range(2) if axes[axis] != "R"),
        key=lambda axis: axes[axis] == "Q"
    ))
    return maps, remainder, order


@dataclass(frozen=True)
class DecisionLayout:
    tag: int
    depth: int
    axes: str | None
    keys: tuple[tuple[Word, int], ...]
    image: Image
    final_probe_pc: int | None
    unary_probe_pc: int | None
    early_exit_tests: tuple[int, ...]
    guard_pc: int
    entry_pc: int
    submit_pcs: tuple[int, ...]

    @property
    def register_readings(self):
        return ((2, "chain cursor"), (3, "first cue or class"),
                (4, "second cue or class"), (5, "decision symbol"))

    @property
    def exit_readings(self):
        return tuple((pc, "isolated Boolean spelling forced by the retained rows")
                     for pc in self.submit_pcs)


def _compile_decision(tag, depth, keys, axes, classes):
    root, mode, cursor, a, b, answer, scratch = map(Reg, range(7))
    zero, null = Lit(0), Lit(None)
    asm = _Assembler()
    tables = []
    unary_probe = final_probe = None
    early_tests = []
    submits = []
    asm.emit(Op.READ, mode, root)
    guard = len(asm.code)
    asm.emit(Op.EQ, mode, Lit(tag), "observe")
    asm.emit(Op.FAIL)
    entry = asm.mark("observe")
    if depth == 0:
        asm.emit(Op.ALLOC, scratch, Lit(keys[0][1]))
        submits.append(len(asm.code))
        asm.emit(Op.STOP, scratch)
    else:
        single = {(word[0], 0): (value, 0) for word, value in keys if len(word) == 1}
        block = {word: value for word, value in keys if len(word) == 2}
        asm.emit(Op.FOLLOW, cursor, root, FIELD_SLOTS[0])
        asm.emit(Op.READ, a, cursor)
        if block:
            asm.emit(Op.FOLLOW, cursor, cursor, NEXT)
            if single:
                asm.emit(Op.NE, cursor, null, "binary")
        if single:
            unary_probe = len(asm.code)
            asm.emit(Op.PROBE, len(tables), a, zero, answer, scratch)
            tables.append(_table(single))
            asm.emit(Op.ALLOC, scratch, answer)
            submits.append(len(asm.code))
            asm.emit(Op.STOP, scratch)
        if block:
            asm.mark("binary")
            asm.emit(Op.READ, b, cursor)
            maps, remainder, order = _decision_tables(block, classes, axes)
            for axis in order:
                cue = (a, b)[axis]
                projection = {(symbol, 0): (index, value if value is not None else 0)
                              for symbol, (index, value) in maps[axis].items()}
                asm.emit(Op.PROBE, len(tables), cue, zero, cue, answer)
                tables.append(_table(projection))
                if axes[axis] == "E":
                    for index, value in enumerate(classes[axis].constants):
                        if value is not None:
                            early_tests.append(len(asm.code))
                            asm.emit(Op.EQ, cue, Lit(index), "literal")
            final_probe = len(asm.code)
            asm.emit(Op.PROBE, len(tables), a, b, answer, scratch)
            tables.append(_table(remainder))
            asm.mark("literal")
            asm.emit(Op.ALLOC, scratch, answer)
            submits.append(len(asm.code))
            asm.emit(Op.STOP, scratch)
    image = Image(asm.instructions(), tuple(tables))
    return DecisionLayout(tag, depth, axes, keys, image, final_probe, unary_probe,
                          tuple(early_tests), guard, entry, tuple(submits))


@dataclass(frozen=True)
class DecisionSearch:
    depth: int | None
    keys: tuple[tuple[Word, int], ...]
    conflict: tuple[Word, Word] | None
    classes: tuple[AxisClasses, ...]
    layouts: tuple[DecisionLayout, ...]
    rejection: str | None = None

    @property
    def key_count(self):
        return len(self.keys)


def _truncated_keys(rows, depth):
    keys = {}
    for word, answer in rows:
        key = word[:depth]
        previous_word, previous_answer = keys.setdefault(key, (word, answer))
        if previous_answer != answer:
            return (), (previous_word, word)
    return tuple(sorted((key, answer) for key, (_, answer) in keys.items())), None


def acquire_decision(
    workload: Iterable[Word],
    accepts: Callable[[Word, int], bool],
) -> tuple[tuple[Word, int], ...]:
    """Acquire the forced decision literal using the offline acceptance test."""
    rows = []
    for word in workload:
        accepted = tuple(value for value in (NO, YES) if accepts(word, value))
        if len(accepted) != 1:
            raise AcquisitionError(f"decision requires one accepted literal for word {word}")
        rows.append((word, accepted[0]))
    if not rows:
        raise ValueError("cannot acquire an empty decision slice")
    return tuple(rows)


def fit_decision(rows: Iterable[tuple[Word, int]], tag: int):
    """Search the least sufficient prefix, then all surviving R/Q/E layouts."""
    if not 0 <= tag < MISS:
        raise ValueError("mode tag must be a public symbol")
    rows = tuple(rows)
    if not rows or any(not word or answer not in (NO, YES) for word, answer in rows):
        raise ValueError("expected a nonempty slice of words with Boolean answer symbols")
    if any(not 0 <= symbol < MISS for word, _ in rows for symbol in word):
        raise ValueError("word uses a reserved or out-of-range symbol")
    for depth in range(3):
        keys, conflict = _truncated_keys(rows, depth)
        if conflict is None:
            break
    else:
        return DecisionSearch(None, (), conflict, (), (), "two-symbol horizon is insufficient")
    single = tuple(word[0] for word, _ in keys if len(word) == 1)
    if single and max(single) - min(single) >= 16:
        return DecisionSearch(depth, keys, None, (), (), "unary span exceeds 16")
    block = {word: answer for word, answer in keys if len(word) == 2}
    if not block:
        layout = _compile_decision(tag, depth, keys, None, ())
        return DecisionSearch(depth, keys, None, (), (layout,))
    rows_axis, cols_axis = map(set, zip(*block))
    if len(block) != len(rows_axis) * len(cols_axis):
        return DecisionSearch(depth, keys, None, (), (), "binary support is not rectangular")
    if any(max(axis) - min(axis) >= 16 for axis in (rows_axis, cols_axis)):
        return DecisionSearch(depth, keys, None, (), (), "binary span exceeds 16")
    classes = tuple(_axis_classes(block, axis) for axis in range(2))
    options = tuple("RQE" if group.can_exit else "RQ" for group in classes)
    layouts = tuple(
        _compile_decision(tag, depth, keys, "".join(axes), classes)
        for axes in product(*options)
    )
    return DecisionSearch(depth, keys, None, classes, layouts)


def verify_decision_certificate(layout: DecisionLayout) -> bool:
    """Recheck the retained decision constraints and execute every key."""
    if (layout.depth not in (0, 1, 2) or not layout.keys
            or any(len(key) > layout.depth or (not key and layout.depth)
                   or answer not in (NO, YES) for key, answer in layout.keys)):
        return False
    block = {word: answer for word, answer in layout.keys if len(word) == 2}
    classes = tuple(_axis_classes(block, axis) for axis in range(2)) if block else ()
    if block:
        a, b = map(set, zip(*block))
        if len(block) != len(a) * len(b) or layout.axes is None or len(layout.axes) != 2:
            return False
        for axis, option in enumerate(layout.axes):
            if option not in ("R", "Q", "E") or (option == "E" and not classes[axis].can_exit):
                return False
    elif layout.axes is not None:
        return False
    try:
        expected = _compile_decision(layout.tag, layout.depth, layout.keys, layout.axes, classes)
    except (IndexError, ValueError):
        return False
    if expected != layout:
        return False
    machine = Machine(layout.image)
    for key, answer in layout.keys:
        # A depth-zero controller ignores the arbitrary displayed word.
        result = machine.run(render_words(layout.tag, (key or (0,),)), profile=True)
        if result.reason is not None or result.output != (answer,):
            return False
        if any(probe[-1] is None for probe in result.probes):
            return False
    return True


@dataclass(frozen=True)
class ReplaySummary:
    layout: ChainLayout | DecisionLayout
    tested: int
    correct: int
    peak_p: int
    peak_t: int
    total_ticks: int
    failure: str | None


def _valid_chain_transfers(layout, raw, result, sites):
    prompt = read_prompt(raw, 2)
    if prompt is None or result.output is None:
        return False
    mode_index = next(
        (index for index, mode in enumerate(layout.modes) if mode.tag == prompt.tag), None
    )
    if mode_index is None:
        return False
    length = max(map(len, prompt.words)) + 1
    if not 1 <= len(result.output) <= length or len(result.probes) != length:
        return False
    physical = prompt.words[::-1] if layout.mask[mode_index] else prompt.words
    streams = tuple(layout.codec.encode(word, length) for word in physical)
    emitted = layout.codec.encode(result.output, length)
    state = 0
    for (pc, table, a, b, pair), wanted_a, wanted_b, wanted_out in zip(
        result.probes, *streams, emitted
    ):
        tags, incoming = sites[pc]
        if prompt.tag not in tags or incoming != state or (a, b) != (wanted_a, wanted_b):
            return False
        if table != layout.vectors[mode_index][state] or pair is None or pair[0] != wanted_out:
            return False
        state = pair[1]
    return state == 0


def rank_replays(layouts, workload, accepts, *, budget=32768):
    """Replay every feasible image on each raw training input from blank paper.

    Workload items are raw graphs paired with arbitrary offline evidence.
    The acceptance callback receives the raw graph, output, and evidence.
    No such evidence is passed to the machine.
    """
    workload = tuple(workload)
    if not workload:
        raise ValueError("cannot rank images on an empty training workload")
    limits, skill_limits = _budget_limits(budget)
    summaries = []
    for layout in layouts:
        tested = correct = peak_p = peak_t = total = 0
        failure = None
        if layout.image.bits > skill_limits.bits:
            failure = "library budget exceeded"
        else:
            machine = Machine(layout.image, limits, skill_limits)
            sites = (
                {pc: (tags, state) for pc, tags, state in layout.probe_sites}
                if isinstance(layout, ChainLayout) else None
            )
            for raw, evidence in workload:
                result = machine.run(raw, profile=True)
                tested += 1
                peak_p = max(peak_p, result.paper)
                peak_t = max(peak_t, result.ticks)
                total += result.ticks
                if result.reason is not None:
                    failure = str(result.reason)
                elif any(probe[-1] is None for probe in result.probes):
                    failure = "unsupported probe"
                elif sites is not None and not _valid_chain_transfers(layout, raw, result, sites):
                    failure = "chain transfer violated its slice contract"
                elif not accepts(raw, result.output, evidence):
                    failure = "offline acceptance failed"
                else:
                    correct += 1
        summaries.append(ReplaySummary(layout, tested, correct, peak_p, peak_t, total, failure))
    return tuple(summaries)


def _budget_limits(budget):
    if type(budget) is not int or budget < 0:
        raise ValueError("storage budget must be a nonnegative bit count")
    return Limits(bits=min(budget, Limits().bits)), SkillLimits(bits=min(budget, SkillLimits().bits))


def winner(replays: Iterable[ReplaySummary], budget=32768):
    _, skill_limits = _budget_limits(budget)
    feasible = (
        replay for replay in replays
        if replay.failure is None and replay.tested == replay.correct
        and replay.layout.image.bits <= skill_limits.bits
    )
    return min(feasible, key=lambda replay: (replay.total_ticks, replay.layout.image.bits), default=None)
