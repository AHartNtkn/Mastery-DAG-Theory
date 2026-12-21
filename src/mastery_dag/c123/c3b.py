"""C3b column-path and orbit discovery, lowered to calibrated C2 images."""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product

from . import c1, c3a
from .c1 import DECIMAL, FIELD_SLOTS, NEXT, NO, PRIME_TAG, YES, Word
from .c2 import Image, Lit, Op, Reg, SkillLimits, Table

MUL_TAG = 24
Pair = tuple[int, int]


def _shortlex(word: Word) -> tuple[int, Word]:
    return len(word), word


def mul_slice(width: int, notation: c1.DecimalFormat = DECIMAL):
    """The full canonical rectangle of the requested width."""
    if type(width) is not int or width < 1:
        raise ValueError("Mul requires a positive width")
    words = tuple(notation.word(value) for value in range(10 ** width))
    for x, y in product(words, repeat=2):
        yield c1.Prompt(MUL_TAG, (x, y))


@dataclass(frozen=True)
class MulVerifier:
    """Offline C1 Unique contract for the printed Mul template."""

    width: int
    notation: c1.DecimalFormat = DECIMAL

    def __post_init__(self):
        if type(self.width) is not int or self.width < 1:
            raise ValueError("Mul requires a positive width")

    def _givens(self, prompt: c1.Prompt | None) -> tuple[int, int] | None:
        if prompt is None or prompt.tag != MUL_TAG or len(prompt.words) != 2:
            return None
        x, y = prompt.words
        if max(len(x), len(y)) > self.width:
            return None
        first, second = self.notation.value(x), self.notation.value(y)
        if first is None or second is None:
            return None
        return first, second

    def eligible(self, raw: c1.Incidence) -> bool:
        return self._givens(c1.read_prompt(raw, 2)) is not None

    def expected(self, prompt: c1.Prompt | None) -> Word | None:
        givens = self._givens(prompt)
        if givens is None:
            return None
        x, y = givens
        return self.notation.word(x * y)

    def expected_raw(self, raw: c1.Incidence) -> Word | None:
        return self.expected(c1.read_prompt(raw, 2))

    def accepts_prompt(self, prompt: c1.Prompt | None,
                       answer: c1.Incidence | Word | None) -> bool:
        expected = self.expected(prompt)
        return expected is not None and c1._answer_word(answer) == expected

    def accepts(self, raw: c1.Incidence, answer: c1.Incidence | Word | None) -> bool:
        return self.accepts_prompt(c1.read_prompt(raw, 2), answer)


def prepare_add(notation: c1.DecimalFormat = DECIMAL) -> c3a.ChainLayout:
    """Refit the frozen C3a cue routing on C1's width-two forward rows."""
    forward = c1.ADD_MODES[0]
    verifier = c1.AddVerifier(2, forward, notation)
    rows = []
    for prompt in c1.add_slice(2, forward, notation):
        answer = verifier.expected(prompt)
        if answer is None:
            raise ValueError("C1 Add slice contains a prompt without a unique answer")
        rows.append((*prompt.words, answer))
    acquisition = c3a.Acquisition(
        tuple(sorted(rows)), 3, 3, (0,) * len(c1.ADD_MODES), len(rows),
    )
    modes = tuple(c3a.ChainMode(mode.tag, mode.ports[:2], mode.ports[2])
                  for mode in c1.ADD_MODES)
    layouts = c3a.fit_chain(acquisition, modes, notation.alphabet).layouts
    matches = tuple(layout for layout in layouts if layout.mask == (0, 0, 1))
    if len(matches) != 1 or not c3a.verify_chain_certificate(
        matches[0], acquisition=acquisition,
    ):
        raise ValueError("could not reconstruct the frozen C3a Add layout")
    return matches[0]


@dataclass(frozen=True)
class _WordAction:
    codec: c3a.Codec
    tables: tuple[Table, Table]

    def run(self, first: Word, second: Word, *, width: int | None = None) -> Word | None:
        codec = self.codec
        capped = width is not None
        if width is None:
            width = max(len(first), len(second)) + 1
        out = []
        state = 0
        for a, b in zip(codec.encode(first, width), codec.encode(second, width)):
            table = self.tables[state]
            symbol, state = table.rows[a - table.row_origin][b - table.col_origin]
            out.append(symbol)
        if state != 0:
            return None
        return tuple(out) if capped else codec.decode(tuple(out))


def _certified_actions(layout: c3a.ChainLayout, notation: c1.DecimalFormat,
                       count: int) -> tuple[_WordAction, ...]:
    """Check the local arithmetic extension certificate before using the maps."""
    if (layout.alphabet != notation.alphabet
            or layout.codec != c3a.Codec(True, notation.digits[0])):
        raise ValueError("C3b requires the certified reverse decimal Add codec")

    selected = c1.ADD_MODES[:count]
    tags = {mode.tag for mode in selected}

    def local_cell(tag, state, a, b, out, next_state):
        if tag not in tags:
            return True
        a, b, out = (notation.value((symbol,)) for symbol in (a, b, out))
        if tag == c1.ADD_MODES[0].tag:
            return a + b + state == out + 10 * next_state
        return b - a - state == out - 10 * next_state

    if not c3a.verify_chain_certificate(layout, local_cell):
        raise ValueError("C3a cell or routing certificate failed")
    actions = []
    for mode in selected:
        index = next((i for i, entry in enumerate(layout.modes) if entry.tag == mode.tag), None)
        if (index is None or layout.modes[index].given_ports != mode.ports[:2]
                or layout.modes[index].open_port != mode.ports[2]
                or layout.mask[index] != 0 or len(layout.vectors[index]) != 2):
            raise ValueError("expected ordered two-state C3a descriptors")
        actions.append(_WordAction(layout.codec, tuple(
            layout.image.tables[table] for table in layout.vectors[index]
        )))
    return tuple(actions)


@dataclass(frozen=True)
class ColumnAction:
    """One application of the frozen forward map to a column member."""

    current_first: bool
    literal: int | None  # None denotes the other prompt field.


@dataclass(frozen=True)
class ColumnFold:
    driver: int  # Index of the printed field to fold.
    reverse: bool
    seed: Word
    insertion: tuple[str, int] | None
    paths: tuple[tuple[int, tuple[ColumnAction, ...]], ...]


@dataclass(frozen=True)
class MulDiscovery:
    fit: ColumnFold
    prepared: Image
    iterated: Image
    interned: Image
    action_vectors: int
    edges: int
    folds_tested: int
    matches: int
    row_comparisons: int
    answer_tests: int


def _column_folds(rows: tuple[c3a.Row, ...], forward: _WordAction,
                  alphabet: tuple[int, ...]):
    actions = tuple(ColumnAction(first, literal) for first, literal in
                    product((True, False), (None, *alphabet)))

    def apply(action, value, other):
        argument = other if action.literal is None else (action.literal,)
        if action.current_first:
            return forward.run(value, argument)
        return forward.run(argument, value)

    first_fit = None
    vectors = edges = folds = matches = comparisons = 0
    for driver in (1, 0):
        columns = defaultdict(dict)
        for left, right, answer in rows:
            v, x = (right, left) if driver == 1 else (left, right)
            columns[v][x] = answer
        other_words = next(iter(columns.values())).keys()
        if any(column.keys() != other_words for column in columns.values()):
            raise ValueError("column discovery requires a full finite rectangle")
        others = tuple(sorted(other_words, key=_shortlex))
        if any((letter,) not in columns for letter in alphabet):
            raise ValueError("every letter needs a one-symbol driver column")
        vectors_by_letter = {
            letter: tuple(columns[letter,][x] for x in others) for letter in alphabet
        }
        targets = defaultdict(list)
        graph = defaultdict(list)
        for letter, vector in vectors_by_letter.items():
            targets[vector].append(letter)
        for letter, action in product(alphabet, actions):
            vector = tuple(apply(action, value, x)
                           for x, value in zip(others, vectors_by_letter[letter]))
            vectors += 1
            for target in targets.get(vector, ()):
                graph[letter].append((target, action))
                edges += 1

        for root, values in vectors_by_letter.items():
            if any(value != values[0] for value in values):
                continue
            paths = {root: ()}
            pending = deque([root])
            while pending:
                source = pending.popleft()
                for target, action in graph[source]:
                    if target not in paths:
                        paths[target] = (*paths[source], action)
                        pending.append(target)
            if len(paths) != len(alphabet):
                continue
            insertions = (None, *((end, a) for end, a in product(("left", "right"), alphabet)))
            drivers = sorted((v for v in columns if len(v) > 1), key=_shortlex)
            for reverse in (False, True):
                extensions = tuple(
                    ((v[1:], v[0]) if reverse else (v[:-1], v[-1]), v) for v in drivers
                )
                for insertion in insertions:
                    folds += 1
                    consistent = True
                    for (prior, letter), v in extensions:
                        if prior not in columns:
                            consistent = False
                            break
                        for x in others:
                            comparisons += 1
                            value = columns[prior][x]
                            if insertion:
                                end, a = insertion
                                word = (a, *value) if end == "left" else (*value, a)
                                value = forward.codec.decode(forward.codec.encode(word, len(word)))
                            for action in paths[letter]:
                                value = apply(action, value, x)
                                if value is None:
                                    break
                            if value != columns[v][x]:
                                consistent = False
                                break
                        if not consistent:
                            break
                    if consistent:
                        matches += 1
                        if first_fit is None:
                            first_fit = ColumnFold(driver, reverse, values[0], insertion,
                                                   tuple(sorted(paths.items())))
    if first_fit is None:
        raise ValueError("no fitted column fold")
    return first_fit, vectors, edges, folds, matches, comparisons


def _table(cells: dict[tuple[int, int], Pair]) -> Table:
    min_row = min(a for a, _ in cells)
    max_row = max(a for a, _ in cells)
    min_col = min(b for _, b in cells)
    max_col = max(b for _, b in cells)
    return Table(min_row, min_col, tuple(tuple(cells.get((a, b))
                                              for b in range(min_col, max_col + 1))
                                        for a in range(min_row, max_row + 1)))


def _column_implementations(forward: _WordAction, alphabet: tuple[int, ...]):
    columns = {(q, b): tuple(table.rows[a - table.row_origin][b - table.col_origin]
                             for a in alphabet)
               for q, table in enumerate(forward.tables) for b in alphabet}
    distinct = tuple(dict.fromkeys(columns.values()))
    origin = tuple((a, 0) for a in alphabet)

    def search(path, remaining, step):
        if not remaining:
            return path, step
        for column in remaining:
            extended = dict(step)
            if all(extended.setdefault(pair, target) == target
                   for pair, target in zip(path[-1], column)):
                found = search((*path, column),
                               tuple(other for other in remaining if other != column),
                               extended)
                if found is not None:
                    return found
        return None

    if origin not in distinct:
        raise ValueError("forward columns lack an identity")
    found = search((origin,), tuple(column for column in distinct if column != origin), {})
    if found is None:
        raise ValueError("forward columns cannot be generated by one pair action")
    path, step = found
    for position, column in enumerate(path):
        generated = origin
        for _ in range(position):
            generated = tuple(step[pair] for pair in generated)
        if generated != column:
            raise ValueError("iterated pair action failed reconstruction")
    iterated = (
        _table({key: (path.index(column), 0) for key, column in columns.items()}),
        _table({(i, 0): (i - 1, 0) for i in range(1, len(path))}),
        _table(step),
    )
    interned = (
        _table({key: (distinct.index(column), 0) for key, column in columns.items()}),
        _table({(a, i): pair for i, column in enumerate(distinct)
                for a, pair in zip(alphabet, column)}),
    )
    return iterated, interned


def _checked_image(asm: c3a._Assembler, tables: tuple[Table, ...]) -> Image:
    image = Image(asm.instructions(), tables)
    if image.bits > SkillLimits().bits:
        raise ValueError("compiled C3b image exceeds the C2 skill budget")
    return image


def _compile_mul(fold: ColumnFold, forward: _WordAction, alphabet: tuple[int, ...]):
    paths = dict(fold.paths)
    ids = {path: letter for letter, path in paths.items()}
    if (fold.reverse or len(fold.seed) != 1 or fold.driver not in (0, 1)
            or fold.insertion is not None and fold.insertion[0] != "right"
            or len(ids) != len(paths) or () not in ids
            or any(action != ColumnAction(True, None) for path in ids for action in path)
            or any(path and path[1:] not in ids for path in ids)):
        raise ValueError("fitted column fold is outside the supported C2 fragment")
    blank = Lit(forward.codec.blank)
    suffix = _table({(letter, 0): (ids[path[1:]], 0) for letter, path in paths.items()})
    iterated, interned = _column_implementations(forward, alphabet)

    def compile_variant(variant, tables):
        root, x, driver, accum, path, left, right, previous = map(Reg, range(8))
        a, b, state, ret, scratch = map(Reg, range(8, 13))
        null = Lit(None)
        asm = c3a._Assembler()
        emit = asm.emit

        emit(Op.READ, scratch, root)
        emit(Op.NE, scratch, Lit(MUL_TAG), "fail")
        emit(Op.FOLLOW, left, root, FIELD_SLOTS[1 - fold.driver])
        emit(Op.FOLLOW, driver, root, FIELD_SLOTS[fold.driver])
        asm.mark("reverse_x")
        emit(Op.EQ, left, null, "seed")
        emit(Op.READ, a, left)
        emit(Op.ALLOC, scratch, a)
        emit(Op.LINK, scratch, NEXT, x)
        emit(Op.COPY, x, scratch)
        emit(Op.FOLLOW, left, left, NEXT)
        emit(Op.JUMP, "reverse_x")
        asm.mark("seed")
        emit(Op.ALLOC, accum, Lit(fold.seed[0]))
        if fold.insertion is not None:
            emit(Op.JUMP, "digit")
        asm.mark("next_digit")
        if fold.insertion is not None:
            emit(Op.ALLOC, scratch, Lit(fold.insertion[1]))
            emit(Op.LINK, scratch, NEXT, accum)
            emit(Op.COPY, accum, scratch)
        asm.mark("digit")
        emit(Op.READ, path, driver)
        emit(Op.FOLLOW, driver, driver, NEXT)
        asm.mark("path")
        emit(Op.EQ, path, Lit(ids[()]), "advance_digit")
        emit(Op.PROBE, len(tables), path, Lit(0), path, scratch)
        emit(Op.CALL, ret, "add")
        emit(Op.JUMP, "path")
        asm.mark("advance_digit")
        emit(Op.NE, driver, null, "next_digit")

        emit(Op.COPY, left, Reg(14))  # This register holds null throughout.
        asm.mark("reverse_answer")
        emit(Op.FOLLOW, scratch, accum, NEXT)
        emit(Op.LINK, accum, NEXT, left)
        emit(Op.COPY, left, accum)
        emit(Op.COPY, accum, scratch)
        emit(Op.NE, accum, null, "reverse_answer")
        asm.mark("trim")
        emit(Op.READ, scratch, left)
        emit(Op.NE, scratch, blank, "stop")
        emit(Op.FOLLOW, scratch, left, NEXT)
        emit(Op.EQ, scratch, null, "stop")
        emit(Op.COPY, left, scratch)
        emit(Op.JUMP, "trim")
        asm.mark("stop")
        emit(Op.STOP, left)
        asm.mark("fail")
        emit(Op.FAIL)

        asm.mark("add")
        emit(Op.COPY, left, accum)
        emit(Op.COPY, right, x)
        emit(Op.COPY, state, Lit(0))
        asm.mark("column")
        emit(Op.NE, left, null, "cues")
        emit(Op.NE, right, null, "extend")
        emit(Op.EQ, state, Lit(0), "return")
        asm.mark("extend")
        emit(Op.ALLOC, left, blank)
        emit(Op.LINK, previous, NEXT, left)
        asm.mark("cues")
        emit(Op.READ, a, left)
        emit(Op.COPY, b, blank)
        emit(Op.EQ, right, null, "transition")
        emit(Op.READ, b, right)
        emit(Op.FOLLOW, right, right, NEXT)
        asm.mark("transition")
        if variant == "prepared":
            emit(Op.EQ, state, Lit(0), "zero")
            emit(Op.PROBE, 1, a, b, a, state)
            emit(Op.JUMP, "write")
            asm.mark("zero")
            emit(Op.PROBE, 0, a, b, a, state)
        else:
            emit(Op.PROBE, 0, state, b, b, scratch)
            if variant == "iterated":
                emit(Op.COPY, state, Lit(0))
                asm.mark("iterate")
                emit(Op.EQ, b, Lit(0), "write")
                emit(Op.PROBE, 1, b, Lit(0), b, scratch)
                emit(Op.PROBE, 2, a, state, a, state)
                emit(Op.JUMP, "iterate")
            else:
                emit(Op.PROBE, 1, a, b, a, state)
        asm.mark("write")
        emit(Op.RELABEL, left, a)
        emit(Op.COPY, previous, left)
        emit(Op.FOLLOW, left, left, NEXT)
        emit(Op.JUMP, "column")
        asm.mark("return")
        emit(Op.RETURN, ret)
        return _checked_image(asm, (*tables, suffix))

    return (compile_variant("prepared", forward.tables),
            compile_variant("iterated", iterated),
            compile_variant("interned", interned))


def discover_mul(add_layout: c3a.ChainLayout,
                 notation: c1.DecimalFormat = DECIMAL) -> MulDiscovery:
    """Fit on the width-two rectangle and compile all three Mul realizations."""
    forward, = _certified_actions(add_layout, notation, 1)
    verifier = MulVerifier(2, notation)
    candidates = tuple(notation.shortlex(4))
    # A C1 Unique verifier supplies the canonical accepted word. Search the
    # frozen shortlex enumeration for it to account for each candidate tested.
    rows = []
    tests = 0
    for prompt in mul_slice(2, notation):
        index = candidates.index(verifier.expected(prompt))
        tests += index + 1
        rows.append((*prompt.words, candidates[index]))
    fit, *diagnostics = _column_folds(tuple(rows), forward, notation.alphabet)
    # A printed prefix v preserves the value x*v under blank insertion and
    # successive additions. Check its premises against the selected fit.
    if (fit.seed != (notation.digits[0],)
            or fit.insertion != ("right", notation.digits[0])
            or any(len(path) != notation.value((letter,)) for letter, path in fit.paths)):
        raise ValueError("Mul transfer invariant does not follow from the fitted controller")
    return MulDiscovery(fit, *_compile_mul(fit, forward, notation.alphabet), *diagnostics, tests)


@dataclass(frozen=True)
class DecisionAtom:
    operation: str | None  # None denotes equality.
    parameter: Word | None
    fixed_first: bool
    destination: Word
    support: frozenset[Word]

    @property
    def syntax_cost(self):
        if self.parameter is None:
            return len(self.destination)
        return 1 + len(self.parameter) + len(self.destination)


@dataclass(frozen=True)
class PrimeDiscovery:
    """Frozen Prime controller for canonical inputs of at most three columns."""

    atoms: tuple[DecisionAtom, ...]
    inverse: Image
    scan: Image
    tested_maps: int
    cyclic_maps: int
    orbit_atoms: int
    pure_atoms: tuple[int, int]  # NO, YES
    distinct_supports: tuple[int, int]
    cover_costs: tuple[int, int]


def _acyclic(successors: tuple[int, ...]) -> bool:
    # A completed path can be reused; a path meeting its own marker is cyclic.
    seen = [0] * len(successors)
    for vertex in range(len(successors)):
        marker = vertex + 1
        cursor = vertex
        while cursor >= 0 and seen[cursor] == 0:
            seen[cursor] = marker
            cursor = successors[cursor]
        if cursor >= 0 and seen[cursor] == marker:
            return False
    return True


@dataclass(frozen=True)
class _OrbitCandidate:
    operation: str | None
    parameter: Word | None
    fixed_first: bool
    destination: Word
    support: int

    @property
    def syntax_cost(self):
        if self.parameter is None:
            return len(self.destination)
        return 1 + len(self.parameter) + len(self.destination)

    def atom(self, words):
        return DecisionAtom(self.operation, self.parameter, self.fixed_first,
                            self.destination, frozenset(word for i, word in enumerate(words)
                                                        if self.support & (1 << i)))


def _cover(candidates: tuple[_OrbitCandidate, ...], remaining: int):
    chosen = []
    while remaining:
        best = None
        best_gain = best_cost = best_size = 0
        for candidate in candidates:
            gain = (candidate.support & remaining).bit_count()
            if not gain:
                continue
            cost = candidate.syntax_cost
            size = candidate.support.bit_count()
            score = gain * best_cost - best_gain * cost
            if best is None or score > 0 or (score == 0 and size > best_size):
                best, best_gain, best_cost, best_size = candidate, gain, cost, size
        if best is None:
            raise ValueError("decision rows are not covered by the pure atoms")
        chosen.append(best)
        remaining &= ~best.support
    return tuple(chosen)


def _orbit_cover(rows: tuple[tuple[Word, int], ...], forward: _WordAction,
                 inverse: _WordAction, alphabet: tuple[int, ...]):
    words = tuple(sorted((word for word, _ in rows), key=_shortlex))
    width = max(map(len, words))
    codec = forward.codec
    box = tuple(product(alphabet, repeat=width))
    index = {state: i for i, state in enumerate(box)}
    observed = tuple(index[codec.encode(word, width)] for word in words)
    if len(set(observed)) != len(words):
        raise ValueError("decision training words do not have injective padding")
    candidates = [_OrbitCandidate(None, None, False, word, 1 << i)
                  for i, word in enumerate(words)]
    tested = cyclic = orbits = 0
    for name, action in (("forward", forward), ("inverse", inverse)):
        for fixed_first, parameter in product((False, True), words):
            successors = []
            for state in box:
                variable = state[::-1]
                operands = (parameter, variable) if fixed_first else (variable, parameter)
                result = action.run(*operands, width=width)
                successors.append(index[result] if result is not None else -1)
            tested += 1
            if not _acyclic(tuple(successors)):
                cyclic += 1
                continue
            support = [0] * len(box)
            for i, start in enumerate(observed):
                cursor = successors[start]
                while cursor >= 0:
                    support[cursor] |= 1 << i
                    cursor = successors[cursor]
            for word, target in zip(words, observed):
                candidates.append(_OrbitCandidate(name, parameter, fixed_first, word,
                                                  support[target]))
                orbits += 1
    labels = dict(rows)
    pure = []
    choices = []
    costs = []
    for answer in (NO, YES):
        wanted = sum(1 << i for i, word in enumerate(words) if labels[word] == answer)
        eligible = tuple(atom for atom in candidates
                         if atom.support and atom.support & wanted == atom.support)
        choice = _cover(eligible, wanted)
        pure.append(eligible)
        choices.append(choice)
        costs.append(sum(atom.syntax_cost for atom in choice))
    if costs[0] > costs[1]:
        raise ValueError("positive cover wins and is outside the verified Prime fragment")
    atoms = tuple(atom.atom(words) for atom in choices[0])
    return (atoms, tested, cyclic, orbits, tuple(map(len, pure)),
            tuple(len({atom.support for atom in group}) for group in pure), tuple(costs))


def _compile_prime(atoms: tuple[DecisionAtom, ...], forward: _WordAction,
                   inverse: _WordAction, alphabet: tuple[int, ...]):
    blank_symbol = inverse.codec.blank
    blank = Lit(blank_symbol)
    equalities = tuple(atom.destination for atom in atoms if atom.operation is None)
    orbits = tuple(atom for atom in atoms if atom.operation is not None)
    if any(not 1 <= len(word) <= 3 for word in equalities):
        raise ValueError("Prime compiler supports at most three columns")
    if any(atom.operation != "inverse" or not atom.fixed_first
           or atom.parameter != atom.destination or len(atom.destination) != 1
           for atom in orbits):
        raise ValueError("fitted orbit is outside the supported C2 fragment")
    identity = inverse.tables[0]
    if any(identity.rows[blank_symbol - identity.row_origin][a - identity.col_origin] != (a, 0)
           for a in alphabet):
        raise ValueError("inverse high-column skip needs the blank identity")
    for fwd, inv in zip(forward.tables, inverse.tables):
        for a in alphabet:
            row = fwd.rows[a - fwd.row_origin]
            if {pair[0] for pair in row} != set(alphabet):
                raise ValueError("forward scan requires permutation rows")
            for z, (u, carry) in zip(alphabet, inv.rows[a - inv.row_origin]):
                if row[u - fwd.col_origin] != (z, carry):
                    raise ValueError("forward scan does not recover the inverse entry")

    def compile_variant(scan):
        root, low, middle, high, parameter = map(Reg, range(5))
        current = tuple(map(Reg, (6, 7, 8)))
        state, left, residue, zero, result, scan_ret, orbit_ret = map(Reg, range(9, 16))
        asm = c3a._Assembler()
        emit = asm.emit
        emit(Op.READ, result, root)
        emit(Op.NE, result, Lit(PRIME_TAG), "fail")
        emit(Op.FOLLOW, parameter, root, FIELD_SLOTS[0])
        for saved in (low, middle, high):
            emit(Op.COPY, saved, blank)
        asm.mark("read")
        emit(Op.EQ, parameter, Lit(None), "tests")
        emit(Op.COPY, high, middle)
        emit(Op.COPY, middle, low)
        emit(Op.READ, low, parameter)
        emit(Op.FOLLOW, parameter, parameter, NEXT)
        emit(Op.JUMP, "read")
        asm.mark("tests")
        for index, word in enumerate(equalities):
            end = f"equality_miss_{index}"
            for saved, symbol in zip((low, middle, high), inverse.codec.encode(word, 3)):
                emit(Op.NE, saved, Lit(symbol), end)
            emit(Op.JUMP, "no")
            asm.mark(end)
        for atom in orbits:
            emit(Op.COPY, parameter, Lit(atom.destination[0]))
            emit(Op.CALL, orbit_ret, "orbit")
            emit(Op.EQ, result, Lit(YES), "no")
        emit(Op.ALLOC, result, Lit(YES))
        emit(Op.STOP, result)
        asm.mark("no")
        emit(Op.ALLOC, result, Lit(NO))
        emit(Op.STOP, result)
        asm.mark("fail")
        emit(Op.FAIL)

        def inverse_probe(q, a, z):
            if scan:
                emit(Op.COPY, left, a)
                emit(Op.COPY, residue, z)
                emit(Op.CALL, scan_ret, f"scan_{q}")
                emit(Op.COPY, z, root)
            else:
                emit(Op.PROBE, 2 + q, a, z, z, state)

        asm.mark("orbit")
        emit(Op.COPY, zero, blank)
        for active, saved in zip(current, (low, middle, high)):
            emit(Op.COPY, active, saved)
        asm.mark("step")
        inverse_probe(0, parameter, current[0])
        emit(Op.EQ, state, Lit(0), "compare")
        inverse_probe(1, zero, current[1])
        emit(Op.EQ, state, Lit(0), "compare")
        inverse_probe(1, zero, current[2])
        emit(Op.NE, state, Lit(0), "miss")
        asm.mark("compare")
        for active, cue in zip(current, (parameter, zero, zero)):
            emit(Op.NE, active, cue, "step")
        emit(Op.COPY, result, Lit(YES))
        emit(Op.RETURN, orbit_ret)
        asm.mark("miss")
        emit(Op.COPY, result, Lit(NO))
        emit(Op.RETURN, orbit_ret)

        if scan:
            for q in (0, 1):
                asm.mark(f"scan_{q}")
                for symbol in alphabet:
                    emit(Op.PROBE, q, left, Lit(symbol), root, state)
                    emit(Op.EQ, root, residue, f"found_{symbol}")
                emit(Op.JUMP, "fail")
            for symbol in alphabet:
                asm.mark(f"found_{symbol}")
                emit(Op.COPY, root, Lit(symbol))
                emit(Op.RETURN, scan_ret)
        return _checked_image(asm, forward.tables if scan else
                              (*forward.tables, *inverse.tables))

    return compile_variant(False), compile_variant(True)


def discover_prime(add_layout: c3a.ChainLayout,
                   notation: c1.DecimalFormat = DECIMAL) -> PrimeDiscovery:
    """Fit on 0..100 using learned action graphs over the width-three box."""
    forward, inverse = _certified_actions(add_layout, notation, 2)
    verifier = c1.PrimeVerifier(100, notation)
    rows = c3a.acquire_decision(
        (prompt.words[0] for prompt in c1.prime_slice(100, notation)),
        lambda word, answer: verifier.accepts_prompt(c1.Prompt(PRIME_TAG, (word,)), (answer,)),
    )
    atoms, *diagnostics = _orbit_cover(rows, forward, inverse, notation.alphabet)
    return PrimeDiscovery(atoms, *_compile_prime(atoms, forward, inverse, notation.alphabet),
                          *diagnostics)
