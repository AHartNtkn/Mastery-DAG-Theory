"""Public incidence and offline C1 slices for Add and Prime."""

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from itertools import product
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .c2 import Machine, Replay

Word = tuple[int, ...]
NO, YES = 10, 11
PRIME_TAG = 23
FIELD_SLOTS = (0, 1)
NEXT = 2


@dataclass(frozen=True, slots=True)
class Vocabulary:
    """Finite label, slot, and entry alphabets for a public medium."""

    labels: frozenset[int]
    slots: tuple[str, ...]
    entries: tuple[str, ...]

    def __post_init__(self):
        if (type(self.labels) is not frozenset or not self.labels
                or any(type(label) is not int for label in self.labels)):
            raise ValueError("labels must be a nonempty frozen set of integer symbols")
        for names in (self.slots, self.entries):
            if (type(names) is not tuple or any(type(name) is not str for name in names)
                    or len(set(names)) != len(names)):
                raise ValueError("slot and entry names must be distinct strings")


PUBLIC = Vocabulary(
    frozenset(range(127)),
    ("first", "second", "next", "slot3", "slot4", "slot5", "slot6", "slot7"),
    ("root",),
)
EMPTY_SLOTS = (None,) * len(PUBLIC.slots)


@dataclass(frozen=True, slots=True)
class Incidence:
    """An immutable, reachable labelled graph. Indices are renderer data."""

    labels: tuple[int, ...]
    links: tuple[tuple[int | None, ...], ...]
    entries: tuple[int, ...]
    vocabulary: Vocabulary = PUBLIC

    def __post_init__(self):
        size = len(self.labels)
        if (type(self.labels) is not tuple or type(self.links) is not tuple
                or type(self.entries) is not tuple):
            raise ValueError("incidence storage must be immutable tuples")
        if len(self.links) != size or len(self.entries) != len(self.vocabulary.entries):
            raise ValueError("each occurrence and entry must have its declared structure")
        if any(type(node) is not int or not 0 <= node < size for node in self.entries):
            raise ValueError("entry outside the incidence structure")
        alphabet = self.vocabulary.labels
        slots = len(self.vocabulary.slots)
        reached = set(self.entries)
        pending = list(reached)
        while pending:
            current = pending.pop()
            label = self.labels[current]
            if type(label) is not int or label not in alphabet:
                raise ValueError("label outside the public alphabet")
            row = self.links[current]
            if type(row) is not tuple or len(row) != slots:
                raise ValueError("occurrence does not have exactly the declared slots")
            for target in row:
                if target is None:
                    continue
                if type(target) is not int or not 0 <= target < size:
                    raise ValueError("link outside the incidence structure")
                if target not in reached:
                    reached.add(target)
                    pending.append(target)
        if len(reached) != size:
            raise ValueError("every occurrence must be reachable from an entry")


class Handle:
    """An occurrence identity supporting equality and no numeric operations."""

    __slots__ = ()
    __hash__ = None

    def __repr__(self):
        return "<occurrence>"


class PublicAccess:
    """Read-only local access to an incidence structure via opaque handles."""

    __slots__ = ("_graph", "_nodes", "_handles")

    def __init__(self, graph: Incidence):
        self._graph = graph
        self._nodes: dict[int, int] = {}
        self._handles: dict[int, Handle] = {}

    def _expose(self, node: int) -> Handle:
        if node not in self._handles:
            handle = Handle()
            self._handles[node] = handle
            self._nodes[id(handle)] = node
        return self._handles[node]

    def entry(self, name: str) -> Handle:
        return self._expose(self._graph.entries[self._graph.vocabulary.entries.index(name)])

    def read(self, handle: Handle) -> int:
        return self._graph.labels[self._nodes[id(handle)]]

    def follow(self, handle: Handle, slot: str) -> Handle | None:
        column = self._graph.vocabulary.slots.index(slot)
        target = self._graph.links[self._nodes[id(handle)]][column]
        return None if target is None else self._expose(target)


def _chain_nodes(graph: Incidence, start: int | None, successor: int,
                 seen: set[int]) -> Word | None:
    labels = []
    while start is not None:
        if start in seen:
            return None
        seen.add(start)
        links = graph.links[start]
        if any(target is not None for slot, target in enumerate(links) if slot != successor):
            return None
        labels.append(graph.labels[start])
        start = links[successor]
    return tuple(labels) if labels else None


@dataclass(frozen=True, slots=True)
class WordFormat:
    """A nonempty successor chain with no additional reachable marks."""

    successor: str = "next"

    def read(self, graph: Incidence) -> Word | None:
        if len(graph.entries) != 1 or self.successor not in graph.vocabulary.slots:
            return None
        return _chain_nodes(graph, graph.entries[0], graph.vocabulary.slots.index(self.successor), set())


SUCCESSOR_WORD = WordFormat()


def _answer_word(answer: Incidence | Word | None) -> Word | None:
    if isinstance(answer, Incidence):
        return SUCCESSOR_WORD.read(answer)
    return answer


@dataclass(frozen=True, slots=True)
class DecimalFormat:
    """Canonical decimal words with an explicit spelling for each digit."""

    digits: tuple[int, ...] = tuple(range(10))
    alphabet: tuple[int, ...] = field(init=False)
    _values: tuple[int, ...] = field(init=False, repr=False)

    def __post_init__(self):
        if (type(self.digits) is not tuple or len(self.digits) != 10 or len(set(self.digits)) != 10
                or any(type(symbol) is not int or symbol not in PUBLIC.labels for symbol in self.digits)):
            raise ValueError("ten distinct displayed symbols are required")
        values = [-1] * 127
        for digit, symbol in enumerate(self.digits):
            values[symbol] = digit
        object.__setattr__(self, "alphabet", tuple(sorted(self.digits)))
        object.__setattr__(self, "_values", tuple(values))

    def word(self, value: int) -> Word:
        if type(value) is not int or value < 0:
            raise ValueError("decimal notation represents nonnegative integers")
        little_end = []
        while value >= 10:
            value, digit = divmod(value, 10)
            little_end.append(self.digits[digit])
        little_end.append(self.digits[value])
        return tuple(reversed(little_end))

    def value(self, spelling: Word | None) -> int | None:
        if not spelling or (len(spelling) > 1 and spelling[0] == self.digits[0]):
            return None
        value = 0
        for symbol in spelling:
            if type(symbol) is not int or not 0 <= symbol < len(self._values):
                return None
            digit = self._values[symbol]
            if digit == -1:
                return None
            value = 10 * value + digit
        return value

    def shortlex(self, width: int) -> Iterator[Word]:
        for size in range(1, width + 1):
            for spelling in product(self.alphabet, repeat=size):
                if size == 1 or spelling[0] != self.digits[0]:
                    yield spelling


DECIMAL = DecimalFormat()


def decision_value(spelling: Word | None) -> bool | None:
    if spelling is None or len(spelling) != 1 or type(spelling[0]) is not int:
        return None
    if spelling == (NO,):
        return False
    if spelling == (YES,):
        return True
    return None


def _is_prime(n: int) -> bool:
    return n >= 2 and all(n % divisor != 0 for divisor in range(2, n))


def render_words(tag: int, words: tuple[Word | None, ...]) -> Incidence:
    """Render independent written fields in printed order, without semantic metadata."""

    if len(words) > len(FIELD_SLOTS):
        raise ValueError("too many fields for the printed template")
    root = list(EMPTY_SLOTS)
    labels = [tag]
    links = []
    for slot, word in zip(FIELD_SLOTS, words):
        if word:
            root[slot] = len(labels)
            labels.extend(word)
            links.extend((None, None, node, None, None, None, None, None)
                         for node in range(root[slot] + 1, len(labels)))
            links.append(EMPTY_SLOTS)
    return Incidence(tuple(labels), (tuple(root), *links), (0,))


@dataclass(frozen=True, slots=True)
class Prompt:
    tag: int
    words: tuple[Word, ...]

    @property
    def raw(self) -> Incidence:
        return render_words(self.tag, self.words)


def read_prompt(raw: Incidence, arity: int) -> Prompt | None:
    """Read only the nominated template shape, rejecting sharing and extra marks."""

    if raw.vocabulary != PUBLIC or not 0 <= arity <= len(FIELD_SLOTS):
        return None
    root, = raw.entries
    root_slots = raw.links[root]
    field_slots = FIELD_SLOTS[:arity]
    if any(target is not None for slot, target in enumerate(root_slots) if slot not in field_slots):
        return None
    seen = {root}
    words = []
    for slot in field_slots:
        word = _chain_nodes(raw, root_slots[slot], NEXT, seen)
        if word is None:
            return None
        words.append(word)
    return Prompt(raw.labels[root], tuple(words))


@dataclass(frozen=True, slots=True)
class AddMode:
    tag: int
    ports: tuple[int, int, int]  # first printed, second printed, open


ADD_MODES = (
    AddMode(20, (0, 1, 2)),
    AddMode(21, (0, 2, 1)),
    AddMode(22, (2, 1, 0)),
)


def add_slice(width: int, mode: AddMode, notation: DecimalFormat = DECIMAL) -> Iterator[Prompt]:
    """All canonical givens in the width bound and the selected mode's promise."""

    if type(width) is not int or width < 1 or mode not in ADD_MODES:
        raise ValueError("Add requires a positive width and a declared printed mode")
    limit = 10 ** width
    words = tuple(notation.word(value) for value in range(limit))
    if mode == ADD_MODES[0]:
        values = product(range(limit), repeat=2)
    elif mode == ADD_MODES[1]:
        values = ((x, z) for x in range(limit) for z in range(x, limit))
    else:
        values = ((z, y) for z in range(limit) for y in range(z + 1))
    for first, second in values:
        yield Prompt(mode.tag, (words[first], words[second]))


def prime_slice(bound: int, notation: DecimalFormat = DECIMAL) -> Iterator[Prompt]:
    if type(bound) is not int or bound < 0:
        raise ValueError("Prime requires a nonnegative bound")
    for n in range(bound + 1):
        yield Prompt(PRIME_TAG, (notation.word(n),))


@dataclass(frozen=True, slots=True)
class AddVerifier:
    width: int
    mode: AddMode
    notation: DecimalFormat = DECIMAL

    def __post_init__(self):
        if type(self.width) is not int or self.width < 1 or self.mode not in ADD_MODES:
            raise ValueError("Add requires a positive width and a declared printed mode")

    def _givens(self, prompt: Prompt | None) -> tuple[int, int] | None:
        if prompt is None or prompt.tag != self.mode.tag or len(prompt.words) != 2:
            return None
        first, second = prompt.words
        if max(len(first), len(second)) > self.width:
            return None
        a, b = self.notation.value(first), self.notation.value(second)
        if a is None or b is None:
            return None
        if self.mode == ADD_MODES[1] and a > b:
            return None
        if self.mode == ADD_MODES[2] and b > a:
            return None
        return a, b

    def eligible(self, raw: Incidence) -> bool:
        return self._givens(read_prompt(raw, 2)) is not None

    def accepts_prompt(self, prompt: Prompt | None, answer: Incidence | Word | None) -> bool:
        givens = self._givens(prompt)
        if givens is None:
            return False
        value = self.notation.value(_answer_word(answer))
        if value is None:
            return False
        first, second, open_port = self.mode.ports
        row = [0, 0, 0]
        row[first], row[second] = givens
        row[open_port] = value
        x, y, z = row
        return x + y == z

    def accepts(self, raw: Incidence, answer: Incidence | Word | None) -> bool:
        return self.accepts_prompt(read_prompt(raw, 2), answer)

    def expected(self, prompt: Prompt | None) -> Word | None:
        givens = self._givens(prompt)
        if givens is None:
            return None
        a, b = givens
        if self.mode == ADD_MODES[0]:
            result = a + b
        elif self.mode == ADD_MODES[1]:
            result = b - a
        else:
            result = a - b
        return self.notation.word(result)

    def expected_raw(self, raw: Incidence) -> Word | None:
        return self.expected(read_prompt(raw, 2))


@dataclass(frozen=True, slots=True)
class PrimeVerifier:
    bound: int
    notation: DecimalFormat = DECIMAL

    def __post_init__(self):
        if type(self.bound) is not int or self.bound < 0:
            raise ValueError("Prime requires a nonnegative bound")

    def _given(self, prompt: Prompt | None) -> int | None:
        if prompt is None or prompt.tag != PRIME_TAG or len(prompt.words) != 1:
            return None
        n = self.notation.value(prompt.words[0])
        return n if n is not None and n <= self.bound else None

    def eligible(self, raw: Incidence) -> bool:
        return self._given(read_prompt(raw, 1)) is not None

    def expected(self, prompt: Prompt | None) -> Word | None:
        n = self._given(prompt)
        if n is None:
            return None
        return (YES,) if _is_prime(n) else (NO,)

    def accepts_prompt(self, prompt: Prompt | None, answer: Incidence | Word | None) -> bool:
        n = self._given(prompt)
        value = decision_value(_answer_word(answer))
        return n is not None and value is not None and value == _is_prime(n)

    def accepts(self, raw: Incidence, answer: Incidence | Word | None) -> bool:
        return self.accepts_prompt(read_prompt(raw, 1), answer)

    def expected_raw(self, raw: Incidence) -> Word | None:
        return self.expected(read_prompt(raw, 1))


@dataclass(frozen=True, slots=True)
class RawTrial:
    name: str
    raw: Incidence


def malformed_add(width: int, mode: AddMode) -> Iterator[RawTrial]:
    one, zero = (1,), (0,)
    yield RawTrial("missing first field", render_words(mode.tag, (None, one)))
    yield RawTrial("missing second field", render_words(mode.tag, (one, None)))
    yield RawTrial("unknown tag", render_words(126, (one, one)))
    yield RawTrial("leading zero", render_words(mode.tag, ((0, 1), one)))
    oversized = DECIMAL.word(10 ** width)
    yield RawTrial("oversized fields", render_words(mode.tag, (oversized, oversized)))
    yield RawTrial("non-digit label", render_words(mode.tag, (one, (12,))))
    if mode == ADD_MODES[0]:
        shared = Incidence((mode.tag, 1), ((1, 1, *EMPTY_SLOTS[2:]), EMPTY_SLOTS), (0,))
        yield RawTrial("shared fields", shared)
    else:
        words = (one, zero) if mode == ADD_MODES[1] else (zero, one)
        yield RawTrial("false inverse promise", render_words(mode.tag, words))


def malformed_prime(bound: int) -> Iterator[RawTrial]:
    yield RawTrial("missing field", render_words(PRIME_TAG, (None,)))
    yield RawTrial("unexpected second field", render_words(PRIME_TAG, ((2,), (3,))))
    yield RawTrial("unknown tag", render_words(126, ((2,),)))
    yield RawTrial("leading zero", render_words(PRIME_TAG, ((0, 2),)))
    yield RawTrial("out of bound", render_words(PRIME_TAG, (DECIMAL.word(bound + 1),)))
    yield RawTrial("non-digit label", render_words(PRIME_TAG, ((12,),)))
    cycle = Incidence((PRIME_TAG, 2),
                      ((1, *EMPTY_SLOTS[1:]), (None, None, 1, *EMPTY_SLOTS[3:])), (0,))
    yield RawTrial("cyclic field", cycle)


def firewall_pair(
    machine: "Machine",
    raw: Incidence,
    *,
    eligible: Callable[[Incidence], bool],
    accepts: Callable[[Incidence, Incidence | None], bool],
    expected: Callable[[Incidence], Word | None],
) -> "Replay":
    """Compare complete replays with deliberately different offline predicates.

    Each run takes the identical raw input and unmodified image. Both grades
    occur after execution, including for failed or out-of-slice runs.
    """

    baseline = machine.run(raw, trace=True)
    eligibility = eligible(raw)
    acceptance = accepts(raw, baseline.submission)
    spelling = expected(raw)

    altered = machine.run(raw, trace=True)
    altered_eligibility = not eligible(raw)
    altered_acceptance = not accepts(raw, altered.submission)
    original_spelling = expected(raw)
    altered_spelling = (NO,) if original_spelling == (YES,) else (YES,)

    if (eligibility == altered_eligibility or acceptance == altered_acceptance
            or spelling == altered_spelling):
        raise AssertionError("paired trials must differ in all hidden verdicts")
    if baseline != altered:
        for tick, (left, right) in enumerate(zip(baseline.trace, altered.trace), start=1):
            if left != right:
                raise AssertionError(f"hidden predicate changed execution at tick {tick}")
        raise AssertionError("paired replays differ in length, final state, or costs")
    return baseline
