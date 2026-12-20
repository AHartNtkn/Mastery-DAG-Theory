"""The free-monoid grammar and profiles from M1 §6."""

from ..spec import (
    Access, Acquire, Address, Apply, Bind, Call, Contract, Emit, Finish, For, Format,
    Get, Guard, If, Law, Literal, Match, Operation, Pack, Present, Presentation,
    Primitive, Production, Ref, Release, Request, Return, Sort, Specification, Storage,
    Set, Symbol, Theory, Tool, Update, product, unchanged,
)
from ._syntax import BOOL, NAT, action, apply, sequence


def is_word(value):
    return isinstance(value, str) and all(letter in "ab" for letter in value)


WORDS = Sort("free monoid on a and b", is_word)
COUNTS = Sort("repetition counts", NAT.valid)
WORD = Format("literal word", is_word, sort=WORDS)
LETTER = Format("letter", lambda x: x in ("a", "b"))
TALLY = Format("positive tally", lambda x: isinstance(x, str) and bool(x) and set(x) == {"|"})
MARK = Format("tally mark", lambda x: x == "|")
RUN = product(LETTER, TALLY)
RUN_LIST = sequence("run-list grammar", RUN)
RUNS = Format(
    "runs", RUN_LIST.valid, lambda runs: "".join(letter * len(tally) for letter, tally in runs),
    lambda runs: all(left[0] != right[0] for left, right in zip(runs, runs[1:])), WORDS,
)
LETTER_STREAM = sequence("letter stream", LETTER)

REVERSE = Contract("Reverse", WORD, WORD, lambda word, out: word[::-1] == out)
ENCODE = Contract("Encode", WORD, RUNS, unchanged)
DECODE = Contract("Decode", RUNS, WORD, unchanged)
EMIT = Contract("Emit", LETTER, LETTER, unchanged,
                stream_effect=lambda letter, result, suffix: suffix == (letter,))

WIDTH = action("word length", "wire", (WORD,), NAT, len)
POSITIONS = sequence("positions", NAT)
FORWARD = action("forward positions", "wire", (WORD,), POSITIONS, lambda s: tuple(range(len(s))))
BACKWARD = action("backward positions", "wire", (WORD,), POSITIONS,
                  lambda s: tuple(range(len(s) - 1, -1, -1)))
STACK_POSITIONS = action("pop positions from stack height", "wire", (NAT,), POSITIONS,
                         lambda size: tuple(range(size - 1, -1, -1)))
NEXT_HEIGHT = action("height after push", "wire", (NAT,), NAT, lambda i: i + 1)
LETTER_AT = action("prompt letter", "wire", (WORD, NAT), LETTER, lambda word, i: word[i])
RUN_COUNT = action("run count", "wire", (RUNS,), NAT, len)
TALLY_LENGTH = action("tally length", "wire", (TALLY,), NAT, len)
MARKS = action("written mark traversal", "wire", (TALLY,), sequence("marks", MARK), tuple)
PUSH = action("push letter", "P", (LETTER,), LETTER, lambda letter: letter,
              relation=lambda args, out: out == args[0])
POP = action("pop letter", "P", (LETTER,), LETTER, lambda letter: letter,
             relation=lambda args, out: out == args[0])
APPEND = Primitive(EMIT, "P", lambda letter: letter)
OPTIONAL_LETTER = Format("possibly empty last letter", lambda x: x is None or LETTER.valid(x))
OPTIONAL = action("optional letter", "wire", (LETTER,), OPTIONAL_LETTER, lambda letter: letter)
NEW_RUN = action("new run", "T", (OPTIONAL_LETTER, LETTER), BOOL, lambda prior, letter: prior != letter,
                 relation=lambda args, result: (not result) == (args[0] == args[1]))
START_RUN = action("start singleton", "P", (LETTER,), RUN, lambda letter: (letter, "|"),
                   relation=lambda args, run: run[0] == args[0] and len(run[1]) == 1)
EXTEND_RUN = action("extend tally", "P", (RUN,), RUN, lambda run: (run[0], run[1] + "|"),
                    relation=lambda args, run: run[0] == args[0][0] and len(run[1]) == len(args[0][1]) + 1)
WORD_STREAM = Primitive(
    Contract("assemble letters", LETTER_STREAM, WORD, lambda letters, word: tuple(word) == letters),
    "wire", "".join,
)
RUN_STREAM = Primitive(
    Contract("assemble runs", RUN_LIST, RUNS, lambda runs, word: RUNS.decode(runs) == word),
    "wire", tuple,
)
PRESENT = Guard("occupied", lambda value: value is True)


def build() -> Specification:
    source, position, letter, run = (Ref(name) for name in ("input", "position", "letter", "run"))
    stack = Address(Storage("stack letter", LETTER, buffered=True), position)
    open_run = Address(Storage("open run", RUN, private=True))
    located = apply(LETTER_AT, source, position)
    width = apply(WIDTH, source)
    backward_positions = apply(BACKWARD, source)

    def emit(expr):
        return Bind("emitted", Call(EMIT, expr, stream=True))

    backward = Production("Backward", (
        For("position", backward_positions, width, (emit(located),)),
        Finish(WORD_STREAM),
    ))
    height = Ref("height")
    reversal_stack = Production("Stack", (
        Bind("height", Literal(0)),
        For("position", apply(FORWARD, source), width, (
            Acquire(stack, apply(PUSH, located)), Set("height", apply(NEXT_HEIGHT, position)),
        )),
        For("position", apply(STACK_POSITIONS, height), height, (
            Bind("letter", apply(POP, Access(stack, "load"))), Release(stack), emit(letter),
        )),
        Finish(WORD_STREAM),
    ))
    encoder = Production("Encode", (
        For("letter", source, width, (
            Bind("last", Literal(None)),
            Match(PRESENT, Present(open_run), (Set("last", apply(OPTIONAL, Get(Access(open_run), 0))),)),
            If(apply(NEW_RUN, Ref("last"), letter), (
                Match(PRESENT, Present(open_run), (Emit(Access(open_run, "take")),)),
                Acquire(open_run, apply(START_RUN, letter)),
            ), (
                Update(open_run, apply(EXTEND_RUN, Access(open_run))),
            )),
        )),
        Match(PRESENT, Present(open_run), (Emit(Access(open_run, "take")),)),
        Finish(RUN_STREAM),
    ))
    decoder = Production("Decode", (
        For("run", source, apply(RUN_COUNT, source), (
            For("mark", apply(MARKS, Get(run, 1)), apply(TALLY_LENGTH, Get(run, 1)), (
                emit(Get(run, 0)),
            )),
        )),
        Finish(WORD_STREAM),
    ))

    operations = (
        Operation(REVERSE, (backward, reversal_stack)),
        Operation(ENCODE, (encoder,)), Operation(DECODE, (decoder,)),
        Operation(EMIT, (Production("Emit", (
            Bind("letter", Apply(APPEND, source)), Emit(letter), Return(letter),
        )),)),
    )
    reversal = tuple(map(WORD.represent, ("ab", "aabb", "abaa")))
    profiles = (
        Request("Reverse", REVERSE, reversal),
        Request("Reverse (paper)", REVERSE, reversal, tool=Tool.PAPER),
        Request("Encode", ENCODE, tuple(map(WORD.represent, ("aabb", "abaa")))),
        Request("Decode", DECODE, tuple(map(RUNS.represent, (
            (("a", "||"), ("b", "||")), (("a", "|"), ("b", "|"), ("a", "||")),
        )))),
    )
    theory = Theory(
        (WORDS, COUNTS),
        (
            Symbol("empty word", (), WORDS, lambda: ""),
            Symbol("concatenation", (WORDS, WORDS), WORDS, lambda a, b: a + b),
            Symbol("repetition", (WORDS, COUNTS), WORDS, lambda word, count: word * count),
            Symbol("reversal", (WORDS,), WORDS, lambda word: word[::-1]),
        ),
        (
            Law("Associativity", (WORDS,) * 3, lambda a, b, c: (a + b) + c == a + (b + c)),
            Law("Identity", (WORDS,), lambda word: "" + word == word == word + ""),
            Law("Repetition", (WORDS, COUNTS), lambda word, n: word * (n + 1) == word * n + word),
            Law("Reversal", (WORDS, WORDS), lambda a, b: (a + b)[::-1] == b[::-1] + a[::-1]),
        ),
    )
    return Specification(theory, Presentation(operations), profiles)
