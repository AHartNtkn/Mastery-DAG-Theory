"""The free-monoid grammar and profiles from M1 §6."""

from ..spec import (
    Acquire, Apply, Bind, Call, Contract, For, Format, Get, If, Law, Literal, Operation,
    Pack, Presentation, Primitive, Production, Ref, Release, Request, Return, Set, Sort,
    Specification, Symbol, Theory, product, unchanged,
)
from ._syntax import BOOL, NAT, action, apply, sequence


def is_word(value):
    return isinstance(value, str) and all(letter in "ab" for letter in value)


WORDS = Sort("free monoid on a and b", is_word)
COUNTS = Sort("repetition counts", NAT.valid)
WORD = Format("literal word", is_word, sort=WORDS)
LETTER = Format("letter", lambda x: isinstance(x, str) and x in ("a", "b"))
TALLY = Format("positive tally", lambda x: isinstance(x, str) and bool(x) and set(x) == {"|"})
MARK = Format("tally mark", lambda x: x == "|")
RUN = product(LETTER, TALLY)
RUN_LIST = sequence("run-list grammar", RUN)
RUNS = Format(
    "runs", RUN_LIST.valid, lambda runs: "".join(letter * len(tally) for letter, tally in runs),
    lambda runs: all(left[0] != right[0] for left, right in zip(runs, runs[1:])), WORDS,
)
STACK = sequence("letter stack", LETTER)

REVERSE = Contract("Reversal", WORD, WORD, lambda word, out: word[::-1] == out)
ENCODE = Contract("Encode", WORD, RUNS, unchanged)
DECODE = Contract("Decode", RUNS, WORD, unchanged)
APPEND = Contract("Append", product(WORD, LETTER), WORD, lambda args, out: args[0] + args[1] == out)
PREPEND = Contract("Prepend", product(WORD, LETTER), WORD, lambda args, out: args[1] + args[0] == out)

WIDTH = action("word length", "wire", (WORD,), NAT, len)
STACK_SIZE = action("stack size", "wire", (STACK,), NAT, len)
POSITIONS = action("stack traversal positions", "wire", (NAT,), sequence("positions", NAT),
                   lambda size: tuple(range(size)))
RUN_COUNT = action("run count", "wire", (RUNS,), NAT, len)
TALLY_LENGTH = action("tally length", "wire", (TALLY,), NAT, len)
RUN_ITEMS = action("written run traversal", "wire", (RUNS,), RUN_LIST, tuple)
MARKS = action("written mark traversal", "wire", (TALLY,), sequence("marks", MARK), tuple)
PUSH = action("push letter", "P", (STACK, LETTER), STACK, lambda stack, letter: (*stack, letter))
POP = action(
    "pop letter", "P", (STACK,), product(STACK, LETTER), lambda stack: (stack[:-1], stack[-1]),
    domain=lambda args: bool(args[0]),
)
NEW_RUN = action(
    "empty list or different last letter", "T", (RUNS, LETTER), BOOL,
    lambda runs, letter: not runs or runs[-1][0] != letter,
)
START_RUN = action(
    "start singleton", "P", (RUNS, LETTER), RUNS,
    lambda runs, letter: (*runs, (letter, "|")),
    domain=lambda args: not args[0] or args[0][-1][0] != args[1],
)
EXTEND_RUN = action(
    "extend last tally", "P", (RUNS,), RUNS,
    lambda runs: (*runs[:-1], (runs[-1][0], runs[-1][1] + "|")),
    domain=lambda args: bool(args[0]),
)


def build() -> Specification:
    source, output, stack, letter = (Ref(name) for name in ("input", "output", "stack", "letter"))
    empty_word, empty_tuple = Literal(""), Literal(())
    accumulation = Production("Prepending", (
        Bind("output", empty_word),
        For("letter", source, apply(WIDTH, source), (
            Set("output", Call(PREPEND, Pack((output, letter)))),
        )),
        Return(output),
    ))
    reversal_stack = Production("Stack reversal", (
        Bind("stack", empty_tuple), Bind("output", empty_word),
        For("letter", source, apply(WIDTH, source), (
            Set("stack", apply(PUSH, stack, letter)), Acquire(),
        )),
        Bind("size", apply(STACK_SIZE, stack)),
        For("position", apply(POSITIONS, Ref("size")), Ref("size"), (
            Bind("popped", apply(POP, stack)), Release(),
            Set("stack", Get(Ref("popped"), 0)),
            Set("output", Call(APPEND, Pack((output, Get(Ref("popped"), 1))))),
        )),
        Return(output),
    ))
    encoder = Production("Encode", (
        Bind("output", empty_tuple),
        For("letter", source, apply(WIDTH, source), (
            If(apply(NEW_RUN, output, letter), (Set("output", apply(START_RUN, output, letter)),),
               (Set("output", apply(EXTEND_RUN, output)),)),
        )),
        Return(output),
    ))
    run = Ref("run")
    decoder = Production("Decode", (
        Bind("output", empty_word),
        For("run", apply(RUN_ITEMS, source), apply(RUN_COUNT, source), (
            For("mark", apply(MARKS, Get(run, 1)), apply(TALLY_LENGTH, Get(run, 1)), (
                Set("output", Call(APPEND, Pack((output, Get(run, 0))))),
            )),
        )),
        Return(output),
    ))

    def single_edit(contract, interpret):
        primitive = Primitive(contract, "P", interpret)
        return Operation(contract, (Production(contract.name, (Return(Apply(primitive, source)),)),))

    operations = (
        Operation(REVERSE, (accumulation, reversal_stack)),
        Operation(ENCODE, (encoder,)), Operation(DECODE, (decoder,)),
        single_edit(APPEND, lambda args: args[0] + args[1]),
        single_edit(PREPEND, lambda args: args[1] + args[0]),
    )
    profiles = (
        (REVERSE, ("ab", "aabb", "abaa")),
        (ENCODE, ("aabb", "abaa")),
        (DECODE, ((("a", "||"), ("b", "||")), (("a", "|"), ("b", "|"), ("a", "||")))),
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
    return Specification(theory, Presentation(operations), tuple(
        Request(operation.name, operation, tuple(map(operation.input.represent, profile)))
        for operation, profile in profiles
    ))
