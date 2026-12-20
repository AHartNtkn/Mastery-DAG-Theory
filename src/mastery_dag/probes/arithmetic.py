"""The decimal arithmetic grammar and profiles from M1 §5."""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from ..spec import (
    Acquire, Apply, Bind, Call, Contract, For, Format, Get, Guard, If, Law, Literal, Miss,
    Operation, Pack, Presentation, Primitive, Production, Ref, Release, Request, Return,
    Set, Sort, Specification, Symbol, Theory, While, product, unchanged,
)
from ._syntax import BOOL, NAT, action, apply, sequence

x = Ref("input")
ZERO = Literal(0)
EMPTY = Literal(())
ZERO_NUMERAL = Literal("0")


def natural_word(value):
    return (
        isinstance(value, str) and bool(value)
        and all(digit in "0123456789" for digit in value)
        and (value == "0" or value[0] != "0")
    )


def numeral_value(word):
    value = 0
    for digit in word:
        value = 10 * value + int(digit)
    return value


def sign(value):
    return (value > 0) - (value < 0)


@dataclass(frozen=True)
class FractionSyntax:
    numerator: str
    denominator: str


@dataclass(frozen=True)
class MixedSyntax:
    whole: str
    remainder: str
    denominator: str


def fraction_valid(value):
    return (isinstance(value, FractionSyntax) and natural_word(value.numerator)
            and natural_word(value.denominator) and value.denominator != "0")


def mixed_valid(value):
    return (
        isinstance(value, MixedSyntax) and natural_word(value.whole)
        and natural_word(value.remainder) and natural_word(value.denominator)
        and value.whole != "0" and 0 < numeral_value(value.remainder) < numeral_value(value.denominator)
    )


NATURALS = Sort("natural numbers", NAT.valid)
RATIONALS = Sort("nonnegative rationals", lambda x: isinstance(x, Fraction) and x >= 0)
BOOLEANS = Sort("Booleans", BOOL.valid)
SIGNS = Sort("comparison signs", lambda x: type(x) is int and -1 <= x <= 1)
NUMERAL = Format("decimal numeral", natural_word, numeral_value, sort=NATURALS)
FRACTION = Format(
    "fraction", fraction_valid,
    lambda f: Fraction(numeral_value(f.numerator), numeral_value(f.denominator)),
    lambda f: gcd(numeral_value(f.numerator), numeral_value(f.denominator)) == 1, RATIONALS,
)
MIXED = Format(
    "mixed number", mixed_valid,
    lambda m: numeral_value(m.whole) + Fraction(numeral_value(m.remainder), numeral_value(m.denominator)),
    lambda m: gcd(numeral_value(m.remainder), numeral_value(m.denominator)) == 1, RATIONALS,
)
SIGN = Format("comparison sign", SIGNS.contains, sort=SIGNS)
TRUTH = Format("Boolean", BOOLEANS.contains, sort=BOOLEANS)
NUMERALS = product(NUMERAL, NUMERAL)
FRACTIONS = product(FRACTION, FRACTION)

DIGIT = Format("digit", lambda d: NAT.valid(d) and d <= 9)
AUGMENTED = Format("scratch digit", lambda d: NAT.valid(d) and d <= 19)
BUFFER = sequence("scratch buffer", AUGMENTED)
POSITIONS = sequence("positions", NAT)
DIGIT_PAIR = product(DIGIT, DIGIT)
BUFFER_POS = product(BUFFER, NAT)
ROW_ARGS = product(NUMERAL, DIGIT)
FRAC_FIELDS = Format("fraction fields", product(NUMERAL, NUMERAL).valid)
MIX_FIELDS = Format("mixed fields", product(NUMERAL, NUMERAL, NUMERAL).valid)


def scratch_value(digits):
    return sum(digit * 10**index for index, digit in enumerate(digits))


def with_digit(buffer, index, digit):
    return buffer[:index] + (digit,) + buffer[index + 1:]


def low_and_carry(value):
    carry, digit = divmod(value, 10)
    return digit, carry


def digits(word):
    return tuple(int(digit) for digit in reversed(word))


def written_numeral(buffer, carry):
    return ("".join(str(digit) for digit in reversed((*buffer, carry))).lstrip("0") or "0")


def enumerated(length):
    return tuple(range(length))


def wire(name, inputs, output, interpret):
    return action(name, "wire", inputs, output, interpret)


def test(name, inputs, interpret):
    return action(name, "T", inputs, BOOL, interpret)


def column_domain(args):
    buffer, index = args
    return index + 1 < len(buffer) and any(buffer[index + 1:])


def borrow_correct(args, result):
    buffer, index = args
    return (
        len(result) == len(buffer) and result[:index] == buffer[:index]
        and result[index] == buffer[index] + 10 and all(d <= 9 for d in result[index + 1:])
        and scratch_value(buffer) == scratch_value(result)
    )


def zero_block_domain(args):
    buffer, index = args
    return index < len(buffer) and buffer[index] == 0 and any(buffer[index + 1:])


def zero_block_correct(args, result):
    buffer, index = args
    return (
        len(result) == len(buffer) and result[:index] == buffer[:index]
        and all(d <= 9 for d in result[index:])
        and scratch_value(buffer) - 10**index == scratch_value(result)
    )


A = Contract("A", product(DIGIT, DIGIT, DIGIT), DIGIT_PAIR,
             lambda args, out: sum(args) == out[0] + 10 * out[1], lambda args: args[2] <= 1)
D = Contract("D", product(DIGIT, DIGIT, DIGIT), DIGIT_PAIR,
             lambda args, out: args[0] * args[1] + args[2] == out[0] + 10 * out[1])
S = Contract("S", product(AUGMENTED, DIGIT), DIGIT,
             lambda args, out: args[0] - args[1] == out, lambda args: 0 <= args[0] - args[1] <= 9)
DIV = Contract("Div", NUMERALS, NUMERALS,
               lambda args, out: args[0] == args[1] * out[0] + out[1] and out[1] < args[1],
               lambda args: numeral_value(args[0]) <= 144 and 0 < numeral_value(args[1]) <= 144)
CMP = Contract("Cmp", NUMERALS, SIGN, lambda args, out: out == sign(args[0] - args[1]),
               lambda args: all(numeral_value(n) <= 144 for n in args))

ADD = Contract("Addition", NUMERALS, NUMERAL, lambda args, out: sum(args) == out)
SUB = Contract("Subtraction", NUMERALS, NUMERAL, lambda args, out: args[0] - args[1] == out,
               lambda args: numeral_value(args[0]) >= numeral_value(args[1]))
B = Contract("B", BUFFER_POS, BUFFER, borrow_correct, column_domain)
Z = Contract("Z", BUFFER_POS, BUFFER, zero_block_correct, zero_block_domain)
MUL = Contract("Multiplication", NUMERALS, NUMERAL, lambda args, out: args[0] * args[1] == out)
ROW = Contract("Row", ROW_ARGS, NUMERAL, MUL.relation)
DIVIDES = Contract("Divisibility", NUMERALS, TRUTH,
                   lambda args, out: (args[1] % args[0] == 0) == out, lambda args: args[0] != "0")
GCD = Contract("Gcd", NUMERALS, NUMERAL, lambda args, out: gcd(*args) == out,
               lambda args: args != ("0", "0"))
REDUCE = Contract("Reduce", FRACTION, FRACTION, unchanged)
COMPARE = Contract("Comparison", FRACTIONS, SIGN, lambda args, out: sign(args[0] - args[1]) == out)
HALF = Contract("Half", FRACTION, SIGN, lambda arg, out: sign(arg - Fraction(1, 2)) == out)
FRAC_SUM = Contract("Fraction sum", FRACTIONS, FRACTION, lambda args, out: sum(args) == out,
                   lambda args: args[0].denominator != args[1].denominator)
TO_MIXED = Contract("To mixed", FRACTION, MIXED, unchanged,
                    lambda f: FRACTION.normal(f) and numeral_value(f.numerator) > numeral_value(f.denominator)
                    and numeral_value(f.numerator) % numeral_value(f.denominator) != 0)
TO_FRACTION = Contract("To fraction", MIXED, FRACTION, unchanged, MIXED.normal)


def call(operation, *args):
    argument = args[0] if len(args) == 1 else Pack(args)
    return Call(operation, argument)


def production(name, *body, guard=None):
    return Production(name, body, guard)


def fact(contract, interpret):
    return Operation(contract, (production(contract.name, Return(Apply(Primitive(contract, "F", interpret), x))),))


WIDTH = wire("numeral width", (NUMERAL,), NAT, len)
WIDE = wire("wider numeral width", (NUMERAL, NUMERAL), NAT, lambda a, b: max(len(a), len(b)))
POSITIONS_OF = wire("low-to-high positions", (NAT,), POSITIONS, enumerated)
PAIR_POSITIONS = wire(
    "digit pairs in multiplier order", (NUMERAL, NUMERAL), sequence("digit pairs", product(NAT, NAT)),
    lambda a, b: tuple((i, j) for j in range(len(b)) for i in range(len(a))),
)
PAIR_COUNT = wire("digit pair count", (NUMERAL, NUMERAL), NAT, lambda a, b: len(a) * len(b))
PADDED = wire("padded digit", (NUMERAL, NAT), DIGIT, lambda n, i: int(n[-i - 1]) if i < len(n) else 0)
SCRATCH = wire("working copy", (NUMERAL,), BUFFER, digits)
PENDING = wire("live incoming carry", (DIGIT,), NAT, lambda carry: int(carry != 0))
WRITE = wire("write digit", (BUFFER, DIGIT), BUFFER, lambda buffer, d: (*buffer, d))
VIEW = wire("numeral view of written digits", (BUFFER, DIGIT), NUMERAL, written_numeral)
BUFFER_DIGIT = wire("read scratch digit", (BUFFER, NAT), AUGMENTED, lambda buffer, i: buffer[i])
NEXT = wire("next traversal position", (NAT,), NAT, lambda i: i + 1)
BLOCK_WIDTH = wire("remaining block width", (BUFFER, NAT), NAT, lambda buffer, i: len(buffer) - i)
REVERSED = wire("reverse stacked positions", (POSITIONS,), POSITIONS, lambda positions: positions[::-1])
STACK_SIZE = wire("position stack size", (POSITIONS,), NAT, len)
JOIN_POSITIONS = wire("combined place index", (NAT, NAT), NAT, lambda i, j: i + j)
FRAC_FIELDS_OF = wire("fraction projections", (FRACTION,), FRAC_FIELDS,
                      lambda f: (f.numerator, f.denominator))
MIX_FIELDS_OF = wire("mixed projections", (MIXED,), MIX_FIELDS,
                     lambda m: (m.whole, m.remainder, m.denominator))
MAKE_FRACTION = wire("construct fraction fields", (NUMERAL, NUMERAL), FRACTION, FractionSyntax)
MAKE_MIXED = wire("construct mixed fields", (NUMERAL, NUMERAL, NUMERAL), MIXED, MixedSyntax)
BOUND = wire("initial natural loop cap", (NUMERAL,), NAT, numeral_value)

DEFICIENT = test("digit below subtrahend digit", (AUGMENTED, DIGIT), lambda a, b: a < b)
IS_ZERO = test("zero digit", (AUGMENTED,), lambda digit: digit == 0)
IS_ZERO_NUMERAL = action("zero remainder", "T", (NUMERAL,), TRUTH, lambda word: word == "0")
POSITIVE = test("positive divisor", (NUMERAL,), lambda word: word != "0")
HALF_GUARD_TEST = test("signs separate at the benchmark", (SIGN, SIGN), lambda s, t: s != t or s == t == 0)
SIGN_ORDER = action("order benchmark signs", "P", (SIGN, SIGN), SIGN, lambda s, t: sign(s - t))
DECREMENT = action("decrement positive digit", "P", (BUFFER, NAT), BUFFER,
                   lambda buf, i: with_digit(buf, i, buf[i] - 1),
                   domain=lambda args: 0 < args[0][args[1]] <= 9)
AUGMENT = action("augment deficient digit", "P", (BUFFER, NAT), BUFFER,
                 lambda buf, i: with_digit(buf, i, buf[i] + 10),
                 domain=lambda args: 0 <= args[0][args[1]] <= 9)
PUSH_POSITION = action(
    "push zero and advance", "P", (POSITIONS, NAT), product(POSITIONS, NAT),
    lambda stack, i: ((*stack, i), i + 1),
)
POP_NINE = action(
    "pop position and write nine", "P", (BUFFER, POSITIONS), product(BUFFER, POSITIONS),
    lambda buffer, stack: (with_digit(buffer, stack[-1], 9), stack[:-1]),
    domain=lambda args: bool(args[1]) and args[0][args[1][-1]] == 0,
)
SHIFT = action("shift written numeral", "P", (NUMERAL, NAT), NUMERAL,
               lambda word, i: word + "0" * i if word != "0" else word,
               relation=lambda args, out: numeral_value(args[0]) * 10**args[1] == out)


def column_production(operation, name, width, second_digit):
    a, digit_index, carry = Get(x, 0), Ref("column"), Ref("carry")
    return production(
        name,
        Bind("width", width), Bind("written", EMPTY), Bind("carry", ZERO),
        For("column", apply(POSITIONS_OF, Ref("width")), Ref("width"), (
            Bind("pair", call(operation, apply(PADDED, a, digit_index), second_digit, carry)),
            Set("written", apply(WRITE, Ref("written"), Get(Ref("pair"), 0))),
            Set("carry", Get(Ref("pair"), 1)),
            Release(Ref("incoming_pending")),
        ), enter=(Bind("incoming_pending", apply(PENDING, carry)), Acquire(Ref("incoming_pending")))),
        Return(apply(VIEW, Ref("written"), carry)),
    )


def subtraction_productions():
    buffer, column, right = Ref("buffer"), Ref("column"), Ref("right")
    subtraction = production(
        "Subtraction",
        Bind("buffer", apply(SCRATCH, Get(x, 0))), Bind("written", EMPTY),
        Bind("width", apply(WIDTH, Get(x, 0))),
        For("column", apply(POSITIONS_OF, Ref("width")), Ref("width"), (
            Bind("right", apply(PADDED, Get(x, 1), column)),
            If(apply(DEFICIENT, apply(BUFFER_DIGIT, buffer, column), right), (
                Set("buffer", call(B, buffer, column)),
            )),
            Bind("difference", call(S, apply(BUFFER_DIGIT, buffer, column), right)),
            Set("written", apply(WRITE, Ref("written"), Ref("difference"))),
        )),
        Return(apply(VIEW, Ref("written"), ZERO)),
    )
    higher, scan, stack = Ref("higher"), Ref("scan"), Ref("stack")
    borrow = production(
        "Borrow",
        Acquire(), Bind("buffer", Get(x, 0)), Bind("higher", apply(NEXT, Get(x, 1))),
        If(apply(IS_ZERO, apply(BUFFER_DIGIT, buffer, higher)), (
            Set("buffer", call(Z, buffer, higher)),
        ), (
            Set("buffer", apply(DECREMENT, buffer, higher)),
        )),
        Set("buffer", apply(AUGMENT, buffer, Get(x, 1))), Release(), Return(buffer),
    )
    update = Ref("update")
    across_zeros = production(
        "Borrow across zeros",
        Bind("buffer", Get(x, 0)), Bind("scan", Get(x, 1)), Bind("stack", EMPTY),
        While(apply(IS_ZERO, apply(BUFFER_DIGIT, buffer, scan)), apply(BLOCK_WIDTH, buffer, scan), (
            Bind("update", apply(PUSH_POSITION, stack, scan)), Acquire(),
            Set("stack", Get(update, 0)), Set("scan", Get(update, 1)),
        )),
        Set("buffer", apply(DECREMENT, buffer, scan)),
        For("position", apply(REVERSED, stack), apply(STACK_SIZE, stack), (
            Bind("update", apply(POP_NINE, buffer, stack)), Release(),
            Set("buffer", Get(update, 0)), Set("stack", Get(update, 1)),
        )),
        Return(buffer),
    )
    return Operation(SUB, (subtraction,)), Operation(B, (borrow,)), Operation(Z, (across_zeros,))


def multiplication_productions():
    a, b = Get(x, 0), Get(x, 1)
    pair, j = Ref("pair"), Ref("column")
    i, pair_j = Get(pair, 0), Get(pair, 1)
    pair_digit = call(D, apply(PADDED, a, i), apply(PADDED, b, pair_j), ZERO)

    def accumulate(name, item, traversal, cap, prepare, numeral, places):
        return production(
            name, Bind("sum", ZERO_NUMERAL), Acquire(),
            For(item, traversal, cap, (
                *prepare,
                Bind("summand", apply(SHIFT, numeral, places)),
                Set("sum", call(ADD, Ref("sum"), Ref("summand"))),
            )),
            Release(), Return(Ref("sum")),
        )

    digit_pair = Ref("digit_pair")
    partial = accumulate(
        "Partial products", "pair", apply(PAIR_POSITIONS, a, b), apply(PAIR_COUNT, a, b),
        (Bind("digit_pair", pair_digit),),
        apply(VIEW, Pack((Get(digit_pair, 0),)), Get(digit_pair, 1)),
        apply(JOIN_POSITIONS, i, pair_j),
    )
    standard = accumulate(
        "Standard", "column", apply(POSITIONS_OF, apply(WIDTH, b)), apply(WIDTH, b),
        (Bind("row", call(ROW, a, apply(PADDED, b, j))),), Ref("row"), j,
    )
    return partial, standard


def fraction_productions():
    a, b, d, e = (Ref(name) for name in ("a", "b", "d", "e"))
    left, right, denominator = (Ref(name) for name in ("left", "right", "denominator"))
    fields, other_fields = Ref("fields"), Ref("other_fields")
    first = (
        Bind("fields", apply(FRAC_FIELDS_OF, x)),
        Bind("a", Get(fields, 0)), Bind("b", Get(fields, 1)),
    )
    pair = (
        Bind("fields", apply(FRAC_FIELDS_OF, Get(x, 0))),
        Bind("other_fields", apply(FRAC_FIELDS_OF, Get(x, 1))),
        Bind("a", Get(fields, 0)), Bind("b", Get(fields, 1)),
        Bind("d", Get(other_fields, 0)), Bind("e", Get(other_fields, 1)),
    )
    common = production(
        "Common denominator", *pair,
        Bind("left", call(MUL, a, e)), Acquire(),
        Bind("right", call(MUL, d, b)), Release(),
        Return(call(CMP, left, right)),
    )
    benchmark = production(
        "Half benchmark",
        Bind("left", call(HALF, Get(x, 0))), Acquire(),
        Bind("right", call(HALF, Get(x, 1))), Release(),
        If(apply(HALF_GUARD_TEST, left, right), (Return(apply(SIGN_ORDER, left, right)),), (Miss(),)),
        guard=Guard("half benchmark", lambda args: (
            (s := sign(FRACTION.decode(args[0]) - Fraction(1, 2)))
            != (t := sign(FRACTION.decode(args[1]) - Fraction(1, 2))) or s == t == 0
        )),
    )
    half = production("Half", *first, Bind("twice", call(ADD, a, a)), Return(call(CMP, Ref("twice"), b)))
    summation = production(
        "Fraction sum", *pair,
        Bind("left", call(MUL, a, e)), Acquire(),
        Bind("right", call(MUL, d, b)), Acquire(),
        Bind("denominator", call(MUL, b, e)), Acquire(),
        Release(Literal(2)), Bind("numerator", call(ADD, left, right)),
        Release(), Return(call(REDUCE, apply(MAKE_FRACTION, Ref("numerator"), denominator))),
    )
    reduced = production(
        "Reduce", *first, Bind("divisor", call(GCD, a, b)),
        Bind("above", call(DIV, a, Ref("divisor"))),
        Bind("below", call(DIV, b, Ref("divisor"))),
        Return(apply(MAKE_FRACTION, Get(Ref("above"), 0), Get(Ref("below"), 0))),
    )
    mixed = production(
        "To mixed", *first, Bind("division", call(DIV, a, b)),
        Return(apply(MAKE_MIXED, Get(Ref("division"), 0), Get(Ref("division"), 1), b)),
    )
    improper = production(
        "To fraction", Bind("fields", apply(MIX_FIELDS_OF, x)),
        Bind("whole", call(MUL, Get(fields, 0), Get(fields, 2))),
        Bind("numerator", call(ADD, Ref("whole"), Get(fields, 1))),
        Return(apply(MAKE_FRACTION, Ref("numerator"), Get(fields, 2))),
    )
    return (
        Operation(COMPARE, (common, benchmark)), Operation(HALF, (half,)),
        Operation(FRAC_SUM, (summation,)), Operation(REDUCE, (reduced,)),
        Operation(TO_MIXED, (mixed,)), Operation(TO_FRACTION, (improper,)),
    )


def request(operation, *profile):
    return Request(operation.name, operation, tuple(map(operation.input.represent, profile)))


def build() -> Specification:
    left, right = Ref("left"), Ref("right")
    gcd_body = production(
        "Euclidean Gcd", Bind("left", Get(x, 0)), Bind("right", Get(x, 1)), Acquire(),
        While(apply(POSITIVE, right), apply(BOUND, right), (
            Bind("division", call(DIV, left, right)),
            Set("left", right), Set("right", Get(Ref("division"), 1)),
        )),
        Release(), Return(left),
    )
    divides = production(
        "Divisibility", Bind("division", call(DIV, Get(x, 1), Get(x, 0))),
        Return(apply(IS_ZERO_NUMERAL, Get(Ref("division"), 1))),
    )
    operations = (
        fact(A, lambda args: low_and_carry(sum(args))),
        fact(D, lambda args: low_and_carry(args[0] * args[1] + args[2])),
        fact(S, lambda args: args[0] - args[1]),
        fact(DIV, lambda args: tuple(map(str, divmod(*map(numeral_value, args))))),
        fact(CMP, lambda args: sign(numeral_value(args[0]) - numeral_value(args[1]))),
        Operation(ADD, (column_production(
            A, "Addition", apply(WIDE, Get(x, 0), Get(x, 1)),
            apply(PADDED, Get(x, 1), Ref("column")),
        ),)),
        *subtraction_productions(), Operation(MUL, multiplication_productions()),
        Operation(ROW, (column_production(D, "Row", apply(WIDTH, Get(x, 0)), Get(x, 1)),)),
        Operation(GCD, (gcd_body,)), Operation(DIVIDES, (divides,)), *fraction_productions(),
    )
    f, m = FractionSyntax, MixedSyntax
    requests = (
        request(ADD, ("347", "286"), ("519", "483"), ("312", "126")),
        request(SUB, ("453", "127"), ("403", "157"), ("1003", "157")),
        request(MUL, ("23", "14"), ("36", "27")),
        request(DIVIDES, ("3", "12"), ("5", "12")),
        request(REDUCE, f("8", "12"), f("6", "9"), f("2", "3"), f("7", "4")),
        request(COMPARE, (f("1", "3"), f("3", "4")), (f("2", "5"), f("1", "3")),
                (f("2", "4"), f("3", "6"))),
        request(FRAC_SUM, (f("1", "3"), f("1", "4")), (f("1", "6"), f("1", "3"))),
        request(TO_MIXED, f("7", "4"), f("11", "3")),
        request(TO_FRACTION, m("1", "3", "4"), m("3", "2", "3")),
    )
    return Specification(arithmetic_theory(), Presentation(operations), requests)


def arithmetic_theory() -> Theory:
    natural_pair = NATURALS, NATURALS
    rationals = RATIONALS, RATIONALS
    return Theory(
        (NATURALS, RATIONALS, BOOLEANS, SIGNS),
        (
            Symbol("natural sum", natural_pair, NATURALS, lambda a, b: a + b),
            Symbol("natural difference", natural_pair, NATURALS, lambda a, b: a - b,
                   lambda args: args[0] >= args[1]),
            Symbol("natural product", natural_pair, NATURALS, lambda a, b: a * b),
            Symbol("natural comparison", natural_pair, SIGNS, lambda a, b: sign(a - b)),
            Symbol("divides", natural_pair, BOOLEANS, lambda d, n: n % d == 0,
                   lambda args: args[0] > 0),
            Symbol("Euclidean quotient", natural_pair, NATURALS, lambda a, b: a // b,
                   lambda args: args[1] > 0),
            Symbol("Euclidean remainder", natural_pair, NATURALS, lambda a, b: a % b,
                   lambda args: args[1] > 0),
            Symbol("greatest common divisor", natural_pair, NATURALS, gcd),
            Symbol("rational sum", rationals, RATIONALS, lambda a, b: a + b),
            Symbol("rational comparison", rationals, SIGNS, lambda a, b: sign(a - b)),
        ),
        (
            Law("Regrouping", natural_pair, lambda d, h: d + 10 * h == d + 10 + 10 * (h - 1),
                lambda args: args[1] > 0),
            Law("Distributivity", (NATURALS,) * 3, lambda a, b, c: a * (b + c) == a * b + a * c),
            Law("Euclidean division", natural_pair,
                lambda a, b: a == (a // b) * b + a % b and 0 <= a % b < b,
                lambda args: args[1] > 0),
            Law("Gcd invariance", natural_pair, lambda a, b: gcd(a, b) == gcd(b, a % b),
                lambda args: args[1] > 0),
            Law("Fraction scaling", (NATURALS,) * 3,
                lambda a, b, k: Fraction(a, b) == Fraction(k * a, k * b),
                lambda args: args[1] > 0 and args[2] > 0),
        ),
    )
