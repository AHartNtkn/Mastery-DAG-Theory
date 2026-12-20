"""The decimal arithmetic grammar and profiles from M1 §5."""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from ..spec import (
    Access, Acquire, Address, Advance, Apply, Bind, Call, Contract, Emit, Finish, For,
    Format, Get, Guard, If, Law, Literal, Match, Miss, Operation, Pack, Present,
    Presentation, Primitive, Production, Ref, Release, Request, Return, Set, Sort,
    Specification, Storage, Symbol, Theory, Tool, Update, While, product, unchanged,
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
INTEGER = Sort("integers", lambda x: type(x) is int)
SOLUTIONS = Sort("rationals", lambda x: isinstance(x, Fraction))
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


def test(name, inputs, interpret, relation):
    return action(name, "T", inputs, BOOL, interpret, relation=relation)


CORRECTION = Storage("corrected column", AUGMENTED, workspace=True, buffered=True)


def column_domain(args):
    buffer, index = args
    return index + 1 < len(buffer) and any(buffer[index + 1:])


def donor_position(buffer, index):
    return next(i for i in range(index, len(buffer)) if buffer[i] > 0)


def across_effect(args, result, changes):
    buffer, start = args
    donor = donor_position(buffer, start)
    return result == donor and changes == tuple((CORRECTION, i, 9) for i in range(start, donor))


def borrow_effect(args, result, changes):
    buffer, index = args
    donor = donor_position(buffer, index + 1)
    expected = (
        *((CORRECTION, i, 9) for i in range(index + 1, donor)),
        (CORRECTION, donor, buffer[donor] - 1),
        (CORRECTION, index, buffer[index] + 10),
    )
    return result == buffer[index] + 10 and changes == expected


A = Contract("AddDigit", product(DIGIT, DIGIT, DIGIT), DIGIT_PAIR,
             lambda args, out: sum(args) == out[0] + 10 * out[1], lambda args: args[2] <= 1)
D = Contract("MulDigit", product(DIGIT, DIGIT, DIGIT), DIGIT_PAIR,
             lambda args, out: args[0] * args[1] + args[2] == out[0] + 10 * out[1])
S = Contract("SubDigit", product(AUGMENTED, DIGIT), DIGIT,
             lambda args, out: args[0] - args[1] == out, lambda args: 0 <= args[0] - args[1] <= 9)
DIV = Contract("Div", NUMERALS, NUMERALS,
               lambda args, out: args[0] == args[1] * out[0] + out[1] and out[1] < args[1],
               lambda args: numeral_value(args[0]) <= 144 and 0 < numeral_value(args[1]) <= 144)
CMP = Contract("CompareInt", NUMERALS, SIGN, lambda args, out: out == sign(args[0] - args[1]),
               lambda args: all(numeral_value(n) <= 144 for n in args))

ADD = Contract("Add", NUMERALS, NUMERAL, lambda args, out: sum(args) == out)
SUB = Contract("Subtract", NUMERALS, NUMERAL, lambda args, out: args[0] - args[1] == out,
               lambda args: numeral_value(args[0]) >= numeral_value(args[1]))
B = Contract("Borrow", BUFFER_POS, AUGMENTED, lambda args, out: out == args[0][args[1]] + 10,
             column_domain, workspace_effect=borrow_effect)
Z = Contract("AcrossZeros", BUFFER_POS, NAT, lambda args, out: out == donor_position(*args),
             lambda args: column_domain(args) and args[0][args[1]] == 0,
             workspace_effect=across_effect)
MUL = Contract("Multiply", NUMERALS, NUMERAL, lambda args, out: args[0] * args[1] == out)
ROW = Contract("Row", ROW_ARGS, NUMERAL, MUL.relation)
DIVIDES = Contract("Divisibility", NUMERALS, TRUTH,
                   lambda args, out: (args[1] % args[0] == 0) == out, lambda args: args[0] != "0")
GCD = Contract("Gcd", NUMERALS, NUMERAL, lambda args, out: gcd(*args) == out,
               lambda args: args != ("0", "0"))
REDUCE = Contract("Reduce", FRACTION, FRACTION, unchanged)
COMPARE = Contract("Compare", FRACTIONS, SIGN, lambda args, out: sign(args[0] - args[1]) == out)
HALF = Contract("Half", FRACTION, SIGN, lambda arg, out: sign(arg - Fraction(1, 2)) == out,
                lambda f: all(numeral_value(n) <= 144 for n in (f.numerator, f.denominator)))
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
VIEW = wire("numeral view of written digits", (BUFFER, DIGIT), NUMERAL, written_numeral)
BUFFER_DIGIT = wire("read scratch digit", (BUFFER, NAT), AUGMENTED, lambda buffer, i: buffer[i])
NEXT = wire("next traversal position", (NAT,), NAT, lambda i: i + 1)
BLOCK_WIDTH = wire("remaining block width", (BUFFER, NAT), NAT, lambda buffer, i: len(buffer) - i)
JOIN_POSITIONS = wire("combined place index", (NAT, NAT), NAT, lambda i, j: i + j)
FRAC_FIELDS_OF = wire("fraction projections", (FRACTION,), FRAC_FIELDS,
                      lambda f: (f.numerator, f.denominator))
MIX_FIELDS_OF = wire("mixed projections", (MIXED,), MIX_FIELDS,
                     lambda m: (m.whole, m.remainder, m.denominator))
MAKE_FRACTION = wire("construct fraction fields", (NUMERAL, NUMERAL), FRACTION, FractionSyntax)
MAKE_MIXED = wire("construct mixed fields", (NUMERAL, NUMERAL, NUMERAL), MIXED, MixedSyntax)
BOUND = wire("initial natural loop cap", (NUMERAL,), NAT, numeral_value)

DEFICIENT = test("digit below subtrahend digit", (AUGMENTED, DIGIT), lambda a, b: a < b,
                 lambda args, result: result == (args[1] - args[0] > 0))
IS_ZERO = test("zero digit", (AUGMENTED,), lambda digit: digit == 0,
               lambda args, result: result != (args[0] > 0))
IS_ZERO_NUMERAL = action("zero remainder", "T", (NUMERAL,), TRUTH, lambda word: word == "0",
                         relation=lambda args, result: result == (numeral_value(args[0]) == 0))
POSITIVE = test("positive divisor", (NUMERAL,), lambda word: word != "0",
                lambda args, result: result == (numeral_value(args[0]) > 0))
HALF_GUARD_TEST = test("signs separate at the benchmark", (SIGN, SIGN), lambda s, t: s != t or s == t == 0,
                       lambda args, result: result == (args not in ((-1, -1), (1, 1))))
SIGN_ORDER = action("order benchmark signs", "P", (SIGN, SIGN), SIGN, lambda s, t: sign(s - t),
                    relation=lambda args, out: (out > 0) == (args[0] > args[1])
                    and (out < 0) == (args[0] < args[1]))
DECREMENT = action("decrement positive digit", "P", (AUGMENTED,), AUGMENTED,
                   lambda digit: digit - 1, domain=lambda args: 0 < args[0] <= 9,
                   relation=lambda args, out: out + 1 == args[0])
AUGMENT = action("augment deficient digit", "P", (AUGMENTED,), AUGMENTED,
                 lambda digit: digit + 10, domain=lambda args: args[0] <= 9,
                 relation=lambda args, out: out - 10 == args[0])
NINE = action("replace zero by nine", "P", (AUGMENTED,), AUGMENTED,
              lambda digit: 9, domain=lambda args: args[0] == 0,
              relation=lambda args, out: out + 1 == 10 and args[0] == 0)
SHIFT = action("shift written numeral", "P", (NUMERAL, NAT), NUMERAL,
               lambda word, i: word + "0" * i if word != "0" else word,
               relation=lambda args, out: numeral_value(args[0]) * 10**args[1] == out)


RESULT = Storage("pending result digit", DIGIT, buffered=True)
CARRY = Address(Storage("outgoing carry", DIGIT))
SCAN = Address(Storage("zero scan cursor", NAT, private=True))
PRESENT = Guard("occupied", lambda value: value is True)
NONZERO = Guard("nonzero carry", lambda digit: digit != 0)
LAST = Guard("highest column", lambda args: args[0] == args[1] - 1)
DRAIN = wire("descending buffered positions", (NAT,), POSITIONS,
             lambda width: tuple(range(width - 2, -1, -1)))
DIGIT_STREAM = sequence("output digit stream", DIGIT)
NUMERAL_STREAM = Primitive(
    Contract("assemble numeral stream", DIGIT_STREAM, NUMERAL,
             lambda digits, value: scratch_value(digits[::-1]) == value),
    "wire", lambda digits: "".join(map(str, digits)).lstrip("0") or "0",
)
WITH_DIGIT = wire("substitute current field", (BUFFER, NAT, AUGMENTED), BUFFER, with_digit)


def finish_columns(width):
    return (
        For("drain", apply(DRAIN, width), width,
            (Emit(Access(Address(RESULT, Ref("drain")), "take")),), measured=False),
        Finish(NUMERAL_STREAM),
    )


def column_production(operation, name, width, second_digit):
    a, column, carry = Get(x, 0), Ref("column"), Ref("carry")
    digit, outgoing = Get(Ref("pair"), 0), Get(Ref("pair"), 1)
    return production(
        name, Bind("width", width),
        For("column", apply(POSITIONS_OF, Ref("width")), Ref("width"), (
            Bind("carry", ZERO),
            Match(PRESENT, Present(CARRY), (Set("carry", Access(CARRY)),)),
            Bind("pair", call(operation, apply(PADDED, a, column), second_digit, carry)),
            Match(PRESENT, Present(CARRY), (Release(CARRY),)),
            Match(LAST, Pack((column, Ref("width"))), (Emit(outgoing), Emit(digit)), (
                Match(NONZERO, outgoing, (Acquire(CARRY, outgoing),)),
                Acquire(Address(RESULT, column), digit),
            )),
        )),
        *finish_columns(Ref("width")),
    )


def subtraction_productions():
    buffer, column, right, current = (Ref(name) for name in ("buffer", "column", "right", "current"))
    correction = Address(CORRECTION, column)
    subtraction = production(
        "Subtract",
        Bind("buffer", apply(SCRATCH, Get(x, 0))),
        Bind("width", apply(WIDE, Get(x, 0), Get(x, 1))),
        For("column", apply(POSITIONS_OF, Ref("width")), Ref("width"), (
            Bind("right", apply(PADDED, Get(x, 1), column)),
            Bind("current", apply(BUFFER_DIGIT, buffer, column)),
            Match(PRESENT, Present(correction), (Set("current", Access(correction, "load")),)),
            If(apply(DEFICIENT, current, right), (
                Match(PRESENT, Present(correction), (Release(correction),)),
                Bind("borrowed", call(B, apply(WITH_DIGIT, buffer, column, current), column)),
                Set("current", Access(correction, "load")),
            )),
            Bind("difference", call(S, current, right)),
            Match(PRESENT, Present(correction), (Release(correction),)),
            Match(LAST, Pack((column, Ref("width"))), (Emit(Ref("difference")),),
                  (Acquire(Address(RESULT, column), Ref("difference")),)),
        )),
        *finish_columns(Ref("width")),
    )
    higher, scan = Ref("higher"), Ref("scan")
    borrow = production(
        "Borrow", Bind("buffer", Get(x, 0)), Bind("higher", apply(NEXT, Get(x, 1))),
        If(apply(IS_ZERO, apply(BUFFER_DIGIT, buffer, higher)), (
            Set("higher", call(Z, buffer, higher)),
        )),
        Acquire(Address(CORRECTION, higher), apply(DECREMENT, apply(BUFFER_DIGIT, buffer, higher))),
        Bind("low", apply(AUGMENT, apply(BUFFER_DIGIT, buffer, Get(x, 1)))),
        Acquire(Address(CORRECTION, Get(x, 1)), Ref("low")),
        Return(Ref("low")),
    )
    across_zeros = production(
        "AcrossZeros",
        Bind("buffer", Get(x, 0)), Acquire(SCAN, Get(x, 1)),
        While(apply(IS_ZERO, apply(BUFFER_DIGIT, buffer, Access(SCAN))),
              apply(BLOCK_WIDTH, buffer, Access(SCAN)), (
            Bind("scan", Access(SCAN)),
            Acquire(Address(CORRECTION, scan), apply(NINE, apply(BUFFER_DIGIT, buffer, scan))),
            Update(SCAN, apply(NEXT, scan)),
        )),
        Return(Access(SCAN, "take")),
    )
    return Operation(SUB, (subtraction,)), Operation(B, (borrow,)), Operation(Z, (across_zeros,))


def multiplication_productions():
    a, b = Get(x, 0), Get(x, 1)
    pair, j = Ref("pair"), Ref("column")
    i, pair_j = Get(pair, 0), Get(pair, 1)
    pair_digit = call(D, apply(PADDED, a, i), apply(PADDED, b, pair_j), ZERO)

    running = Address(Storage("running sum", NUMERAL))

    def accumulate(name, item, traversal, cap, prepare, numeral, places):
        return production(
            name, Acquire(running, ZERO_NUMERAL),
            For(item, traversal, cap, (
                *prepare,
                Bind("summand", apply(SHIFT, numeral, places)),
                Bind("sum", call(ADD, Access(running), Ref("summand"))),
                Update(running, Ref("sum")),
            )),
            Return(Access(running, "take")),
        )

    digit_pair = Ref("digit_pair")
    partial = accumulate(
        "Partial Products", "pair", apply(PAIR_POSITIONS, a, b), apply(PAIR_COUNT, a, b),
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
    left, right = Ref("left"), Ref("right")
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
    cross = Address(Storage("first cross product", DIGIT_PAIR))
    benchmark_sign = Address(Storage("first benchmark sign", SIGN))
    pending_left, pending_right, pending_denominator = (
        Address(Storage(name, NUMERAL)) for name in ("left product", "right product", "denominator")
    )
    divisor = Address(Storage("gcd divisor", NUMERAL))
    quotient = Address(Storage("first quotient", NUMERAL))
    right_digit_pair = Ref("right_product")
    common = production(
        "Common Denominator", *pair,
        Acquire(cross, call(D, apply(AS_DIGIT, a), apply(AS_DIGIT, e), ZERO)),
        Bind("right_product", call(D, apply(AS_DIGIT, d), apply(AS_DIGIT, b), ZERO)),
        Bind("left_product", Access(cross, "take")),
        Return(call(CMP, apply(PAIR_NUMERAL, Ref("left_product")), apply(PAIR_NUMERAL, right_digit_pair))),
    )
    benchmark = production(
        "Benchmark",
        Acquire(benchmark_sign, call(HALF, Get(x, 0))),
        Bind("right", call(HALF, Get(x, 1))),
        Bind("left", Access(benchmark_sign, "take")),
        If(apply(HALF_GUARD_TEST, left, right), (Return(apply(SIGN_ORDER, left, right)),), (Miss(),)),
        guard=Guard("half benchmark", lambda args: (
            (s := sign(2 * numeral_value(args[0].numerator) - numeral_value(args[0].denominator)))
            != (t := sign(2 * numeral_value(args[1].numerator) - numeral_value(args[1].denominator)))
            or s == t == 0
        )),
    )
    summation = production(
        "Fraction Sum", *pair,
        Acquire(pending_left, call(MUL, a, e)),
        Acquire(pending_right, call(MUL, d, b)),
        Acquire(pending_denominator, call(MUL, b, e)),
        Bind("numerator", call(ADD, Access(pending_left, "take"), Access(pending_right, "take"))),
        Return(call(REDUCE, apply(MAKE_FRACTION, Ref("numerator"), Access(pending_denominator, "take")))),
    )
    reduced = production(
        "Reduce", *first,
        Acquire(divisor, call(GCD, a, b)),
        Bind("above", call(DIV, a, Access(divisor))),
        Bind("division_args", Pack((b, Access(divisor, "take")))),
        Acquire(quotient, Get(Ref("above"), 0)),
        Bind("below", call(DIV, Ref("division_args"))),
        Return(apply(MAKE_FRACTION, Access(quotient, "take"), Get(Ref("below"), 0))),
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
        Operation(COMPARE, (common, benchmark)),
        Operation(FRAC_SUM, (summation,)), Operation(REDUCE, (reduced,)),
        Operation(TO_MIXED, (mixed,)), Operation(TO_FRACTION, (improper,)),
    )


AS_DIGIT = wire("single digit field", (NUMERAL,), DIGIT, numeral_value)
PAIR_NUMERAL = wire("assemble digit pair", (DIGIT_PAIR,), NUMERAL, lambda ds: written_numeral((ds[0],), ds[1]))


@dataclass(frozen=True)
class Equation:
    coefficient: int
    offset: int
    rhs: int

    def __str__(self):
        coefficient = str(self.coefficient) if self.coefficient != 1 else ""
        offset = f"{self.offset:+d}" if self.offset else ""
        return f"{coefficient}x{offset}={self.rhs}"


EQUATION = Format(
    "integer linear equation",
    lambda e: isinstance(e, Equation) and all(type(n) is int for n in (e.coefficient, e.offset, e.rhs))
    and e.coefficient > 0,
    lambda e: Fraction(e.rhs - e.offset, e.coefficient), sort=SOLUTIONS,
)
ISOLATE = Contract("Isolate", EQUATION, EQUATION, unchanged)
SOLVED = Guard("isolated variable", lambda e: e.coefficient == 1 and e.offset == 0)
SHIFT_GUARD = Guard("nonzero offset", lambda e: e.offset != 0)
SCALE_GUARD = Guard("divides both fields", lambda e: (
    e.coefficient > 1 and e.offset % e.coefficient == e.rhs % e.coefficient == 0
))
EQUATION_WORK = Address(Storage("current equation", EQUATION, workspace=True))


def equation_productions():
    shift = action("subtract offset", "P", (EQUATION,), EQUATION,
                   lambda e: Equation(e.coefficient, 0, e.rhs - e.offset),
                   relation=lambda args, out: EQUATION.decode(args[0]) == out)
    scale = action("divide equation", "P", (EQUATION,), EQUATION,
                   lambda e: Equation(1, e.offset // e.coefficient, e.rhs // e.coefficient),
                   relation=lambda args, out: EQUATION.decode(args[0]) == out)
    moves = []
    for name, guard, edit in (("Shift", SHIFT_GUARD, shift), ("Scale", SCALE_GUARD, scale)):
        current, result = Ref("current"), Ref("result")
        moves.append(production(
            name, Match(guard, x, (
                Bind("current", x),
                Match(PRESENT, Present(EQUATION_WORK), (Set("current", Access(EQUATION_WORK, "take")),)),
                Bind("result", apply(edit, current)),
                Match(SOLVED, result, (), (Acquire(EQUATION_WORK, result),)),
                Advance(result, ISOLATE),
            ), (Miss(),)), guard=guard,
        ))
    return Operation(ISOLATE, tuple(moves))


def request(operation, *profile, tool=Tool.MENTAL, limit=1, form=None):
    suffix = " (paper)" if tool is Tool.PAPER else ""
    return Request(operation.name + suffix, operation, tuple(map(operation.input.represent, profile)),
                   tool=tool, limit=limit, form=form)


def build() -> Specification:
    pair = Address(Storage("Euclidean pair", NUMERALS, private=True))
    left, right = Get(Access(pair), 0), Get(Access(pair), 1)
    gcd_body = production(
        "Gcd", Acquire(pair, x),
        While(apply(POSITIVE, right), apply(BOUND, right), (
            Bind("division", call(DIV, left, right)), Bind("previous_divisor", right),
            Update(pair, Pack((Ref("previous_divisor"), Get(Ref("division"), 1)))),
        )),
        Return(Get(Access(pair, "take"), 0)),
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
        fact(HALF, lambda f: sign(2 * numeral_value(f.numerator) - numeral_value(f.denominator))),
        Operation(ADD, (column_production(
            A, "Add", apply(WIDE, Get(x, 0), Get(x, 1)),
            apply(PADDED, Get(x, 1), Ref("column")),
        ),)),
        *subtraction_productions(), Operation(MUL, multiplication_productions()),
        Operation(ROW, (column_production(D, "Row", apply(WIDTH, Get(x, 0)), Get(x, 1)),)),
        Operation(GCD, (gcd_body,)), Operation(DIVIDES, (divides,)), *fraction_productions(),
        equation_productions(),
    )
    f, m = FractionSyntax, MixedSyntax
    add = ("347", "286"), ("519", "483"), ("312", "126")
    sub = ("453", "127"), ("403", "157"), ("1003", "157")
    requests = (
        request(ADD, *add), request(ADD, *add, tool=Tool.PAPER),
        request(SUB, *sub), request(SUB, *sub, tool=Tool.PAPER),
        request(MUL, ("23", "14"), ("36", "27")),
        request(DIVIDES, ("3", "12"), ("5", "12")),
        request(REDUCE, f("8", "12"), f("6", "9"), f("7", "4")),
        request(COMPARE, (f("1", "3"), f("3", "4")), (f("2", "5"), f("1", "3")),
                (f("2", "4"), f("3", "6")), limit=2),
        request(FRAC_SUM, (f("1", "3"), f("1", "4")), (f("1", "6"), f("1", "3"))),
        request(TO_MIXED, f("7", "4"), f("11", "3")),
        request(TO_FRACTION, m("1", "3", "4"), m("3", "2", "3")),
        request(ISOLATE, Equation(2, 6, 14), Equation(3, 2, 11), limit=3, form=SOLVED.applies),
    )
    return Specification(arithmetic_theory(), Presentation(operations), requests)


def arithmetic_theory() -> Theory:
    natural_pair = NATURALS, NATURALS
    rationals = RATIONALS, RATIONALS
    return Theory(
        (NATURALS, RATIONALS, BOOLEANS, SIGNS, INTEGER, SOLUTIONS),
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
            Symbol("linear equation solution", (NATURALS, INTEGER, INTEGER), SOLUTIONS,
                   lambda a, b, c: Fraction(c - b, a), lambda args: args[0] > 0),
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
