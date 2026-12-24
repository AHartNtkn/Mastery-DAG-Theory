"""Finite symbolic Grade 4 profiles over executable decimal and rational procedures."""

from fractions import Fraction
from math import gcd, isqrt, lcm
import re

from mastery_dag.spec import (
    Access, Acquire, Address, Bind, Contract, For, Format, Get, Guard, If, Literal,
    Match, Miss, Operation, Pack, Presentation, Ref, Return, Set, Specification,
    Storage, Tool, Update, While, product,
)
from mastery_dag.probes._syntax import BOOL, NAT, action as syntax_action, apply, sequence
from mastery_dag.probes.arithmetic import (
    A, ADD, D, DIGIT, NUMERAL, NUMERALS, PADDED, ROW, S, SIGN, SUB, WIDTH, WIDE,
    ZERO, arithmetic_theory, call, column_production, digits, fact, low_and_carry,
    natural_word, numeral_value, production, request, sign, subtraction_productions, wire,
)


UNIT_TOTALS = (9, 15, 13, 20, 16, 45, 22)
E3_SUBSECTION_TOTALS = ((4, 5), (9, 6), (7, 6), (7, 7, 6), (10, 6),
                        (5, 6, 4, 5, 7, 5, 5, 8), (9, 2, 11))
E3_TOPICS = frozenset(
    f"{unit}.{section}.{topic}"
    for unit, counts in enumerate(E3_SUBSECTION_TOTALS, 1)
    for section, count in enumerate(counts, 1 + sum(map(len, E3_SUBSECTION_TOTALS[:unit - 1])))
    for topic in range(1, count + 1)
)
VISUAL_DEFERRED_F1 = frozenset("""
4.9.1 4.9.2 4.9.5
5.10.2 5.11.1 5.11.2 5.11.3
6.12.1 6.12.2 6.13.2 6.13.3 6.14.1 6.15.4 6.16.1 6.16.6 6.18.1 6.18.2 6.19.2
7.21.1 7.21.2 7.22.1 7.22.2 7.22.4 7.22.10 7.22.11
""".split())
VERBAL_OUT_OF_SCOPE = frozenset("""
1.1.3 1.1.4 1.2.2 1.2.3
2.3.3 2.3.4
5.10.6
6.12.3 6.12.4 6.16.4 6.16.5 6.17.4 6.17.5 6.18.4
""".split())
SYMBOLIC_IN_SCOPE = E3_TOPICS - VISUAL_DEFERRED_F1 - VERBAL_OUT_OF_SCOPE
TOPIC_PARTITION = {
    "symbolic": SYMBOLIC_IN_SCOPE, "visual_f1": VISUAL_DEFERRED_F1,
    "verbal_out": VERBAL_OUT_OF_SCOPE,
}


def validate_partition(syllabus):
    """Check the ID inventory against the source, including the disjoint assignment."""
    ids = re.findall(r"^- `([1-7]\.\d+\.\d+)`", syllabus, re.MULTILINE)
    partitions = tuple(TOPIC_PARTITION.values())
    assert len(ids) == len(set(ids)) == sum(map(len, partitions)) == 140
    assert frozenset.union(*partitions) == frozenset(ids) == E3_TOPICS
    assert tuple(sum(i.startswith(f"{u}.") for i in ids) for u in range(1, 8)) == UNIT_TOTALS


x = Ref("input")
ONE = Literal("1")
ZERO_WORD = Literal("0")
WORD_LIST = sequence("list of numerals", NUMERAL)
NAT_LIST = sequence("list of naturals", NAT)
TEXT = Format("symbolic token", lambda value: type(value) is str)
POSITIONS = wire("indices from zero", (NAT,), NAT_LIST, lambda n: tuple(range(n)))
NONEMPTY = Guard("nonempty list", bool)
COUNT = wire("list length", (WORD_LIST,), NAT, len)
AT = wire("read list item", (WORD_LIST, NAT), NUMERAL, lambda values, i: values[i])
APPEND = wire("append written numeral", (WORD_LIST, NUMERAL), WORD_LIST, lambda values, value: (*values, value))
AS_WORD = wire("write a digit", (DIGIT,), NUMERAL, str)
NUMBER = wire("natural to numeral", (NAT,), NUMERAL, str)


def fields(*names):
    return tuple(Bind(name, Get(x, i)) for i, name in enumerate(names))


def slot(name, fmt):
    return Address(Storage(name, fmt, private=True))


def op(goal, name, *body):
    return Operation(goal, (production(name, *body),))


def checked(name, inputs, output, result, domain=lambda _: True):
    form = NUMERALS if inputs == (NUMERAL, NUMERAL) else product(*inputs)
    return Contract(name, form, output, lambda args, out: out == result(*args), domain)


def action(name, kind, inputs, output, interpret, *, domain=lambda _: True, relation):
    return syntax_action(name, kind, inputs, output, interpret, domain=domain,
                         relation=lambda args, out: relation(
                             tuple(fmt.decode(arg) for fmt, arg in zip(inputs, args)), out))


def predicate(name, inputs, evaluate, check):
    return action(name, "T", inputs, BOOL, evaluate, relation=check)


def guarded(name, description, condition, *body):
    guard = Guard(description, condition)
    return production(name, Match(guard, x, body, (Miss(),)), guard=guard)


def word_list_equal(expected, actual):
    return tuple(map(numeral_value, actual)) == tuple(expected)


# Positional notation and whole-number arithmetic
SHIFT = action("shift by decimal places", "P", (NUMERAL, NAT), NUMERAL,
               lambda n, places: n + "0" * places if n != "0" else n,
               relation=lambda args, out: out == args[0] * 10**args[1])
PREFIX = wire("read prefix before a decimal place", (NUMERAL, NAT), NUMERAL,
              lambda n, i: n[:max(0, len(n) - i)] or "0")
HALF_UP = predicate("discarded digit at least five", (DIGIT,), lambda d: d >= 5,
                    lambda args, out: out == (2 * args[0] >= 10))
DIGIT_ORDER = action("compare two digits", "F", (DIGIT, DIGIT), SIGN, lambda a, b: sign(a - b),
                     relation=lambda args, out: out == (args[0] > args[1]) - (args[0] < args[1]))
WIDTH_ORDER = action("compare numeral lengths", "P", (NUMERAL, NUMERAL), SIGN,
                     lambda a, b: sign(len(a) - len(b)),
                     relation=lambda args, out: out == sign(len(str(args[0])) - len(str(args[1]))))
DIFFERENT = predicate("different digits", (DIGIT, DIGIT), lambda a, b: a != b,
                      lambda args, out: out == bool(args[0] - args[1]))
DESCENDING = wire("indices from most significant place", (NAT,), NAT_LIST,
                  lambda n: tuple(range(n - 1, -1, -1)))
IS_ZERO = predicate("zero numeral", (NUMERAL,), lambda n: n == "0", lambda args, out: out == (args[0] == 0))
DIGIT_VALUE = checked("Digit value", (NUMERAL, NAT), NUMERAL,
                      lambda n, i: n // 10**i % 10 * 10**i, lambda args: args[1] < len(args[0]))
EXPAND = Contract("Expanded notation", NUMERAL, WORD_LIST,
                  lambda n, terms: word_list_equal(
                      (v * 10**i for i, v in reversed(tuple(enumerate(digits(str(n))))) if v), terms))
FOLD = Contract("Sum written terms", WORD_LIST, NUMERAL, lambda values, out: out == sum(map(numeral_value, values)))
GROUPINGS = sequence("positional groups", NAT)
REGROUP = Contract(
    "Borrow across places", product(NUMERAL, NAT, NAT), GROUPINGS,
    lambda args, out: len(out) == len(str(args[0])) and all(
        value == args[0] // 10**i % 10 + 10**(args[2] - args[1]) * (i == args[1]) - (i == args[2])
        for i, value in enumerate(out)
    ),
    lambda args: args[1] < args[2] < len(args[0]) and args[0][-args[2] - 1] != "0",
)
COMPARE = checked("Compare numerals", (NUMERAL, NUMERAL), SIGN, lambda a, b: sign(a - b))
ROUND = checked("Round to decimal place", (NUMERAL, NAT), NUMERAL,
                lambda n, i: (2 * n + 10**i) // (2 * 10**i) * 10**i,
                lambda args: args[1] > 0)
REGROUP_FIELDS = action(
    "exchange one higher-place unit", "P", (NUMERAL, NAT, NAT), GROUPINGS,
    lambda n, low, high: tuple(
        d - (i == high) + 10**(high - low) * (i == low) for i, d in enumerate(digits(n))
    ),
    relation=lambda args, out: (sum(d * 10**i for i, d in enumerate(out)) == args[0]
                                and out[args[2]] == args[0] // 10**args[2] % 10 - 1),
)


def place_operations():
    a, b, i = Ref("a"), Ref("b"), Ref("i")
    high, low = Ref("high"), Ref("low")
    terms, total = slot("written expanded terms", WORD_LIST), slot("running total", NUMERAL)
    return (
        op(DIGIT_VALUE, "Read and shift digit", *fields("a", "i"),
           Return(apply(SHIFT, apply(AS_WORD, apply(PADDED, a, i)), i))),
        op(EXPAND, "Expand nonzero places", Acquire(terms, Literal(())),
           For("i", apply(DESCENDING, apply(WIDTH, x)), apply(WIDTH, x), (
               Bind("term", call(DIGIT_VALUE, x, i)),
               If(apply(IS_ZERO, Ref("term")), (), (Update(terms, apply(APPEND, Access(terms), Ref("term"))),)),
           )),
           Return(Access(terms, "take"))),
        op(FOLD, "Accumulate written terms", Bind("count", apply(COUNT, x)),
           Match(NONEMPTY, x, (), (Return(ZERO_WORD),)),
           Acquire(total, apply(AT, x, ZERO)),
           For("i", apply(AFTER_UNITS, Ref("count")), Ref("count"), (
               Update(total, call(ADD, Access(total), apply(AT, x, i))),
           )),
           Return(Access(total, "take"))),
        op(REGROUP, "Exchange place-value units", *fields("a", "low", "high"),
           Return(apply(REGROUP_FIELDS, a, low, high))),
        Operation(COMPARE, (
            production("Scan from the left", *fields("a", "b"),
                       Bind("width", apply(WIDE, a, b)),
                       For("i", apply(DESCENDING, Ref("width")), Ref("width"), (
                           Bind("left", apply(PADDED, a, i)), Bind("right", apply(PADDED, b, i)),
                           If(apply(DIFFERENT, Ref("left"), Ref("right")),
                              (Return(apply(DIGIT_ORDER, Ref("left"), Ref("right"))),)),
                       )),
                       Return(ZERO)),
            guarded("Compare digit counts", "different numeral lengths", lambda q: len(q[0]) != len(q[1]),
                    Return(apply(WIDTH_ORDER, Get(x, 0), Get(x, 1)))),
        )),
        op(ROUND, "Round and propagate carry", *fields("a", "i"),
           Bind("prefix", apply(PREFIX, a, i)),
           If(apply(HALF_UP, apply(PADDED, a, apply(PREVIOUS, i))),
              (Set("prefix", call(ADD, Ref("prefix"), ONE)),)),
           Return(apply(SHIFT, Ref("prefix"), i))),
    )


PREVIOUS = wire("previous index", (NAT,), NAT, lambda i: i - 1)
ADD_THREE = checked("Three-term sum", (NUMERAL,) * 3, NUMERAL, lambda a, b, c: a + b + c)
MUL = checked("Whole-number product by columns", (NUMERAL, NUMERAL), NUMERAL, lambda a, b: a * b)
PRODUCT = Contract("Whole-number product", NUMERALS, NUMERAL, MUL.relation)
TRAILING_PLACES = wire("trailing zero count", (NUMERAL,), NAT,
                       lambda n: len(n) - len(n.rstrip("0")) if n != "0" else 0)
POWER_OF_TEN = Guard("a nonunit power of ten", lambda n: n in ("10", "100", "1000"))
TRIM_PAIR = checked("Trailing-zero decomposition", (NUMERAL, NAT), NUMERALS,
                    lambda n, i: (n // 10**i, 10**i),
                    lambda args: args[1] > 0 and numeral_value(args[0]) % 10**args[1] == 0)
POWER = wire("write the place unit", (NAT,), NUMERAL, lambda i: "1" + "0" * i)
JOIN = wire("combine place indices", (NAT, NAT), NAT, lambda i, j: i + j)
SMALL_FACTOR = Guard("second factor at most four", lambda n: n in ("2", "3", "4"))


def multiply_operations():
    a, b, i = Ref("a"), Ref("b"), Ref("i")
    total = slot("partial product sum", NUMERAL)
    repeated = slot("repeated sum", NUMERAL)
    tail_a, tail_b = Ref("tail_a"), Ref("tail_b")
    return (
        op(TRIM_PAIR, "Read coefficient and place unit",
           Return(Pack((apply(PREFIX, Get(x, 0), Get(x, 1)), apply(POWER, Get(x, 1)))))),
        op(MUL, "Shift and sum partial products", *fields("a", "b"),
           Acquire(total, call(ROW, a, apply(PADDED, b, ZERO))),
           Bind("width", apply(WIDTH, b)),
           For("i", apply(AFTER_UNITS, Ref("width")), Ref("width"), (
               Bind("row", call(ROW, a, apply(PADDED, b, i))),
               Update(total, call(ADD, Access(total), apply(SHIFT, Ref("row"), i))),
           )),
           Return(Access(total, "take"))),
        Operation(PRODUCT, (
            production("Use column multiplication", Return(call(MUL, x))),
            guarded("Shift for a power of ten", POWER_OF_TEN.name, lambda q: POWER_OF_TEN.applies(q[1]),
                    Return(apply(SHIFT, Get(x, 0), apply(TRAILING_PLACES, Get(x, 1))))),
            guarded("Factor out trailing zeros", "both factors end in zero",
                    lambda q: all(n != "0" and n.endswith("0") for n in q),
                    *fields("a", "b"),
                    Bind("tail_a", apply(TRAILING_PLACES, a)), Bind("tail_b", apply(TRAILING_PLACES, b)),
                    Bind("left", call(TRIM_PAIR, a, tail_a)), Bind("right", call(TRIM_PAIR, b, tail_b)),
                    Bind("product", call(MUL, Get(Ref("left"), 0), Get(Ref("right"), 0))),
                    Return(apply(SHIFT, Ref("product"), apply(JOIN, tail_a, tail_b)))),
            guarded("Subtract groups from ten groups", "factor eight or nine",
                    lambda q: q[1] in ("8", "9"), *fields("a", "b"),
                    Acquire(repeated, apply(SHIFT, a, Literal(1))),
                    Bind("count", apply(TEN_COMPLEMENT, apply(PADDED, b, ZERO))),
                    For("i", apply(POSITIONS, Ref("count")), Ref("count"), (
                        Update(repeated, call(SUB, Access(repeated), a)),
                    )),
                    Return(Access(repeated, "take"))),
            guarded("Multiply by repeated addition", SMALL_FACTOR.name, lambda q: SMALL_FACTOR.applies(q[1]),
                    *fields("a", "b"), Acquire(repeated, a),
                    Bind("count", apply(PADDED, b, ZERO)),
                    For("i", apply(AFTER_DIGIT, Ref("count")), Ref("count"), (
                        Update(repeated, call(ADD, Access(repeated), a)),
                    )),
                    Return(Access(repeated, "take"))),
        )),
    )


AFTER_UNITS = wire("indices after the first", (NAT,), NAT_LIST, lambda n: tuple(range(1, n)))
TEN_COMPLEMENT = wire("groups short of ten", (DIGIT,), NAT, lambda d: 10 - d)
AFTER_DIGIT = wire("indices after one factor", (DIGIT,), NAT_LIST, lambda n: tuple(range(1, n)))


def estimated(name, arithmetic, formula, domain=lambda _: True):
    goal = checked(name, (NUMERAL, NUMERAL, NAT), NUMERAL, formula, domain)
    a, b, place = Ref("a"), Ref("b"), Ref("place")
    saved = slot("first rounded operand", NUMERAL)
    return op(goal, "Round operands and " + arithmetic.name.lower(), *fields("a", "b", "place"),
              Acquire(saved, call(ROUND, a, place)), Bind("right", call(ROUND, b, place)),
              Return(call(arithmetic, Access(saved, "take"), Ref("right"))))


def nearest(n, place):
    unit = 10**place
    return (n + unit // 2) // unit * unit


def arithmetic_operations():
    return (
        fact(A, lambda args: low_and_carry(sum(args))),
        fact(D, lambda args: low_and_carry(args[0] * args[1] + args[2])),
        fact(S, lambda args: args[0] - args[1]),
        Operation(ADD, (column_production(
            A, "Add by columns", apply(WIDE, Get(x, 0), Get(x, 1)),
            apply(PADDED, Get(x, 1), Ref("column")),
        ),)),
        *subtraction_productions(),
        Operation(ROW, (column_production(D, "Multiply a row by one digit", apply(WIDTH, Get(x, 0)),
                                          Get(x, 1)),)),
        op(ADD_THREE, "Compose two column sums",
           Return(call(ADD, call(ADD, Get(x, 0), Get(x, 1)), Get(x, 2)))),
        *multiply_operations(),
    )


# Division and multiplicative structure
def euclidean(args, out):
    return args[0] == args[1] * out[0] + out[1] and 0 <= out[1] < args[1]


def positive_divisor(args):
    return args[1] != "0"


DIV = Contract("Euclidean division by columns", NUMERALS, NUMERALS, euclidean, positive_divisor)
QUOTIENT = Contract("Quotient and remainder", NUMERALS, NUMERALS, euclidean, positive_divisor)
QUOTIENT_DIGIT = product(DIGIT, NUMERAL)
DIV_DIGIT = Contract("One quotient digit", NUMERALS, QUOTIENT_DIGIT, euclidean,
                     lambda q: positive_divisor(q) and numeral_value(q[0]) < 10 * numeral_value(q[1]))
FACT_DIV = Contract("Inverse multiplication-table entry", NUMERALS, QUOTIENT_DIGIT,
                    euclidean, lambda q: DIV_DIGIT.domain(q) and len(q[1]) == 1)
REMAINDER = checked("Remainder from a stated quotient", (NUMERAL,) * 3, NUMERAL,
                    lambda n, d, q: n - d * q,
                    lambda q: q[1] != "0" and numeral_value(q[0]) // numeral_value(q[1]) == numeral_value(q[2]))
DIVIDEND = checked("Dividend from divisor, quotient and remainder", (NUMERAL,) * 3, NUMERAL,
                   lambda d, q, r: d * q + r, lambda q: numeral_value(q[2]) < numeral_value(q[0]))
DIVIDES = checked("Factor and multiple test", (NUMERAL, NUMERAL), BOOL,
                  lambda d, n: n % d == 0, lambda q: q[0] != "0")
FACTORS = Contract("Positive factors", NUMERAL, WORD_LIST,
                   lambda n, out: word_list_equal((d for d in range(1, n + 1) if n % d == 0), out),
                   lambda n: n != "0")
PRIME = Contract("Primality", NUMERAL, BOOL,
                 lambda n, out: out == (n > 1 and all(n % d for d in range(2, isqrt(n) + 1))))
MULTIPLES = Contract("Consecutive positive-index multiples", product(NUMERAL, NAT), WORD_LIST,
                     lambda q, out: word_list_equal((q[0] * i for i in range(1, q[1] + 1)), out))
GCF = checked("Greatest common factor", (NUMERAL, NUMERAL), NUMERAL, gcd, lambda q: q != ("0", "0"))
LCM = checked("Least common multiple", (NUMERAL, NUMERAL), NUMERAL, lcm, positive_divisor)
DIV_EST = checked("Compatible-number quotient estimate", (NUMERAL, NUMERAL, NAT), NUMERAL,
                  lambda n, d, i: nearest(n, i) // nearest(d, i),
                  lambda q: q[2] > 0 and nearest(numeral_value(q[1]), q[2]) > 0)
PUT_DIGIT = wire("bring down or append digit", (NUMERAL, DIGIT), NUMERAL,
                 lambda n, d: (n + str(d)).lstrip("0") or "0")
SINGLE = predicate("one-digit divisor", (NUMERAL,), lambda n: len(n) == 1,
                   lambda args, out: out == (args[0] < 10))
AT_LEAST = predicate("current remainder fits divisor", (NUMERAL, NUMERAL),
                     lambda a, b: (len(a), a) >= (len(b), b),
                     lambda args, out: out == (args[0] >= args[1]))
INCREMENT = action("increment quotient digit", "P", (DIGIT,), DIGIT, lambda d: d + 1,
                   domain=lambda args: args[0] < 9, relation=lambda args, out: out - 1 == args[0])
FACTOR_PAIRS = wire("candidate smaller factors", (NUMERAL,), NAT_LIST,
                    lambda n: tuple(range(1, isqrt(numeral_value(n)) + 1)))
PREPEND = wire("prepend written numeral", (WORD_LIST, NUMERAL), WORD_LIST, lambda q, n: (n, *q))
CONCAT = wire("join written lists", (WORD_LIST, WORD_LIST), WORD_LIST, lambda a, b: a + b)
SMALL_TRIALS = wire("indices through the square-root bound", (NUMERAL,), NAT_LIST,
                    lambda n: tuple(range(2, isqrt(numeral_value(n)) + 1)))
AT_LEAST_TWO = predicate("prime candidate is at least two", (NUMERAL,), lambda n: n not in ("0", "1"),
                         lambda args, out: out == (args[0] >= 2))
BOOL_TRUE = Guard("test holds", lambda value: value is True)


def inverse_table(args):
    """Recall the largest multiplication-table entry that fits the partial dividend."""
    n, d = map(numeral_value, args)
    q = next(k for k in range(9, -1, -1) if k * d <= n)
    return q, str(n - q * d)


def division_operations():
    a, b, c, i = (Ref(name) for name in ("a", "b", "c", "i"))
    rest = slot("current dividend remainder", NUMERAL)
    quotient = slot("written quotient", NUMERAL)
    digit = slot("current quotient digit", DIGIT)
    row = Ref("row")
    partial = Ref("partial")
    scaled = Ref("scaled")
    places = Ref("places")
    quotients = Address(Storage("written partial quotients", WORD_LIST, private=True))
    common_zeros = wire("common trailing places", (NAT, NAT), NAT, min)
    integer_cap = wire("numeral bound", (NUMERAL,), NAT, numeral_value)
    complements = slot("larger factors in reverse discovery order", WORD_LIST)
    return (
        fact(FACT_DIV, inverse_table),
        op(DIV_DIGIT, "Find a quotient digit", *fields("a", "b"),
           If(apply(SINGLE, b), (Return(call(FACT_DIV, x)),)),
           Acquire(rest, a), Acquire(digit, ZERO),
           While(apply(AT_LEAST, Access(rest), b), Literal(9), (
               Update(rest, call(SUB, Access(rest), b)), Update(digit, apply(INCREMENT, Access(digit))),
           )),
           Return(Pack((Access(digit, "take"), Access(rest, "take"))))),
        op(DIV, "Bring down digits in long division", *fields("a", "b"),
           Acquire(rest, ZERO_WORD), Acquire(quotient, ZERO_WORD),
           Bind("width", apply(WIDTH, a)),
           For("i", apply(DESCENDING, Ref("width")), Ref("width"), (
               Bind("partial", apply(PUT_DIGIT, Access(rest), apply(PADDED, a, i))),
               Bind("row", call(DIV_DIGIT, partial, b)),
               Update(rest, Get(row, 1)), Update(quotient, apply(PUT_DIGIT, Access(quotient), Get(row, 0))),
           )),
           Return(Pack((Access(quotient, "take"), Access(rest, "take"))))),
        Operation(QUOTIENT, (
            production("Use long division", Return(call(DIV, x))),
            guarded("Invert a multiplication-table entry", "one quotient digit and one divisor digit",
                    FACT_DIV.domain, Bind("row", call(FACT_DIV, x)),
                    Return(Pack((apply(AS_WORD, Get(row, 0)), Get(row, 1))))),
            production("Accumulate place-valued partial quotients", *fields("a", "b"),
                       Acquire(rest, a), Acquire(quotients, Literal(())),
                       Bind("width", apply(WIDTH, a)),
                       For("i", apply(DESCENDING, Ref("width")), Ref("width"), (
                           Bind("scaled", apply(SHIFT, b, i)),
                           If(apply(AT_LEAST, Access(rest), scaled), (
                               Bind("row", call(DIV_DIGIT, apply(PREFIX, Access(rest), i), b)),
                               Bind("chunk", apply(SHIFT, apply(AS_WORD, Get(row, 0)), i)),
                               Bind("product", call(ROW, scaled, Get(row, 0))),
                               Update(rest, call(SUB, Access(rest), Ref("product"))),
                               Update(quotients, apply(APPEND, Access(quotients), Ref("chunk"))),
                           )),
                       )),
                       Return(Pack((call(FOLD, Access(quotients, "take")), Access(rest, "take"))))),
            guarded("Divide at a power-of-ten boundary", POWER_OF_TEN.name,
                    lambda q: POWER_OF_TEN.applies(q[1]),
                    Bind("places", apply(TRAILING_PLACES, Get(x, 1))),
                    Return(Pack((apply(PREFIX, Get(x, 0), places), apply(SUFFIX, Get(x, 0), places))))),
            guarded("Cancel common trailing zeros", "dividend and divisor end in zero",
                    lambda q: all(n != "0" and n.endswith("0") for n in q),
                    *fields("a", "b"),
                    Bind("places", apply(common_zeros, apply(TRAILING_PLACES, a), apply(TRAILING_PLACES, b))),
                    Bind("row", call(DIV, apply(PREFIX, a, places), apply(PREFIX, b, places))),
                    Return(Pack((Get(row, 0), apply(SHIFT, Get(row, 1), places))))),
        )),
        op(REMAINDER, "Subtract the used multiple", *fields("a", "b", "c"), Return(call(SUB, a, call(MUL, b, c)))),
        op(DIVIDEND, "Reconstruct the dividend", *fields("a", "b", "c"), Return(call(ADD, call(MUL, a, b), c))),
        op(DIV_EST, "Round and divide compatible numbers", *fields("a", "b", "i"),
           Bind("a_rounded", call(ROUND, a, i)), Bind("b_rounded", call(ROUND, b, i)),
           Return(Get(call(DIV, apply(PREFIX, Ref("a_rounded"), i),
                           apply(PREFIX, Ref("b_rounded"), i)), 0))),
        op(DIVIDES, "Check for zero remainder", Return(apply(IS_ZERO, Get(call(DIV, Get(x, 1), Get(x, 0)), 1)))),
        op(FACTORS, "Find complementary factor pairs",
           Acquire(quotients, Literal(())), Acquire(complements, Literal(())),
           For("i", apply(FACTOR_PAIRS, x), apply(integer_cap, x), (
               Bind("candidate", apply(NUMBER, i)),
               Bind("row", call(DIV, x, Ref("candidate"))),
               If(apply(IS_ZERO, Get(row, 1)), (
                   Update(quotients, apply(APPEND, Access(quotients), Ref("candidate"))),
                   If(apply(EQUAL, Ref("candidate"), Get(row, 0)), (),
                      (Update(complements, apply(PREPEND, Access(complements), Get(row, 0))),)),
               )),
           )),
           Return(apply(CONCAT, Access(quotients, "take"), Access(complements, "take")))),
        op(PRIME, "Test divisors up to the square root",
           If(apply(AT_LEAST_TWO, x), (), (Return(Literal(False)),)),
           For("i", apply(SMALL_TRIALS, x), apply(integer_cap, x), (
               Match(BOOL_TRUE, call(DIVIDES, apply(NUMBER, i), x), (Return(Literal(False)),)),
           )),
           Return(Literal(True))),
        op(MULTIPLES, "Generate multiples by accumulation", *fields("a", "b"),
           Acquire(rest, ZERO_WORD), Acquire(quotients, Literal(())),
           For("i", apply(POSITIONS, b), b, (
               Update(rest, call(ADD, Access(rest), a)),
               Update(quotients, apply(APPEND, Access(quotients), Access(rest))),
           )),
           Bind("last", Access(rest, "take")), Return(Access(quotients, "take"))),
        op(GCF, "Reduce by Euclidean remainders", *fields("a", "b"),
           Acquire(rest, a), Acquire(quotient, b),
           While(apply(POSITIVE, Access(quotient)), apply(integer_cap, Access(quotient)), (
               Bind("division", call(DIV, Access(rest), Access(quotient))),
               Update(rest, Access(quotient)), Update(quotient, Get(Ref("division"), 1)),
           )),
           Bind("zero", Access(quotient, "take")), Return(Access(rest, "take"))),
        op(LCM, "Divide by the common factor before multiplying", *fields("a", "b"),
           Bind("gcf", call(GCF, a, b)),
           Return(call(MUL, Get(call(DIV, a, Ref("gcf")), 0), b))),
    )


POSITIVE = predicate("positive numeral", (NUMERAL,), lambda n: n != "0", lambda args, out: out == (args[0] > 0))
SUFFIX = wire("read suffix below a decimal place", (NUMERAL, NAT), NUMERAL,
              lambda n, i: n[-i:].lstrip("0") or "0")


# Explicit expression syntax and rule families. A finite prefix need not identify
# a unique rule outside the stated constant-difference / constant-ratio family.
def pattern_rule(terms):
    if all(b - a == terms[1] - terms[0] for a, b in zip(terms, terms[1:])):
        return "+", terms[1] - terms[0]
    return "×", terms[1] // terms[0]


MULTIPLICATIVE_FACTOR = checked(
    "Multiplicative comparison factor", (NUMERAL, NUMERAL), NUMERAL, lambda a, b: a // b,
    lambda q: q[1] != "0" and numeral_value(q[0]) % numeral_value(q[1]) == 0,
)
EXPR_ADD = checked("Product nested in sum", (NUMERAL,) * 3, NUMERAL, lambda a, b, c: a + b * c)
EXPR_DIV = checked("Quotient of a product", (NUMERAL,) * 3, NUMERAL, lambda a, b, c: a * b // c,
                   lambda q: q[2] != "0" and numeral_value(q[0]) * numeral_value(q[1]) % numeral_value(q[2]) == 0)
EXPR_MUL = checked("Product with a quotient operand", (NUMERAL,) * 3, NUMERAL, lambda a, b, c: a * (b // c),
                   lambda q: q[2] != "0" and numeral_value(q[1]) % numeral_value(q[2]) == 0)
RULE = product(TEXT, NUMERAL)
PATTERN = Contract(
    "Generate a pattern", product(NUMERAL, RULE, NAT), WORD_LIST,
    lambda q, out: word_list_equal(
        (q[0] + i * q[1][1] if q[1][0] == "+" else q[0] * q[1][1]**i for i in range(q[2])), out),
    lambda q: q[1][0] in ("+", "×"),
)
RECOGNIZE = Contract(
    "Recognize a constant difference or ratio", WORD_LIST, RULE,
    lambda terms, out: out == pattern_rule(tuple(map(numeral_value, terms))),
    lambda terms: (len(terms) >= 3 and terms[0] != "0"
                   and (all(numeral_value(a) <= numeral_value(b) for a, b in zip(terms, terms[1:])))
                   and (lambda ns: all(b - a == ns[1] - ns[0] for a, b in zip(ns, ns[1:]))
                        or all(b * ns[0] == a * ns[1] and b % a == 0 for a, b in zip(ns, ns[1:])))
                   (tuple(map(numeral_value, terms)))),
)
ADD_RULE = Guard("additive recurrence", lambda token: token == "+")
EQUAL = predicate("equal written numerals", (NUMERAL, NUMERAL), lambda a, b: a == b,
                  lambda args, out: out == (args[0] == args[1]))


def expression_operations():
    a, b, c, i = (Ref(name) for name in ("a", "b", "c", "i"))
    current, terms = slot("last term", NUMERAL), slot("generated terms", WORD_LIST)
    additive = slot("constant difference still fits", BOOL)
    return (
        op(MULTIPLICATIVE_FACTOR, "Recover an exact multiplier", Return(Get(call(DIV, x), 0))),
        op(EXPR_ADD, "Evaluate multiplication before addition", *fields("a", "b", "c"),
           Return(call(ADD, a, call(MUL, b, c)))),
        op(EXPR_DIV, "Evaluate product before division", *fields("a", "b", "c"),
           Return(Get(call(DIV, call(MUL, a, b), c), 0))),
        op(EXPR_MUL, "Evaluate parenthesized quotient first", *fields("a", "b", "c"),
           Return(call(MUL, a, Get(call(DIV, b, c), 0)))),
        op(PATTERN, "Iterate the stated recurrence", *fields("a", "b", "c"),
           Acquire(current, a), Acquire(terms, Literal(())),
           If(apply(POSITIVE, apply(NUMBER, c)), (Update(terms, apply(APPEND, Access(terms), a)),)),
           For("i", apply(AFTER_UNITS, c), c, (
               Match(ADD_RULE, Get(b, 0), (Update(current, call(ADD, Access(current), Get(b, 1))),),
                     (Update(current, call(MUL, Access(current), Get(b, 1))),)),
               Update(terms, apply(APPEND, Access(terms), Access(current))),
           )),
           Bind("last", Access(current, "take")), Return(Access(terms, "take"))),
        op(RECOGNIZE, "Test constant differences, then recover the ratio",
           Bind("a", apply(AT, x, ZERO)), Bind("b", apply(AT, x, Literal(1))),
           Bind("difference", call(SUB, b, a)), Bind("width", apply(COUNT, x)),
           Acquire(additive, Literal(True)),
           For("i", apply(AFTER_UNITS, Ref("width")), Ref("width"), (
               Bind("step", call(SUB, apply(AT, x, i), apply(AT, x, apply(PREVIOUS, i)))),
               If(apply(EQUAL, Ref("step"), Ref("difference")), (), (Update(additive, Literal(False)),)),
           )),
           Match(BOOL_TRUE, Access(additive, "take"), (Return(Pack((Literal("+"), Ref("difference")))),)),
           Return(Pack((Literal("×"), Get(call(DIV, b, a), 0))))),
    )


# Fraction and decimal representations retain their written denominators.
RATIO = Format("written fraction", NUMERALS.valid, NUMERALS.decode, fields=(NUMERAL, NUMERAL))
FRACTION = Format("fraction", lambda q: RATIO.valid(q) and q[1] != "0",
                  RATIO.decode, fields=RATIO.fields)
MIXED = product(NUMERAL, NUMERAL, NUMERAL)
DECIMAL = Format("decimal through hundredths",
                 lambda n: isinstance(n, str) and len(n.split(".")) == 2 and natural_word(n.split(".")[0])
                 and len(n.split(".")[1]) in (1, 2) and all(c in "0123456789" for c in n.split(".")[1]),
                 Fraction)


def mixed_valid(m):
    return numeral_value(m[1]) < numeral_value(m[2])


def same_denominator(q):
    return q[0][-1] == q[1][-1]


def mixed_value(m):
    return m[0] + Fraction(m[1], m[2])


SCALE_FRACTION = checked("Equivalent fraction at stated scale", (FRACTION, NUMERAL), FRACTION,
                         lambda f, k: (f[0] * k, f[1] * k), lambda q: q[1] != "0")
REDUCE = Contract("Simplest-form fraction", FRACTION, FRACTION,
                  lambda f, out: Fraction(*f) == Fraction(*out) and gcd(*out) == 1)
COMMON = checked("Least common denominator", (FRACTION, FRACTION), NUMERAL, lambda a, b: lcm(a[1], b[1]))
FRAC_COMPARE = checked("Compare fractions", (FRACTION, FRACTION), SIGN, lambda a, b: sign(Fraction(*a) - Fraction(*b)))
BENCHMARK = checked("Compare fraction to a benchmark", (FRACTION, NAT), SIGN,
                    lambda f, d: sign(Fraction(*f) - Fraction(1, d)), lambda q: q[1] in (1, 2))
LIKE_ADD = checked("Add like-denominator fractions", (FRACTION, FRACTION), FRACTION,
                   lambda a, b: (a[0] + b[0], a[1]), same_denominator)
LIKE_SUB = checked("Subtract like-denominator fractions", (FRACTION, FRACTION), FRACTION,
                   lambda a, b: (a[0] - b[0], a[1]),
                   lambda q: same_denominator(q) and numeral_value(q[0][0]) >= numeral_value(q[1][0]))
DECOMPOSE = checked("Split a numerator into two parts", (FRACTION, NUMERAL), product(FRACTION, FRACTION),
                    lambda f, k: ((k, f[1]), (f[0] - k, f[1])),
                    lambda q: numeral_value(q[1]) <= numeral_value(q[0][0]))
TO_MIXED = Contract("Convert to mixed notation", FRACTION, MIXED,
                    lambda f, m: m[2] == f[1] and 0 <= m[1] < m[2] and mixed_value(m) == Fraction(*f))
TO_IMPROPER = Contract("Convert to a single fraction", MIXED, FRACTION,
                       lambda m, f: f[1] == m[2] and Fraction(*f) == mixed_value(m), mixed_valid)
IMPROPER = Contract("Recognize a fraction at or above one", FRACTION, BOOL, lambda f, out: out == (f[0] >= f[1]))
MIX_ADD = checked("Add mixed numbers", (MIXED, MIXED), MIXED,
                  lambda a, b: (a[0] + b[0] + (a[1] + b[1]) // a[2], (a[1] + b[1]) % a[2], a[2]),
                  lambda q: all(map(mixed_valid, q)) and same_denominator(q))
MIX_SUB = Contract("Subtract mixed numbers", product(MIXED, MIXED), MIXED,
                   lambda q, out: out[2] == q[0][2] and 0 <= out[1] < out[2]
                   and mixed_value(q[0]) - mixed_value(q[1]) == mixed_value(out),
                   lambda q: all(map(mixed_valid, q)) and same_denominator(q)
                   and tuple(map(numeral_value, q[0][:2])) >= tuple(map(numeral_value, q[1][:2])))
FRAC_PRODUCT = checked("Fraction times whole number", (FRACTION, NUMERAL), FRACTION,
                       lambda f, k: (f[0] * k, f[1]))
FRAC_PRODUCT_SIMPLE = Contract("Simplified fraction times whole number", FRAC_PRODUCT.input, FRACTION,
                               lambda q, out: Fraction(*out) == q[1] * Fraction(*q[0]) and gcd(*out) == 1)
TO_DECIMAL = Contract("Fraction to decimal notation", FRACTION, DECIMAL,
                      lambda f, out: out == Fraction(*f), lambda f: f[1] in ("10", "100"))
DECIMAL_FRAC = Contract("Decimal notation to fraction", DECIMAL, FRACTION,
                        lambda n, f: n == Fraction(*f) and f[1] in (10, 100))
DECIMAL_MIXED = Contract("Decimal notation to mixed number", DECIMAL, MIXED,
                         lambda n, m: m[2] in (10, 100) and 0 <= m[1] < m[2] and n == mixed_value(m))
MIXED_DECIMAL = Contract("Mixed number to decimal notation", MIXED, DECIMAL,
                         lambda m, n: n == mixed_value(m), lambda m: mixed_valid(m) and m[2] in ("10", "100"))
HUNDREDTHS = Contract("Rescale decimal fraction to hundredths", FRACTION, FRACTION,
                      lambda f, out: out[1] == 100 and Fraction(*f) == Fraction(*out),
                      lambda f: f[1] in ("10", "100"))
DECIMAL_COMPARE = checked("Compare decimals", (DECIMAL, DECIMAL), SIGN, lambda a, b: sign(a - b))
DECIMAL_SUM = checked("Add decimals", (DECIMAL, DECIMAL), DECIMAL, lambda a, b: a + b)


def benchmark_separates(fractions, d):
    a, b = (sign(Fraction(*map(numeral_value, q)) - Fraction(1, d)) for q in fractions)
    return a != b or a == b == 0


SIGN_ORDER = action("compare benchmark signs", "P", (SIGN, SIGN), SIGN, lambda a, b: sign(a - b),
                    relation=lambda args, out: out == sign(args[0] - args[1]))
IS_TENTHS = Guard("denominator is ten", lambda word: word == "10")
READ_DECIMAL = wire("split decimal whole and fractional digits", (DECIMAL,), MIXED,
                    lambda n: (n.split(".")[0], n.split(".")[1].lstrip("0") or "0",
                               "1" + "0" * len(n.split(".")[1])))
WRITE_DECIMAL = action(
    "align decimal point", "P", (NUMERAL, NUMERAL, NUMERAL), DECIMAL,
    lambda w, r, d: f"{w}.{r.zfill(len(d) - 1)}",
    relation=lambda q, out: out == mixed_value(q),
)


def fraction_operations():
    a, b, left, right, factor = (Ref(name) for name in ("a", "b", "left", "right", "factor"))
    d = Ref("d")
    f, n = Get(x, 0), Get(x, 1)
    whole = slot("whole-number part", NUMERAL)
    prior = slot("first result awaiting comparison", NUMERAL)
    saved_sign = slot("first benchmark comparison", SIGN)
    remainder = Ref("remainder")
    division = Ref("division")
    decimal_places = wire("decimal positions in denominator", (NUMERAL,), NAT, lambda n: len(n) - 1)
    combine_digits = wire("join whole and fractional decimal fields", MIXED.fields, NUMERAL,
                          lambda w, r, d: (w + r.zfill(len(d) - 1)).lstrip("0") or "0")
    cross = production(
        "Compare cross products", *fields("a", "b"),
        Acquire(prior, call(MUL, Get(a, 0), Get(b, 1))), Bind("right", call(MUL, Get(b, 0), Get(a, 1))),
        Return(call(COMPARE, Access(prior, "take"), right)),
    )
    common = production(
        "Compare at least common denominator", *fields("a", "b"),
        Bind("d", call(COMMON, a, b)),
        Bind("left", call(SCALE_FRACTION, a, Get(call(DIV, d, Get(a, 1)), 0))),
        Bind("right", call(SCALE_FRACTION, b, Get(call(DIV, d, Get(b, 1)), 0))),
        Return(call(COMPARE, Get(left, 0), Get(right, 0))),
    )
    shortcuts = tuple(
        guarded(f"Compare across benchmark {label}", f"separated by {label}",
                lambda q, d=denominator: benchmark_separates(q, d),
                Acquire(saved_sign, call(BENCHMARK, f, Literal(denominator))),
                Bind("right", call(BENCHMARK, n, Literal(denominator))),
                Return(apply(SIGN_ORDER, Access(saved_sign, "take"), right)))
        for label, denominator in (("one", 1), ("one half", 2))
    )
    return (
        op(SCALE_FRACTION, "Scale both fraction fields", *fields("a", "factor"),
           Acquire(prior, call(MUL, Get(a, 0), factor)),
           Bind("d", call(MUL, Get(a, 1), factor)), Return(Pack((Access(prior, "take"), d)))),
        op(REDUCE, "Divide both fields by their GCF",
           Bind("factor", call(GCF, f, n)),
           Acquire(prior, Get(call(DIV, f, factor), 0)),
           Bind("d", Get(call(DIV, n, factor), 0)), Return(Pack((Access(prior, "take"), d)))),
        op(COMMON, "Find the LCM of the denominators", Return(call(LCM, Get(f, 1), Get(n, 1)))),
        op(BENCHMARK, "Compare to a unit fraction",
           Return(call(COMPARE, call(MUL, Get(f, 0), apply(NUMBER, n)), Get(f, 1)))),
        Operation(FRAC_COMPARE, (
            cross, common,
            guarded("Compare numerators directly", "same denominator", same_denominator,
                    Return(call(COMPARE, Get(f, 0), Get(n, 0)))),
            *shortcuts,
        )),
        op(LIKE_ADD, "Add numerators", Return(Pack((call(ADD, Get(f, 0), Get(n, 0)), Get(f, 1))))),
        op(LIKE_SUB, "Subtract numerators", Return(Pack((call(SUB, Get(f, 0), Get(n, 0)), Get(f, 1))))),
        op(DECOMPOSE, "Split off the stated numerator",
           Return(Pack((Pack((n, Get(f, 1))), call(LIKE_SUB, f, Pack((n, Get(f, 1)))))))),
        op(TO_MIXED, "Separate whole quotient and remainder", Bind("division", call(DIV, f, n)),
           Return(Pack((Get(division, 0), Get(division, 1), n)))),
        op(TO_IMPROPER, "Count denominator-sized groups and parts",
           Return(Pack((call(ADD, call(MUL, Get(x, 0), Get(x, 2)), Get(x, 1)), Get(x, 2))))),
        op(IMPROPER, "Compare numerator with denominator", Return(apply(AT_LEAST, f, n))),
        op(MIX_ADD, "Add parts and regroup an improper fractional sum",
           *fields("a", "b"), Acquire(whole, call(ADD, Get(a, 0), Get(b, 0))),
           Bind("d", Get(a, 2)),
           Bind("fraction", call(LIKE_ADD, Pack((Get(a, 1), d)), Pack((Get(b, 1), d)))),
           Bind("remainder", Get(Ref("fraction"), 0)),
           If(apply(AT_LEAST, remainder, d), (
               Update(whole, call(ADD, Access(whole), ONE)), Set("remainder", call(SUB, remainder, d)),
           )),
           Return(Pack((Access(whole, "take"), remainder, d)))),
        Operation(MIX_SUB, (
            production("Subtract mixed parts with borrowing", *fields("a", "b"),
                       Acquire(whole, call(SUB, Get(a, 0), Get(b, 0))), Bind("d", Get(a, 2)),
                       Bind("left", Get(a, 1)), Bind("right", Get(b, 1)),
                       If(apply(AT_LEAST, left, right), (), (
                           Update(whole, call(SUB, Access(whole), ONE)), Set("left", call(ADD, left, d)),
                       )),
                       Bind("difference", call(LIKE_SUB, Pack((left, d)), Pack((right, d)))),
                       Return(Pack((Access(whole, "take"), Get(Ref("difference"), 0), d)))),
            production("Subtract as improper fractions",
                       Return(call(TO_MIXED, call(LIKE_SUB, call(TO_IMPROPER, f), call(TO_IMPROPER, n))))),
        )),
        op(FRAC_PRODUCT, "Multiply the numerator", Return(Pack((call(MUL, Get(f, 0), n), Get(f, 1))))),
        Operation(FRAC_PRODUCT_SIMPLE, (
            production("Multiply then reduce", Return(call(REDUCE, call(FRAC_PRODUCT, x)))),
            production("Cancel before multiplying", *fields("a", "b"),
                       Bind("factor", call(GCF, Get(a, 1), b)),
                       Bind("left", Get(call(DIV, b, factor), 0)),
                       Bind("d", Get(call(DIV, Get(a, 1), factor), 0)),
                       Return(call(REDUCE, Pack((call(MUL, Get(a, 0), left), d))))),
        )),
        op(HUNDREDTHS, "Rescale tenths when needed",
           Match(IS_TENTHS, n,
                 (Return(Pack((apply(SHIFT, f, Literal(1)), Literal("100")))),), (Return(x),))),
        op(TO_DECIMAL, "Place the decimal point by denominator",
           Bind("places", apply(decimal_places, n)),
           Return(apply(WRITE_DECIMAL, apply(PREFIX, f, Ref("places")), apply(SUFFIX, f, Ref("places")), n))),
        op(DECIMAL_MIXED, "Read place-value fields", Return(apply(READ_DECIMAL, x))),
        op(DECIMAL_FRAC, "Read decimal digits as a power-of-ten fraction",
           Bind("parts", call(DECIMAL_MIXED, x)),
           Return(Pack((apply(combine_digits, *(Get(Ref("parts"), i) for i in range(3))), Get(Ref("parts"), 2))))),
        op(MIXED_DECIMAL, "Write the mixed decimal parts", Return(apply(WRITE_DECIMAL, *(Get(x, i) for i in range(3))))),
        op(DECIMAL_COMPARE, "Compare aligned hundredths numerators",
           Bind("left", call(HUNDREDTHS, call(DECIMAL_FRAC, f))),
           Bind("right", call(HUNDREDTHS, call(DECIMAL_FRAC, n))),
           Return(call(COMPARE, Get(left, 0), Get(right, 0)))),
        op(DECIMAL_SUM, "Align and add in hundredths",
           Return(call(TO_DECIMAL, call(LIKE_ADD, call(HUNDREDTHS, call(DECIMAL_FRAC, f)),
                                       call(HUNDREDTHS, call(DECIMAL_FRAC, n)))))),
    )


# Symbolic measurements of lengths, masses, capacities and durations.
# Each unit is measured in a common within-family reference unit.
UNITS = {
    "mm": ("metric length", 1), "cm": ("metric length", 10), "m": ("metric length", 1000),
    "km": ("metric length", 1_000_000),
    "in": ("customary length", 1), "ft": ("customary length", 12), "yd": ("customary length", 36),
    "mi": ("customary length", 63_360),
    "g": ("metric mass", 1), "kg": ("metric mass", 1000),
    "oz": ("customary mass", 1), "lb": ("customary mass", 16),
    "mL": ("metric capacity", 1), "L": ("metric capacity", 1000),
    "cup": ("customary capacity", 1), "pt": ("customary capacity", 2),
    "qt": ("customary capacity", 4), "gal": ("customary capacity", 16),
    "s": ("duration", 1), "min": ("duration", 60), "h": ("duration", 3600), "d": ("duration", 86400),
}
UNIT = Format("unit symbol", lambda n: isinstance(n, str) and n in UNITS)


def conversion_valid(args):
    _, source, target = args
    a, b = UNITS[source], UNITS[target]
    return a[0] == b[0] and a[1] % b[1] == 0


def conversion_factor(source, target):
    return UNITS[source][1] // UNITS[target][1]


UNIT_FACTOR = action("recall unit ratio", "F", (UNIT, UNIT), NUMERAL,
                     lambda a, b: str(conversion_factor(a, b)),
                     domain=lambda q: conversion_valid((None, *q)),
                     relation=lambda q, out: out * UNITS[q[1]][1] == UNITS[q[0]][1])
CONVERT = checked("Convert to smaller units", (NUMERAL, UNIT, UNIT), NUMERAL,
                  lambda n, a, b: n * conversion_factor(a, b), conversion_valid)
UNIT_KIND = Contract("Identify a unit's quantity", UNIT, TEXT, lambda unit, out: out == UNITS[unit][0])
UNIT_DIMENSION = action("recall a unit's dimension", "F", (UNIT,), TEXT, lambda unit: UNITS[unit][0],
                        relation=lambda q, out: q[0] in UNITS and out == UNITS[q[0]][0])
AREA = checked("Rectangle area", (NUMERAL, NUMERAL), NUMERAL, lambda a, b: a * b)
PERIMETER = checked("Rectangle perimeter", (NUMERAL, NUMERAL), NUMERAL, lambda a, b: 2 * (a + b))
AREA_SIDE = checked("Side from rectangle area", (NUMERAL, NUMERAL), NUMERAL, lambda a, b: a // b,
                    lambda q: q[1] != "0" and numeral_value(q[0]) % numeral_value(q[1]) == 0)
PERIMETER_SIDE = checked("Side from rectangle perimeter", (NUMERAL, NUMERAL), NUMERAL, lambda p, a: p // 2 - a,
                         lambda q: numeral_value(q[0]) % 2 == 0 and numeral_value(q[0]) >= 2 * numeral_value(q[1]))
ANGLE = Format("angle in degrees", lambda n: natural_word(n) and numeral_value(n) <= 360, numeral_value)
ANGLE_SUM = checked("Adjacent angle sum", (ANGLE, ANGLE), ANGLE, lambda a, b: a + b,
                    lambda q: sum(map(numeral_value, q)) <= 360)
ANGLE_PART = checked("Missing angle measure", (ANGLE, ANGLE), ANGLE, lambda a, b: a - b,
                     lambda q: q[0] in ("90", "180", "360") and numeral_value(q[0]) >= numeral_value(q[1]))
ANGLE_TURN = checked("Degrees in a fraction of a turn", (FRACTION,), ANGLE, lambda q: 360 * q[0] // q[1],
                     lambda q: numeral_value(q[0][0]) <= numeral_value(q[0][1])
                     and 360 * numeral_value(q[0][0]) % numeral_value(q[0][1]) == 0)
ANGLE_CLASS = Contract("Angle type", ANGLE, TEXT,
                       lambda a, out: out == ({0: "zero", 90: "right", 180: "straight", 360: "full"}.get(a)
                                               or ("acute" if a < 90 else "obtuse" if a < 180 else "reflex")))
TRI_SIDES = Contract("Triangle by side lengths", product(NUMERAL, NUMERAL, NUMERAL), TEXT,
                     lambda q, out: out == ("invalid" if 2 * max(q) >= sum(q) else
                                             {1: "equilateral", 2: "isosceles", 3: "scalene"}[len(set(q))]))
TRI_ANGLES = Contract("Triangle by angle measures", product(ANGLE, ANGLE, ANGLE), TEXT,
                      lambda q, out: out == ("invalid" if min(q) == 0 or sum(q) != 180 else
                                              "acute" if max(q) < 90 else "right" if max(q) == 90 else "obtuse"))
QUAD = checked("Quadrilateral by parallel pairs, right angles and equal sides", (NAT, NAT, BOOL), TEXT,
               lambda p, r, e: ("square" if e else "rectangle") if r == 4 else
               ("rhombus" if e else "parallelogram") if p == 2 else
               "trapezoid" if p == 1 else "other quadrilateral",
               lambda q: q in {(2, 4, True), (2, 4, False), (2, 0, True), (2, 0, False),
                               (1, 2, False), (1, 0, False), (0, 0, False), (0, 1, False), (0, 2, False)})


def at_most(name, fmt, bound):
    return predicate(name, (fmt,), lambda a: numeral_value(a) <= bound, lambda q, out: out == (q[0] <= bound))


def classify_angle(value):
    body = (Return(Literal("full")),)
    for limit, kind in reversed(((0, "zero"), (89, "acute"), (90, "right"), (179, "obtuse"),
                                 (180, "straight"), (359, "reflex"))):
        body = (If(apply(at_most(f"angle at most {limit} degrees", ANGLE, limit), value),
                   (Return(Literal(kind)),), body),)
    return body


def geometry_operations():
    a, b, c = (Ref(name) for name in ("a", "b", "c"))
    right_count = Guard("four right angles", lambda n: n == 4)
    parallelogram = Guard("two parallel pairs", lambda n: n == 2)
    trapezoid = Guard("one parallel pair", lambda n: n == 1)
    as_numeral = wire("read degree numeral", (ANGLE,), NUMERAL, lambda n: n)
    as_angle = wire("label numeral in degrees", (NUMERAL,), ANGLE, lambda n: n)
    return (
        op(UNIT_KIND, "Recall what the unit measures", Return(apply(UNIT_DIMENSION, x))),
        op(CONVERT, "Scale by the unit ratio", *fields("a", "b", "c"),
           Return(call(MUL, a, apply(UNIT_FACTOR, b, c)))),
        op(AREA, "Multiply the side lengths", Return(call(MUL, x))),
        op(PERIMETER, "Sum adjacent sides and double", Return(call(MUL, call(ADD, x), Literal("2")))),
        op(AREA_SIDE, "Divide area by known side", Return(Get(call(DIV, x), 0))),
        op(PERIMETER_SIDE, "Halve perimeter then subtract known side",
           Return(call(SUB, Get(call(DIV, Get(x, 0), Literal("2")), 0), Get(x, 1)))),
        op(ANGLE_SUM, "Add adjacent measures", Return(apply(as_angle, call(ADD, *(apply(as_numeral, Get(x, i)) for i in range(2)))))),
        op(ANGLE_PART, "Subtract from the known whole angle", Return(apply(as_angle, call(SUB, *(apply(as_numeral, Get(x, i)) for i in range(2)))))),
        op(ANGLE_TURN, "Scale 360 degrees by the fraction of a turn",
           Return(apply(as_angle, Get(call(DIV, call(MUL, Literal("360"), Get(Get(x, 0), 0)), Get(Get(x, 0), 1)), 0)))),
        op(ANGLE_CLASS, "Classify against degree boundaries", *classify_angle(x)),
        op(TRI_SIDES, "Check triangle inequalities and side equalities", *fields("a", "b", "c"),
           *(If(apply(AT_LEAST, largest, call(ADD, first, second)), (Return(Literal("invalid")),))
             for largest, first, second in ((a, b, c), (b, a, c), (c, a, b))),
           If(apply(EQUAL, a, b), (
               If(apply(EQUAL, b, c), (Return(Literal("equilateral")),)),
               Return(Literal("isosceles")),
           )),
           If(apply(EQUAL, a, c), (Return(Literal("isosceles")),)),
           If(apply(EQUAL, b, c), (Return(Literal("isosceles")),)),
           Return(Literal("scalene"))),
        op(TRI_ANGLES, "Check the angle sum and find the largest angle", *fields("a", "b", "c"),
           Bind("a_degrees", apply(as_numeral, a)), Bind("b_degrees", apply(as_numeral, b)),
           Bind("c_degrees", apply(as_numeral, c)),
           If(apply(EQUAL, call(ADD_THREE, Ref("a_degrees"), Ref("b_degrees"), Ref("c_degrees")), Literal("180")),
              (), (Return(Literal("invalid")),)),
           *(If(apply(IS_ZERO, Ref(f"{name}_degrees")), (Return(Literal("invalid")),)) for name in ("a", "b", "c")),
           Bind("largest", a), Bind("largest_degrees", Ref("a_degrees")),
           If(apply(AT_LEAST, Ref("b_degrees"), Ref("largest_degrees")),
              (Set("largest", b), Set("largest_degrees", Ref("b_degrees")))),
           If(apply(AT_LEAST, Ref("c_degrees"), Ref("largest_degrees")), (Set("largest", c),)),
           Return(call(ANGLE_CLASS, Ref("largest")))),
        op(QUAD, "Classify by symbolic quadrilateral attributes", *fields("a", "b", "c"),
           Match(right_count, b, (Match(BOOL_TRUE, c, (Return(Literal("square")),), (Return(Literal("rectangle")),)),)),
           Match(parallelogram, a, (Match(BOOL_TRUE, c, (Return(Literal("rhombus")),),
                                         (Return(Literal("parallelogram")),)),)),
           Match(trapezoid, a, (Return(Literal("trapezoid")),)),
           Return(Literal("other quadrilateral"))),
    )


def build() -> Specification:
    return build_with_units()[0]


def build_with_units():
    """Return the specification and the reporting unit of each operation."""
    sum_est = estimated("Sum estimate", ADD, lambda a, b, p: nearest(a, p) + nearest(b, p),
                        lambda q: q[2] > 0)
    sub_est = estimated("Difference estimate", SUB, lambda a, b, p: nearest(a, p) - nearest(b, p),
                        lambda q: q[2] > 0 and numeral_value(q[0]) >= numeral_value(q[1]))
    mul_est = estimated("Product estimate", MUL, lambda a, b, p: nearest(a, p) * nearest(b, p),
                        lambda q: q[2] > 0)
    arithmetic = arithmetic_operations()
    division = division_operations()
    multiplication_goals = {D, ROW, MUL, PRODUCT, TRIM_PAIR}
    number_theory_goals = {DIVIDES, FACTORS, PRIME, MULTIPLES, GCF, LCM}
    units = (
        expression_operations(),
        place_operations(),
        (*[o for o in arithmetic if o.contract not in multiplication_goals], sum_est, sub_est),
        (*[o for o in arithmetic if o.contract in multiplication_goals],
         *[o for o in division if o.contract in number_theory_goals], mul_est),
        tuple(o for o in division if o.contract not in number_theory_goals),
        fraction_operations(),
        geometry_operations(),
    )
    profiles = (
        (MULTIPLICATIVE_FACTOR, ("24", "6"), ("35", "5"), ("120", "8")),
        (EXPR_ADD, ("7", "3", "4"), ("15", "2", "9"), ("6", "12", "3")),
        (EXPR_DIV, ("8", "3", "4"), ("12", "6", "8"), ("25", "4", "5")),
        (EXPR_MUL, ("6", "12", "3"), ("7", "36", "9"), ("2", "42", "6")),
        (PATTERN, ("2", ("+", "3"), 4), ("5", ("×", "2"), 4), ("11", ("+", "9"), 3)),
        (RECOGNIZE, ("2", "4", "6"), ("3", "6", "12"), ("7", "7", "7")),
        (DIGIT_VALUE, ("42", 0), ("3204", 2), ("6051903", 6)),
        (EXPAND, "42", "4020", "6010903"),
        (FOLD, ("40", "2"), ("4000", "20"), ("6000000", "10000", "900", "3")),
        (REGROUP, ("46", 0, 1), ("407", 0, 2), ("50403", 2, 4)),
        (COMPARE, ("6", "13"), ("42", "43"), ("7034", "7034"), ("8675300", "8675309")),
        (ROUND, ("34", 1), ("36", 1), ("495", 1), ("99951", 2), ("2745432", 5)),
        (ADD, ("23", "46"), ("58", "67"), ("347", "86"), ("519", "483"),
         ("70312", "27609"), ("4925671", "1487659")),
        (SUB, ("74", "32"), ("53", "28"), ("403", "57"), ("721", "386"),
         ("70000", "135"), ("6000000", "1827453")),
        (ADD_THREE, ("25", "46", "37"), ("209", "65", "148"), ("1402", "3027", "92")),
        (sum_est.contract, ("47", "36", 1), ("229", "382", 2), ("2876", "3912", 3)),
        (sub_est.contract, ("62", "19", 1), ("579", "293", 2), ("5021", "2798", 3)),
        (PRODUCT, ("18", "4"), ("245", "6"), ("26", "34"), ("32", "10"), ("7", "100"),
         ("41", "1000"), ("60", "40"), ("26", "9"), ("15", "8")),
        (TRIM_PAIR, ("60", 1), ("5700", 2), ("81000", 3)),
        (DIVIDES, ("4", "24"), ("5", "24"), ("7", "42")),
        (FACTORS, "6", "12", "13", "16"),
        (PRIME, "1", "7", "15"),
        (MULTIPLES, ("3", 3), ("7", 4), ("12", 3)),
        (GCF, ("8", "12"), ("9", "15"), ("14", "21")),
        (LCM, ("3", "4"), ("4", "6"), ("5", "10")),
        (mul_est.contract, ("18", "43", 1), ("72", "34", 1), ("184", "285", 2)),
        (QUOTIENT, ("8", "2"), ("56", "7"), ("43", "5"), ("603", "3"), ("1234", "5"),
         ("540", "30"), ("850", "10"), ("1460", "100"), ("6007", "1000")),
        (DIVIDEND, ("5", "8", "3"), ("6", "9", "0"), ("4", "20", "1")),
        (REMAINDER, ("43", "5", "8"), ("54", "6", "9"), ("81", "4", "20")),
        (DIV_EST, ("87", "19", 1), ("576", "198", 2), ("3174", "760", 2)),
        (TO_MIXED, ("9", "4"), ("12", "3"), ("17", "5")),
        (TO_IMPROPER, ("2", "1", "4"), ("3", "2", "5"), ("5", "0", "6")),
        (IMPROPER, ("2", "3"), ("4", "4"), ("13", "7")),
        (SCALE_FRACTION, (("1", "2"), "2"), (("2", "3"), "3"), (("3", "5"), "4")),
        (COMMON, (("1", "4"), ("5", "6")), (("2", "3"), ("1", "9")), (("3", "8"), ("1", "4"))),
        (REDUCE, ("8", "12"), ("5", "7"), ("12", "6")),
        (FRAC_COMPARE, (("1", "4"), ("3", "4")), (("2", "3"), ("3", "5")),
         (("2", "6"), ("1", "3")), (("3", "8"), ("5", "8")), (("5", "4"), ("4", "7"))),
        (LIKE_ADD, (("1", "7"), ("2", "7")), (("3", "8"), ("5", "8")), (("5", "6"), ("4", "6"))),
        (LIKE_SUB, (("5", "7"), ("2", "7")), (("7", "8"), ("7", "8")), (("13", "6"), ("4", "6"))),
        (DECOMPOSE, (("5", "7"), "2"), (("7", "8"), "4"), (("13", "6"), "5")),
        (MIX_ADD, (("2", "1", "5"), ("1", "2", "5")), (("3", "3", "4"), ("2", "1", "4")),
         (("8", "5", "6"), ("4", "4", "6"))),
        (MIX_SUB, (("4", "3", "5"), ("1", "2", "5")), (("4", "1", "5"), ("1", "3", "5")),
         (("9", "0", "8"), ("2", "7", "8"))),
        (FRAC_PRODUCT, (("1", "4"), "3"), (("3", "5"), "2"), (("5", "8"), "6")),
        (FRAC_PRODUCT_SIMPLE, (("1", "6"), "3"), (("3", "5"), "10"), (("5", "8"), "6")),
        (HUNDREDTHS, ("4", "10"), ("97", "100"), ("15", "10")),
        (TO_DECIMAL, ("6", "10"), ("3", "100"), ("125", "100")),
        (MIXED_DECIMAL, ("2", "5", "10"), ("1", "3", "100"), ("10", "0", "100")),
        (DECIMAL_FRAC, "0.6", "0.03", "1.25"),
        (DECIMAL_MIXED, "0.6", "2.03", "10.00"),
        (DECIMAL_COMPARE, ("0.5", "0.50"), ("1.03", "1.3"), ("2.4", "1.99")),
        (DECIMAL_SUM, ("0.4", "0.35"), ("0.8", "0.32"), ("1.2", "0.09")),
        (UNIT_KIND, "ft", "kg", "mL", "h"),
        (CONVERT, ("2", "m", "cm"), ("4", "yd", "ft"), ("3", "kg", "g"), ("6", "L", "mL"),
         ("3", "h", "min"), ("2", "gal", "cup"), ("5", "lb", "oz")),
        (AREA, ("8", "6"), ("12", "7"), ("23", "12")),
        (PERIMETER, ("8", "6"), ("12", "7"), ("23", "12")),
        (AREA_SIDE, ("48", "8"), ("84", "7"), ("276", "12")),
        (PERIMETER_SIDE, ("28", "8"), ("38", "7"), ("70", "23")),
        (ANGLE_SUM, ("30", "45"), ("60", "120"), ("125", "85")),
        (ANGLE_PART, ("90", "32"), ("180", "47"), ("360", "213")),
        (ANGLE_TURN, (("1", "4"),), (("1", "2"),), (("3", "4"),)),
        (ANGLE_CLASS, "0", "35", "90", "110", "180", "260", "360"),
        (TRI_SIDES, ("3", "3", "3"), ("4", "7", "7"), ("3", "4", "5"), ("2", "3", "5")),
        (TRI_ANGLES, ("90", "30", "60"), ("100", "40", "40"), ("70", "60", "50"), ("30", "30", "30")),
        (QUAD, (2, 4, True), (2, 4, False), (2, 0, True), (2, 0, False), (1, 2, False), (0, 0, False)),
    )
    paper = {ADD, SUB, FOLD, EXPAND, ADD_THREE, PRODUCT, QUOTIENT, AREA_SIDE, mul_est.contract}
    requests = tuple(request(goal, *examples, tool=Tool.PAPER if goal in paper else Tool.MENTAL)
                     for goal, *examples in profiles)
    requests += (request(ADD, ("23", "46"), ("58", "67"), ("347", "86")),
                 request(SUB, ("74", "32"), ("53", "28"), ("403", "57")))
    presentation = Presentation(tuple(o for unit in units for o in unit))
    reporting_units = {o.contract: unit for unit, operations in enumerate(units, 1) for o in operations}
    return Specification(arithmetic_theory(), presentation, requests), reporting_units
