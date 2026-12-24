"""Bare Grade 4 R0 declarations and public prompt spellings.

Corpus labels and the seed/holdout split are metadata outside the R0 input.
"""
from dataclasses import dataclass
from string import digits

from mastery_dag.r01.domains import decimal
from mastery_dag.r01.model import (
    Atom, Constructor, Format, Law, Presentation, PublicType, Representation,
    Request, Term, Test, Theory, TheoryTest, Tree, conjunction, eq, fun, var,
)

N, Z, WORD = "N", "Z", "word"
RAW = Format(WORD)
LEADING_ZERO = conjunction(Test("label", label="first0"), Test("exists", (0, 0)))
CANONICAL = Format(WORD, (LEADING_ZERO,))
POSITIVE = Format(WORD, (Test("label", label="first0"),))
TWO_DIGITS = Format(WORD, (
    LEADING_ZERO,
    Test("exists", (0, 0, 0)),
    conjunction(Test("root"), Test("not", children=(Test("exists", (0, 0)),))),
))


def add(x, y):
    return fun("+" if x.sort == N else "+Z", x.sort, x, y)


def mul(x, y):
    return fun("*" if x.sort == N else "*Z", x.sort, x, y)


def numeral(n):
    if n == 0:
        return fun("0", N)
    one = fun("1", N)
    term = one
    for _ in range(1, n):
        term = add(term, one)
    return term


def child(i):
    return Term("child", i, N)


def tree(label, *children):
    return Tree("node", label, children)


def word(number):
    first, *rest = str(number)
    tail = tree("empty")
    for digit in reversed(rest):
        tail = tree("digit" + digit, tail)
    return tree("first" + first, tail)


def spell(*numbers):
    return tuple(map(word, numbers))


def request(inputs, outputs, *goals, requirements=(), witnesses=()):
    return Request((), inputs, outputs, (), goals, requirements, witnesses)


@dataclass(frozen=True, slots=True)
class Benchmark:
    family: str
    label: str
    presentation: Presentation
    request: Request
    raw: tuple[Tree, ...]
    held_out: bool = False


def samples(family, presentation, req, seeds, held=()):
    for holdout, rows in ((False, seeds), (True, held)):
        for label, raw in rows:
            yield Benchmark(family, label, presentation, req, raw, holdout)


def expression_cases(theory, words):
    exp = Format("expression")
    representation = Representation({**words.types, exp.type: PublicType(N)}, {
        **words.constructors,
        "literal": Constructor("literal", exp.type, (WORD,), child(0)),
        "+": Constructor("+", exp.type, (exp.type, exp.type), add(child(0), child(1))),
        "*": Constructor("*", exp.type, (exp.type, exp.type), mul(child(0), child(1))),
    })
    x, y = (var(s, N) for s in "xy")
    req = request((("x", exp),), (("y", CANONICAL),), eq(x, y))

    def lit(n):
        return tree("literal", word(n))

    yield from samples("mixed expression", Presentation(theory, representation, (req,)), req, (
        ("2 + 3*4", (tree("+", lit(2), tree("*", lit(3), lit(4))),)),
        ("3*5 + 2", (tree("+", tree("*", lit(3), lit(5)), lit(2)),)),
    ), (("2*6 + 3*4", (tree("+", tree("*", lit(2), lit(6)), tree("*", lit(3), lit(4))),)),))


def place_value_cases(theory, words):
    coefficient = "coefficient"
    expanded = Format("two-place expansion", (Test("label", (0,), "coefficient0"),))
    constructors = {
        **words.constructors,
        **{f"coefficient{d}": Constructor(f"coefficient{d}", coefficient, (), numeral(int(d)))
           for d in digits},
        "tens-plus-ones": Constructor("tens-plus-ones", expanded.type, (coefficient, coefficient),
                                     add(mul(child(0), numeral(10)), child(1))),
    }
    representation = Representation({**words.types, coefficient: PublicType(N),
                                     expanded.type: PublicType(N)}, constructors)
    x, y = (var(s, N) for s in "xy")
    forward = request((("x", TWO_DIGITS),), (("y", expanded),), eq(x, y))
    backward = request((("x", expanded),), (("y", TWO_DIGITS),), eq(x, y))
    presentation = Presentation(theory, representation, (forward, backward))

    def expansion(a, b):
        return (tree("tens-plus-ones", tree(f"coefficient{a}"), tree(f"coefficient{b}")),)

    yield from samples("standard to expanded", presentation, forward, (
        ("34 to expanded", spell(34)), ("21 to expanded", spell(21)),
    ), (("90 to expanded", spell(90)),))
    yield from samples("expanded to standard", presentation, backward, (
        ("3*10+4 to standard", expansion(3, 4)), ("2*10+1 to standard", expansion(2, 1)),
    ), (("9*10+0 to standard", expansion(9, 0)),))

    t, u, a, b = (var(s, N) for s in ("t", "u", "a", "b"))
    ten, one = numeral(10), numeral(1)
    regroup = request((("t", POSITIVE), ("u", RAW)), (("a", CANONICAL), ("b", CANONICAL)),
                      eq(t, add(a, one)), eq(add(mul(ten, t), u), add(mul(ten, a), b)))
    yield from samples("one-ten regrouping", Presentation(theory, words, (regroup,)), regroup, (
        ("3 tens 4 ones, regroup one ten", spell(3, 4)),
        ("2 tens 1 one, regroup one ten", spell(2, 1)),
    ), (("5 tens 9 ones, regroup one ten", spell(5, 9)),))


def comparison_cases(theory, words):
    order = "order"
    labels = ("less", "equal", "greater")
    a, b, k = (var(s, N) for s in "abk")
    x, y = (var(s, N) for s in "xy")

    def compare(left, right, relation):
        return Atom("comparison", (left, right, relation))

    strict = eq(add(a, add(k, numeral(1))), b)
    laws = (
        Law("equal comparison", (a,), (), (), (compare(a, a, fun("equal", order)),)),
        Law("positive difference", (a, b, k), (strict,), (),
            (compare(a, b, fun("less", order)),)),
        Law("negative difference", (a, b, k), (strict,), (),
            (compare(b, a, fun("greater", order)),)),
    )
    comparison_theory = Theory((N, order), {
        **theory.functions, **{label: ((), order) for label in labels},
    }, {"comparison": (N, N, order)}, theory.laws + laws)
    representation = Representation({**words.types, order: PublicType(order)}, {
        **words.constructors,
        **{label: Constructor(label, order, (), fun(label, order)) for label in labels},
    })
    req = request((("x", RAW), ("y", RAW)), (("c", Format(order)),), compare(x, y, var("c", order)))
    yield from samples("whole-number comparison",
                       Presentation(comparison_theory, representation, (req,)), req, (
        ("19 ? 20", spell(19, 20)), ("34 ? 43", spell(34, 43)),
        ("21 ? 21", spell(21, 21)), ("9 ? 7", spell(9, 7)),
    ), (("99 ? 100", spell(99, 100)),))


def whole_number_cases(theory, words):
    x, y, z, w = (var(s, N) for s in "xyzw")
    pair = (("x", RAW), ("y", RAW))
    answer = (("z", CANONICAL),)
    addition = request(pair, answer, eq(add(x, y), z))
    multiplication = request(pair, answer, eq(mul(x, y), z))
    subtraction = request(pair, answer, eq(add(z, y), x),
                          requirements=(TheoryTest((w,), (eq(add(w, y), x),)),))
    exact = request((("x", RAW), ("y", POSITIVE)), answer, eq(mul(y, z), x),
                    requirements=(TheoryTest((w,), (eq(mul(y, w), x),)),))
    r, gap = (var(s, N) for s in ("r", "gap"))
    remainder = request(exact.inputs, answer + (("r", CANONICAL),),
                        eq(x, add(mul(y, z), r)), eq(add(r, add(gap, numeral(1))), y),
                        witnesses=(gap,))
    presentation = Presentation(theory, words, (addition, multiplication, subtraction, exact, remainder))

    def pairs(operator, operands):
        return tuple((f"{a}{operator}{b}", spell(a, b)) for a, b in operands)

    yield from samples("addition", presentation, addition,
                       pairs("+", ((7, 8), (19, 1), (29, 1), (39, 1), (23, 14), (47, 58))),
                       pairs("+", ((199, 1), (127, 85))))
    yield from samples("multiplication", presentation, multiplication,
                       pairs("*", ((23, 10), (4, 100), (3, 4), (6, 7), (12, 3), (23, 4), (12, 13))),
                       pairs("*", ((24, 17),)))
    yield from samples("subtraction", presentation, subtraction, pairs("-", ((15, 7), (42, 18))))
    yield from samples("exact division", presentation, exact, pairs("/", ((12, 3),)))
    yield from samples("division with remainder", presentation, remainder,
                       (("14/3 with remainder", spell(14, 3)),))


def fraction_cases(theory, words):
    a, b, d, h, p, q, r, gap = (var(s, N) for s in ("a", "b", "d", "h", "p", "q", "r", "gap"))
    one = numeral(1)
    fraction = (("p", CANONICAL), ("q", POSITIVE))
    summed = request((("a", RAW), ("b", RAW), ("d", POSITIVE)), fraction,
                     eq(add(a, b), p), eq(d, q))
    product = request((("a", RAW), ("d", POSITIVE), ("b", RAW)), fraction,
                      eq(mul(a, b), p), eq(d, q))
    improper = request((("h", RAW), ("a", RAW), ("d", POSITIVE)), fraction,
                       eq(add(mul(h, d), a), p), eq(d, q),
                       requirements=(TheoryTest((gap,), (eq(add(a, add(gap, one)), d),)),))
    mixed = request((("a", RAW), ("d", POSITIVE)),
                    (("h", CANONICAL), ("r", CANONICAL), ("q", POSITIVE)),
                    eq(a, add(mul(h, d), r)), eq(q, d), eq(add(r, add(gap, one)), d),
                    witnesses=(gap,))
    presentation = Presentation(theory, words, (summed, product, improper, mixed))
    yield from samples("same-denominator sum", presentation, summed, (
        ("2/5 + 1/5", spell(2, 1, 5)), ("3/7 + 2/7", spell(3, 2, 7)),
    ), (("7/15 + 8/15", spell(7, 8, 15)),))
    yield from samples("fraction times whole", presentation, product, (
        ("2/5 * 3", spell(2, 5, 3)), ("1/7 * 2", spell(1, 7, 2)),
    ), (("3/7 * 4", spell(3, 7, 4)),))
    yield from samples("mixed to improper", presentation, improper, (("1 2/5 to improper", spell(1, 2, 5)),))
    yield from samples("improper to mixed", presentation, mixed, (("7/5 to mixed", spell(7, 5)),))

    s, t = (var(v, Z) for v in "st")
    reduction = request((("a", RAW), ("d", POSITIVE)), fraction,
                        eq(mul(a, q), mul(p, d)),
                        eq(add(mul(s, embed(p)), mul(t, embed(q))), fun("1Z", Z)),
                        witnesses=(s, t))
    yield from samples("fraction reduction", Presentation(with_integers(theory), words, (reduction,)),
                       reduction, (("6/8 to lowest terms", spell(6, 8)),))


def embed(term):
    return fun("embed", Z, term)


def with_integers(naturals):
    """R0 §4's signed-fraction basis for the Bézout test."""
    x, y, z = (var(s, Z) for s in "xyz")
    n = var("n", N)
    zero, one = (fun(label, Z) for label in ("0Z", "1Z"))
    laws = (
        Law("integer additive association", (x, y, z), (), (),
            (eq(add(add(x, y), z), add(x, add(y, z))),)),
        Law("integer additive identity", (x,), (), (), (eq(add(x, zero), x),)),
        Law("integer additive inverse", (x,), (), (), (eq(add(x, fun("negative", Z, x)), zero),)),
        Law("integer multiplicative association", (x, y, z), (), (),
            (eq(mul(mul(x, y), z), mul(x, mul(y, z))),)),
        Law("integer multiplicative identity", (x,), (), (), (eq(mul(x, one), x),)),
        Law("integer multiplicative symmetry", (x, y), (), (), (eq(mul(x, y), mul(y, x)),)),
        Law("integer distribution", (x, y, z), (), (),
            (eq(mul(x, add(y, z)), add(mul(x, y), mul(x, z))),)),
        Law("natural zero inclusion", (), (), (), (eq(embed(numeral(0)), zero),)),
        Law("natural successor inclusion", (n,), (), (),
            (eq(embed(add(n, numeral(1))), add(embed(n), one)),)),
    )
    return Theory((N, Z), {
        **naturals.functions,
        "0Z": ((), Z), "1Z": ((), Z), "+Z": ((Z, Z), Z), "*Z": ((Z, Z), Z),
        "negative": ((Z,), Z), "embed": ((N,), Z),
    }, {}, naturals.laws + laws)


def decimal_fraction_cases(theory, words):
    # The public values count hundredths. The fixed-point label declares
    # the precision, e.g. 0.dd with coefficient 3 writes 0.03.
    fraction = Format("decimal fraction", (
        conjunction(Test("label", label="tenths"), Test("exists", (0, 0, 0))),
        conjunction(Test("label", label="hundredths"), Test("exists", (0, 0, 0, 0))),
        LEADING_ZERO,
    ))
    fixed = Format("fixed decimal", (
        conjunction(Test("label", label="0.d"), Test("exists", (0, 0, 0))),
        conjunction(Test("label", label="0.dd"), Test("exists", (0, 0, 0, 0))),
        LEADING_ZERO,
    ))
    representation = Representation({
        **words.types, fraction.type: PublicType(N), fixed.type: PublicType(N),
    }, {
        **words.constructors,
        **{label: Constructor(label, type_, (WORD,), body)
           for label, type_, body in (
               ("tenths", fraction.type, mul(numeral(10), child(0))),
               ("hundredths", fraction.type, child(0)),
               ("0.d", fixed.type, mul(numeral(10), child(0))),
               ("0.dd", fixed.type, child(0)),
           )},
    })
    x, y = (var(s, N) for s in "xy")
    forward = request((("x", fraction),), (("y", fixed),), eq(x, y))
    backward = request((("x", fixed),), (("y", fraction),), eq(x, y))
    presentation = Presentation(theory, representation, (forward, backward))
    yield from samples("fraction to decimal", presentation, forward, (
        ("3/10 to decimal", (tree("tenths", word(3)),)),
        ("7/10 to decimal", (tree("tenths", word(7)),)),
    ), (("37/100 to decimal", (tree("hundredths", word(37)),)),))
    yield from samples("decimal to fraction", presentation, backward, (
        ("0.3 to fraction", (tree("0.d", word(3)),)),
        ("0.7 to fraction", (tree("0.d", word(7)),)),
    ), (("0.37 to fraction", (tree("0.dd", word(37)),)),))


def measurement_cases(theory, words):
    x, y, z = (var(s, N) for s in "xyz")
    for source, target, tens, seeds in (("m", "cm", 10, (1, 3)), ("hr", "min", 6, (1, 2))):
        src, dst = (Format(unit, (LEADING_ZERO,)) for unit in (source, target))
        factor = mul(numeral(tens), numeral(10))
        representation = Representation({
            **words.types, source: PublicType(N), target: PublicType(N),
        }, {
            **words.constructors,
            source: Constructor(source, source, (WORD,), mul(factor, child(0))),
            target: Constructor(target, target, (WORD,), child(0)),
        })
        req = request((("x", src),), (("y", dst),), eq(x, y))
        presentation = Presentation(theory, representation, (req,))

        def conversions(values):
            return tuple((f"{n} {source} to {target}", (tree(source, word(n)),)) for n in values)

        yield from samples(f"{source} to {target}", presentation, req, conversions(seeds), conversions((12,)))

    # All three fields measure degrees.
    req = request((("x", RAW), ("y", RAW)), (("z", CANONICAL),), eq(add(x, y), z))
    yield from samples("angle addition", Presentation(theory, words, (req,)), req, (
        ("35° + 55°", spell(35, 55)), ("20° + 30°", spell(20, 30)),
    ), (("125° + 55°", spell(125, 55)),))


def benchmarks():
    """Representative prompt sequences. Only the R0 triple and raw reach Wake."""
    basis, _, _ = decimal()
    for build in (expression_cases, place_value_cases, comparison_cases, whole_number_cases,
                  fraction_cases, decimal_fraction_cases, measurement_cases):
        yield from build(basis.theory, basis.representation)
