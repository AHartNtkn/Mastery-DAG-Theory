"""Problems for both programs, with their right answers: every small one, and some larger."""
from fractions import Fraction
from math import gcd, lcm

from board import EDGE


def number(name, n, tenths=()):
    """The squares of line `name` that show n."""
    digits = [int(d) for d in reversed(str(n))]
    out = [((name, i), digits[i] if i < len(digits) else "_") for i in range(EDGE)]
    return out + [((name, -1 - i), tenths[i] if i < len(tenths) else "_") for i in range(3)]


def read(board, name):
    line = {i: s for i, s in board.lines.get(name, {}).items()}
    i, out = 0, ""
    while line.get(i, "?") != "_":
        out, i = str(line.get(i, "?")) + out, i + 1
        if i > EDGE:
            return "?"
    after = ""
    i = -1
    while line.get(i, "_") != "_":
        after, i = after + str(line[i]), i - 1
    return out + ("." + after if after else "")


def ask(question, givens, wanted=1):
    """Lines given0.. hold the numbers; the answers go to answer0.. ."""
    signs, args = [], []
    for k, g in enumerate(givens):
        args.append(f"given{k}")
        signs += number(args[-1], *g) if isinstance(g, tuple) else number(args[-1], g)
    return [(question, (*args, *(f"answer{k}" for k in range(wanted))))], signs


def cmp(a, b):
    return "<" if a < b else ">" if a > b else "="


def expressions(depth, top):
    if depth == 0:
        return [((n,), n, 3) for n in top]
    small = expressions(depth - 1, top)
    out = dict.fromkeys(small)
    for s, a, p in small:
        for t, b, q in small:
            for op, level in (("+", 1), ("-", 1), ("*", 2), ("/", 2)):
                if op == "-" and a < b or op == "/" and (b == 0 or a % b):
                    continue
                left = s if p >= level else ("(",) + s + (")",)
                right = t if q > level else ("(",) + t + (")",)
                v = {"+": a + b, "-": a - b, "*": a * b, "/": a // b if b else 0}[op]
                out[left + (op,) + right, v, level] = None
    return list(out)


def expression(tokens):
    marks, signs = [("value", ("text", "answer0"))], [(("text", -1), "_"), (("text", len(tokens)), "_")]
    for i, t in enumerate(tokens):
        if isinstance(t, int):
            marks.append(("num", ("text", i, f"number{i}")))
            signs += number(f"number{i}", t) + [(("text", i), "n")]
        else:
            signs.append((("text", i), t))
    return marks, signs


SIGNS = {"compare", "prime", "comparefractions", "comparedecimals"}


def answer(board, question, right):
    if question in SIGNS:
        return [board.signs.get(("answer0", 0), "?")]
    if question == "factors":
        return sorted(int(read(board, a[1])) for a, _ in board.index.get("entry", ()))
    return [read(board, f"answer{k}") for k in range(len(right))]


def problems(size=1):
    """(question, (marks, signs), right answer). Size 2 goes further, to see whether anything changes."""
    def p(q, givens, *right):
        return q, ask(q, givens, len(right)), [r if isinstance(r, str) else str(r) for r in right]

    def sign(q, givens, right):
        m, s = ask(q, givens, 0)
        return q, ([(q, m[0][1] + (("answer0", 0),))], s), [right]

    small = range(24 * size)
    long = [0, 5, 9, 10, 37, 60, 99, 100, 101, 105, 128, 305, 503, 640, 999, 1000, 4582]
    pairs = {(a, b) for a in small for b in small} | {(a, b) for a in long for b in long}
    pairs |= {(a, b) for a in range(0, 100 * size) for b in range(0, 100 * size, 7)}
    for a, b in sorted(pairs):
        yield p("add", (a, b), a + b)
        yield sign("compare", (a, b), cmp(a, b))
        if a >= b:
            yield p("subtract", (a, b), a - b)
        if a * b < 10 ** 7 and (a + b) % 3 == 0 or a < 12 and b < 12:
            yield p("multiply", (a, b), a * b)
        if b and a // b < 10 ** 4 and ((a + 2 * b) % 5 == 0 or a < 12 and b < 12):
            yield p("divide", (a, b), a // b, a % b)
            yield p("tomixed", (a, b), a // b, a % b)
    for a in range(1, 20 * size):
        for b in range(1, 20 * size):
            yield p("gcd", (a, b), gcd(a, b))
            if (a + b) % 3 == 0:
                yield p("lcm", (a, b), lcm(a, b))
    for a, b in [(48, 18), (96, 60), (128, 48), (105, 45)]:
        yield p("gcd", (a, b), gcd(a, b))
    for a in range(1, 50 if size == 1 else 145):
        yield "factors", ask("factors", (a,)), sorted({x for d in range(1, a + 1) if a % d == 0 for x in (d,)})
        yield sign("prime", (a,), "yes" if a > 1 and all(a % d for d in range(2, a)) else "no")
    for a in [*range(0, 130), *range(130, 1200 * size, 23)]:
        for k in range(len(str(a))):
            yield p("worth", (a, 10 ** k), a // 10 ** k % 10 * 10 ** k)
        for q in (10, 100, 1000):
            yield p("round", (a, q), (a + q // 2) // q * q)
    m = 5 if size == 1 else 7
    fr = [(a, b) for b in range(1, m + 1) for a in range(0, b + 1)] + [(7, 12), (5, 18), (9, 10)]
    for a, b in fr + [(12, 48), (36, 48), (10, 100), (50, 100)]:
        g = gcd(a, b)
        yield p("reduce", (a, b), a // g, b // g)
        for k in range(0, 13, 3):
            f = Fraction(a * k, b)
            yield p("scale", (a, b, k), f.numerator, f.denominator)
            yield p("toimproper", (k, a, b), k * b + a)
    for i, (a, b) in enumerate(fr):
        for j, (c, d) in enumerate(fr):
            x, y = Fraction(a, b), Fraction(c, d)
            yield sign("comparefractions", (a, b, c, d), cmp(x, y))
            if (i + j) % 2 == 0 or size == 2:
                yield p("addfractions", (a, b, c, d), (x + y).numerator, (x + y).denominator)
                if x >= y:
                    yield p("subtractfractions", (a, b, c, d), (x - y).numerator, (x - y).denominator)
    decs = [(w, (t,)) for w in (0, 3, 12) for t in (0, 4, 5, 9)] + \
           [(w, (t, h)) for w in (0, 3, 10) for t in (0, 4, 9) for h in (0, 5, 7)]
    for w, t in decs:
        n, d = int(str(w) + "".join(map(str, t))), 10 ** len(t)
        yield p("todecimal", (n, d), f"{w}." + "".join(map(str, t)))
        f = Fraction(n, d)
        yield p("fromdecimal", ((w, t),), f.numerator, f.denominator)
        for v, u in decs:
            yield sign("comparedecimals", ((w, t), (v, u)), cmp(f, Fraction(int(str(v) + "".join(map(str, u))), 10 ** len(u))))
    for t, v, _ in expressions(2, (2, 6)):
        yield "value", expression(t), [str(v)]
    for t, v in [((12, "+", 30, "/", 6, "*", 2), 22), (("(", 40, "-", 4, ")", "*", 11), 396), ((100, "-", 1, "-", 9), 90)]:
        yield "value", expression(t), [str(v)]


# French ---------------------------------------------------------------------

REGULAR = {"je": "e", "tu": "es", "il": "e", "nous": "ons", "vous": "ez", "ils": "ent"}
BY_HEART = {"aller": ["vais", "vas", "va", "allons", "allez", "vont"],
            "être": ["suis", "es", "est", "sommes", "êtes", "sont"]}


def french(size=1):
    for n, (s, end) in enumerate(REGULAR.items()):
        for v in [*BY_HEART, "parler", "tuer", "aimer", "donner", "errer", "monter", "arriver", "habiter", "créer"]:
            signs = [(("V", i), v[i] if i < len(v) else "_") for i in range(EDGE)] + [(("subject", 0), s)]
            right = BY_HEART[v][n] if v in BY_HEART else v[:-2] + end
            yield "present", ([("present", (("subject", 0), "V", "F"))], signs), right


def french_answer(board, question, right):
    line = board.lines.get("F", {})
    return "".join(str(line.get(i, "?")) for i in range(max(line, default=-1) + 1)).rstrip("_")
