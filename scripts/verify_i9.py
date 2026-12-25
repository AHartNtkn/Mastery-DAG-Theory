"""Frozen I9/I10 experiments and independent teaching-order checks."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import inf
from random import Random

from mastery_dag.i9.paper import (
    BLANK, EAST, SOUTH, ZERO, BudgetExceeded, Invalid, Prices, Problem, Question,
    canonical_bindings, canonical_table, idle, square, validate_library,
)
from mastery_dag.i9.synthesize import guided, optimize_order, residual, solve
from mastery_dag.i9.verify import evidence, load, run, verify


SCRATCH = (1, 1)
XOR = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
DIRECT = (("C", ZERO, SOUTH),)


def sheet(rows, answer):
    ink = {(x, y): glyph for y, row in enumerate(rows)
           for x, glyph in enumerate(row) if glyph is not BLANK}
    cells = ink.keys() | answer.keys()
    return Question(ink, 1 + max(x for x, _ in cells), 1 + max(y for _, y in cells), answer)


def line(x, y, glyphs):
    return {(x + offset, y): glyph for offset, glyph in enumerate(glyphs)}


def digits(number, base):
    if number < base:
        return [number]
    return digits(number // base, base) + [number % base]


def sums(base, count, seed, restricted, seen):
    random = Random(seed)
    questions = []
    while len(questions) < count:
        limit = random.randint(1, 6 if base == 2 else 5)
        left, right = [random.randrange(base ** random.randint(1, limit)) for _ in range(2)]
        if (left, right) in seen:
            continue
        first, second, total = [digits(value, base) for value in (left, right, left + right)]
        width = max(len(first), len(second)) + 1
        first, second, total = [[BLANK] * (width - len(row)) + row
                                for row in (first, second, total)]
        if restricted:
            carry = 0
            for a, b in reversed(list(zip(first, second))):
                subtotal = (0 if a is BLANK else a) + (0 if b is BLANK else b)
                if subtotal % base == 4 and bool(carry) != ((a, b) == (BLANK, 4)):
                    break
                carry = (subtotal + carry) // base
            else:
                carry = None
            if carry is not None:
                continue
        seen.add((left, right))
        questions.append(sheet([first, second], line(0, 2, total)))
    return questions


def split_sum(base, count, restricted=False):
    seen = set()
    return sums(base, count, 42, restricted, seen), sums(base, 1500, 142, False, seen)


def words(count, seed, kind, seen):
    random = Random(seed)
    questions = []
    while len(questions) < count:
        width = random.randint(1, 4 if seed < 100 and kind in ("mask", "swap") else 5)
        first, second = [[random.randrange(10) for _ in range(width)] for _ in range(2)]
        if kind in ("cmp", "eq"):
            if random.randrange(2):
                second = first
            else:
                split = random.randrange(width)
                second[:split] = first[:split]
                second[split] = (first[split] + random.randrange(1, 10)) % 10
            if kind == "cmp" and seed < 100 and len(questions) < 90:
                left, right = divmod(len(questions), 9)
                split = random.randrange(width)
                second = first.copy()
                first[split], second[split] = left, right + (right >= left)
            verdict = int(first == second) if kind == "eq" else 1 + (first > second) - (first < second)
            answer = {(width - 1, 2): verdict}
        elif kind == "mask":
            answer = line(0, 2, [a if a == b else BLANK for a, b in zip(first, second)])
        else:
            answer = line(0, 2, second) | line(0, 3, first)
        key = tuple(first), tuple(second)
        if key not in seen:
            seen.add(key)
            questions.append(sheet([first, second], answer))
    return questions


def split_words(kind, count, seed):
    seen = set()
    unseen = 500 if kind == "swap" else 1500
    return words(count, seed, kind, seen), words(unseen, seed + 100, kind, seen)


def reduce_word(source, steps, base, output_row):
    reduced = source
    for _ in range(steps):
        reduced = [(a + b) % base for a, b in zip(reduced, reduced[1:])]
    return sheet([source], line(steps, output_row, reduced))


def stages(steps, count, seed, seen):
    random = Random(seed)
    questions = []
    while len(questions) < count:
        width = random.randint(steps + 2, steps + 5)
        source = tuple(random.randrange(3) for _ in range(width))
        # Preserve the frozen I10 sampling stream.
        for _ in range(width):
            random.randrange(3)
        if source not in seen:
            seen.add(source)
            questions.append(reduce_word(source, steps, 3, steps))
    return questions


def split_stage(steps, count):
    seen = set()
    return stages(steps, count, 20 + steps, seen), stages(steps, 600, 120 + steps, seen)


def bits(low, high):
    return [word for width in range(low, high + 1) for word in product(range(2), repeat=width)]


def cases():
    training = {(i, (i + d) % 20, (i + j) % 20)
                for i in range(20) for d, j in product(range(2), repeat=2)}

    def structural(triples):
        return [sheet([row], {SOUTH: row[2] if row[0] == row[1] else BLANK}) for row in triples]

    def repeated(sources):
        return [reduce_word(row, len(row) - 1, 2, len(row) - 1) for row in sources]

    def copy_rows(sources):
        return [sheet([row], line(0, 1, row)) for row in sources]

    def cross_root(y, selected):
        training_words = [tuple(map(int, word)) for word in selected.split()]
        return ([reduce_word(row, 1, 2, y) for row in training_words],
                [reduce_word(row, 1, 2, y) for row in bits(3, 3) if row not in training_words])

    training_copy_rows = [(1, 1), (1, 1, 1)]
    return {
        "A": (structural(sorted(training)), structural(sorted(set(product(range(20), repeat=3)) - training))),
        "C": (repeated(bits(3, 6)), repeated(bits(7, 8))),
        "D": ([sheet([[x, 0]], {SOUTH: x}) for x in range(2)],
              [sheet([[x, 0]], {SOUTH: x}) for x in range(2, 20)]),
        "F": (copy_rows(training_copy_rows), copy_rows(row for row in bits(1, 8) if row not in training_copy_rows)),
        "GU": cross_root(1, "000 111 011 100"),
        "GV": cross_root(2, "010 101"),
        "BU": ([sheet([[a, b]], {SOUTH: a ^ b}) for a, b in bits(2, 2)], []),
        "BV": ([sheet([[a], [c]], {EAST: a ^ c}) for a, c in bits(2, 2)], []),
        "mask": split_words("mask", 180, 41),
        "binary": split_sum(2, 200),
        "decimal": split_sum(10, 450, True),
        "thin": split_sum(10, 350, True),
        "eq": split_words("eq", 250, 43),
        "cmp": split_words("cmp", 290, 45),
        "swap": split_words("swap", 100, 44),
        "U": split_stage(1, 120),
        "V": split_stage(2, 150),
        "X": split_stage(3, 180),
    }


def rejects(function, *args, **kwargs):
    try:
        function(*args, **kwargs)
    except Invalid:
        return True
    return False


def addition_profile(questions):
    outputs = defaultdict(set)
    initial = set()
    unequal = carries = 0
    for question in questions:
        ink, width, _, answer = question
        unequal += sum(y == 0 for _, y in ink) != sum(y == 1 for _, y in ink)
        carries += answer[0, 2] is not BLANK
        for x in range(width):
            key = ink.get((x, 0)), ink.get((x, 1))
            outputs[key].add(answer[x, 2])
            if x == width - 1:
                initial.add(key)
    ambiguous = [outputs[key] for key in outputs.keys() - initial if len(outputs[key]) > 1]
    return unequal, carries, len(outputs), len(outputs.keys() - initial), len(ambiguous), {
        frozenset(values) for values in ambiguous
    }


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def brute(problem, data):
    base, breadth, work = data
    prices = problem.prices
    roots = problem.requests.keys()
    best = inf
    for optional in subsets(sorted(work.keys() - roots)):
        vertices = roots | set(optional)
        for pairs in subsets(list(permutations(sorted(vertices), 2))):
            order = set(pairs)
            two_step = {(source, dest) for source, middle in order for via, dest in order if middle == via}
            if not two_step <= order or any(not any((u, v) in order for v in roots) for u in optional):
                continue
            ancestors = {v: {u for u, dest in order if dest == v} for v in vertices}
            peaks = {v: load(work[v], ancestors[v], prices.rho) for v in vertices}
            covers = order - two_step
            if max(peaks.values()) > prices.H or any(
                load(work[v], ancestors[v] - {u}, prices.rho) <= peaks[v] for u, v in covers
            ):
                continue
            length, ticks, footprint = base
            cost = prices.b * length + prices.t * ticks + prices.p * footprint + prices.e * len(covers)
            cost += sum(prices.s + prices.alpha * breadth[v] + prices.gamma * max(0, peaks[v] - prices.c)
                        for v in vertices)
            best = min(cost, best)
    return best


def writer_oracle(problem):
    best = inf
    sites, glyphs = problem.window, problem.glyphs
    statements = (
        [("C", source, dest) for source, dest in permutations(sites, 2)]
        + [("P", glyph, dest) for glyph, dest in product(glyphs, sites)]
        + [("R", ((glyph,),), (dest,), 0) for glyph, dest in product((BLANK,) + glyphs, sites)]
    )
    for owner in problem.requests:
        for statement in statements:
            definitions = {v: (statement,) if v == owner else (("K", owner),) for v in problem.requests}
            try:
                best = min(best, brute(problem, evidence(problem, definitions, idle)))
            except Invalid:
                continue
    return best


def cond(guard, yes=(), no=()):
    return (("I", guard, yes, no),)


def scan(direction, body, final=()):
    return (("W", direction, ("F", 0, direction), body, final),)


def xor_sweep():
    return (("W", EAST, ("B", 1, (2, 0)), (("R", XOR, (ZERO, EAST, SCRATCH), 2),), ()),)


def controls(data):
    scratch_copy = (("C", ZERO, SCRATCH),)
    use = (("C", SCRATCH, SOUTH),)
    call = (("K", "@0"),)
    same = ("E", 1, ZERO, EAST)
    literal = ("L", 1, EAST, 0)
    default = data["D"][0]
    noise = [sheet([[0, j]], {SOUTH: 0}) for j in range(2)]
    own = [sheet([[x, 0]], {SCRATCH: x}) for x in range(2)]
    infer = canonical_bindings(((0, 0, 0), (0, 1, 1)), (EAST, SCRATCH, SOUTH), 2, tuple(range(20)))[0]
    root_call = (("K", "Q"),)
    checks = [
        (default, scratch_copy, call + DIRECT),
        (default, scratch_copy, call + cond(same, use, DIRECT)),
        (default[:1] * 2, scratch_copy, call + use),
        (default, scratch_copy + DIRECT, call + cond(("B", 1, SCRATCH), DIRECT)),
        (noise, scratch_copy, call + use),
        (default, scratch_copy, call + (infer,)),
        (noise, scratch_copy, cond(("B", 1, EAST)) + call + use),
        (noise, scratch_copy, cond(literal, call, call) + use),
        (noise, scratch_copy, (("C", EAST, (2, 0)),) + cond(("E", 1, EAST, (2, 0)), call) + use),
        (noise, scratch_copy, cond(literal, cond(literal, call), call) + use),
        (own, scratch_copy + use, scratch_copy + use),
        (default, scratch_copy, root_call + use),
        (default[:1], scratch_copy, root_call + use),
        (default[:1], scratch_copy, root_call + DIRECT),
    ]
    cold_peaks = (29, 39, 29, 38, 29, 46, 38, 38, 49, 47, 28, 29, 29, 29)
    for index, (questions, supplier, recipient) in enumerate(checks, 1):
        requests = {"D": questions}
        if index >= 11:
            requests["Q"] = default if index == 11 else own[:1] if index == 12 else own
        problem = Problem(requests)
        name = "Q" if index >= 11 else "@0"
        definitions = {"D": recipient, name: supplier}
        _, _, work = evidence(problem, definitions, idle)
        cold = Fraction(cold_peaks[index - 1], 8)
        expected = {6: Fraction(149, 32), 13: Fraction(81, 32)}.get(index)
        assert load(work["D"], set(), problem.prices.rho) == cold, index
        assert load(work["D"], {name}, problem.prices.rho) == (cold if expected is None else expected), index
        covers = {(name, "D")}
        assert rejects(verify, problem, definitions, set(definitions), covers, idle) == (expected is None), index
        if expected is not None:
            assert verify(problem, definitions, set(definitions), covers, idle)[3]["D"] == expected
    print("D 12/12 controls; 2/2 single-case recipient controls", flush=True)

    noise = [Question({ZERO: 0, (2, 0): 1, (3, 0): 1}, 4, 2, {SOUTH: 0}),
             Question({ZERO: 0, EAST: 1, (2, 0): 1}, 4, 2, {SOUTH: 0})]
    problem = Problem({"D": noise}, max_ink=5)
    definitions = {"D": cond(("B", 1, EAST), call, call) + use, "@0": scratch_copy}
    assert rejects(verify, problem, definitions, set(definitions), {("@0", "D")}, idle)

    blank = Problem({"root": [sheet([[0]], {SOUTH: BLANK})]})
    assert list(guided(blank, idle)) == [{"root": ()}]
    question = sheet([[0, 1]], {})
    problem = Problem({"root": [question]})
    definitions = {"root": scan(EAST, ())}
    second = run(problem, definitions, "root", question, ids={})[5][1][0]
    tight = Problem(problem.requests, max_ticks=4)
    assert run(tight, definitions, "root", question, off=second)[2] == 4
    assert rejects(run, tight, definitions, "root", question)
    question = sheet([[0, 1, 2]], {})
    problem = Problem({"root": [question]})
    third = run(problem, definitions, "root", question, ids={})[5][2][0]
    tight = Problem(problem.requests, max_ticks=9)
    assert run(tight, definitions, "root", question, off=third)[2] == 9
    assert rejects(run, tight, definitions, "root", question)

    question = sheet([], {SOUTH: 1})
    problem = Problem({"root": [question]}, max_ticks=20_000)
    put = (("P", 1, SOUTH),)
    body_checks = [
        (put, [True]),
        ((("W", ZERO, ("L", 1, SOUTH, 1), put, ()),), [True, True]),
        (put + cond(("B", 1, SOUTH), cond(("B", 1, ZERO)) + put), [False, False]),
    ]
    for body, expected in body_checks:
        definitions = {"root": body}
        visits = run(problem, definitions, "root", question, ids={})[5]
        assert [rejects(run, problem, definitions, "root", question, off=visit[0]) for visit in visits] == expected
    stationary = {"root": (("W", ZERO, ("L", 1, SOUTH, 1), (), ()),)}
    assert rejects(run, problem, stationary, "root", question)

    question = sheet([[0]], {})
    names = [f"r{index}" for index in range(502)]
    chain = {name: (("K", callee),) for name, callee in zip(names, names[1:])}
    chain[names[-1]] = ()
    deep = Problem(dict.fromkeys(names, [question]), max_length=501, max_ticks=502)
    identifiers, length, _ = validate_library(deep, chain)
    assert len(set(identifiers.values())) == len(names) and length == 501
    assert run(deep, chain, names[0], question, ids=identifiers).ticks == 502

    def nested_scope():
        body = ()
        for index in range(500):
            body = (("A", EAST if index % 2 else (-1, 0), body),)
        return body

    nested = Problem({"left": [question], "right": [question]}, max_length=2000)
    scopes = {"left": nested_scope(), "right": nested_scope()}
    identifiers, length, _ = validate_library(nested, scopes)
    assert identifiers["left"] == identifiers["right"] and length == 2000
    assert run(nested, scopes, "left", question, ids=identifiers).ticks == 1001

    empty = Problem({"root": [sheet([[0]], {})]}, max_length=0)
    closed = solve(empty)
    assert closed.exhausted and closed.incumbent is not None
    assert closed.lower_bound == closed.incumbent.objective
    for budget in ({"seconds": 0}, {"nodes": 0}):
        interrupted = solve(empty, **budget)
        assert interrupted.incumbent is None and not interrupted.exhausted
    print("Diagnostics: marks 1, 11, 00; exact 4/9-tick walk bypasses; blank sweep; ink allowance; budgets; deep calls and scopes", flush=True)


def witnesses(data):
    inputs = [reduce_word(tuple(map(int, f"{251 * i:012b}")), 11, 2, 11) for i in range(16)]
    problem = Problem({"C": inputs}, prices=Prices(c=24, gamma=256))
    definitions = {"@0": xor_sweep(), "C": (("W", (1, 1), ("B", 1, (2, 1)), (("K", "@0"),), ()),)}
    result = verify(problem, definitions, set(definitions), {("@0", "C")}, idle)
    assert result == (32283, (24, 15472, 156), 20, {"@0": Fraction(435, 8), "C": Fraction(117, 2)})
    print("E J=32283; L=24, ticks=15472, footprint=156, breadth=20", flush=True)

    problem = Problem({v: data[v][0] for v in ("BU", "BV")}, prices=Prices(c=4, H=5, gamma=256))
    bindings = [canonical_bindings(XOR, (ZERO, EAST, SOUTH), index, problem.glyphs) for index in (2, 1)]
    assert all(len(choices) == 6 for choices in bindings)
    covers = {("BU", "BV")}
    for first, second in product(*bindings):
        definitions = {"BU": (first,), "BV": (second,)}
        assert verify(problem, definitions, set(definitions), covers, idle)[0] == 213
    assert verify(problem, definitions, set(definitions), set(), idle)[0] == 308
    invalid = definitions | {"BU": (("R", XOR[::-1], (ZERO, EAST, SOUTH), 2),)}
    assert rejects(verify, problem, invalid, set(invalid), covers, idle)
    unused = XOR + ((0, 2, 0),)
    definitions = {root: canonical_bindings(unused, (ZERO, EAST, SOUTH), dest, problem.glyphs)[:1]
                   for root, dest in (("BU", 2), ("BV", 1))}
    assert rejects(verify, Problem({"BU": data["BU"][0]}), definitions, {"BU"}, set(), idle)
    questions = data["BU"][0] + [sheet([[0, 2]], {SOUTH: 0})]
    verify(Problem({"BU": questions}), definitions, {"BU"}, set(), idle)
    assert rejects(run, problem, definitions, "BV", data["BV"][0][0])
    assert rejects(verify, Problem({"BU": questions, "BV": data["BV"][0]}),
                   definitions, set(definitions), set(), idle)
    print("B 36/36 canonical binding pairs J=213; unused, noncanonical and reverse ambiguity controls", flush=True)

    west = (-1, 0)
    copy = {"F": scan(EAST, (), scan(west, DIRECT))}
    problem = Problem({"F": data["F"][0]})
    assert verify(problem, copy, {"F"}, set(), idle) == (81, (9, 59, 10), 2, {"F": Fraction(53, 4)})
    for width in range(1, 9):
        question = sheet([[1] * width], line(0, 1, [1] * width))
        board, _, ticks, footprint, *_ = run(problem, copy, "F", question)
        assert (len(board), ticks, footprint) == (2 * width, 13 * width - 3, 2 * (width + 2))
    print("F right-to-left witness: widths 1–8, J=81", flush=True)

    definitions = {"GU": xor_sweep(), "GV": scan(EAST, DIRECT) + (("A", SOUTH, (("K", "GU"),)),)}
    requests = {v: data[v][0] for v in definitions}
    problem = Problem(requests, prices=Prices(c=11, gamma=100))
    covers = {("GU", "GV")}
    result = verify(problem, definitions, set(definitions), covers, idle)
    assert result == (263, (28, 212, 12), 8, {"GU": Fraction(21, 2), "GV": Fraction(169, 16)})
    assert verify(problem, definitions, set(definitions), set(), idle)[3]["GV"] == Fraction(151, 8)
    withheld = Problem(requests | {"GU": requests["GU"][:2]})
    result = verify(withheld, definitions, set(definitions), covers, idle)
    assert result == (207, (28, 158, 12), 6, {"GU": Fraction(21, 2), "GV": Fraction(197, 16)})
    print("G J=263 and J=207; prepared peaks 169/16 and 197/16", flush=True)

    prices = Prices(b=Fraction(3, 2), t=Fraction(2, 3), p=Fraction(5, 4), s=Fraction(7, 3),
                    e=Fraction(11, 4), alpha=Fraction(13, 5), gamma=Fraction(17, 3),
                    H=13, c=10, rho=Fraction(1, 3))
    problem = Problem(requests, prices=prices)
    result = verify(problem, definitions, set(definitions), covers, idle)
    expected = (Fraction(3, 2) * 28 + Fraction(2, 3) * 212 + Fraction(5, 4) * 12
                + Fraction(7, 3) * 2 + Fraction(11, 4) + Fraction(13, 5) * 8
                + Fraction(17, 3) * (Fraction(1, 2) + Fraction(61, 24)))
    assert result == (expected, (28, 212, 12), 8, {"GU": Fraction(21, 2), "GV": Fraction(301, 24)})
    data = evidence(problem, definitions, idle)
    assert optimize_order(problem, data, idle) == (set(definitions), covers, expected)
    assert brute(problem, data) == expected
    print(f"Custom prices: rho=1/3, J={expected}", flush=True)


def audit_controls():
    requests = {"root": [Question({}, 1, 1, {ZERO: BLANK})]}
    assert rejects(Problem, requests, glyphs=())
    assert rejects(Problem, requests, window=None)
    assert rejects(Prices, b=True)
    assert rejects(Prices, H=False)

    class Poll:
        __hash__ = None
        calls = 0

        def __call__(self):
            self.calls += 1

    poll = Poll()
    rows, glyphs = ((0,),), (0,)
    assert canonical_table(rows, glyphs, poll=poll) == rows
    assert canonical_bindings(rows, (ZERO,), 0, glyphs, poll=poll) == (("R", rows, (ZERO,), 0),)
    assert canonical_table(rows, glyphs, poll=poll) == rows
    assert poll.calls == 3
    for bad_rows in (((0,), (0, 0)), ((0, 0), (0,)), ((1,),), (([],),)):
        assert rejects(canonical_table, bad_rows, glyphs)
        assert rejects(canonical_bindings, bad_rows, (ZERO,), 0, glyphs)

    def expired():
        raise BudgetExceeded

    try:
        next(residual(None, expired))
    except BudgetExceeded:
        pass
    else:
        raise AssertionError("residual must poll before accessing the problem")

    result = solve(Problem(requests, glyphs=glyphs, max_length=0), residual_seconds=0, max_sweeps=0)
    assert result.incumbent is not None and result.evaluated == 1 and not result.exhausted
    print("Audit controls: validation, canonical polling and zero residual budget", flush=True)


def general_inputs():
    glyphs = ("zebra", "apple")
    assert canonical_table((("apple",), (BLANK,), ("zebra",)), glyphs) == ((BLANK,), ("zebra",), ("apple",))
    rows = ((BLANK, "apple"), ("zebra", BLANK), ("apple", "zebra"))
    question_rows = [sheet([[source]], {SOUTH: target}) for source, target in rows]
    problem = Problem({"root": question_rows}, glyphs=glyphs)
    definitions = {"root": canonical_bindings(rows, (ZERO, SOUTH), 1, glyphs)[:1]}
    assert verify(problem, definitions, {"root"}, set(), idle)[2] == 4
    result = solve(problem)
    assert result.incumbent is not None
    assert all(not rejects(run, problem, result.incumbent.definitions, "root", item) for item in question_rows)

    def copied(question, paper):
        return paper.get(SOUTH) == question.ink[ZERO]

    items = [Question({ZERO: glyph}, 1, 2, predicate=copied) for glyph in glyphs]
    problem = Problem({"root": items}, glyphs=glyphs, window=square(1), max_length=3)
    assert rejects(run, problem, {"root": ()}, "root", items[0])
    result = solve(problem, residual_seconds=60)
    assert result.exhausted and result.incumbent is not None and result.incumbent.objective == 15
    definitions = result.incumbent.definitions
    assert verify(problem, definitions, {"root"}, set(), idle)[0] == 15
    question = Question({ZERO: "zebra"}, 1, 2, {SOUTH: "zebra"},
                        predicate=lambda _, paper: set(paper) == {SOUTH})
    problem = Problem({"root": [question]}, glyphs=glyphs)
    writes_scratch = {"root": DIRECT + (("P", "apple", SCRATCH),)}
    verify(problem, writes_scratch, {"root"}, set(), idle)
    print("General inputs: ordered string glyphs and predicate-only exhaustive synthesis", flush=True)


def sharing():
    roots = {v: [sheet([[0]], {})] for v in ("u", "v", "w1", "w2")}
    problem = Problem(roots, prices=Prices(H=2, rho=Fraction(1, 3)))
    rows = {
        "u": [((), 8)],
        "v": [(("u",), 16)],
        "w1": [(("u",), 8), (("v",), 8)],
        "w2": [(("u",), 8), (("v",), 8)],
    }
    work = {v: {frozenset((frozenset(suppliers), weight) for suppliers, weight in groups)}
            for v, groups in rows.items()}
    data = (0, 4, 1), dict.fromkeys(roots, 1), work
    vertices, covers, score = optimize_order(problem, data, idle)
    assert vertices == roots.keys() and covers == {("u", "v"), ("v", "w1"), ("v", "w2")}
    assert score == brute(problem, data) == 16
    print("Shared prerequisites: u→v→{w1,w2}, J=16", flush=True)


def measured_row(name, problem, held_out, expected, expected_held_out, *, exhaustive=False):
    result = solve(problem, residual_seconds=60 if exhaustive else 2)
    assert result.exhausted == exhaustive, (name, result)
    if expected is None:
        assert result.incumbent is None, (name, result.incumbent)
        print(f"{name} infeasible, exhaustive, evaluated={result.evaluated}", flush=True)
        return result
    assert result.incumbent is not None, (name, result)
    objective, definitions, vertices, covers, verification = result.incumbent
    assert objective == expected, (name, objective, expected, verification)
    assert verify(problem, definitions, vertices, covers, idle) == verification
    if len(vertices) <= 4:
        assert brute(problem, evidence(problem, definitions, idle)) == objective, name
    mistakes = [
        (root, question) for root, questions in held_out.items() for question in questions
        if rejects(run, problem, definitions, root, question)
    ]
    unseen = sum(map(len, held_out.values()))
    assert (unseen - len(mistakes), unseen) == expected_held_out, (name, len(mistakes), unseen)
    if name == "thin":
        assert all(any((question.ink.get((x, 0)), question.ink.get((x, 1))) == (0, 4)
                       for x in range(question.width)) for _, question in mistakes)
    if exhaustive:
        assert result.lower_bound == objective
    assert result.lower_bound <= objective
    edges = ",".join(f"{source}→{dest}" for source, dest in sorted(covers)) or "none"
    length, ticks, footprint = verification[1]
    print(f"{name} J={objective}, L={length}, ticks={ticks}, footprint={footprint}, "
          f"breadth={verification[2]}, covers={edges}, unseen={unseen - len(mistakes)}/{unseen}, "
          f"exhausted={result.exhausted}, evaluated={result.evaluated}", flush=True)
    return result


def measurements(data):
    binary = addition_profile(data["binary"][0])
    decimal = addition_profile(data["decimal"][0])
    assert binary == (172, 78, 9, 5, 5, {frozenset((0, 1)), frozenset((BLANK, 1))})
    assert decimal[:5] == (277, 102, 121, 23, 21)
    assert frozenset((4, 5)) not in decimal[5]
    assert addition_profile(data["thin"][0])[2] == 120
    assert [sum(item.width == width for item in data["cmp"][0]) for width in range(1, 6)] == [40, 53, 64, 55, 78]
    batch = "GU GV A C F D mask binary decimal eq cmp swap U V X BU BV"
    assert sum(len(data[root][0]) for root in batch.split()) == 2138

    runs = [
        ("A", "A", 20, Prices(c=4, H=4), 455, (7920, 7920)),
        ("B", "BU BV", 20, Prices(c=4, H=5, gamma=256), 76, (0, 0)),
        ("C", "C", 20, Prices(c=24, gamma=256), 17532, (384, 384)),
        ("D", "D", 20, Prices(), 17, (18, 18)),
        ("F", "F", 20, Prices(), 55, (508, 508)),
        ("G", "GU GV", 20, Prices(c=11, gamma=100), Fraction(1579, 2), (10, 10)),
        ("2a", "mask", 10, Prices(), 3626, (1500, 1500)),
        ("2b2", "binary", 2, Prices(), 37030, (1500, 1500)),
        ("2b10", "decimal", 10, Prices(), 263417, (1500, 1500)),
        ("thin", "thin", 10, Prices(), 201685, (1478, 1500)),
        ("2c", "eq", 10, Prices(), 12496, (1500, 1500)),
        ("2d", "cmp", 10, Prices(), 121479, (1500, 1500)),
        ("3", "U V", 10, Prices(c=31, gamma=100), 32041, (1200, 1200)),
        ("3+", "U V X", 10, Prices(c=31, gamma=100), 78796, (1800, 1800)),
        ("5", batch, 20, Prices(), 537425, (18640, 18640)),
    ]
    for name, names, glyph_count, prices, score, unseen in runs:
        requests = {root: data[root][0] for root in names.split()}
        held_out = {root: data[root][1] for root in requests}
        problem = Problem(requests, glyphs=tuple(range(glyph_count)), prices=prices,
                          max_length=2000 if name == "5" else 1000)
        result = measured_row(name, problem, held_out, score, unseen)
        if name in ("3", "3+"):
            assert result.incumbent.covers == ({("U", "V")} if name == "3" else {("U", "V"), ("U", "X")})
        if name == "3+":
            assert result.incumbent.verification[3] == {
                "U": Fraction(201, 8), "V": Fraction(369, 32), "X": Fraction(1483, 64)
            }

    peak_loads = [Fraction(value) for value in ("25/4", "221/32", "121/16", "263/32",
                                                "73/8", "161/16", "353/32", "385/32")]
    withdrawal = [Fraction(value) for value in ("23/2", "389/32", "205/16", "439/32",
                                                "119/8", "257/16", "553/32")]
    for count, score in ((4, 702), (8, 3139)):
        requests = {str(rows): [sheet([word], {(x, y): glyph for x, glyph in enumerate(word)
                                             for y in range(1, rows + 1)}) for word in bits(2, 2)]
                    for rows in range(1, count + 1)}
        problem = Problem(requests, window=square((count + 1) // 2), prices=Prices(c=9, gamma=100))
        result = measured_row(f"{count}v", problem, {}, score, (0, 0)).incumbent
        assert result.covers == {(str(v - 1), str(v)) for v in range(2, count + 1)}
        if count == 8:
            _, _, work = evidence(problem, result.definitions, idle)
            assert [result.verification[3][str(v)] for v in range(1, 9)] == peak_loads
            assert [load(work[str(v)], {str(u) for u in range(1, v - 1)}, problem.prices.rho)
                    for v in range(2, 9)] == withdrawal
            assert 100 * sum(max(0, peak - 9) for peak in peak_loads) == 625

    tiny = [((0, 0), 17), ((0, 1), 23), ((1, 0), None), ((0, 1, 0), 32)]
    for index, (answers, score) in enumerate(tiny):
        requests = {"U": [sheet([[x]], {EAST: answers[x]}) for x in range(2)]}
        if len(answers) > 2:
            requests["V"] = requests["U"][:1]
        problem = Problem(requests, glyphs=(0, 1), window=square(1), prices=Prices(c=2, H=10, gamma=32),
                          max_length=2 + len(requests), max_ticks=20, max_footprint=9, max_ink=2,
                          max_arity=1, max_rows=1)
        result = measured_row(f"t{index}", problem, {}, score, (0, 0), exhaustive=True)
        assert result.evaluated == (28405 if index == 3 else 767)
        assert writer_oracle(problem) == (inf if score is None else score)
    print("t0–t3: 4/4 exhaustive outcomes matched the independent writer and order oracle", flush=True)


def main():
    audit_controls()
    data = cases()
    controls(data)
    witnesses(data)
    general_inputs()
    sharing()
    measurements(data)
    print("I9 verification passed: all experiments and controls", flush=True)


if __name__ == "__main__":
    main()
