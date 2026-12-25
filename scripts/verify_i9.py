"""Frozen I9 checks, synthesis experiments, and independent teaching-order oracles."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import inf
from random import Random
from unittest.mock import patch

from mastery_dag.i9.paper import (
    BLANK, EAST, SOUTH, WEST, ZERO, BudgetExceeded, Invalid, Prices, Problem, Question,
    canonical_bindings, canonical_table, idle, square, validate_library,
)
from mastery_dag.i9.synthesize import (
    facts, fit_local, fit_stateful_track, guided, optimize_order, residual, row_plan,
    scoped_statements, solve,
    translated_calls, used_offsets,
)
from mastery_dag.i9.verify import closure, evidence, load, run, verify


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


def witness_g(data):
    definitions = {"GU": xor_sweep(), "GV": scan(EAST, DIRECT) + (("A", SOUTH, (("K", "GU"),)),)}
    requests = {v: data[v][0] for v in definitions}
    return requests, definitions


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

    requests, definitions = witness_g(data)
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
        ("2b2", "binary", 2, Prices(), 27626, (1500, 1500)),
        ("2b10", "decimal", 10, Prices(), 186075, (1500, 1500)),
        ("thin", "thin", 10, Prices(), 141938, (1478, 1500)),
        ("2c", "eq", 10, Prices(), 9149, (1500, 1500)),
        ("2d", "cmp", 10, Prices(), 29221, (1500, 1500)),
        ("3", "U V", 10, Prices(c=31, gamma=100), 32041, (1200, 1200)),
        ("3+", "U V X", 10, Prices(c=31, gamma=100), 78796, (1800, 1800)),
        ("5", batch, 20, Prices(), 355074, (18640, 18640)),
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


def stress_questions(kind, count, seed, seen, *, training=False):
    random = Random(seed)
    questions = []
    while len(questions) < count:
        width = random.randint(2, 6)

        def row(glyphs=10):
            return random.choices(range(glyphs), k=width)

        def short(glyphs):
            values = row(glyphs)
            first = random.randrange(width)
            return [BLANK] * first + values[first:]

        if kind in ("A", "B"):
            top, bottom = short(12), short(12)
            if kind == "A":
                output = [x if y is not BLANK and x != y else BLANK for x, y in zip(top, bottom)]
            else:
                top = row(12)
                output = [
                    x if y is BLANK else 11 if following == 0 else BLANK if x == following else following
                    for x, y, following in zip(top, bottom[1:] + [BLANK], top[1:] + [BLANK])
                ]
            answer = line(0, 2, output)
        elif kind in ("F", "I"):
            width = random.randint(3, 7)
            top, bottom = row(), row()
            if random.randrange(2):
                bottom = short(10)
            elif kind == "F" and random.randrange(2):
                top = short(10)
            if top[0] == 0 or bottom[0] == 0:
                continue
            if kind == "F":
                top, bottom = [BLANK] + top, [BLANK] + bottom
                if training and any(x is BLANK and y in (3, 7) for x, y in zip(top, bottom)):
                    continue
            elif top < [y or 0 for y in bottom]:
                continue
            sign = 1 if kind == "F" else -1
            carry, output = 0, []
            for x, y in reversed(list(zip(top, bottom))):
                carry, glyph = divmod((x or 0) + sign * (y or 0) + carry, 10)
                output.append(glyph)
            output.reverse()
            if kind == "I":
                for index, glyph in enumerate(output[:-1]):
                    if glyph != 0:
                        break
                    output[index] = BLANK
            elif output[0] == 0:
                output[0] = BLANK
            answer = line(0, 2, output)
        elif kind in ("M", "N"):
            top, bottom = row(), [BLANK] * width
            bottom[random.randrange(width)] = 6

            def rollover(indices):
                state = BLANK
                output = [0] * width
                for index in indices:
                    if bottom[index] is not BLANK:
                        state = 1
                    if state is not BLANK:
                        state, output[index] = divmod(top[index] + state, 10)
                return output

            answer = line(0, 2, rollover(reversed(range(width))))
            if kind == "N":
                answer.update(line(0, 3, rollover(range(width))))
        elif kind in ("U", "V"):
            top, bottom = row(), row()
            first, second = top, bottom
            for _ in range(1 if kind == "U" else 2):
                first, second = [(x + y) % 10 for x, y in zip(first, second)], first
            start = 2 if kind == "U" else 4
            answer = line(0, start, first) | line(0, start + 1, second)
        else:
            width = random.randint(1 if kind == "C" else 2, 5)
            top, bottom = row(11), row(11)
            if training and len(questions) < 110:
                if width < 2:
                    continue
                left, right = divmod(len(questions), 10)
                at = random.randrange(width - 1)
                bottom[:at] = top[:at]
                top[at], bottom[at] = left, right + (right >= left)
                if top[at + 1:] == bottom[at + 1:]:
                    continue
            elif random.randrange(4) == 0:
                bottom = top.copy()
            elif random.randrange(2):
                bottom = short(11)
            else:
                top = short(11)
            verdict = next((0 if x is BLANK or y is not BLANK and x < y else 2
                            for x, y in zip(top, bottom) if x != y), 1)
            if kind == "D":
                top.insert(1, 11)
                bottom.insert(1, 11)
            answer = {(len(top) - 1, 2): verdict}
        key = tuple(top), tuple(bottom)
        if key in seen:
            continue
        seen.add(key)
        questions.append(sheet([top, bottom], answer))
    return questions


def stress_suite(name, roots, glyph_count, *, radius=3, storage_price=1):
    requests, held_out = {}, {}
    for root in roots:
        seen = set()
        thin = root == "D" and len(roots) > 1
        count = 80 if thin else 120 if root in ("A", "V") else 400
        examples = []
        if root == "I":
            # Witness that an all-zero result retains the last glyph.
            for operand in ([1, 2, 3], [9, 8, 7, 6]):
                seen.add((tuple(operand), tuple(operand)))
                examples.append(sheet([operand, operand],
                                      line(0, 2, [BLANK] * (len(operand) - 1) + [0])))
        requests[root] = examples + stress_questions(root, count - len(examples), ord(root), seen,
                                                    training=not thin)
        held_out[root] = stress_questions(root, 1000, 2000 + ord(root), seen)

    problem = Problem(requests, glyphs=tuple(range(glyph_count)), window=square(radius),
                      prices=Prices(b=storage_price, c=5, gamma=100), max_length=3000)
    result = solve(problem, seconds=120, residual_seconds=0)
    assert result.incumbent is not None, (name, result)
    objective, definitions, vertices, covers, checked = result.incumbent
    assert verify(problem, definitions, vertices, covers) == checked and objective == checked[0]
    assert vertices == requests.keys()

    def hits(root, model):
        return sum(not rejects(run, problem, model, root, q) for q in held_out[root])

    counts = {root: hits(root, definitions) for root in roots}
    assert all(count == 1000 for count in counts.values()), (name, counts, definitions)
    bindings = {root: {(a[1], a[3]) for a, _ in scoped_statements(body) if a[0] == "R"}
                for root, body in definitions.items()}
    if roots in ("A", "B"):
        assert not bindings[roots]

        def depth(body):
            return max((1 + max(map(depth, a[-2:])) for a in body if a[0] in ("I", "W")),
                       default=0)

        assert depth(definitions[roots]) == (3 if roots == "A" else 4)
    if "F" in roots:
        def has_missing(question):
            return any(question.ink.get((x, 0)) is BLANK and question.ink.get((x, 1)) in (3, 7)
                       for x in range(question.width))

        assert not any(map(has_missing, requests["F"]))
        assert sum(map(has_missing, held_out["F"])) == 100
    if "I" in roots:
        filter_sweep = definitions["I"][-1:]
        assert filter_sweep[0][:2] == ("W", EAST) and not tuple(facts(filter_sweep))
        assert (0, 2) in used_offsets(filter_sweep)
        for left, right in ((1000, 999), (100, 98), (5, 5), (10000001, 9999999)):
            top, bottom, difference = (digits(value, 10) for value in (left, right, left - right))
            width = len(top)
            bottom = [BLANK] * (width - len(bottom)) + bottom
            expected = [BLANK] * (width - len(difference)) + difference
            run(problem, definitions, "I", sheet([top, bottom], line(0, 2, expected)))

    expected_covers = set()
    if {"F", "I", "M"} <= requests.keys():
        expected_covers = {("M", "I"), ("I", "F")}
        assert any(table == other and j != i and len(table) == 100
                   for table, j in bindings["F"] for other, i in bindings["I"])
        assert any(table == other and j != i and len(table) == 10 and (table, j) in bindings["M"]
                   for table, j in bindings["F"] for other, i in bindings["I"])
    if {"C", "D"} <= requests.keys():
        calls = {a[1] for a, _ in scoped_statements(definitions["D"]) if a[0] == "K"}
        assert bindings["C"] and ("C" in calls or bindings["C"] == bindings["D"])
        solo = Problem({"D": requests["D"]}, glyphs=problem.glyphs, window=problem.window,
                       prices=problem.prices, max_length=problem.max_length)
        baseline = solve(solo, seconds=120, residual_seconds=0).incumbent
        assert baseline is not None
        baseline_hits = hits("D", baseline.definitions)
        assert baseline_hits == 925, baseline_hits
        print("I11 Suite 4 transfer: D alone 925/1000; joint D 1000/1000", flush=True)
    if set(roots) == {"U", "V"}:
        expected_covers = {("U", "V")}
        assert not bindings["V"]
        ids, _, _ = validate_library(problem, definitions)
        for question in requests["V"]:
            calls = run(problem, definitions, "V", question, ids=ids).calls
            assert [(call[0], call[1][1]) for call in calls] == [("U", ZERO), ("U", (0, 2))]
            assert calls[0][4] == calls[1][1][0]
    assert covers == expected_covers, (name, covers)
    ancestors = closure(vertices, covers)
    work = evidence(problem, definitions)[2] if covers else {}
    withdrawals = {}
    for source, target in sorted(covers):
        withdrawn = load(work[target], ancestors[target] - {source}, problem.prices.rho)
        prepared = checked[3][target]
        assert withdrawn > prepared
        withdrawals[source, target] = (str(prepared), str(withdrawn))
    print(f"I11 Suite {name}: J={checked[0]}, unseen={counts}, withdrawals={withdrawals}", flush=True)


def i11_audit_controls():
    blank = Problem({"r": [sheet([[0, 1]], line(0, 1, [BLANK, BLANK]))]}, max_length=0)
    assert list(row_plan(blank, blank.requests["r"], (), idle, structural_only=True)) == [()]
    assert list(guided(blank, max_sweeps=0)) == [{"r": ()}]
    for cap in (False, True, -1, 0.5, "2"):
        assert rejects(lambda: list(guided(blank, max_sweeps=cap)))

    samples = [((0,), 0), ((1,), 1)]
    assert fit_local(blank, samples, (ZERO,), ZERO, (), idle,
                     max_depth=0, structural_only=True) is None
    assert fit_local(blank, [((0,), BLANK)], (ZERO,), SOUTH, (), idle) == ()
    table = canonical_table(((0, 1), (0, 2), (1, 0), (2, 0)), blank.glyphs)
    local = fit_local(blank, [((0,), 1), ((1,), 0), ((2,), 0)],
                      (ZERO,), SOUTH, (table,), idle, max_depth=0)
    assert local is not None and tuple(facts(local)) != (table,)
    scoped = (("A", EAST, scan(EAST, cond(("B", 1, ZERO), local))),)
    assert used_offsets(scoped) == {(1, 1)} and tuple(facts(scoped)) == tuple(facts(local))

    # Both rows need state. The first standalone proposal for row 2 spends both tracks.
    words = list(product(range(2), repeat=3))
    requests = []
    for top, bottom in product(words, repeat=2):
        gates = [a & b for a, b in zip(top, bottom)]
        left = [sum(gates[:index + 1]) % 2 for index in range(3)]
        right = [sum(gates[index:]) % 2 for index in range(3)]
        requests.append(sheet([top, bottom], line(0, 2, left) | line(0, 3, right)))
    first_row = [Question(q.ink, q.width, q.height,
                          {cell: glyph for cell, glyph in q.answer.items() if cell[1] == 2})
                 for q in requests]
    for scratch in (1, 2):
        window = tuple(port for port in square(3) if port[1] >= -scratch)
        single = Problem({"r": first_row}, glyphs=(0, 1), window=window)
        body = next(guided(single))["r"]
        assert len({y for _, y in used_offsets(body) if y < 0}) == scratch
    joint = Problem({"r": requests}, glyphs=(0, 1), window=window)
    model = next(guided(joint))
    verify(joint, model, {"r"}, set())

    # A central equality tree fits the data but exceeds ticks. A neighbor test fits the cap.
    requests = []
    for top, start in product(product((BLANK, 1), repeat=3), (0, 1)):
        bottom = [start, 1 - start, start]
        skips = [glyph is BLANK for glyph in top[1:] + (BLANK,)]
        witness = [glyph if skip else 1 - glyph for glyph, skip in zip(bottom, skips)]
        output = [BLANK if skip else glyph for glyph, skip in zip(bottom, skips)]
        requests.append(sheet([top, bottom, witness], line(0, 3, output) | line(0, 4, bottom)))
    tight = Problem({"r": requests}, glyphs=(0, 1), window=square(4), max_ticks=48)
    first_plan = next(row_plan(tight, requests, (), idle, structural_only=True))
    assert any(rejects(run, tight, {"r": first_plan}, "r", q) for q in requests)
    chosen = next(guided(tight))
    verify(tight, chosen, {"r"}, set())

    first = sheet([[0]], {SOUTH: 0})
    second = sheet([[0]], {(0, 2): 0})
    problem = Problem({"U": [first], "V": [second]}, window=square(2))
    definitions = {"U": DIRECT}
    with patch("mastery_dag.i9.synthesize.run", wraps=run) as execute:
        calls = list(translated_calls(problem, "V", second, definitions, {"V": ()}, idle, 2))
    attempted = [call.args[1]["V"] for call in execute.call_args_list]
    chain = (("K", "U"), ("A", SOUTH, (("K", "U"),)))
    assert chain in calls
    assert rejects(run, problem, definitions | {"V": chain[:1]}, "V", second)
    run(problem, definitions | {"V": chain[:1]}, "V", second, judge=False)
    blocked = (("A", (0, -1), (("K", "U"),)),)
    assert rejects(run, problem, definitions | {"V": blocked}, "V", second, judge=False)
    assert blocked in attempted
    assert not any(len(body) > 1 and body[:1] == blocked for body in attempted)

    glyphs = (0, 1, 2)
    requests = {
        "V": [reduce_word(word, 2, 3, 2) for word in product((0, 1), repeat=4)],
        "U": [reduce_word(word, 1, 3, 1) for word in product(glyphs, repeat=4)],
    }
    problem = Problem(requests, glyphs=glyphs, window=square(3))
    initial, refined = guided(problem)
    assert {a[1] for a, _ in scoped_statements(initial["V"]) if a[0] == "K"} == {"@0"}
    assert refined.keys() == requests.keys()
    assert [a[1] for a, _ in scoped_statements(refined["V"]) if a[0] == "K"] == ["U", "U"]
    evidence(problem, refined)
    print("I11 audit controls: caps, blank fits, self-copy, ambiguous fibers, scoped writes, "
          "one scratch track, row backtracking under tick caps, call prefixes and auxiliary pruning", flush=True)


def local_refinements():
    target = (0, 2)
    central = (ZERO, SOUTH)
    neighbors = ((1, 0), (1, 1), (1, 2), (1, 3))
    glyphs = tuple(range(12))

    def example(x, y, flags):
        values = (x, 3 + y) + tuple(11 if flag else BLANK for flag in flags)
        output = 5 + 3 * y + x
        ink = {port: value for port, value in zip(central + neighbors, values) if value is not BLANK}
        return (values, output), Question(ink, 2, 4, {target: output})

    training = [
        example(x, y, (x == 0, y if x == 0 else n, x == 2 if x else n, y if x else m))
        for x, y, n, m in product(range(3), range(2), range(2), range(2))
    ]
    training_samples, questions = zip(*training)
    problem = Problem({"r": questions}, glyphs=glyphs, window=square(3))
    neighbor_samples = [(values[2:], output) for values, output in training_samples]
    assert fit_local(problem, neighbor_samples, neighbors, target, (), idle,
                     max_depth=2, structural_only=True) is None
    neighbor_body = fit_local(problem, neighbor_samples, neighbors, target, (), idle)
    assert {a[1][2] for a, _ in scoped_statements(neighbor_body) if a[0] == "I"} == set(neighbors)
    body = fit_local(problem, training_samples, central + neighbors, target, (), idle)
    assert {a[1][2] for a, _ in scoped_statements(body) if a[0] == "I"} == set(central)
    for q in questions:
        run(problem, {"r": neighbor_body}, "r", q)
    held_out = [example(x, y, (1 - y, 0, 0, 0))[1] for x, y in product(range(3), range(2))]
    assert any(rejects(run, problem, {"r": neighbor_body}, "r", q) for q in held_out)
    for q in (*questions, *held_out):
        run(problem, {"r": body}, "r", q)

    glyphs = tuple(range(14))

    def pair(x, y):
        output = (6 if y == 0 else 7) if x is BLANK else 8 + (x + y) % 6
        return sheet([[x], [y]], {target: output})

    ink = list(product(range(6), repeat=2))
    thin = [(x, y) for x, y in ink if x != y]
    blanks = [(BLANK, 0), (BLANK, 1)]
    problem = Problem({"plain": [pair(*key) for key in ink],
                       "sliced": [pair(*key) for key in thin + blanks]}, glyphs=glyphs)
    model = next(guided(problem))
    shared, = set(facts(model["plain"]))
    assert set(facts(model["sliced"])) == {shared}
    assert any(a[0] == "I" and a[1][:2] == ("B", 1) and a[2][0][0] == "I"
               for a, _ in scoped_statements(model["sliced"]))
    solo = Problem({"sliced": problem.requests["sliced"]}, glyphs=glyphs)
    baseline = next(guided(solo))
    missing = [pair(x, x) for x in range(6)]
    assert all(rejects(run, solo, baseline, "sliced", q) for q in missing)
    for q in missing + [pair(BLANK, y) for y in range(2, 6)]:
        run(problem, model, "sliced", q)
    verify(problem, model, set(problem.requests), set())

    shared = tuple((x, x + 8) for x in range(1, 6))
    samples = [((x, y), x + 8 if x else 7) for x, y in product(range(6), repeat=2)]
    body = fit_local(problem, samples, central, target, (shared,), idle, max_depth=1)
    assert set(facts(body)) == {shared}
    assert body[0][:2] == ("I", ("L", 1, ZERO, 0))
    for (x, y), output in samples:
        run(problem, {"sliced": body}, "sliced", sheet([[x], [y]], {target: output}))

    ports = (ZERO, SOUTH, (0, 2))
    destination = (0, 3)
    modes = list(product(range(5), range(5), range(5, 9)))
    samples = [((x, y, mode), 9 if mode == 5 else x if mode == 6 else 10 + (x + y + mode) % 5)
               for x, y, mode in modes]
    problem = Problem({"r": [sheet([[0], [0], [5]], {destination: 9})]},
                      glyphs=tuple(range(15)), window=square(3))
    body = fit_local(problem, samples, ports, destination, (), idle)
    assert body[0][:2] == ("I", ("L", 1, (0, 2), 5))
    assert any(a[:2] == ("I", ("L", 1, (0, 2), 6)) for a, _ in scoped_statements(body))
    table, = set(facts(body))
    assert len(table[0]) == 4 and len(table) == 50
    for (x, y, mode), output in samples:
        run(problem, {"r": body}, "r", sheet([[x], [y], [mode]], {destination: output}))

    samples = [((x, y, mode), 9 if mode != 5 else 10 + (x + y) % 5)
               for x, y, mode in modes]
    body = fit_local(problem, samples, ports, destination, (), idle)
    assert body[0][:2] == ("I", ("L", 0, (0, 2), 5))
    for (x, y, mode), output in samples:
        run(problem, {"r": body}, "r", sheet([[x], [y], [mode]], {destination: output}))


def stateful_refinements():
    glyphs = tuple(range(13))
    target = (0, 3)
    keys = list(product(range(5), repeat=2))

    def table(x, y):
        return 8 + (x + y) % 5

    donor = [sheet([[x], [y]], {(0, 2): table(x, y)}) for x, y in keys]
    words = []
    for (x, y), previous, marker in product(keys, range(5, 8), range(5, 8)):
        base = table(x, y)
        public = 8 + (base - 8 + (previous == 7)) % 5
        if previous == 5 and y == 0 and base == 8:
            public = BLANK
        words.append(sheet([[x, x], [y, y], [previous, marker]], {(0, 3): base, (1, 3): public}))
    problem = Problem({"base": donor, "track": words}, glyphs=glyphs, window=square(3), max_length=1000)
    model = next(guided(problem))
    shared, = set(facts(model["base"]))
    pool = (shared,)
    direct = next(body for body in row_plan(problem, words, pool, idle)
                  if any(len(t[0]) == 4 for t in facts(body)))
    candidate = model["track"]
    assert shared in facts(candidate) and all(len(t[0]) < 4 for t in facts(candidate))
    writes = {y for _, y in used_offsets(candidate)}
    assert len(writes - {3}) == 3  # Base, hidden state and latent output.
    assert candidate in fit_stateful_track(
        problem, words, (ZERO, SOUTH, (0, 2)), target, EAST,
        ((0, -3), (0, -2), (0, -1)), pool, idle, max_states=2,
    )
    for q in words:
        run(problem, model | {"track": direct}, "track", q)
    selected_cost = validate_library(problem, model)[1]
    direct_cost = validate_library(problem, model | {"track": direct})[1]
    assert selected_cost < direct_cost
    verify(problem, model, set(problem.requests), set())

    words = [sheet([word], line(0, 1, word[1:] + (0,)))
             for word in product(range(2), repeat=3)]
    problem = Problem({"r": words}, glyphs=(0, 1))
    polls = []

    def unconstrained(domains, gates, poll, *, key):
        calls = 0
        try:
            while calls < 5000:
                calls += 1
                poll()
        finally:
            polls.append(calls)
        yield []

    def track(direction, poll=idle):
        return fit_stateful_track(problem, words, (ZERO,), SOUTH, direction, ((0, -1),), (), poll)

    with patch("mastery_dag.i9.synthesize.solve_labels", side_effect=unconstrained):
        assert list(track(EAST)) == []
    assert len(polls) == 2 and polls[0] == polls[1] < 5000
    west = next(track(WEST))
    for q in words:
        run(problem, {"r": west}, "r", q)

    def expired():
        raise BudgetExceeded

    for fit in (lambda: next(track(EAST, expired)),
                lambda: fit_local(None, (), (), ZERO, (), expired)):
        try:
            fit()
        except BudgetExceeded:
            pass
        else:
            raise AssertionError("global budget must propagate")
    print("I11 synthesis refinements: minimum ports, blank slicing, marginal storage and CSP caps",
          flush=True)


def i11_stress():
    for name, roots, glyphs in (
        ("1a", "A", 12), ("1b", "B", 12), ("2a", "F", 10), ("2b", "I", 10),
        ("2c", "M", 10), ("2d", "N", 10), ("3a", "C", 12), ("3b", "D", 12),
        ("4", "FIMCD", 12), ("5 square(3)", "UV", 10),
    ):
        stress_suite(name, roots, glyphs)
    stress_suite("4 comparison reversed", "DC", 12, storage_price=40)
    stress_suite("4 stateful reversed", "MIF", 12)
    stress_suite("4 reversed", "DCMIF", 12, storage_price=40)
    stress_suite("5 reversed", "VU", 10)
    stress_suite("5 square(5)", "UV", 10, radius=5)


def main():
    audit_controls()
    data = cases()
    controls(data)
    witnesses(data)
    general_inputs()
    sharing()
    measurements(data)
    i11_audit_controls()
    local_refinements()
    stateful_refinements()
    i11_stress()
    print("I9 verification passed: all experiments and controls", flush=True)


if __name__ == "__main__":
    main()
