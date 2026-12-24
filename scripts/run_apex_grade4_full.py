"""Benchmark the bare symbolic Grade 4 population against the E3 topic inventory."""

import resource
import sys

if __name__ == "__main__":
    if sys.flags.optimize or not sys.dont_write_bytecode:
        raise SystemExit("Run with assertions and PYTHONDONTWRITEBYTECODE=1.")
    inherited = resource.getrlimit(resource.RLIMIT_AS)
    ceiling = min([6 * 1024**3] + [limit for limit in inherited if limit != resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS, (ceiling, ceiling))

from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from graphlib import TopologicalSorter
from itertools import product
from math import gcd, lcm
import re
from time import perf_counter

import apex_evidence as evidence
from mastery_dag.apex import discovery, linkage, practice, solver
from reference_grade4 import grade4_c1 as grade
from reference_grade4.grade4_full import UNITS, conversion_factor, conversion_valid, nearest
from run_apex_grade4_31 import EVIDENCE, LIMITS, grade_requests, progress, replay_winner, workloads

f, m, form = grade._fraction, grade._mixed, grade.Form
ELIGIBLE_ONLY = {"regroup", "standard_to_expanded", "expanded_to_standard"}
TRANSFER_CASES = {
    "UnitKind": "Unseen unit names",
    "UnitConversion": "Unseen unit pair; ratios absent from prompts",
    "AngleType": "Unseen angle labels",
    "QuadrilateralType": "Unseen right-angle counts",
}


def sequence(values):
    answer = form(grade.NIL, ())
    for value in reversed(tuple(values)):
        answer = form(grade.CONS, (value, answer))
    return answer


def decimal(whole, part, width):
    return (*map(int, str(whole)), grade.POINT, *map(int, str(part).zfill(width)))


def extra_rows(hold):
    """Declare public inscriptions and independent answer witnesses."""
    tasks = {}
    # These are decimal input grids, with every free coordinate varied in each split.
    a, b, c = ((24, 37, 52), (7, 11, 19), (4, 8, 9)) if hold else (
        (2, 5, 8, 16), (1, 3, 6, 7), (2, 3, 5))
    p, q = ((17, 29, 41), (13, 21, 31)) if hold else ((5, 7, 9), (4, 6, 8))
    digits = ((2, 5, 8) if hold else (0, 1, 3, 4, 6, 7, 9))
    widths = (1, 2)
    order = evidence.cmp

    def add(name, axes, case, *, invariant=()):
        rows, witnesses = {}, []
        for args in product(*axes):
            example = case(*args)
            if example is None:
                continue
            givens, result = example
            answer = evidence.graph(result)
            assert givens not in rows, (name, givens)
            rows[givens] = (answer,)
            witnesses.append((args, {answer}))
        try:
            anchors = evidence.witnesses(witnesses, invariant=invariant)
        except AssertionError as error:
            raise AssertionError(name, error) from error
        # Preserve the independent-coordinate witnesses and evenly sample the
        # remaining grid before any candidate controller is generated.
        size = min(len(rows), 32 if hold else 128)
        anchors.update(i * (len(rows) - 1) // (size - 1) for i in range(size))
        tasks[name] = {args: answer for i, (args, answer) in enumerate(rows.items()) if i in anchors}

    def numeric(name, axes, rule, valid=lambda *args: True):
        add(name, axes, lambda *args: (args, rule(*args)) if valid(*args) else None)

    add("ProductThenDivide", (a, b, c), lambda x, y, d: (
        (form(118, (form(grade.EXPR_MUL, (x * d, y)), d)),), x * y), invariant=(2,))
    add("MultiplyByQuotient", (a, b, c), lambda x, y, d: (
        (form(grade.EXPR_MUL, (x, form(118, (y * d, d)))),), x * y), invariant=(2,))
    plus, times = (28,), (29,)
    add("PatternGenerate", (a, b, c, (plus, times)), lambda start, step, n, op: (
        (start, form(grade.PAIR, (op, step)), n), sequence(start + i * step if op == plus else start * step**i
                                       for i in range(n))))
    add("PatternRecognize", (a, b, (plus, times)), lambda start, step, op: (
        (sequence(start + i * step if op == plus else start * step**i for i in range(4)),),
        form(grade.PAIR, (plus if step == 1 and op == times else op,
                          0 if step == 1 and op == times else step))), invariant=(0,))
    # The position is counted from the right, starting at zero.
    numbers = (1204, 8349, 7086943, 9870765) if hold else (125, 297, 3145, 8602, 1234567)
    numeric("DigitAtPlace", (numbers, (0, 1, 2, 3, 4, 5, 6)), lambda n, i: n // 10**i % 10 * 10**i,
            lambda n, i: i < len(str(n)))
    numeric("RoundAtPlace", (numbers, (1, 2, 3)), nearest)
    add("BorrowAcrossPlaces", (numbers, (0, 1), (2, 3, 4)), lambda n, lo, hi: (
        ((n, lo, hi), sequence(int(d) + (10**(hi-lo) if i == lo else -int(i == hi))
                               for i, d in enumerate(str(n)[::-1])))
        if hi < len(str(n)) and n // 10**hi % 10 else None))
    numeric("EstimateSumAtPlace", (a, b, (1, 2)), lambda x, y, i: nearest(x, i) + nearest(y, i))
    numeric("EstimateDifference", (a, b, (1, 2)), lambda x, y, i: nearest(x, i) - nearest(y, i),
            lambda x, y, i: x >= y)
    product_left = a + ((192, 257) if hold else (137, 224))
    product_right = b + ((56, 148) if hold else (67, 153))
    numeric("EstimateProduct", (product_left, product_right, (1, 2)),
            lambda x, y, i: nearest(x, i) * nearest(y, i))
    divisors = (27, 63, 148) if hold else (15, 25, 55, 111)
    numeric("EstimateQuotient", (numbers, divisors, (1, 2)), lambda x, y, i: nearest(x, i) // nearest(y, i),
            lambda x, y, i: nearest(y, i) > 0)
    numeric("ListMultiples", (a, c), lambda n, k: sequence(n*i for i in range(1, k+1)))
    add("StripTrailingZeros", (a, (1, 2, 3)), lambda n, k: (
        (n*10**k,), form(grade.PAIR, (n, 10**k))))
    add("TrailingZeroProduct", (a, b, (1, 2), (1, 2)), lambda x, y, i, j: (
        (x*10**i, y*10**j), x*y*10**(i+j)))
    add("PowerTenProduct", (a, (1, 2, 3)), lambda x, i: ((x, 10**i), x*10**i))
    add("PowerTenDivision", (a, (1, 2, 3)), lambda x, i: ((x*10**i, 10**i), x), invariant=(1,))
    add("RepeatedAddition", (a, c), lambda n, k: ((n, k), sequence((n,)*k)))
    add("RepeatedSubtraction", (a, c), lambda n, k: (
        (n, k), sequence(n*i for i in reversed(range(k+1)))))
    numeric("Dividend", (b, a, (0, 1, 2)), lambda d, k, r: d*k+r, lambda d, k, r: r < d)
    add("RemainderFromQuotient", (b, a, (0, 1, 2)), lambda d, k, r: (
        ((d*k+r, d, k), r) if r < d else None), invariant=(0, 1))
    add("ScaleFraction", (digits, p, b), lambda n, d, k: ((f(n,d), k), f(n*k,d*k)))
    add("LeastDenominator", (digits, p, digits, q), lambda n, d, k, e: (
        (f(n,d), f(k,e)), lcm(d,e)), invariant=(0, 2))
    add("ImproperTest", (a, q), lambda n, d: ((f(n,d),), (10+int(n >= d),)))
    add("BenchmarkFraction", (a, q, (1, 2)), lambda n, d, k: ((f(n,d), f(1,k)), order(n*k,d)))
    add("SplitFraction", (a, p, c), lambda n, d, k: (
        ((f(n,d), k), form(grade.PAIR, (f(k,d), f(n-k,d)))) if k <= n else None))
    add("MixedSubtract", (a, digits, c, digits, p), lambda w, n, z, k, d: (
        ((m(w,n,d), m(z,k,d)), m(w-z+(n-k)//d, (n-k)%d, d))
        if max(n,k) < d and (w,n) >= (z,k) else None))
    add("SimplifiedFractionProduct", (digits, p, b), lambda n, d, k: (
        (f(n,d), k), f(n*k//gcd(n*k,d), d//gcd(n*k,d))))
    add("DecimalHundredths", (a, widths), lambda n, w: ((f(n,10**w),), f(n*10**(2-w),100)))
    add("MixedToDecimal", (a, digits, widths), lambda n, r, w: (
        (m(n,r,10**w),), decimal(n,r,w)))
    add("DecimalToMixed", (a, digits, widths), lambda n, r, w: (
        (decimal(n,r,w),), m(n,r,10**w)))
    add("DecimalSum", (a, digits, b, digits, widths, widths), lambda x, r, y, s, w, v: (
        (decimal(x,r,w), decimal(y,s,v)),
        decimal(x+y+(r*10**(2-w)+s*10**(2-v))//100, (r*10**(2-w)+s*10**(2-v))%100, 2)))
    add("DecimalOrder", (a, digits, a, digits, widths, widths), lambda x, r, y, s, w, v: (
        (decimal(x,r,w), decimal(y,s,v)), order(100*x+r*10**(2-w), 100*y+s*10**(2-v))))
    # Unit symbols are literal public tokens, with no ratio in the prompt.
    units = {unit: (30, *map(int, str(i))) for i, unit in enumerate(UNITS)}
    dimensions = tuple(dict.fromkeys(kind for kind, _ in UNITS.values()))
    unit_splits = (tuple(UNITS)[::2], tuple(UNITS)[1::2])
    add("UnitKind", (unit_splits[hold],), lambda unit: (
        (units[unit],), (20 + dimensions.index(UNITS[unit][0]),)))
    add("UnitConversion", (a, tuple(UNITS), tuple(UNITS)), lambda n, u, v: (
        ((n, units[u], units[v]), n*conversion_factor(u,v))
        if conversion_valid((n,u,v)) else None))
    add("RectSideFromArea", (a, b), lambda x, y: ((x*y, y), x), invariant=(1,))
    add("RectSideFromPerimeter", (a, b), lambda x, y: ((2*(x+y), y), x), invariant=(1,))
    numeric("MissingAngle", ((90, 180, 360), a), lambda x, y: x-y)
    add("FractionOfTurn", (a, (60, 90, 120, 180, 240, 360)),
        lambda n, d: ((f(n,d),), 360*n//d) if 360*n % d == 0 else None)
    def angle_type(n):
        return (16 + sum(n >= boundary for boundary in (1, 90, 91, 180, 181, 360)),)
    numeric("AngleType", (((0, 90, 180, 360, 44, 112, 271) if hold else
                           (1, 30, 89, 91, 125, 179, 181, 200, 359)),), angle_type)
    def triangle(x, y, z):
        return (10,) if min(x,y,z) == 0 or x+y+z != 180 else order(max(x,y,z),90,16)
    # The first two angles vary independently; their sum determines the third.
    add("TriangleByAngle", ((30, 45, 100) if hold else (20, 50, 90),
                            (22, 40, 59) if hold else (15, 30, 45)), lambda x,y: (
        (x,y,180-x-y), triangle(x,y,180-x-y)))
    sides = (3, 7, 8, 16) if hold else (2, 4, 5, 9)
    numeric("TriangleBySide", (sides,)*3, lambda *s: (
        10 if 2 * max(s) >= sum(s) else 15 + len(set(s)),))
    quad = {(2, 4, 1): 24, (2, 4, 0): 23, (2, 0, 1): 22, (2, 0, 0): 21,
            (1, 2, 0): 20, (1, 0, 0): 20, (0, 0, 0): 19, (0, 1, 0): 19, (0, 2, 0): 19}
    numeric("QuadrilateralType", ((0, 1, 2), (1, 2) if hold else (0, 4), (0, 1)),
            lambda p, r, e: (quad.get((p, r, e), 10),))
    add("FractionAsQuotient", (a, p), lambda n, d: ((f(n,d),), form(118, (n,d))))
    add("FractionToDecimalFull", (a, digits, widths), lambda n, r, w: (
        (f(n*10**w+r,10**w),), decimal(n,r,w)))
    add("DecimalToFractionFull", (a, digits, widths), lambda n, r, w: (
        (decimal(n,r,w),), f(n*10**w+r,10**w)))
    def terms(n):
        return sequence(int(digit)*10**i for i, digit in
                        reversed(tuple(enumerate(str(n)[::-1]))) if digit != "0")
    numeric("WideExpand", (numbers,), terms)
    add("WideContract", (numbers,), lambda n: ((terms(n),), n))
    return tasks


def numeric_call(tag, arity, rule):
    """Accept correct intermediate arithmetic on nonnegative whole numbers."""
    def accepts(raw, answer):
        prompt = grade._read(raw, (tag, arity))
        return (prompt is not None and all(grade._number(value) for value in prompt.fields)
                and answer == evidence.graph(rule(*prompt.fields)))

    return accepts


def requests():
    original = workloads(120)
    deployed, _, original_checks = grade_requests(original)
    fit_source, held_source = evidence.rows(), evidence.rows(True)
    public = defaultdict(dict)
    census = {}
    multiply = grade.BY_NAME["multiply"]
    request = deployed[multiply.tag]
    fitting = dict(request.solved)
    for left, right in product(range(16), (10, 100)):
        fitting[evidence.graph(form(multiply.tag, (left, right)))] = (evidence.graph(left * right),)
    deployed[multiply.tag] = replace(request, solved=tuple(fitting.items()),
                                     call_accepts=numeric_call(multiply.tag, 2, lambda x, y: x*y))
    for family in grade.FAMILIES:
        request = deployed[family.tag]
        fitted = dict(request.solved)
        cases = {raw for raw, checks in original_checks.items() if family.name in checks}
        source = evidence_name = None
        if family.name in EVIDENCE:
            evidence_name = EVIDENCE[family.name]
            source = held_source[evidence_name]
        if source is not None:
            source_tag = source[0][0].labels[0]
            for raw, _ in source:
                parsed = grade._read(raw, (source_tag, family.arity))
                assert parsed is not None, evidence_name
                fields = parsed.fields[::-1] if family.name == "missing_addend" else parsed.fields
                if family._valid(fields):
                    cases.add(evidence.graph(form(family.tag, fields)))
        if family.name == "fraction_times_whole":
            cases.update(evidence.graph(form(family.tag, (f(n, d), k)))
                         for n, d, k in product((1, 3, 7), (11, 15, 21), (2, 5, 12)))
        if family.name == "primes_up_to":
            cases.update(evidence.graph(form(family.tag, (bound,))) for bound in range(81, 101))
        if family.name in ELIGIBLE_ONLY:
            fitted = {raw: answers for raw, answers in fitted.items() if family.eligible(raw)}
            cases = {raw for raw in cases if family.eligible(raw)}
            deployed[family.tag] = request = replace(request, solved=tuple(fitted.items()),
                                                      accepts=family.accepts, call_accepts=family.accepts)
        if not cases.difference(fitted) or family.name in {"fraction_to_decimal", "decimal_to_fraction"}:
            # Reserve a deterministic subset when no held prompts remain,
            # or to cover tenths and hundredths in the decimal conversions.
            held = tuple(raw for i, raw in enumerate(fitted) if i % 4 == 2)
            reserved = set(held)
            fitted = {raw: answers for raw, answers in fitted.items() if raw not in reserved}
            deployed[family.tag] = request = replace(request, solved=tuple(fitted.items()),
                                                      call_accepts=family.accepts)
            cases.update(held)
        cases.difference_update(fitted)
        fit_count = sum(map(family.eligible, fitted))
        assert cases and fit_count, family.name
        census[family.name] = fit_count, len(cases)
        for raw in sorted(cases, key=repr):
            public[raw][family.name] = family.accepts

    by_tag = defaultdict(dict)
    for raw, checks in public.items():
        by_tag[raw.labels[0]][raw] = checks
    for tag, request in deployed.items():
        deployed[tag] = replace(request, prompts=tuple(by_tag[tag]))

    train_extra, held_extra = extra_rows(False), extra_rows(True)
    for grid, operands, turn in ((train_extra, (224, 67, 2), f(8, 240)),
                                 (held_extra, (192, 56, 2), f(24, 240))):
        assert grid["EstimateProduct"][operands] == (evidence.graph(20_000),)
        assert grid["FractionOfTurn"][(turn,)] == (evidence.graph(360 * turn.fields[0] // 240),)
    additions = tuple(name for name in fit_source
                      if name != "Euclid I.1" and name not in EVIDENCE.values())
    allocated = iter(tag for tag in (*range(62, 96), *range(111, 127))
                     if tag not in deployed and tag != 118)
    for name in (*additions, *train_extra):
        if name in additions:
            train, held = (dict(source[name]) for source in (fit_source, held_source))
            tag = next(iter(train)).labels[0]
            accepts_call = evidence.call_law(name, tag)
            if name == "Round100":
                accepts_call = numeric_call(tag, 1, lambda n: nearest(n, 2))
            elif name == "EstimateAdd":
                accepts_call = numeric_call(tag, 2, lambda x, y: nearest(x, 1) + nearest(y, 1))
        else:
            tag = next(allocated)
            train, held = ({evidence.graph(form(tag, args)): answer
                            for args, answer in source[name].items()}
                           for source in (train_extra, held_extra))
            accepts_call = None
        assert tag not in deployed and train.keys().isdisjoint(held), name
        all_rows = train | held

        def accepts(raw, answer, rows=all_rows):
            return answer in rows.get(raw, ())

        def call_accepts(raw, answer, accepts=accepts, law=accepts_call):
            return accepts(raw, answer) or (law is not None and law(raw, answer))

        deployed[tag] = discovery.Request(tuple(held), accepts, solved=tuple(train.items()),
                                          call_accepts=call_accepts)
        public.update((raw, {name: accepts}) for raw in held)
        census[name] = len(train), len(held)

    # Different node numberings can represent the same public inscription.
    # Give held-out rows priority when an alias occurs in the fitting evidence.
    for tag, request in deployed.items():
        held_keys = {practice.raw_key(raw) for raw in request.prompts}
        fitting = tuple((raw, answers) for raw, answers in request.solved
                        if practice.raw_key(raw) not in held_keys)
        if len(fitting) != len(request.solved):
            deployed[tag] = replace(request, solved=fitting)
            for family in grade.FAMILIES:
                if family.tag == tag:
                    census[family.name] = sum(family.eligible(raw) for raw, _ in fitting), census[family.name][1]
    assert len({practice.raw_key(raw) for raw in public}) == len(public)
    for request in deployed.values():
        fitting = {practice.raw_key(raw) for raw, _ in request.solved}
        assert fitting.isdisjoint(map(practice.raw_key, request.prompts))
        assert all(request.accepts(raw, answer)
                   for raw, answers in request.solved for answer in answers)
    return deployed, public, census


def graph_report(design, public, calls):
    predecessors = {stage: set() for stage in design.stages}
    neighbors = {stage: set() for stage in design.stages}
    for tail, head in design.covers:
        predecessors[head].add(tail)
        neighbors[head].add(tail)
        neighbors[tail].add(head)
    tier = {}
    for stage in TopologicalSorter(predecessors).static_order():
        tier[stage] = 1 + max((tier[parent] for parent in predecessors[stage]), default=0)
    components = []
    pending = set(design.stages)
    while pending:
        component = {min(pending)}
        queue = list(component)
        for node in queue:
            new = neighbors[node] - component
            component.update(new)
            queue.extend(new)
        pending -= component
        components.append(sorted(component))
    isolates = [nodes[0] for nodes in components if len(nodes) == 1]
    proper = sum(not design.practice.stages[s].full for s in design.stages)
    print(f"\n## Generated mastery DAG\n\n{len(design.stages)} stages ({proper} proper), "
          f"{len(design.covers)} covers, {len(design.order)} strict pairs, "
          f"depth {max(tier.values())} stages, {len(components)} weak components, "
          f"{len(isolates)} isolates.\n")
    print("Stage | Tier | Scope | Checked topic labels | Active assessments | Load")
    print("--- | ---: | --- | --- | ---: | ---:")
    stage_names = {}
    for s in sorted(design.stages):
        stage = design.practice.stages[s]
        rows = design.assessments[s]
        labels = sorted({topic(name) for i in rows for name in public[design.practice.records[i].raw]})
        scope = "full"
        if not stage.full:
            (measure, bound), = design.practice.minimal_predicates(s, design.active_records)
            scope = f"proper · {measure} ≤ {bound}"
        print(f"S{s} | {tier[s]} | {scope} | {', '.join(labels)} | {len(rows)} | {design.loads[s]}")
        stage_names[s] = f"{', '.join(labels)} (S{s})"
    print("\nCovers (prerequisite → dependent)\n")
    for tail, head in sorted(design.covers):
        print(f"- {stage_names[tail]} → {stage_names[head]}")
    print("\nNonsingleton components\n")
    for component in components:
        if len(component) > 1:
            print("- " + " · ".join(stage_names[s] for s in component))
    print("\nIsolates\n")
    for s in isolates:
        print(f"- {stage_names[s]}")
    print("\n## Verified CALL graph\n\nEdges point from callee to caller. Counts aggregate "
          "all fitting and held-out replays. Bracketed IDs distinguish module variants.\n")
    print("Callee | Caller | Invocations\n--- | --- | ---:")
    for (callee, caller), count in sorted(calls.items(), key=lambda edge: (
            edge[0][1].startswith("Public entry"), edge[0])):
        print(f"{callee} | {caller} | {count}")


def topic(name):
    names = {"add": "Whole-number addition", "multiply": "Whole-number multiplication",
             "subtract": "Whole-number subtraction", "divide_remainder": "Division with remainder",
             "gcf": "Greatest common factor", "lcm": "Least common multiple",
             "prime100": "Primality through 100", "prime120": "Primality through 120",
             "round10": "Round to tens", "Round100": "Round to hundreds",
             "Add3": "Add three numbers", "times10": "Multiply by 10", "times100": "Multiply by 100"}
    words = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name).replace("_", " ")
    return names.get(name, words[:1].upper() + words[1:])


def assessment_sample(public, requests, tag_families):
    pool = defaultdict(dict)
    for raw, checks in public.items():
        pool[practice.raw_key(raw)].update(checks)
    for request in requests:
        for raw, _ in request.solved:
            raw = practice.raw_key(raw)
            for name in tag_families[request.tag]:
                family = grade.BY_NAME.get(name)
                if family is None or family.eligible(raw):
                    pool[raw][name] = request.accepts if family is None else family.accepts
    by_family = defaultdict(list)
    for raw, checks in pool.items():
        for name in checks:
            by_family[name].append(raw)
    sampled = set()
    for family in by_family.values():
        # Include the extremes and evenly spaced ranks between them.
        family.sort(key=lambda raw: (len(raw.labels), sum(d for d in raw.labels if 0 <= d <= 9),
                                     raw.labels, repr(raw.links)))
        count = min(12, len(family))
        sampled.update(family[i * (len(family) - 1) // max(1, count - 1)] for i in range(count))
    return {raw: checks for raw, checks in pool.items() if raw in sampled}


def peak_rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024


def main():
    start = perf_counter()
    deployed, public, census = requests()
    held_total = len(public)
    assert len(census) == 93
    tag_families = {tag: {name for raw in request.prompts for name in public[raw]}
                    for tag, request in deployed.items()}
    tag_names = {tag: ", ".join(sorted(map(topic, names))) for tag, names in tag_families.items()}
    tags = tuple(deployed)
    before = perf_counter()
    progress(f"Discovering {len(tags)} tags on {len(public)} disjoint held-out prompts")
    candidates = discovery.discover_routes(deployed.values(), limits=LIMITS)
    print(f"Discovery wall {perf_counter()-before:.3f} s for {len(tags)} public tags, "
          f"peak RSS {peak_rss():.1f} MiB.\n")
    partitions = {tag: tuple({tag: route} for route in rivals)
                  for tag, rivals in zip(tags, candidates, strict=True) if rivals}
    successful = {name for raw, checks in public.items() if raw.labels[0] in partitions
                  for name in checks}
    print("Family | Fitting | Unseen | Verified routes | Benchmark condition")
    print("--- | ---: | ---: | ---: | ---")
    counts = {name: len(partitions.get(raw.labels[0], ())) for raw, checks in public.items()
              for name in checks}
    for name, (fit, held) in sorted(census.items()):
        print(f"{name} | {fit} | {held} | {counts[name]} | {TRANSFER_CASES.get(name, '')}")
    print(f"\n{len(successful)}/{len(census)} families passed held-out replay.", flush=True)
    kept = [request for tag, request in deployed.items() if tag in partitions]
    public = {raw: checks for raw, checks in public.items() if raw.labels[0] in partitions}
    assessment = assessment_sample(public, kept, tag_families)
    sampled = [replace(request, prompts=tuple(raw for raw in assessment if raw.labels[0] == request.tag))
               for request in kept]
    # The catalogue gives each supported request one unit of exposure,
    # split uniformly over its sampled assessments, including shared tags.
    parameters = solver.Parameters(H=220, load_law="L2", assessment_weight=150, c=50, gamma=8)
    before = perf_counter()
    progress(f"Freezing {sum(map(len, partitions.values()))} routes on {len(assessment)} assessments")
    catalogue = discovery.build_catalogue(sampled, partitions=partitions, parameters=parameters,
                                           limits=LIMITS, probe_fuel=1)
    assert len(catalogue.population.questions) == len(kept)
    assert sum(catalogue.population.weights().values()) == len(kept)
    print(f"\nCatalogue wall {perf_counter()-before:.3f} s, {len(assessment)} sampled assessments, "
          f"{len(catalogue.practice.records)} traces, {len(catalogue.practice.stages)} candidate stages, "
          f"peak RSS {peak_rss():.1f} MiB.", flush=True)
    if empty := [block.key for block in catalogue.blocks if not block.schedules]:
        raise AssertionError(f"G2 has no admissible schedule for tags {empty}")
    for ceiling in (220, 250):
        catalogue = replace(catalogue, parameters=replace(parameters, H=ceiling))
        before = perf_counter()
        progress(f"Solving at H={ceiling} with a 1% target gap, 45 s joint search budget and two workers")
        result = solver.solve(catalogue, relative_gap=Fraction(1, 100), time_limit=45, workers=2)
        print(f"Solve at H={ceiling}: {result.status} in {perf_counter()-before:.3f} s "
              f"({result.compile_seconds:.3f} compile, {result.solve_seconds:.3f} search).")
        if result.design is not None:
            break
    design = result.design
    assert design is not None, result
    before = perf_counter()
    solver.verify(catalogue, design)
    gap = (design.objective - result.lower_bound) / design.objective
    print(f"Image {design.bits} bits, J={design.objective}, lower bound {result.lower_bound}, "
          f"relative gap {float(100*gap):.6f}%.")
    print(f"Ceiling {design.parameters.H}, peak lesson load {max(design.loads.values())}, "
          f"expected execution ticks {design.deployment} across {len(kept)} unit-exposure tasks.")
    if result.conditional_lower_bound is not None:
        conditional_gap = (design.objective - result.conditional_lower_bound) / design.objective
        print(f"Fixed-installation lower bound {result.conditional_lower_bound}, "
              f"relative gap {float(100*conditional_gap):.6f}%.")
    selected = tuple(next(row for row in block.schedules if row.key == key)
                     for block, key in zip(catalogue.blocks, design.schedules, strict=True))
    routes = {tag: partitions[tag][index][tag] for tag, index in design.schedules}
    image = catalogue.link(selected)
    image.verify_relocation()
    decoded = linkage.BinaryImage.from_bytes(image.image.canonical_bytes)
    assert decoded == image.image and len(decoded.canonical_bytes)*8 == design.bits
    image = replace(image, image=decoded)
    image.verify_relocation()
    replay_winner(design, image, assessment, routes)
    installation = discovery.install(routes, local_limit=LIMITS.bits)
    checker = practice.checked_factors(image, installation.contracts,
                                       public_entries=installation.public_entries)
    contract_names = {(request.call_accepts or request.accepts): tag_names[tag]
                      for tag, request in deployed.items()}
    module_names = {name: f"{contract_names[contract.accepts]} [{name.removeprefix('g1-')[:8]}]"
                    for name, contract in installation.contracts.items()}
    module_names.update({f"$route-{tag}": f"Public entry for {tag_names[tag]}" for tag in routes})
    calls = Counter()
    progress("Replaying the decoded winner over all fitting and held-out prompts")
    for request in kept:
        for raw in (*request.prompts, *(raw for raw, _ in request.solved)):
            replay, _ = checker.verify(raw, LIMITS)
            assert request.accepts(raw, replay.submission)
            assert all(check(raw, replay.submission) for check in public.get(raw, {}).values())
            for event in replay.trace:
                if decoded.code[event.pc].op == discovery.Op.CALL:
                    caller = image.sites[event.pc].module
                    callee = image.sites[event.next_pc].module
                    calls[module_names[callee], module_names[caller]] += 1
    rejected_held = rejected_fit = 0
    machine = checker.machine(LIMITS)
    for tag, request in deployed.items():
        if tag in routes:
            continue
        for raw in (*request.prompts, *(raw for raw, _ in request.solved)):
            replay = machine.run(raw, trace=True)
            stop = replay.trace[-1].pc
            assert replay.submission is None and replay.reason == "unresolved stop"
            assert image.sites[stop].module == image.entry.module and decoded.code[stop].op == discovery.Op.FAIL
        rejected_held += len(request.prompts)
        rejected_fit += len(request.solved)
    assert len(public) + rejected_held == held_total
    print(f"Independent certification, binary decode, relocation and checked replay passed on "
          f"{len(public)} held-out and {sum(len(r.solved) for r in kept)} fitting prompts.")
    print(f"The dispatcher explicitly rejected {rejected_held} held-out and {rejected_fit} "
          f"fitting prompts from unsupported tags. Certification and replay took "
          f"{perf_counter()-before:.3f} s.")
    for tag, route in sorted(routes.items()):
        print(f"- Tag {tag} · {module_names[route.entry.module]}")
    graph_report(design, assessment, calls)
    print(f"\nTotal wall {perf_counter()-start:.3f} s. Peak RSS {peak_rss():.1f} MiB.")


if __name__ == "__main__":
    try:
        main()
    except MemoryError:
        raise SystemExit("Grade 4 run exhausted memory under its hard address-space limit.") from None
