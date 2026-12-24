"""Run the frozen H1/H2/H3 Grade 4 slice on fixed training and transfer sets."""

from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
from itertools import product
from random import Random
import sys
from time import perf_counter

from mastery_dag import h1, h2, h3
from mastery_dag.h1.canonical import _order
from mastery_dag.h2.model import Work
from mastery_dag.h3.exact import encode_sum
from mastery_dag.h3.pricing import replay


DIGIT, NUMERAL, ORDER, REQUEST, RESPONSE = range(3, 8)
NIL, CONS = range(2)
TASKS = {
    "digit_add": ((DIGIT, DIGIT), 0),
    "digit_missing_addend": ((DIGIT, DIGIT, DIGIT), 1),
    "digit_compare": ((DIGIT, DIGIT), 2),
    "digit_mul": ((DIGIT, DIGIT), 0),
    "digit_div_exact": ((DIGIT, DIGIT, DIGIT), 1),
    "times10": ((NUMERAL,), 3),
    "div10_exact": ((NUMERAL,), 3),
    "numeral_compare": ((NUMERAL, NUMERAL), 2),
    "add_no_carry": ((NUMERAL, NUMERAL), 3),
    "numeral_add": ((NUMERAL, NUMERAL), 3),
    "numeral_sub": ((NUMERAL, NUMERAL), 3),
    "round10": ((NUMERAL,), 3),
    "mul_by_digit": ((NUMERAL, DIGIT), 3),
}
NAMES = tuple(TASKS)
REQUEST_TAG = {name: i for i, name in enumerate(NAMES, 2)}
RESPONSE_TAG = 2 + len(TASKS)
RESPONSE_FIELDS = ((DIGIT, DIGIT), (DIGIT,), (ORDER,), (NUMERAL,))
SORT_NAMES = ("Ref", "Label", "Bool", "Digit", "Numeral", "Order", "Request", "Response")
TAG_NAMES = ("nil", "cons", *NAMES, "digit_pair", "digit", "order", "numeral")
INVERSES = {
    "digit_missing_addend": "digit_add",
    "digit_div_exact": "digit_mul",
    "div10_exact": "times10",
}


def tree(variants):
    return h1.TreeDecl(tuple(h1.Variant(fields) for fields in variants))


SORTS = (
    h1.EnumDecl(10), tree(((), (DIGIT, NUMERAL))), h1.EnumDecl(3),
    tree(fields for fields, _ in TASKS.values()), tree(RESPONSE_FIELDS),
)
SIGNATURE = h1.PublicSignature((REQUEST,), answer=RESPONSE)
PROFILE = h1.Profile()
WAKE = h2.Budget(d=8, h=8, g=64, b=20_000)
SLEEP = 20_000
FULL_WAKE = replace(WAKE, b=4_096)
FULL_SLEEP = 1_024
PRICING = h2.Pricing()


def numeral(number):
    if not number:
        return h1.Term(NIL)
    return h1.Term(CONS, (number % 10, numeral(number // 10)))


def spelling(value):
    if isinstance(value, h1.Term):
        return (value.tag, *(atom for field in value.fields for atom in spelling(field)))
    return (value,)


def row(name, inputs, output):
    fields, variant = TASKS[name]
    request = h1.Term(REQUEST_TAG[name], tuple(
        numeral(n) if sort == NUMERAL else n for n, sort in zip(inputs, fields)
    ))
    expected = (RESPONSE_TAG + variant, *(atom
        for n, sort in zip(output, RESPONSE_FIELDS[variant])
        for atom in spelling(numeral(n) if sort == NUMERAL else n)))
    return h2.TaskRow(h1.Prompt(SIGNATURE, (), (request,)), expected.__eq__, expected)


def order(a, b):
    return ((a > b) - (a < b) + 1,)


def fact(name, args, answer):
    """Identify the same arithmetic exercise up to reversal and response format."""
    if name == "digit_missing_addend":
        return fact("digit_add", (args[0], answer[0]), ())
    if name == "digit_div_exact":
        return fact("digit_mul", (args[0], answer[0]), ())
    if name == "numeral_sub":
        return fact("digit_add", (args[1], answer[0]), ())
    if name == "div10_exact":
        return "shift", answer
    if name == "times10":
        return "shift", args
    family = {
        "digit_add": "add", "add_no_carry": "add", "numeral_add": "add",
        "digit_compare": "compare", "numeral_compare": "compare",
        "digit_mul": "multiply", "mul_by_digit": "multiply",
    }.get(name)
    return (family, tuple(sorted(args))) if family else (name, args)


def reserved_digit_fact(a, b):
    return b % 5 == (1, 0, 2, 4, 3)[a % 5]


def numeral_inputs(widths, rng):
    """Fixed-seed stratification by width, with ordinary boundary cases."""
    for width in widths:
        low, high = 10 ** (width - 1), 10 ** width - 1
        yield from (low, high, *rng.sample(range(low, high + 1), 8))


def cases(held):
    """Generate the declared corpus directly. Arithmetic here is the whole-answer oracle."""
    data = {name: {} for name in TASKS}

    def add(name, args, answer):
        family, operands = fact(name, args, answer)
        if (not held and family in ("add", "compare", "multiply")
                and max(operands) < 10 and reserved_digit_fact(*operands)):
            return
        assert args not in data[name] or data[name][args] == answer
        data[name][args] = answer

    for a, b in product(range(10), repeat=2):
        if reserved_digit_fact(a, b) != held:
            continue
        sum_pair, product_pair = divmod(a + b, 10), divmod(a * b, 10)
        add("digit_add", (a, b), sum_pair)
        add("digit_missing_addend", (a, *sum_pair), (b,))
        add("digit_compare", (a, b), order(a, b))
        add("digit_mul", (a, b), product_pair)
        if a:
            add("digit_div_exact", (a, *product_pair), (b,))

    widths = (4, 5) if held else (1, 2, 3)
    rng = Random(4102 if held else 4101)
    for n in (*(() if held else (0,)), *numeral_inputs(widths, rng)):
        add("times10", (n,), (10 * n,))
        add("div10_exact", (10 * n,), (n,))
        add("round10", (n,), (10 * ((n + 5) // 10),))

    for width in widths:
        base = 10 ** (width - 1)
        maximum = 10 * base - 1
        for ending in (4, 5, 6):
            n = base - base % 10 + ending
            add("round10", (n,), (10 * ((n + 5) // 10),))
        pairs = [(base, base), (maximum, base), (base, maximum), (maximum, 1)]
        for _ in range(8):
            a, b = rng.randint(base, maximum), rng.randint(base, maximum)
            pairs.extend(((a, b), (b, a), (a, a)))
        for a, b in pairs:
            add("numeral_compare", (a, b), order(a, b))
            add("numeral_add", (a, b), (a + b,))
            add("numeral_sub", (max(a, b), min(a, b)), (abs(a - b),))
            # A digitwise complement gives varied valid no-carry operands, not learner inputs.
            digits = [int(c) for c in str(a)]
            b = int("".join(str(rng.randrange(10 - digit)) for digit in digits))
            add("add_no_carry", (a, b), (a + b,))
        minuend = 2 * base if held else base
        add("numeral_sub", (minuend, 1), (minuend - 1,))

    for n in dict.fromkeys(numeral_inputs((4,) if held else widths, rng)):
        for digit in range(10):
            add("mul_by_digit", (n, digit), (n * digit,))
    if not held:
        for name in ("numeral_compare", "add_no_carry", "numeral_add", "numeral_sub"):
            add(name, (0, 0), (0 if name != "numeral_compare" else 1,))
        for digit in range(10):
            add("mul_by_digit", (0, digit), (0,))
    return data


def image_id(image):
    return sha256(image).hexdigest()[:16]


def library_summary(lib):
    return (len(lib.definitions), len(lib.tables), sum(
        len(clause.boxes) for definition in lib.definitions for clause in definition.clauses))


def describe(image):
    lib = h1.decode(image, SIGNATURE)
    numbering = _order(lib, lib.entry)
    print(f"  canonical library {image_id(image)} ({len(image)} bytes), entry D0")

    def sort_name(sort):
        if sort < len(SORT_NAMES):
            return SORT_NAMES[sort]
        return f"sort{sort}={lib.sorts[sort - 3]}"

    for i, table in enumerate(lib.tables):
        print(f"    T{numbering['table'][i]} (image table {i}) {tuple(map(sort_name, table.sorts))} "
              f"({len(table.rows)} rows) = {table.rows}")
    for i, definition in enumerate(lib.definitions):
        print(f"    D{numbering['def'][i]} (image definition {i}) "
              f"{tuple(map(sort_name, definition.sorts))}")
        for clause in definition.clauses:
            guard = clause.guard
            condition = guard.kind.name
            if guard.kind == h1.GuardKind.TAG:
                condition += f" {guard.wires} = {TAG_NAMES[guard.auxiliary]}"
            elif guard.wires:
                condition += f" {guard.wires} aux={guard.auxiliary}"
            body = []
            for box in clause.boxes:
                argument = ""
                if box.op == h1.Op.CONSTRUCTOR:
                    argument = TAG_NAMES[box.auxiliary]
                elif box.op == h1.Op.TABLE:
                    argument = f"T{numbering['table'][box.auxiliary]}"
                elif box.op in (h1.Op.CALL, h1.Op.SPLIT):
                    argument = f"D{numbering['def'][box.auxiliary]}"
                elif box.op == h1.Op.LITERAL:
                    argument = str(box.auxiliary)
                body.append(f"{box.op.name}{box.wires}" + (f" [{argument}]" if argument else ""))
            print(f"      {condition} -> {', '.join(body) or '(empty)'}")


def learn(label, tasks, *, budget=WAKE, sleep_budget=SLEEP):
    """Observe the engine's counters and timings without replacing any engine functions."""
    counts = []
    timings = []
    init = Work.__init__.__code__

    def finish(frame, event, _):
        if event == "return":
            parent = frame.f_back
            scope = parent.f_code.co_name
            local = parent.f_locals
            target = ((tasks[local["task"]].task_id,) if scope == "grow" else
                      tuple(tasks[i].task_id for i in local["target"]) if scope == "sleep"
                      else ())
            counts.append((scope, target, frame.f_locals["self"], frame.f_locals["limit"]))
        return finish

    def trace(frame, event, _):
        if event != "call":
            return None
        if frame.f_code is init:
            frame.f_trace_lines = False
            return finish
        if (frame.f_globals.get("__name__") == "mastery_dag.h2.learner"
                and frame.f_code.co_name in ("grow", "sleep")):
            frame.f_trace_lines = False
            start = perf_counter()

            def elapsed(call, kind, outcome):
                if kind == "return":
                    local = call.f_locals
                    names = (tasks[local["task"]].task_id,) if call.f_code.co_name == "grow" else (
                        tuple(tasks[i].task_id for i in local["target"]))
                    seconds = perf_counter() - start
                    timings.append((call.f_code.co_name, names, seconds))
                    if call.f_code.co_name == "grow":
                        status = "installed" if outcome is not None else "uncovered"
                        print(f"  Wake attempt {names[0]}: {status} in {seconds:.3f}s "
                              "(including any Sleep)", flush=True)
                return elapsed

            return elapsed
        return None

    print(f"\nH2 {label}: {tuple(t.task_id for t in tasks)}; "
          f"Wake={budget}, Sleep work per round={sleep_budget}", flush=True)
    begin = perf_counter()
    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        result = h2.learn(tasks, SIGNATURE, SORTS, schedule=(budget,), sleep_budget=sleep_budget,
                          profile=PROFILE, pricing=PRICING)
    finally:
        sys.settrace(previous)
    print(f"  wall={perf_counter() - begin:.3f}s, frozen={result.frozen is not None}, "
          f"uncovered={result.uncovered}, charged work={sum(w.used for _, _, w, _ in counts)}, "
          f"counterexample batches={len(result.counterexamples)}")
    if not result.ledger:
        print("  no verified Wake/Sleep images")
    for i, entry in enumerate(result.ledger):
        lib = h1.decode(entry.image, SIGNATURE)
        assert len(entry.report.runs) == sum(len(t.rows) for t in tasks
                                             if t.task_id in entry.coverage)
        print(f"  ledger {i}: {entry.phase} {image_id(entry.image)} coverage={entry.coverage} "
              f"defs/tables/boxes={library_summary(lib)} "
              f"bytes={entry.report.B} T={entry.report.T} P={entry.report.P} "
              f"C={entry.report.C} J={entry.report.J}")
    by_task = defaultdict(Counter)
    for phase, names, work, limit in counts:
        if phase == "learn":
            print(f"  public dispatch work={work.used}/{limit}")
        else:
            by_task[names][phase] += work.used
    for task in tasks:
        name = task.task_id
        wakes = [(w.used, limit) for phase, names, w, limit in counts
                 if phase == "grow" and names == (name,)]
        entries = [e for e in result.ledger if name in e.coverage]
        wall = sum(seconds for phase, names, seconds in timings
                   if phase == "grow" and names == (name,))
        truncated = sum(item[:2] == ("wake", name) for item in result.truncations)
        print(f"  {name}: {'covered' if entries else 'uncovered'}; grow wall={wall:.3f}s "
              "(includes Sleep) "
              f"work per attempt={wakes}, budget exceptions={truncated}, "
              f"coverage ledger phases={dict(Counter(e.phase for e in entries))}")
        if entries:
            winner = min(entries, key=lambda e: (-len(e.coverage), e.order))
            offset = 0
            row_counts = {t.task_id: len(t.rows) for t in tasks}
            for covered_name in winner.coverage:
                if covered_name == name:
                    break
                offset += row_counts[covered_name]
            runs = winner.report.runs[offset:offset + row_counts[name]]
            sites = {event.site for run in runs for event in run.events
                     if event.site[0] >= 0 and event.site[2] < 16}
            lib = h1.decode(winner.image, SIGNATURE)
            # H1 events use traversal order, which H3 replay resolves to image records.
            invoked = {inv.definition for run in runs for inv in run.invocations}
            print(f"    best verified image={image_id(winner.image)}; "
                  f"image defs/tables/boxes={library_summary(lib)}; "
                  f"task executed {len(invoked)} definition IDs and {len(sites)} box sites")
        else:
            print("    diagnostic: " + ("Wake expansion budget exhausted on at least one attempt"
                  if truncated else "bounded Wake returned no verified candidate"))
    for names, phases in by_task.items():
        if "sleep" in phases:
            works = [(w.used, limit) for phase, target, w, limit in counts
                     if phase == "sleep" and target == names]
            wall = sum(seconds for phase, target, seconds in timings
                       if phase == "sleep" and target == names)
            print(f"  Sleep coverage={names}: wall={wall:.3f}s work per round={works}")
    print(f"  truncations={result.truncations}")
    return result


def learned_modes(result, image=None):
    """Observed training modes shared by each forward/inverse task pair."""
    modes = defaultdict(lambda: defaultdict(set))
    for mode in result.modes:
        if image is not None and image != mode.image:
            continue
        if mode.kind == "definition" and mode.record == 0:
            continue
        for prompt in mode.prompts:
            modes[mode.image, mode.kind, mode.record][TAG_NAMES[prompt.entries[0].tag]].add(mode.mask)
    for (blob, kind, index), found in modes.items():
        if len(found) > 1:
            print(f"  shared {image_id(blob)} image {kind} {index}: "
                  f"{ {name: sorted(masks) for name, masks in found.items()} }")
    for inverse, forward in INVERSES.items():
        shared = [(image_id(blob), kind, index, sorted(found[forward]), sorted(found[inverse]))
                  for (blob, kind, index), found in modes.items()
                  if forward in found and inverse in found]
        changed = [item for item in shared if any(a != b for a in item[3] for b in item[4])]
        print(f"  {forward} / {inverse}: same record under different ground masks="
              f"{bool(changed)} ({len(shared)} shared records).")


def number(terms, alpha):
    if terms is None:
        return "unavailable"
    parts = [(rank, Fraction(n // 2 if n % 2 == 0 else -(n + 1) // 2, d))
             for rank, n, d in terms]
    if all(rank == 1 for rank, _ in parts):
        return str(sum((coefficient for _, coefficient in parts), Fraction()))
    approx = sum(float(coefficient) * rank ** -float(alpha) for rank, coefficient in parts)
    return f"{approx:.6f} (exact rank coefficients {parts})"


def stage_name(vertex, tasks):
    skill, cut = vertex
    name = tasks[skill[1]].task_id if skill[0] == "task" else (
        f"{'D' if skill[0] == 'def' else 'T'}{skill[1]} mask={skill[2]:#b}")
    return f"{name} [{cut if cut == 'full' else f'depth <= {cut}'}]"


def optimize(tasks, eligible, described):
    names = tuple(t.task_id for t in tasks)
    pool = tuple(dict.fromkeys(e.image for e in eligible))
    best_h2 = min(eligible, key=lambda e: e.order).image
    ids = tuple(tuple(f"{t.task_id}/{i}" for i in range(len(t.rows))) for t in tasks)
    p = h3.Parameters(H=512, wall_clock=180)
    problem = h3.Problem(SIGNATURE, SORTS, tasks, pool, p, ids, PROFILE)
    print(f"\nH3 {names}: {sum(map(len, ids))} training occurrences, "
          f"{len(pool)} distinct full-coverage images {tuple(map(image_id, pool))}", flush=True)
    if best_h2 not in described:
        describe(best_h2)
        described.add(best_h2)
    # At alpha=0 and unit weights, each unprepared compulsory load counts trace events.
    forced = min(max(len(run.events) for run in e.report.runs) for e in eligible)
    tight = max(Fraction(), forced - Fraction(1, 2))
    print(f"  lowest across pool of worst unprepared compulsory loads={forced}. "
          f"Tight H={tight} forces preparation in every feasible image.")
    selected = set()
    for name, parameters in (("standard", p), ("tight", replace(p, H=tight)),
                             ("repetition", replace(p, alpha=Fraction(1, 2)))):
        trial = replace(problem, parameters=parameters)
        print(f"  {name}: {parameters}", flush=True)
        begin = perf_counter()
        try:
            search = h3.solve(trial)
            print(f"    solve={search.status}, wall={perf_counter() - begin:.3f}s, "
                  f"meets relative gap target={search.meets_target}", flush=True)
            if search.certificate is None:
                print("    no certificate returned by solve; certify and verify need a witness")
                continue
            certificate = h3.certify(trial, search)
            verified = h3.verify(trial, certificate)
        except h3.ResourceLimit as error:
            print(f"    certify/verify resource limit: {error}")
            continue
        print(f"    h3.verify == {verified}")
        assert verified
        if search.status == "infeasible":
            print("    certified infeasible across the entire pool under this ceiling")
            continue
        (_, _, blob, catalogue, vertices, covers, meters, lessons, prices, _) = certificate
        assert len(meters) == sum(map(len, ids))
        selected.add(blob)
        if blob not in described:
            describe(blob)
            described.add(blob)
        print(f"    selected {image_id(blob)}; total={number(search.total, parameters.alpha)}; "
              f"lower={number(search.lower, parameters.alpha)}")
        if search.gap is not None:
            delta, denominator = (number(value, parameters.alpha) for value in search.gap)
            print(f"    relative gap (upper - lower) / upper = ({delta}) / ({denominator})")
        print(f"    deployment, stage, edge, hinge = "
              f"{tuple(number(value, parameters.alpha) for value in prices[:4])}")
        (image,), _ = replay(replace(trial, pool=(blob,)), lambda: None, raw=True)
        unprepared = {v: encode_sum(image.load(v)[0]) for v in vertices}
        image.records.close()
        required = {v for v, compulsory, _, _ in catalogue if compulsory}
        if not parameters.alpha:
            training = next(e.report.runs for e in eligible if e.image == blob)
            assert max(len(run.events) for run in training) == max(
                sum(Fraction(n, 2 * d) for _, n, d in unprepared[v]) for v in required)
        cuts = [stage_name(v, tasks) for v, _, _, _ in catalogue if v[1] != "full"]
        print(f"    chosen-image catalogue progressive candidates={cuts}")
        for vertex, ancestors, load, witness, omissions in lessons:
            before, after = (number(value, parameters.alpha)
                             for value in (unprepared[vertex], load))
            print(f"    {'compulsory' if vertex in required else 'optional'} "
                  f"{stage_name(vertex, tasks)}: worst load {before} -> {after}; "
                  f"ancestors={len(ancestors)}; after witness={witness}")
            for source, omitted, _ in omissions:
                print(f"    cover {stage_name(source, tasks)} -> {stage_name(vertex, tasks)} "
                      f"(load without source {number(omitted, parameters.alpha)})")
        print(f"    covers={len(covers)}, progressive cuts selected="
              f"{sum(v[1] != 'full' for v in vertices)}")
    return selected


def main():
    print("H4a Grade 4 arithmetic (13 task IDs including both addition variants)", flush=True)
    print("Numerals use least-significant digit first, with nil for zero and no leading zeros. "
          "Order is LT=0, EQ=1, GT=2. One tagged public request and one typed response. "
          "H2 creates its own empty entry. No seeded tables, helpers or prerequisites.")
    print("Fixed corpus: the digit split reserves b mod 5 = [1, 0, 2, 4, 3][a mod 5]. "
          "Forward, reverse, inverse and one-digit numeral cases share that reservation. "
          "Numeral tests are deterministic width-stratified "
          "samples and boundary cases, with zero in training. Exact div10 is split by quotient "
          "width to keep each fact on the same side as times10. Multi-digit pairs reach 1–3 "
          "digits in training and 4–5 in transfer (at least one operand); multiplication "
          "transfer uses four-digit multiplicands. All rows of each declared training set "
          "are supplied to H2. H2's own counterexample loop chooses its synthesis working set.")
    print(f"Wake={WAKE}, Sleep work per round={SLEEP}, H2 prices={PRICING}, profile={PROFILE}")
    train = cases(False)
    tasks = {name: h2.TaskSpec(name, tuple(row(name, args, value) for args, value in rows.items()))
             for name, rows in train.items()}
    for name in NAMES:
        print(f"  training {name}: {len(tasks[name].rows)}")
    assert tuple(len(train[name]) for name in NAMES[:5]) == (80, 80, 80, 80, 72)
    assert all(sum(int(x) + int(y) >= 10 for x, y in zip(
        reversed(str(a)), reversed(str(b)))) == 0 for a, b in train["add_no_carry"])

    # Cohorts are fixed before learning. A single public H1 partition can have only ten arms.
    runs = [(label, tuple(tasks[name] for name in names)) for label, names in (
        ("digit facts and shifts", NAMES[:7]),
        ("multi-digit operations", NAMES[7:]),
    )]
    observed = [(group, learn(label, group)) for label, group in runs]
    full = tuple(tasks.values())
    print("\nFull slice uses a smaller search allowance because the frozen public case "
          "router stops at ten arms and otherwise searches on the union.")
    observed.append((full, learn("full slice", full, budget=FULL_WAKE, sleep_budget=FULL_SLEEP)))
    covered = {name for group, result in observed for name in
               ({t.task_id for t in group} - set(result.uncovered))}
    best_joint = tuple(tasks[name] for name in NAMES if name in covered)
    if best_joint and not any(group == best_joint and result.frozen for group, result in observed):
        observed.append((best_joint, learn("joint subset of all observed solved tasks", best_joint)))

    # Preserve jointly verified Wake/Sleep images even if a fresh rerun loses coverage.
    tried = {tuple(t.task_id for t in group) for group, _ in observed}
    coverages = {e.coverage for _, result in observed for e in result.ledger}
    for names in sorted(coverages):
        if names not in tried and not any(set(names) < set(other) for other in coverages):
            subset = tuple(tasks[name] for name in names)
            observed.append((subset, learn("jointly solved subset rerun", subset)))
    print("\nH2 inverse-mode evidence across Wake/Sleep")
    for group, result in observed:
        print(f"  request set={tuple(t.task_id for t in group)}")
        learned_modes(result)

    described = set()
    selected = defaultdict(set)
    candidates = defaultdict(list)
    for _, result in observed:
        for entry in result.ledger:
            candidates[entry.coverage].append(entry)
    for names, entries in candidates.items():
        if any(set(names) < set(other) for other in candidates):
            continue
        chosen = optimize(tuple(tasks[name] for name in names), entries, described)
        for name in names:
            selected[name].update(chosen)
    if not candidates:
        print("H3 blocked: H2 produced no verified images, including partial coverage.")

    # Holdout construction, checks, and evaluation start after all optimization and certification.
    held = cases(True)
    assert tuple(len(held[name]) for name in NAMES[:5]) == (20, 20, 20, 20, 18)
    train_facts, held_facts = ({fact(name, args, answer)
                               for name, rows in data.items() for args, answer in rows.items()}
                              for data in (train, held))
    assert train_facts.isdisjoint(held_facts), train_facts & held_facts
    best = {}
    for _, result in observed:
        for entry in result.ledger:
            for name in entry.coverage:
                key = (-len(entry.coverage), entry.order)
                if name not in best or key < best[name][0]:
                    best[name] = key, entry.image
    print("\nHELD-OUT TRANSFER")
    for name in NAMES:
        assert held[name] and train[name].keys().isdisjoint(held[name])
        unseen = tuple(row(name, args, value) for args, value in held[name].items())
        assert {spelling(r.prompt.entries[0]) for r in unseen}.isdisjoint(
            spelling(r.prompt.entries[0]) for r in tasks[name].rows)
        if name not in best:
            print(f"  {name}: unavailable (no verified training implementation); "
                  f"{len(unseen)} held-out rows")
            continue
        baseline = best[name][1]
        alternatives = dict.fromkeys((baseline, *sorted(selected[name])))
        for image in alternatives:
            lib = h1.decode(image, SIGNATURE)
            failures = Counter()
            first = {}
            correct = 0
            for args, example in zip(held[name], unseen):
                outcome = h1.run(lib, example.prompt, profile=PROFILE, trace_events=True)
                if outcome.status == "success" and example.accepts(outcome.output):
                    correct += 1
                else:
                    status = "wrong output" if outcome.status == "success" else outcome.status
                    if (status == "inconsistent" and outcome.events
                            and outcome.events[-1].kind == "row"):
                        scan = tuple(reversed(outcome.events))
                        end = next(i for i, event in enumerate(scan) if event.kind != "row")
                        if not any(event.matched for event in scan[:end]):
                            status += f": no support in the final table scan ({end} rows)"
                    cause = status, outcome.exhausted
                    failures[cause] += 1
                    first.setdefault(cause, (args, example.solved, outcome.output))
            print(f"  {name} {image_id(image)}: {correct}/{len(unseen)} "
                  f"({correct / len(unseen):.1%}); failures={dict(failures)}")
            for cause, (args, expected, output) in first.items():
                print(f"    {cause}: example {args}, expected spelling={expected}, actual={output}")


if __name__ == "__main__":
    main()
