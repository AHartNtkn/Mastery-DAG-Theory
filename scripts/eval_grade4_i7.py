"""Evaluate the frozen Grade 4 tasks on I7 using only training cases for search.

Coordinates are zero-based. Dots denote empty cells. A comma is the printed
decimal point, and T/F are the two Boolean verdicts. Fraction bars are
implicit in the stacked numerator and denominator rows.
"""

from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from itertools import combinations
from math import isqrt
from signal import ITIMER_REAL, SIGALRM, setitimer, signal
from sys import setprofile
from time import perf_counter

from benchmarks.grade4_tasks import grade4_tasks
from mastery_dag.i7 import (
    BLANK, InvalidOrder, InvalidProgram, RunFailure, SearchSpace, TaskCase,
    analyze, peak_load, run, solve, validate, verify,
)
from mastery_dag.i7.machine import Budget, Interrupted, _budget
from mastery_dag.i7.synthesize import children, propose

SPACE = SearchSpace(G="0123456789,<>+-*/()=TF", area=1024, ink=1024)
COMPARISONS = {"compare", "compare_decimal", "compare_fraction"}
FRACTION_PAIRS = {"compare_fraction", "add_fraction", "subtract_fraction"}


def decimal_glyphs(value):
    encoded = value.replace(".", ",")
    assert encoded.replace(",", ".") == value
    return encoded


def layout(task_name, inputs):
    """Return the printed sheet and one ordered cell group per answer field."""
    words = tuple(map(str, inputs))
    lengths = tuple(map(len, words))
    width = max(lengths)
    printed = words
    fields = None

    if task_name in {"add", "round_to_place"}:
        width += 1
    elif task_name in {"subtract", "divmod"}:
        width = lengths[0]
    elif task_name in {"multiply", "lcm"}:
        width = sum(lengths)
    elif task_name == "compare_decimal":
        pieces = [decimal_glyphs(word).split(",") for word in words]
        left = max(len(whole) for whole, _ in pieces)
        right = max(len(tail) for _, tail in pieces)
        printed = tuple(whole.rjust(left, BLANK) + "," + tail.ljust(right, BLANK)
                        for whole, tail in pieces)
        width = left + 1 + right
    elif task_name == "eval_expr":
        printed = (words[0].replace(" ", ""),)
        width = len(printed[0])
    elif task_name == "factors":
        # Use the same divisor-pair capacity for every numeral of this width.
        width = 2 * isqrt(10 ** lengths[0] - 1) * (lengths[0] + 1) - 1
        printed = (words[0].ljust(width, BLANK),)
    elif task_name in FRACTION_PAIRS:
        left = max(lengths[:2])
        right = max(lengths[2:])
        printed = tuple(words[i].rjust(left, BLANK) + BLANK + words[i + 2].rjust(right, BLANK)
                        for i in (0, 1))
        width = max(left + 1 + right, max(lengths[0] + lengths[3], lengths[2] + lengths[1]) + 1,
                    lengths[1] + lengths[3])
    elif task_name == "multiply_fraction_whole":
        first = max(lengths[:2])
        second = lengths[2]
        printed = (words[0].rjust(first, BLANK) + BLANK + words[2],
                   words[1].rjust(first, BLANK) + BLANK * (second + 1))
        width = max(first + 1 + second, lengths[0] + second)
    elif task_name == "mixed_to_improper":
        whole = lengths[0]
        fraction = max(lengths[1:])
        printed = (words[0] + BLANK + words[1].rjust(fraction, BLANK),
                   BLANK * (whole + 1) + words[2].rjust(fraction, BLANK))
        width = whole + 1 + fraction
    elif task_name == "improper_to_mixed":
        whole, fraction = lengths
        width = whole + 1 + fraction
        fields = ((2, 0, whole), (2, whole + 1, width), (3, whole + 1, width))
    elif task_name == "fraction_to_decimal":
        width = max(lengths[0] + 1, lengths[1] + 1)
    elif task_name == "decimal_to_fraction":
        printed = (decimal_glyphs(words[0]),)
    else:
        assert task_name in {"compare", "is_prime", "place_value", "reduce_fraction", "gcd"}, task_name

    rows = len(printed)
    if fields is None:
        if task_name in COMPARISONS or task_name == "is_prime":
            fields = ((rows, width - 1, width),)
        elif task_name in {"divmod", "reduce_fraction", "add_fraction", "subtract_fraction",
                           "multiply_fraction_whole", "mixed_to_improper", "decimal_to_fraction"}:
            fields = ((rows, 0, width), (rows + 1, 0, width))
        else:
            fields = ((rows, 0, width),)

    sheet = tuple(row.rjust(width, BLANK) for row in printed)
    sheet += (BLANK * width,) * (max(row for row, _, _ in fields) + 1 - rows)
    return sheet, tuple(tuple((row, i) for i in range(start, end))
                        for row, start, end in fields)


def encode_answer(task_name, inputs, output):
    sheet, coords = layout(task_name, inputs)
    if task_name == "factors":
        words = (BLANK.join(map(str, output)),)
    elif task_name == "is_prime":
        words = ("T" if output else "F",)
    elif task_name == "fraction_to_decimal":
        words = (decimal_glyphs(output),)
    elif isinstance(output, tuple):
        words = tuple(map(str, output))
    else:
        words = (str(output),)

    assert len(words) == len(coords), (task_name, inputs, output)
    answer = {}
    for word, cells in zip(words, coords, strict=True):
        assert 0 < len(word) <= len(cells), (task_name, inputs, output, word, cells)
        padded = word.ljust(len(cells), BLANK) if task_name == "factors" else word.rjust(len(cells), BLANK)
        for (row, col), glyph in zip(cells, padded, strict=True):
            assert (row, col) not in answer and sheet[row][col] == BLANK
            answer[row, col] = glyph
    assert answer.keys() == {cell for field in coords for cell in field}
    return answer


def cases_for(task, examples):
    return tuple(TaskCase(layout(task.name, ex.inputs)[0], encode_answer(task.name, ex.inputs, ex.output))
                 for ex in examples)


def timed_solve(tasks, space, seconds):
    """Sample the unmodified solver stack just before its cooperative deadline."""
    sample = []

    def capture(_, frame):
        while frame:
            module = frame.f_globals.get("__name__", "")
            if module.startswith("mastery_dag.i7"):
                name = frame.f_code.co_name
                label = f"{module.rsplit('.', 1)[-1]}.{name}:{frame.f_lineno}"
                if name == "propose":
                    label += f" (approach distance={frame.f_locals.get('distance')})"
                elif name == "guided":
                    active = [n for n, stream in frame.f_locals.get("streams", {}).items() if stream.gi_running]
                    label += f" (active requests={active})"
                sample.append(label)
            frame = frame.f_back

    handler = signal(SIGALRM, capture)
    start = perf_counter()
    setitimer(ITIMER_REAL, seconds - 0.05)
    try:
        result = solve(tasks, space, seconds=seconds, nodes=float("inf"))
    finally:
        elapsed = perf_counter() - start
        setitimer(ITIMER_REAL, 0)
        signal(SIGALRM, handler)
    return result, elapsed, " <- ".join(sample)


def instructions(block):
    for op in block:
        yield op
        for sub in children(op):
            yield from instructions(sub)


def print_program(block, table_ids, indent="    "):
    directions = {(0, 1): "east", (1, 0): "south", (0, -1): "west", (-1, 0): "north"}
    if not block:
        print(f"{indent}(no instructions)")
    for op in block:
        kind = op[0]
        if kind == "w":
            _, ports, dest, table = op
            sources = tuple(port for i, port in enumerate(ports) if i != dest)
            print(f"{indent}Read {sources}; write at {ports[dest]} using {table_ids[table]}, "
                  f"canonical columns {ports}, destination column {dest}.")
        elif kind == "m":
            print(f"{indent}Step {directions[op[1]]}.")
        elif kind == "s":
            _, direction, checked, body = op
            print(f"{indent}Sweep {directions[direction]} "
                  f"({'stop at the prompt edge or on exit' if checked else 'stop on exit'}).")
            print_program(body, table_ids, indent + "  ")
        elif kind == "g":
            _, (test, offset, *args), yes, no = op
            predicate = {"f": "next step crosses the prompt edge", "b": "cell is blank",
                         "e": "cells match", "l": "cell matches literal"}[test]
            print(f"{indent}If {predicate} at {offset} {tuple(args)}:")
            print_program(yes, table_ids, indent + "  ")
            if no:
                print(f"{indent}Else:")
                print_program(no, table_ids, indent + "  ")
        elif kind == "c":
            print(f"{indent}Call {op[1]}.")
        else:
            print(f"{indent}Exit the sweep.")


def held_out(task, code, space):
    counts = Counter()
    cases = cases_for(task, task.test)
    validate({task.name: cases}, space)
    for ex, case in zip(task.test, cases, strict=True):
        try:
            # An empty answer map lets us see the actual cells on final mismatch.
            board = run(task.name, TaskCase(case.sheet, {}), code, space).board
        except RunFailure as error:
            counts[str(error)] += 1
            trace = error.__traceback__
            while trace.tb_next is not None:
                trace = trace.tb_next
            locals_ = trace.tb_frame.f_locals
            if str(error) == "write requires one matching row":
                focus = locals_["focus"]
                _, ports, dest, table = locals_["op"]
                observed = locals_["observed"]
                projection = observed[:dest] + observed[dest + 1:]
                support = sum(row[:dest] + row[dest + 1:] == projection for row in table)
                details = (f"; focus={focus}, ports={ports}, destination={dest}, "
                           f"projection={projection!r}, matching rows={support}")
            else:
                details = ""
            print(f"  replay failure {task.name} {ex.inputs!r}: {error}; expected {ex.output!r}{details}")
            continue
        mismatch = {p: (glyph, board.get(p, BLANK)) for p, glyph in case.answer.items()
                    if board.get(p, BLANK) != glyph}
        if mismatch:
            counts["final answer rejected"] += 1
            print(f"  wrong answer {task.name} {ex.inputs!r}: expected {ex.output!r}; "
                  f"cells (expected, actual)={mismatch}")
        else:
            counts["correct"] += 1
    assert counts.total() == len(task.test)
    return counts


def audit_reuse(tasks, code, space):
    """Collect actual table bindings and guard reads of callable-produced scratch."""
    usage = defaultdict(lambda: defaultdict(set))
    routed = Counter()
    guards = 0
    for name, cases in tasks.items():
        for case in cases:
            execution = run(name, case, code, space)
            called_at = defaultdict(list)
            for call in execution.calls:
                for index in range(call.first_event, call.end_event):
                    called_at[index].append(call.name)
            focus = (0, 0)
            written = {}
            for index, event in enumerate(execution.events):
                position = event.position
                tag = position[0]

                def absolute(offset):
                    return focus[0] + offset[0], focus[1] + offset[1]

                if tag == "m":
                    focus = absolute(position[1])
                elif event.fact:
                    (_, ports, dest, table), _, chosen = position
                    called = called_at.get(index, ())
                    usage[name][table].add(dest)
                    for callee in called:
                        usage[callee][table].add(dest)
                    cell = absolute(ports[dest])
                    if chosen[dest] != BLANK and cell not in case.answer and called:
                        # Execution records inner calls before their enclosing calls.
                        written[cell] = called[0]
                elif tag == "g":
                    guards += 1
                    test = position[1]
                    offsets = test[1:] if test[0] == "e" else test[1:2] if test[0] != "f" else ()
                    for offset in offsets:
                        if (supplier := written.get(absolute(offset))) is not None:
                            routed[name, supplier, test] += 1
    print(f"  guard audit: {guards} executed guards; "
          f"reads of callable-written scratch (Rev 4 routing candidates)={dict(routed)}")
    return usage, routed


def report(tasks, training, space, result, elapsed, stack):
    solution = result.incumbent
    print(f"  solved={solution is not None} elapsed={elapsed:.3f}s "
          f"J={solution.J if solution else 'N/A'} exact={solution.exact if solution else 'N/A'} "
          f"exhausted={result.exhausted} bound={result.bound}")
    if stack:
        print(f"  near-deadline stack: {stack}")
    if solution is None:
        for task in tasks:
            print(f"  {task.name} verify=N/A tables=N/A held-out=N/A "
                  f"(0 replayed of {len(task.test)}; no program)")
        return False, {}, {}

    try:
        J = verify(training, solution.code, space, solution.ancestors)
    except (InvalidProgram, InvalidOrder, RunFailure) as error:
        print(f"  verify=False: {error}")
        return False, {}, {}
    assert J == solution.J
    print(f"  verify=True J={J} components={solution.components} "
          f"(description, ticks, area)={solution.physical}")
    tables = sorted({op[3] for body in solution.code.values() for op in instructions(body) if op[0] == "w"})
    table_ids = {table: f"R{i}" for i, table in enumerate(tables, 1)}
    for table, label in table_ids.items():
        print(f"  {label} {len(table)} rows: {', '.join(table)}")
    for name, body in solution.code.items():
        scopes = sorted({table_ids[op[3]] for op in instructions(body) if op[0] == "w"})
        kind = "root task" if name in training else "callable lesson"
        selected = name in solution.ancestors
        print(f"  {kind} {name!r} taught={selected} directly bound tables={scopes}")
        print_program(body, table_ids)
    data = analyze(training, solution.code, space)
    usage, routed = audit_reuse(training, solution.code, space)
    for a, b in combinations(solution.ancestors, 2):
        common = usage[a].keys() & usage[b].keys()
        if common:
            bindings = {table_ids[t]: (sorted(usage[a][t]), sorted(usage[b][t])) for t in sorted(common)}
            bidirectional = any(x != y for t in common for x in usage[a][t] for y in usage[b][t])
            print(f"  canonical sharing {a} / {b}: destination columns={bindings}; "
                  f"reused with different destination={bidirectional}")
    edges = []
    for name, above in solution.ancestors.items():
        warm = peak_load(data.loads[name], above, space.prices.rho)
        cold = peak_load(data.loads[name], (), space.prices.rho)
        print(f"  vertex {name!r}: cold={cold} taught={warm} ancestors={sorted(above)}")
        for parent in sorted(above.difference(*(solution.ancestors[u] for u in above))):
            kind = ("task" if parent in training else "lesson") + "-to-" + (
                "task" if name in training else "lesson")
            withdrawn = peak_load(data.loads[name], above - {parent}, space.prices.rho)
            common = sorted(table_ids[t] for t in usage[parent].keys() & usage[name].keys())
            edges.append((parent, name))
            print(f"  edge {parent} -> {name} ({kind}); peak without edge supplier={withdrawn}; "
                  f"canonical tables used by both={common}")
    print(f"  complete cover edges={edges}")
    scores = {}
    for task in tasks:
        counts = held_out(task, solution.code, space)
        scores[task.name] = counts
        print(f"  {task.name} held-out={counts['correct']}/{len(task.test)} "
              f"errors={dict((reason, count) for reason, count in sorted(counts.items()) if reason != 'correct')}")
    return True, scores, routed


def probe_guided(cases, space):
    """Bounded train-only probe of the first guided proposal, with no curriculum edits."""
    attempts = Counter()
    watched = {"observations", "local_fit", "dispatch", "stopping", "continuation_states", "hidden"}

    def record(frame, event, value):
        name = frame.f_code.co_name
        if name in watched and frame.f_globals.get("__name__") == propose.__module__:
            if event == "call":
                attempts[name, "entered"] += 1
            elif event == "return" and value is not None and value != []:
                attempts[name, "returned body or records"] += 1

    token = _budget.set(Budget(float("inf"), perf_counter() + 2))
    setprofile(record)
    try:
        candidate = next(propose(cases, space), None)
        outcome = "first body generated" if candidate is not None else "walk proposals exhausted"
    except Interrupted:
        candidate, outcome = None, "probe deadline before first body"
    finally:
        setprofile(None)
        _budget.reset(token)
    return outcome, candidate, dict(attempts)


def diagnose(training, evaluations):
    print("Stage 3 — failure and wall diagnosis")
    for label, task, result, stack, counts, routed in evaluations:
        if counts is not None and counts["correct"] == len(task.test) and result.exhausted and not routed:
            continue
        print(f"  {label} {task.name}: ", end="")
        if result.incumbent is None:
            print("bounded infeasibility certified" if result.exhausted else "no incumbent by the deadline",
                  end="; ")
        if counts is not None:
            errors = {reason: n for reason, n in counts.items() if reason != "correct"}
            print(f"replay failures={errors}", end="; ")
        if not result.exhausted:
            print(f"unexhausted at {stack or 'unsampled location'}", end="; ")
        print(f"guard-routing candidate observed={any(key[0] == task.name for key in routed)}")
        if label != "standalone" or result.incumbent is not None:
            continue
        cases = training[task.name]
        assert len({case.sheet for case in cases}) == len(cases), task.name
        deposits = max(sum(glyph != BLANK for glyph in case.answer.values()) for case in cases)
        print(f"    distinct prompts={len(cases)}, at least {deposits} deposits on the "
              f"longest answer; cold peak lower bound={1 + Fraction(25 * deposits, 8)}")
        outcome, candidate, attempts = probe_guided(cases, SPACE)
        print(f"    first guided proposal probe (2s, all training cases): {outcome}; {attempts}")
        if candidate is not None:
            try:
                evidence = analyze({task.name: cases}, {task.name: candidate}, SPACE)
            except (InvalidProgram, RunFailure) as error:
                print(f"    independent check rejects this first body: {error}")
            else:
                cold = peak_load(evidence.loads[task.name], (), SPACE.prices.rho)
                print(f"    first body replays training; cold peak={cold}, H={SPACE.prices.H}")

    print("  Guided fitting tiles the entire answer region with one translated walk; "
          "dispatch handles two masks; stopping handles one productive visit per prompt "
          "and greedily chooses guards; latent continuation fits one glyph track "
          "from observed prefixes. Local fits allow up to three source cells per write "
          "and reject conflicting projections or more than 256 rows. The stack and probe "
          "show reached limits; they do not certify which restriction must change.")
    print("  Distinct finite prompts are representable in I7 with sufficiently relaxed caps "
          "by testing their printed cells and depositing constant glyphs on each branch. "
          "These probes do not establish expressibility within the actual shared caps.")


def main():
    tasks = grade4_tasks()
    assert len(tasks) == len({task.name for task in tasks}) == 22
    training = {task.name: cases_for(task, task.train) for task in tasks}
    validate(training, SPACE)
    # Held-out conversion is checked only in the reporting/replay phase below.
    print(f"Shared space {SPACE}", flush=True)
    print("exact refers to teaching order for fixed code; exhausted refers to global search.")
    print("Stage 1 — standalone, 20 seconds per complete training split", flush=True)
    eligible = []
    evaluations = []
    for task in tasks:
        cases = {task.name: training[task.name]}
        print(f"{task.name}: train={len(task.train)} test={len(task.test)}", flush=True)
        result, elapsed, stack = timed_solve(cases, SPACE, 20)
        verified, scores, routed = report((task,), cases, SPACE, result, elapsed, stack)
        if verified:
            eligible.append(task)
        else:
            validate({task.name: cases_for(task, task.test)}, SPACE)
        evaluations.append(("standalone", task, result, stack, scores.get(task.name), routed))
    print("Stage 2 — joint curriculum, one 75-second solve per ceiling", flush=True)
    joint = {task.name: training[task.name] for task in eligible}
    if not joint:
        print("  No verified standalone roots. I7 requires at least one request.")
    else:
        deposits = max(sum(glyph != BLANK for glyph in case.answer.values())
                       for cases in joint.values() for case in cases)
        # A cold execution must write every nonblank answer cell, at >=25 eighths each.
        cold_floor = 1 + Fraction(25 * deposits, 8)
        # Keep one four-port write feasible even if all roots have one-cell answers.
        tight = min(SPACE.prices.H - 1, max(Fraction(9, 2), cold_floor - Fraction(1, 8)))
        print(f"  largest cold deposit lower bound={cold_floor}; "
              f"tight ceiling forces transfer by this bound={tight < cold_floor}")
        for label, space in (("moderate", SPACE), ("tight", replace(SPACE, prices=replace(SPACE.prices, H=tight)))):
            print(f"  {label}: H={space.prices.H} roots={tuple(joint)}", flush=True)
            result, elapsed, stack = timed_solve(joint, space, 75)
            _, scores, routed = report(eligible, joint, space, result, elapsed, stack)
            evaluations.extend((label, task, result, stack, scores.get(task.name), routed)
                               for task in eligible)
    diagnose(training, evaluations)


if __name__ == "__main__":
    main()
