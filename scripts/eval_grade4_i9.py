"""Evaluate the frozen Grade 4 suite on I9/I10, using full training sets."""

from collections import Counter
from pathlib import Path
from sys import setprofile, settrace
from time import perf_counter

from benchmarks.grade4_tasks import grade4_tasks
from mastery_dag.i9 import (
    BLANK, BudgetExceeded, Invalid, Prices, Problem, Question, run, solve, verify,
)
from mastery_dag.i9 import synthesize
from mastery_dag.i9.paper import body_length, square
from mastery_dag.i9.verify import closure, evidence, load
from scripts.eval_grade4_i7 import BLANK as I7_BLANK
from scripts.eval_grade4_i7 import encode_answer, layout

GLYPHS = tuple("0123456789.<>+-*/()=TF")
WINDOW = square(2)


def glyph(value):
    return BLANK if value == I7_BLANK else "." if value == "," else value


def question(name, example):
    sheet, _ = layout(name, example.inputs)
    ink = {(x, y): glyph(value) for y, row in enumerate(sheet)
           for x, value in enumerate(row) if value != I7_BLANK}
    answer = {(x, y): glyph(value)
              for (y, x), value in encode_answer(name, example.inputs, example.output).items()}
    assert ink.keys().isdisjoint(answer)
    return Question(ink, len(sheet[0]), len(sheet), answer)


def problem(requests, prices):
    return Problem(requests, glyphs=GLYPHS, window=WINDOW, prices=prices,
                   max_arity=4, max_rows=256, max_length=4096, max_ticks=16384,
                   max_footprint=1024, max_ink=1024)


def statements(body):
    for op in body:
        yield op
        if op[0] == "A":
            yield from statements(op[2])
        elif op[0] in ("I", "W"):
            for child in op[-2:]:
                yield from statements(child)


def print_program(body, tables, indent="    "):
    if not body:
        print(f"{indent}(empty)")
    for op in body:
        match op:
            case ("C", source, target):
                print(f"{indent}Copy {source} to {target}")
            case ("P", value, target):
                print(f"{indent}Write {value!r} at {target}")
            case ("R", table, ports, destination):
                print(f"{indent}Use {tables[table]} at {ports}, write column {destination}")
            case ("K", name):
                print(f"{indent}Call {name}")
            case ("A", direction, child):
                print(f"{indent}At offset {direction}")
                print_program(child, tables, indent + "  ")
            case ("I", guard, yes, no):
                print(f"{indent}If {guard_text(guard)}")
                print_program(yes, tables, indent + "  ")
                if no:
                    print(f"{indent}Else")
                    print_program(no, tables, indent + "  ")
            case ("W", direction, guard, steps, final):
                print(f"{indent}Walk {direction}, perform steps then stop when {guard_text(guard)}")
                print_program(steps, tables, indent + "  ")
                if final:
                    print(f"{indent}At stop")
                    print_program(final, tables, indent + "  ")


def guard_text(guard):
    kind, polarity, cell, *other = guard
    tests = {"B": "is blank", "F": "is inside the frame",
             "E": "equals cell", "L": "equals glyph"}
    return f"{cell} {tests[kind]}{' ' + repr(other[0]) if other else ''} is {bool(polarity)}"


def runtime_failure(error):
    """Read the exact failing check and relation key from the unmodified runner."""
    trace = error.__traceback__
    while trace.tb_next and trace.tb_next.tb_frame.f_code.co_name != "require":
        trace = trace.tb_next
    frame = trace.tb_frame
    name = frame.f_code.co_name
    location = f"{Path(frame.f_code.co_filename).name}:{trace.tb_lineno}"
    local = frame.f_locals
    if name == "execute" and {"key", "row", "values", "table"} <= local.keys():
        if trace.tb_lineno == 133:  # Frozen verify.py relation precondition.
            output = local["output"]
            key = local["key"]
            matches = sum(row[:output] + row[output + 1:] == key for row in local["table"])
            focus = local["focus"]
            offset = local["offsets"][output]
            target = (focus[0] + offset[0], focus[1] + offset[1])
            detail = (f"key={key!r}, matches={matches}, target={target}, "
                      f"target ink={local['values'][output]!r}, ports={local['offsets']}")
            if local["values"][output] is not BLANK:
                return "runtime cap/write", "occupied relation destination", detail
            if matches == 0:
                return "missing row", "unseen relation key", detail
            return "runtime cap/write", "ambiguous relation key", detail
    checks = {"pay": "tick cap", "touch": "footprint cap", "run": "initial paper cap"}
    if name == "execute":
        checks[name] = {139: "occupied copy/literal destination", 147: "ink cap"}.get(
            trace.tb_lineno, "write precondition")
    return "runtime cap/write", checks.get(name, str(error) or "runtime check"), location


def replay(task, spec, definitions):
    counts, causes, examples = Counter(), Counter(), []
    for example in task.test:
        case = question(task.name, example)
        try:
            paper = run(spec, definitions, task.name, case, judge=False).paper
        except Invalid as error:
            category, cause, detail = runtime_failure(error)
        else:
            mismatch = {cell: (expected, paper.get(cell, BLANK))
                        for cell, expected in case.answer.items()
                        if paper.get(cell, BLANK) != expected}
            if not mismatch:
                counts["correct"] += 1
                continue
            category, cause, detail = ("wrong answer", "answer cell mismatch",
                                       f"cells (expected, actual)={mismatch!r}")
        counts[category] += 1
        causes[cause] += 1
        if len(examples) < 5:
            examples.append(f"{example.inputs!r} expected {example.output!r}: {cause}; {detail}")
    assert counts.total() == len(task.test)
    breakdown = {name: counts[name] for name in ("wrong answer", "missing row", "runtime cap/write")}
    print(f"  {task.name} held-out={counts['correct']}/{len(task.test)} "
          f"breakdown={breakdown} causes={dict(causes)}", flush=True)
    for example in examples:
        print(f"    {example}", flush=True)
    return counts["correct"] == len(task.test)


def search(label, spec, seconds, residual_seconds):
    print(f"{label} train={ {name: len(cases) for name, cases in spec.requests.items()} } "
          f"c={spec.prices.c} H={spec.prices.H} gamma={spec.prices.gamma} "
          f"seconds={seconds} residual_seconds={residual_seconds}", flush=True)
    result = solve(spec, seconds=seconds, residual_seconds=residual_seconds)
    inc = result.incumbent
    print(f"  solved={inc is not None} elapsed={result.elapsed:.3f}s "
          f"exhausted={result.exhausted} evaluated={result.evaluated} lower_bound={result.lower_bound}",
          flush=True)
    if inc is None:
        print("  verify=N/A J=N/A L=N/A ticks=N/A footprint=N/A breadth=N/A program=N/A tables=N/A",
              flush=True)
        return None
    try:
        checked = verify(spec, inc.definitions, inc.vertices, inc.covers)
    except Invalid as error:
        print(f"  verify=False ({error!r})", flush=True)
        return None
    assert checked == inc.verification and checked[0] == inc.objective
    objective, (length, ticks, footprint), breadth, _ = checked
    print(f"  verify=True J={objective} L={length} total training ticks={ticks} "
          f"peak footprint={footprint} breadth={breadth}")
    tables = {}
    for body in inc.definitions.values():
        for op in statements(body):
            if op[0] == "R":
                tables.setdefault(op[1], f"R{len(tables) + 1}")
    print(f"  tables={len(tables)} total rows={sum(map(len, tables))}")
    for table, name in tables.items():
        print(f"    {name}: {len(table)} rows, {len(table[0])} columns")
    for name, body in inc.definitions.items():
        print(f"  {name} (instruction length {body_length(body)})")
        print_program(body, tables)
    return inc


def report_order(spec, inc):
    """Read the engine's demonstrated suppliers without changing its checks."""
    observed = {}

    def capture(frame, event, _):
        if frame.f_code is evidence.__code__ and event == "return":
            local = frame.f_locals
            observed.update({name: local[name] for name in ("exercises", "facts", "patterns")})

    setprofile(capture)
    try:
        _, _, work = evidence(spec, inc.definitions)
    finally:
        setprofile(None)

    def supplied(source, target):
        shared_tables, shared_patterns = set(), set()
        for _, positions in observed["exercises"][target]:
            word = tuple(token for token, _, _, _ in positions)
            for left, (_, _, fact, site) in enumerate(positions):
                if site is None:
                    continue
                if fact is not None and source in observed["facts"].get(fact, ()):
                    shared_tables.add(fact[0])
                for pattern, suppliers in observed["patterns"].items():
                    right = left + len(pattern)
                    if (source in suppliers and word[left:right] == pattern
                            and all(pos[3] is not None for pos in positions[left:right])):
                        shared_patterns.add(pattern)
        return shared_tables, shared_patterns

    tables = {}
    for body in inc.definitions.values():
        for op in statements(body):
            if op[0] == "R":
                tables.setdefault(op[1], f"R{len(tables) + 1}")
    rho = spec.prices.rho
    prior = closure(inc.vertices, inc.covers)
    taught = inc.verification[-1]
    cold = {name: load(work[name], set(), rho) for name in inc.vertices}
    for name in sorted(inc.vertices):
        print(f"  vertex {name}: cold={cold[name]} taught={taught[name]} ancestors={sorted(prior[name])}")
    print(f"  cover edges={len(inc.covers)}")
    for source, target in sorted(inc.covers):
        withdrawal = load(work[target], prior[target] - {source}, rho)
        assert withdrawal > taught[target]
        relations, patterns = supplied(source, target)
        print(f"  edge {source} -> {target}: withdrawal={withdrawal} "
              f"shared tables={sorted(tables[table] for table in relations)} "
              f"shared procedural patterns={len(patterns)}")
        for pattern in sorted(patterns, key=repr):
            tokens = tuple((token[0], tables[token[1]], *token[2:]) if token[0] == "R" else token
                           for token in pattern)
            print(f"    {tokens!r}")
    return max(cold.values()), max(taught.values())


# Line sites in the frozen synthesize.py. Counts are observations from the
# original guided search, including branches that never become candidates.
REJECTIONS = {
    "aligned": {472: "answer row missing or noncontiguous", 474: "varying first answer column",
                478: "span misses east frame edge", 483: "offset outside window",
                492: "local fit failed", 500: "stop offset outside window", 505: "unreachable shift"},
    "rays": {540: "requires contiguous ink on row zero and no blank answer glyphs",
             602: "answer fails repeated stencil geometry", 608: "fewer than two sweeps",
             614: "stop probe outside window or stops too soon", 621: "prefix execution failed",
             636: "solve_labels returned empty"},
    "sequential": {433: "fewer than two free state offsets", 450: "no endpoint answer on target row",
                   451: "endpoint geometry passed"},
    "terminal": {319: "terminal entered", 331: "no unique all-neutral seed output",
                 341: "base keys conflict or lack coverage",
                 345: "base classifier fit failed", 358: "solve_labels returned empty",
                 363: "transition fitted"},
    "full_track": {368: "state count tried", 381: "solve_labels returned empty",
                   385: "empty or non-functional blank-state base",
                   407: "base keys missing after copy/inverse completion", 416: "all three fits passed"},
    "fit": {133: "empty samples or non-functional full local key", 204: "no capped projection or split"},
    "guided": {671: "candidate failed validation or training replay", 673: "candidate passed training"},
}


def diagnose(name, spec, seconds=20):
    items = spec.requests[name]
    print(f"  {name}: all {len(items)} training cases; "
          f"answer rows={dict(Counter(tuple(sorted({y for _, y in q.answer})) for q in items))}; "
          f"answer sizes minus frame width={dict(Counter(len(q.answer) - q.width for q in items))}",
          flush=True)
    visits, details = Counter(), set()
    deadline = perf_counter() + seconds

    def poll():
        if perf_counter() >= deadline:
            raise BudgetExceeded

    def trace(frame, event, arg):
        stage = frame.f_code.co_name
        if event == "call":
            if frame.f_globals.get("__name__") == synthesize.__name__ and stage in REJECTIONS:
                return trace
            return None
        line = frame.f_lineno
        if event == "line" and line in REJECTIONS[stage]:
            visits[stage, line] += 1
            local = frame.f_locals
            if stage == "fit" and line == 133:
                seen = {}
                for key, value in local["rows"]:
                    if key in seen and seen[key] != value:
                        if len(details) < 5:
                            caller = frame.f_back
                            details.add(f"{caller.f_code.co_name}:{caller.f_lineno} "
                                        f"conflict ports={local['ports']!r} key={key!r} "
                                        f"outputs={seen[key]!r}/{value!r}")
                        break
                    seen[key] = value
            if stage == "sequential" and line == 451:
                y = local["target"][1]
                holes = sum(any((x, y) not in q.answer for x in range(q.width)) for q in items)
                details.add(f"sequential row {y}: terminal size gate fails for "
                            f"{sum(len(q.answer) != 1 for q in items)} cases; full_track size "
                            f"gate (len(answer) != width) fails for "
                            f"{sum(len(q.answer) != q.width for q in items)}; "
                            f"{holes} cases have a hole on that row")
            if stage == "terminal" and line == 341:
                outputs = local["outputs"]
                if outputs is None:
                    details.add("terminal base: conflicting outputs for the same feature")
                else:
                    missing = set(local["feature"].values()) - outputs.keys()
                    details.add(f"terminal base: {len(missing)} unseeded feature values")
            if stage == "rays" and line == 540:
                details.add(f"rays gate: "
                            f"noncontiguous or multi-row ink={sum(q.ink.keys() != {(i, 0) for i in range(len(q.ink))} for q in items)}, "
                            f"blank answer cells present={sum(BLANK in q.answer.values() for q in items)}")
        if event == "exception" and stage == "guided" and isinstance(arg[1], Invalid):
            source = arg[2]
            while source.tb_next and source.tb_next.tb_frame.f_code.co_name != "require":
                source = source.tb_next
            details.add(f"guided rejection at {Path(source.tb_frame.f_code.co_filename).name}:"
                        f"{source.tb_lineno} {str(arg[1])}")
        return trace

    stream = synthesize.guided(spec, poll)
    candidate = None
    settrace(trace)
    try:
        candidate = next(stream, None)
        outcome = "guided search returned a training-fitting library" if candidate else "guided yielded no library"
    except BudgetExceeded as error:
        stack = []
        tb = error.__traceback__
        while tb:
            if tb.tb_frame.f_globals.get("__name__") == synthesize.__name__:
                stack.append(f"{tb.tb_frame.f_code.co_name}:{tb.tb_lineno}")
            tb = tb.tb_next
        outcome = f"{seconds}s diagnostic deadline at {' -> '.join(stack)}"
    finally:
        settrace(None)
        stream.close()
    print(f"    {outcome}")
    for (stage, line), count in sorted(visits.items()):
        print(f"    {stage}:{line} {REJECTIONS[stage][line]} ({count})")
    for detail in sorted(details):
        print(f"    {detail}")
    if candidate:
        for body in candidate.values():
            for op in statements(body):
                if op[0] == "R":
                    _, table, ports, output = op
                    keys = {row[:output] + row[output + 1:] for row in table}
                    blank_keys = sorted((key for key in keys if BLANK in key), key=repr)
                    print(f"    guided relation ports={ports}, output={output}: "
                          f"{len(keys)} training keys, {len(blank_keys)} include blank: {blank_keys[:12]!r}")
        print("    Guided replay above uses training. Held-out replay above uses the selected incumbent.")
    print(flush=True)


def main():
    tasks = grade4_tasks()
    assert len(tasks) == 22 and len({task.name for task in tasks}) == 22
    training = {task.name: tuple(question(task.name, example) for example in task.train)
                for task in tasks}
    comfortable = Prices(c=500, H=500, gamma=1)
    active = Prices(c=10, H=500, gamma=100)
    print(f"Frozen engine 4207870 and suite 1cb0c40; all 22 tasks; glyphs={GLYPHS}; "
          f"offsets={len(WINDOW)}; caps=(arity 4, rows 256, description 4096, ticks 16384, "
          "area 1024, ink 1024)", flush=True)
    print("Stage 1 — standalone synthesis", flush=True)
    standalone = {}
    for task in tasks:
        spec = problem({task.name: training[task.name]}, comfortable)
        standalone[task.name] = spec, search(task.name, spec, 20, 1)
    eligible = {name: training[name] for name, (_, inc) in standalone.items() if inc is not None}
    print(f"Stage 2 — joint curriculum across {len(eligible)} verified standalone tasks", flush=True)
    if len(eligible) == 1:
        print("  One eligible task: these runs cannot measure cross-task transfer.", flush=True)
    joint = []
    if eligible:
        for label, prices in (("comfortable", comfortable), ("active hinge", active)):
            spec = problem(eligible, prices)
            inc = search(label, spec, 90, 2)
            joint.append((label, spec, inc))
            if inc is not None:
                _, taught = report_order(spec, inc)
                if label == "active hinge" and taught < prices.H:
                    # Bind the shared hard cap to the observed maximum taught peak.
                    tight = problem(eligible, Prices(c=prices.c, H=taught, gamma=prices.gamma))
                    tight_inc = search("tight H", tight, 90, 2)
                    joint.append(("tight H", tight, tight_inc))
                    if tight_inc is not None:
                        report_order(tight, tight_inc)
                elif label == "active hinge":
                    print("  Active incumbent already reaches H=500.", flush=True)
            elif label == "active hinge":
                print("  Tight H unavailable: active regime returned no verified peak.", flush=True)
    else:
        print("  Joint regimes unavailable: no independently verified standalone tasks.", flush=True)

    print("Stages 1 and 2 — full held-out replay after all synthesis", flush=True)
    needs_diagnosis = set()
    for label, evaluations in [("standalone", standalone)] + [
        (label, {name: (spec, inc) for name in eligible}) for label, spec, inc in joint
    ]:
        print(f"  {label}", flush=True)
        for task in tasks:
            if task.name not in evaluations:
                continue
            spec, inc = evaluations[task.name]
            if inc is None:
                print(f"  {task.name} held-out=N/A (0 of {len(task.test)} replayed; no verified program)",
                      flush=True)
                needs_diagnosis.add(task.name)
            elif not replay(task, spec, inc.definitions):
                needs_diagnosis.add(task.name)

    print("Stage 3 — train-only guided diagnostics (separate bounded replays)", flush=True)
    for task in tasks:
        if task.name in needs_diagnosis:
            diagnose(task.name, standalone[task.name][0])
    print(f"Complete. Verified standalone={len(eligible)}/{len(tasks)}; "
          f"tasks needing diagnostics={len(needs_diagnosis)}.", flush=True)


if __name__ == "__main__":
    main()
