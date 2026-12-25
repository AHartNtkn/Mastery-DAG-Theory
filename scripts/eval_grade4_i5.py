"""Grade 4 arithmetic board evaluation for frozen I5 (a272b10).

Task families follow E3 Units 2–5. The benchmark supplies only example boards,
answer cells and a top-corner entry convention. All splits precede synthesis.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from itertools import product
from random import Random
from signal import ITIMER_REAL, SIGALRM, setitimer, signal
from time import perf_counter

from mastery_dag.i5 import (
    Board, Caps, Exit, Guard, Prices, SearchSpace, Step, Sweep, TaskCase,
    TaskSpec, Write, joint_execution, peak_load, run, synthesize, verify,
)


CAPS = Caps(window=(0, 3, -2, 2), k=4, alphabet=frozenset("0123456789<=>"))
SPACE = SearchSpace(
    max_writes=5, max_steps=2, max_sweeps=2, max_guards=3, max_nesting=2,
    allow_exits=True, write_arities=(1, 2, 3, 4), practice_lengths=(1, 2),
    shortest_walks=True, time_budget=20,
)
DIAGNOSTIC = Prices(H=30, gamma=1, c=4)
REGIMES = (
    ("moderate", Prices(H=7, gamma=2, c=4)),
    ("tight", Prices(H=5, gamma=8, c=4)),
)
DIGITS = range(10)
PAIRS = tuple(product(DIGITS, repeat=2))


@dataclass(frozen=True)
class Topic:
    train: TaskSpec
    held: dict[str, tuple[TaskCase, ...]]


def sheet(rows, answer_row, answer, width=None, *, left=False):
    width = width if width is not None else max(len(str(v)) for v in rows if v is not None)
    align = str.ljust if left else str.rjust

    def marks(value):
        return align("" if value is None else str(value), width, ".")

    board = Board.from_strings(*(marks(value) for value in rows))
    expected = tuple(None if ch == "." else ch for ch in marks(answer))
    return TaskCase(board, tuple((answer_row, col) for col in range(width)), expected)


def add(a, b):
    return sheet((a, b, None), 2, a + b)


def add_full(a, b):
    return sheet((a, b, None), 2, a + b, 2)


def subtract(a, b):
    """Missing addend, with the total and the other addend in their sum-sheet rows."""
    return sheet((None, b, a), 0, a - b)


def carry(a, b):
    return sheet((a, b, None, None), 3, a + b, max(len(str(a)), len(str(b))) + 1)


def borrow(a, b):
    return sheet((a, b, None, None), 3, a - b)


def compare(a, b):
    return sheet((a, b, None), 2, ("<" if a < b else ">" if a > b else "="), left=True)


def shift(a, factor):
    return sheet((a, factor, None), 2, a * factor, len(str(a)) + len(str(factor)) - 1)


def rounding(a):
    return sheet((a, None), 1, 10 * ((a + 5) // 10), len(str(a)) + 1)


def multiply(a, b):
    return sheet((a, b, None), 2, a * b, 2)


def divide(a, b):
    return sheet((None, b, a * b), 0, a, 2)


def multiply_wide(a, b):
    return sheet((a, b, None), 2, a * b, len(str(a)) + 1)


def split(values, held_count, seed):
    values = list(values)
    Random(seed).shuffle(values)
    return values[held_count:], values[:held_count]


def wide_pairs(mode, width):
    """48 fixed probes per width, including boundaries and shared leading digits."""
    rng = Random(4100 + width)
    base = 10 ** (width - 1)
    maximum = 10 * base - 1
    boundaries = {
        "add": [(base, base), (base + 1, 2 * base + 8), (5 * base - 1, base)],
        "subtract": [(maximum, maximum), (maximum, base), (base + 1, base)],
        "carry": [(maximum, 1), (maximum, maximum), (base, base), (5 * base, 5 * base)],
        "borrow": [(base, 1), (base, base - 1), (maximum, maximum), (2 * base, base + 1)],
        "equal": [(base, base), (base, base + 1), (base + 1, base), (maximum, maximum)],
        "unequal": [(base, base - 1), (base - 1, base), (base, 0), (0, base)],
    }
    pairs = dict.fromkeys(boundaries[mode])
    while len(pairs) < 48:
        a, b = (rng.randrange(base, 10 * base) for _ in range(2))
        if mode == "add":
            if a >= 9 * base:
                continue
            b = int("".join(str(rng.randrange(int(j == 0), 10 - int(digit)))
                            for j, digit in enumerate(str(a))))
        elif mode == "subtract":
            b = int("".join(str(rng.randint(int(j == 0), int(digit)))
                            for j, digit in enumerate(str(a))))
        elif mode in ("borrow", "carry"):
            if len(pairs) % 3 == 0:
                b = rng.randrange(0, base)
            if mode == "borrow":
                a, b = max(a, b), min(a, b)
        elif mode == "equal":
            if len(pairs) % 3 == 0:
                b = a
            elif len(pairs) % 3 == 1:
                b = a // 10 * 10 + rng.randrange(10)
        else:
            b = rng.randrange(0, base)
            if len(pairs) % 2 == 0:
                a, b = b, a
        pairs[a, b] = None
    return pairs


def mixed_columns(mode, width):
    rng = Random(4200 + width)
    base = 10 ** (width - 1)
    cases = {}
    while len(cases) < 24:
        a = rng.randrange(base, 10 * base)
        length = rng.randrange(1, width)
        tail = str(a)[-length:]
        limits = [(9 - int(digit) if mode == "add" else int(digit)) for digit in tail]
        b = int("".join(str(rng.randint(0, limit)) for limit in limits))
        if len(str(b)) != length:
            continue
        cases[(b, a) if mode == "add" and len(cases) % 2 else (a, b)] = None
    return cases


def transition_pairs(cases, subtracting, *, implicit_zero=False):
    """Count decimal transitions, optionally interpreting absent places as zero."""
    triples = set()
    for a, b in cases:
        state = 0
        left, right = str(a), str(b)
        if implicit_zero:
            width = max(len(left), len(right)) + (not subtracting)
            left, right = left.zfill(width), right.zfill(width)
        for x, y in zip(reversed(left), reversed(right)):
            x, y = int(x), int(y)
            triples.add((x, y, state))
            state = int(x - y - state < 0 if subtracting else x + y + state >= 10)
    return triples


def topics():
    data = []

    def register(name, builder, training, held, *, corner="NE"):
        train = tuple(builder(*args) for args in dict.fromkeys(training))
        samples = {label: tuple(builder(*args) for args in rows) for label, rows in held.items()}
        boards = {case.board for case in train}
        test_boards = [case.board for cases in samples.values() for case in cases]
        assert len(boards) == len(train) and len(test_boards) == len(set(test_boards))
        assert boards.isdisjoint(test_boards)
        assert all(case.board.rows[r][c] is None for case in train for r, c in case.answer_region)
        data.append(Topic(TaskSpec(name, name, corner, train), samples))

    no_carry = [(a, b) for a, b in PAIRS if a + b < 10]
    no_borrow = [(a, b) for a, b in PAIRS if a >= b]
    for seed, (name, builder, values, count) in enumerate((
        ("add-digit-no-carry", add, no_carry, 12),
        ("add-digit-full", add_full, PAIRS, 20),
        ("subtract-digit", subtract, no_borrow, 12),
        ("compare-digit", compare, PAIRS, 20),
        ("multiply-digit", multiply, PAIRS, 20),
        ("divide-exact", divide, tuple(product(DIGITS, range(1, 10))), 18),
    ), 400):
        train, test = split(values, count, seed)
        register(name, builder, train, {"unseen inputs": test})

    def wider(mode):
        return {f"width {width}": wide_pairs(mode, width) for width in (3, 4, 5)}

    two_columns = [(a, b) for a, b in product(range(10, 100), repeat=2)]
    add2 = [(a, b) for a, b in two_columns if a // 10 + b // 10 < 10 and a % 10 + b % 10 < 10]
    sub2 = [(a, b) for a, b in two_columns if a // 10 >= b // 10 and a % 10 >= b % 10]
    for seed, (name, builder, one, two, mode) in enumerate((
        ("add-multi-no-carry", add, no_carry, add2, "add"),
        ("subtract-multi-no-borrow", subtract, no_borrow, sub2, "subtract"),
    ), 430):
        train, test = split(two, 48, seed)
        mixed = {f"width {width} mixed": mixed_columns(mode, width) for width in (3, 4, 5)}
        register(name, builder, [*one, *train[:96]], {"width 2 new": test, **wider(mode), **mixed})

    # Units cover every pair. The tens witnesses include omitted places, which
    # remain blank on the board and count as zero only in this coverage audit.
    carry_train = [*PAIRS, *((10*x + a, 10*y + b)
                            for x, y in PAIRS
                            for a, b in ((0, 0), (9, 1))),
                   (99, 1), (1, 99), (10, 9), (9, 10)]
    borrow_train = [*no_borrow, *((20+x, 10+y) for x, y in PAIRS),
                    *((10*x + a, 10*y + b) for x, y in product(range(1, 10), repeat=2)
                      for a, b in ((0, 0), (0, 1)) if 10*x + a >= 10*y + b),
                    *((10*x, 1) for x in range(1, 10)), (99, 9)]
    for mode, builder, train, inked_count, implicit_count in (
        ("carry", carry, carry_train, 181, 200), ("borrow", borrow, borrow_train, 136, 145),
    ):
        held_pool = sorted(set((a, b) for a, b in two_columns if mode == "carry" or a >= b)
                           - set(train))
        _, unseen = split(held_pool, 48, 440)
        transitions = transition_pairs(train, mode == "borrow")
        implicit = transition_pairs(train, mode == "borrow", implicit_zero=True)
        assert len(transitions) == inked_count and len(implicit) == implicit_count
        print(f"Coverage {mode}: inked (digit, digit, incoming)={len(transitions)}; "
              f"by incoming state={dict(sorted(Counter(t[2] for t in transitions).items()))}; "
              f"including absent places as zero={len(implicit)}")
        register(f"{'add' if mode == 'carry' else 'subtract'}-multi-{mode}", builder, train,
                 {"width 2 new": unseen, **wider(mode)})

    # Hold out two-digit relations while keeping every one-digit lookup pair visible.
    train, test = split(two_columns, 48, 441)
    same_prefix = [(a, b) for a, b in train if a // 10 == b // 10]
    comparison_train = tuple(dict.fromkeys([*same_prefix[:90], *train[:120]]))
    register("compare-multi-equal-width", compare, [*PAIRS, *comparison_train],
             {"width 2 new": test, **wider("equal")}, corner="NW")

    unequal = [(a, b) for a, b in product(range(100), repeat=2) if (a < 10) != (b < 10)]
    train, test = split(unequal, 48, 442)
    register("compare-multi-unequal-width", compare,
             [(7, 12), (12, 7), (9, 10), (10, 9), *train[:176]],
             {"width 2 new": [pair for pair in test if pair not in {(7, 12), (12, 7), (9, 10), (10, 9)}],
              **wider("unequal")}, corner="NW")

    factors = (10, 100)
    train, test = split(tuple(product(range(10, 100), factors)), 32, 443)
    shifts = {"width 2 new": test}
    for width in (3, 4, 5):
        base = 10 ** (width - 1)
        rng = Random(4430 + width)
        numbers = (base, base + 9, 10 * base - 1, *rng.sample(range(base + 10, 10 * base - 1), 21))
        shifts[f"width {width}"] = product(numbers, factors)
    register("multiply-by-10-or-100", shift, [*product(DIGITS, factors), *train], shifts)

    train, test = [], []
    for group, candidates in enumerate((range(10, 95, 10), range(15, 95, 10), range(95, 100))):
        # Below half, half or above, and rollover into the hundreds.
        if group < 2:
            candidates = [a + offset for a in candidates for offset in range(5)]
        keep, leave = split([(a,) for a in candidates], 2 if group == 2 else 9, 444 + group)
        train.extend(keep)
        test.extend(leave)
    register("round-two-digits-to-ten", rounding, train, {"unseen inputs": test})

    train, test = split((pair for pair in product(range(10, 100), DIGITS) if pair != (23, 4)),
                        79, 447)
    test.insert(0, (23, 4))
    held_products = {"width 2 new": test}
    for width in (3, 4, 5):
        base = 10 ** (width - 1)
        rng = Random(4470 + width)
        held_products[f"width {width} extension"] = [
            (a, rng.randrange(10)) for a in (base, 10 * base - 1, *rng.sample(range(base+1, 10*base-1), 46))
        ]
    register("multiply-two-by-one", multiply_wide, train[:180], held_products)
    return tuple(data)


def writes(block):
    for op in block:
        if isinstance(op, Write):
            yield op
        elif isinstance(op, Sweep):
            yield from writes(op.body)
        elif isinstance(op, Guard):
            yield from writes(op.then_block)
            yield from writes(op.else_block)


def schedule_text(block, names, indent="  "):
    for op in block:
        if isinstance(op, Write):
            print(f"{indent}write {names[op.relation]} at ordered offsets {op.ports}")
        elif isinstance(op, Sweep):
            end = "board edge" if op.check_frame else "exit"
            print(f"{indent}sweep {op.direction} until {end}")
            schedule_text(op.body, names, indent + "  ")
        elif isinstance(op, Guard):
            print(f"{indent}if {op.test}")
            schedule_text(op.then_block, names, indent + "  ")
            if op.else_block:
                print(f"{indent}else")
                schedule_text(op.else_block, names, indent + "  ")
        elif isinstance(op, Step):
            print(f"{indent}step {op.direction}")
        elif isinstance(op, Exit):
            print(f"{indent}exit sweep")


def show_board(board):
    return "/".join("".join(cell or "." for cell in row) for row in board.rows)


def check_held(topic, block, train_boards):
    correct = total = 0
    reasons = Counter()
    novelty = Counter()
    for label, cases in topic.held.items():
        counts = Counter()
        example = {}
        for case in cases:
            scope = "seen in other training" if case.board in train_boards else "globally new"
            novelty[scope, "total"] += 1
            if block is None:
                counts["no schedule"] += 1
                continue
            trace = run(block, case.board, topic.train.start_corner, CAPS)
            if trace.error == "retrieval needs exactly one support":
                supports = trace.events[-1].support
                outcome = f"retrieval with {supports} matching rows"
            else:
                outcome = trace.error or ("correct" if case.accepts(trace.board) else "wrong answer")
            counts[outcome] += 1
            novelty[scope, "correct"] += outcome == "correct"
            if outcome != "correct":
                actual = "".join(trace.board.rows[r][c] or "." for r, c in case.answer_region)
                expected = "".join(cell or "." for cell in case.expected)
                example.setdefault(outcome, f"{show_board(case.board)} expected={expected} got={actual}")
        print(f"  held {label}: {counts['correct']}/{len(cases)} {dict(counts)}")
        for outcome, witness in example.items():
            print(f"    {outcome}: {witness}")
        correct += counts.pop("correct", 0)
        total += len(cases)
        reasons.update(counts)
    print(f"  held total: {correct}/{total}")
    for scope in ("globally new", "seen in other training"):
        if novelty[scope, "total"]:
            print(f"  held {scope}: {novelty[scope, 'correct']}/{novelty[scope, 'total']}")
    return correct, total, reasons


def show_dag(tasks, solution, prices, space, names):
    execution = joint_execution(tasks, solution.schedules, CAPS, space.practice_lengths)
    vertices = {**execution.tasks, **execution.practices}
    practices = sorted(solution.practices, key=lambda key: (
        key[0], names[key[1]] if key[0] == "action" else str(key[1]),
        key[2] if key[0] == "action" else 0,
    ))
    labels = {key: key for key in execution.tasks}
    for i, key in enumerate(practices, 1):
        labels[key] = f"P{i}"
        vertex = vertices[key]
        facts = sorted((names[rel], "".join(row)) for rel, row in vertex.facts)
        if key[0] == "action":
            _, rel, hole = key
            summary = f"rehearse filling slot {hole + 1} of {names[rel]} by lookup"
        else:
            summary = f"rehearse this sequence of board actions {key[1]}"
        print(f"  vertex P{i} ({key[0]}): {summary}; exact facts={facts}")
    print(f"  selected practices: {len(practices)}; eligible practices: {len(execution.practices)}")

    incoming = {key: set() for key in labels}
    for source, target in solution.edges:
        incoming[target].add(source)

    def ancestors(key):
        return incoming[key] | set().union(*(ancestors(parent) for parent in incoming[key]))

    print(f"  edges: {len(solution.edges)}")
    for target in sorted(labels, key=labels.get):
        earlier = ancestors(target)
        vertex = vertices[target]
        prepared = peak_load(vertex, (vertices[key] for key in earlier), prices.rho)
        print(f"    {labels[target]}: cold={peak_load(vertex, (), prices.rho)}, prepared={prepared}")
        for source in sorted(incoming[target], key=labels.get):
            withdrawn = peak_load(vertex, (vertices[key] for key in earlier - {source}), prices.rho)
            overlap = len(vertices[source].facts & vertex.facts)
            print(f"    {labels[source]} -> {labels[target]}: "
                  f"peak reduction={withdrawn - prepared}, shared fact rows={overlap}")

    used = {}
    for key, vertex in execution.tasks.items():
        uses = defaultdict(set)
        for exercise in vertex.exercises:
            for pos in exercise:
                if pos.action is not None:
                    rel, hole, row = pos.action
                    uses[rel, hole].add(row)
        used[key] = uses
    for a, b in (("add-digit-no-carry", "subtract-digit"), ("multiply-digit", "divide-exact")):
        if a not in used or b not in used:
            print(f"  inverse sharing {a} / {b}: pair absent")
            continue
        common = []
        for (rel, hole), rows in used[a].items():
            for (other, inverse_hole), inverse_rows in used[b].items():
                if rel == other and hole != inverse_hole:
                    common.append((names[rel], hole + 1, inverse_hole + 1, len(rows & inverse_rows)))
        print(f"  inverse sharing {a} / {b}: "
              f"(relation, forward slot, inverse slot, rows used both ways)={sorted(set(common))}")

    elementary = {"add-digit-no-carry", "add-digit-full", "subtract-digit",
                  "compare-digit", "multiply-digit", "divide-exact"}
    links = sorted((source, target) for target in execution.tasks if target not in elementary
                   for source in ancestors(target) if source in elementary)
    print(f"  elementary task ancestors: {links}")


def sampled_synthesis(tasks, prices, space):
    """Sample stacks without modifying I5 or its search inputs."""
    phases = Counter()
    routines = Counter()

    def sample(_signum, frame):
        stack = []
        while frame is not None:
            module = frame.f_globals.get("__name__", "")
            if module.startswith("mastery_dag.i5"):
                stack.append(frame.f_code.co_name)
            frame = frame.f_back
        if "synthesize" not in stack:
            return
        if "_negotiate" in stack:
            phase = "Wave 1 negotiation"
        elif "evaluate_fast" in stack:
            phase = "Wave 1 DAG evaluation"
        elif "_fast_blocks" in stack or "profile" in stack or "fast" in stack:
            phase = "Wave 1 proposals"
        elif "_dag_search" in stack:
            phase = "Wave 2 DAG evaluation"
        elif "fit" in stack or "_execute" in stack or "solve" in stack:
            phase = "Wave 2 table fitting"
        elif "_schedules" in stack or "_partitions" in stack:
            phase = "Wave 2 syntax and table partitions"
        else:
            phase = "search setup or frontier bookkeeping"
        phases[phase] += 1
        routines[phase, stack[0]] += 1

    previous = signal(SIGALRM, sample)
    start = perf_counter()
    setitimer(ITIMER_REAL, 0.25, 0.25)
    try:
        result = synthesize(tasks, CAPS, prices, space)
    finally:
        seconds = perf_counter() - start
        setitimer(ITIMER_REAL, 0)
        signal(SIGALRM, previous)
    return result, seconds, phases, routines


def evaluate_run(label, selected, prices, space):
    tasks = tuple(topic.train for topic in selected)
    print(f"\n{label}: {', '.join(f'{task.name} ({len(task.cases)} train)' for task in tasks)}")
    result, seconds, phases, routines = sampled_synthesis(tasks, prices, space)
    solution = result.solution
    verified = verify(tasks, solution, CAPS, prices, space.practice_lengths)
    print(f"  solved={solution is not None} elapsed={seconds:.3f}s nodes={result.nodes} "
          f"exhausted={result.exhausted} dag_exact={solution.exact if solution else 'N/A'} "
          f"J={solution.J if solution else 'N/A'} verify={verified} "
          f"time_budget_hit={seconds >= space.time_budget}")
    print(f"  search stack samples at 0.25s intervals: {dict(phases)}")
    for phase in phases:
        common = Counter({routine: count for (group, routine), count in routines.items()
                          if group == phase})
        print(f"    {phase} active routines: {common.most_common(3)}")
    if solution:
        names = {}
        for block in solution.schedules.values():
            for op in writes(block):
                names.setdefault(op.relation, f"R{len(names) + 1}")
        for rel, name in names.items():
            print(f"  relation {name}: arity={rel.arity} rows={len(rel.rows)} "
                  + " ".join("".join(row) for row in sorted(rel.rows)))
        for task in tasks:
            print(f"  task vertex {task.name} (start {task.start_corner})")
            schedule_text(solution.schedules[task.signature], names)
        show_dag(tasks, solution, prices, space, names)

    metrics = {}
    train_boards = {case.board for task in tasks for case in task.cases}
    for topic in selected:
        print(f"  replay {topic.train.name}")
        block = solution.schedules[topic.train.signature] if solution else None
        metrics[topic.train.name] = check_held(topic, block, train_boards)

    return result, verified, seconds, metrics


def main():
    selected = topics()
    print(f"Caps {CAPS}")
    print(f"Stage 1 search {SPACE}")
    print(f"Stage 1 prices {DIAGNOSTIC}")
    print("dag_exact is I5 Solution.exact. Overall search completion is I5 SearchResult.exhausted.")
    first = []
    for topic in selected:
        first.append(evaluate_run(f"Stage 1 / {topic.train.name}", (topic,), DIAGNOSTIC, SPACE))
    # Selection uses training verification only. Held-out scores never gate entry.
    core = tuple(topic for topic, (_, verified, _, _) in zip(selected, first) if verified)
    joint_space = replace(SPACE, time_budget=90)
    print(f"\nStage 2 search {joint_space}")
    print("Joint inclusion rule: every independently verified Stage 1 incumbent.")
    print(f"Included: {', '.join(topic.train.name for topic in core)}")
    print(f"Excluded (no verified training solution): "
          f"{', '.join(topic.train.name for topic in selected if topic not in core)}")
    joint = []
    for label, prices in REGIMES:
        print(f"\nStage 2 {label} prices {prices}")
        if core:
            joint.append(evaluate_run(f"Stage 2 / {label}", core, prices, joint_space))
        else:
            print("  No jointly eligible tasks.")

    print("\nStage 3 / observed walls")
    for label, (result, verified, seconds, metrics) in [
        *((topic.train.name, record) for topic, record in zip(selected, first)),
        *((label, record) for (label, _), record in zip(REGIMES, joint)),
    ]:
        if not result.exhausted:
            print(f"  {label}: incomplete search at {seconds:.3f}s and {result.nodes} nodes; "
                  f"incumbent={result.solution is not None}, verified={verified}")
        elif result.solution is None:
            print(f"  {label}: no solution in the configured grammar and price regime")
        for name, (correct, total, reasons) in metrics.items():
            if correct != total:
                print(f"  {label} / {name}: {correct}/{total}; {dict(reasons)}")
    print("A zero-support retrieval has no matching stored row. Multiple supports are ambiguous.")
    print("Off-board samples or wrong blank counts are geometry/control replay failures.")
    print("A wrong answer with no replay error means the schedule ran but missed the answer contract.")
    print("Stack samples show where search spent time and do not establish infeasibility.")


if __name__ == "__main__":
    main()
