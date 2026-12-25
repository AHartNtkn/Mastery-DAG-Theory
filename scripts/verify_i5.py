"""Executable verification of the I5 board, pricing, and synthesis model."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from time import perf_counter

from mastery_dag.i5 import (
    BlankTest, Board, Caps, CellEqTest, Exit, FrameTest, Guard, LitEqTest, Prices,
    Relation, Step, Sweep, TaskCase, TaskSpec, Write, description_units, validate_schedule,
    Solution, evaluate, joint_execution, optimal_dag, peak_load, verify, run,
    SearchSpace, synthesize,
)


def relation(rows):
    return Relation(frozenset(map(tuple, rows)))


def case(board, region, expected):
    return TaskCase(board, tuple(region), tuple(expected))


def binary(width):
    return tuple(map("".join, product("01", repeat=width)))


def rejects(operation, *args):
    try:
        operation(*args)
    except ValueError:
        return
    raise AssertionError("invalid input was accepted")


def copy_rectangles():
    copy = relation(("00", "11"))
    schedule = (
        Sweep("S", True, (
            Sweep("E", True, (Guard(BlankTest((0, 0)), (
                Write(((0, -1), (0, 0)), copy),
            ), ()),)),
            Sweep("W", True, ()),
        )),
    )
    caps = Caps(window=(0, 0, -1, 0), k=2, max_area=1426, max_ink=1426,
                max_ticks=25000, max_table_rows=2)
    for m, n in product((1, 2, 7, 23), (1, 3, 8, 31)):
        rows = ["".join(str((i + j + i*j) % 2) for j in range(n)) for i in range(m)]
        initial = Board.from_strings(*("".join(bit + "." for bit in row) for row in rows))
        trace = run(schedule, initial, "NW", caps)
        assert trace.error is None
        assert trace.board == Board.from_strings(*("".join(bit*2 for bit in row) for row in rows))
        assert sum(position.action is not None for position in trace.positions) == m*n
        assert sum(position.shape[0] == "step" for position in trace.positions) == 2*m*(2*n-1)+m-1


def binary_multiplication():
    copy = relation(("00", "11"))
    zero = relation(("0",))
    triples = tuple(product(range(2), repeat=3))
    parity = relation(tuple(map(str, x + (sum(x) % 2,))) for x in triples)
    carry = relation(tuple(map(str, x + (sum(x) // 2,))) for x in triples)
    and_table = relation(tuple(map(str, (a, b, a*b))) for a, b in product(range(2), repeat=2))
    full_adder_inputs = ((-1, 5), (0, 4), (0, 3))
    # Each place-value column occupies seven adjacent lanes.
    column = (
        Guard(LitEqTest((-1, 0), "@"),
              (Write(((-1, 1), (0, 1)), copy),),
              (Guard(FrameTest("W"), (Write(((-1, -6), (0, 1)), copy),),
                     (Write(((0, 1),), zero),)),)),
        Guard(BlankTest((0, 2)), (Write(((0, -5), (0, 2)), copy),), ()),
        Guard(FrameTest("W"), (Write(((0, -1), (0, 3)), copy),),
              (Write(((0, 3),), zero),)),
        Write(((0, 1), (0, 2), (0, 4)), and_table),
        Write(full_adder_inputs + ((0, 5),), parity),
        Write(full_adder_inputs + ((0, 6),), carry),
    )
    schedule = (Sweep("S", True, (
        Sweep("E", True, (Guard(LitEqTest((0, 0), "#"), column, ()),)),
        Sweep("W", True, ()),
    )),)
    caps = Caps(window=(-1, 0, -6, 6), k=4, max_area=420, max_ink=420,
                max_ticks=6000, max_table_rows=8)
    for n, m in product(range(1, 6), repeat=2):
        width = n + m
        for a, b in {(0, 0), (0, 2**m-1), (2**n-1, 2**m-1),
                     ((2**n-1)//3, (2**m-1)//2), (2**(n-1), 2**(m-1))}:
            a_bits = f"{a:0{width}b}"[::-1]
            b_bits = f"{b:0{m}b}"[::-1]
            seed = "".join("@" + bit + "...0." for bit in a_bits)
            initial = Board.from_strings(seed, *(
                "#." + bit + "...." + "#......"*(width-1) for bit in b_bits
            ))
            trace = run(schedule, initial, "NW", caps)
            assert trace.error is None
            for shift, row in enumerate(trace.board.rows[1:]):
                shifted = sum(int(row[7*j+1]) << j for j in range(width))
                term = sum(int(row[7*j+4]) << j for j in range(width))
                accumulated = sum(int(row[7*j+5]) << j for j in range(width))
                assert shifted == a << shift
                assert term == (a*int(b_bits[shift])) << shift
                assert accumulated == a*(b % (2 << shift))
            assert accumulated == a*b


def control_and_failures():
    caps = Caps(window=(0, 1, -1, 1), k=2)
    for illegal in (
        (Sweep("S", True, (Guard(FrameTest("E"), (), (Step("N"),)),)),),
        (Sweep("S", True, (Sweep("E", True, (Sweep("N", True, ()),)),)),),
        (Guard(LitEqTest((0, 0), None), (), ()),),
        (Exit(),),
        (Guard(BlankTest((0, 2)), (), ()),),
        (Write(((0, 0), (0, 0)), relation(("01",))),),
    ):
        rejects(validate_schedule, illegal, caps)
    marker = relation(("1",))
    block = (Guard(CellEqTest((0, 0), (0, 1)), (Write(((1, 0),), marker),), ()),)
    same = run(block, Board.from_strings("..", ".."), "NW", caps)
    mixed = run(block, Board.from_strings(".0", ".."), "NW", caps)
    assert same.error is None and same.board.rows[1][0] == "1"
    assert mixed.error is None and mixed.board.rows[1][0] is None
    assert [event.data for event in same.positions[0].events if event.kind == "sample"] == [
        ((0, 0), None), ((0, 1), None),
    ]
    assert description_units({"same": block, "mixed": block}) == 11
    rejects(validate_schedule, block, replace(caps, max_nodes=1))
    frame_guard = run((Guard(FrameTest("E"), (), ()),), Board.from_strings(".."), "NW", caps)
    assert (frame_guard.ticks, frame_guard.cold) == (3, F(17, 8))
    assert tuple(event.kind for event in frame_guard.events) == ("entry", "frame", "decision")
    structural = run((Sweep("E", True, ()),), Board.from_strings(".."), "NW", caps)
    assert (structural.ticks, structural.cold) == (4, F(11, 8))
    assert tuple(event.kind for event in structural.events) == ("entry", "frame", "step", "frame")
    exit_now = run((Sweep("E", True, (Exit(), Step("N"))),),
                   Board.from_strings(".."), "NW", caps)
    assert exit_now.error is None and (exit_now.ticks, exit_now.cold) == (1, 1)
    assert len(exit_now.positions) == 1 and exit_now.positions[0].shape[0] == "exit"
    off_sheet = run((Write(((0, -1), (0, 0)), relation(("00",))),),
                    Board.from_strings("0"), "NW", caps)
    assert off_sheet.error and (off_sheet.ticks, off_sheet.cold) == (2, F(9, 8))
    no_blank = run((Write(((0, 0), (0, 1)), relation(("00",))),),
                   Board.from_strings("00"), "NW", caps)
    assert no_blank.error and (no_blank.ticks, no_blank.cold) == (3, F(5, 4))
    for rows, cost in ((("00", "01"), F(17, 4)), (("10", "11"), F(9, 4))):
        bad = run((Write(((0, 0), (0, 1)), relation(rows)),),
                  Board.from_strings("0."), "NW", caps)
        assert bad.error and bad.board == Board.from_strings("0.")
        assert (bad.ticks, bad.cold) == (6, cost)


def demo_a():
    triples = tuple(product(range(2), repeat=3))
    parity = relation(tuple(map(str, x + (sum(x) % 2,))) for x in triples)
    majority = relation(tuple(map(str, x + (sum(x) // 2,))) for x in triples)
    assert [len(majority.supports((None, *known))) for known in ("010", "000", "001")] == [1, 2, 0]
    operands = ((0, 0), (1, 0), (2, 0))
    schedule = (
        Write(((2, 0),), relation(("0",))),
        Sweep("W", False, (
            Guard(BlankTest((1, 0)), (Exit(),), ()),
            Write(operands + ((3, 0),), parity),
            Write(operands + ((2, -1),), majority),
        )),
        Write(((2, 0), (3, 0)), relation(("00", "11"))),
    )
    caps = Caps(window=(0, 3, -1, 0), k=4, max_area=24, max_ink=22,
                max_ticks=168, max_table_rows=8)
    count = 0
    for n in range(1, 6):
        empty = "."*(n+1)
        for a, b in product(binary(n), repeat=2):
            value = f"{int(a, 2)+int(b, 2):0{n+1}b}"
            forward = Board.from_strings("." + a, "." + b, empty, empty)
            inverse = Board.from_strings(empty, "." + b, empty, "." + value[1:])
            first, second = (run(schedule, initial, "NE", caps) for initial in (forward, inverse))
            assert first.error is second.error is None and first.board == second.board
            assert first.board.rows[0] == tuple([None, *a])
            assert first.board.rows[3] == tuple(value)
            assert sum(bit is None for row in first.board.rows for bit in row) == 2
            for trace in (first, second):
                assert trace.ticks == 13 + 31*n
                assert trace.cold == F(17, 2) + F(33*n, 4)
                count += 1
    assert count == 2728
    forward = Board.from_strings(".1011", ".0110", ".....", ".....")
    inverse = Board.from_strings(".....", ".0110", ".....", ".0001")
    expected = Board.from_strings(".1011", ".0110", "11100", "10001")
    for initial in (forward, inverse):
        trace = run(schedule, initial, "NE", replace(caps, max_ticks=137))
        assert trace.error is None and trace.board == expected
        assert (trace.ticks, trace.cold) == (137, F(83, 2))
        limited = run(schedule, initial, "NE", replace(caps, max_ticks=136))
        assert limited.error and limited.ticks == 137
        assert limited.board.rows[3][0] is None


def three_way_comparison():
    def verdict(glyph):
        return Write(((2, 0),), relation((glyph,)))

    compare = (
        Sweep("E", True, (
            Guard(CellEqTest((0, 0), (1, 0)),
                  (Guard(FrameTest("E"), (), (verdict("="),)),),
                  (Guard(LitEqTest((0, 0), "1"), (verdict(">"),), (verdict("<"),)), Exit())),
        )),
        Sweep("W", True, (Guard(FrameTest("W"),
                                (Write(((2, 0), (2, -1)), relation(("==", ">>", "<<"))),),
                                ()),)),
    )
    caps = Caps(window=(0, 2, -1, 1), k=2)
    for n in range(1, 6):
        for a, b in product(binary(n), repeat=2):
            result = run(compare, Board.from_strings(a, b, "."*n), "NW", caps)
            mismatch = next((i for i in range(n) if a[i] != b[i]), n-1)
            expected = "=" if a == b else "<" if a < b else ">"
            assert result.error is None
            assert result.board.rows[2] == tuple(expected*(mismatch+1)) + (None,)*(n-mismatch-1)
            assert sum(position.shape[0] == "exit" for position in result.positions) == (a != b)


def scoring():
    glyphs = tuple(chr(0x400+i) for i in range(100))
    packed = relation((glyph, glyph) for glyph in glyphs)
    schedule = (Sweep("E", True, (Guard(BlankTest((0, 0)),
                                        (Write(((0, -1), (0, 0)), packed),), ()),)),)
    initial = Board((tuple(value for glyph in glyphs for value in (glyph, None)),))
    prompt = case(initial, ((0, 2*i+1) for i in range(100)), glyphs)
    tasks = (TaskSpec("packed twice", "packed", "NW", (prompt, prompt)),)
    caps = Caps(window=(0, 0, -1, 1), k=2, max_area=200, max_ink=200,
                max_ticks=12000, max_table_rows=100, max_description=300)
    prices = Prices(b=0, t=1, p=F(3, 2), s=0, e=0, alpha=1, gamma=0, H=1000)
    execution = joint_execution(tasks, {"packed": schedule}, caps, (1, 2))
    assert execution.tasks["packed"].breadth == 101
    assert len(execution.tasks["packed"].exercises) == 2
    assert execution.ticks == 2*run(schedule, initial, "NW", caps).ticks
    assert not execution.practices
    scored = optimal_dag(tasks, {"packed": schedule}, caps, prices, (1, 2))
    assert scored.J == 2*run(schedule, initial, "NW", caps).ticks + 300 + 101
    assert verify(tasks, scored, caps, prices)
    assert not verify(tasks, replace(scored, J=scored.J + 1), caps, prices)

    same = TaskSpec("same signature", "packed", "NW", (prompt,))
    shared = joint_execution(tasks + (same,), {"packed": schedule}, caps)
    assert tuple(shared.tasks) == ("packed",)
    assert len(shared.tasks["packed"].exercises) == 3
    assert not verify(tasks + (same,), replace(scored, schedules={"packed": schedule, same.name: ()}),
                      caps, prices)
    inconsistent = replace(same, cases=(replace(prompt, expected=(None,)*100),))
    assert not verify(tasks + (inconsistent,), scored, caps, prices)
    with_unused = relation((*packed.rows, ("x", "x")))
    unused_schedule = (Sweep("E", True, (Guard(BlankTest((0, 0)),
                                               (Write(((0, -1), (0, 0)), with_unused),), ()),)),)
    rejects(joint_execution, tasks, {"packed": unused_schedule}, replace(caps, max_table_rows=101))

    one, two = relation(("00",)), relation(("00", "11"))
    local = (Step("E"), Write(((0, 0), (0, 1)), one))
    other = (Step("E"), Write(((0, 0), (0, 1)), two))
    source = TaskSpec("both directions", "source", "NW", tuple(
        case(Board.from_strings(board), ((0, 1), (0, 2)), "00")
        for board in ("u0.", "v0.", "u.0", "v.0")
    ))
    distinct = TaskSpec("second table", "distinct", "NW", tuple(
        case(Board.from_strings("u" + bit + "."), ((0, 1), (0, 2)), bit*2)
        for bit in "01"
    ))
    joint = joint_execution((source, distinct), {"source": local, "distinct": other}, caps, (1, 2))
    target = joint.tasks["source"]
    assert target.breadth == 3
    matching_fact = next(v for v in joint.practices.values() if v.facts == {(one, ("0", "0"))})
    different_table = joint.tasks["distinct"]
    assert peak_load(target, (), F(1, 8)) == F(35, 8)
    assert peak_load(target, (matching_fact,), F(1, 8)) == F(7, 2)
    assert peak_load(target, (different_table,), F(1, 8)) == F(35, 8)
    spatial = tuple(v for key, v in joint.practices.items()
                    if key[0] == "spatial" and v.facts == {(one, ("0", "0"))})
    assert len(spatial) == 2
    assert peak_load(target, spatial, F(1, 8)) == F(91, 64)

    copies = tuple(replace(source, name=name, signature=name) for name in ("A", "B", "C"))
    schedules = {task.signature: local for task in copies}
    basis = Solution(schedules, frozenset(), frozenset(), F(0))
    fork = replace(basis, edges=frozenset({("A", "C"), ("B", "C")}))
    cycle = replace(basis, edges=frozenset({("A", "B"), ("B", "A")}))
    transitive = replace(basis, edges=frozenset({("A", "B"), ("B", "C"), ("A", "C")}))
    for invalid in (fork, cycle, transitive):
        rejects(evaluate, copies, invalid, caps, prices)
    detached = replace(basis, practices=frozenset({("action", one, 1)}))
    rejects(evaluate, copies, detached, caps, prices)
    transfer = replace(basis, edges=frozenset({("A", "B"), ("A", "C")}))
    hinge_prices = Prices(b=0, t=0, p=0, s=0, e=0, alpha=0, gamma=1, c=0)
    assert evaluate(copies, transfer, caps, hinge_prices) == F(35, 8) + 2*F(91, 64)
    assert optimal_dag(copies, schedules, caps, hinge_prices).J == F(35, 8) + 2*F(91, 64)


def demo_b():
    start = perf_counter()
    answers = ("00001000", "00001101")
    tasks = tuple(TaskSpec(name, name, "NW", tuple(
        case(Board.from_strings(a, b, ".", c, "."), ((4, 0),), (value,))
        for (a, b, c), value in zip(binary(3), target)
    )) for name, target in zip(("first question", "second question"), answers))
    caps = Caps(window=(0, 4, 0, 0), k=4, max_area=5, max_ink=5,
                max_ticks=19, max_table_rows=8, max_description=74, max_nodes=2)
    space = SearchSpace(max_writes=2, max_steps=0, inputs_first=True, write_arities=((4,), (3, 3)))
    for alpha in (0, 1):
        prices = Prices(H=F(9, 2), rho=F(1, 8), c=1, b=1, t=1, e=1,
                        p=0, s=35, gamma=48, alpha=alpha)
        joint = synthesize(tasks, caps, prices, space)
        isolated = tuple(synthesize((task,), caps, prices, space) for task in tasks)
        zero_hinge = replace(prices, gamma=0)
        direct = synthesize(tasks, caps, zero_hinge, space)
        assert direct.exhausted and verify(tasks, direct.solution, caps, zero_hinge)
        execution = joint_execution(tasks, direct.solution.schedules, caps)
        assert all(vertex.breadth == 16 for vertex in execution.tasks.values())
        assert direct.solution.J == 384 + 32*alpha
        assert joint.exhausted and all(result.exhausted for result in isolated)
        assert joint.solution.J == 682 + 32*alpha
        assert sum(result.solution.J for result in isolated) == 720 + 32*alpha
        assert verify(tasks, joint.solution, caps, prices)
        assert all(verify((task,), result.solution, caps, prices)
                   for task, result in zip(tasks, isolated))
        uses = tuple(write.relation for block in joint.solution.schedules.values() for write in block)
        assert len(uses) == 4 and len(set(uses)) == 1
        assert uses[0] == relation(("000", "010", "101", "110"))
        print(f"  alpha={alpha}, J={joint.solution.J}, direct J={direct.solution.J}, "
              f"isolated J={sum(result.solution.J for result in isolated)}", flush=True)
    print(f"  demo B total {perf_counter() - start:.4f}s", flush=True)


def demo_c():
    task = TaskSpec("three-bit parity", "parity", "NW", tuple(
        case(Board.from_strings("." + ".".join(bits) + "."), ((0, 6),),
             (str(sum(map(int, bits)) % 2),))
        for bits in binary(3)
    ))
    caps = Caps(window=(0, 0, -2, 2), k=3, max_area=7, max_ink=7,
                max_ticks=25, max_table_rows=4, max_description=38, max_nodes=8)
    prices = Prices(H=5, rho=F(1, 8), c=1, b=1, t=1, e=1, p=0, s=35, gamma=48, alpha=1)
    space = SearchSpace(max_writes=2, max_steps=6, shortest_walks=True, track_distinct=True)
    result = synthesize((task,), caps, prices, space)
    assert result.exhausted
    assert result.solution.J == F(1051, 2)
    assert result.distinct_solution.J == F(2501, 4)
    assert verify((task,), result.solution, caps, prices)
    assert verify((task,), result.distinct_solution, caps, prices)
    solution = result.solution
    practice, = solution.practices
    assert solution.edges == {(practice, task.signature)}
    execution = joint_execution((task,), solution.schedules, caps)
    vertex = execution.tasks[task.signature]
    grant = execution.practices[practice]
    assert peak_load(vertex, (grant,), prices.rho) == F(75, 32)
    assert peak_load(vertex, (), prices.rho) == F(33, 4)
    first, second = (op for op in solution.schedules[task.signature] if isinstance(op, Write))
    hole = practice[2]
    assert first.relation == second.relation and practice[1] == first.relation
    other_port = (hole + 1) % len(second.ports)
    ports = list(second.ports)
    ports[hole], ports[other_port] = ports[other_port], ports[hole]
    swapped = tuple(replace(op, ports=tuple(ports)) if op is second else op
                    for op in solution.schedules[task.signature])
    counterfactual = joint_execution((task,), {task.signature: swapped}, caps)
    changed = counterfactual.tasks[task.signature]
    assert changed.facts == vertex.facts
    assert all(tuple(pos.action[1] for pos in exercise if pos.action) == (hole, other_port)
               for exercise in changed.exercises)
    assert peak_load(changed, (grant,), prices.rho) == F(283, 64) > F(75, 32)


def parity_sweep():
    def example(bits, inverse=False, extra_row=False):
        width = len(bits)
        empty = "."*(width+1)
        prefix = tuple(str(sum(map(int, bits[:i])) % 2) for i in range(1, width+1))
        rows = (empty, "." + "".join(prefix)) if inverse else ("." + bits, empty)
        board = Board.from_strings(*rows, *((empty,) if extra_row else ()))
        return case(board, ((0 if inverse else 1, j) for j in range(1, width+1)),
                    bits if inverse else prefix)

    training = tuple(example(bits) for width in (1, 3, 4) for bits in binary(width))
    assert len(training) == 26
    task = TaskSpec("prefix parity", "prefix", "NW", training)
    caps = Caps(window=(0, 1, -1, 0), k=3, max_area=27, max_ink=27,
                max_ticks=250, max_table_rows=4, max_description=40)
    space = SearchSpace(max_writes=2, max_sweeps=1, max_steps=1, write_arities=(1, 2, 3))
    prices = Prices(H=150)
    candidate = synthesize((task,), caps, prices, space)
    assert candidate.exhausted and verify((task,), candidate.solution, caps, prices)
    assert synthesize((task,), caps, prices, replace(space, max_steps=0)).solution is None
    schedule = candidate.solution.schedules[task.signature]
    training_boards = {trial.board for trial in training}
    unseen = 0
    for width in range(2, 9):
        for bits, inverse in product(binary(width), (False, True)):
            # An extra blank row keeps the entire test corpus disjoint from training.
            trial = example(bits, inverse, extra_row=True)
            assert trial.board not in training_boards
            trace = run(schedule, trial.board, task.start_corner, caps)
            assert trace.error is None and trial.accepts(trace.board), (width, bits, inverse, trace)
            unseen += 1
    assert unseen == 1016


def guarded_sweep():
    def example(a, b):
        common = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), len(a))
        return case(Board.from_strings(a, b, "."*len(a)), ((2, j) for j in range(len(a))),
                    ("1",)*common + (None,)*(len(a)-common))

    task = TaskSpec("longest common prefix", "prefix panel", "NW", tuple(
        example(a, b) for a, b in (
            ("0", "0"), ("1", "0"), ("0000", "0000"), ("0000", "1000"),
            ("0000", "0100"), ("0000", "0010"), ("0000", "0001"),
            ("1010", "1010"), ("1010", "1011"), ("0101", "0111"),
        )
    ))
    caps = Caps(window=(0, 2, 0, 0), k=1, max_area=36, max_ink=36,
                max_ticks=250, max_table_rows=2, max_description=30, max_nodes=4)
    space = SearchSpace(max_writes=1, max_sweeps=1, max_steps=0, max_guards=1,
                        allow_exits=True, write_arities=(1,))
    prices = Prices(H=100)
    candidate = synthesize((task,), caps, prices, space)
    assert candidate.exhausted and verify((task,), candidate.solution, caps, prices)
    schedule = candidate.solution.schedules[task.signature]
    for width in range(1, 6):
        for a, b in product(binary(width), repeat=2):
            trial = example(a, b)
            trace = run(schedule, trial.board, task.start_corner, caps)
            assert trace.error is None and trial.accepts(trace.board)
            stop = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), width)
            deposits = [event.data[0] for event in trace.events if event.kind == "deposit"]
            assert deposits == [(2, col) for col in range(stop)]
            assert sum(event.kind == "decision" for event in trace.events) == min(stop + 1, width)
            assert [event.data[2] for event in trace.events if event.kind == "step"] == [
                (0, col) for col in range(1, min(stop + 1, width))
            ]
            exits = [i for i, event in enumerate(trace.events) if event.kind == "exit"]
            assert exits == ([len(trace.events) - 1] if stop < width else [])


def synthesis_boundaries():
    def task(name, pairs):
        return TaskSpec(name, name, "NW", tuple(
            case(Board.from_strings(before), ((0, col) for col in range(len(before))),
                 tuple(None if glyph == "." else glyph for glyph in after))
            for before, after in pairs
        ))

    a = task("A", (("0.", "00"), ("1.", "10")))
    b = task("B", ((".0", "00"),))
    caps = Caps(window=(0, 0, 0, 1), k=2)
    prices = Prices()
    for tasks in ((a, b), (b, a)):
        result = synthesize(tasks, caps, prices, SearchSpace(max_writes=1, write_arities=((2,),)))
        assert result.exhausted and result.solution.J == F(91, 2)
        assert verify(tasks, result.solution, caps, prices)

    unchanged = task("unchanged", (("00000", "00000"), ("11111", "11111")))
    walk = {"unchanged": (Step("E"),)*4}
    ceiling = replace(prices, H=F(5, 4))
    spatial = optimal_dag((unchanged,), walk, caps, ceiling, (2,))
    assert spatial is not None and spatial.practices
    assert not verify((unchanged,), spatial, caps, ceiling)
    assert not verify((unchanged,), spatial, caps, ceiling, practice_lengths=(1,))
    assert verify((unchanged,), spatial, caps, ceiling, practice_lengths=(2,))

    zero = SearchSpace(max_steps=0, max_writes=0)
    result = synthesize((unchanged,), caps, prices, zero)
    assert result.exhausted and verify((unchanged,), result.solution, caps, prices)
    assert result.solution.schedules == {"unchanged": ()}
    assert synthesize((a,), caps, prices, zero).solution is None

    distant = task("distant write", (("000.", "0001"), ("111.", "1111")))
    single_port = Caps(window=(0, 0, 0, 0), k=1)
    spatial_space = SearchSpace(max_steps=3, max_writes=1, practice_lengths=(2,))
    spatial_prices = replace(prices, H=F(17, 4))
    prepared = synthesize((distant,), single_port, spatial_prices, spatial_space)
    assert prepared.exhausted and prepared.solution.practices
    assert verify((distant,), prepared.solution, single_port, spatial_prices, (2,))

    guarded = task("unary copy by cases", (("0.", "00"), ("1.", "11")))
    guard_space = SearchSpace(max_writes=2, max_guards=1, write_arities=(1,))
    branch_caps = replace(caps, max_nodes=3)
    copy = synthesize((guarded,), branch_caps, prices, guard_space)
    assert copy.exhausted and copy.solution.J == F(129, 4)
    assert verify((guarded,), copy.solution, branch_caps, prices)

    unchanged_ink = task("unchanged ink", (("0.", "0."),))
    exact = replace(guard_space, max_writes=1, write_arities=((1,),))
    unused = synthesize((unchanged_ink,), branch_caps, prices, exact)
    assert unused.exhausted and verify((unchanged_ink,), unused.solution, branch_caps, prices)
    trace = run(unused.solution.schedules["unchanged ink"], unchanged_ink.cases[0].board,
                "NW", branch_caps)
    assert not any(pos.action for pos in trace.positions)

    square = TaskSpec("mark square", "square", "NW", (
        case(Board.from_strings("..", ".."), product(range(2), repeat=2), "1111"),
    ))
    nested = SearchSpace(max_writes=1, max_sweeps=3, max_nesting=2, write_arities=(1,))
    for depth in (0, 1, 2):
        result = synthesize((square,), single_port, prices, replace(nested, max_nesting=depth))
        assert result.exhausted
        assert verify((square,), result.solution, single_port, prices) == (depth == 2)

    bounded = synthesize((unchanged,), caps, prices, replace(zero, node_budget=1))
    assert not bounded.exhausted and bounded.solution is None


def practice_budget():
    task = TaskSpec("constant after twelve steps", "constant", "NW", tuple(
        case(Board.from_strings(bit * 12 + "."), ((0, 12),), "1") for bit in "01"
    ))
    caps = Caps(window=(0, 0, 0, 0), k=1, max_nodes=13)
    prices = Prices()
    space = SearchSpace(max_steps=12, max_writes=1, directions=("E",), inputs_first=True,
                        practice_lengths=tuple(range(1, 14)), node_budget=10_000)
    result = synthesize((task,), caps, prices, space)
    assert verify((task,), result.solution, caps, prices, practice_lengths=space.practice_lengths)
    assert result.solution.J <= F(453, 8)
    assert result.nodes < space.node_budget


def deep_schedule():
    task = TaskSpec("constant after a thousand steps", "constant", "NW", (
        case(Board.from_strings("0" * 1000 + "."), ((0, 1000),), "1"),
    ))
    caps = Caps(window=(0, 0, 0, 0), k=1, max_nodes=1001)
    prices = Prices(H=200)
    space = SearchSpace(max_steps=1000, max_writes=1, directions=("E",), inputs_first=True)
    result = synthesize((task,), caps, prices, space)
    assert verify((task,), result.solution, caps, prices)
    assert result.solution.J == F(17113, 8)


def scaling_search(tasks, caps, prices, space, seconds):
    start = perf_counter()
    result = synthesize(tasks, caps, prices, space)
    elapsed = perf_counter() - start
    assert verify(tasks, result.solution, caps, prices, space.practice_lengths), (result, elapsed)
    assert elapsed < seconds, elapsed
    if space.track_distinct:
        assert verify(tasks, result.distinct_solution, caps, prices, space.practice_lengths)
    return result.solution


def delayed_ports():
    def stacked(a, b):
        empty = "." * (len(a)+1)
        expected = f"{int(a, 2)+int(b, 2):0{len(empty)}b}"
        return case(Board.from_strings("." + a, "." + b, empty, empty),
                    ((3, j) for j in range(len(empty))), expected)

    carry = TaskSpec("sum", "stack", "NE", tuple(
        stacked(a, b) for n in (1, 2) for a, b in product(binary(n), repeat=2)))
    caps = Caps((0, 3, -1, 0))
    prices = Prices()
    space = SearchSpace(max_writes=4, max_sweeps=1, max_guards=1, allow_exits=True,
                        guard_tests=(FrameTest,), write_arities=((1, 4, 4, 2),), time_budget=0.95)
    solution = scaling_search((carry,), caps, prices, space, 3)
    for n in (3, 4, 5):
        for a, b in product(binary(n), repeat=2):
            trial = stacked(a, b)
            trace = run(solution.schedules[carry.signature], trial.board, carry.start_corner, caps)
            assert trace.error is None and trial.accepts(trace.board)

    def rectangle(height, width):
        board = Board.from_strings(*("".join(str((i+j+i*j) % 2) + "." for j in range(width))
                                     for i in range(height)))
        answers = tuple((i, 2*j+1) for i, j in product(range(height), range(width)))
        return case(board, answers, (board.rows[i][j-1] for i, j in answers))

    copy = TaskSpec("copy", "rectangle", "NW", tuple(
        rectangle(m, n) for m, n in product((1, 2, 7), (1, 3, 8))))
    caps = Caps((0, 0, -1, 0), 2)
    space = SearchSpace(max_writes=1, max_sweeps=3, max_guards=1, max_nesting=2,
                        guard_tests=(BlankTest,), time_budget=0.95)
    solution = scaling_search((copy,), caps, prices, space, 3)
    trial = rectangle(3, 6)
    trace = run(solution.schedules[copy.signature], trial.board, copy.start_corner, caps)
    assert trace.error is None and trial.accepts(trace.board)


def one_answer(inputs, expected):
    return case(Board.from_strings(inputs + ".."), ((0, len(inputs)+1),), (str(expected),))


def profile_fitting():
    marker = TaskSpec("marked operation", "dispatch", "NW", tuple(
        one_answer(m + str(x) + str(y), x ^ y ^ (m == "B"))
        for m, x, y in product("AB", range(2), range(2))))
    prices = Prices()
    caps = Caps((0, 0, 0, 4), 3)
    space = SearchSpace(max_writes=3, max_guards=1, guard_tests=(LitEqTest,),
                        write_arities=((3, 2, 2),), track_distinct=True, time_budget=0.25)
    solution = scaling_search((marker,), caps, prices, space, 1)
    assert solution.J == F(807, 4)
    scratch, dispatch = solution.schedules[marker.signature]
    assert isinstance(dispatch.test, LitEqTest) and dispatch.test.offset == (0, 0)
    assert scratch.relation == relation(("000", "011", "101", "110"))
    assert all(arm[0].ports[:-1] == scratch.ports[-1:]
               for arm in (dispatch.then_block, dispatch.else_block))

    modular = TaskSpec("modular sum", "sum", "NW", tuple(
        one_answer(f"{x}{y}{z}", (x+3*y+z) % 10) for x, y, z in product(range(10), repeat=3)))
    space = SearchSpace(max_writes=2, write_arities=((3, 3),), time_budget=0.48)
    solution = scaling_search((modular,), caps, prices, space, 2)
    assert all(len(op.relation.rows) == 100 for op in solution.schedules[modular.signature])


def predicate_request(name, width, sites, answers):
    return TaskSpec(name, name, "NW", tuple(
        one_answer(x, answers[int("".join(x[i] for i in sites), 2)])
        for x in reversed(binary(width))))


def incompatible_sharing():
    caps = Caps((0, 0, 0, 4), alphabet=frozenset("01"))
    space = SearchSpace(max_writes=2, inputs_first=True, write_arities=((4,), (3, 3)),
                        time_budget=0.45)
    prices = Prices(s=35, t=F(1, 4), gamma=0, H=F(35, 8))
    tasks = tuple(predicate_request(name, 3, (0, 1, 2), answers) for name, answers in (
        ("question p", "01101001"), ("question t", "00000001"), ("question r", "00011110")))
    for count, expected in ((2, (298, 2, 2)), (3, (397, 2, 4))):
        start = perf_counter()
        solution = scaling_search(tasks[:count], caps, prices, space, 1)
        assert (solution.J, len(solution.practices), len(solution.edges)) == expected
        print(f"  {count} tasks J={solution.J}, practices={len(solution.practices)}, "
              f"edges={len(solution.edges)}, {perf_counter() - start:.4f}s", flush=True)

    caps = replace(caps, window=(0, 0, 0, 6))
    prices = replace(prices, H=F(9, 2), gamma=48)
    triples = tuple(combinations(range(5), 3))
    tables = ("01101001", "00000001", "01111111")
    tasks = tuple(predicate_request(f"question {(17*i+13) % 31}", 5, sites, answers)
                  for i, (sites, answers) in enumerate(
                      [(triples[0], "00001000"), *product(triples[:6], tables),
                       (triples[0], "11110111")]))
    start = perf_counter()
    solution = scaling_search(tasks, caps, prices, replace(space, time_budget=1.7), 2)
    assert (solution.J, len(solution.practices), len(solution.edges)) == (5069, 3, 18)
    assert all(len(block) == 1 for block in solution.schedules.values())
    print(f"  {len(tasks)} tasks J={solution.J}, practices={len(solution.practices)}, "
          f"edges={len(solution.edges)}, {perf_counter() - start:.4f}s", flush=True)
    tasks = tuple(predicate_request(f"predicate {i}", 5, (a, b, c), "00001000")
                  for i, (a, b, c) in enumerate((a, b, c) for a in range(5)
                      for b, c in combinations(sorted(set(range(5)) - {a}), 2)))
    prices = replace(prices, H=F(35, 8))
    batch = perf_counter()
    solution = scaling_search(tasks, caps, prices, replace(space, time_budget=2.4), 3)
    start = perf_counter()
    fixed = optimal_dag(tasks, solution.schedules, caps, prices)
    elapsed = perf_counter() - start
    assert verify(tasks, fixed, caps, prices) and not fixed.exact
    assert elapsed < 0.1, elapsed
    assert perf_counter() - batch < 3
    print(f"  {len(tasks)} tasks J={solution.J}, replayed J={fixed.J}, "
          f"{perf_counter() - batch:.4f}s total, {elapsed:.4f}s DAG", flush=True)


def mixed_sharing():
    sites = tuple(combinations(range(5), 3))
    predicates = ("01101001", "00000001", "01111111")
    tasks = tuple(predicate_request(f"question {(17*i+13) % 31}", 5, ports, answers)
                  for i, (ports, answers) in enumerate(
                      [(sites[0], "00010111"), *product(sites[:6], predicates),
                       (sites[0], "11101000")]))
    caps = Caps((0, 0, 0, 6), alphabet=frozenset("01"))
    prices = Prices(b=100, t=F(1, 4), gamma=0, H=F(9, 2))
    space = SearchSpace(max_writes=2, inputs_first=True, write_arities=((4,), (3, 3)),
                        time_budget=2)
    start = perf_counter()
    direct = synthesize(tasks, caps, prices, replace(space, max_writes=1, time_budget=0.4)).solution
    assert verify(tasks, direct, caps, prices)
    # Every input of each ternary function is essential, forcing its sorted ports and rows.
    # Cold work fits the ceiling and extra stages and covers can only increase this price.
    assert all(len(block) == 1 for block in direct.schedules.values())
    assert not direct.edges and not direct.practices
    result = synthesize(tasks, caps, prices, space)
    solution = result.solution
    assert verify(tasks, solution, caps, prices)
    assert solution.J <= 28689 and direct.J == 28740
    factored = {sig for sig, block in solution.schedules.items() if len(block) == 2}
    assert factored and len(factored) < len(tasks)
    assert all(len(block) in (1, 2) for block in solution.schedules.values())
    clusters = [{sig for sig in factored if (practice, sig) in solution.edges}
                for practice in solution.practices]
    assert len(clusters) >= 2 and all(len(cluster) >= 2 for cluster in clusters)
    assert sum(map(len, clusters)) == len(factored) and set.union(*clusters) == factored
    for (_, a, hole_a), (_, b, hole_b) in combinations(solution.practices, 2):
        assert hole_a == hole_b == 2 and a.arity == b.arity == 3
        assert any(x[:-1] == y[:-1] and x[-1] != y[-1] for x in a.rows for y in b.rows)
    print(f"  mixed J={solution.J}, direct J={direct.J}, "
          f"clusters={sorted(map(len, clusters))}, {perf_counter() - start:.4f}s", flush=True)


def motion_sharing():
    sites = tuple(combinations(range(5), 3))[:3]
    predicates = (("parity", "01101001"), ("conjunction", "00000001"), ("disjunction", "01111111"))
    tasks = tuple(predicate_request(f"{name} {i}", 5, ports, answers)
                  for i, ports in enumerate(sites) for name, answers in predicates)
    moving = TaskSpec("moving copy", "moving copy", "NW", tuple(
        case(Board.from_strings("." + bit + "." * 6), ((0, 7),), bit) for bit in "01"
    ))
    tasks = (*tasks, moving)
    caps = Caps((0, 0, 0, 6), 5, alphabet=frozenset("01"))
    space = SearchSpace(max_writes=2, max_steps=1, directions=("E",), inputs_first=True,
                        write_arities=((2,), (4,), (3, 3)), node_budget=30_000)
    for ceiling, bound in ((F(35, 8), 13130), (F(37, 8), 20644)):
        prices = Prices(b=100, t=F(1, 4), gamma=0, H=ceiling)
        start = perf_counter()
        result = synthesize(tasks, caps, prices, space)
        elapsed = perf_counter() - start
        solution = result.solution
        assert verify(tasks, solution, caps, prices), (ceiling, result, elapsed)
        assert solution.J <= bound and result.nodes <= space.node_budget
        if ceiling == F(35, 8):
            assert len(solution.practices) == 3
        step, write = solution.schedules[moving.signature]
        assert step == Step("E") and isinstance(write, Write)
        print(f"  H={ceiling}, J={solution.J}, practices={len(solution.practices)}, "
              f"nodes={result.nodes}, {elapsed:.4f}s", flush=True)


def sweep_sharing():
    sweep = TaskSpec("fill along row", "sweep", "NW", tuple(
        case(Board.from_strings("." * width), ((0, c) for c in range(width)), "1" * width)
        for width in (3, 4)
    ))
    straight = TaskSpec("fill across window", "straight", "NW", (
        case(Board.from_strings(".."), ((0, 0), (0, 1)), "11"),
    ))
    tasks = sweep, straight
    caps = Caps((0, 0, 0, 1), 1)
    prices = Prices(H=F(35, 8))
    space = SearchSpace(max_writes=2, max_sweeps=1, directions=("E",),
                        write_arities=((1,), (1, 1)), node_budget=2000)
    start = perf_counter()
    result = synthesize(tasks, caps, prices, space)
    elapsed = perf_counter() - start
    solution = result.solution
    assert verify(tasks, solution, caps, prices)
    fill, = solution.schedules[sweep.signature]
    assert isinstance(fill, Sweep)
    practice = ("action", relation(("1",)), 0)
    assert solution.practices == {practice}
    assert solution.edges == {(practice, task.signature) for task in tasks}
    assert all(isinstance(op, Write) and op.relation == practice[1]
               for op in (*fill.body, *solution.schedules[straight.signature]))
    print(f"  shared relation J={solution.J}, edges={len(solution.edges)}, "
          f"nodes={result.nodes}, {elapsed:.4f}s", flush=True)


def unary_search_budgets():
    tasks = tuple(TaskSpec(str(i), str(i), "NW", (
        case(Board.from_strings("."), ((0, 0),), "0"),)) for i in range(10))
    caps = Caps((0, 0, 0, 0), 1)
    space = SearchSpace(max_writes=1, practice_lengths=())
    prices = Prices(b=0, t=0, gamma=0, alpha=0)
    start = perf_counter()
    result = synthesize(tasks, caps, prices, space)
    assert verify(tasks, result.solution, caps, prices, ())
    assert not result.solution.exact and not result.exhausted
    print(f"  provenance J={result.solution.J}, exact={result.solution.exact}, "
          f"exhausted={result.exhausted}, {perf_counter() - start:.4f}s", flush=True)

    prices = Prices()
    start = perf_counter()
    batch = tasks[:8]
    result = synthesize(batch, caps, prices, replace(space, node_budget=100, time_budget=0.2))
    assert result.solution is not None and verify(batch, result.solution, caps, prices, ())
    assert result.solution.J <= F(6007, 64)
    assert not result.exhausted and result.nodes <= 100
    print(f"  anytime J={result.solution.J}, nodes={result.nodes}, "
          f"{perf_counter() - start:.4f}s", flush=True)

    block = (Write(((0, 0),), relation(("0",))),)
    start = perf_counter()
    repaired = optimal_dag(tasks, {task.signature: block for task in tasks}, caps, prices, ())
    assert not repaired.exact and verify(tasks, repaired, caps, prices, ())
    assert repaired.J <= F(7465, 64)
    print(f"  repair J={repaired.J}, covers={len(repaired.edges)}, "
          f"{perf_counter() - start:.4f}s", flush=True)


def directional_and_control_limits():
    from mastery_dag.i5.synthesize import _admissible

    tasks = (TaskSpec("edge deposit", "edge", "NW", (
        case(Board.from_strings("."), ((0, 0),), "a"),
        case(Board.from_strings(".."), ((0, 0),), (None,)),
    )),)
    caps = Caps((0, 0, 0, 0), 1)
    space = SearchSpace(max_writes=1, max_guards=1, guard_tests=(FrameTest,), directions=("E",))
    start = perf_counter()
    allowed = synthesize(tasks, caps, Prices(), space)
    assert allowed.exhausted and verify(tasks, allowed.solution, caps, Prices())
    guard, = allowed.solution.schedules["edge"]
    assert guard.test == FrameTest("E")
    restricted = replace(space, directions=())
    assert not _admissible(tasks, allowed.solution.schedules, caps, restricted, None)
    result = synthesize(tasks, caps, Prices(), restricted)
    assert result.exhausted and result.solution is None
    print(f"  FrameTest(E) J={allowed.solution.J}, empty directions infeasible, "
          f"{perf_counter() - start:.4f}s", flush=True)

    wide = SearchSpace(max_writes=24, max_steps=24, max_sweeps=24, max_guards=24, time_budget=0.01)
    start = perf_counter()
    result = synthesize(tasks, caps, Prices(), wide)
    elapsed = perf_counter() - start
    assert not result.exhausted and elapsed < 0.08, elapsed
    print(f"  control shells {elapsed:.4f}s, nodes={result.nodes}", flush=True)

    impossible = replace(restricted, max_writes=0, max_guards=24, node_budget=100)
    result = synthesize(tasks, caps, Prices(), impossible)
    assert result.exhausted and result.solution is None and result.nodes < 100

    many_ports = (TaskSpec("wide write", "wide", "NW", (
        case(Board.from_strings("0" * 22 + "."), ((0, 22),), "0"),)),)
    caps = Caps((0, 0, 0, 22), 11)
    start = perf_counter()
    result = synthesize(many_ports, caps, Prices(),
                        SearchSpace(max_writes=1, write_arities=((11,),), time_budget=0.02))
    assert perf_counter() - start < 0.12 and verify(many_ports, result.solution, caps, Prices())


def residual_grammar():
    def check(cases, caps, space, score):
        tasks = (TaskSpec("prompt", "prompt", "NW", tuple(cases)),)
        result = synthesize(tasks, caps, Prices(), space)
        assert result.exhausted
        assert verify(tasks, result.solution, caps, Prices(), space.practice_lengths) == (score is not None)
        if score is None:
            assert result.solution is None and result.distinct_solution is None
            return
        assert result.solution.J == score, result.solution
        return result.solution.schedules["prompt"]

    changing_holes = tuple(case(Board.from_strings(board), ((0, 0), (0, 1)), "00")
                           for board in ("0.", ".0"))
    caps = Caps((0, 0, 0, 1), 2)
    space = SearchSpace(max_writes=1, write_arities=((2,),), track_distinct=True)
    tasks = (TaskSpec("two directions", "prompt", "NW", changing_holes),)
    result = synthesize(tasks, caps, Prices(), space)
    assert result.exhausted and result.solution.J == result.distinct_solution.J == F(97, 4)
    assert all(verify(tasks, solution, caps, Prices())
               for solution in (result.solution, result.distinct_solution))
    restricted = synthesize(tasks, caps, Prices(), replace(space, inputs_first=True))
    assert restricted.exhausted and restricted.solution is restricted.distinct_solution is None
    caps = Caps((0, 0, 0, 0), 1)
    space = SearchSpace(max_writes=1, max_sweeps=1, directions=("S",), write_arities=((1,),))
    incidental = case(Board.from_strings(".", "."), ((1, 0),), "1")
    tasks = (TaskSpec("incidental deposit", "prompt", "NW", (incidental,)),)
    schedule = {"prompt": (Sweep("S", True, (Write(((0, 0),), relation(("1",))),)),)}
    witness = optimal_dag(tasks, schedule, caps, Prices())
    assert verify(tasks, witness, caps, Prices()) and witness.J == F(205, 8)
    # The longer prompt forces a sweep with an incidental first deposit.
    mandatory = case(Board.from_strings(".", ".", "."), ((1, 0), (2, 0)), "11")
    schedule = check((mandatory,), caps, space, 35)
    assert len(run(schedule, mandatory.board, "NW", caps).positions) == 8

    caps = Caps((0, 0, 0, 1), 2)
    scratch = case(Board.from_strings(".."), ((0, 1),), "0")
    tasks = (TaskSpec("scratch", "prompt", "NW", (scratch,)),)
    seed = Write(((0, 0),), relation(("0",)))
    copy = Write(((0, 0), (0, 1)), relation(("00",)))
    for test, score in ((BlankTest((0, 0)), F(67, 2)),
                        (CellEqTest((0, 0), (0, 1)), F(285, 8))):
        candidate = optimal_dag(tasks, {"prompt": (seed, Guard(test, (), (copy,)))}, caps, Prices())
        assert verify(tasks, candidate, caps, Prices()) and candidate.J == score

    stripe = case(Board.from_strings("...."), ((0, i) for i in range(4)), (None, "1", None, "1"))
    stripe_task = (TaskSpec("alternating deposits", "prompt", "NW", (stripe,)),)
    stripe_space = SearchSpace(max_writes=1, max_sweeps=1, max_guards=1, directions=("E",),
                               guard_tests=(BlankTest,), write_arities=((1,),))
    result = synthesize(stripe_task, caps, Prices(), stripe_space)
    assert result.exhausted and verify(stripe_task, result.solution, caps, Prices())
    trace = run(result.solution.schedules["prompt"], stripe.board, "NW", caps)
    assert [event.data[0] for event in trace.events if event.kind == "deposit"] == [(0, 1), (0, 3)]

    caps = Caps((0, 0, 0, 2), 1)
    copies = tuple(case(Board.from_strings(bit + ".."), ((0, 2),), bit) for bit in "01")
    copy_space = SearchSpace(max_writes=3, max_guards=1, guard_tests=(CellEqTest,),
                             write_arities=((1, 1, 1),))
    tasks = (TaskSpec("compare against scratch", "prompt", "NW", copies),)
    result = synthesize(tasks, caps, Prices(), copy_space)
    assert result.exhausted and verify(tasks, result.solution, caps, Prices())
    for trial in copies:
        trace = run(result.solution.schedules["prompt"], trial.board, "NW", caps)
        comparison, = (position for position in trace.positions if position.shape[0] == "guard")
        assert None not in comparison.pattern[1]

    prompt = (case(Board.from_strings("0."), ((0, 1),), "0"),)
    caps = Caps((0, 0, -1, 0), 2)
    space = SearchSpace(max_writes=1, directions=("E",), write_arities=((2,),), track_distinct=True)
    assert check(prompt, caps, replace(space, max_steps=1), F(155, 8))[0] == Step("E")
    check(prompt, caps, space, None)

    # An unresolved scratch comparison inside a sweep must yield or merge equivalent states.
    long = case(Board.from_strings("." * 22), ((0, 21),), "a")
    tasks = (TaskSpec("scratch guard", "prompt", "NW", (long,)),)
    caps = Caps((0, 0, 0, 0), 1, max_nodes=3, alphabet=frozenset("ab"))
    space = SearchSpace(max_writes=1, max_sweeps=1, max_guards=1, directions=("E",),
                        guard_tests=(LitEqTest,), write_arities=((1,),), practice_lengths=(2,),
                        time_budget=0.05)
    start = perf_counter()
    result = synthesize(tasks, caps, Prices(), space)
    assert perf_counter() - start < 0.3
    if result.solution is not None:
        assert verify(tasks, result.solution, caps, Prices(), space.practice_lengths)

    small = case(Board.from_strings("."), ((0, 0),), "a")
    tasks = (TaskSpec("wide window", "prompt", "NW", (small,)),)
    start = perf_counter()
    result = synthesize(tasks, Caps((0, 0, -250, 250), 1), Prices(),
                        SearchSpace(max_writes=1, max_guards=1, time_budget=0.001))
    assert not result.exhausted and perf_counter() - start < 0.05


def conditional_write_arities():
    tasks = (TaskSpec("guarded copy", "copy", "NW", tuple(
        case(Board.from_strings(row), ((0, 1), (0, 2)), answer)
        for row, answer in (("10.", "00"), ("1.1", "11"), ("001", "01"))
    )),)
    caps = Caps((0, 0, 0, 2), 2)
    prices = Prices()
    for arities in ((2,), ((2,),), ()):
        space = SearchSpace(max_writes=1, max_guards=1, guard_tests=(LitEqTest,),
                            write_arities=arities, inputs_first=False, track_distinct=True)
        start = perf_counter()
        result = synthesize(tasks, caps, prices, space)
        elapsed = perf_counter() - start
        verified = verify(tasks, result.solution, caps, prices)
        assert result.exhausted and verified and result.solution.J == F(331, 8), result
        print(f"  guarded copy arities={arities}, J={result.solution.J}, "
              f"exhausted={result.exhausted}, verified={verified}, nodes={result.nodes}, "
              f"{elapsed:.6f}s", flush=True)

    tasks = (TaskSpec("unary dispatch", "dispatch", "NW", tuple(
        case(Board.from_strings(bit + "."), ((0, 1),), bit) for bit in "01"
    )),)
    caps = Caps((0, 0, 0, 1), 1, max_nodes=3)
    space = SearchSpace(max_writes=2, max_steps=25, directions=("S",), max_guards=1,
                        guard_tests=(LitEqTest,), inputs_first=True, write_arities=(1,))
    start = perf_counter()
    result = synthesize(tasks, caps, prices, space)
    elapsed = perf_counter() - start
    verified = verify(tasks, result.solution, caps, prices)
    assert result.exhausted and verified and result.solution.J == F(129, 4), result
    print(f"  unary dispatch J={result.solution.J}, exhausted={result.exhausted}, "
          f"verified={verified}, nodes={result.nodes}, {elapsed:.6f}s", flush=True)


def preparation_budgets():
    dense = TaskSpec("large prompts", "dense", "NW", tuple(
        case(Board.from_strings("." + format(i, "09000b")), ((0, 0),), "1")
        for i in range(64)
    ))
    fill = TaskSpec("wide window fill", "fill", "NW", tuple(
        case(Board.from_strings("." * width), ((0, c) for c in range(width)), "1" * width)
        for width in (500, 501)
    ))
    space = SearchSpace(max_writes=1, write_arities=((1,),), node_budget=10, time_budget=0.01)
    prices = Prices()
    for task, caps, grammar in (
        (dense, Caps((0, 0, 0, 0), 1), space),
        (fill, Caps((0, 0, 0, 1999), 1), replace(
            space, max_sweeps=1, directions=("E",), practice_lengths=tuple(range(1, 21)))),
    ):
        start = perf_counter()
        result = synthesize((task,), caps, prices, grammar)
        elapsed = perf_counter() - start
        assert not result.exhausted and result.nodes <= 10 and elapsed < 0.05, (elapsed, result)
        if result.solution is not None:
            assert verify((task,), result.solution, caps, prices, grammar.practice_lengths)
        score = None if result.solution is None else result.solution.J
        print(f"  {task.name} J={score}, exhausted={result.exhausted}, nodes={result.nodes}, "
              f"{elapsed:.6f}s", flush=True)


def long_case_budgets():
    one = TaskSpec("one large prompt", "one", "NW", (
        case(Board.from_strings("." + "1" * 9000), ((0, 0),), "1"),
    ))
    caps = Caps((0, 0, 0, 0), 1)
    prices = Prices()
    space = SearchSpace(max_writes=1, write_arities=((1,),), node_budget=10, time_budget=0.01)
    start = perf_counter()
    result = synthesize((one,), caps, prices, space)
    elapsed = perf_counter() - start
    assert elapsed < 0.05 and result.nodes <= 10, (elapsed, result)
    assert verify((one,), result.solution, caps, prices), result
    print(f"  9000 occupied cells J={result.solution.J}, nodes={result.nodes}, {elapsed:.4f}s", flush=True)

    fill = TaskSpec("fill wide rows", "fill", "NW", tuple(
        case(Board.from_strings("." * width), ((0, c) for c in range(width)), "1" * width)
        for width in (500, 501)
    ))
    lengths = tuple(range(1, 21))
    space = SearchSpace(max_writes=1, max_sweeps=1, directions=("E",), write_arities=((1,),),
                        practice_lengths=lengths, time_budget=0.01)
    start = perf_counter()
    result = synthesize((fill,), caps, prices, space)
    elapsed = perf_counter() - start
    assert not result.exhausted and elapsed < 0.08, (elapsed, result)
    if result.solution is not None:
        assert verify((fill,), result.solution, caps, prices, lengths)
    score = None if result.solution is None else result.solution.J
    print(f"  wide synthesis J={score}, nodes={result.nodes}, {elapsed:.4f}s", flush=True)

    class Deadline(Exception):
        pass

    def check():
        if perf_counter() - start >= space.time_budget:
            raise Deadline

    block = (Sweep("E", True, (Write(((0, 0),), relation(("1",))),)),)
    for prompt in fill.cases:
        trace = run(block, prompt.board, fill.start_corner, caps)
        assert trace.error is None and prompt.accepts(trace.board)
    start = perf_counter()
    try:
        optimal_dag((fill,), {fill.signature: block}, caps, prices, lengths, _check_budget=check)
    except Deadline:
        elapsed = perf_counter() - start
        assert elapsed < 0.08, elapsed
        print(f"  wide replay and DAG interrupted in {elapsed:.4f}s", flush=True)
    else:
        raise AssertionError("wide DAG search did not observe the deadline")

    tall = TaskSpec("fill tall columns", "tall", "NW", tuple(
        case(Board.from_strings(".", *format(i, "09000b")), ((0, 0),), "1")
        for i in range(64)
    ))
    guarded = (Guard(BlankTest((0, 0)), (
        Write(((0, 0),), Relation.from_strings("1")),
    ), ()),)
    schedules = {tall.signature: guarded}
    start = perf_counter()
    try:
        optimal_dag((tall,), schedules, caps, prices, _check_budget=check)
    except Deadline:
        elapsed = perf_counter() - start
        assert elapsed < 0.03, elapsed
        print(f"  tall guarded replay interrupted in {elapsed:.4f}s", flush=True)
    else:
        raise AssertionError("tall guarded replay did not observe the deadline")
    solution = optimal_dag((tall,), schedules, caps, prices)
    assert solution.J == F(1841, 4) and verify((tall,), solution, caps, prices), solution


def port_budgets():
    caps = Caps((0, 0, 0, 19), 10)
    prices = Prices()
    space = SearchSpace(max_writes=1, write_arities=((10,),), node_budget=10)
    blank = TaskSpec("blank window", "blank", "NW", (
        case(Board.from_strings("." * 20), ((0, 19),), "1"),
    ))
    start = perf_counter()
    result = synthesize((blank,), caps, prices, space)
    elapsed = perf_counter() - start
    assert result.exhausted and result.solution is None and result.nodes <= 10
    assert elapsed < 0.02, elapsed
    print(f"  blank window nodes={result.nodes}, {elapsed:.4f}s", flush=True)

    dense = TaskSpec("ten-port parity", "dense", "NW", tuple(
        case(Board.from_strings("0" * 10 + bits + "."), ((0, 19),), str(bits.count("1") % 2))
        for bits in ("0" * 9, *("0" * i + "1" + "0" * (8 - i) for i in range(9)))
    ))
    start = perf_counter()
    result = synthesize((dense,), caps, prices, space)
    elapsed = perf_counter() - start
    assert result.nodes <= 10 and elapsed < 0.05, (result, elapsed)
    if result.solution is not None:
        assert verify((dense,), result.solution, caps, prices)
    print(f"  dense window nodes={result.nodes}, exhausted={result.exhausted}, {elapsed:.4f}s",
          flush=True)

    changing = TaskSpec("incompatible nine-port windows", "changing", "NW", (
        case(Board.from_strings("1" * 8 + ".."), ((0, 8), (0, 9)), ("1", None)),
        case(Board.from_strings("1" * 7 + ".1."), ((0, 7), (0, 9)), (None, "1")),
    ))
    caps = Caps((0, 0, 0, 9), 9)
    space = SearchSpace(max_writes=1, write_arities=((9,),), node_budget=30, time_budget=0.01)
    start = perf_counter()
    result = synthesize((changing,), caps, prices, space)
    elapsed = perf_counter() - start
    assert result.solution is None and result.nodes <= 30 and elapsed < 0.05, (result, elapsed)
    print(f"  incompatible windows nodes={result.nodes}, {elapsed:.4f}s", flush=True)


def terminal_exit():
    from mastery_dag.i5.synthesize import _forms, _schedules

    def exits(block):
        count = 0
        for i, op in enumerate(block):
            if isinstance(op, Exit):
                assert i == len(block) - 1, block
                count += 1
            elif isinstance(op, Guard):
                count += exits(op.then_block) + exits(op.else_block)
            elif isinstance(op, Sweep):
                count += exits(op.body)
        return count

    start = perf_counter()
    directions = ("E", "S")
    grammar = SearchSpace(max_writes=1, max_steps=1, max_sweeps=1, max_guards=1, allow_exits=True,
                          directions=directions, guard_tests=(BlankTest,), write_arities=((1,),),
                          node_budget=100)
    caps = Caps((0, 0, 0, 0), 1, max_nodes=5)
    prompt = case(Board.from_strings(".."), ((0, 0),), (None,))
    bare = tuple(block for block, _, _ in _forms(
        {1: ((1,),)}, 1, 1, 1, directions, (BlankTest((0, 0)),), 1, True, lambda: None, lambda: None
    ))
    residual = tuple(block for block in _schedules(
        (prompt,), "NW", caps, grammar, ((0, 0),), {1: Relation(frozenset(), 1)}, ("1",),
        lambda: None, lambda: None
    ) if isinstance(block, tuple))
    assert sum(map(exits, bare)) > 0 and sum(map(exits, residual)) > 0

    prefix = TaskSpec("fill to the first break", "prefix", "NW", tuple(
        case(Board.from_strings(row, "..."), ((1, 0), (1, 1), (1, 2)), output)
        for row, output in (("0.0", ("1", None, None)), ("000", ("1", "1", "1")))
    ))
    caps = Caps((0, 1, 0, 0), 1)
    result = synthesize((prefix,), caps, Prices(), grammar)
    elapsed = perf_counter() - start
    assert result.nodes <= 100 and elapsed < 0.1, (result, elapsed)
    if result.solution is not None:
        assert verify((prefix,), result.solution, caps, Prices())
        assert exits(result.solution.schedules[prefix.signature])
    print(f"  terminal exits across {len(bare)} control and {len(residual)} residual candidates, "
          f"nodes={result.nodes}, {elapsed:.4f}s", flush=True)
    start = perf_counter()
    result = synthesize((prefix,), caps, Prices(), replace(grammar, node_budget=750))
    elapsed = perf_counter() - start
    assert verify((prefix,), result.solution, caps, Prices()), result
    assert exits(result.solution.schedules[prefix.signature])
    print(f"  verified early stop J={result.solution.J}, nodes={result.nodes}, {elapsed:.4f}s", flush=True)


def guarded_exit():
    from mastery_dag.i5.synthesize import _forms, _rewrite, _schedules

    start = perf_counter()
    test = BlankTest((0, 0))
    exit_both = Guard(test, (Exit(),), (Exit(),))
    exits = (Guard(test, (Exit(),), ()), Guard(test, (), (Exit(),)))
    ports = ((0, 1),)
    write = Write(ports, relation(("1",)))
    dummy = Relation(frozenset(), 1)
    caps = Caps((0, 0, 0, 1), 1, max_nodes=5)
    grammar = SearchSpace(max_writes=1, max_sweeps=1, max_guards=1, directions=("S",),
                          allow_exits=True, guard_tests=(BlankTest,), write_arities=(1,))

    def noop():
        pass

    bare = set()
    for block, sites, _ in _forms({0: ((),), 1: (((1,),),)}, 0, 1, 1, ("S",),
                                  (test,), 1, True, noop, noop):
        bare.add(_rewrite(block, {id(site): Write(ports, dummy) for site in sites}))
    prompts = tuple(case(Board.from_strings(row), (), ()) for row in ("..", "0."))
    residual = {block for block in _schedules(
        prompts, "NW", caps, grammar, ((0, 0), (0, 1)), {1: dummy}, ("0", "1"), noop, noop
    ) if isinstance(block, tuple)}
    for candidates in (bare, residual):
        assert (Sweep("S", True, (exit_both,)),) in candidates
        for block in candidates:
            for op in block:
                if isinstance(op, Sweep) and exit_both in op.body:
                    assert op.body[-1] == exit_both, block
        for guard in exits:
            assert (Sweep("S", True, (guard, Write(ports, dummy))),) in candidates

    prices = Prices()
    scores = []
    for guard, answers in zip(exits, ((None, "1"), ("1", None))):
        tasks = (TaskSpec("conditional exit", "exit", "NW", tuple(
            case(prompt.board, ports, (answer,)) for prompt, answer in zip(prompts, answers)
        )),)
        block = (Sweep("S", True, (guard, write)),)
        solution = optimal_dag(tasks, {"exit": block}, caps, prices)
        assert verify(tasks, solution, caps, prices)
        scores.append(solution.J)
    print(f"  guarded exits across {len(bare)} control and {len(residual)} residual candidates, "
          f"both single-arm schedules verified with J={tuple(map(str, scores))}, "
          f"{perf_counter() - start:.6f}s", flush=True)


def global_practice_bridge():
    tasks = tuple(TaskSpec(bit, bit, "NW", (
        case(Board.from_strings(bit + ".."), ((0, 2),), bit),
    )) for bit in "01")
    caps = Caps((0, 0, 0, 2), 2)
    prices = Prices(s=60, gamma=0, H=F(17, 4))
    copy = relation(("00", "11"))
    block = (Write(((0, 0), (0, 1)), copy), Write(((0, 1), (0, 2)), copy))
    schedules = {task.signature: block for task in tasks}
    execution = joint_execution(tasks, schedules, caps)
    assert not execution.tasks["0"].facts & execution.tasks["1"].facts
    solution = optimal_dag(tasks, schedules, caps, prices)
    assert verify(tasks, solution, caps, prices) and solution.exact
    practice, = solution.practices
    assert solution.J == 232 and solution.edges == {(practice, "0"), (practice, "1")}

    # Exercise reuse must retain both prompts and check original ink outside the sampled window.
    prompts = tuple(case(Board.from_strings("0.." + mark), ((0, 2), (0, 3)), "0" + mark)
                    for mark in "ab")
    extended = (replace(tasks[0], cases=prompts),)
    block = tuple(replace(op, relation=relation(("00",))) for op in block)
    candidate = optimal_dag(extended, {"0": block}, caps, prices)
    assert verify(extended, candidate, caps, prices)
    replay = joint_execution(extended, candidate.schedules, caps)
    assert replay.ticks == sum(run(block, p.board, "NW", caps).ticks for p in prompts)
    assert len(replay.tasks["0"].exercises) == 2
    wrong = (replace(extended[0], cases=(prompts[0], replace(prompts[1], expected=("0", "a")))),)
    assert not verify(wrong, candidate, caps, prices)

    tasks = tuple(TaskSpec(name, name, "NW", (
        case(Board.from_strings(board), ((0, 1), (0, 4)), "11"),
    )) for name, board in (("A", "1.0.."), ("B", "2.1..")))
    caps = Caps((0, 0, 0, 4), 2)
    prices = Prices(H=F(17, 4))
    space = SearchSpace(max_writes=2, write_arities=((2, 2),), inputs_first=True, node_budget=100)
    start = perf_counter()
    result = synthesize(tasks, caps, prices, space)
    elapsed = perf_counter() - start
    solution = result.solution
    assert verify(tasks, solution, caps, prices), result
    assert solution.J == F(415, 8) and result.nodes <= 100
    practice = ("action", relation(("11",)), 1)
    assert solution.practices == {practice}
    assert solution.edges == {(practice, task.signature) for task in tasks}
    print(f"  shared prompt practice J={solution.J}, edges={len(solution.edges)}, "
          f"nodes={result.nodes}, {elapsed:.4f}s", flush=True)


def sharing_without_practice():
    from mastery_dag.i5.dag import _dag_search
    from mastery_dag.i5.synthesize import _negotiate

    prompt = case(Board.from_strings("1.1"), ((0, 1),), "1")
    tasks = tuple(TaskSpec(sig, sig, "NW", (prompt,)) for sig in ("left", "right"))
    caps = Caps((0, 0, 0, 2), 2)
    prices = Prices(e=0)
    table = relation(("11",))
    blocks = tuple((Write(((0, col), (0, 1)), table),) for col in (0, 2))
    options = {
        task.signature: [(block, frozenset({table}),
                          joint_execution((task,), {task.signature: block}, caps, ()))
                         for block in order]
        for task, order in zip(tasks, (blocks, blocks[::-1]))
    }
    scores = []

    def score(schedules):
        solution = yield from _dag_search(tasks, schedules, caps, prices, ())
        if solution is not None:
            scores.append(solution)
        return solution

    start = perf_counter()
    for _ in _negotiate(options, prices, score, lambda: None):
        pass
    solution = min(scores, key=lambda item: item.J)
    assert verify(tasks, solution, caps, prices, ())
    assert scores[0].J == F(253, 8) and solution.J == F(949, 32)
    assert len(solution.edges) == 1
    print(f"  task transfer J={solution.J}, initial J={scores[0].J}, "
          f"{perf_counter() - start:.4f}s", flush=True)


def main():
    for check in (copy_rectangles, binary_multiplication, control_and_failures, demo_a,
                  three_way_comparison, scoring, demo_b, demo_c, parity_sweep, guarded_sweep,
                  synthesis_boundaries, practice_budget, deep_schedule, delayed_ports,
                  profile_fitting, incompatible_sharing, mixed_sharing, motion_sharing,
                  sweep_sharing, unary_search_budgets, directional_and_control_limits,
                  residual_grammar, conditional_write_arities, preparation_budgets,
                  long_case_budgets, port_budgets, terminal_exit, guarded_exit,
                  global_practice_bridge, sharing_without_practice):
        check()
        print(f"{check.__name__} passed", flush=True)


if __name__ == "__main__":
    main()
