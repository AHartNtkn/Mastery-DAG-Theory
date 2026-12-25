"""Executable verification of the I5 board, pricing, and synthesis model."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product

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


def main():
    for check in (copy_rectangles, binary_multiplication, control_and_failures, demo_a,
                  three_way_comparison, scoring, demo_b, demo_c, parity_sweep, guarded_sweep,
                  synthesis_boundaries, practice_budget, deep_schedule):
        check()
        print(f"{check.__name__} passed", flush=True)


if __name__ == "__main__":
    main()
