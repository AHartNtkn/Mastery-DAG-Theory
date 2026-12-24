"""Audited G2 replay counterexamples and high-fan-in scheduling fixture."""

from dataclasses import replace
from fractions import Fraction
from itertools import permutations
from time import perf_counter
from unittest.mock import patch

from ortools.sat.python import cp_model

from mastery_dag.apex import discovery, linkage, practice, solver
from mastery_dag.apex import synthesis
from mastery_dag.c123 import c1, c2

OP, I, L = c2.Op, c2.ins, c2.Lit
R = tuple(map(c2.Reg, range(c2.DATA_WORDS)))
M, C = linkage.Module, linkage.CodeRef
EMPTY = c1.EMPTY_SLOTS
RETURN = I(OP.RETURN, R[15])
STOP = I(OP.STOP, R[0])


def call(name):
    return I(OP.CALL, R[15], C(name))


def checker(code, *modules, accepts=lambda *_: True):
    image = linkage.link((M("driver", code), *modules), entry=C("driver"))
    contracts = {m.name: practice.CallContract(m, accepts) for m in modules}
    return practice.checked_factors(image, contracts)


def graph(labels, children=()):
    links = tuple((child, *EMPTY[1:]) for child in children)
    return c1.Incidence(labels, links + (EMPTY,) * (len(labels) - len(links)), (0,))


def compare_capture(factors, raw, limits=c2.Limits(), *, law_calls=None):
    opts = dict(head="driver", binding=(), accepts=lambda *_: True,
                factors=factors, latch_counts=True)
    machine = factors.machine(limits)
    baseline = practice.capture(machine, raw, **opts)
    with patch.object(c2, "Tick", side_effect=AssertionError("streaming emitted a Tick")):
        cold = practice.capture(machine, raw, **opts, keep_trace=False)
        before = len(law_calls) if law_calls is not None else None
        warm = practice.capture(machine, raw, **opts, keep_trace=False)
        if law_calls is not None:
            assert len(law_calls) == before
        meter, _ = factors.verify(raw, limits, collect=False)
    for actual in (cold, warm):
        assert actual.replay == replace(baseline.replay, trace=(), final_paper=None)
        assert tuple(actual.keys) == tuple(baseline.keys)
        assert actual.measures == baseline.measures
        assert actual.probe_ticks == baseline.probe_ticks
        assert actual.invocations == baseline.invocations
    assert meter == warm.replay
    return baseline, warm


def rejects(factors, raw, limits, reason):
    for collect in (True, False):
        try:
            factors.verify(raw, limits, collect=collect)
        except ValueError as error:
            assert reason in str(error), error
        else:
            raise AssertionError(f"Accepted invalid replay with {reason}")


def verify_witness_checkpoints():
    table = c2.Table(6, 6, (((8, 8), (9, 9), (10, 10)),))
    image = c2.Image((
        I(OP.ALLOC, R[0], L(6)), I(OP.ALLOC, R[4], L(7)), I(OP.LINK, R[0], 0, R[4]),
        I(OP.COPY, R[1], L(6)), I(OP.PROBE, 0, R[1], L(6), R[2], R[3]),
        I(OP.EQ, R[2], L(8), 10),
        I(OP.RELABEL, R[4], L(3)), I(OP.LINK, R[0], 0, L(None)),
        I(OP.ALLOC, R[5], L(4)), STOP,
        I(OP.RELABEL, R[4], L(8)), I(OP.ALLOC, R[5], L(9)), I(OP.LINK, R[4], 0, R[5]),
        I(OP.PROBE, 0, R[1], L(7), R[2], R[3]), I(OP.EQ, R[2], L(9), 16), STOP,
        I(OP.RELABEL, R[4], L(10)), I(OP.LINK, R[0], 0, R[5]),
        I(OP.PROBE, 0, R[1], L(8), R[2], R[3]), I(OP.EQ, R[2], L(10), 22),
        I(OP.RELABEL, R[5], L(11)), STOP, STOP,
    ), (table,))
    machine = c2.Machine(image)
    raw = graph((6,))
    opts = dict(head=0, binding=0, accepts=lambda *_: True)
    traced = practice.capture(machine, raw, **opts)
    traced = replace(traced, clock=traced.ticks)
    compact = practice.capture(machine, raw, **opts, keep_trace=False, clock=traced.ticks)
    first, middle, last = compact.probe_ticks
    checkpoints = practice._MissCheckpoints(compact)
    for key in (last, first, middle, first, last, middle):
        _, number = compact.probe_ticks[key][-1]
        assert checkpoints.replay(key) == practice.perturb(compact, key, number, None)

    frozen = practice.freeze((compact, replace(compact, measures={"ticks": 99})), probe_fuel=1)
    with patch.object(practice._MissCheckpoints, "replay", autospec=True,
                      side_effect=practice._MissCheckpoints.replay) as replay:
        assert middle in frozen.witnesses[0] and middle in frozen.witnesses[0]
        assert replay.call_count == 1
        expected = dict(practice._probe_witnesses(traced, 1, {}))
        assert {key: (w.tick, w.replacement) for key, w in frozen.witnesses[0].items()} == expected
        assert replay.call_count == 3


def verify_replay_safety():
    leaf = M("leaf", (
        I(OP.ALLOC, R[1], L(5)), I(OP.LINK, R[1], 0, R[0]),
        I(OP.LINK, R[1], 0, L(None)), I(OP.COPY, R[0], R[1]), RETURN,
    ))
    factors = checker((
        I(OP.READ, R[1], R[0]), I(OP.EQ, R[1], L(6), 3),
        I(OP.ALLOC, R[0], L(6)), call("leaf"), STOP,
    ), leaf)
    replay, _ = factors.verify(graph((7,)), collect=False)
    assert replay.submission.labels == (5,)
    assert factors.machine(c2.Limits()).run(graph((6,))).reason == "invalid paper link"
    rejects(factors, graph((6,)), c2.Limits(), "invalid paper link")

    parent = M("parent", (
        I(OP.COPY, R[14], R[15]), I(OP.FOLLOW, R[0], R[0], 0),
        call("leaf"), I(OP.COPY, R[15], R[14]), RETURN,
    ))
    leaf = M("leaf", (
        I(OP.FOLLOW, R[1], R[0], 0), I(OP.READ, R[1], R[1]),
        I(OP.ALLOC, R[0], R[1]), RETURN,
    ))
    factors = checker((call("parent"), STOP), parent, leaf)
    compare_capture(factors, graph((7, 6, 7), (1, 2, 1)))
    rejects(factors, graph((7, 6), (1, 0)), c2.Limits(), "envelope tag")

    factors = checker((
        I(OP.ALLOC, R[10], L(6)), I(OP.ALLOC, R[11], L(7)),
        I(OP.LINK, R[10], 0, R[11]), I(OP.COPY, R[0], R[10]), call("leaf"),
        I(OP.READ, R[12], R[0]), I(OP.EQ, R[12], L(8), 9),
        I(OP.RELABEL, R[11], L(8)), I(OP.JUMP, 3), STOP,
    ), leaf)
    traced, _ = compare_capture(factors, graph((6,)))
    assert traced.replay.submission.labels == (8,) and traced.replay.paper == 4

    table = c2.Table(6, 6, (((6, 7),),))
    leaf = M("leaf", (
        I(OP.COPY, R[1], L(6)), I(OP.PROBE, 0, R[1], L(6), R[2], R[3]),
        I(OP.EQ, R[2], L(6), 5), I(OP.ALLOC, R[0], L(7)), RETURN,
        I(OP.ALLOC, R[0], L(6)), RETURN,
    ), (table,))
    factors = checker((
        I(OP.READ, R[14], R[0]), I(OP.FOLLOW, R[0], R[0], 0), call("leaf"),
        I(OP.EQ, R[14], L(7), 5), I(OP.ALLOC, R[0], L(6)), STOP,
    ), leaf)
    # The same activation is observed in both executions, but its output is
    # deliberately ignored by one of the callers.
    rows = [compare_capture(factors, graph((tag, 6), (1,))) for tag in (6, 7)]
    for index, (traced, compact) in enumerate(rows):
        key, = compact.probe_ticks
        (tick, occurrence), = compact.probe_ticks[key]
        alternate = practice.perturb(traced, key, occurrence, None)
        assert (alternate.submission != traced.replay.submission) == bool(index)
        expected = {key: (tick, None)} if index else {}
        assert dict(practice._probe_witnesses(compact, 1, {})) == expected

    child = M("leaf", (
        I(OP.ALLOC, R[1], L(9)), *leaf.code[:2], I(OP.ALLOC, R[0], R[2]),
        I(OP.ALLOC, R[1], L(8)), I(OP.ALLOC, R[2], L(7)),
        I(OP.LINK, R[0], 0, R[2]), I(OP.LINK, R[0], 1, R[2]),
        I(OP.ALLOC, R[1], L(10)), RETURN,
    ), (table,))
    parent = M("parent", (
        I(OP.COPY, R[14], R[15]), call("leaf"),
        I(OP.COPY, R[15], R[14]), RETURN,
    ))
    law_calls = []

    def observe_law(argument, answer):
        law_calls.append((argument, answer))
        return True

    factors = checker((
        I(OP.COPY, R[10], R[0]), I(OP.COPY, R[11], L(0)),
        I(OP.COPY, R[0], R[10]), call("parent"),
        I(OP.EQ, R[11], L(1), 7), I(OP.COPY, R[11], L(1)), I(OP.JUMP, 2), STOP,
    ), parent, child, accepts=observe_law)
    raw = graph((6,))
    traced, compact = compare_capture(factors, raw, law_calls=law_calls)
    assert compact.replay.paper == 10 and compact.replay.root == 7
    expected = c1.Incidence((6, 7), ((1, 1, *EMPTY[2:]), EMPTY), (0,))
    assert compact.replay.submission == expected
    assert len(compact.invocations) == 4
    assert len(next(iter(compact.probe_ticks.values()))) == 2
    exact = c2.Limits(ticks=traced.ticks, paper=traced.replay.paper)
    compare_capture(factors, raw, exact)
    rejects(factors, raw, replace(exact, ticks=exact.ticks - 1), "tick limit")
    rejects(factors, raw, replace(exact, ticks=compact.invocations[-1].stop - 1), "tick limit")
    rejects(factors, raw, replace(exact, paper=exact.paper - 1), "paper limit")

    # Compare offline compilation against naive tick donors on the same evidence.
    freezes = tuple(practice.freeze(records, probe_fuel=1) for records in zip(*rows, strict=True))
    baseline, streamed = freezes
    assert baseline.stages == streamed.stages and baseline.references == streamed.references
    assert baseline.witnesses[1] and streamed.witnesses[1] == baseline.witnesses[1]
    active = frozenset(baseline.records)
    for label, stage in baseline.stages.items():
        for record in stage.members:
            assert streamed.guarded_histogram(label, record, active) == practice.aggregate(
                baseline.raw_donors(label, record, active))
    verify_witness_checkpoints()
    print("G2 replay safety, meter boundaries, and context-sensitive MISS witnesses passed",
          flush=True)


def verify_fitted_identity():
    def accepts(_, answer):
        return answer == graph((6,))

    requests = tuple(discovery.Request((graph((tag,)),), accepts) for tag in (70, 71))
    leaves = tuple(synthesis.Candidate(
        0, name, M(name, (I(OP.ALLOC, R[0], L(6)), RETURN)), (), frozenset({0}),
    ) for name in ("a", "b"))

    def discover(candidates):
        def emit(problems, certify):
            problem, = problems
            for candidate in candidates:
                assert certify(problem, candidate)

        with patch.object(synthesis, "synthesize", emit):
            routes = discovery.discover_routes(requests[0])
        first, second = routes
        assert first.image.canonical_bytes == second.image.canonical_bytes
        return routes

    routes = discover(leaves)
    wrappers = tuple(synthesis.Candidate(0, leaf.description, M("wrapper", (
        I(OP.COPY, R[14], R[15]), call(leaf.module.name), I(OP.COPY, R[15], R[14]), RETURN,
    )), (leaf,), frozenset({0, 14, 15})) for leaf in leaves)
    first, second = discover(wrappers)
    assert first.entry == second.entry and first.contracts[1:] != second.contracts[1:]

    for index, shared in enumerate(routes):
        catalogue = discovery.build_catalogue(requests, partitions={
            70: tuple({70: route} for route in routes), 71: ({71: shared},),
        })
        for faithful in (False, True):
            oracle = solver.brute_force(catalogue, faithful=faithful)
            result = solver.solve(catalogue, faithful=faithful)
            assert {schedules for schedules, _, _ in oracle.minimizers} == {((70, index), (71, 0))}
            assert result.status == "OPTIMAL" and result.design.schedules == ((70, index), (71, 0))
            assert result.objective == result.lower_bound == oracle.objective == 2419
            _, master = solver._make_search(catalogue, faithful, cp_model)
            assert master.competitive_switches(cp_model, result.objective, lambda: None) == (
                frozenset({(70, index)}), frozenset({(71, 0)}),
            )
    print("G2 fitted identities preserve both byte-identical sharing optima", flush=True)


SLOTS = (0, 1, 3, 4, 5, 6, 7)
PORTS = tuple(permutations(range(4), 3))


def edges(ids):
    result = list(EMPTY)
    for slot, child in zip(SLOTS, ids):
        result[slot] = child
    return tuple(result)


def units(block, alternative):
    if block < 63:
        return ((block // 7, alternative),)
    return tuple(((block + j) % 9, j % 2) for j in range(6))


def unit(kind, alternative):
    code = [I(OP.ALLOC, R[1], L(90 + kind))]
    order = reversed(range(3)) if alternative else range(3)
    for j in order:
        code.extend((
            I(OP.FOLLOW, R[2], R[0], SLOTS[PORTS[kind][j]]),
            I(OP.READ, R[2], R[2]), I(OP.ALLOC, R[2], R[2]),
            I(OP.LINK, R[1], SLOTS[j], R[2]),
        ))
    return M(f"f{kind}{alternative}", (*code, I(OP.COPY, R[0], R[1]), RETURN))


def route(block, alternative):
    callees = tuple(unit(*pair) for pair in units(block, alternative))
    controller = block >= 63
    code = [I(OP.COPY, R[5], R[0]), I(OP.ALLOC, R[4], L(block))] if controller else []
    for j, module in enumerate(callees):
        if j:
            code.append(I(OP.COPY, R[0], R[5]))
        code.append(call(module.name))
        if controller:
            code.append(I(OP.LINK, R[4], SLOTS[j], R[0]))
    if controller:
        code.extend((I(OP.FOLLOW, R[6], R[5], SLOTS[4]), I(OP.FOLLOW, R[7], R[4], SLOTS[6])))
        start = C(str(block), len(code))
        code.extend((
            I(OP.READ, R[8], R[6]), I(OP.ALLOC, R[8], R[8]), I(OP.LINK, R[8], 2, R[7]),
            I(OP.COPY, R[7], R[8]), I(OP.FOLLOW, R[6], R[6], 2),
            I(OP.NE, R[6], L(None), start), I(OP.LINK, R[4], SLOTS[6], R[7]),
        ))
    code.append(I(OP.STOP, R[4 if controller else 0]))
    return M(str(block), tuple(code)), *callees


def spine(start, size):
    return tuple((*EMPTY[:2], start + j, *EMPTY[3:]) for j in range(1, size)) + (EMPTY,)


def fixture_prompt(block, index):
    inputs = tuple((block + j * 3 + index * 5) % 17 for j in range(4))
    raw = c1.Incidence((block, *inputs), (edges(range(1, 5)), *((EMPTY,) * 4)), (0,))
    operations = units(block, 0)
    roots = tuple(90 + kind for kind, _ in operations)
    children = tuple(inputs[j] for kind, _ in operations for j in PORTS[kind])
    if block < 63:
        answer = c1.Incidence((*roots, *children), (edges(range(1, 4)), EMPTY, EMPTY, EMPTY), (0,))
    else:
        size = (1, 2, 4, 7, 10, 23)[index]
        tail = tuple((block + j) % 17 for j in range(size))
        raw = c1.Incidence((*raw.labels, *tail), (edges(range(1, 6)), *raw.links[1:],
                                                *spine(5, size)), (0,))
        rows = tuple(edges(range(7 + 3 * j, 10 + 3 * j)) for j in range(6))
        answer = c1.Incidence((block, *roots, *children, *reversed(tail)),
                              (edges((*range(1, 7), 25)), *rows, *((EMPTY,) * 18),
                               *spine(25, size)), (0,))
    return raw, practice.raw_key(answer)


def high_fanin_catalogue():
    refs = {j: C(str(j)) for j in range(72)}
    router = discovery.dispatch_module("router", refs.items())

    def install(modules):
        return linkage.link((router, *modules), entry=C(router.name),
                            router=(router.name,), entries=refs.values())

    def installed(chosen):
        return install(a.payload for row in chosen for a in row.atoms if a.kind == "code")

    def law(kind, argument, answer):
        children = tuple(argument.links[0][SLOTS[j]] for j in PORTS[kind])
        expected = c1.Incidence((90 + kind, *(argument.labels[j] for j in children)),
                                (edges(range(1, 4)), EMPTY, EMPTY, EMPTY), (0,))
        return answer == expected

    records, blocks, site_maps, representatives = [], [], [], {}
    for block, entry in refs.items():
        schedules = []
        for alternative in range(2 if block < 63 else 1):
            modules = route(block, alternative)
            image = install((*modules, *(M(str(j), (I(OP.FAIL),)) for j in refs if j != block)))
            operations = units(block, alternative)
            factors = practice.checked_factors(image, {
                module.name: practice.CallContract(module, lambda x, y, k=kind: law(k, x, y))
                for module, (kind, _) in zip(modules[1:], operations, strict=True)
            })
            first = len(records)
            for index in range(6):
                raw, answer = fixture_prompt(block, index)
                extraction = discovery.infer_head(image.image, raw, entry=image.addresses[entry])
                record = practice.capture(image.machine(), raw, head=extraction.head,
                                          binding=extraction.binding(raw), factors=factors,
                                          accepts=lambda _, output: output == answer)
                assert len(record.invocations) == len(operations)
                if block < 63:
                    public = representatives.setdefault(operations[0], extraction)
                    assert public.head == extraction.head
                else:
                    donated = []
                    for invocation, pair in zip(record.invocations, operations, strict=True):
                        public = representatives[pair]
                        prompt = replace(raw, labels=(public.tag, *raw.labels[1:]))
                        assert invocation.stop - invocation.start == 16
                        donated.append(replace(invocation, head=public.head, binding=public.binding(prompt)))
                    record = replace(record, invocations=tuple(donated))
                records.append(record)
                site_maps.append(image.sites)
            schedules.append(solver.Schedule((block, alternative), range(first, len(records)),
                                             linkage.module_atoms((router, *modules)),
                                             (image.footprint_atoms(entry),)))
        blocks.append(solver.Block(block, tuple(schedules)))
    return solver.Catalogue(practice.freeze(records), tuple(blocks), solver.Parameters(H=210),
                            link=installed), site_maps


def verify_high_fanin():
    catalogue, site_maps = high_fanin_catalogue()
    assert len(catalogue.practice.records) == 810
    assert len(catalogue.practice.stages) == 76
    start = perf_counter()
    result = solver.solve(catalogue, time_limit=15)
    elapsed = perf_counter() - start
    assert result.status == "OPTIMAL", result
    assert result.objective == result.lower_bound == Fraction(1262587, 10), result
    design = result.design
    assert (design.bits, len(design.stages), len(design.order)) == (25760, 27, 63)
    solver.verify(catalogue, design)
    chosen = tuple(by_block.schedules[alternative] for by_block, (_, alternative)
                   in zip(catalogue.blocks, design.schedules, strict=True))
    linked = catalogue.link(chosen)
    linked.verify_relocation()
    decoded = linkage.BinaryImage.from_bytes(linked.image.canonical_bytes)
    assert decoded == linked.image
    machine = replace(linked, image=decoded).machine()
    assert len(design.active_records) == 432
    for i in design.active_records:
        record = catalogue.practice.records[i]
        replay = machine.run(record.raw, trace=True)
        assert replay.reason is None and replay.submission == record.replay.submission
        assert [linked.sites[tick.pc] for tick in replay.trace] == [
            site_maps[i][tick.pc] for tick in record.replay.trace]
    print(f"G2 72-block optimum {result.objective} in {elapsed:.3f} s "
          f"({result.compile_seconds:.3f} compile, {result.solve_seconds:.3f} solve), "
          f"{len(design.covers)} covers and {len(design.order)} strict pairs, "
          f"independent binary replay in {perf_counter() - start - elapsed:.3f} s", flush=True)
