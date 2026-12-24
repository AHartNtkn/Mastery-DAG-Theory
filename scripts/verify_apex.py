"""Verify Apex linkage, synthesis, invocation checking, and exact optimization."""

from contextlib import nullcontext
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from struct import pack_into, unpack_from
import sys
from time import perf_counter
from unittest.mock import patch

from mastery_dag.apex import discovery, linkage, practice, solver
from mastery_dag.c123 import c1, c2, c3b
from reference_grade4 import grade4_c1 as grade4

from apex_call_cases import verify_calls
from apex_control_cases import (verify_composed_synthesis, verify_sequence_recognition,
                                verify_symbolic_staging, verify_symbolic_synthesis,
                                verify_word_spans)
from apex_evidence import requests
from apex_g2_cases import verify_fitted_identity, verify_high_fanin, verify_replay_safety
from apex_local_cases import verify_polynomial_local_bound

LIMITS = c2.Limits(attention=20, paper=192, ticks=10_000, bits=32_768)
PARAMETERS = solver.Parameters(H=145, eta=Fraction(1, 10), rho=0, c=100, gamma=1,
                               kappa=2, assessment_weight=1500, order_weight=1, ell=32768)
OP = c2.Op
R = tuple(map(c2.Reg, range(c2.DATA_WORDS)))


def binary_accounting(image):
    c, d, k, vp = image.counts
    assert image.bits == len(image.canonical_bytes) * 8 == 64 + 32 * c + 64 * d + 16 * (k + vp)
    assert linkage.BinaryImage.from_bytes(image.canonical_bytes) == image


def verify_binary():
    tables = tuple(c2.Table(0, 0, tuple(
        tuple(None if column == 15 else (row, table) for column in range(16))
        for row in range(16)
    )) for table in range(16))
    atom = linkage.Module("wide-table", (c2.ins(OP.PROBE, 15, R[1], c2.Lit(0), R[2], R[3]),
                                         c2.ins(OP.FAIL)), tables)
    install = linkage.link((atom,), entry=linkage.CodeRef(atom.name), local_limit=100_000)
    image = install.image
    assert image.counts == (2, 16, 4096, 256)
    descriptor_start = 8 + 4 * len(image.code)
    assert unpack_from(">Q", image.canonical_bytes, descriptor_start + 15 * 8)[0] & 0xFFFF == 3840
    assert image.bits == sum(part.bits for part in install.atoms)
    binary_accounting(image)
    corrupt = bytearray(image.canonical_bytes)
    pack_into(">Q", corrupt, descriptor_start + 15 * 8, 0xFFFF)
    try:
        linkage.BinaryImage.from_bytes(bytes(corrupt))
    except ValueError:
        pass
    else:
        raise AssertionError("out-of-range descriptor rectangle decoded")

    high = linkage.CodeRef("high", 16_379)
    entry = linkage.Module("entry", (c2.ins(OP.JUMP, high),))
    code = (c2.ins(OP.FAIL),) * 16_379 + (
        c2.ins(OP.CALL, R[15], 16_381), c2.ins(OP.STOP, R[1]),
        c2.ins(OP.ALLOC, R[1], c2.Lit(7)), c2.ins(OP.RETURN, R[15]),
    )
    target = linkage.Module("high", code)
    wide = linkage.link((target, entry), entry=linkage.CodeRef(entry.name), local_limit=600_000)
    assert wide.image.counts[0] == 16_384 and wide.image.code[0].args == (16_380,)
    binary_accounting(wide.image)
    raw = c1.render_words(20, ((1,), (2,)))

    entry = linkage.Module("entry", (c2.ins(OP.CALL, R[15], linkage.CodeRef("leaf", 1)),
                                     c2.ins(OP.STOP, R[1])))
    leaf = linkage.Module("leaf", (c2.ins(OP.FAIL), c2.ins(OP.ALLOC, R[1], c2.Lit(7)),
                                   c2.ins(OP.RETURN, R[15])))
    install = linkage.link((leaf, entry), entry=linkage.CodeRef(entry.name))
    replay = install.machine(LIMITS).run(raw, trace=True)
    assert replay.output == (7,) and replay.ticks == 4 and replay.reason is None

    for body_name, test_name in (("a", "z"), ("z", "a")):
        entry = linkage.Module("entry", (c2.ins(OP.COPY, R[2], c2.Lit(0)),
                                         c2.ins(OP.JUMP, linkage.CodeRef(test_name))))
        test = linkage.Module(test_name, (
            c2.ins(OP.EQ, R[2], c2.Lit(1), 2),
            c2.ins(OP.JUMP, linkage.CodeRef(body_name)),
            c2.ins(OP.ALLOC, R[1], c2.Lit(7)),
            c2.ins(OP.STOP, R[1]),
        ))
        body = linkage.Module(body_name, (c2.ins(OP.COPY, R[2], c2.Lit(1)),
                                          c2.ins(OP.JUMP, linkage.CodeRef(test_name))))
        linked = linkage.link((entry, test, body), entry=linkage.CodeRef("entry"))
        record = practice.capture(linked.machine(LIMITS), raw, head="loop", binding=(),
                                  accepts=lambda raw, result: result == replay.submission)
        assert record.measures == {"ticks": 9, "cells": 1, "loop-trips": 1, "probe-cells": 0}


def schedule(key, entries, install):
    return solver.Schedule(key, tuple(entries), install.atoms, tuple(
        install.footprint_atoms(entry) for entry in install.entry_footprints
    ))


def oracle_slice():
    add = grade4.BY_NAME["add"]
    original = linkage.Module.from_image("add", c3b.prepare_add().image)
    dispatch = linkage.Module("dispatch", (c2.ins(OP.JUMP, linkage.CodeRef(original.name)),))
    direct = linkage.link((original,), entry=linkage.CodeRef(original.name))
    indirect = linkage.link((original, dispatch), entry=linkage.CodeRef(dispatch.name))
    rows = (add.raw(7, 8), add.raw(675_432, 1_284_567))
    records = []
    choices = {}
    for name, install in (("direct", direct), ("indirect", indirect)):
        indices = []
        machine = install.machine(LIMITS)
        for raw in rows:
            extracted = discovery.infer_head(install.image, raw)
            indices.append(len(records))
            records.append(practice.capture(machine, raw, head=extracted.head,
                                            binding=extracted.binding(raw),
                                            accepts=add.accepts, sites=install.sites))
        choices[name] = schedule(name, indices, install), install
    frozen = practice.freeze(records)
    exposure = (
        solver.Question(Fraction(3, 2), (
            solver.Stratum(Fraction(1, 3), ((practice.raw_key(rows[0]), 1),)),
            solver.Stratum(Fraction(2, 3), ((practice.raw_key(rows[1]), 1),)),
        )),
        solver.Question(Fraction(1, 4), (
            solver.Stratum(1, ((practice.raw_key(rows[0]), 1),)),
        )),
    )
    catalogue = solver.Catalogue(frozen, (
        solver.Block("all", tuple(choice for choice, _ in choices.values())),
    ), replace(PARAMETERS, rho=Fraction(1, 3), c=30, gamma=2),
        solver.Population(exposure), link=lambda selected: choices[selected[0].key][1])
    for ceiling in (PARAMETERS.H, 300, 1):
        current = replace(catalogue, parameters=replace(catalogue.parameters, H=ceiling))
        for faithful in (False, True):
            exact = solver.solve(current, faithful=faithful)
            oracle = solver.brute_force(current, faithful=faithful)
            assert exact.objective == oracle.objective
            if ceiling == 1:
                assert exact.status == "INFEASIBLE" and not oracle.minimizers
                continue
            design = exact.design
            assert exact.status == "OPTIMAL" and design is not None
            signature = design.schedules, design.stages, design.covers
            assert oracle.minimizers == {signature}
            assert design == solver.certify(current, *signature, faithful=faithful)
            solver.verify(current, design, faithful=faithful)
            assert design.schedules == ("direct",) and len(design.covers) == (ceiling == PARAMETERS.H)
            try:
                solver.verify(current, replace(design, objective=design.objective + 1), faithful=faithful)
            except ValueError:
                pass
            else:
                raise AssertionError("verifier accepted an incorrect exact objective")

    # Large, switch-dependent deployment coefficients require the binary master objective.
    wide = replace(catalogue, parameters=replace(catalogue.parameters, H=300),
                   population=solver.Population((replace(exposure[0], exposure=2**62 + 1), exposure[1])))
    for faithful in (False, True):
        exact = solver.solve(wide, faithful=faithful)
        oracle = solver.brute_force(wide, faithful=faithful)
        design = exact.design
        assert exact.status == "OPTIMAL" and design.objective == oracle.objective
        assert oracle.minimizers == {(design.schedules, design.stages, design.covers)}


def tick_fixture():
    module = linkage.Module("fixture", (c2.ins(OP.ALLOC, R[1], c2.Lit(7)), c2.ins(OP.STOP, R[1])))
    install = linkage.link((module,), entry=linkage.CodeRef(module.name))
    machine = install.machine(LIMITS)
    records = []

    def add(head, ticks, *calls, binding=None, measure=None, keys=None, same_prompt=None):
        i = len(records)
        raw = (c1.render_words(20, ((i // 10, i % 10), (1,)))
               if same_prompt is None else records[same_prompt].raw)
        if keys is None:
            keys = tuple(("step", (i, tick), None) for tick in range(ticks))
        records.append(practice.TraceRecord(
            raw, head, binding, replace(machine.run(raw), ticks=ticks), keys,
            {"scope": ticks if measure is None else measure},
            tuple(practice.Invocation(*call) for call in calls), machine, {}, LIMITS.ticks,
        ))
        return i

    def catalogue(*, choices=None, **parameters):
        frozen = practice.freeze(records)
        if choices is None:
            choices = {"fixture": frozen.records}
        return solver.Catalogue(frozen, (
            solver.Block("all", tuple(schedule(key, rows, install) for key, rows in choices.items())),
        ), replace(PARAMETERS, **parameters))

    return add, catalogue


def verify_nonlocal_stage_dominance():
    # Hold execution discovery fixed and test the solver on explicit tick donors.
    add, catalogue = tick_fixture()
    add("R", 1, binding="r")
    add("R", 7, ("T", None, 0, 2), ("X", None, 2, 4))
    add("S", 1, binding="s")
    add("S", 6, ("T", None, 0, 2))
    add("T", 4, ("R", "r", 0, 1))
    add("T", 4, ("S", "s", 0, 1))
    add("X", 1)
    for i in range(4):
        add(f"U{i}", 5, ("R", "r", 0, 1))

    # With s, r can precede R through T and teach U before R. Without s,
    # T is still ready but cannot distinguish holding r by itself.
    current = catalogue(H=4, assessment_weight=1, order_weight=10, gamma=0)
    for faithful, expected in ((False, 469), (True, 486)):
        exact = solver.solve(current, faithful=faithful)
        oracle = solver.brute_force(current, faithful=faithful)
        design = exact.design
        assert exact.status == "OPTIMAL" and design is not None
        assert design.objective == oracle.objective == expected
        assert oracle.minimizers == {(design.schedules, design.stages, design.covers)}
        solver.verify(current, design, faithful=faithful)


def verify_batch_stage_dominance():
    add, catalogue = tick_fixture()
    add("X", 1)
    add("A", 1, measure=1)
    add("A", 4, measure=2)
    add("A", 6, ("X", None, 0, 3), measure=3)
    current = catalogue(H=4, c=3, assessment_weight=5)
    full = {stage.head: s for s, stage in current.practice.stages.items() if stage.full}
    proper = {s for s, stage in current.practice.stages.items() if not stage.full}
    assert len(proper) == 2
    a, x = full["A"], full["X"]
    larger, = (s for s in proper if len(current.practice.stages[s].members) == 2)
    full_only = frozenset(full.values())
    covers = frozenset({(x, a)})
    winner = ("fixture",), full_only, covers
    prepared = solver.certify(current, winner[0], full_only | {larger}, covers | {(larger, a)})
    assert prepared.loads[a] == 3 < solver.certify(current, *winner).loads[a] == 4

    for faithful in (False, True):
        exact = solver.solve(current, faithful=faithful)
        oracle = solver.brute_force(current, faithful=faithful)
        assert exact.status == "OPTIMAL" and exact.design is not None
        assert exact.objective == oracle.objective and oracle.minimizers == {winner}
        assert exact.design == solver.certify(current, *winner, faithful=faithful)
        solver.verify(current, exact.design, faithful=faithful)


def verify_faithful_diamond():
    add, catalogue = tick_fixture()
    add("X", 1)
    add("Y", 1)
    add("T", 5, ("X", None, 0, 1), ("Y", None, 1, 2))
    current = catalogue(H=4)
    for faithful in (False, True):
        exact = solver.solve(current, faithful=faithful)
        oracle = solver.brute_force(current, faithful=faithful)
        assert exact.objective == oracle.objective
        if faithful:
            assert exact.status == "INFEASIBLE" and not oracle.minimizers
        else:
            assert exact.status == "OPTIMAL" and exact.design is not None
            design = exact.design
            assert (design.schedules, design.stages, design.covers) in oracle.minimizers
            solver.verify(current, design)


def verify_cyclic_donors():
    add, catalogue = tick_fixture()
    add("A", 1, binding="seed")
    add("A", 5, ("B", None, 0, 2))
    add("B", 4, ("A", "seed", 0, 1))
    current = catalogue(H=4, assessment_weight=4, order_weight=3, gamma=0)
    for faithful in (False, True):
        assert solver._OrderSearch(current, faithful).head_order is None
        exact = solver.solve(current, faithful=faithful)
        oracle = solver.brute_force(current, faithful=faithful)
        design = exact.design
        assert exact.status == "OPTIMAL" and design is not None
        assert exact.lower_bound == exact.objective == oracle.objective
        assert (design.schedules, design.stages, design.covers) in oracle.minimizers
        solver.verify(current, design, faithful=faithful)


def verify_order_oracles():
    cases = (oracle_slice, verify_nonlocal_stage_dominance, verify_batch_stage_dominance,
             verify_faithful_diamond, verify_cyclic_donors)
    for thresholds in ({}, {"DEGREE": -1}, {"PROPER_LIMIT": 0}):
        with patch.multiple(solver, **thresholds) if thresholds else nullcontext():
            for case in cases:
                case()
    print("G2 optimums agree with brute force in compulsory, faithful, cyclic, "
          "forced-lazy, and forced-coarse modes", flush=True)


def verify_repetition_oracles():
    add, catalogue = tick_fixture()
    repeated = ("step", ("scan", 0), None)
    add("Tint", 1, binding="short", keys=(repeated,))
    add("Tint", 16, binding="long", keys=(repeated,) * 16)
    add("Print", 8, ("Tint", "unseen", 0, 3), ("Tint", "unseen", 3, 7),
        keys=(repeated,) * 8)
    current = catalogue(H=Fraction(6, 5), gamma=0)
    stages = current.practice.stages
    intro, = (s for s, stage in stages.items() if not stage.full)
    tint, printing = (s for s, stage in stages.items() if stage.full)
    expected = (("fixture",), frozenset(stages), frozenset({(intro, tint), (tint, printing)}))
    assert solver.solve(current).status == "INFEASIBLE"
    for faithful in (False, True):
        oracle = solver.brute_force(current, faithful=faithful, load_law="L2")
        assert oracle.minimizers == {expected}
        for thresholds in ({}, {"DEGREE": -1}, {"PROPER_LIMIT": 0}):
            with patch.multiple(solver, **thresholds) if thresholds else nullcontext():
                exact = solver.solve(current, faithful=faithful, load_law="L2")
            design = exact.design
            assert exact.status == "OPTIMAL" and design is not None
            assert exact.lower_bound == design.objective == oracle.objective
            assert (design.schedules, design.stages, design.covers) == expected
            assert design.loads == {intro: 1, tint: Fraction(1, 2), printing: 1}
            assert design.deployment == 25
            assert design.novelty(printing, ()) == 4
            assert design.novelty(printing, (intro,)) == Fraction(13, 10)
            solver.verify(current, design, faithful=faithful, load_law="L2")

    # The surviving visits may straddle covered intervals. Both single covers
    # have a positive marginal at the 64-visit breakpoint.
    add, catalogue = tick_fixture()
    add("Left", 1)
    add("Right", 1)
    add("Weave", 65, ("Left", None, 0, 1), ("Right", None, 64, 65),
        keys=(repeated,) * 65)
    for law, ceiling, loads in (
            ("L0", 63, (65, 64, 63)),
            ("L2", Fraction(447, 64), (Fraction(449, 64), 7, Fraction(223, 32)))):
        current = catalogue(H=ceiling, gamma=0)
        stages = {stage.head: s for s, stage in current.practice.stages.items()}
        a, b, target = (stages[name] for name in ("Left", "Right", "Weave"))
        covers = frozenset({(a, target), (b, target)})
        for faithful in (False, True):
            oracle = solver.brute_force(current, faithful=faithful, load_law=law)
            exact = solver.solve(current, faithful=faithful, load_law=law)
            design = exact.design
            assert exact.status == "OPTIMAL" and design.covers == covers
            assert exact.lower_bound == design.objective == oracle.objective
            assert oracle.minimizers == {(design.schedules, design.stages, covers)}
            assert (design.novelty(target, ()), design.novelty(target, (a,)),
                    design.novelty(target, (a, b))) == loads
            assert design.novelty(target, (b,)) == loads[1]
            assert design.loads[target] == loads[2] < loads[1] < loads[0]
            solver.verify(current, design, faithful=faithful, load_law=law)
    print("G5 L2 agrees with brute force in compulsory, faithful, lazy and coarse modes",
          flush=True)


def verify_scaled_objective():
    from ortools.sat.python import cp_model

    add, catalogue = tick_fixture()
    a, b = (("step", ("pattern", i), None) for i in range(2))
    # Both alternatives have the same dyadic load (9/2), so the exact
    # deployment difference is decisive even though it rounds to zero.
    longer = add("Pattern", 7, keys=(a,) * 6 + (b,))
    shorter = add("Pattern", 5, keys=(a,) * 3 + (b,) * 2, same_prompt=longer)
    repeat = add("Repeat", 65, keys=(b,) * 65)
    current = catalogue(load_law="L2",
                        choices={"longer": (longer, repeat), "shorter": (shorter, repeat)})
    exposure = Fraction(1, 2**60 + 7)
    questions = []
    for record, mass in ((longer, exposure), (repeat, Fraction(1, 23))):
        raw = practice.raw_key(current.practice.records[record].raw)
        questions.append(solver.Question(mass, (solver.Stratum(1, ((raw, 1),)),)))
    current = replace(current, population=solver.Population(tuple(questions)))
    stages = frozenset(s for s, stage in current.practice.stages.items() if stage.full)
    for faithful in (False, True):
        worse, better = (solver.certify(current, (key,), stages, (), faithful=faithful)
                         for key in ("longer", "shorter"))
        assert worse.objective - better.objective == 2 * exposure
        _, master = solver._make_search(current, faithful, cp_model)
        assert not master.objective_exact and not master.objective_bits
        assert master.support_basis() is not None
        cp = solver._solver(cp_model, 1)
        scaled = Fraction(master.minimum(cp, cp_model, lambda: None), master.objective_scale)
        assert scaled < better.objective
        kept, = master.competitive_switches(cp_model, better.objective, lambda: None)
        assert "shorter" in kept
        oracle = solver.brute_force(current, faithful=faithful)
        result = solver.solve(current, faithful=faithful, incumbent=worse)
        assert result.status == "OPTIMAL"
        assert result.lower_bound == result.objective == oracle.objective
        assert result.design == better
        solver.verify(current, result.design, faithful=faithful)
    print("Rounded rational master proved the exact L2 optimum in both modes", flush=True)

    clock = 0.0
    ready = solver._ready_schedules
    price = solver._ScheduleMaster._local_prices
    priced = set()

    def slow_readiness(*args, **kwargs):
        nonlocal clock
        allowed = ready(*args, **kwargs)
        clock += 60
        return allowed

    def record_prices(master, *args, **kwargs):
        price(master, *args, **kwargs)
        priced.update(master.head_terms.keys() - master.lazy.keys())

    gap = Fraction(1, 100)
    with (patch.object(solver, "perf_counter", lambda: clock),
          patch.object(solver, "_ready_schedules", slow_readiness),
          patch.object(solver._ScheduleMaster, "_local_prices", record_prices)):
        result = solver.solve(current, relative_gap=gap, time_limit=1)
    assert result.compile_seconds >= 60 and priced == stages
    assert 0 <= result.objective - result.lower_bound <= gap * result.objective
    solver.verify(current, result.design)


def verify_integer_dyadic():
    max_count = 100_000
    shift = max_count.bit_length() - 1
    scale = 1 << shift
    for n in range(max_count + 1):
        assert solver._dyadic_size((n,), shift) == scale * practice._load_size({0: n}, "L2")


def verify_fixed_installation_polish():
    # Either introduction can prepare both the full skill and its client.
    # Switching introductions requires changing two covers jointly.
    add, catalogue = tick_fixture()
    key = ("step", ("weave", 0), None)
    seed = add("Weave", 1, binding="seed", keys=(key,))
    medium = add("Weave", 3, keys=(key,) * 3)
    slow = add("Weave", 8, keys=(key,) * 8)
    fast = add("Weave", 7, keys=(key,) * 7, same_prompt=slow)
    client = add("Print", 5, ("Weave", "seed", 0, 2))
    # A disconnected progression also needs an order change.
    key = ("step", ("fold", 0), None)
    intro = add("Fold", 1, keys=(key,))
    middle = add("Fold", 3, keys=(key,) * 3)
    end = add("Fold", 8, keys=(key,) * 8)

    for law, ceiling in (("L0", 4), ("L2", Fraction(7, 2))):
        current = catalogue(H=ceiling, kappa=1000, gamma=0, rho=Fraction(1, 3), load_law=law,
                            choices={"slower": (seed, medium, slow, client, intro, middle, end),
                                     "faster": (seed, medium, fast, client, intro, middle, end)})
        slower = current.blocks[0].schedules[0]
        fixed = replace(current, blocks=(solver.Block("all", (slower,)),),
                        practice=replace(current.practice, records={
                            r: current.practice.records[r] for r in slower.records
                        }))
        stages = current.practice.stages
        full, printing = (next(s for s, d in stages.items() if d.full and d.head == head)
                          for head in ("Weave", "Print"))
        small, large = (next(s for s, d in stages.items() if d.members == members and not d.full)
                        for members in ((seed,), (seed, medium)))
        fold = next(s for s, d in stages.items() if d.full and d.head == "Fold")
        first, second = (next(s for s, d in stages.items() if d.members == members and not d.full)
                         for members in ((intro,), (intro, middle)))
        for faithful in (False, True):
            incumbent = solver.certify(current, ("slower",), {large, full, printing, second, fold},
                                       {(large, full), (large, printing), (second, fold)},
                                       faithful=faithful)
            exact_fixed = solver.brute_force(fixed, faithful=faithful)
            exact_joint = solver.brute_force(current, faithful=faithful)
            result = solver.solve(current, faithful=faithful, incumbent=incumbent,
                                  relative_gap=Fraction(1, 100))
            design = result.design
            assert result.status == "FEASIBLE" and design.schedules == incumbent.schedules
            assert result.lower_bound <= exact_joint.objective < design.objective < incumbent.objective
            assert incumbent.objective - result.lower_bound <= incumbent.objective / 100
            assert result.conditional_lower_bound == design.objective == exact_fixed.objective
            assert (design.schedules, design.stages, design.covers) in exact_fixed.minimizers
            assert design.stages == {small, full, printing, first, fold}
            assert design.covers == {(small, full), (small, printing), (first, fold)}
            assert design.references[full] == incumbent.references[full] == 7
            solver.verify(current, design, faithful=faithful)

            started = perf_counter()
            timed = solver.solve(current, faithful=faithful, incumbent=incumbent, time_limit=1e-9)
            assert perf_counter() - started < 2
            assert timed.design.schedules == incumbent.schedules
            assert timed.lower_bound <= exact_joint.objective
            assert timed.conditional_lower_bound <= exact_fixed.objective <= timed.objective
            solver.verify(current, timed.design, faithful=faithful)

            # Expire after the component improves with an open lower-bound gap.
            clock = 0.0
            acyclic = solver._OrderSearch._acyclic

            def interrupt(search, contexts, bounds, heads, limit, check, **options):
                improve = options.get("improve")
                if improve is not None and len(heads) > 1:
                    assert heads == {full, printing}

                    def found(cost, parents):
                        nonlocal clock
                        improve(cost, parents)
                        clock = 1_000
                        check()
                        raise AssertionError("the polish deadline did not expire")

                    options["improve"] = found
                return acyclic(search, contexts, bounds, heads, limit, check, **options)

            with (patch.object(solver, "perf_counter", lambda: clock),
                  patch.object(solver, "PROPER_LIMIT", -1),
                  patch.object(solver._OrderSearch, "_acyclic", interrupt)):
                partial = solver.solve(current, faithful=faithful, incumbent=incumbent,
                                       relative_gap=1, time_limit=1e-9)
            assert clock == 1_000 and partial.objective < incumbent.objective
            assert partial.conditional_lower_bound < exact_fixed.objective <= partial.objective
            solver.verify(current, partial.design, faithful=faithful)
    print("Component polish verified in both modes and load laws, including a tight time limit",
          flush=True)


def verify_heads(add_route):
    ordinary = grade4.BY_NAME["add"]
    angle = grade4.BY_NAME["angle_add"]
    left, right = ordinary.raw(35, 55), angle.raw(35, 55)
    # Rename the routing tag without changing observable value ports.
    right = c1.Incidence((93, *right.labels[1:]), right.links, right.entries)
    assert add_route.extraction(left).head == add_route.extraction(right).head
    assert add_route.extraction(left).binding(left) == add_route.extraction(right).binding(right)
    image = discovery.install({ordinary.tag: add_route}, local_limit=LIMITS.bits)
    assert image.extraction(left).head == add_route.extraction(left).head
    assert image.extraction(left).binding(left) == add_route.extraction(left).binding(left)

    # Ports use joint incidence. The same values can be present with different aliasing.
    entry = linkage.Module("alias", (
        c2.ins(OP.FOLLOW, R[1], R[0], 0), c2.ins(OP.FOLLOW, R[2], R[0], 1),
        c2.ins(OP.EQ, R[1], R[2], 5), c2.ins(OP.ALLOC, R[0], c2.Lit(1)),
        c2.ins(OP.RETURN, R[-1]), c2.ins(OP.ALLOC, R[0], c2.Lit(2)),
        c2.ins(OP.RETURN, R[-1]),
    ))
    body = linkage.BinaryImage(entry.code, ())
    separate = ordinary.raw(7, 7)
    shared = c1.Incidence((ordinary.tag, 7), ((1, 1, *c1.EMPTY_SLOTS[2:]), c1.EMPTY_SLOTS), (0,))
    distinct = discovery.infer_head(body, separate, callable_entry=True)
    alias = discovery.infer_head(body, shared, callable_entry=True)
    assert distinct.head == alias.head and distinct.binding(separate) != alias.binding(shared)


def verify_closed_table():
    expected = {(3, 3): 5, (3, 4): 8, (4, 3): 7, (4, 4): 6}
    rows = tuple(c1.render_words(94, ((left,), (right,))) for left, right in expected)

    def accepts(raw, output):
        words = c1.read_prompt(raw, 2).words
        symbol = expected.get(tuple(word[0] for word in words))
        return c1.SUCCESSOR_WORD.read(output) == (symbol,)

    from mastery_dag.apex import Request
    request = Request(rows, accepts, answers=tuple((symbol,) for symbol in expected.values()),
                      closed_domain=True)
    assert any(route.description == "Closed square" for route in discovery.discover_routes(request))
    incomplete = replace(request, prompts=rows[:-1])
    assert all(route.description != "Closed square" for route in discovery.discover_routes(incomplete))
    opened = replace(request, closed_domain=False)
    assert all(route.description != "Closed square" for route in discovery.discover_routes(opened))


def verify_synthesis():
    evidence = requests()
    options = discovery.discover_routes(tuple(evidence.values()))
    routes = dict(zip(evidence, options, strict=True))
    assert all(routes.values()), [name for name, rivals in routes.items() if not rivals]
    heads = {name: {route.extraction(evidence[name].prompts[0]).head for route in choices}
             for name, choices in routes.items()}
    for caller, donors in (
        ("Mul", ("Add",)),
        ("DivRem", ("Sub",)),
        ("GCF", ("Remainder",)),
        ("GCF", ("DivRem",)),
        ("Reduce", ("GCF",)),
        ("FractionCompare", ("Mul", "Order")),
        ("EstimateAdd", ("Round10", "Add")),
        ("MixedExpr", ("Mul", "Add")),
        ("Prime", ("Sub",)),
    ):
        expected = [heads[donor] for donor in donors]
        matched = False
        for route in routes[caller]:
            if len(route.contracts) == 1:
                continue
            binary_accounting(route.image)
            checker = practice.checked_factors(
                route.linked, {contract.module.name: contract for contract in route.contracts},
                public_entries=(route.linked.entry,),
            )
            found = set()
            for raw in evidence[caller].prompts:
                replay, calls = checker.verify(raw, discovery.LIMITS)
                assert evidence[caller].accepts(raw, replay.submission)
                found.update(call.head for call in calls)
                if all(found & donor for donor in expected):
                    matched = True
                    break
            if matched:
                break
        assert matched, (caller, donors, [option.description for option in routes[caller]])
    assert any(len(route.contracts) == 1 for route in routes["Prime"])
    assert any(len(route.contracts) == 1 for route in routes["DivRem"])
    assert all(len(route.contracts) == 1 for route in routes["Euclid I.1"])
    verify_heads(routes["Add"][0])
    print(f"Synthesis and held-out replay passed for {len(routes)} requests with "
          f"{sum(map(len, routes.values()))} verified images", flush=True)


def main():
    if sys.flags.optimize or not sys.dont_write_bytecode:
        raise SystemExit("Run with assertions and PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    verify_binary()
    verify_calls()
    verify_replay_safety()
    verify_order_oracles()
    verify_repetition_oracles()
    verify_scaled_objective()
    verify_integer_dyadic()
    verify_fixed_installation_polish()
    verify_polynomial_local_bound()
    verify_high_fanin()
    verify_fitted_identity()
    verify_closed_table()
    verify_synthesis()
    verify_symbolic_synthesis()
    verify_composed_synthesis()
    verify_word_spans()
    verify_sequence_recognition()
    verify_symbolic_staging()
    repo = Path(__file__).resolve().parents[1]
    assert not any(repo.rglob("__pycache__")) and not any(repo.rglob("*.pyc"))
    print(f"Apex verification passed in {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()
