"""Reproduce the A1 Rev 2 diagnostic and check the Apex constructor."""

from dataclasses import replace
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from struct import pack_into, unpack_from
import sys
from time import perf_counter
from unittest.mock import patch

from mastery_dag.apex import discovery, linkage, practice, solver
from mastery_dag.c123 import c1, c2, grade4_c1 as grade4

LIMITS = c2.Limits(attention=20, paper=192, ticks=10_000, bits=32_768)
PARAMETERS = solver.Parameters(H=145, eta=Fraction(1, 10), rho=0, c=100, gamma=1,
                               kappa=2, assessment_weight=1500, order_weight=1, ell=32768)
OP = c2.Op
R = tuple(map(c2.Reg, range(c2.DATA_WORDS)))


def outputs(family, extra=()):
    return tuple(family.raw(*givens) for givens in (*family.seed, *family.held, *extra))


def checked(image, raw, accepts):
    result = c2.Machine(image, LIMITS, None).run(raw, trace=True)
    assert result.reason is None and accepts(raw, result.submission), (raw, result.reason)
    return result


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


def normalize_heads(kernel):
    chain = kernel.chain.image
    add, angles, sub, missing = (grade4.BY_NAME[name] for name in
                                 ("add", "angle_add", "subtract", "missing_addend"))
    operands = ((35, 55), (35, 55), (15, 7), (7, 15))
    examples = [(family, family.raw(*row)) for family, row in
                zip((add, angles, sub, missing), operands)]
    extracted = []
    for family, raw in examples:
        checked(chain, raw, family.accepts)
        extracted.append(discovery.infer_head(chain, raw))
    plus, angle, minus, miss = extracted
    assert plus.head == angle.head and plus.binding(examples[0][1]) == angle.binding(examples[1][1])
    assert minus.head == miss.head and minus.binding(examples[2][1]) == miss.binding(examples[3][1])
    assert plus.head != minus.head

    exact = grade4.BY_NAME["exact_divide"]
    comparison = grade4.BY_NAME["multiplicative_comparison"]
    image = kernel.c123[4]
    exact_raw = exact.raw(3, 12)
    checked(image, exact_raw, exact.accepts)
    expected = discovery.infer_head(image, exact_raw)
    rows = outputs(comparison)
    candidates = []
    for order in permutations(range(2)):
        route = discovery.adapt_controller(image, exact.tag, comparison.tag, order)
        if discovery.check_route(route.image, rows, comparison.accepts):
            candidates.append(route)
    assert len(candidates) == 1
    aliased = candidates[0].extraction(comparison.raw(3, 12))
    assert aliased.head == expected.head and aliased.binding(comparison.raw(3, 12)) == expected.binding(exact_raw)


def verify_discovery(kernel):
    normalize_heads(kernel)
    arithmetic, binary = kernel.arithmetic, kernel.product.prepared
    bindings = {}
    for name, expected, extra in (("hr_to_min", 60, ((9999,),)), ("m_to_cm", 100, ())):
        family = grade4.BY_NAME[name]
        rows = outputs(family, extra)
        options = discovery.find_constants(rows, family.accepts,
                                           lambda left, right: arithmetic.run("Mul", left, right))
        assert {(c1.DECIMAL.value(option.word), option.port) for option in options} == {(expected, 0), (expected, 1)}
        bindings[name] = options
        for option in options:
            route = discovery.constant_image(binary, family.tag, option)
            entry, _ = route.factors[0]
            assert all(any(event.pc == entry for event in checked(route.image, raw, family.accepts).trace)
                       for raw in rows)

    order = grade4.BY_NAME["compare"]
    rows = outputs(order)
    variants = discovery.order_routes(rows, order.accepts, arithmetic)
    assert variants
    for route in variants:
        entry, _ = route.factors[0]
        for raw in rows:
            replay = checked(route.image, raw, order.accepts)
            assert any(event.pc == entry for event in replay.trace)

    nearest = grade4.BY_NAME["round10"]
    rows = tuple(dict.fromkeys((*outputs(nearest), *(nearest.raw(digit) for digit in range(20)))))
    route = discovery.round_route(rows, nearest.accepts, arithmetic)
    assert route is not None
    entry, _ = route.factors[0]
    for raw in rows:
        replay = checked(route.image, raw, nearest.accepts)
        assert any(event.pc == entry for event in replay.trace)

    standalone = (
        ("compare", product(range(100), repeat=2), (), None,
         tuple((symbol,) for symbol in (grade4.LESS, grade4.EQUAL, grade4.GREATER))),
        ("round10", ((value,) for value in range(100)), (), None, ()),
        ("m_to_cm", ((value,) for value in range(10)), (), bindings["m_to_cm"][0], ()),
        ("hr_to_min", ((value,) for value in range(100)), ((9999,),), bindings["hr_to_min"][0], ()),
    )
    for name, training, extra, binding, universe in standalone:
        family = grade4.BY_NAME[name]
        request = discovery.Request(outputs(family, extra), family.accepts,
                                    tuple(family.raw(*row) for row in training), universe)
        preferred = None
        if binding is not None:
            def preferred(word, bound=binding):
                pair = (bound.word, word) if bound.port == 0 else (word, bound.word)
                return arithmetic.run("Mul", *pair)
        rivals = discovery.standalone_scans(request, preferred=preferred)
        assert rivals and all(discovery.check_route(rival.image, request.prompts, family.accepts)
                              for rival in rivals), name

    ordinary, tens, hundreds = (grade4.BY_NAME[name] for name in ("multiply", "times10", "times100"))
    strata = tuple(outputs(family) for family in (ordinary, tens, hundreds))
    mult_rows = sum(strata, ())
    shortcuts = discovery.discover_shortcuts(mult_rows, ordinary.accepts)
    assert {(item.port, c1.DECIMAL.value(item.word)) for item in shortcuts} == {(1, 10), (1, 100)}
    image = discovery.guarded_shortcuts(binary, shortcuts)
    generic_head = discovery.infer_head(binary, strata[0][0]).head
    for raw in (*mult_rows, ordinary.raw(17, 101), ordinary.raw(17, 1000)):
        replay = checked(image.image, raw, ordinary.accepts)
        prompt = c1.read_prompt(raw, 2)
        hits = tuple(entry for port, word, entry in image.dispatch if prompt.words[port] == word)
        if hits:
            assert any(event.pc in hits for event in replay.trace)
            assert image.extraction(raw).head != generic_head
        else:
            assert image.extraction(raw).head == generic_head
            assert all(event.pc != entry for event in replay.trace for _, _, entry in image.dispatch)
    return bindings, strata, shortcuts


def schedule(key, entries, install):
    return solver.Schedule(key, tuple(entries), install.atoms, tuple(
        install.footprint_atoms(entry) for entry in install.entry_footprints
    ))


def oracle_slice(kernel):
    add = grade4.BY_NAME["add"]
    original = linkage.Module.from_image("add", kernel.chain.image)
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

    def add(head, ticks, *calls, binding=None, measure=None):
        i = len(records)
        raw = c1.render_words(20, ((i // 10, i % 10), (1,)))
        keys = tuple(("step", (i, tick), None) for tick in range(ticks))
        records.append(practice.TraceRecord(
            raw, head, binding, replace(machine.run(raw), ticks=ticks), keys,
            {"scope": ticks if measure is None else measure},
            tuple(practice.Invocation(*call) for call in calls), machine, {}, LIMITS.ticks,
        ))

    def catalogue(**parameters):
        frozen = practice.freeze(records)
        return solver.Catalogue(frozen, (
            solver.Block("all", (schedule("fixture", frozen.records, install),)),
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


def expand_route(kernel):
    family = grade4.BY_NAME["standard_to_expanded"]
    # This is the complete bounded answer format, common to every prompt.
    universe = tuple(grade4._expanded(tens, ones) for tens in range(1, 10) for ones in range(10))
    request = discovery.Request(outputs(family), family.accepts, answers=universe)
    routes = discovery.structured_routes(request, kernel.arithmetic)
    return min(routes, key=lambda route: len(route.image.code)).image


def reset_module(name, image, *, external=()):
    """The A1 dispatcher enters one reset instruction at each destination."""
    code = [c2.ins(OP.COPY, R[15], R[14])]
    transfers = (OP.EQ, OP.NE, OP.JUMP, OP.CALL)
    external = dict(external)
    for ins in image.code:
        if ins.op in transfers:
            target = ins.args[-1]
            if isinstance(target, linkage.CodeRef):
                target = linkage.CodeRef(target.module, target.pc + external.get(target.module, 0))
            else:
                target += 1
            ins = c2.ins(ins.op, *ins.args[:-1], target)
        code.append(ins)
    return linkage.Module(name, tuple(code), image.tables)


def benchmark(kernel, constants, *, variant="prepared", include=None):
    product_image = getattr(kernel.product, variant)
    arithmetic, divisor = kernel.c123[4:6]
    expand = expand_route(kernel) if include is None else None
    sources = {
        "DivRem": ("divide_remainder", "arithmetic", arithmetic, ()),
        "Div": ("divisors", "divisor", divisor, ((11,),)),
        "GCF": ("gcf", "arithmetic", arithmetic, ()),
        "ExactDiv": ("exact_divide", "arithmetic", arithmetic, ()),
        "LCM": ("lcm", "arithmetic", arithmetic, ()),
        "Reduce": ("reduce_fraction", "arithmetic", arithmetic, ()),
        "Expand": ("standard_to_expanded", "expand", expand, ()),
        "Add": ("add", "chain", kernel.chain.image, ()),
        "Missing": ("missing_addend", "chain", kernel.chain.image, ()),
        "Sub": ("subtract", "chain", kernel.chain.image, ()),
        "Mul": ("multiply", "product", product_image, ()),
        "Hours": ("hr_to_min", "hours", None, ((9999,),)),
        "Metres": ("m_to_cm", "metres", None, ()),
    }
    selected = tuple(key for key in sources if key != "Metres") if include is None else include
    if "Expand" in selected and expand is None:
        name, module, _, extra = sources["Expand"]
        sources["Expand"] = name, module, expand_route(kernel), extra
    modules = {}
    rows = []
    routes = []
    bound = {}
    for label in selected:
        name, module, image, extra = sources[label]
        family = grade4.BY_NAME[name]
        if image is None:
            port = 0 if label == "Hours" else 1
            binding = next(item for item in constants[name] if item.port == port)
            standalone = discovery.constant_image(product_image, family.tag, binding)
            body = discovery.constant_module(product_image, family.tag, binding, name=module,
                                             implementation="product", routed=True)
            modules[module] = reset_module(module, body, external={"product": 1})
            bound[modules[module].code[-1].args[-1]] = product_image
            image = standalone.image
        elif module not in modules:
            modules[module] = reset_module(module, image)
        routes.append((family.tag, linkage.CodeRef(module)))
        exercises = tuple((raw, family) for raw in outputs(family, extra))
        if label == "Add":
            angles = grade4.BY_NAME["angle_add"]
            exercises += tuple((raw, angles) for raw in outputs(angles))
        for raw, unit in exercises:
            extraction = discovery.infer_head(image, raw)
            rows.append((label, raw, unit, extraction))
    router = linkage.Module("router", (
        c2.ins(OP.READ, R[15], R[0]),
        *(c2.ins(OP.EQ, R[15], c2.Lit(tag), target) for tag, target in routes),
        c2.ins(OP.FAIL),
    ))
    install = linkage.link((router, *modules.values()), entry=linkage.CodeRef(router.name),
                           entries=tuple(target for _, target in routes), router=(router.name,))
    factors = practice.checked_c123_factors(
        kernel, linked=install,
        product_modules=(("product", product_image),) if "product" in modules else (),
        arithmetic_module="arithmetic" if "arithmetic" in modules else None,
        divisor_module="divisor" if "divisor" in modules else None,
        bound_products=bound, offsets=dict.fromkeys(modules, 1),
    )
    machine = install.machine(LIMITS)
    names, records = [], []
    for label, raw, family, extraction in rows:
        names.append(label)
        records.append(practice.capture(
            machine, raw, head=extraction.head, binding=extraction.binding(raw),
            accepts=family.accepts, sites=install.sites, factors=factors, latch_counts=label == "Div",
        ))
    return install, tuple(names), tuple(records)


def masks(values):
    values = tuple(values)
    return (frozenset(combo) for count in range(len(values) + 1)
            for combo in combinations(values, count))


def full_labels(frozen, names):
    result = {}
    for label, record in zip(names, frozen.records.values()):
        candidate = next(stage.key for stage in frozen.stages.values()
                         if stage.head == record.head and stage.full)
        assert result.setdefault(label, candidate) == candidate
    return result


def find_scope(frozen, head, predicate):
    return next(stage.key for stage in frozen.stages.values()
                if stage.head == head and not stage.full and predicate in stage.predicates)


def verify_aggregation(frozen, selected, labels):
    eta = PARAMETERS.eta
    active = frozenset(frozen.records)
    for target in selected:
        for record in frozen.active_members(target, active):
            raw = frozen.raw_donors(target, record, active)
            guarded = frozen.guarded_histogram(target, record, active)
            assert practice.aggregate(raw) == guarded
            projected = practice.aggregate((a & selected, k & selected) for a, k in raw)
            donors = set().union(*(a | k for a, k in projected))
            if target == labels["Div"] and frozen.records[record].ticks == 6952:
                assert len(projected) <= 8 and sum(projected.values()) == 6952
                no = frozenset()
                sub, b, d = (frozenset((labels[name],)) for name in ("Sub", "b", "d"))
                assert projected == {
                    (sub, no): 750, (sub, b): 60, (sub, d): 4458, (sub, b | d): 548,
                    (no, no): 15, (no, d): 1121,
                }
            for held in masks(donors):
                expected = practice.raw_ticks(raw, held, eta)
                got = practice.aggregated_ticks(guarded, held, eta)
                assert got == expected
                assert (got.numerator, got.denominator) == (expected.numerator, expected.denominator)
    row, witnesses = next((row, witnesses) for row, witnesses in frozen.witnesses.items() if witnesses)
    key, witness = next(iter(witnesses.items()))
    record = frozen.records[row]
    occurrence = next(ordinal for tick, ordinal in record.probe_ticks[key] if tick == witness.tick)
    altered = practice.perturb(record, key, occurrence, witness.replacement)
    assert altered.reason is not None or altered.submission != record.replay.submission

    eligibility = {}
    first = dict(practice._probe_witnesses(record, 1, eligibility))
    with patch.object(practice, "perturb", side_effect=AssertionError("duplicate probe replay")):
        assert dict(practice._probe_witnesses(replace(record), 1, eligibility)) == first


def verify_benchmark(kernel, constants):
    start = perf_counter()
    installation, names, records = benchmark(kernel, constants)
    frozen = practice.freeze(records)
    print(f"A1 benchmark traces and scopes frozen in {perf_counter() - start:.2f} s", flush=True)
    assert len(records) == 72 and installation.image.counts == (470, 6, 420, 20), installation.image.counts
    assert installation.bits == 22_528
    binary_accounting(installation.image)
    assert max(record.replay.paper for record in records) == 49
    full = full_labels(frozen, names)
    assert full["Add"] != full["Sub"] == full["Missing"]
    add, sub, div = (frozen.stages[full[name]].head for name in ("Add", "Sub", "Div"))
    a = find_scope(frozen, add, ("cells", 4))
    b = find_scope(frozen, sub, ("cells", 8))
    d = find_scope(frozen, div, (("back-edge", linkage.CodeRef("divisor", 33),
                                linkage.CodeRef("divisor", 20)), 32))
    labels = {**full, "a": a, "b": b, "d": d}
    selected = frozenset(labels.values())
    assert max(record.ticks for name, record in zip(names, records) if name == "Expand") == 47
    assert max(record.ticks for name, record in zip(names, records) if name == "Div") == 6952
    for exercise, module, peak in (("Expand", "expand", 38), ("Div", "divisor", 6948)):
        measured = max(sum(site.module == module and site.pc > 0
                           for event in record.replay.trace
                           for site in (installation.sites[event.pc],))
                       for name, record in zip(names, records) if name == exercise)
        assert measured == peak
    verify_aggregation(frozen, selected, labels)
    print(f"A1 exact aggregation checked in {perf_counter() - start:.2f} s", flush=True)
    catalogue = solver.Catalogue(frozen, (
        solver.Block("A1", (schedule("A1", frozen.records, installation),)),
    ), PARAMETERS, link=lambda selected: installation)
    named_covers = {
        ("a", "Add"), ("b", "Sub"), ("Add", "Mul"), ("Mul", "Hours"),
        ("Add", "DivRem"), ("Sub", "DivRem"), ("DivRem", "GCF"),
        ("DivRem", "ExactDiv"), ("DivRem", "LCM"), ("DivRem", "Reduce"),
        ("Sub", "d"), ("d", "Div"),
    }
    covers = frozenset((labels[tail], labels[head]) for tail, head in named_covers)
    faithful = solver.certify(catalogue, ("A1",), selected, covers, faithful=True)
    compulsory = (named_covers - {("DivRem", "LCM"), ("DivRem", "Reduce")}) | {
        ("Mul", "LCM"), ("GCF", "LCM"), ("GCF", "Reduce"),
    }
    covers = frozenset((labels[tail], labels[head]) for tail, head in compulsory)
    compulsory = solver.certify(catalogue, ("A1",), selected, covers)
    try:
        solver.certify(catalogue, ("A1",), selected, covers, faithful=True)
    except ValueError as error:
        assert "avoiding ideal" in str(error)
    else:
        raise AssertionError("the compulsory edges excluded a native history")
    for name, load in (("Expand", 47), ("a", 67), ("Add", Fraction(363, 10)),
                       ("b", 118), ("Sub", Fraction(275, 10)), ("Mul", 108),
                       ("Hours", 19), ("DivRem", 137), ("GCF", 75), ("ExactDiv", 15),
                       ("LCM", 138), ("Reduce", 59), ("d", 134), ("Div", Fraction(1271, 10))):
        assert faithful.loads[labels[name]] == load, (name, faithful.loads[labels[name]], load)
    assert compulsory.loads[labels["LCM"]] == 24 and compulsory.loads[labels["Reduce"]] == 33
    for design, total, ideals in ((faithful, 22_306, 338), (compulsory, 22_131, 206)):
        assert design.objective - PARAMETERS.kappa * design.bits - design.deployment == total
        assert sum(all(head not in held or tail in held for tail, head in design.covers)
                   for held in masks(design.stages)) == ideals
    return faithful, compulsory


def strata_population(groups):
    total = sum(len(rows) * weight for rows, weight in groups)
    strata = tuple(solver.Stratum(
        Fraction(len(rows) * weight, total),
        tuple((practice.raw_key(raw), Fraction(1, len(rows))) for raw in rows),
    ) for rows, weight in groups if rows)
    return solver.Population((solver.Question(total, strata),))


def comparison_catalogue(choices, groups):
    records = []
    schedules = []
    installs = {}
    for key, (install, names, rows) in choices:
        indices = tuple(range(len(records), len(records) + len(rows)))
        records.extend(rows)
        schedules.append(schedule(key, indices, install))
        installs[key] = install
    frozen = practice.freeze(records)
    return solver.Catalogue(frozen, (solver.Block("public", tuple(schedules)),),
                            PARAMETERS, strata_population(groups),
                            lambda selection: installs[selection[0].key])


def fixed_product_design(catalogue, variant, *, faithful=False, hours=False, metres=False):
    frozen = catalogue.practice
    option = next(row for row in catalogue.blocks[0].schedules if row.key == variant)
    active = frozenset(option.records)
    full = {stage.key for stage in frozen.stages.values()
            if stage.full and frozen.active_members(stage.key, active)}

    def head(family, *args):
        raw = practice.raw_key(grade4.BY_NAME[family].raw(*args))
        return next(stage for stage in full if any(frozen.records[row].raw == raw
                    for row in frozen.active_members(stage, active)))

    plus = head("add", 7, 8)
    mul = head("multiply", 3, 4)
    stage = find_scope(frozen, frozen.stages[plus].head, ("cells", 4))
    extension = frozen.active_members(stage, active)
    stage = next(s.key for s in frozen.stages.values()
                 if s.head == frozen.stages[plus].head and frozen.active_members(s.key, active) == extension)
    covers = {(stage, plus), (plus, mul)}
    if hours:
        covers.add((mul, head("hr_to_min", 1)))
    if metres and not faithful:
        covers.add((mul, head("m_to_cm", 1)))
    return solver.certify(catalogue, (variant,), full | {stage}, covers, faithful=faithful)


def verify_product_competition(kernel, constants):
    versions = tuple((name, benchmark(kernel, constants, variant=name, include=("Add", "Mul", "Hours")))
                     for name in ("prepared", "interned"))
    prepared, interned = (item[1] for item in versions)
    assert interned[0].bits - prepared[0].bits == 2160
    groups = (
        (tuple(row.raw for name, row in zip(prepared[1], prepared[2]) if name != "Hours"), 1),
        (tuple(row.raw for name, row in zip(prepared[1], prepared[2]) if name == "Hours")[:3], 15),
        (tuple(row.raw for name, row in zip(prepared[1], prepared[2]) if name == "Hours")[3:], 1),
    )
    catalogue = comparison_catalogue(versions, groups)
    for faithful in (False, True):
        prepared = fixed_product_design(catalogue, "prepared", faithful=faithful, hours=True)
        interned = fixed_product_design(catalogue, "interned", faithful=faithful, hours=True)
        assert interned.deployment < prepared.deployment
        assert interned.objective - prepared.objective == 4208
        bit_difference = interned.bits - prepared.bits
        reduced = PARAMETERS.kappa - Fraction(1, 100)
        assert interned.objective - prepared.objective - reduced * bit_difference < 0

    more = benchmark(kernel, constants, include=("Add", "Mul", "Hours", "Metres"))
    catalogue = comparison_catalogue((("bindings", more),), ((tuple(row.raw for row in more[2]), 1),))
    for faithful in (False, True):
        fixed_product_design(catalogue, "bindings", faithful=faithful, hours=True, metres=True)


def verify_shortcut_competition(kernel, strata, shortcuts):
    binary = kernel.product.prepared
    add, angles, mul = (grade4.BY_NAME[name] for name in ("add", "angle_add", "multiply"))
    add_rows, mul_rows = (*outputs(add), *outputs(angles)), sum(strata, ())
    requests = (discovery.Request(add_rows, add.accepts), discovery.Request(mul_rows, mul.accepts))
    alternatives = ({add.tag: discovery.CompiledRoute(kernel.chain.image),
                     mul.tag: discovery.guarded_shortcuts(binary, choice)}
                    for choice in ((), (shortcuts[0],), (shortcuts[1],), shortcuts))

    def population(exposure):
        return strata_population(((add_rows, 1), (strata[0], 1),
                                  (strata[1], exposure), (strata[2], exposure)))

    catalogue = discovery.build_catalogue(
        requests, alternatives, parameters=PARAMETERS, population=population(1),
        limits=LIMITS, kernel=kernel,
    )
    assert len(catalogue.blocks[0].schedules) == 4
    low = min((fixed_product_design(catalogue, key) for key in range(4)),
              key=lambda design: design.objective)
    frequent = replace(catalogue, population=population(100))
    high = min((fixed_product_design(frequent, key) for key in range(4)),
               key=lambda design: design.objective)
    assert low.schedules == (0,) and high.schedules == (3,)
    assert high.bits > low.bits


def main():
    if sys.flags.optimize or not sys.dont_write_bytecode:
        raise SystemExit("Run with assertions and PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    verify_binary()
    kernel = discovery.discover_kernel()
    constants, strata, shortcuts = verify_discovery(kernel)
    oracle_slice(kernel)
    verify_nonlocal_stage_dominance()
    verify_batch_stage_dominance()
    verify_faithful_diamond()
    verify_benchmark(kernel, constants)
    verify_product_competition(kernel, constants)
    verify_shortcut_competition(kernel, strata, shortcuts)
    repo = Path(__file__).resolve().parents[1]
    assert not any(repo.rglob("__pycache__")) and not any(repo.rglob("*.pyc"))
    print(f"Apex verification passed in {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()
