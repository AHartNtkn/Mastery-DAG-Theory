"""Validate the A3 constructor on all eight Grade 4 benchmark regimes."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import sys
from time import perf_counter

from mastery_dag.apex import discovery, linkage, practice, solver
from mastery_dag.c123 import c1, c2, c3a, c3b, c3d, grade4_c1 as grade4


def workloads(horizon):
    """Return finite, disjoint per-question strata of bare C1 givens."""
    if horizon not in (100, 120):
        raise ValueError("the Grade 4 benchmarks define horizons 100 and 120")
    form = grade4.Form
    fraction = grade4._fraction
    mixed = grade4._mixed
    expression = lambda left, right: form(grade4.EXPR_ADD, (left, right))
    term = lambda x, y: form(grade4.EXPR_MUL, (x, y))
    counts = lambda x, y: form(grade4.COUNTS, (x, y))
    groups = {
        "mixed_expression": {
            "single product": tuple((expression(a, term(b, c)),)
                                    for a, b, c in ((8, 4, 5), (37, 6, 4), (16, 12, 3))),
            "two products": tuple((expression(term(a, b), term(c, d)),)
                                  for a, b, c, d in ((4, 5, 2, 3), (12, 3, 4, 9), (15, 6, 17, 4))),
        },
        "multiplicative_comparison": {
            "digit scale": ((2, 0), (8, 16), (6, 54), (7, 70)),
            "wider scale": ((17, 51), (24, 144), (101, 404), (132, 1584)),
        },
        "standard_to_expanded": {
            "zero ones": tuple((10 * n,) for n in range(1, 10)),
            "nonzero ones": tuple((10 * n + 9 - n,) for n in range(1, 9)),
        },
        "expanded_to_standard": {
            "zero ones": tuple((grade4._expanded(n, 0),) for n in range(1, 10)),
            "nonzero ones": tuple((grade4._expanded(n, 9 - n),) for n in range(1, 9)),
        },
        "regroup": {
            "no loose ones": tuple((counts(n, 0),) for n in range(1, 10)),
            "loose ones": tuple((counts(n, 10 - n),) for n in range(1, 10)),
        },
        "compare": {
            "one digit": ((0, 4), (6, 2), (4, 4), (9, 0)),
            "two digits": ((23, 29), (45, 41), (87, 87), (9, 10)),
            "wide": ((301, 307), (999, 1000), (4126, 4126), (12345, 12344)),
        },
        "round10": {
            "one digit": tuple((n,) for n in range(10)),
            "two digits": ((10,), (13,), (24,), (87,), (76,)),
            "wide and carry": ((999,), (1049,), (8037,), (34521,), (999995,)),
        },
        "add": {
            "single column": ((0, 0), (2, 3), (6, 9), (9, 9)),
            "two to three columns": ((57, 26), (99, 78), (427, 96), (999, 1)),
            "wide": ((1972, 508), (90805, 7890), (552804, 371907)),
        },
        "missing_addend": {
            "one digit": ((2, 2), (0, 8), (3, 9), (5, 8)),
            "two to three digits": ((19, 39), (99, 159), (85, 403), (338, 541)),
            "wide": ((361, 4257), (23941, 73104), (652, 700001)),
        },
        "subtract": {
            "one digit": ((6, 2), (7, 0), (8, 8), (9, 4)),
            "two to three digits": ((19, 18), (45, 28), (300, 51), (794, 170)),
            "wide": ((4806, 1597), (73401, 28357), (100001, 99999)),
        },
        "times10": {
            "one digit": tuple((n, 10) for n in (0, 1, 5, 9)),
            "two to three digits": tuple((n, 10) for n in (17, 90, 246, 999)),
            "wide": tuple((n, 10) for n in (1015, 4200, 11089)),
        },
        "times100": {
            "one digit": tuple((n, 100) for n in (0, 1, 3, 8)),
            "two to three digits": tuple((n, 100) for n in (18, 20, 279, 995)),
            "wide": tuple((n, 100) for n in (1025, 8400, 11087)),
        },
        "multiply": {
            "digit facts": ((0, 7), (4, 9), (8, 6), (5, 5), (9, 1)),
            "two to three digits": ((17, 6), (45, 12), (218, 4), (123, 11)),
            "wide": ((1007, 6), (4125, 20), (91, 1204), (10101, 3)),
            "x10": ((3, 10), (31, 10), (417, 10), (1265, 10)),
            "x100": ((6, 100), (37, 100), (265, 100), (5874, 100)),
        },
        "primes_up_to": {
            "one digit": ((0,), (2,), (4,), (6,), (9,)),
            "two digits": ((12,), (17,), (23,), (29,), (43,), (65,)),
            "near ceiling": ((79,), (91,), (99,)),
        },
        "divisors": {
            "one digit": tuple((n,) for n in range(1, 10)),
            "two digits": ((11,), (18,), (24,), (36,), (49,), (61,), (72,), (84,), (96,)),
            "three digits": ((100,),),
        },
        "gcf": {
            "digit inputs": ((1, 7), (2, 6), (4, 8), (6, 9)),
            "two-digit inputs": ((16, 24), (21, 35), (63, 84), (60, 100)),
        },
        "lcm": {
            "digit inputs": ((1, 3), (2, 5), (3, 6), (6, 9)),
            "two-digit inputs": ((15, 20), (18, 24), (27, 45), (42, 63)),
        },
        "exact_divide": {
            "digit divisor": ((1, 7), (2, 6), (6, 48), (9, 81)),
            "wide total": ((12, 132), (25, 375), (63, 504), (146, 1022)),
        },
        "divide_remainder": {
            "one digit": ((0, 5), (8, 3), (9, 2), (7, 7)),
            "two digits": ((35, 9), (48, 7), (99, 11), (83, 17)),
            "wide": ((189, 23), (427, 66), (1125, 193), (3614, 805)),
        },
        "fraction_add": {
            "proper sum": tuple((fraction(a, d), fraction(b, d))
                                for a, b, d in ((0, 2, 5), (2, 3, 8), (4, 0, 7), (11, 8, 24))),
            "at least one": tuple((fraction(a, d), fraction(b, d))
                                  for a, b, d in ((2, 4, 6), (8, 6, 9), (37, 25, 48))),
        },
        "fraction_times_whole": {
            "digit factors": tuple((fraction(a, d), n) for a, d, n in
                                   ((0, 3, 8), (3, 5, 0), (2, 7, 4), (5, 7, 2), (3, 4, 5))),
            "two-digit field": tuple((fraction(a, d), n) for a, d, n in
                                     ((11, 15, 3), (8, 10, 4), (4, 5, 12))),
        },
        "mixed_to_improper": {
            "digit fields": tuple((mixed(*row),) for row in
                                  ((0, 1, 2), (2, 0, 3), (3, 4, 5), (1, 1, 7))),
            "two-digit field": tuple((mixed(*row),) for row in ((2, 3, 11), (10, 3, 7), (7, 2, 13))),
        },
        "improper_to_mixed": {
            "two digits": tuple((fraction(n, d),) for n, d in
                                ((4, 2), (11, 3), (19, 6), (37, 9), (50, 10))),
            "three digits": tuple((fraction(n, d),) for n, d in
                                  ((101, 23), (183, 56), (429, 98))),
        },
        "reduce_fraction": {
            "already reduced": tuple((fraction(n, d),) for n, d in ((1, 7), (8, 9), (19, 21), (15, 22))),
            "reducible": tuple((fraction(n, d),) for n, d in ((4, 12), (15, 20), (30, 36), (64, 96))),
        },
        "fraction_to_decimal": {
            "tenths": tuple((fraction(n, 10),) for n in range(10)),
            "hundredths": tuple((fraction(n, 100),) for n in (0, 1, 9, 10, 21, 42, 59, 70, 98)),
        },
        "decimal_to_fraction": {
            "tenths": tuple(((0, grade4.POINT, n),) for n in range(10)),
            "hundredths": tuple(((0, grade4.POINT, *divmod(n, 10)),)
                                for n in (0, 1, 9, 10, 21, 42, 59, 70, 98)),
        },
        "m_to_cm": {
            "one digit": tuple((n,) for n in (0, 2, 4, 8, 9)),
            "two digits": tuple((n,) for n in (10, 42, 97)),
            "wide": tuple((n,) for n in (201, 780, 1425, 9999)),
        },
        "hr_to_min": {
            "one digit": tuple((n,) for n in (0, 3, 5, 7, 9)),
            "two digits": tuple((n,) for n in (10, 19, 24, 42, 99)),
            "wide": tuple((n,) for n in (104, 252, 951, 1537, 9999)),
        },
        "angle_add": {
            "acute and right": ((5, 4), (8, 4), (42, 49), (25, 65)),
            "obtuse and straight": ((119, 44), (27, 153), (72, 108), (150, 30)),
            "reflex and full": ((170, 100), (304, 46), (145, 215), (180, 180)),
        },
    }
    groups[f"prime{horizon}"] = {
        "one digit": tuple((n,) for n in range(10)),
        "two digits": tuple((n,) for n in range(10, 100)),
        "three digits": tuple((n,) for n in range(100, horizon + 1)),
    }
    expected = {family.name for family in grade4.FAMILIES
                if family.tag != c1.PRIME_TAG or family.name == f"prime{horizon}"}
    assert groups.keys() == expected
    for name, strata in groups.items():
        family = grade4.BY_NAME[name]
        added = {row for rows in strata.values() for row in rows}
        assert len(added) == sum(map(len, strata.values())), name
        baseline = tuple(row for row in (*family.seed, *family.held) if row not in added)
        if baseline:
            strata["S1 cases"] = baseline
        assert all(family.eligible(family.raw(*row)) for rows in strata.values() for row in rows), name
    return groups


def route_options(groups, kernel, *, common=None):
    """Compile rival schedules through production discovery and check C1 truth."""
    groups = {name: tuple(grade4.BY_NAME[name].raw(*givens)
                          for rows in strata.values() for givens in rows)
              for name, strata in groups.items()}
    opts = {}

    def request(name, *, synthesis=(), answers=()):
        family = grade4.BY_NAME[name]
        return discovery.Request(groups[name], family.accepts,
                                 tuple(family.raw(*row) for row in synthesis), answers)

    def add(block, label, names, route):
        if not isinstance(route, discovery.CompiledRoute):
            route = discovery.CompiledRoute(route)
        tags = opts.setdefault(block, {}).setdefault(label, {})
        for name in names:
            item = request(name)
            assert discovery.check_route(route.image, item.prompts, item.accepts), (name, label)
            assert item.tag not in tags or tags[item.tag] == route, (name, label)
            tags[item.tag] = route

    prime_name, = (name for name in groups if grade4.BY_NAME[name].tag == c1.PRIME_TAG)
    prime = c3b.discover_prime(kernel.chain, kernel.notation)
    if prime_name == "prime100":
        item = request(prime_name)
        by_word = {c1.read_prompt(raw, 1).words[0]: raw for raw in item.prompts}
        solved = c3a.acquire_decision(by_word, lambda word, answer: item.accepts(by_word[word], (answer,)))
        layouts = c3a.fit_decision(solved, item.tag).layouts
        rr, = (layout for layout in layouts if layout.axes == "RR")
        assert c3a.verify_decision_certificate(rr)
        add("Prime", "C3a/RR", (prime_name,), rr.image)
    add("Prime", "C3b/inverse", (prime_name,), prime.inverse)
    if common is not None:
        return {key: opts["Prime"] if key == "Prime" else alternatives.copy()
                for key, alternatives in common.items()}

    add("Add/Sub", "C3a/001", ("add", "angle_add", "subtract", "missing_addend"),
        kernel.chain.image)

    prepared = kernel.product.prepared
    names = ("multiply", "times10", "times100")
    rows = tuple(dict.fromkeys(raw for name in names for raw in groups[name]))
    add("Mul", "C3b/prepared", names, prepared)
    add("Mul", "C3b/interned", names, kernel.product.interned)
    shortcuts = discovery.discover_shortcuts(rows, grade4.BY_NAME["multiply"].accepts)
    assert {(shortcut.port, c1.DECIMAL.value(shortcut.word)) for shortcut in shortcuts} == {(1, 10), (1, 100)}
    for selected in ((shortcuts[0],), (shortcuts[1],), shortcuts):
        label = "+".join(f"x{c1.DECIMAL.value(shortcut.word)}" for shortcut in selected)
        add("Mul", f"C3b/prepared+{label}", names, discovery.guarded_shortcuts(prepared, selected))

    arithmetic, divisor, filtering, sieve = kernel.c123[4:8]
    add("C3e arithmetic", "C3e/arithmetic", ("exact_divide", "gcf", "lcm", "reduce_fraction"), arithmetic)
    item = request("multiplicative_comparison")
    good = tuple(candidate for order in permutations(range(2))
                 if discovery.check_route((candidate := discovery.adapt_controller(
                     arithmetic, grade4.EXACT_DIVIDE, item.tag, order)).image, item.prompts, item.accepts))
    assert len(good) == 1
    add("C3e arithmetic", "C3e/arithmetic", ("multiplicative_comparison",), good[0])
    add("Div", "C3e/divisors", ("divisors",), divisor)
    add("Batch", "C3e/Filter", ("primes_up_to",), filtering)
    add("Batch", "C3e/Sieve", ("primes_up_to",), sieve)

    division = c3d.discover_division(kernel.notation)
    for prefix in (False, True):
        label = "C3d/prefix" if prefix else "C3d/single"
        image = c3d.link_c3d(division, prefix=prefix).image
        add("DivRem and improper", label, ("divide_remainder", "improper_to_mixed"), image)
    add("DivRem and improper", "C3e/arithmetic with C3d/prefix", ("divide_remainder",), arithmetic)
    add("DivRem and improper", "C3e/arithmetic with C3d/prefix", ("improper_to_mixed",), image)

    for name, routes in (
        ("compare", discovery.order_routes(groups["compare"], grade4.BY_NAME["compare"].accepts,
                                           kernel.arithmetic)),
        ("round10", (discovery.round_route(groups["round10"], grade4.BY_NAME["round10"].accepts,
                                           kernel.arithmetic),)),
    ):
        assert routes and all(route is not None for route in routes)
        for index, route in enumerate(routes, 1):
            label = f"{'Sub' if name == 'compare' else 'Add'}-backed {index}"
            add(name, label, (name,), route)

    for name in ("hr_to_min", "m_to_cm"):
        item = request(name)
        multiply = lambda left, right: kernel.arithmetic.run("Mul", left, right)
        bindings = discovery.find_constants(item.prompts, item.accepts, multiply)
        assert len(bindings) == 2
        for binding in bindings:
            constant = str(c1.DECIMAL.value(binding.word))
            expression = f"{constant}*n" if binding.port == 0 else f"n*{constant}"
            add(name, f"Mul-backed {expression}", (name,),
                discovery.constant_image(prepared, item.tag, binding))
        binding = bindings[0]

        def preferred(word, binding=binding):
            pair = (binding.word, word) if binding.port == 0 else (word, binding.word)
            return multiply(*pair)

        training = (range(100) if name == "hr_to_min" else range(10))
        scans = discovery.standalone_scans(request(name, synthesis=((n,) for n in training)),
                                           preferred=preferred)
        assert scans, name
        for index, scan in enumerate(scans, 1):
            add(name, f"C3c/scan {index}", (name,), scan)

    order_answers = tuple((label,) for label in (grade4.LESS, grade4.EQUAL, grade4.GREATER))
    for name, training, answers, preferred in (
        ("compare", product(range(100), repeat=2), order_answers,
         lambda a, b: (grade4.LESS if (len(a), a) < (len(b), b)
                       else grade4.GREATER if (len(a), a) > (len(b), b) else grade4.EQUAL,)),
        ("round10", ((n,) for n in range(100)), (),
         lambda word: c1.DECIMAL.word(10 * ((c1.DECIMAL.value(word) + 5) // 10))),
    ):
        scans = discovery.standalone_scans(request(name, synthesis=training, answers=answers),
                                           preferred=preferred)
        assert scans, name
        for index, scan in enumerate(scans, 1):
            add(name, f"C3c/scan {index}", (name,), scan)

    fractions = tuple(grade4._fraction(n, d) for d in (10, 100) for n in range(d))
    decimals = tuple((0, grade4.POINT, *digits) for width in (1, 2)
                     for digits in product(range(10), repeat=width))
    expanded = tuple(grade4._expanded(tens, ones) for tens, ones in product(range(1, 10), range(10)))
    bounded_numbers = tuple(range(300))
    structured_answers = {
        "standard_to_expanded": expanded,
        "expanded_to_standard": bounded_numbers,
        "mixed_expression": bounded_numbers,
        "regroup": tuple(grade4.Form(grade4.COUNTS, (x, y)) for x, y in product(range(9), range(20))),
        "fraction_to_decimal": decimals,
        "decimal_to_fraction": fractions,
    }
    fraction_answers = tuple(grade4._fraction(n, d) for n, d in product(range(100), range(1, 50)))
    structured_answers.update(dict.fromkeys(
        ("fraction_add", "fraction_times_whole", "mixed_to_improper"), fraction_answers))
    for name, answer_universe in structured_answers.items():
        family = grade4.BY_NAME[name]
        outputs = {grade4.render(value): value for value in answer_universe if family.output(value)}
        givens = {raw: family._givens(raw) for raw in groups[name]}

        def accepts(raw, answer):
            if answer in outputs:
                return family.relation(*givens[raw], outputs[answer])
            return family.accepts(raw, answer)

        item = discovery.Request(groups[name], accepts, answers=tuple(outputs))
        routes = discovery.structured_routes(item, kernel.arithmetic)
        assert routes, name
        # Only keep the smallest verified lowering for these fixed questions.
        image = min((route.image for route in routes), key=lambda binary: binary.bits)
        add(name, "C3c/structured", (name,), image)
    return opts


LIMITS = c2.Limits(attention=20, paper=192, ticks=10_000, bits=32_768)
BALANCED = solver.Parameters(H=190)
SCAFFOLDING = replace(BALANCED, H=170, assessment_weight=150, c=50, gamma=8)
EXPECTED = {
    (100, "Balanced"): (Fraction(51978733, 270), 29, 27, 79, 5),
    (120, "Balanced"): (Fraction(124190803, 630), 30, 28, 82, 6),
    (100, "Shortcut exposure"): (Fraction(86475557, 360), 31, 27, 79, 5),
    (100, "Scaffolding"): (Fraction(42281413, 270), 36, 34, 117, 12),
}


def progress(message):
    print(message, file=sys.stderr, flush=True)


def population(groups, *, shortcut_exposure):
    questions = []
    for name, strata in groups.items():
        family = grade4.BY_NAME[name]
        exposure = shortcut_exposure if name in {"times10", "times100"} else 1
        mass = Fraction(1, len(strata))
        questions.append(solver.Question(exposure, tuple(
            solver.Stratum(mass, tuple(
                (practice.raw_key(family.raw(*givens)), Fraction(1, len(rows))) for givens in rows
            )) for rows in strata.values()
        )))
    return solver.Population(tuple(questions))


def build_catalogue(groups, options, kernel):
    checks = defaultdict(dict)
    for name, strata in groups.items():
        family = grade4.BY_NAME[name]
        for rows in strata.values():
            for givens in rows:
                checks[practice.raw_key(family.raw(*givens))][name] = family.accepts
    # Also check the other Prime declaration wherever it accepts this horizon's
    # inscription. Exposure and the active decision controller stay horizon-specific.
    for family in grade4.FAMILIES:
        if family.name not in groups:
            for raw, tests in checks.items():
                if family.eligible(raw):
                    tests[family.name] = family.accepts
    assert {name for tests in checks.values() for name in tests} == grade4.BY_NAME.keys()
    tags = tuple(dict.fromkeys(raw.labels[raw.entries[0]] for raw in checks))
    prompts = {tag: tuple(raw for raw in checks if raw.labels[raw.entries[0]] == tag) for tag in tags}
    # Fixed tag slots preserve paid dispatch sites across the rival schedules.
    slots = {tag: linkage.CodeRef(f"$tag-{tag:03d}") for tag in tags}
    dispatcher = discovery.dispatch_module("$dispatch", slots.items())
    alternatives = {}
    for block, choices in options.items():
        for label, routes in choices.items():
            key = block, label
            modules, linked_routes = {}, {}
            for tag, route in routes.items():
                needed, linked_route = discovery._module_route(route)
                for module in needed:
                    assert modules.setdefault(module.name, module) == module
                slot = linkage.Module(slots[tag].module, (c2.ins(c2.Op.JUMP, linked_route.entry),))
                modules[slot.name] = slot
                linked_routes[tag] = linked_route
            alternatives[key] = modules, linked_routes
    default = {block: (block, next(iter(choices))) for block, choices in options.items()}
    for block, choices in options.items():
        assert all(alternatives[block, label][1].keys() == alternatives[default[block]][1].keys()
                   for label in choices)
    tag_counts = Counter(tag for key in default.values() for tag in alternatives[key][1])
    assert tag_counts == dict.fromkeys(tags, 1), (tag_counts, tags)

    def link(keys):
        modules, routes = {dispatcher.name: dispatcher}, {}
        for key in keys:
            needed, covered = alternatives[key]
            for name, module in needed.items():
                assert modules.setdefault(name, module) == module
            routes.update(covered)
        linked = linkage.link(modules.values(), entry=linkage.CodeRef(dispatcher.name),
                              entries=slots.values(), router=(dispatcher.name,),
                              local_limit=LIMITS.bits)
        return discovery.Installation(linked, routes, {})

    def accepts(raw, answer):
        return all(test(raw, answer) for test in checks[raw].values())

    records, blocks, source_sites = [], [], {}
    for block, choices in options.items():
        schedules = []
        for label in choices:
            key = block, label
            modules, routes = alternatives[key]
            keys = default | {block: key}
            installation = link(keys.values())
            linked = installation.linked
            machine = linked.machine(LIMITS)
            factors = practice.checked_installation_factors(kernel, installation)
            first = len(records)
            for tag, route in routes.items():
                for raw in prompts[tag]:
                    local = route.route.entry_for(raw)
                    address = linked.addresses[route.sites[local]]
                    extracted = discovery.infer_head(linked.image, raw, entry=address)
                    external = route.route.extraction(raw)
                    assert extracted.head == external.head and extracted.binding(raw) == external.binding(raw)
                    try:
                        record = practice.capture(
                            machine, raw, head=extracted.head, binding=extracted.binding(raw),
                            accepts=accepts, sites=linked.sites, factors=factors,
                        )
                    except ValueError as error:
                        raise ValueError(f"{key}, {tuple(checks[raw])}, {raw.labels}: {error}") from error
                    assert any(event.pc == address for event in record.replay.trace), (key, raw)
                    source_sites[len(records)] = linked.sites
                    records.append(record)
            atoms = linkage.module_atoms((dispatcher, *modules.values()))
            footprints = tuple(linked.footprint_atoms(slots[tag]) for tag in routes)
            schedules.append(solver.Schedule(key, tuple(range(first, len(records))), atoms, footprints))
            progress(f"Captured {key}: {len(records) - first} traces")
        blocks.append(solver.Block(block, tuple(schedules)))
    frozen = practice.freeze(records, probe_fuel=1)
    progress(f"Frozen {len(records)} traces, {len(frozen.stages)} scope labels")

    def verify_link(selected):
        return link(schedule.key for schedule in selected).linked

    def replay_winner(design, image):
        machine = image.machine(LIMITS)
        for i in sorted(design.active_records):
            record = frozen.records[i]
            replay = machine.run(record.raw, trace=True)
            assert replay.reason is None and accepts(record.raw, replay.submission)
            assert (replay.submission, replay.ticks, replay.paper) == (
                record.replay.submission, record.ticks, record.replay.paper)
            # Every occurrence retains its exact source instruction under relocation.
            original = source_sites[i]
            assert all(image.sites[new.pc] == original[old.pc]
                       for new, old in zip(replay.trace, record.replay.trace, strict=True))

    catalogue = solver.Catalogue(frozen, tuple(blocks), BALANCED, population(groups, shortcut_exposure=1),
                                 verify_link)
    return catalogue, checks, replay_winner


def verify_faithful_obstructions(catalogue, horizon):
    """Check native readiness diamonds directly against raw ticks."""
    frozen = catalogue.practice
    blocks = {block.key: block.schedules for block in catalogue.blocks}
    full = {stage.head: s for s, stage in frozen.stages.items() if stage.full}

    def incoming(labels):
        return {full[call.head] for s in labels for r in frozen.stages[s].members
                for call in frozen.records[r].invocations if call.head in full}

    base = {18, 27}
    assert not incoming(base)
    assert incoming({289}) == base
    assert incoming({192, 33, 49}) <= base
    assert incoming({113}) == base | {95, 192}
    assert incoming({104}) <= base | {33, 49, 95, 192}
    relevant = base | {33, 49, 95, 104, 113, 192, 289}
    assert all(len(alternatives) == 1 or name in {"Mul", "DivRem and improper"}
               or not any(full[frozen.records[r].head] in relevant
                          for schedule in alternatives for r in schedule.records)
               for name, alternatives in blocks.items())

    def checks(multiply, division):
        choices = {"Mul": multiply, "DivRem and improper": division}
        active = frozenset(r for name, alternatives in blocks.items()
                           for r in choices.get(name, alternatives[0]).records)
        members, required, _ = solver._members(frozen, active)
        selected = {s: members[s] for s in members if full[frozen.stages[s].head] in relevant}
        load = solver._raw_loads(frozen, active, selected, BALANCED.eta)
        return selected, required, lambda stage, held: load(stage, frozenset(held))

    multiplication, division = blocks["Mul"], blocks["DivRem and improper"]
    assert len(multiplication) == 5 and len(division) == 3
    cold_reduce = (247, 208, 208, 208, 208, 244)
    product_loads = (117, 117, 131, 128, 136)
    diamond = (
        (880, 443, 2507, 1600, 1500),
        (880, 398, 2210, 1537, 1500),
        (1550, 191, 1949, 1159, 1500),
        (1240, 209, 1967, 1186, 1500),
        (880, 398, 2210, 1537, 1500),
        (880, 398, 2210, 1537, 1500),
        (1240, 191, 1949, 1159, 1500),
        (1580, 191, 1949, 1159, 1500),
        (1550, 191, 1949, 1159, 1500),
    )
    for multiply, expected in zip(multiplication, product_loads, strict=True):
        for div in division:
            members, required, load = checks(multiply, div)
            assert base | {95, 104, 113, 289} <= required
            if horizon == 100:
                assert tuple(load(289, held) for held in (set(), {18}, {27})) == (178, 90, 114)
            if 192 not in required:
                reduce = sorted(s for s in members if full[frozen.stages[s].head] == 113)
                assert reduce == list(range(113, 119))
                assert tuple(load(s, base | {95}) for s in reduce) == cold_reduce
                assert min(cold_reduce) > BALANCED.H
                continue
            assert load(192, base) == 191 > BALANCED.H
            product_head, = required & {33, 49}
            assert load(product_head, base) == expected <= BALANCED.H
            proper = sorted(s for s in members.keys() - required if full[frozen.stages[s].head] == 192)
            assert proper == list(range(193, 202))
            for stage, row in zip(proper, diamond, strict=True):
                held = base | {stage}
                observed = (load(stage, base), load(192, held), load(104, held),
                            load(104, held | {product_head}), load(104, held | {192}))
                assert tuple(amount * 10 for amount in observed) == row
                first, divrem, overlap, by_product, by_division = observed
                assert max(first, divrem, by_product, by_division) <= BALANCED.H < overlap
    print("Raw faithful certificates **PASS** for all five Mul and three DivRem choices"
          + (" (LCM and Regroup)." if horizon == 100 else " (LCM).") + "\n", flush=True)


def graph_summary(design):
    neighbors = defaultdict(set)
    for source, target in design.covers:
        neighbors[source].add(target)
        neighbors[target].add(source)
    unseen = set(design.stages)
    components = []
    while unseen:
        pending = [min(unseen)]
        component = set()
        while pending:
            node = pending.pop()
            if node in unseen:
                unseen.remove(node)
                component.add(node)
                pending.extend(neighbors[node])
        components.append(tuple(sorted(component)))

    depth = {}
    for stage in sorted(design.stages, key=lambda s: sum(v == s for _, v in design.order)):
        depth[stage] = 1 + max((depth[u] for u, v in design.covers if v == stage), default=0)
    return max(depth.values(), default=0), components


def report(regime, faithful, catalogue, checks, replay_winner, *, workers, expected):
    mode = "faithful" if faithful else "compulsory"
    progress(f"Solving {regime} {mode}")
    start = perf_counter()
    result = solver.solve(catalogue, faithful=faithful, workers=workers)
    solve_wall = perf_counter() - start
    print(f"### {regime} · {mode}\n", flush=True)
    print(f"- A3 status **{result.status}**. Constructor wall {solve_wall:.9f} s, "
          f"compile {result.compile_seconds:.9f} s, search {result.solve_seconds:.9f} s, "
          f"{result.variables:,} variables, {result.constraints:,} constraints.")
    design = result.design
    if faithful:
        assert result.status == "INFEASIBLE" and design is None
        print()
        return result.status
    assert result.status == "OPTIMAL" and design is not None
    progressive = sum(not design.practice.stages[s].full for s in design.stages)
    assert (design.objective, len(design.stages), len(design.covers),
            len(design.order), progressive) == expected
    start = perf_counter()
    solver.verify(catalogue, design, faithful=faithful)
    selected = tuple(next(s for s in block.schedules if s.key == key)
                     for block, key in zip(catalogue.blocks, design.schedules, strict=True))
    image = catalogue.link(selected)
    image.verify_relocation()
    decoded = linkage.BinaryImage.from_bytes(image.image.canonical_bytes)
    assert decoded == image.image
    assert design.bits == image.bits == len(image.image.canonical_bytes) * 8
    replay_winner(design, replace(image, image=decoded))
    check_wall = perf_counter() - start
    depth, components = graph_summary(design)
    print(f"- Independent `verify()`, binary decode equality, relocation and winning-image replay "
          f"**PASS** in {check_wall:.9f} s. Mode total {solve_wall + check_wall:.9f} s.")
    print(f"- `b(B) = {design.bits}`, `(C, D, K, V_p) = {image.image.counts}`, "
          f"max entry footprint {max(image.entry_footprints.values())} bits, "
          f"image SHA-256 `{sha256(image.image.canonical_bytes).hexdigest()}`.")
    print(f"- Exact `J = {design.objective}`, deployment `{design.deployment}`. "
          f"`|V| = {len(design.stages)}`, `|E| = {len(design.covers)}`, "
          f"{len(design.order)} strict pairs, {progressive} progressive stages, "
          f"depth {depth} vertices, {len(components)} weak components.")
    print("- Winning schedules: " + ", ".join(f"`{block} = {label}`" for block, label in design.schedules))
    print("\n```text")
    all_heads = defaultdict(set)
    for i in sorted(design.active_records):
        record = design.practice.records[i]
        all_heads[record.head].update(checks[record.raw])
    for s in sorted(design.stages):
        stage = design.practice.stages[s]
        rows = design.assessments[s]
        mapped = Counter(name for i in rows for name in checks[design.practice.records[i].raw])
        predicate = "full" if stage.full else repr(stage.predicates)
        head = sha256(repr(stage.head.graph).encode()).hexdigest()[:16]
        print(f"V{s} head={head} {dict(sorted(mapped.items()))} "
              f"M4a-auto={predicate} N={design.loads[s]} R={design.references[s]}")
    print()
    for u, v in sorted(design.covers):
        print(f"V{u} -> V{v}")
    print()
    print(f"Weak components = {components}")
    print(f"Isolates = {[nodes[0] for nodes in components if len(nodes) == 1]}")
    calls = Counter(
        (family, tuple(sorted(all_heads.get(invocation.head, ()))))
        for i in design.active_records
        for family in checks[design.practice.records[i].raw]
        for invocation in design.practice.records[i].invocations
    )
    print("Checked factor occurrences (caller family, active receiver families, count)")
    for (family, receivers), count in sorted(calls.items()):
        print(f"{family} -> {receivers or '(internal head)'}: {count}")
    print("```\n", flush=True)
    return result.status


def main():
    if sys.flags.optimize or not sys.dont_write_bytecode:
        raise SystemExit("Run with assertions and PYTHONDONTWRITEBYTECODE=1.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1, help="CP-SAT search workers")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    print(f"CP-SAT search workers: {args.workers}.\n")
    start = perf_counter()
    kernel = discovery.discover_kernel()
    seen = set()
    statuses = []
    common = None
    for horizon in (100, 120):
        begin = perf_counter()
        groups = workloads(horizon)
        expected = set(grade4.BY_NAME) - {f"prime{220 - horizon}"}
        assert groups.keys() == expected
        seen.update(groups)
        options = route_options(groups, kernel, common=common)
        common = options
        catalogue, checks, replay = build_catalogue(groups, options, kernel)
        print(f"## N={horizon} catalogue\n")
        print(f"Construction wall {perf_counter() - begin:.9f} s, {len(checks)} canonical raw prompts, "
              f"{len(catalogue.practice.records)} retained traces, "
              f"{len(catalogue.practice.stages)} potential scope labels.\n")
        for name, strata in groups.items():
            print(f"- `{name}`: " + ", ".join(f"{key} ({len(rows)})" for key, rows in strata.items()))
        print()
        for block in catalogue.blocks:
            if len(block.schedules) > 1:
                print(f"- `{block.key}` rivals: " + ", ".join(
                    f"`{schedule.key[1]}`" for schedule in block.schedules
                ))
        print()
        verify_faithful_obstructions(catalogue, horizon)
        regimes = [("Balanced", BALANCED, 1)]
        if horizon == 100:
            regimes += [("Shortcut exposure", BALANCED, 200), ("Scaffolding", SCAFFOLDING, 1)]
        for name, parameters, exposure in regimes:
            print(f"**{name} parameters** `H={parameters.H}, eta={parameters.eta}, rho={parameters.rho}, "
                  f"c={parameters.c}, gamma={parameters.gamma}, kappa={parameters.kappa}, "
                  f"lambda={parameters.assessment_weight}, beta={parameters.order_weight}, "
                  f"ell={parameters.ell}, L={parameters.storage_limit}`. "
                  f"Exposure {exposure} on each fixed-operand question, 1 elsewhere.\n")
            current = replace(catalogue, parameters=parameters,
                              population=population(groups, shortcut_exposure=exposure))
            for faithful in (False, True):
                statuses.append(report(name, faithful, current, checks, replay, workers=args.workers,
                                       expected=EXPECTED[horizon, name]))
    assert seen == grade4.BY_NAME.keys()
    root = Path(__file__).resolve().parents[1]
    assert not any(root.rglob("__pycache__")) and not any(root.rglob("*.pyc"))
    print(f"Total wall {perf_counter() - start:.9f} s. Eight mode results: {', '.join(statuses)}.")
    assert statuses == ["OPTIMAL", "INFEASIBLE"] * 4


if __name__ == "__main__":
    main()
