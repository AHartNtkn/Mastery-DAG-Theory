"""Solve the Grade 4 benchmark regimes and independently replay their winners."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isfinite
from pathlib import Path
import sys
from time import perf_counter

from apex_evidence import grade_training, requests
from mastery_dag.apex import discovery, linkage, practice, solver
from mastery_dag.c123 import c1, c2
from reference_grade4 import grade4_c1 as grade4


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


LIMITS = c2.Limits(paper=98_304, ticks=3_000_000)
BALANCED = solver.Parameters(H=190)
SCAFFOLDING = replace(BALANCED, H=170, assessment_weight=150, c=50, gamma=8)


# Select independent evidence populations by C1 family, before discovery.
EVIDENCE = {
    "mixed_expression": "MixedExpr",
    "multiplicative_comparison": "ExactDiv",
    "standard_to_expanded": "Expand",
    "expanded_to_standard": "Contract",
    "regroup": "Regroup",
    "compare": "Order",
    "round10": "Round10",
    "add": "Add",
    "missing_addend": "Sub",
    "subtract": "Sub",
    "times10": "Mul",
    "times100": "Mul",
    "multiply": "Mul",
    "prime100": "Prime",
    "prime120": "Prime",
    "divisors": "Divisors",
    "gcf": "GCF",
    "lcm": "LCM",
    "exact_divide": "ExactDiv",
    "divide_remainder": "DivRem",
    "fraction_add": "FractionAdd",
    "mixed_to_improper": "MixedToImproper",
    "improper_to_mixed": "ImproperToMixed",
    "reduce_fraction": "Reduce",
    "m_to_cm": "Metres",
    "hr_to_min": "Hours",
    "angle_add": "Add",
}


def progress(message):
    print(message, file=sys.stderr, flush=True)


def population(groups, *, shortcut_exposure):
    return solver.Population(tuple(
        solver.Question(shortcut_exposure if name in {"times10", "times100"} else 1, tuple(
            solver.Stratum(Fraction(1, len(strata)), tuple(
                (practice.raw_key(grade4.BY_NAME[name].raw(*givens)), Fraction(1, len(rows)))
                for givens in rows
            )) for rows in strata.values()
        )) for name, strata in groups.items()
    ))


def grade_requests(groups):
    evidence = requests()
    supplemental = grade_training()
    checks, tags = defaultdict(dict), defaultdict(dict)
    for name, strata in groups.items():
        family = grade4.BY_NAME[name]
        for rows in strata.values():
            for givens in rows:
                raw = practice.raw_key(family.raw(*givens))
                checks[raw][name] = family.accepts
                tags[family.tag][raw] = None
    families = defaultdict(list)
    for family in grade4.FAMILIES:
        families[family.tag].append(family)
        for raw, tests in checks.items():
            if family.eligible(raw):
                tests[family.name] = family.accepts
    assert {name for tests in checks.values() for name in tests} == grade4.BY_NAME.keys()

    deployed, names = {}, {}
    for tag, prompts in tags.items():
        fitting = {}
        wider_law = None
        declared = families[tag]
        for family in declared:
            if family.name not in groups:
                continue
            if family.name in supplemental:
                fitting.update(supplemental[family.name])
                continue
            source = evidence[EVIDENCE[family.name]]
            if tag == source.tag:
                wider_law = source.call_accepts
            for raw, answers in source.solved:
                if tag != source.tag:
                    parsed = grade4._read(raw, (source.tag, family.arity))
                    assert parsed is not None
                    fields = parsed.fields[::-1] if family.name == "missing_addend" else parsed.fields
                    if not family._valid(fields):
                        continue
                    raw = practice.raw_key(family.raw(*fields))
                fitting[raw] = answers
            # Shared tags expose the same evidence. Public checks still
            # conjoin all eligible family obligations at each prompt.
            break

        def accepts(raw, answer, declared=tuple(declared), fitting=fitting):
            obligations = tuple(family for family in declared if family.eligible(raw))
            return (all(family.accepts(raw, answer) for family in obligations) if obligations
                    else answer in fitting.get(raw, ()))

        assert fitting and all(accepts(raw, answer) for raw, answers in fitting.items()
                               for answer in answers)
        @lru_cache(maxsize=16384)
        def call_accepts(raw, answer, declared=tuple(declared), accepts=accepts, wider=wider_law):
            if any(family.eligible(raw) for family in declared):
                return accepts(raw, answer)
            return accepts(raw, answer) or (wider is not None and wider(raw, answer))

        deployed[tag] = discovery.Request(tuple(prompts), accepts, solved=tuple(fitting.items()),
                                          call_accepts=call_accepts)
        names[tag] = " / ".join(family.name for family in declared if family.name in groups)
    return deployed, names, checks


def grade_routes(deployed, horizon, previous):
    if previous is None:
        progress(f"N={horizon}: discovering routes jointly over {len(deployed)} public tags")
        return discovery.discover_routes(deployed.values(), limits=LIMITS)

    earlier, routes = previous
    assert tuple(deployed) == tuple(earlier)
    checked = []
    progress(f"N={horizon}: replaying the jointly discovered library on additional public prompts")
    for tag, rivals in zip(earlier, routes, strict=True):
        prior, current = earlier[tag], deployed[tag]
        known = set(prior.prompts)
        assert current.solved == prior.solved and known <= set(current.prompts)
        # The Grade families and fitting law are shared across horizons.
        deployed[tag] = request = replace(prior, prompts=current.prompts)
        extra = tuple(dict.fromkeys(raw for raw in current.prompts if raw not in known))
        if not extra:
            checked.append(rivals)
            continue
        retained = []
        for route in rivals:
            checker = practice.checked_factors(
                route.linked, {item.module.name: item for item in route.contracts},
                public_entries=(route.linked.entry,),
            )
            try:
                ticks, paper = discovery._route_meters(checker, request, LIMITS, extra)
            except ValueError:
                continue
            retained.append(replace(route, ticks=max(route.ticks, ticks), paper=max(route.paper, paper)))
        checked.append(tuple(retained))
    return tuple(checked)


def build_catalogue(groups, horizon, deployed, names, checks, found):
    partitions = {}
    route_by_switch = {}
    missing = []
    for tag, routes in zip(deployed, found, strict=True):
        name = names[tag]
        progress(f"N={horizon}: {name} has {len(routes)} certified rivals")
        if not routes:
            missing.append(name)
            continue
        partitions[name] = tuple({tag: route} for route in routes)
        for index, route in enumerate(routes):
            route_by_switch[name, index] = {tag: route}
    if missing:
        raise AssertionError(f"No G1 controller passed the original Grade 4 prompts: {missing}")
    catalogue = discovery.build_catalogue(
        deployed.values(), partitions=partitions, parameters=BALANCED,
        population=population(groups, shortcut_exposure=1), limits=LIMITS, probe_fuel=1,
    )
    assert all(block.schedules for block in catalogue.blocks), [
        block.key for block in catalogue.blocks if not block.schedules
    ]
    progress(f"Frozen {len(catalogue.practice.records)} traces and "
             f"{len(catalogue.practice.stages)} scope labels")
    return catalogue, checks, route_by_switch


def readiness_envelope(catalogue):
    """Bracket readiness with all available heads and with every head taught cold."""
    heads = {stage.head for stage in catalogue.practice.stages.values() if stage.full}

    def mandatory_uncovered(record):
        covered = end = 0
        intervals = sorted((call.start, call.stop) for call in record.invocations if call.head in heads)
        for start, stop in intervals:
            if stop > end:
                covered += stop - max(end, start)
                end = stop
        return record.ticks - covered

    def peak(schedule, measure):
        return max(measure(catalogue.practice.records[i]) for i in schedule.records)

    bounds = {}
    selected = []
    for block in catalogue.blocks:
        bounds[block.key] = min(peak(schedule, mandatory_uncovered) for schedule in block.schedules)
        selected.append(min(block.schedules, key=lambda schedule: peak(schedule, lambda row: row.ticks)))
    bottleneck = max(bounds, key=bounds.get)
    # In the earliest selected stage containing a record, local preparation
    # can earn practice but cannot cover that record.
    lower = catalogue.parameters.eta * bounds[bottleneck]
    cold = max(peak(schedule, lambda row: row.ticks) for schedule in selected)
    return bottleneck, lower, cold


def replay_winner(design, image, checks, routes):
    installation = discovery.install(routes, local_limit=LIMITS.bits)
    factors = practice.checked_factors(image, installation.contracts,
                                       public_entries=installation.public_entries)
    assert factors.linked.image is image.image
    machine = image.machine(LIMITS)
    assert {design.practice.records[i].raw for i in design.active_records} == checks.keys()
    for i in sorted(design.active_records):
        record = design.practice.records[i]
        extraction = installation.extraction(record.raw)
        traced = practice.capture(
            machine, record.raw, head=extraction.head, binding=extraction.binding(record.raw),
            accepts=lambda raw, answer: all(check(raw, answer) for check in checks[raw].values()),
            sites=image.sites, factors=factors, clock=record.clock, keep_trace=True,
        )
        replay = traced.replay
        assert (replay.submission, replay.ticks, replay.paper) == (
            record.replay.submission, record.ticks, record.replay.paper)
        assert traced.invocations == record.invocations
        assert traced.measures == record.measures and traced.probe_ticks == record.probe_ticks
        assert (traced.head, traced.binding) == (record.head, record.binding)
        for actual, expected in zip(replay.probes, record.replay.probes, strict=True):
            assert actual[2:] == expected[2:]
            assert image.image.tables[actual[1]] == record.machine.image.tables[expected[1]]
        assert all(a == b for a, b in zip(traced.keys, record.keys, strict=True))


def verify_design(design, faithful, catalogue, checks, routes):
    start = perf_counter()
    solver.verify(catalogue, design, faithful=faithful)
    keys = set(design.schedules)
    selected = tuple(next(s for s in block.schedules if s.key in keys)
                     for block in catalogue.blocks)
    image = catalogue.link(selected)
    image.verify_relocation()
    decoded = linkage.BinaryImage.from_bytes(image.image.canonical_bytes)
    assert decoded == image.image
    assert design.bits == image.bits == len(image.image.canonical_bytes) * 8
    replay_winner(design, replace(image, image=decoded), checks,
                  {tag: route for s in selected for tag, route in routes[s.key].items()})
    print(f"- Independent certification, binary decode, relocation and complete checked replay "
          f"**PASS** in {perf_counter() - start:.3f} s.")
    print(f"- Linked image {design.bits} bits, sections {image.image.counts}, "
          f"max entry footprint {max(image.entry_footprints.values())} bits, "
          f"SHA-256 `{sha256(image.image.canonical_bytes).hexdigest()}`.")
    progressive = sum(not design.practice.stages[s].full for s in design.stages)
    print(f"- Exact `J = {design.objective}`, deployment `{design.deployment}`. "
          f"{len(design.stages)} stages, "
          f"{len(design.covers)} covers, {len(design.order)} strict pairs, "
          f"{progressive} proper stages.")
    family_for_head = defaultdict(set)
    for i in design.active_records:
        record = design.practice.records[i]
        family_for_head[record.head].update(checks[record.raw])
    available_heads = defaultdict(set)
    for block in catalogue.blocks:
        for schedule in block.schedules:
            for i in schedule.records:
                record = catalogue.practice.records[i]
                available_heads[record.head].update(checks[record.raw])
    stage_names = {
        label: f"{' / '.join(sorted(family_for_head[design.practice.stages[label].head]))} [{label}]"
        for label in design.stages
    }
    print(f"- Peak acquisition load `{max(design.loads.values())}` at H={design.parameters.H}.")
    if design.covers:
        print("- DAG covers " + ", ".join(
            f"`{stage_names[tail]} → {stage_names[head]}`"
            for tail, head in sorted(design.covers, key=lambda edge: tuple(map(stage_names.get, edge)))
        ) + ".")
    def callee_name(head):
        if head in family_for_head:
            return ' / '.join(sorted(family_for_head[head]))
        if head in available_heads:
            return ' / '.join(sorted(available_heads[head])) + ' (unselected head)'
        return 'internal'

    calls = Counter(
        (family, callee_name(invocation.head))
        for i in design.active_records
        for family in checks[design.practice.records[i].raw]
        for invocation in design.practice.records[i].invocations
    )
    if calls:
        print("- Checked call occurrences " + ", ".join(
            f"`{caller} → {callee}: {count}`"
            for (caller, callee), count in sorted(calls.items())
        ) + ".")
    print(flush=True)


def report(regime, faithful, catalogue, checks, routes, *, workers, time_limit, incumbent=None):
    mode = "faithful" if faithful else "compulsory"
    progress(f"Solving {regime} {mode}")
    start = perf_counter()
    result = solver.solve(catalogue, faithful=faithful, workers=workers, time_limit=time_limit,
                          incumbent=incumbent)
    solve_wall = perf_counter() - start
    print(f"### {regime} · {mode}\n", flush=True)
    print(f"- Apex status **{result.status}**. Constructor wall {solve_wall:.3f} s, "
          f"compile {result.compile_seconds:.3f} s, search {result.solve_seconds:.3f} s, "
          f"{result.variables:,} variables, {result.constraints:,} constraints.")
    design = result.design
    if result.status in {"INFEASIBLE", "UNKNOWN"}:
        assert design is None
        if result.lower_bound is not None:
            print(f"- Proved lower bound `{result.lower_bound}`.")
        print()
        return result
    assert result.status in {"OPTIMAL", "FEASIBLE"} and design is not None, result
    assert result.lower_bound is not None and result.lower_bound <= design.objective
    if result.status == "OPTIMAL":
        assert result.lower_bound == design.objective
    gap = design.objective - result.lower_bound
    relative = gap / design.objective if design.objective else Fraction(0)
    print(f"- Proved lower bound `{result.lower_bound}`. Absolute gap `{gap}`, "
          f"relative gap `{relative}` ({100 * float(relative):.6f}%).")
    verify_design(design, faithful, catalogue, checks, routes)
    return result


def main():
    if sys.flags.optimize or not sys.dont_write_bytecode:
        raise SystemExit("Run with assertions and PYTHONDONTWRITEBYTECODE=1.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1, help="CP-SAT search workers")
    parser.add_argument("--time-limit", type=float, default=90, help="search seconds per regime")
    parser.add_argument("--proof-time-limit", type=float,
                        help="search seconds for H=190 regimes requiring a proof")
    args = parser.parse_args()
    proof_budget = args.time_limit if args.proof_time_limit is None else args.proof_time_limit
    if args.workers < 1 or any(t <= 0 or not isfinite(t) for t in (args.time_limit, proof_budget)):
        parser.error("workers and time limit must be positive")
    print(f"CP-SAT search workers {args.workers}. Search limits {proof_budget:g} s at H=190 "
          f"and {args.time_limit:g} s at H=170.\n")
    start = perf_counter()
    statuses, failed = [], []
    previous = None
    for horizon in (100, 120):
        begin = perf_counter()
        groups = workloads(horizon)
        deployed, names, checks = grade_requests(groups)
        found = grade_routes(deployed, horizon, previous)
        previous = deployed, found
        catalogue, checks, routes = build_catalogue(groups, horizon, deployed, names, checks, found)
        print(f"## N={horizon} catalogue\n")
        print(f"Construction wall {perf_counter() - begin:.3f} s, {len(checks)} canonical prompts, "
              f"{len(catalogue.practice.records)} retained traces, "
              f"{len(catalogue.practice.stages)} potential scope labels.\n")
        for block in catalogue.blocks:
            print(f"- `{block.key}` has {len(block.schedules)} checked schedules")
        bottleneck, floor, cold = readiness_envelope(catalogue)
        print(f"\nOptimistic earliest-stage load is at least {floor} at `{bottleneck}`. "
              f"The minimum peak with every head taught cold is {cold}.\n")
        regimes = [("Balanced", BALANCED, 1)]
        if horizon == 100:
            regimes.append(("Shortcut exposure", BALANCED, 200))
        regimes.append(("Scaffolding", SCAFFOLDING, 1))
        for name, parameters, exposure in regimes:
            print(f"**{name}** has H={parameters.H}, exposure {exposure} on each fixed-operand "
                  "question and 1 elsewhere.\n")
            current = replace(catalogue, parameters=parameters,
                              population=population(groups, shortcut_exposure=exposure))
            budget = proof_budget if parameters.H == 190 else args.time_limit
            incumbent = None
            for faithful in (True, False):
                result = report(name, faithful, current, checks, routes, workers=args.workers,
                                time_limit=budget, incumbent=incumbent)
                status = result.status
                incumbent = result.design
                statuses.append(status)
                if status in {"INFEASIBLE", "UNKNOWN"} or (parameters.H == 190 and status != "OPTIMAL"):
                    failed.append((horizon, name, faithful, status))
    root = Path(__file__).resolve().parents[1]
    assert not any(root.rglob("__pycache__")) and not any(root.rglob("*.pyc"))
    print(f"Total wall {perf_counter() - start:.3f} s. Mode results {', '.join(statuses)}.")
    assert not failed, f"Regimes missing the requested certificate: {failed}"


if __name__ == "__main__":
    main()
