"""Discover, optimize, and replay the symbolic Grade 4 E3 benchmark."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from graphlib import CycleError, TopologicalSorter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys
from time import perf_counter

import run_apex_grade4_31 as baseline
from mastery_dag.apex import discovery, grade4_full_c1 as grade4, linkage, practice, solver
from mastery_dag.c123 import c2


REGIMES = {
    100: (
        ("Balanced", baseline.BALANCED, 1),
        ("High shortcut exposure", baseline.BALANCED, 200),
        ("Scaffolding", baseline.SCAFFOLDING, 1),
    ),
    120: (("Balanced", baseline.BALANCED, 1),),
}
LIMITS = baseline.LIMITS
SHORTCUT_EXPOSURE = frozenset(("times10", "times100", "times1000"))
RECORD_FORMATS = {
    "pair": (grade4.base.PAIR, 2),
    "fraction": (grade4.base.FRACTION, 2),
    "mixed": (grade4.base.MIXED, 3),
}


def tag(raw):
    return raw.labels[raw.entries[0]]


def questions(groups, exposure):
    return solver.Population(tuple(
        solver.Question(exposure if name in SHORTCUT_EXPOSURE else 1, tuple(
            solver.Stratum(Fraction(1, len(strata)), tuple(
                (practice.raw_key(grade4.BY_NAME[name].raw(*givens)), Fraction(1, len(rows)))
                for givens in rows
            )) for rows in strata.values()
        )) for name, strata in groups.items()
    ))


def checked_replay(linked, frozen, active, checks, source_sites):
    linked.verify_relocation()
    decoded = linkage.BinaryImage.from_bytes(linked.image.canonical_bytes)
    assert decoded == linked.image and decoded.bits == len(decoded.canonical_bytes) * 8
    assert all(n <= cap for n, cap in zip(decoded.counts, solver.CAPACITIES, strict=True))
    machine = replace(linked, image=decoded).machine(LIMITS)
    families = defaultdict(set)
    for i in sorted(active):
        record = frozen.records[i]
        replay = machine.run(record.raw, trace=True)
        assert replay.reason is None and all(test(record.raw, replay.submission)
                                             for test in checks[record.raw].values())
        assert (replay.submission, replay.ticks, replay.final_paper) == (
            record.replay.submission, record.ticks, record.replay.final_paper)
        prior_sites = source_sites[i]
        for tick, (new, old) in enumerate(zip(replay.trace, record.replay.trace, strict=True), 1):
            assert linked.sites[new.pc] == prior_sites[old.pc]
            if tick < replay.ticks:
                assert linked.sites[new.next_pc] == prior_sites[old.next_pc]
            assert (new.allocated, new.probe, new.edit) == (old.allocated, old.probe, old.edit)
            new_registers = tuple(linked.sites[r - c2._RETURN] if r >= c2._RETURN else r
                                  for r in new.registers)
            old_registers = tuple(prior_sites[r - c2._RETURN] if r >= c2._RETURN else r
                                  for r in old.registers)
            assert new_registers == old_registers
        families[record.head].update(checks[record.raw])
    return decoded, families


def describe_routes(groups, options, kernel):
    checks = defaultdict(dict)
    for name, strata in groups.items():
        family = grade4.BY_NAME[name]
        for rows in strata.values():
            for givens in rows:
                raw = practice.raw_key(family.raw(*givens))
                checks[raw][name] = family.accepts
    for family in grade4.FAMILIES:
        if family.name not in groups:
            for raw, tests in checks.items():
                if family.eligible(raw):
                    tests[family.name] = family.accepts

    def accepts(raw, answer):
        return all(check(raw, answer) for check in checks[raw].values())

    prompts = defaultdict(list)
    for raw in checks:
        prompts[tag(raw)].append(raw)
    native = tuple(dict.fromkeys(route for choices in options.values()
                                 for routes in choices.values() for route in routes.values()))
    native_tags = {tag for choices in options.values() for routes in choices.values() for tag in routes}
    for choices in options.values():
        first = next(iter(choices.values()))
        if len(first) == 1:
            root, = first
            rows = tuple(prompts[root])
            request = discovery.Request(rows, accepts)
            for candidate in discovery._place_routes(request, rows, kernel.arithmetic, kernel.notation, 4):
                if (all(candidate != routes[root] for routes in choices.values())
                        and discovery.check_route(candidate.image, rows, accepts, limits=LIMITS)):
                    name = sha256(candidate.image.canonical_bytes).hexdigest()[:16]
                    choices[name] = {root: candidate}
        for label, routes in tuple(choices.items()):
            for root, route in routes.items():
                if route.image != kernel.product.prepared or route.dispatch:
                    continue
                shortcuts = discovery.discover_shortcuts(prompts[root], accepts, width=4)
                for size in range(1, len(shortcuts) + 1):
                    for guards in combinations(shortcuts, size):
                        candidate = discovery.guarded_shortcuts(route.image, guards, source_tag=root)
                        if any(candidate == other[root] for other in choices.values()):
                            continue
                        if discovery.check_route(candidate.image, prompts[root], accepts, limits=LIMITS):
                            name = sha256(candidate.image.canonical_bytes).hexdigest()[:16]
                            choices[f"{label}+{name}"] = routes | {root: candidate}
    for root, rows in prompts.items():
        if root in native_tags:
            continue
        names = sorted({name for raw in rows for name in checks[raw]})
        started = perf_counter()
        request = discovery.Request(tuple(rows), accepts)
        formats = {grade4.BY_NAME[name].output_kind for name in names}
        kind = next(iter(formats)) if len(formats) == 1 else None
        shape = RECORD_FORMATS.get(kind, kind)
        routes = discovery.discover_extra_routes(request, kernel, native_routes=native,
                                                 answer_shape=shape, limits=LIMITS)
        alternatives = {}
        for route in routes:
            if discovery.check_route(route.image, rows, accepts, limits=LIMITS):
                fingerprint = sha256(route.image.canonical_bytes).hexdigest()[:16]
                alternatives.setdefault(fingerprint, {root: route})
        block = f"tag {root:03d}"
        options[block] = alternatives
        print(f"- {block} ({', '.join(names)}) · {len(rows)} prompts, "
              f"{len(alternatives)} replayed routes, {perf_counter() - started:.3f} s.", flush=True)
    return checks, prompts, accepts, options


def build_catalogue(options, kernel, checks, prompts, accepts, population):
    """Freeze traces in paid dispatch blocks with immutable relocated sites."""
    slots = {root: linkage.CodeRef(f"$tag-{root:03d}") for root in prompts}
    dispatcher = discovery.dispatch_module("$dispatch", slots.items())
    layouts, missing = {}, {}
    for block, choices in options.items():
        alternatives = {}
        for label, routes in choices.items():
            modules, entries = {}, {}
            for root, route in routes.items():
                needed, entry = discovery._module_route(route)
                for module in needed:
                    assert modules.setdefault(module.name, module) == module
                slot = slots[root]
                modules[slot.module] = linkage.Module(slot.module, (c2.ins(c2.Op.JUMP, entry.entry),))
                entries[root] = entry
            key = block, label
            test_dispatch = discovery.dispatch_module("$dispatch", ((root, slots[root]) for root in entries))
            router_delta = 32 * (len(dispatcher.code) - len(test_dispatch.code))
            try:
                linkage.link((*modules.values(), test_dispatch),
                             entry=linkage.CodeRef(test_dispatch.name),
                             local_limit=LIMITS.bits - router_delta,
                             entries=tuple(slots[root] for root in entries), router=(test_dispatch.name,))
            except ValueError as error:
                baseline.progress(f"Rejected {key}: {error}")
                continue
            alternatives[key] = modules, entries
        if alternatives:
            layouts[block] = alternatives
        else:
            missing[block] = ("no compatible linked route" if choices else "no discovered route")

    covered = [root for choices in layouts.values() for root in next(iter(choices.values()))[1]]
    assert len(covered) == len(set(covered))
    absent = prompts.keys() - set(covered)
    active_dispatch = discovery.dispatch_module("$dispatch", ((root, slots[root])
                                                             for root in prompts if root not in absent))
    defaults = {block: next(iter(choices)) for block, choices in layouts.items()}

    def install(keys):
        modules, routes = {active_dispatch.name: active_dispatch}, {}
        for key in keys:
            needed, entries = layouts[key[0]][key]
            for name, module in needed.items():
                assert modules.setdefault(name, module) == module
            routes.update(entries)
        linked = linkage.link(modules.values(), entry=linkage.CodeRef(active_dispatch.name),
                              entries=tuple(slots[root] for root in routes),
                              router=(active_dispatch.name,), local_limit=LIMITS.bits)
        return discovery.Installation(linked, routes, {})

    records, blocks, source_sites = [], [], []
    for block, choices in layouts.items():
        schedules = []
        for key, (modules, entries) in choices.items():
            assert entries.keys() == choices[defaults[block]][1].keys()
            installation = install((defaults | {block: key}).values())
            linked = installation.linked
            machine = linked.machine(LIMITS)
            factors = practice.checked_installation_factors(kernel, installation)
            first = len(records)
            for root, route in entries.items():
                for raw in prompts[root]:
                    entry = linked.addresses[route.sites[route.route.entry_for(raw)]]
                    extracted = discovery.infer_head(linked.image, raw, entry=entry)
                    local = route.route.extraction(raw)
                    assert (extracted.head, extracted.binding(raw)) == (local.head, local.binding(raw))
                    record = practice.capture(machine, raw, head=extracted.head,
                                              binding=extracted.binding(raw), accepts=accepts,
                                              sites=linked.sites, factors=factors)
                    assert any(event.pc == entry for event in record.replay.trace)
                    records.append(record)
                    source_sites.append(linked.sites)
            atoms = linkage.module_atoms((active_dispatch, *modules.values()))
            footprints = tuple(linked.footprint_atoms(slots[root]) for root in entries)
            schedules.append(solver.Schedule(key, tuple(range(first, len(records))), atoms, footprints))
            baseline.progress(f"Captured {key}: {len(records) - first} traces")
        blocks.append(solver.Block(block, tuple(schedules)))
    frozen = practice.freeze(records, probe_fuel=1)

    head_families = defaultdict(set)
    for record in records:
        head_families[record.head].update(checks[record.raw])
    support = {head: set() for head in head_families}
    for record in records:
        support[record.head].update(call.head for call in record.invocations
                                    if call.head in head_families)
    try:
        TopologicalSorter(support).prepare()
    except CycleError as error:
        print("- Potential donation cycle · " + " → ".join(
            "/".join(sorted(head_families[head])) for head in error.args[1]), flush=True)

    def link(selected):
        return install(schedule.key for schedule in selected).linked

    first_schedules = tuple(block.schedules[0] for block in blocks)
    active = {i for schedule in first_schedules for i in schedule.records}
    linked = link(first_schedules)
    decoded, families = checked_replay(linked, frozen, active, checks, source_sites)
    print(f"- Admitted default image · {decoded.bits} bits, {decoded.counts}, "
          f"maximum local footprint {max(linked.entry_footprints.values())} bits, "
          f"{len(active)} full trace replays, {len(families)} normalized heads.", flush=True)
    print("- Default-image shared heads · " + "; ".join(" == ".join(names)
          for names in sorted(tuple(sorted(names)) for names in families.values() if len(names) > 1)))

    if absent:
        blocks.append(solver.Block("unresolved public tags", (),
                                   frozenset(raw for root in absent for raw in prompts[root])))
        families = sorted({name for root in absent for raw in prompts[root] for name in checks[raw]})
        print(f"Unresolved families ({len(families)}) · {', '.join(families)}.", flush=True)
        for block, reason in missing.items():
            print(f"- {block} · {reason}.")
    catalogue = solver.Catalogue(frozen, tuple(blocks), baseline.BALANCED, population, link)
    print(f"- {len(checks)} public prompts, {len(records)} retained traces, "
          f"{len(frozen.stages)} scope labels, {len(blocks)} dispatch blocks.\n", flush=True)
    return catalogue, source_sites, frozenset(absent)


def report(name, horizon, faithful, catalogue, checks, source_sites, *, workers, time_limit):
    mode = "faithful" if faithful else "compulsory"
    print(f"### {name} N={horizon} · {mode}\n", flush=True)
    print("| Status | Variables | Constraints | Compile s | Search s | Total s | "
          "Exact J | Bits and (C,D,K,Vp) | V/E/depth/components/isolates | Proper stages |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: |", flush=True)
    baseline.progress(f"Solving {name} N={horizon} {mode}")
    start = perf_counter()
    try:
        result = solver.solve(catalogue, faithful=faithful, workers=workers, time_limit=time_limit)
    except RuntimeError as error:
        if time_limit is None or str(error) not in {
            "Apex search exhausted its time limit without an exact proof",
            "Apex CP-SAT returned UNKNOWN without an exact proof",
            "Apex CP-SAT returned FEASIBLE without an exact proof",
        }:
            raise
        print(f"| UNPROVEN | — | — | — | — | {perf_counter() - start:.6f} | "
              "— | — | — | — |\n", flush=True)
        return "UNPROVEN"
    wall = perf_counter() - start
    design = result.design
    if design is None:
        assert result.status == "INFEASIBLE"
        print(f"| {result.status} | {result.variables} | {result.constraints} | "
              f"{result.compile_seconds:.6f} | {result.solve_seconds:.6f} | {wall:.6f} | "
              "— | — | — | — |\n", flush=True)
        return result.status

    assert result.status == "OPTIMAL"
    solver.verify(catalogue, design, faithful=faithful)
    selected = tuple(next(s for s in block.schedules if s.key == key)
                     for block, key in zip(catalogue.blocks, design.schedules, strict=True))
    linked = catalogue.link(selected)
    decoded, families = checked_replay(linked, design.practice, design.active_records,
                                       checks, source_sites)
    assert design.bits == decoded.bits

    depth, components = baseline.graph_summary(design)
    progressive = sum(not design.practice.stages[s].full for s in design.stages)
    isolates = tuple(nodes[0] for nodes in components if len(nodes) == 1)
    print(f"| {result.status} | {result.variables} | {result.constraints} | "
          f"{result.compile_seconds:.6f} | {result.solve_seconds:.6f} | "
          f"{perf_counter() - start:.6f} | {design.objective} | {design.bits} {decoded.counts} | "
          f"{len(design.stages)}/{len(design.covers)}/{depth}/{len(components)}/{len(isolates)} | "
          f"{progressive} |\n")
    print(f"Verified {len(design.active_records)} active raw traces. Image SHA-256 "
          f"`{sha256(decoded.canonical_bytes).hexdigest()}`. Deployment `{design.deployment}`.\n")
    print("```text")
    print(f"Winning schedules = {design.schedules}")
    for s in sorted(design.stages):
        stage = design.practice.stages[s]
        names = Counter(name for i in design.assessments[s]
                        for name in checks[design.practice.records[i].raw])
        head = sha256(repr(stage.head.graph).encode()).hexdigest()[:16]
        predicate = "full" if stage.full else repr(stage.predicates)
        print(f"V{s} head={head} {dict(sorted(names.items()))} "
              f"M4a-auto={predicate} N={design.loads[s]} R={design.references[s]}")
    for u, v in sorted(design.covers):
        print(f"V{u} -> V{v}")
    print(f"Weak components = {components}")
    print(f"Isolates = {isolates}")
    print("Automatic head merges")
    for s in sorted(design.stages):
        stage = design.practice.stages[s]
        if stage.full and len(families[stage.head]) > 1:
            print(f"V{s} = {' == '.join(sorted(families[stage.head]))}")
    print("Checked factor occurrences (caller family, active receiver families, count)")
    calls = Counter((family, tuple(sorted(families.get(call.head, ()))))
                    for i in design.active_records
                    for record in (design.practice.records[i],)
                    for family in checks[record.raw]
                    for call in record.invocations)
    for (family, receivers), count in sorted(calls.items()):
        print(f"{family} -> {receivers or '(internal head)'}: {count}")
    print("```\n", flush=True)
    return result.status


def main():
    if sys.flags.optimize or not sys.dont_write_bytecode:
        raise SystemExit("Run with assertions and PYTHONDONTWRITEBYTECODE=1.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--horizon", type=int, choices=REGIMES, action="append")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--time-limit", type=float)
    parser.add_argument("--discovered-slice", action="store_true",
                        help="also solve only the linked families if full discovery fails")
    args = parser.parse_args()
    start = perf_counter()
    kernel = discovery.discover_kernel()
    statuses = []
    for horizon in args.horizon or REGIMES:
        begin = perf_counter()
        print(f"## N={horizon} catalogue\n", flush=True)
        inherited = baseline.workloads(horizon)
        groups = inherited | grade4.new_workloads()
        checks, prompts, accepts, options = describe_routes(
            groups, baseline.route_options(inherited, kernel), kernel)
        catalogue, source_sites, absent = build_catalogue(options, kernel, checks, prompts, accepts,
                                                          questions(groups, 1))
        print(f"Catalogue wall {perf_counter() - begin:.6f} s.\n")
        runs = [("Declared benchmark", catalogue, groups)]
        if absent and args.discovered_slice:
            slice_groups = {name: strata for name, strata in groups.items()
                            if grade4.BY_NAME[name].tag not in absent}
            slice_catalogue = replace(catalogue, blocks=catalogue.blocks[:-1],
                                      population=questions(slice_groups, 1))
            runs.append(("Discovered-slice diagnostic", slice_catalogue, slice_groups))
        for scope, current, represented in runs:
            print(f"**{scope}** · {len(represented)} active family declarations.\n")
            for name, parameters, exposure in REGIMES[horizon]:
                regime = replace(current, parameters=parameters, population=questions(represented, exposure))
                for faithful in (False, True):
                    statuses.append(report(name, horizon, faithful, regime, checks, source_sites,
                                           workers=args.workers, time_limit=args.time_limit))
    root = Path(__file__).resolve().parents[1]
    assert not any(root.rglob("__pycache__")) and not any(root.rglob("*.pyc"))
    print(f"Total benchmark wall {perf_counter() - start:.6f} s.")
    if "UNPROVEN" in statuses:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
