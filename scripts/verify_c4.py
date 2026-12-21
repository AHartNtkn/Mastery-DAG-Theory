"""Replay the C4 Revision 1 workloads on canonical production C2 images."""

import sys
from dataclasses import dataclass, replace
from itertools import product
from time import perf_counter

from mastery_dag.c123 import (
    accepts_separation,
    c1,
    c2,
    c4,
    c4_catalogue,
    discover_decimal,
    discover_euclid,
    discover_zx,
    geometry_answer,
    geometry_prompt,
    link_c4,
    solve_mastery_dag,
    zx_graph,
    zx_structure,
)


@dataclass(frozen=True)
class Case:
    prompt: c1.Incidence
    answer: c1.Incidence
    paper: int
    ticks: int


def require(condition, *evidence):
    if not condition:
        raise AssertionError(evidence)


def binary_machine(image, counts):
    require(image.counts == counts, "image layout", image.counts, counts)
    return c2.Machine(c2.Image.from_bytes(image.canonical_bytes))


def replay(machine, case, overhead=0, *, trace=False):
    run = machine.run(case.prompt, trace=trace, submission=True)
    require(run.reason is None and run.submission == case.answer, "submission", case, run.reason)
    require(run.used == (20, case.paper, case.ticks + overhead, machine.image.bits),
            "C2 charges", run.used, (case.paper, case.ticks + overhead))
    return run


def word_answer(word):
    return c1.Incidence(word, tuple(
        (*c1.EMPTY_SLOTS[:c1.NEXT], i + 1 if i + 1 < len(word) else None,
         *c1.EMPTY_SLOTS[c1.NEXT + 1:])
        for i in range(len(word))
    ), (0,))


def verify_decimal():
    discovery = discover_decimal()
    powers, fold = discovery.powers, discovery.fold
    require(powers == fold, "independent decimal presentations")
    require(powers.codec.reverse and powers.codec.blank == 0, "frozen codec")
    require(powers.rows == ((1, 1, -1, 0), (1, 1, -1, 1))
            and powers.representatives == (((), (), ()), ((1,), (9,), (0,))),
            "residual rows and first representatives", powers.rows, powers.representatives)
    require((len(powers.rejected_codecs), powers.rejected_extensions,
             len(powers.edges), len(powers.tables)) == (19, 1800, 200, 4), "search extent")
    require(all(a + b + state == c + 10 * successor
                for state, (a, b, c), successor in powers.edges), "residual edge law")
    for mode, state in product(range(2), repeat=2):
        table = powers.tables[2 * mode + state]
        require((table.row_origin, table.col_origin) == (0, 0)
                and len(table.rows) == len(table.rows[0]) == 10, "digit table coverage")
        for a, cue in product(range(10), repeat=2):
            value, successor = table.rows[a][cue]
            b, c = (cue, value) if mode == 0 else (value, cue)
            require(0 <= value <= 9 and successor in (0, 1)
                    and a + b + state == c + 10 * successor, "directional cell", mode, state, a, cue)

    machine = binary_machine(discovery.image, (54, 4, 400, 20))
    require(machine.image.bits == 8576, "decimal size")
    workloads = {}
    for head, mode, samples in (
        ("S", c1.ADD_MODES[0], (
            (47, 58, 105, 7, 89), (999, 999, 1998, 10, 122), (0, 0, 0, 4, 63),
            (9, 100, 109, 8, 105), (123456789, 987654321, 1111111110, 28, 320),
        )),
        ("D", c1.ADD_MODES[1], (
            (47, 105, 58, 9, 126), (999, 999, 0, 10, 144), (0, 0, 0, 4, 66),
            (99, 100, 1, 9, 132), (1, 100000000, 99999999, 20, 254),
        )),
    ):
        verifier = c1.AddVerifier(9, mode)
        cases = []
        for first, second, expected, paper, ticks in samples:
            word = c1.DECIMAL.word
            prompt = c1.Prompt(mode.tag, (word(first), word(second)))
            case = Case(prompt.raw, word_answer(word(expected)), paper, ticks)
            require(verifier.accepts(case.prompt, replay(machine, case).submission),
                    "C1 decimal acceptance", first, second, expected)
            cases.append(case)
        workloads[head] = cases

    witness = c1.Prompt(c1.ADD_MODES[1].tag, ((9,) * 63,) * 2).raw
    replay(machine, Case(witness, word_answer((0,)), 190, 2484))
    outside = c1.Prompt(c1.ADD_MODES[1].tag, ((9,) * 64,) * 2).raw
    run = machine.run(outside)
    require(run.reason == "paper limit" and run.root is None, "first paper gap")
    print("Decimal: 400 equal directional cells, 10 table replays, width-63 paper boundary")
    return discovery, machine, workloads


def verify_euclid():
    discovery = discover_euclid()
    intersections = [term for term, accepted in discovery.intersections if accepted]
    normals = [term for term, accepted in discovery.normals if accepted]
    separations = [word for word, accepted in discovery.separations if accepted]
    require((len(discovery.intersections), len(intersections),
             len(discovery.normals), len(normals),
             len(discovery.separations), len(separations)) == (34, 4, 32, 4, 157, 116),
            "Euclid certificate counts")
    i1 = (c4.IP, (c4.C, 0, 1), (c4.C, 1, 0))
    normal = (c4.J, (c4.SUB, 2, 0))
    plane = ((c4.WHOLE, normal),)
    split = ((c4.HP, normal), (c4.HM, normal))
    require((discovery.i1_term, discovery.plane_witness, discovery.split_witness) == (i1, plane, split),
            "first I.1 and I.27 witnesses")
    circles = (i1[1], i1[2])
    require(set(intersections) == {(sign, *order) for sign in (c4.IP, c4.IM)
                                   for order in (circles, circles[::-1])}, "certified intersections")
    require(set(normals) == {(c4.J, (c4.SUB, a, b)) for a, b in ((2, 0), (0, 2), (3, 1), (1, 3))},
            "certified normals")
    require(not accepts_separation("no", normals)
            and not any(accepts_separation(((region, term),), normals)
                        for region, (term, _) in product((c4.HP, c4.HM), discovery.normals)),
            "I.27 split controls")
    machines, cases = {}, {}
    for key, tag, witness, image, metrics in (
        ("I.1", c4.I1_TAG, i1, discovery.i1_image, (21, 7, 20, 672)),
        ("plane", c4.SEP_TAG, plane, discovery.plane_image, (32, 8, 31, 1024)),
        ("split", c4.SEP_TAG, split, discovery.split_image, (55, 15, 54, 1760)),
    ):
        code_slots, paper, ticks, bits = metrics
        machine = binary_machine(image, (code_slots, 0, 0, 0))
        require(machine.image.bits == bits, "geometry size", key)
        raw = geometry_prompt(tag)
        cases[key] = Case(raw, geometry_answer(raw, witness), paper, ticks)
        replay(machine, cases[key])
        names = (101, 103) if tag == c4.I1_TAG else (101, 103, 105, 107)
        renamed = geometry_prompt(tag, names=names)
        replay(machine, Case(renamed, geometry_answer(renamed, witness), paper, ticks))
        mismatched = replace(raw, labels=(126, *raw.labels[1:]))
        stopped = machine.run(mismatched)
        require((stopped.reason, stopped.paper, stopped.ticks) == ("unresolved stop", 0, 3),
                "geometry tag guard", key)
        machines[key] = machine
    print("Euclid: 4/34 intersections, 4/32 normals, 116/157 covers, all three images replayed")
    return discovery, machines, cases


def verify_zx():
    discovery = discover_zx()
    require(discovery.counts == (129, 3137, 1715, 1949), "exact tensor search counts", discovery.counts)
    require(set(discovery.identities) == {(1, 1, c4.G), (1, 1, c4.X)}, "unary wire matches")
    require(set(discovery.blocks) == {(c4.G, c4.G), (c4.X, c4.X), (c4.H, c4.H)}, "total families")
    for color in (c4.G, c4.X):
        expected = {(color + a, color + b): color + (a + b) % 4 for a, b in product(range(4), repeat=2)}
        require(discovery.blocks[color, color] == expected, "certified phase block", color)
    require(discovery.blocks[c4.H, c4.H] == {(c4.H, c4.H): c4.WIRE}, "certified Hadamard block")
    hadamard = c4.tensor(1, 1, c4.H)
    require(all(real or imag for real, imag in hadamard[1])
            and c4.tensor_key(c4.contract(hadamard, hadamard, 1)) == c4.tensor_key(c4.tensor(1, 1, c4.WIRE)),
            "H squared cancels off-diagonal terms despite full Boolean support")
    scalar = c4.tensor_key(c4.tensor(0, 0, c4.WIRE))
    for phase, numerator in ((0, 2), (2, 0)):
        tensor = c4.tensor(0, 0, c4.G + phase)
        require(tensor == (0, ((numerator, 0),)) and c4.tensor_key(tensor) != scalar,
                "zero-leg green scalar", phase)

    machine = binary_machine(discovery.image, (120, 1, 16, 4))
    require(machine.image.bits == 4192, "ZX size")
    cases = []
    for h, copy_ticks, paper, ticks, zero_ticks in (
        (0, 94, 8, 126, 127), (1, 121, 10, 161, 172),
        (2, 303, 20, 351, 354), (3, 390, 24, 446, 449),
    ):
        exterior = ((1, h, c4.X), (h, 1, c4.X + 2)) if h > 1 else ()
        if h == 0:
            input_wires, output_wires = (0, 1), (0,)
        elif h == 1:
            input_wires, output_wires = (1, 2, 0), (1, 0)
        else:
            input_wires = (h + 2, h + 1, *range(h + 3, 2 * h + 3), *range(1, h + 1), 0)
            output_wires = (h + 1, *range(h + 2, 2 * h + 2), *range(1, h + 1), 0)
        for a, b in product(range(4), repeat=2):
            phase = (a + b) % 4
            inputs = ((h, 1, c4.G + a), (1, h, c4.G + b), *exterior)
            result = ((h, h, c4.G + phase), *exterior)
            wires = output_wires
            if h == 1 and phase == 0:
                result, wires = (), (0,)
            case = Case(zx_graph(inputs, input_wires), zx_graph(result, wires),
                        paper, ticks if phase else zero_ticks)
            traced = (a, b) == (0, 1)
            run = replay(machine, case, trace=traced)
            require(zx_structure(run.submission) == (result, wires), "ZX port ownership and wiring", h, a, b)
            if traced:
                copied = next(i for i, step in enumerate(run.trace) if step.pc == 67)
                require(copied == copy_ticks and run.trace[copied - 1].allocated == paper - 1,
                        "paid graph copy", h, copied)
                require(run.ticks - copied == 32 + 4 * (2 * h), "degree-linear relink", h)
            cases.append(case)
    hadamards = zx_graph(((1, 1, c4.H),) * 2, (1, 2, 0))
    cases.append(Case(hadamards, zx_graph((), (0,)), 9, 151))
    replay(machine, cases[-1])
    red = zx_graph(((1, 1, c4.X),) * 2, (1, 2, 0))
    rejected = machine.run(red, submission=True)
    require(rejected.reason == "unresolved stop" and rejected.submission is None
            and rejected.used == (20, 9, 144, 4192), "rejected red control")
    print("ZX: 129 singles, 3,137 pairs, 65 exact successful replays and one unresolved red control")
    return discovery, machine, cases, red


def compare_trace(standalone, linked, raw, overhead):
    solo = standalone.run(raw, trace=True)
    joined = linked.run(raw, trace=True)
    require((joined.reason, joined.submission, joined.root, joined.final_paper)
            == (solo.reason, solo.submission, solo.root, solo.final_paper), "linked final state")
    steps = joined.trace[overhead:]
    require(len(steps) == len(solo.trace), "linked trace length")
    for first, second in zip(solo.trace, steps):
        require(standalone.image.code[first.pc].op == linked.image.code[second.pc].op
                and first.registers[:15] == second.registers[:15]
                and (first.allocated, first.probe, first.edit) == (second.allocated, second.probe, second.edit),
                "linked transition", first.pc, second.pc)


def verify_link_and_catalogue(decimal, euclid, zx):
    add, add_machine, add_cases = decimal
    geo, geo_machines, geo_cases = euclid
    diagrams, zx_machine, zx_cases, red = zx
    images, workloads = {}, {}
    overheads = {"S": 4, "D": 4, "I.1": 2, "I.27": 3, "ZX": 4}
    # A shared FAIL saves three slots in the split image, which must fit C+D <= 256.
    for policy, counts, bits in (("plane", (231, 5, 416, 24), 14592), ("split", (251, 5, 416, 24), 15232)):
        image = link_c4(add, geo, diagrams, split=policy == "split")
        machine = binary_machine(image, counts)
        require(image.bits == bits, "linked size", policy, image.bits)
        cases = {**add_cases, "I.1": (geo_cases["I.1"],), "I.27": (geo_cases[policy],), "ZX": zx_cases}
        solo = {"S": add_machine, "D": add_machine, "I.1": geo_machines["I.1"],
                "I.27": geo_machines[policy], "ZX": zx_machine}
        workload = {}
        for head, examples in cases.items():
            for case in examples:
                replay(machine, case, overheads[head])
            compare_trace(solo[head], machine, examples[-1].prompt, overheads[head])
            workload[head] = tuple((case.prompt, case.answer) for case in examples)
        compare_trace(zx_machine, machine, red, 4)
        unknown = machine.run(c1.render_words(126, ()))
        require((unknown.reason, unknown.paper, unknown.ticks) == ("unresolved stop", 0, 8),
                "linked tag guard", policy)
        workloads[policy] = workload
        images[policy] = image
        print(f"Linked {policy}: {bits:,} bits, 77 successful replays and one unresolved red control")

    catalogue = c4_catalogue(images["plane"], images["split"], workloads)
    require(catalogue.atom_bits == {name: image.bits for name, image in images.items()}
            and {frozenset(pair) for pair in catalogue.incompatible} == {frozenset(images)},
            "mutually exclusive image footprints")
    shared_prices = {"S": 719, "D": 742, "I.1": 22, "ZX": 17827}
    for rows, deploy in ((catalogue.rehearsals, False), (catalogue.deployments, True)):
        expected = set()
        for atom, sep in (("plane", 34), ("split", 57)):
            for head, price in {**shared_prices, "I.27": sep}.items():
                expected.add((f"{head}:deploy" if deploy else head, frozenset({atom}),
                              frozenset({head}) if deploy else frozenset(), price))
        require({(row.head, row.atoms, row.support, row.price) for row in rows} == expected
                and len(rows) == len(expected), "measured C5 rows", deploy)

    for policy, expected_objective in (("plane", 38693), ("split", 38739)):
        selected = catalogue if policy == "plane" else replace(
            catalogue,
            rehearsals=tuple(row for row in catalogue.rehearsals if "split" in row.atoms),
            deployments=tuple(row for row in catalogue.deployments if "split" in row.atoms),
        )
        result = solve_mastery_dag(selected)
        design = result.design
        require(result.status == "OPTIMAL" and design is not None
                and design.objective == result.bound == expected_objective
                and design.atoms == {policy} and design.bits == images[policy].bits
                and design.skills == set(catalogue.skills) and not design.order and not design.covers,
                "C5 certified optimum", policy, result)
        print(f"C5 {policy}: objective {expected_objective:,}, five skills, zero prerequisite edges")
    blocked = solve_mastery_dag(replace(catalogue, budget=images["plane"].bits - 1))
    require(blocked.status == "INFEASIBLE" and blocked.design is None, "linked atom bit cap")


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    require(not any(name == "ortools" or name.startswith("ortools.") for name in sys.modules),
            "OR-Tools should load only when solving")
    verify_link_and_catalogue(verify_decimal(), verify_euclid(), verify_zx())
    print(f"Complete C4 verification ({perf_counter() - start:.3f} s)")


if __name__ == "__main__":
    main()
