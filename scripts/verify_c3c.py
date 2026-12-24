"""Reproduce C3c Revision 1 on canonical production C2 binary images."""

import sys
from itertools import product
from time import perf_counter

from mastery_dag.c123 import c1, c2, solve_mastery_dag
from reference_grade4 import c3c, grade4_c1 as grade4


WORD = c1.DECIMAL.word
FAMILIES = grade4.BY_NAME


def form(tag, *fields):
    return grade4.Form(tag, fields)


def add(left, right):
    return form(grade4.EXPR_ADD, left, right)


def mul(left, right):
    return form(grade4.EXPR_MUL, left, right)


def expanded(tens, ones):
    return add(mul(tens, 10), ones)


def fraction(numerator, denominator):
    return form(grade4.FRACTION, numerator, denominator)


def expression_value(tree):
    if type(tree) is int:
        return tree
    left, right = map(expression_value, tree.fields)
    if tree.tag == grade4.EXPR_ADD:
        return left + right
    assert tree.tag == grade4.EXPR_MUL
    return left * right


def machine(image, *, global_only=False):
    decoded = c2.Image.from_bytes(image.canonical_bytes)
    assert decoded == image
    return c2.Machine(decoded, skill_limits=None if global_only else c2.SkillLimits())


def replay(vm, family, givens, *, expected=None):
    raw = family.raw(*givens)
    assert raw == grade4.render(form(family.tag, *givens))
    run = vm.run(raw, submission=True)
    assert run.reason is None and family.accepts(raw, run.submission), (
        family.name, givens, run.reason, run.submission,
    )
    if expected is not None:
        assert run.output == expected, (family.name, givens, run.output, expected)
    return run.paper, run.ticks


def scan_rows(train, answer, word=WORD):
    return tuple((tuple(map(word, givens)), answer(*givens)) for givens in train)


def scan_certificate(name, scan):
    assert scan.reverse and scan.blank == 0
    for state, table in enumerate(scan.tables):
        for cue, (emission, successor) in table.items():
            if name == "Order":
                a, b = cue
                label = (scan.labels[state] if a == b
                         else grade4.LESS if a < b else grade4.GREATER)
                assert scan.labels[0] == grade4.EQUAL and scan.labels[successor] == label
            else:
                a, = cue
                factor = 6 if name == "Hours" else 1
                assert factor * a + state == emission + 10 * successor
    if name == "Round":
        assert scan.initial == {(a,): (0, int(a >= 5)) for a in range(10)}
    else:
        assert scan.initial is None


def verify_scans():
    def order(x, y):
        return grade4.LESS if x < y else grade4.GREATER if x > y else grade4.EQUAL

    hours_train = tuple((n,) for n in range(100) if n % 10 not in (2, 5))
    hours_held = tuple((n,) for n in (12, 25, 105, 360, 9999, 9999999))
    singles = tuple((n,) for n in range(10))
    jobs = (
        ("Order", "compare", product(range(100), repeat=2),
         ((99, 100), (1000, 999), (9999999, 9999999), (307, 301), (0, 10000),
          (100200, 100199)), order, None, (3, 0, 0)),
        ("Round", "round10", ((n,) for n in range(100)),
         tuple((n,) for n in (195, 905, 999, 1000, 1234, 1235, 9995, 9999, 9999995)),
         lambda n: WORD(((n + 5) // 10) * 10), None, (2, 0, 1)),
        ("Metres", "m_to_cm", singles, ((12,), (105,), (9999,), (9999999,)),
         lambda n: WORD(100 * n), None, (1, 2, 0)),
        ("Hours", "hr_to_min", hours_train, hours_held,
         lambda n: WORD(60 * n), None, (6, 1, 1)),
        ("Printed ×10", "times10", singles, ((12,), (23,), (380,), (9999,)),
         lambda n: WORD(10 * n), 10, (1, 1, 0)),
        ("Printed ×100", "times100", singles, ((12,), (23,), (999,), (9999,)),
         lambda n: WORD(100 * n), 100, (1, 2, 0)),
    )
    for name, family_name, train, held, answer, factor, layout in jobs:
        family = FAMILIES[family_name]
        train = tuple(train)
        assert not set(train) & set(held)
        rows = scan_rows(train, answer)
        scan = c3c.fit_scan(rows)
        assert (len(scan.tables), scan.prefix, scan.flush) == layout
        scan_certificate(name, scan)
        vm = machine(c3c.compile_scan(family.tag, scan, fixed=WORD(factor) if factor else None))
        peaks = []
        for givens in (*train, *held):
            want = answer(*givens)
            raw_givens = (*givens, factor) if factor is not None else givens
            peaks.append(replay(vm, family, raw_givens, expected=(want,) if type(want) is int else want))
        if factor is not None:
            wrong = 100 if factor == 10 else 10
            for given in (wrong, 1000, 1):
                result = vm.run(grade4.render(form(family.tag, 12, given)))
                assert result.reason is not None and result.paper == 0 and result.root is None
        if name == "Hours":
            hours = vm
        paper, ticks = map(max, zip(*peaks))
        print(f"{name}: {len(rows)} + {len(held)} binary replays, "
              f"{vm.image.bits:,} bits, peaks {paper} cells / {ticks} ticks")
    return hours, hours_train, hours_held


def verify_scan_variants():
    # These tiny relations exercise printed traversal, a two-event drain, and
    # unary classification, which the Grade 4 winners do not combine.
    rows = tuple(((word,), answer) for word, answer in (
        ((0,), (0,)), ((1,), (1, 1, 1)), ((0, 1), (0, 1, 1, 1)),
        ((1, 1), (1, 1, 1, 1)), ((0, 0, 1), (0, 0, 1, 1, 1)),
        ((0, 1, 1), (0, 1, 1, 1, 1)), ((1, 0, 1), (1, 1, 1, 1, 1)),
        ((1, 1, 1), (1, 1, 1, 1, 1)),
    ))
    scan = c3c.fit_scan(rows, (0, 1))
    assert (scan.reverse, scan.prefix, scan.flush, len(scan.tables)) == (False, 0, 2, 3)
    vm = machine(c3c.compile_scan(90, scan))
    run = vm.run(c1.render_words(90, ((1, 0, 0, 0, 1),)))
    assert run.reason is None and run.output == (1, 1, 1, 0, 1, 1, 1)

    labels = c3c.fit_scan(((((0,),), 12), (((1,),), 13), (((1, 1),), 13)), (0, 1))
    assert not labels.reverse and labels.labels == (12, 13)
    vm = machine(c3c.compile_scan(90, labels))
    for word, answer in (((0, 0, 0, 1, 0), 13), ((0,), 12)):
        run = vm.run(c1.render_words(90, (word,)))
        assert run.reason is None and run.output == (answer,)


def verify_arithmetic(library):
    for state, (add_cells, sub_cells) in enumerate(zip(library.add.tables, library.sub.tables)):
        assert len(add_cells) == len(sub_cells) == 100
        for (a, b), (z, successor) in add_cells.items():
            assert a + b + state == z + 10 * successor
        for (z, a), (b, successor) in sub_cells.items():
            assert z - a - state == b - 10 * successor
    for z in range(100):
        for a in range(z + 1):
            assert library.sub.run((WORD(z), WORD(a))) == WORD(z - a)


def verify_formats(blank):
    blocks = tuple((digits, WORD(int("".join(map(str, digits)))))
                   for width in (1, 2) for digits in product(range(10), repeat=width))
    codec = c3c.fit_short_block(blocks)
    assert codec.left and codec.blank == blank
    for raw, normalized in blocks:
        assert codec.normalize(raw) == normalized and codec.fill(normalized, len(raw)) == raw

    expansions = tuple(expanded(t, u) for t, u in product(range(1, 10), range(10)))
    fractions = tuple(fraction(n, d) for d in (10, 100) for n in range(d))
    decimals = tuple((0, grade4.POINT, *digits) for width in (1, 2)
                     for digits in product(range(10), repeat=width))
    formats = (
        ("standard_to_expanded", tuple(range(10, 100)), expansions),
        ("fraction_to_decimal", fractions, decimals),
        ("decimal_to_fraction", decimals, fractions),
    )
    for name, inputs, outputs in formats:
        family = FAMILIES[name]
        held = (*family.held, (inputs[0],), (inputs[-1],))
        train = tuple((value,) for value in inputs if (value,) not in held)
        assert len(set(held)) == 4 and len(train) + len(held) == len(inputs)
        rows = tuple((args, tuple(y for y in outputs if family.relation(*args, y)))
                     for args in train)
        plan = c3c.fit_routing(rows, blank)
        assert plan is not None
        vm = machine(c3c.compile_routing(family.tag, plan))
        sample = vm.run(family.raw(*held[0]), trace=True)
        entries = {event.next_pc for event in sample.trace if vm.image.code[event.pc].op is c2.Op.CALL}
        assert len(entries) == 1
        entry = entries.pop()
        returns = {event.pc for event in sample.trace if vm.image.code[event.pc].op is c2.Op.RETURN}
        assert returns == {entry + 19}
        paper, ticks = map(max, zip(*(replay(vm, family, args) for args in (*train, *held))))
        print(f"{name}: {len(train)} + {len(held)} binary replays, "
              f"{vm.image.bits:,} bits, peaks {paper} cells / {ticks} ticks")


DEEP = (
    mul(add(123, mul(45, 6)), add(7, 8)),
    add(mul(add(99, 1), add(4, 5)), mul(12, mul(3, 4))),
)


def tree_rows(library):
    tasks = (
        ("MixedExpr", "mixed_expression", ((add(5, mul(7, 8)),), (add(mul(6, 4), 9),)),
         ((add(123, mul(45, 6)),), (add(mul(12, 34), 567),),
          (add(mul(99, 99), mul(123, 45)),))),
        ("Contract", "expanded_to_standard", ((expanded(4, 9),), (expanded(1, 0),)),
         tuple((expanded(t, u),) for t, u in product(range(1, 10), range(10)))),
    )
    for name, family_name, extra, probes in tasks:
        family = FAMILIES[family_name]
        train = (*family.seed, *extra)
        held = (*family.held, *(args for args in probes if args not in train + family.held))
        rows = tuple((tree, WORD(expression_value(tree))) for tree, in train)
        for tree, solution in rows:
            assert family.accepts(family.raw(tree), solution)
        binding = c3c.fit_tree(rows, library)
        assert binding == {grade4.EXPR_ADD: "Add", grade4.EXPR_MUL: "Mul"}
        yield name, family, binding, train, held


def record_rows(library):
    def counts(t, u):
        return form(grade4.COUNTS, t, u)

    def mixed(w, n, d):
        return form(grade4.MIXED, w, n, d)

    def regroup(given):
        tens, ones = given.fields
        return counts(tens - 1, ones + 10)

    def sum_fractions(left, right):
        a, d = left.fields
        return fraction(a + right.fields[0], d)

    def fraction_times(given, whole):
        a, d = given.fields
        return fraction(a * whole, d)

    def improper(given):
        whole, numerator, denominator = given.fields
        return fraction(whole * denominator + numerator, denominator)

    tasks = (
        ("Regroup", "regroup", regroup,
         tuple((counts(t, u),) for t, u in ((4, 0), (6, 0), (1, 7), (8, 1))),
         tuple((counts(t, u),) for t, u in product(range(1, 10), range(10)))),
        ("Sum", "fraction_add", sum_fractions,
         tuple((fraction(a, d), fraction(b, d)) for a, b, d in ((0, 6, 2), (5, 0, 3), (2, 2, 4))),
         ((fraction(999, 1000), fraction(1000, 1000)),)),
        ("Times", "fraction_times_whole", fraction_times,
         tuple((fraction(a, d), w) for a, d, w in ((3, 4, 0), (0, 3, 7), (4, 3, 5))),
         ((fraction(999, 1000), 1234),)),
        ("Improper", "mixed_to_improper", improper,
         tuple((mixed(w, n, d),) for w, n, d in ((0, 1, 2), (2, 0, 3), (3, 4, 5), (1, 1, 7))),
         ((mixed(100, 99, 100),),)),
    )
    for name, family_name, answer, extra, probes in tasks:
        family = FAMILIES[family_name]
        train = (*family.seed, *extra)
        held = (*family.held, *(args for args in probes if args not in train + family.held))
        rows = tuple((args, answer(*args)) for args in train)
        for args, solution in rows:
            assert family.accepts(family.raw(*args), grade4.render(solution))
        assert c3c.fit_routing(tuple((args, (solution,)) for args, solution in rows),
                               library.add.blank) is None
        plan = c3c.fit_record(rows, library)
        assert plan is not None
        assert len(plan.calls) == (2 if name in ("Regroup", "Improper") else 1)
        yield name, family, plan, train, held


def verify_structured(library):
    primitives = tuple((name, FAMILIES[family], name, FAMILIES[family].seed, FAMILIES[family].held)
                       for name, family in (("Add", "add"), ("Sub", "subtract"), ("Mul", "multiply")))
    tasks = (*primitives, *tree_rows(library), *record_rows(library))
    for name, family, plan, train, held in tasks:
        assert not set(train) & set(held)
        vm = machine(c3c.link_c3c(library, {family.tag: (name, plan)}).image)
        paper, ticks = map(max, zip(*(replay(vm, family, args) for args in (*train, *held))))
        print(f"{name}: {len(train)} + {len(held)} binary replays, "
              f"{vm.image.bits:,} bits, peaks {paper} cells / {ticks} ticks")
        if name not in ("MixedExpr", "Contract"):
            continue
        # The deep trees extend both C1 task syntaxes and exercise the same
        # bindings under the arithmetic operations' extension contracts.
        for tree in DEEP:
            run = vm.run(grade4.render(form(family.tag, tree)))
            assert run.reason is None and run.output == WORD(expression_value(tree))
        if name == "MixedExpr":
            mixed_vm = vm
            wide = mul(9999999, 9999999)
            raw = family.raw(add(wide, wide))
            assert vm.run(raw).reason == "tick limit"
            global_replay = machine(vm.image, global_only=True).run(raw, submission=True)
            assert global_replay.reason is None and family.accepts(raw, global_replay.submission)
            print(f"Recursive stress: {global_replay.paper} cells / {global_replay.ticks} ticks "
                  "under the global meter, exceeds the skill clock")
    return mixed_vm, tuple(task for task in tasks if task[0] != "Contract")


def verify_catalogue(library, tasks):
    linked = c3c.link_c3c(library, {family.tag: (name, plan) for name, family, plan, _, _ in tasks})
    workloads = {name: tuple((family.raw(*args), family.accepts) for args in (*train, *held))
                 for name, family, _, train, held in tasks}
    assert linked.image.counts == (251, 5, 410, 20) and linked.image.bits == 15072
    catalogue, profiles = c3c.c3c_catalogue(linked, workloads)
    assert tuple(profiles[name].ticks for name in workloads) == (1245, 642, 3246, 5092, 15410, 741, 1907, 1877)
    assert profiles["Mul"].calls["AddAction"] == 57
    supports = {
        "Add": set(), "Sub": set(), "Mul": {"Add"}, "MixedExpr": {"Add", "Mul"},
        "Regroup": {"Add", "Sub"}, "Sum": {"Add"}, "Times": {"Mul"},
        "Improper": {"Add", "Mul"},
    }
    assert {row.head: row.support for row in catalogue.rehearsals} == supports
    covers = {
        ("Add", "Mul"), ("Add", "Regroup"), ("Add", "Sum"), ("Sub", "Regroup"),
        ("Mul", "MixedExpr"), ("Mul", "Times"), ("Mul", "Improper"),
    }
    closure = {(source, target) for target, names in supports.items() for source in names}
    for via in supports:
        closure |= {(source, target) for source, left in closure for right, target in closure
                    if left == via == right}
    assert len(closure) == 10
    result = solve_mastery_dag(catalogue, faithful=True)
    design = result.design
    assert result.status == "OPTIMAL" and design is not None
    assert design.covers == covers and design.order == closure and design.skills == supports.keys()
    assert design.bits == linked.image.bits and design.objective == result.bound == 60338
    depths = {}
    for name in workloads:
        depths[name] = 1 + max((depths[source] for source, target in design.covers if target == name),
                               default=0)
    assert max(depths.values()) == 3
    peak_paper = max(profile.peak_paper for profile in profiles.values())
    peak_ticks = max(profile.peak_ticks for profile in profiles.values())
    print(f"Linked C5: {linked.image.bits:,} bits, peaks {peak_paper} cells / {peak_ticks} ticks, "
          f"{result.status} {int(result.bound):,}, 8 skills / 7 covers / depth 3")
    print("  Covers " + ", ".join(f"{source} → {target}" for source, target in sorted(design.covers)))


def verify_controls(hours, hours_train, hours_held, mixed, tasks):
    notation = c1.DecimalFormat(tuple(reversed(range(10))))
    renamed = c3c.prepare_arithmetic(notation)
    renamed_hour_rows = scan_rows((*hours_train, *hours_held),
                                 lambda x: notation.word(60 * x), notation.word)
    scan = c3c.fit_scan(renamed_hour_rows[:len(hours_train)])
    assert scan.blank == renamed.add.blank == 9
    hours_family = FAMILIES["hr_to_min"]
    vm = machine(c3c.compile_scan(hours_family.tag, scan))
    for givens, answer in renamed_hour_rows:
        run = vm.run(grade4.render(form(hours_family.tag, *givens)))
        assert run.reason is None and run.output == answer

    _, family, binding, train, held = next(task for task in tasks if task[0] == "MixedExpr")
    swapped = {grade4.EXPR_ADD: grade4.EXPR_MUL, grade4.EXPR_MUL: grade4.EXPR_ADD}

    def rename(tree):
        if type(tree) is int:
            return notation.word(tree)
        return form(swapped[tree.tag], *map(rename, tree.fields))

    rows = tuple((rename(tree), notation.word(expression_value(tree))) for tree, in train)
    fit = c3c.fit_tree(rows, renamed)
    assert fit == {swapped[tag]: skill for tag, skill in binding.items()}
    vm = machine(c3c.link_c3c(renamed, {family.tag: ("MixedExpr", fit)}).image)
    for tree, in (*train, *held, *((tree,) for tree in DEEP)):
        run = vm.run(grade4.render(form(family.tag, rename(tree))))
        assert run.reason is None and run.output == notation.word(expression_value(tree))

    pairs = (
        (mixed, family, family.raw(*held[0]), None),
        (hours, hours_family, hours_family.raw(25), None),
        (mixed, family, grade4.render(form(family.tag)), "invalid observation handle"),
        (hours, hours_family, grade4.render(form(hours_family.tag, (88,))), "invalid paper label"),
        (hours, hours_family, grade4.render(form(90)), "unresolved stop"),
        (hours, hours_family, grade4.render(form(hours_family.tag, (1,) * 201)), "paper limit"),
    )
    for vm, family, raw, reason in pairs:
        checked = c1.firewall_pair(vm, raw, eligible=family.eligible, accepts=family.accepts,
                                   expected=lambda _raw: None)
        assert checked.reason == reason, checked
        assert (checked.submission is not None) == (reason is None)
    print("Renaming: 86 Hours and 10 MixedExpr binary replays. Six firewall pairs agree tickwise.")


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    assert not any(name == "ortools" or name.startswith("ortools.") for name in sys.modules)
    hours, hours_train, hours_held = verify_scans()
    verify_scan_variants()
    library = c3c.prepare_arithmetic()
    verify_arithmetic(library)
    verify_formats(library.add.blank)
    mixed, tasks = verify_structured(library)
    verify_controls(hours, hours_train, hours_held, mixed, tasks)
    assert not any(name == "ortools" or name.startswith("ortools.") for name in sys.modules)
    verify_catalogue(library, tasks)
    print(f"Complete C3c verification ({perf_counter() - start:.3f} s)")


if __name__ == "__main__":
    main()
