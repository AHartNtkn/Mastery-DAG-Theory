"""Reproduce the C3e discoveries, charged binary replay, and C5 comparison."""

from dataclasses import replace
from struct import pack_into, unpack
import sys
from time import perf_counter

from mastery_dag.c123 import c1, c2, c3b, c5
from reference_grade4 import c3e, grade4_c1 as grade4


MASK_001 = "45627b9f60285cc7b42363b43f7375c1b5c4005a291d0a5d33d9921f17523de2"
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
          53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
HELD = {
    "GCF": ((12, 18), (5, 7), (24, 24), (45, 75), (84, 98), (48, 18), (84, 60)),
    "LCM": ((4, 6), (5, 7), (8, 8), (75, 100), (97, 98), (12, 18), (15, 20)),
    "Reduce": ((6, 8), (11, 13), (42, 70), (0, 12), (18, 24), (42, 56), (0, 8), (9, 10)),
}
STRESS = ((610, 987), (0, 1000), (1000, 1000), (999, 1), (1000, 1),
          (1000, 999), (999, 998), (998, 999))
COVERS = {
    ("Add", "DivRem"), ("Sub", "DivRem"), ("DivRem", "GCF"), ("DivRem", "ExactDiv"),
    ("GCF", "LCM"), ("ExactDiv", "LCM"), ("GCF", "Reduce"), ("ExactDiv", "Reduce"),
    ("Add", "Mul"), ("Mul", "LCM"), ("Sub", "Div"),
}
TICKS = (2298, 1293, 5115, 4384, 2194, 14601, 25787, 30335, 318415)


def verify_discovery(fit):
    digits = fit.preparation.notation.digits
    rule = fit.reduction
    assert fit.reduction_trials == 960
    assert (rule.operation, rule.sources, rule.test, rule.symbol, rule.result) == (
        "R", (0, 1), 1, digits[0], 0,
    )
    for head, last, outputs, rows, counts, hits in (
        ("LCM", ("Mul", 1, 3), (4,), 35, (1, 8, 94, 1758), 16),
        ("Reduce", ("ExactDiv", 1, 2), (3, 4), 42, (1, 7, 79, 1453), 4),
    ):
        plan = fit.compositions[head]
        assert plan.calls == (("GCF", 0, 1), ("ExactDiv", 0, 2), last)
        assert (plan.outputs, plan.rows, plan.retained, plan.hits) == (outputs, rows, counts, hits)

    div, batch = (fit.lists[tag] for tag in (grade4.DIVISORS, grade4.PRIMES_UP_TO))
    for listed in (div, batch):
        path = listed.path
        assert (path.operation, path.live, path.literal, path.stop) == ("I", 1, digits[1], digits[0])
        assert (listed.path_trials, listed.predicate_trials) == (400, 82)
    assert div.predicate is not None and div.marking is None
    assert (div.predicate.operation, div.predicate.sources, div.predicate.projection,
            div.predicate.symbol) == (
        "DivRem", (0, 1), 1, digits[0],
    )
    assert batch.predicate is not None
    assert (batch.predicate.operation, batch.predicate.symbol) == ("RR", c1.YES)
    assert batch.pure_candidates == 5621
    assert batch.marking.walks == tuple((digits[i], digits[i]) for i in (2, 3, 5, 7))
    assert batch.marking.points == (1,)
    assert batch.marking.gains == ((48, 48), (32, 16), (18, 6), (13, 3), (1, 1))


def value(answer, notation):
    """Read the submitted constructor tree under the same digit renaming as the prompt."""
    if notation != c1.DECIMAL:
        decoded = dict(zip(notation.digits, range(10)))
        answer = replace(answer, labels=tuple(decoded.get(label, label) for label in answer.labels))
    return grade4._read(answer)


def replay(machine, tag, args, notation, *, expected_list=None, expected_fraction=None):
    raw = c3e.c3e_prompt(tag, *args, notation=notation)
    run = machine.run(raw, submission=True)
    assert run.reason is None, (tag, args, run.reason)
    assert c3e.c3e_accepts(raw, run.submission, notation=notation), (tag, args)
    if expected_list is not None:
        assert grade4._sequence(value(run.submission, notation)) == expected_list, (tag, args)
    if expected_fraction is not None:
        assert value(run.submission, notation) == grade4.Form(grade4.FRACTION, expected_fraction)
    return run.ticks, run.paper


def binary_machine(image, *, linked=False):
    decoded = c2.Image.from_bytes(image.canonical_bytes)
    assert decoded == image and image.bits == 8 * len(image.canonical_bytes)
    if linked:
        # Per-skill footprints are checked separately. The full atom shares one runtime.
        return c2.Machine(decoded, c2.Limits(ticks=10_000), skill_limits=None)
    return c2.Machine(decoded)


def verify_standalone(compiled, notation, workload):
    counts = ((222, 5, 410, 20), (61, 3, 210, 20), (53, 3, 110, 12), (87, 1, 10, 10))
    images = (compiled.arithmetic, compiled.div, compiled.filter, compiled.mark)
    assert tuple(image.counts for image in images) == counts
    assert tuple(image.bits for image in images) == (14_144, 5_728, 3_744, 3_136)
    arithmetic, divisors, easy_batch, paper_batch = map(binary_machine, images)
    records = {}
    for head, examples in workload.items():
        if head in ("Div", "Batch"):
            continue
        tag = c3e.TAGS[head]
        for args in examples:
            fraction = {(42, 56): (3, 4), (0, 8): (0, 1)}.get(args) if head == "Reduce" else None
            records[head, args] = replay(arithmetic, tag, args, notation, expected_fraction=fraction)
    assert len(records) == 278
    assert max(ticks for ticks, _ in records.values()) == 2645
    assert max(paper for _, paper in records.values()) == 49
    for args in STRESS:
        records["Reduce", args] = replay(arithmetic, grade4.REDUCE, args, notation)
    assert records["Reduce", (610, 987)] == (4592, 147)

    for (bound,) in workload["Div"]:
        expected = tuple(n for n in range(1, bound + 1) if bound % n == 0)
        records["Div", (bound,)] = replay(divisors, grade4.DIVISORS, (bound,), notation,
                                          expected_list=expected)
    assert records["Div", (100,)] == (6948, 25)
    assert max(paper for (head, _), (_, paper) in records.items() if head == "Div") == 31
    for name, machine, peak in (("Filter", easy_batch, (1229, 72)), ("Mark", paper_batch, (4378, 174))):
        for (bound,) in workload["Batch"]:
            expected = tuple(prime for prime in PRIMES if prime <= bound)
            records[name, (bound,)] = replay(machine, grade4.PRIMES_UP_TO, (bound,), notation,
                                            expected_list=expected)
        assert records[name, (100,)] == peak
        costs = [cost for (head, _), cost in records.items() if head == name]
        assert tuple(map(max, zip(*costs))) == peak
    return records


def verify_synthetic(preparation):
    notation = preparation.notation

    def kept(bound):
        return tuple(n for n in range(1, bound + 1) if n != 8 and (n < 4 or n % 3 != 1))

    fit = c3e.fit_list(preparation, {
        notation.word(bound): tuple(map(notation.word, kept(bound))) for bound in range(41)
    }, tuple(map(notation.word, range(61))))
    assert fit.predicate is None and fit.pure_candidates == 358
    assert fit.marking.walks == ((notation.digits[1], notation.digits[3]),)
    assert fit.marking.points == (8,)
    machine = binary_machine(c3e.compile_list(preparation, grade4.PRIMES_UP_TO, fit, mark=True))
    costs = []
    for bound in range(61):
        raw = c3e.c3e_prompt(grade4.PRIMES_UP_TO, bound, notation=notation)
        run = machine.run(raw, submission=True)
        assert run.reason is None and grade4._sequence(value(run.submission, notation)) == kept(bound)
        costs.append((run.ticks, run.paper))
    return tuple(costs)


def verify_linked_image(linked, counts):
    image = linked.image
    assert image.counts == counts
    assert image.bits == 32 * sum(counts[:2]) + 16 * sum(counts[2:])
    assert max(linked.skill_bits.values()) == 14_336
    assert all(bits <= c2.SkillLimits().bits for bits in linked.skill_bits.values())
    c, d, _, _ = counts
    slots = unpack(f">{c + d}I", image.canonical_bytes[:4 * (c + d)])
    gap = next(i for i, entry in enumerate(image.code, 1)
               if entry.op in (c2.Op.JUMP, c2.Op.RETURN, c2.Op.STOP, c2.Op.FAIL))
    assert c + d > 256 and gap + d <= 256
    assert slots[gap] & 1023 == c + d
    for pc, entry in enumerate(image.code):
        if entry.op == c2.Op.PROBE:
            at = pc if pc < gap else pc + d
            assert (slots[at] >> 19) & 255 == gap + entry.args[0]
    # Retarget the first dispatch branch into the descriptor region on the wire.
    corrupted = bytearray(image.canonical_bytes)
    pack_into(">I", corrupted, 4, (slots[1] & ~1023) | gap)
    try:
        c2.Image.from_bytes(bytes(corrupted))
    except ValueError as error:
        assert str(error) == "PC target points into descriptors"
    else:
        raise AssertionError("C2 accepted a branch to a descriptor")
    return binary_machine(image, linked=True)


def verify_firewall(machine, notation):
    cases = tuple(c3e.c3e_prompt(tag, *args, notation=notation) for tag, args in (
        (grade4.GCF, (84, 60)), (grade4.REDUCE, (0, 8)),
        (grade4.DIVISORS, (100,)), (grade4.PRIMES_UP_TO, (100,)),
    )) + (
        c1.render_words(grade4.GCF, (notation.word(12), None)),
        c1.render_words(99, (notation.word(3),)),
    )

    def accepts(raw, answer):
        return c3e.c3e_accepts(raw, answer, notation=notation)

    observed = []
    for index, raw in enumerate(cases):
        eligible = index < 4
        run = c1.firewall_pair(machine, raw, eligible=lambda _: eligible,
                               accepts=accepts, expected=lambda _: None)
        assert accepts(raw, run.submission) == eligible
        assert (run.reason is None and run.submission is not None) == eligible
        observed.append((run.ticks, run.paper, run.reason))
    return tuple(observed)


def verify_optima(profiles):
    order = set(COVERS)
    for skill in c3e.TAGS:
        before = {earlier for earlier, later in order if later == skill}
        after = {later for earlier, later in order if earlier == skill}
        order.update((earlier, later) for earlier in before for later in after)
    assert len(COVERS) == 11 and len(order) == 21

    for limits, winner, objective in (
        (c2.Limits(), "Filter", 938_765),
        (c2.Limits(paper=72), "Filter", 938_765),
        (c2.Limits(bits=19_264), "Mark", 1_258_641),
    ):
        catalogue = c3e.c3e_catalogue(profiles, limits=limits)
        assert catalogue.budget == limits.bits
        if limits.paper == 72:
            mark_tasks = {row.head for row in catalogue.deployments if "Mark" in row.atoms}
            assert mark_tasks != set(catalogue.terminals)
        result = c5.solve_mastery_dag(catalogue, faithful=True)
        design = result.design
        assert result.status == "OPTIMAL" and design is not None, result
        assert design.objective == result.bound == objective and design.atoms == {winner}, result
        assert design.bits == profiles[winner].linked.image.bits
        assert design.skills == set(c3e.TAGS) and design.covers == COVERS and design.order == order
        print(f"C5 P={limits.paper}, L={limits.bits}: {winner} OPTIMAL {objective:,}, 11 covers")


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    assert c3b.prepare_add().image.sha256 == MASK_001
    workload = c3e.c3e_workload()
    assert workload.keys() == c3e.TAGS.keys()
    assert tuple(map(len, workload.values())) == (36, 21, 36, 36, 14, 43, 42, 50, 100, 101)
    assert all(len(set(cases)) == len(cases) for cases in workload.values())
    assert all(set(cases) <= set(workload[head]) for head, cases in HELD.items())
    assert workload["Div"] == tuple((n,) for n in range(1, 101))
    assert workload["Batch"] == tuple((n,) for n in range(101))
    standard, renamed = c1.DECIMAL, c1.DecimalFormat(tuple(reversed(c1.DECIMAL.digits)))
    baseline = None
    for notation in (standard, renamed):
        fit = c3e.discover_c3e(notation)
        verify_discovery(fit)
        compiled = c3e.compile_c3e(fit)
        standalone = verify_standalone(compiled, notation, workload)
        synthetic = verify_synthetic(fit.preparation)
        linked_costs, firewall, profiles = {}, {}, {}
        for name, counts, totals, peak in (
            ("Filter", (342, 8, 520, 22), (*TICKS, 64_945), (72, 6952)),
            ("Mark", (376, 6, 420, 20), (*TICKS, 224_883), (174, 6952)),
        ):
            linked = c3e.link_c3e(compiled, marking=name == "Mark")
            machine = verify_linked_image(linked, counts)
            firewall[name] = verify_firewall(machine, notation)
            profile = profiles[name] = c3e.profile_c3e(linked, notation)
            assert tuple(profile.ticks[head] for head in c3e.TAGS) == totals
            assert (profile.paper, profile.clock) == peak
            linked_costs[name] = profile.ticks, profile.paper, profile.clock
        observed = standalone, synthetic, linked_costs, firewall
        if baseline is None:
            baseline, standard_profiles = observed, profiles
        else:
            assert observed == baseline

    print("C3e discovery: 960 reductions, depth-three LCM/Reduce, 400 paths, 82 predicates, 5,621 pure sets")
    print("C2: 278 arithmetic rows + 8 stresses, Div(1..100), and both Batch(0..100) images")
    print("Both linked images: 479 rows per encoding, six firewall pairs each, and mask 001 digest intact")
    print("Digit renaming and synthetic marking through 60 passed")
    assert not any(name == "ortools" or name.startswith("ortools.") for name in sys.modules)
    verify_optima(standard_profiles)
    print(f"Complete C3e verification ({perf_counter() - start:.3f} s)")


if __name__ == "__main__":
    main()
