"""Discover, replay, and optimize the bare Grade 4 benchmarks with production C1–C5.

Run from the repository root using /usr/bin/python3 with PYTHONDONTWRITEBYTECODE=1
and PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src. Output is JSON Lines.
"""
from collections import Counter
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, replace
from itertools import product
import json
import sys
from time import perf_counter

from mastery_dag.c123 import c1, c2, c3a, c3b, c4, c5
from reference_grade4 import c3c, c3d, c3e, grade4_c1 as grade4

ADD_FAMILIES = ("add", "angle_add", "missing_addend", "subtract")
MUL_FAMILIES = ("multiply", "times10", "times100")
PRIME_FAMILIES = ("prime100", "prime120")

def emit(kind, **fields):
    print(json.dumps({"kind": kind, **fields}, sort_keys=True), flush=True)


@dataclass(frozen=True)
class Measurement:
    count: int
    correct: int
    used: tuple[int, int, int, int]
    ticks: int
    probe_sites: frozenset[tuple[int, int]]
    failure: object

    def summary(self):
        return {
            "correct": self.correct, "count": self.count, "APTL": self.used,
            "total_ticks": self.ticks, "first_failure": self.failure,
        }


def machine(image):
    return c2.Machine(c2.Image.from_bytes(image.canonical_bytes), skill_limits=None)


def measure(runner, cases, accepts):
    correct = ticks = paper = peak = 0
    probe_sites = set()
    failure = None
    for givens, raw in cases:
        run = runner.run(raw, profile=True, submission=True)
        if run.reason is None and accepts(raw, run.submission) and all(
                cell is not None for *_, cell in run.probes):
            correct += 1
            probe_sites.update((pc, i) for pc, i, *_ in run.probes)
        elif failure is None:
            failure = {"givens": repr(givens), "stop": run.reason, "word": run.output}
        ticks += run.ticks
        paper = max(paper, run.paper)
        peak = max(peak, run.ticks)
    if not cases:
        raise ValueError("each replay workload needs at least one raw case")
    return Measurement(len(cases), correct, (c2.ATTENTION, paper, peak, runner.image.bits),
                       ticks, frozenset(probe_sites), failure)


def cases(family, givens):
    result = tuple((item, family.raw(*item)) for item in givens)
    if any(not family.eligible(raw) for _, raw in result):
        raise ValueError(f"invalid benchmark sample for {family.name}")
    return result


def prime_fit(name, sample):
    family = grade4.BY_NAME[name]
    prompts = {c1.read_prompt(raw, 1).words[0]: raw for _, raw in sample}
    rows = c3a.acquire_decision(prompts, lambda word, answer: family.accepts(prompts[word], (answer,)))
    return c3a.fit_decision(rows, c1.PRIME_TAG)


def numeric_cut(family):
    """Small semantic slices for testing C3a residuals."""
    name = family.name
    if name in ("times10", "times100"):
        factor = 10 if name == "times10" else 100
        return tuple((x, factor) for x in range(20))
    if name == "multiply":
        return tuple(product(range(10), repeat=2))
    if name in ("gcf", "lcm"):
        return tuple(product(range(1, 11), repeat=2))
    if name == "compare":
        return tuple(dict.fromkeys((*product(range(20), repeat=2), *family.seed)))
    if name in ("multiplicative_comparison", "exact_divide"):
        return tuple((x, x * q) for x in range(1, 12) for q in range(1, 12))
    return family.seed


def acquire(family, sample, mode, alphabet, spellings):
    by_words = {}
    for _, raw in sample:
        prompt = c1.read_prompt(raw, 2)
        by_words[prompt.tag, prompt.words] = raw
    return c3a.acquire_chain(by_words, (mode,), alphabet, spellings,
                            lambda tag, words, answer: family.accepts(by_words[tag, words], answer))


def chain_attempt(family):
    sample = cases(family, numeric_cut(family))
    parsed = tuple(c1.read_prompt(raw, 2) for _, raw in sample)
    if any(prompt is None or not all(prompt.words) for prompt in parsed):
        return (), {"status": "interface block", "detail": "needs exactly two nonempty printed word chains",
                "raw_arity": family.arity, "output_kind": family.output_kind}
    alphabet = c1.DECIMAL.alphabet
    spellings = c1.DECIMAL.shortlex
    if family.output_kind == "order":
        ordered = (grade4.LESS, grade4.EQUAL, grade4.GREATER)
        alphabet = tuple(range(max(ordered) + 1))
        spellings = lambda width: ((label,) for label in ordered)
    elif family.output_kind != "number":
        return (), {"status": "interface block",
                "detail": f"no single decimal output word for {family.output_kind} result"}
    mode = c3a.ChainMode(family.tag, (0, 1), 2)
    try:
        acquisition = acquire(family, sample, mode, alphabet, spellings)
    except c3a.AcquisitionError as error:
        return (), {"status": "acquisition block", "detail": str(error), "rows": len(sample)}
    search = c3a.fit_chain(acquisition, (mode,), alphabet)
    cuts = Counter(tuple(len(cut.classes) for cut in report.cuts)
                   for report in search.codecs if report.failed_word is None)
    outcomes = Counter(reason for report in search.codecs for _, reason in report.assignment_outcomes)
    result = {"status": "fitted" if search.layouts else "no layout", "rows": acquisition.solved,
              "cuts": [{"classes": widths, "codecs": count} for widths, count in sorted(cuts.items())],
              "cell_outcomes": outcomes, "state_cap": 2}
    if family.name == "multiply":
        try:
            acquire(family, cases(family, ((99, 99),)), mode, alphabet, spellings)
        except c3a.AcquisitionError as error:
            result["width_two_witness"] = str(error)
        else:
            raise RuntimeError("99 x 99 unexpectedly fit the three-digit answer horizon")
    return search.layouts, result


# A rehearsal workload names the task that exercises the reusable operation.
# Every benchmark family still has its own required terminal.
HEADS = {
    "mixed_expression": "MixedExpr", "multiplicative_comparison": "ExactDiv",
    "standard_to_expanded": "Expand", "expanded_to_standard": "Contract",
    "regroup": "Regroup", "compare": "Order", "round10": "Round",
    "add": "Add", "angle_add": "Add", "missing_addend": "Sub", "subtract": "Sub",
    "times10": "Shift10", "times100": "Shift100", "multiply": "Mul",
    "prime100": "Prime", "prime120": "Prime", "primes_up_to": "Batch",
    "divisors": "Div", "gcf": "GCF", "lcm": "LCM", "exact_divide": "ExactDiv",
    "divide_remainder": "DivRem", "fraction_add": "Sum", "fraction_times_whole": "Times",
    "mixed_to_improper": "Improper", "improper_to_mixed": "ImproperToMixed",
    "reduce_fraction": "Reduce", "fraction_to_decimal": "ToDecimal",
    "decimal_to_fraction": "ToFraction", "m_to_cm": "Metres", "hr_to_min": "Hours",
}
DEPLOY_ONLY = {"angle_add", "missing_addend", "multiplicative_comparison"}
FAMILIES = grade4.BY_NAME
WORD = c1.DECIMAL.word
FORM = grade4.Form


@dataclass(frozen=True)
class Variant:
    name: str
    image: c2.Image
    tasks: Mapping[str, Iterable[str]]
    catalogue: bool = True
    skill_bits: Mapping[str, int] | None = None
    helper_start: int | None = None


def scan_candidates():
    jobs = (
        ("compare", product(range(100), repeat=2),
         lambda x, y: grade4.LESS if x < y else grade4.GREATER if x > y else grade4.EQUAL, None),
        ("round10", ((n,) for n in range(100)), lambda n: WORD(10 * ((n + 5) // 10)), None),
        ("m_to_cm", ((n,) for n in range(10)), lambda n: WORD(100 * n), None),
        ("hr_to_min", ((n,) for n in range(100) if n % 10 not in (2, 5)),
         lambda n: WORD(60 * n), None),
        ("times10", ((n,) for n in range(10)), lambda n: WORD(10 * n), 10),
        ("times100", ((n,) for n in range(10)), lambda n: WORD(100 * n), 100),
    )
    for name, inputs, answer, factor in jobs:
        family = FAMILIES[name]
        rows = []
        for args in inputs:
            givens = (*args, factor) if factor else args
            # Hours uses the production scan's bounded fit cut, which includes 36.
            if givens in family.held and name != "hr_to_min":
                continue
            output = answer(*args)
            assert family.accepts(family.raw(*givens), (output,) if type(output) is int else output)
            rows.append((tuple(map(WORD, args)), output))
        try:
            scan = c3c.fit_scan(rows)
        except ValueError as error:
            raise ValueError(f"{name} scan: {error}") from error
        assert scan is not None, name
        yield Variant(f"C3c/{HEADS[name]}", c3c.compile_scan(
            family.tag, scan, fixed=WORD(factor) if factor else None), {name: ()})


def c3c_candidates(workloads):
    library = c3c.prepare_arithmetic()
    yield from scan_candidates()

    expanded = tuple(FORM(grade4.EXPR_ADD, (FORM(grade4.EXPR_MUL, (t, 10)), u))
                     for t, u in product(range(1, 10), range(10)))
    fractions = tuple(FORM(grade4.FRACTION, (n, d)) for d in (10, 100) for n in range(d))
    decimals = tuple((0, grade4.POINT, *digits) for width in (1, 2)
                     for digits in product(range(10), repeat=width))
    for name, inputs, outputs in (
        ("standard_to_expanded", range(10, 100), expanded),
        ("fraction_to_decimal", fractions, decimals),
        ("decimal_to_fraction", decimals, fractions),
    ):
        family = FAMILIES[name]
        rows = []
        for value in inputs:
            if (value,) in family.held:
                continue
            raw = family.raw(value)
            answers = tuple(answer for answer in outputs if family.accepts(raw, grade4.render(answer)))
            assert answers, (name, value)
            rows.append(((value,), answers))
        plan = c3c.fit_routing(rows, library.add.blank)
        assert plan is not None, name
        yield Variant(f"C3c/{HEADS[name]}", c3c.compile_routing(family.tag, plan), {name: ()})

    # Solved C1 rows supply outputs only. Production fits all operation bindings,
    # field paths, literal sources, call sequences and output reconstructions.
    plans = {FAMILIES[name].tag: (head, head)
             for name, head in (("add", "Add"), ("subtract", "Sub"), ("multiply", "Mul"))}
    for name in ("mixed_expression", "expanded_to_standard"):
        family = FAMILIES[name]
        trees = tuple(tree for tree, in family.seed)
        rows = tuple((tree, next(word for word in c1.DECIMAL.shortlex(2)
                                 if family.accepts(family.raw(tree), word))) for tree in trees)
        binding = c3c.fit_tree(rows, library)
        entry = HEADS[name], binding
        if name == "expanded_to_standard":
            contract = c3c.link_c3c(library, {family.tag: entry})
            yield Variant("C3c/Contract", contract.image, {name: binding.values()})
        else:
            plans[family.tag] = entry

    def record(tag, a, b):
        return FORM(tag, (a, b))

    record_jobs = (
        ("regroup", grade4.COUNTS,
         tuple((record(grade4.COUNTS, t, u),) for t, u in ((4, 0), (6, 0), (1, 7), (8, 1))),
         range(9), range(10, 20)),
        ("fraction_add", grade4.FRACTION,
         tuple((record(grade4.FRACTION, a, d), record(grade4.FRACTION, b, d))
               for a, b, d in ((0, 6, 2), (5, 0, 3), (2, 2, 4))),
         range(16), range(1, 16)),
        ("fraction_times_whole", grade4.FRACTION,
         tuple((record(grade4.FRACTION, a, d), w) for a, d, w in ((3, 4, 0), (0, 3, 7), (4, 3, 5))),
         range(21), range(1, 16)),
        ("mixed_to_improper", grade4.FRACTION,
         tuple((FORM(grade4.MIXED, row),) for row in ((0, 1, 2), (2, 0, 3), (3, 4, 5), (1, 1, 7))),
         range(25), range(1, 16)),
    )
    for name, tag, extra, first, second in record_jobs:
        family = FAMILIES[name]
        rows = []
        for args in (*family.seed, *extra):
            assert args not in family.held
            raw = family.raw(*args)
            answers = tuple(output for a, b in product(first, second)
                            if family.accepts(raw, grade4.render(output := record(tag, a, b))))
            assert len(answers) == 1, (name, args, answers)
            rows.append((args, answers[0]))
        plan = c3c.fit_record(rows, library)
        assert plan is not None, name
        plans[family.tag] = HEADS[name], plan

    linked = c3c.link_c3c(library, plans)
    names = [name for name in FAMILIES if name not in DEPLOY_ONLY and
             HEADS[name] in linked.tags and FAMILIES[name].tag == linked.tags[HEADS[name]]]
    _, profiles = c3c.c3c_catalogue(linked, {
        HEADS[name]: tuple((raw, FAMILIES[name].accepts) for _, raw in sum(workloads[name], ()))
        for name in names
    })
    tasks = {name: profiles[HEADS[name]].support for name in names}
    tasks.update(angle_add=(), times10=tasks["multiply"], times100=tasks["multiply"])
    yield Variant("C3c/arithmetic", linked.image, tasks)


def discover(workloads):
    add = c3b.prepare_add()
    mul, prime = c3b.discover_mul(add), c3b.discover_prime(add)
    yield Variant("C3a/001", add.image, dict.fromkeys(ADD_FAMILIES, ()))
    for name in ("prepared", "interned", "iterated"):
        yield Variant(f"C3b/{name}", getattr(mul, name),
                      dict.fromkeys(MUL_FAMILIES, ("Add",) if name == "prepared" else ()))
    for name, support in (("inverse", ("Sub",)), ("scan", ("Add",))):
        yield Variant(f"C3b/{name}", getattr(prime, name), dict.fromkeys(PRIME_FAMILIES, support))

    for name, sample in (("prime100", workloads["prime100"][0]),
                         ("prime120", sum(workloads["prime120"], ()))):
        fit = prime_fit(name, sample)
        emit("decision_fit", family=name, axes=[layout.axes for layout in fit.layouts],
             rejection=fit.rejection, conflict=fit.conflict)
        for index, layout in enumerate(fit.layouts):
            assert c3a.verify_decision_certificate(layout)
            yield Variant(f"C3a/{name}/{index}/" + "".join(layout.axes), layout.image,
                          dict.fromkeys(PRIME_FAMILIES, ()), catalogue=name == "prime100")

    for family in grade4.FAMILIES:
        if family.name not in (*ADD_FAMILIES, *PRIME_FAMILIES):
            layouts, result = chain_attempt(family)
            emit("chain_fit", family=family.name, **result)
            for index, layout in enumerate(layouts):
                assert c3a.verify_chain_certificate(layout)
                yield Variant(f"C3a/{family.name}/{index}", layout.image, {family.name: ()})

    yield from c3c_candidates(workloads)

    division = c3d.discover_division()
    for label, prefix in (("single", False), ("prefix", True)):
        linked = c3d.link_c3d(division, prefix=prefix)
        tasks = {name: linked.support[HEADS[name]] for name in
                 ("add", "angle_add", "subtract", "exact_divide", "multiplicative_comparison",
                  "divide_remainder", "improper_to_mixed")}
        helper_start, = (pc for pc, name in linked.routines.items() if name == "finish")
        yield Variant(f"C3d/{label}", linked.image, tasks, helper_start=helper_start)

    compiled = c3e.compile_c3e(c3e.discover_c3e())
    arithmetic = {name: compiled.support["Mul" if name in MUL_FAMILIES else HEADS[name]] for name in (
        "add", "angle_add", "subtract", *MUL_FAMILIES, "divide_remainder", "exact_divide",
        "gcf", "lcm", "reduce_fraction")}
    divisor = {"divisors": compiled.support["Div"]}
    batch = {"primes_up_to": compiled.support["Batch"]}
    yield Variant("C3e/arithmetic", compiled.arithmetic, arithmetic)
    yield Variant("C3e/divisors", compiled.div, divisor)
    for label, image, marking in (("Filter", compiled.filter, False), ("Sieve", compiled.mark, True)):
        yield Variant(f"C3e/{label}", image, batch)
        linked = c3e.link_c3e(compiled, marking=marking)
        yield Variant(f"C3e/linked-{label}", linked.image, arithmetic | divisor | batch, catalogue=False,
                      skill_bits={name: linked.skill_bits["Mul" if name in MUL_FAMILIES else HEADS[name]]
                                  for name in arithmetic | divisor | batch})

    decimal = c4.discover_decimal()
    yield Variant("C4/decimal", decimal.image, dict.fromkeys(ADD_FAMILIES[:3], ()))


@dataclass(frozen=True)
class Profile:
    variant: Variant
    family: str
    seed: Measurement
    held: Measurement | None
    extra: Measurement | None
    support: frozenset[str]

    @property
    def complete(self):
        return all(row.correct == row.count for row in self.measurements)

    @property
    def measurements(self):
        return tuple(row for row in (self.seed, self.held, self.extra) if row is not None)

    @property
    def paper(self):
        return max(row.used[1] for row in self.measurements)

    @property
    def ticks(self):
        return max(row.used[2] for row in self.measurements)

    @property
    def price(self):
        return sum(row.ticks for row in self.measurements)

    @property
    def skill_bits(self):
        return (self.variant.image.bits if self.variant.skill_bits is None
                else self.variant.skill_bits[self.family])


def audit(variants, workloads):
    extended = {
        "divide_remainder": ((99, 3),),
        "divisors": tuple((n,) for n in range(1, 101)),
        "primes_up_to": tuple((n,) for n in range(101)),
    }
    profiles = {name: [] for name in FAMILIES}
    for variant in variants:
        runner = machine(variant.image)
        emit("image", name=variant.name, sha256=runner.image.sha256,
             counts=runner.image.counts, bits=runner.image.bits)
        for name, support in variant.tasks.items():
            family = FAMILIES[name]
            seed, held = workloads[name]
            extra = cases(family, tuple(args for args in extended.get(name, ())
                                       if args not in family.seed + family.held))
            accepts = family.accepts
            if name in ("divisors", "primes_up_to"):
                accepts = c3e.c3e_accepts  # Also require strict ascending output.
            rows = tuple(measure(runner, workload, accepts) if workload else None
                         for workload in (seed, held, extra))
            if variant.name in ("C3b/prepared", "C3b/inverse", "C3b/scan"):
                probes = frozenset().union(*(row.probe_sites for row in rows if row is not None))
                # The production compiler places the certified action tables first,
                # with the inverse action at slots 2–3 in the inverse-orbit image.
                action_indexes = {2, 3} if variant.name == "C3b/inverse" else {0, 1}
                assert action_indexes.intersection(slot for _, slot in probes), (name, variant.name)
            profiles[name].append(Profile(variant, name, *rows, frozenset(support)))

    for family in grade4.FAMILIES:
        name = family.name
        rows = profiles[name]
        emit("family", unit=family.unit, family=name, skill=HEADS[name],
             stages={stage: [row.variant.name for row in rows if row.variant.name.startswith(stage + "/")]
                     for stage in ("C3a", "C3b", "C3c", "C3d", "C3e", "C4")},
             replays={row.variant.name: {
                 "seed": row.seed.summary(),
                 "held": row.held.summary() if row.held else None,
                 "extra": row.extra.summary() if row.extra else None,
                 "production_support": sorted(row.support),
                 "skill_bits": row.skill_bits,
             } for row in rows})
    verified = [name for name, rows in profiles.items()
                if any(row.seed.correct == row.seed.count and
                       (row.held is None or row.held.correct == row.held.count) for row in rows)]
    emit("coverage", verified=verified, missing=sorted(FAMILIES.keys() - set(verified)),
         seed=sum(len(seed) for seed, _ in workloads.values()),
         held=sum(len(held) for _, held in workloads.values()))

    wide = FORM(grade4.EXPR_MUL, (9_999_999, 9_999_999))
    raw = cases(FAMILIES["mixed_expression"], ((FORM(grade4.EXPR_ADD, (wide, wide)),),))
    image = next(variant.image for variant in variants if variant.name == "C3c/arithmetic")
    for cap in (c2.SkillLimits().ticks, c2.Limits().ticks):
        runner = c2.Machine(c2.Image.from_bytes(image.canonical_bytes),
                            c2.Limits(ticks=cap), skill_limits=None)
        emit("wide_expression", cap=cap, **measure(runner, raw, FAMILIES["mixed_expression"].accepts).summary())

    family = FAMILIES["divide_remainder"]
    wide_division = cases(family, ((9_999_999, 1),))
    outside_prime = (((121,), c1.Prompt(c1.PRIME_TAG, (WORD(121),)).raw),)
    for variant in variants:
        if variant.name in ("C3d/single", "C3d/prefix", "C3e/arithmetic"):
            runner = c2.Machine(c2.Image.from_bytes(variant.image.canonical_bytes))
            emit("wide_division", variant=variant.name,
                 **measure(runner, wide_division, family.accepts).summary())
        if variant.name in ("C3b/inverse", "C3b/scan"):
            emit("prime_outside_slice", variant=variant.name,
                 **measure(machine(variant.image), outside_prime, c1.PrimeVerifier(121).accepts).summary())
    return profiles


BRANCHES = (c2.Op.EQ, c2.Op.NE, c2.Op.JUMP, c2.Op.CALL)


def storage(variants):
    """Charge an archive of relocatable C2 code, descriptors and payloads.

    One code atom owns each distinct controller, including its internal shared
    routines. Equal tables can share descriptors/indexes after relocation.
    Canonical standalone images can duplicate those bytes when loaded.
    """
    bits, footprints, indexes = {}, {}, {}
    helpers = {}
    for variant in variants:
        image = variant.image
        code = f"code/{image.sha256}"
        entry = len(image.code) if variant.helper_start is None else variant.helper_start
        bits[code] = 32 * entry
        atoms = {code}
        if variant.helper_start is not None:
            tail = tuple(c2.ins(ins.op, *ins.args[:-1], ins.args[-1] - entry)
                         if ins.op in BRANCHES else ins for ins in image.code[entry:])
            assert all(ins.args[-1] in range(len(tail)) for ins in tail if ins.op in BRANCHES)
            key = tail, image.tables
            helper = helpers.setdefault(key, f"helper/C3d/{len(helpers)}")
            bits[helper] = 32 * len(tail)
            atoms.add(helper)
        for table in image.tables:
            index = indexes.setdefault(table, f"index/{len(indexes)}")
            size = len(table.rows) * len(table.rows[0])
            bits[index] = 32 + 16 * (size + size % 2)
            atoms.add(index)
            for row in table.rows:
                for payload in row:
                    if payload is not None:
                        atom = f"payload/{payload[0]}/{payload[1]}"
                        bits[atom] = 16
                        atoms.add(atom)
        if len(set(image.tables)) == len(image.tables):
            assert sum(bits[atom] for atom in atoms) == image.bits, variant.name
        footprints[variant.name] = frozenset(atoms)
    assert len(helpers) == 1
    return bits, footprints


def catalogue(profiles, bits, footprints, *, bound, library, paper, ticks, division_ticks=None):
    families = tuple(name for name in FAMILIES if name not in PRIME_FAMILIES or name == f"prime{bound}")
    rehearsals, deployments, priced = [], [], {}
    for name in families:
        head = HEADS[name]
        for row in profiles[name]:
            variant = row.variant.name
            clock = division_ticks if division_ticks is not None and head == "DivRem" else ticks
            if (not row.variant.catalogue or not row.complete or row.paper > paper or row.ticks > clock
                    or row.skill_bits > c2.SkillLimits().bits):
                continue
            atoms = footprints[variant]
            skill = "Mul" if name in MUL_FAMILIES[1:] and variant != f"C3c/{head}" else head
            if name not in DEPLOY_ONLY and skill == head:
                rehearsals.append(c5.Schedule(head, row.support, atoms, row.price, variant))
            deployments.append(c5.Schedule(name, row.support | {skill}, atoms, row.price, variant))
            priced[name, variant] = row
    skills = tuple(dict.fromkeys(HEADS[name] for name in families))
    used = frozenset().union(*(row.atoms for row in rehearsals + deployments))
    return c5.Catalogue(skills, families, {atom: bits[atom] for atom in sorted(used)},
                        tuple(rehearsals), tuple(deployments), library), priced


def graph_metrics(vertices, covers):
    remaining = set(vertices)
    components = []
    while remaining:
        reached = {min(remaining)}
        while True:
            adjacent = {v for a, b in covers for u, v in ((a, b), (b, a)) if u in reached}
            if adjacent <= reached:
                break
            reached.update(adjacent)
        components.append(sorted(reached))
        remaining.difference_update(reached)
    heights = {}
    pending = set(vertices)
    while pending:
        ready = {v for v in pending if all(u in heights for u, w in covers if w == v)}
        assert ready, "cyclic covers"
        for vertex in ready:
            heights[vertex] = 1 + max((heights[u] for u, v in covers if v == vertex), default=0)
        pending.difference_update(ready)
    return max(heights.values(), default=0), components


def capacity(parts, archive_bits):
    """Preflight unchanged bodies in one C2 image, before an entry dispatcher."""
    tables = tuple(dict.fromkeys(table for image in parts for table in image.tables))
    payloads = {cell for table in tables for row in table.rows for cell in row if cell is not None}
    sizes = (len(table.rows) * len(table.rows[0]) for table in tables)
    indexes = sum(size + size % 2 for size in sizes)
    instructions = sum(len(image.code) for image in parts)
    counts = instructions, len(tables), indexes, len(payloads)
    bits = 32 * sum(counts[:2]) + 16 * sum(counts[2:])
    code = []
    for image in parts:
        offset = len(code)
        for entry in image.code:
            args = entry.args
            if entry.op in BRANCHES:
                args = (*args[:-1], args[-1] + offset)
            elif entry.op == c2.Op.PROBE:
                args = (tables.index(image.tables[args[0]]), *args[1:])
            code.append(c2.ins(entry.op, *args))
    try:
        combined = c2.Image(tuple(code), tables)
        assert combined.counts == counts
        packing = "within global L" if combined.bits <= c2.Limits().bits else "exceeds global L"
    except c2.ImageCapacityError as error:
        packing = str(error)
    return dict(modules=len(parts), counts=counts, code_and_descriptor_slots=sum(counts[:2]),
                bits=bits, shared_helper_slot_savings=(bits - archive_bits) // 32,
                standalone_bits=sum(image.bits for image in parts), packing=packing)


def check_design(base, design, faithful):
    """Independently check reachability, reduction, objective and deployment."""
    skills = design.skills
    chosen = design.rehearsals
    assert set(chosen) == skills
    assert set(design.deployments) == set(base.terminals)
    for row in (*chosen.values(), *design.deployments.values()):
        assert row.atoms <= design.atoms and row.support <= skills
    reachable = {(parent, head) for head, row in chosen.items() for parent in row.support}
    for pivot in sorted(skills):
        reachable |= {(a, b) for a in skills for b in skills
                      if (a, pivot) in reachable and (pivot, b) in reachable}
    assert not any(a == b for a, b in reachable) and reachable == design.order
    assert design.covers == {(a, b) for a, b in reachable if not any(
        (a, pivot) in reachable and (pivot, b) in reachable for pivot in skills)}
    for head, row in chosen.items():
        earlier = {a for a, b in reachable if b == head}
        alternatives = tuple(alt for alt in base.rehearsals if alt.head == head and
                             alt.atoms <= design.atoms and alt.support <= earlier)
        assert row.price == min(alt.price for alt in alternatives)
        for parent, target in design.covers:
            if target == head:
                assert all(parent in alt.support or alt.price > row.price for alt in alternatives)
    if faithful:
        for omitted in skills:
            enabled = set()
            for _ in skills:
                enabled.update(row.head for row in base.rehearsals
                               if row.head in skills - {omitted} and row.atoms <= design.atoms
                               and row.support <= enabled)
            assert all((omitted, head) not in reachable for head in enabled)
    for terminal, row in design.deployments.items():
        assert row.price == min(alt.price for alt in base.deployments
                                if alt.head == terminal and alt.atoms <= design.atoms
                                and alt.support <= skills)
    assert design.bits == sum(base.atom_bits[atom] for atom in design.atoms) <= base.budget
    assert design.objective == len(skills) + len(reachable) + sum(
        row.price for row in (*chosen.values(), *design.deployments.values()))


def solve(label, profiles, bits, footprints, *, bound=100, library=100_000,
          paper=192, ticks=10_000, division_ticks=None):
    base, priced = catalogue(profiles, bits, footprints, bound=bound, library=library,
                             paper=paper, ticks=ticks, division_ticks=division_ticks)
    missing = sorted(set(base.terminals) - {row.head for row in base.deployments})
    for faithful in (False, True):
        fields = dict(regime=label, bound=bound, L_cap=library, P_cap=paper, T_cap=ticks,
                      DivRem_T_cap=division_ticks, faithful=faithful, missing_terminals=missing,
                      rehearsal_rows=len(base.rehearsals), deployment_rows=len(base.deployments))
        try:
            result = c5.solve_mastery_dag(base, faithful=faithful, time_limit=3)
        except RuntimeError as error:
            if str(error) != "decoded objective is inconsistent with the solver's certificate":
                raise
            emit("dag", **fields, status="CERTIFICATE_ERROR", error=str(error))
            continue
        fields.update(status=result.status, compile_s=round(result.compile_seconds, 6),
                      solve_s=round(result.solve_seconds, 6),
                      lower_bound=None if result.bound is None else str(result.bound))
        if result.design is not None:
            design = result.design
            check_design(base, design, faithful)
            rows = [priced[name, row.variant] for name, row in design.deployments.items()]
            rows.extend(priced[name, row.variant] for name in base.terminals if name not in DEPLOY_ONLY
                        for row in (design.rehearsals.get(HEADS[name]),) if row is not None)
            parts = tuple(dict.fromkeys(row.variant.image for row in rows))
            depth, components = graph_metrics(design.skills, design.covers)
            fields.update(V=sorted(design.skills), V_count=len(design.skills),
                          E=sorted(design.covers), E_count=len(design.covers), depth=depth,
                          strict_pairs=len(design.order), components=components, L=design.bits,
                          P=max(row.paper for row in rows), T=max(row.ticks for row in rows),
                          J=str(design.objective), fused=capacity(parts, design.bits),
                          rehearsals={head: row.variant for head, row in design.rehearsals.items()},
                          deployments={head: row.variant for head, row in design.deployments.items()})
        emit("dag", **fields)


def reference_check(profiles):
    """Compare CP-SAT with the exact order oracle on a real two-image slice."""
    names = ("add", "subtract", "divide_remainder")
    variants = ("C3d/single", "C3d/prefix")
    rows = [row for name in names for row in profiles[name] if row.variant.name in variants]
    for cap in (c2.SkillLimits().ticks, 1000):
        eligible = [row for row in rows if row.complete and row.ticks <= cap]
        atoms = {row.variant.name: row.variant.image.bits for row in rows}
        rehearsals = tuple(c5.Schedule(HEADS[row.family], row.support, {row.variant.name},
                                       row.price, row.variant.name) for row in eligible)
        deployments = tuple(c5.Schedule(row.family, row.support | {HEADS[row.family]},
                                        {row.variant.name}, row.price, row.variant.name)
                            for row in eligible)
        base = c5.Catalogue(tuple(HEADS[name] for name in names), names, atoms, rehearsals,
                            deployments, c2.SkillLimits().bits)
        for faithful in (False, True):
            exact = c5.brute_force_orders(base, faithful=faithful)
            solved = c5.solve_mastery_dag(base, faithful=faithful)
            design = solved.design
            assert solved.status == "OPTIMAL" and design is not None
            assert exact.objective == solved.bound == design.objective
            assert (design.skills, design.order, design.atoms) in exact.minimizers
            check_design(base, design, faithful)
            emit("reference", T_cap=cap, faithful=faithful, J=str(design.objective),
                 variants=sorted(design.atoms), E=sorted(design.covers))


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    assert HEADS.keys() == FAMILIES.keys()
    workloads = {name: (cases(family, family.seed), cases(family, family.held))
                 for name, family in FAMILIES.items()}
    variants = tuple(discover(workloads))
    assert len({variant.name for variant in variants}) == len(variants)
    emit("discovery", images=len(variants), seconds=round(perf_counter() - start, 3))
    profiles = audit(variants, workloads)
    bits, footprints = storage(variants)
    reference_check(profiles)
    args = profiles, bits, footprints
    solve("default N100", *args)
    solve("paper 72", *args, paper=72)
    solve("storage N120", *args, bound=120, library=63_000)
    solve("clock 1000", *args, ticks=1000)
    solve("native L", *args, library=c2.Limits().bits)
    solve("division clock 1000", *args, division_ticks=1000)
    solve("default N120", *args, bound=120)
    emit("runtime", seconds=round(perf_counter() - start, 3))


if __name__ == "__main__":
    main()
