"""Replay the Grade 4 C1 sample and solve the surviving C5 catalogue.

Run from the repository root using /usr/bin/python3 with PYTHONDONTWRITEBYTECODE=1
and PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src. Output is summary JSON lines.
"""

from collections import Counter
from dataclasses import dataclass, replace
from itertools import combinations, product
import json
from time import perf_counter

from mastery_dag.c123 import c1, c2, c3a, c3b, c4, c5, grade4_c1 as grade4

ADD, MISSING, SUBTRACT = (mode.tag for mode in c1.ADD_MODES)
MUL, PRIME = c3b.MUL_TAG, c1.PRIME_TAG
ADD_FAMILIES = ("add", "angle_add", "missing_addend", "subtract")
MUL_FAMILIES = ("multiply", "times10", "times100")
PRIME_FAMILIES = ("prime100", "prime120")
GROUPS = {
    "Add": ADD_FAMILIES[:2],
    "Add inverse": ADD_FAMILIES[2:],
    "Multiply": MUL_FAMILIES,
    "Prime": PRIME_FAMILIES,
}
REGIMES = (
    (100, 13000, 2500),
    (100, 16384, 700),
    (120, 13000, 2500),
    (120, 16384, 6000),
)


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
            failure = {"givens": givens, "stop": run.reason, "word": run.output}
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
    return c3a.fit_decision(rows, PRIME)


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
        return {"status": "interface block", "detail": "needs exactly two nonempty printed word chains",
                "raw_arity": family.arity, "output_kind": family.output_kind}
    alphabet = c1.DECIMAL.alphabet
    spellings = c1.DECIMAL.shortlex
    if family.output_kind == "order":
        ordered = (grade4.LESS, grade4.EQUAL, grade4.GREATER)
        alphabet = tuple(range(max(ordered) + 1))
        spellings = lambda width: ((label,) for label in ordered)
    elif family.output_kind != "number":
        return {"status": "interface block",
                "detail": f"no single decimal output word for {family.output_kind} result"}
    mode = c3a.ChainMode(family.tag, (0, 1), 2)
    try:
        acquisition = acquire(family, sample, mode, alphabet, spellings)
    except c3a.AcquisitionError as error:
        return {"status": "acquisition block", "detail": str(error), "rows": len(sample)}
    search = c3a.fit_chain(acquisition, (mode,), alphabet)
    cuts = Counter(tuple(len(cut.classes) for cut in report.cuts)
                   for report in search.codecs if report.failed_word is None)
    outcomes = Counter(reason for report in search.codecs for _, reason in report.assignment_outcomes)
    if search.layouts:
        raise RuntimeError(f"new C3a candidates require catalogue replay for {family.name}")
    result = {"status": "no layout", "rows": acquisition.solved,
              "cuts": [{"classes": widths, "codecs": count} for widths, count in sorted(cuts.items())],
              "cell_outcomes": outcomes, "state_cap": 2}
    if family.name == "multiply":
        try:
            acquire(family, cases(family, ((99, 99),)), mode, alphabet, spellings)
        except c3a.AcquisitionError as error:
            result["width_two_witness"] = str(error)
        else:
            raise RuntimeError("99 x 99 unexpectedly fit the three-digit answer horizon")
    return result


def audit_discovery(add, symbolic, mul_variants, prime_variants, direct, through_120, workloads):
    for family in grade4.FAMILIES:
        name = family.name
        seed, held = workloads[name]
        item = {"unit": family.unit, "family": name, "seed": len(seed), "held": len(held)}
        c3b_status = "no matching Mul/Prime discovery signature"
        c4_status = "no matching symbolic discovery signature"
        variants = {}
        if name in ADD_FAMILIES:
            item["c3a"] = {"status": "certified 001 projection returned by prepare_add"}
            variants["C3a/001"] = add.image
            if name != "subtract":
                variants["C4/decimal"] = symbolic.image
                c4_status = "symbolic decimal image"
            else:
                rejected = measure(machine(symbolic.image), seed[:1], family.accepts)
                c4_status = {"detail": "decimal controller dispatch admits tags 20 and 21 only",
                             "actual_replay": rejected.summary()}
        elif name in PRIME_FAMILIES:
            variants.update(prime_variants)
            variants.update({f"C3a/{layout.axes}": layout.image for layout in direct.layouts})
            search = direct if name == "prime100" else through_120
            item["c3a"] = {"status": search.rejection or "direct Boolean layouts", "conflict": search.conflict}
            c3b_status = "fitted on 0..100, then frozen"
        else:
            item["c3a"] = chain_attempt(family)
            if name in MUL_FAMILIES:
                variants.update(mul_variants)
                c3b_status = "fitted on width-two Mul, then frozen"
        item["c3b"] = c3b_status
        item["c4"] = c4_status
        replays = {}
        for variant, image in variants.items():
            runner = machine(image)
            replays[variant] = {
                "seed": measure(runner, seed, family.accepts).summary(),
                "held": measure(runner, held, family.accepts).summary() if held else None,
            }
        item["replays"] = replays
        emit("family", **item)


@dataclass(frozen=True)
class Installation:
    label: str
    bits: int
    atoms: frozenset[str]
    supports: dict[str, frozenset[str]]
    measurements: dict[str, Measurement]
    dispatch_ticks: dict[int, int]


def link(parts, routes, registry, label):
    """Relocate unchanged controllers under one charged public-tag dispatcher.

    Descriptor/index atoms share only full identical tables. C2 additionally
    interns identical 16-bit payload pairs in the linked binary.
    """
    op = c2.Op
    tag = c2.Reg(15)
    root = c2.Reg(0)
    base = len(routes) + 1
    offsets = []
    for _, image in parts:
        offsets.append(base)
        base += len(image.code)
    code = [c2.ins(op.READ, tag, root), *(
        c2.ins(op.EQ, tag, c2.Lit(value), offsets[part]) for value, part in routes
    )]
    # Branch fallthrough reaches the C3a Add controller with its own mode guards.
    atom_bits = {f"dispatch:{label}": 32 * len(code)}
    tables = []
    entries = {}
    for (name, image), offset in zip(parts, offsets, strict=True):
        atom_bits[f"code:{name}"] = 32 * len(image.code)
        descriptors = []
        for table in image.tables:
            if table not in tables:
                tables.append(table)
            descriptors.append(tables.index(table))
            key = registry.setdefault(table, f"index:{len(registry)}")
            size = len(table.rows) * len(table.rows[0])
            atom_bits[key] = 32 + 16 * (size + size % 2)
            for row in table.rows:
                for payload in row:
                    if payload is not None:
                        atom_bits[f"payload:{payload[0]}:{payload[1]}"] = 16
        entries[name] = (range(offset, offset + len(image.code)), tuple(descriptors))
        for instruction in image.code:
            args = instruction.args
            if instruction.op in (op.EQ, op.NE, op.CALL, op.JUMP):
                args = (*args[:-1], args[-1] + offset)
            if instruction.op == op.PROBE:
                args = (descriptors[args[0]], *args[1:])
            code.append(c2.ins(instruction.op, *args))
    image = c2.Image(tuple(code), tuple(tables))
    if image.bits != sum(atom_bits.values()):
        raise RuntimeError("physical storage atoms differ from canonical linked charge")
    return image, atom_bits, entries


def installations(add, symbolic, mul_variants, prime_variants, direct, workloads):
    prime_variants = prime_variants | {f"C3a/{item.axes}": item.image for item in direct.layouts}
    exports = {"Add": add.vectors[0], "Add inverse": add.vectors[1]}
    prepared_exports = {
        "C3b/prepared": ("Add",), "C3b/inverse": ("Add", "Add inverse"), "C3b/scan": ("Add",),
    }
    storage = {}
    registry = {}
    installed = []
    failures = Counter()
    for (mul_name, mul_image), (prime_name, prime_image), symbolic_route in product(
            mul_variants.items(), prime_variants.items(), (False, True)):
        label = f"{'C4+001' if symbolic_route else '001'}/{mul_name}/{prime_name}"
        parts = [("C3a/001", add.image), (mul_name, mul_image), (prime_name, prime_image)]
        routes = [(PRIME, 2), (MUL, 1)]
        if symbolic_route:
            parts.append(("C4/decimal", symbolic.image))
            routes.extend(((ADD, 3), (MISSING, 3)))
        try:
            image, bits, entries = link(parts, routes, registry, label)
        except c2.ImageCapacityError as error:
            failures[str(error)] += 1
            continue
        runner = machine(image)
        reports = {}
        for name in sum(GROUPS.values(), ()):
            seed, held = workloads[name]
            family = grade4.BY_NAME[name]
            reports[name] = measure(runner, tuple(dict.fromkeys(seed + held)), family.accepts)
        supports = {}
        for head, variant, names in (("Multiply", mul_name, MUL_FAMILIES),
                                     ("prime100", prime_name, ("prime100",)),
                                     ("prime120", prime_name, ("prime120",))):
            span, _ = entries[variant]
            descriptors = {slot for name in names for pc, slot in reports[name].probe_sites
                           if pc in span}
            _, add_indexes = entries["C3a/001"]
            # Equality alone earns no support edge. Require use of an exported table
            # by a C3b variant whose prepared action was certified by production.
            supports[head] = frozenset(
                prior for prior in prepared_exports.get(variant, ())
                if descriptors.intersection(add_indexes[i] for i in exports[prior])
            )
        for key, charge in bits.items():
            if storage.setdefault(key, charge) != charge:
                raise RuntimeError(f"inconsistent physical charge for {key}")
        dispatch_ticks = {printed: position + 2 for position, (printed, _) in enumerate(routes)}
        dispatch_ticks.update(
            (tag, len(routes) + 1) for tag in (ADD, MISSING, SUBTRACT) if tag not in dispatch_ticks
        )
        installed.append(Installation(label, image.bits, frozenset(bits), supports, reports, dispatch_ticks))
    emit("installations", physical=len(installed), capacity_rejections=failures)
    return tuple(installed), storage


def build_catalogue(installed, storage):
    """Create the joint schedule universe, projected below to each declared cap."""
    incompatible = tuple(combinations((f"dispatch:{candidate.label}" for candidate in installed), 2))
    by_bound = {}
    for bound in sorted({bound for bound, _, _ in REGIMES}):
        rehearsals, deployments = [], []
        terminals = tuple(name for names in GROUPS.values() for name in names
                          if name not in PRIME_FAMILIES or name == f"prime{bound}")
        for candidate in installed:
            for head, names in GROUPS.items():
                workload = (f"prime{bound}",) if head == "Prime" else names
                reports = tuple(candidate.measurements[name] for name in workload)
                if any(report.correct != report.count for report in reports):
                    continue
                price = sum(report.ticks for report in reports)
                peak = max(report.used[2] for report in reports)
                key = f"prime{bound}" if head == "Prime" else head
                support = candidate.supports.get(key, frozenset())
                row = c5.Schedule(head, support, candidate.atoms, price, candidate.label)
                rehearsals.append((row, peak, candidate.bits))
                for name, report in zip(workload, reports, strict=True):
                    row = c5.Schedule(name, support | {head}, candidate.atoms, report.ticks, candidate.label)
                    deployments.append((row, report.used[2], candidate.bits))
        base = c5.Catalogue(tuple(GROUPS), terminals, storage,
                            tuple(row for row, _, _ in rehearsals), tuple(row for row, _, _ in deployments),
                            c2.SkillLimits().bits, incompatible=incompatible)
        by_bound[bound] = base, rehearsals, deployments
    return by_bound


def depth(vertices, covers):
    heights = {vertex: 1 for vertex in vertices}
    for _ in vertices:
        for tail, head in covers:
            heights[head] = max(heights[head], heights[tail] + 1)
    return max(heights.values(), default=0)


def solve(bases, installed):
    installations_by_label = {candidate.label: candidate for candidate in installed}
    for bound, library, ticks in REGIMES:
        base, rehearsals, deployments = bases[bound]
        catalogue = replace(
            base, budget=library,
            rehearsals=tuple(row for row, t, l in rehearsals if t <= ticks and l <= library),
            deployments=tuple(row for row, t, l in deployments if t <= ticks and l <= library),
        )
        for faithful in (False, True):
            fields = dict(bound=bound, L_cap=library, T_cap=ticks, faithful=faithful,
                          rehearsal_rows=len(catalogue.rehearsals), deployment_rows=len(catalogue.deployments))
            start = perf_counter()
            try:
                result = c5.solve_mastery_dag(catalogue, faithful=faithful, time_limit=3.0)
            except RuntimeError as error:
                if str(error) != "decoded objective is inconsistent with the solver's certificate":
                    raise
                emit("dag", **fields, status="CERTIFICATE_ERROR", error=str(error),
                     call_seconds=round(perf_counter() - start, 6))
                continue
            fields.update(status=result.status, solve_seconds=round(result.solve_seconds, 6),
                          model_seconds=round(result.compile_seconds, 6),
                          lower_bound=None if result.bound is None else str(result.bound))
            if result.design is not None:
                design = result.design
                labels = {row.variant for row in (*design.rehearsals.values(), *design.deployments.values())}
                if len(labels) != 1:
                    raise RuntimeError("solver mixed physical installations")
                selected = installations_by_label[labels.pop()]
                if selected.bits != design.bits:
                    raise RuntimeError("C5 charged a different size than the selected C2 image")
                fields.update(V=sorted(design.skills), V_count=len(design.skills),
                              E=sorted(design.covers), L=design.bits,
                              depth=depth(design.skills, design.covers), objective=str(design.objective),
                              installation=selected.label, dispatch_ticks=selected.dispatch_ticks,
                              linked_APTL={name: selected.measurements[name].used
                                           for name in catalogue.terminals})
            emit("dag", **fields)


def main():
    start = perf_counter()
    workloads = {family.name: (cases(family, family.seed), cases(family, family.held))
                 for family in grade4.FAMILIES}
    add = c3b.prepare_add()
    mul, prime = c3b.discover_mul(add), c3b.discover_prime(add)
    symbolic = c4.discover_decimal()
    mul_variants = {f"C3b/{name}": getattr(mul, name) for name in ("prepared", "iterated", "interned")}
    prime_variants = {f"C3b/{name}": getattr(prime, name) for name in ("inverse", "scan")}
    direct = prime_fit("prime100", workloads["prime100"][0])
    through_120 = prime_fit("prime120", sum(workloads["prime120"], ()))
    if not direct.layouts or not all(c3a.verify_decision_certificate(item) for item in direct.layouts):
        raise RuntimeError("production direct decision certificate failed")
    emit("searches", add_route=add.mask, mul_candidate_comparisons=mul.answer_tests,
         mul_layouts=tuple(mul_variants), prime_direct_layouts=tuple(item.axes for item in direct.layouts),
         prime_orbit_maps=prime.tested_maps, symbolic_residual_states=len(symbolic.powers.rows))
    audit_discovery(add, symbolic, mul_variants, prime_variants, direct, through_120, workloads)
    endpoint = c1.Prompt(PRIME, (c1.DECIMAL.word(121),)).raw
    verifier = c1.PrimeVerifier(121)
    emit("prime_outside_slice", variants={
        name: measure(machine(image), (((121,), endpoint),), verifier.accepts).summary()
        for name, image in prime_variants.items()
    })
    configs, storage = installations(add, symbolic, mul_variants, prime_variants, direct, workloads)
    solve(build_catalogue(configs, storage), configs)
    emit("runtime", seconds=round(perf_counter() - start, 3))


if __name__ == "__main__":
    main()
