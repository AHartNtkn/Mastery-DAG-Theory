"""Verify C3b discovery and C5 optimization through the production entry points."""

from dataclasses import replace
from fractions import Fraction
from random import Random
import sys
from time import perf_counter

from mastery_dag.c123 import c1, c2, c3b, c5


def require(condition, *evidence):
    if not condition:
        raise AssertionError(evidence)


def phase(label, start):
    print(f"{label} ({perf_counter() - start:.3f} s)", flush=True)


def binary_machine(image):
    decoded = c2.Image.from_bytes(image.canonical_bytes)
    require(decoded == image, "C2 binary round trip", image.counts)
    return c2.Machine(decoded)


def mul_prompt(left, right, notation=c1.DECIMAL):
    return c1.Prompt(c3b.MUL_TAG, (notation.word(left), notation.word(right)))


def check_answer(machine, prompt, verifier):
    run = machine.run(prompt.raw, submission=True)
    require(run.reason is None and verifier.accepts_prompt(prompt, run.submission),
            "C1 discharge", prompt, run)
    return run


def check_mul_fit(discovery, notation):
    fit = discovery.fit
    zero = notation.digits[0]
    require(fit.driver == 1 and not fit.reverse, "printed second-field fold", fit)
    require(fit.seed == (zero,) and fit.insertion == ("right", zero),
            "discovered seed and extension", fit)
    paths = dict(fit.paths)
    require(set(paths) == set(notation.alphabet), "one path for every letter", paths)
    for digit, letter in enumerate(notation.digits):
        path = paths[letter]
        require(len(path) == digit and all(a.current_first and a.literal is None for a in path),
                "one forward action with the other field as argument", letter, path)


def check_firewall(machine, verifier, raw_inputs):
    for raw in raw_inputs:
        c1.firewall_pair(machine, raw, eligible=verifier.eligible,
                         accepts=verifier.accepts, expected=verifier.expected_raw)


def verify_mul(add):
    start = perf_counter()
    discovery = c3b.discover_mul(add)
    check_mul_fit(discovery, c1.DECIMAL)
    print(f"Mul search {discovery.action_vectors} action vectors, {discovery.edges} edges, "
          f"{discovery.matches}/{discovery.folds_tested} folds, "
          f"{discovery.row_comparisons} row comparisons, {discovery.answer_tests} answer tests")
    require((discovery.action_vectors, discovery.edges, discovery.matches, discovery.folds_tested,
             discovery.row_comparisons, discovery.answer_tests) == (440, 76, 2, 84, 18_092, 24_512_500),
            "Mul search counts")

    renamed = c1.DecimalFormat(tuple(reversed(c1.DECIMAL.digits)))
    control = c3b.discover_mul(c3b.prepare_add(renamed), renamed)
    check_mul_fit(control, renamed)
    boundary = ((0, 999), (999, 0), (12, 13), (99, 99), (100, 100),
                (307, 89), (89, 307), (999, 999))
    sampled = tuple((100 + i // 900, 100 + i % 900)
                    for i in Random(0).sample(range(810_000), 100))
    verifier = c3b.MulVerifier(3)
    control_verifier = c3b.MulVerifier(3, renamed)
    variants = (("prepared", (59, 3, 210, 20), 1967), ("iterated", (61, 4, 60, 21), 5251),
                ("interned", (57, 3, 140, 21), 1889))
    for variant, counts, corner_ticks in variants:
        image = getattr(discovery, variant)
        control_image = getattr(control, variant)
        require(image.counts == control_image.counts == counts, "conjugate library charges", variant)
        machine = binary_machine(image)
        control_machine = binary_machine(control_image)
        print(f"Mul {variant} {image.counts}, {image.bits} bits")
        for left, right in (*boundary, *sampled):
            run = check_answer(machine, mul_prompt(left, right), verifier)
            renamed_run = check_answer(control_machine, mul_prompt(left, right, renamed),
                                       control_verifier)
            require(renamed_run.output == tuple(9 - d for d in run.output)
                    and renamed_run.used == run.used, "conjugate replay", variant, left, right)
            if (left, right) == (999, 999):
                require((run.paper, run.ticks) == (9, corner_ticks), "Mul corner charge", variant, run)
    verifier = c3b.MulVerifier(2)
    cases = [mul_prompt(a, b).raw for a, b in ((0, 0), (1, 99), (12, 13), (99, 99), (307, 89))]
    cases.extend(c1.render_words(tag, words) for tag, words in (
        (126, ((1,), (2,))), (c3b.MUL_TAG, (None, (1,))),
        (c3b.MUL_TAG, ((1,), None)), (c3b.MUL_TAG, ((0, 1), (2,))),
        (c3b.MUL_TAG, ((1,), (12,))),
    ))
    for variant, _, _ in variants:
        check_firewall(binary_machine(getattr(discovery, variant)), verifier, cases)
    phase("Mul discovery, transfer, digit conjugation, and ten firewall cases per image", start)
    return discovery


def verify_prime(add):
    start = perf_counter()
    discovery = c3b.discover_prime(add)
    equality = {a.destination for a in discovery.atoms if a.operation is None}
    orbits = tuple(a for a in discovery.atoms if a.operation is not None)
    require(equality == {(0,), (1,)} and len(discovery.atoms) == 6,
            "Prime singletons and orbit count", discovery.atoms)
    require(tuple((a.operation, a.fixed_first, a.parameter, a.destination, len(a.support))
                  for a in orbits) == tuple(("inverse", True, (d,), (d,), n)
                                           for d, n in ((2, 49), (3, 32), (5, 19), (7, 13))),
            "Prime inverse pullbacks", orbits)
    print(f"Prime search {discovery.tested_maps} maps, {discovery.cyclic_maps} cyclic, "
          f"{discovery.orbit_atoms} orbit atoms, pure {discovery.pure_atoms}, "
          f"distinct supports {discovery.distinct_supports}, cover costs {discovery.cover_costs}")
    require((discovery.tested_maps, discovery.cyclic_maps, discovery.orbit_atoms,
             discovery.pure_atoms, discovery.distinct_supports, discovery.cover_costs)
            == (404, 104, 30_300, (8484, 2409), (2167, 158), (14, 37)), "Prime search counts")
    verifier = c1.PrimeVerifier(121)
    for variant, counts, peak, total in (("inverse", (54, 4, 400, 20), 597, 25950),
                                         ("scan", (125, 2, 200, 20), 3839, 142967)):
        image = getattr(discovery, variant)
        machine = binary_machine(image)
        ticks = []
        for prompt in c1.prime_slice(120):
            run = check_answer(machine, prompt, verifier)
            require(run.paper == 1, "Prime paper charge", prompt, run)
            ticks.append(run.ticks)
        require((image.counts, max(ticks), sum(ticks)) == (counts, peak, total),
                "Prime replay charges", variant, image.counts, max(ticks), sum(ticks))
        first_gap = c1.Prompt(c1.PRIME_TAG, ((1, 2, 1),))
        run = machine.run(first_gap.raw, submission=True)
        require(run.reason is None and run.output == (c1.YES,)
                and verifier.expected(first_gap) == (c1.NO,), "first Prime gap at 121", run)
        check_firewall(machine, verifier,
                       [c1.Prompt(c1.PRIME_TAG, (c1.DECIMAL.word(n),)).raw for n in (0, 97, 121)]
                       + [trial.raw for trial in c1.malformed_prime(121)])
        print(f"Prime {variant} {image.counts}, {image.bits} bits, 121/121, first gap 121")
    phase("Prime discovery, transfer, first gap, and ten firewall cases per image", start)
    return discovery


def compare_solver(catalogue, *, faithful=False):
    oracle = c5.brute_force_orders(catalogue, faithful=faithful)
    solved = c5.solve_mastery_dag(catalogue, faithful=faithful)
    if oracle.objective is None:
        require(solved.status == "INFEASIBLE" and solved.design is None, "infeasible", solved)
    else:
        design = solved.design
        require(solved.status == "OPTIMAL" and design.objective == solved.bound == oracle.objective,
                "solver/oracle minimum", solved, oracle.objective)
        require((design.skills, design.covers, design.atoms) in oracle.minimizers,
                "solver/oracle minimizer", design)
    return oracle


def verify_oracle():
    start = perf_counter()
    for h, tight, compulsory, faithful in ((5, 48, 35, 38), (6, 55, 38, 44), (7, 63, 44, 45)):
        for budget in (5, 9):
            catalogue = c5.synthetic_catalogue(h, budget=budget)
            for exact in (False, True):
                oracle = compare_solver(catalogue, faithful=exact)
                require(oracle.objective == (tight if budget == 5 else faithful if exact else compulsory),
                        "draft synthetic minimum", h, budget, exact, oracle.objective)
    chain = frozenset({("0", "2"), ("2", "3"), ("3", "4")})
    fork = frozenset({("0", "2"), ("2", "3"), ("2", "4")})
    for price, expected in ((3, {chain, fork}), (4, {fork})):
        oracle = compare_solver(c5.synthetic_catalogue(5, budget=9, joint_price=price))
        require({covers for _, covers, _ in oracle.minimizers} == expected,
                "compulsory fork versus chain", price, oracle.minimizers)
    compare_solver(c5.synthetic_catalogue(7, budget=9, ticks=7))

    catalogue = c5.Catalogue(
        skills=("A",), terminals=("task",), atom_bits={"base": 3, "good": 2, "bad": 1},
        rehearsals=(c5.Schedule("A", frozenset(), frozenset({"bad"}), 2),
                    c5.Schedule("A", frozenset(), frozenset({"base", "good"}), Fraction(9, 2))),
        deployments=(c5.Schedule("task", frozenset({"A"}), frozenset({"good"}), 2),),
        budget=5, mandatory_atoms={"A": frozenset({"base"})}, incompatible=(("good", "bad"),),
        skill_weight=Fraction(1, 2), order_weight=Fraction(1, 3),
        terminal_weights={"task": Fraction(3, 2)},
        overloads={"A": c5.Overload(Fraction(1, 2), 3, 2)},
    )
    for cap in (5, 6):
        require(compare_solver(replace(catalogue, budget=cap)).objective == 10,
                "convex overload, exact rational weights, incompatibility, and shared storage", cap)
    phase("Fifteen baseline oracle comparisons and two rational storage checks", start)


def check_link(profile, design, bound):
    mul = design.rehearsals["M"].variant
    prime = design.rehearsals["Q"].variant
    require(design.deployments["Mul"].variant == mul
            and design.deployments["Prime"].variant == prime, "consistent joint controller")
    image = profile.link(mul, prime)
    require(image.bits == design.bits, "actual linked bit charge", image.counts, design.bits)
    machine = binary_machine(image)
    for index, mode in enumerate(c1.ADD_MODES):
        words = ((9, 9), (9, 9)) if index == 0 else ((1,), (1, 0))
        if index == 2:
            words = words[::-1]
        prompt = c1.Prompt(mode.tag, words)
        standalone = profile.images["S" if index == 0 else "D", "001"]
        run = check_answer(machine, prompt, c1.AddVerifier(2, mode))
        require(run.ticks == binary_machine(standalone).run(prompt.raw).ticks + 3,
                "Add/Sub dispatch charge", mode)
    for head, variant, prompt, verifier, overhead in (
        ("M", mul, mul_prompt(99, 99), c3b.MulVerifier(2), 3),
        ("Q", prime, c1.Prompt(c1.PRIME_TAG, (c1.DECIMAL.word(bound),)),
         c1.PrimeVerifier(bound), 2),
    ):
        run = check_answer(machine, prompt, verifier)
        standalone = binary_machine(profile.images[head, variant]).run(prompt.raw)
        require((run.ticks, run.paper) == (standalone.ticks + overhead, standalone.paper),
                "Mul/Prime dispatch charge", variant, run, standalone)


def verify_arithmetic(add, mul, prime):
    start = perf_counter()
    profile = c5.arithmetic_profile(add, mul, prime, bound=120)
    for variant, peak, total in (("prepared", 987, 4736161), ("iterated", 2447, 8473906),
                                  ("interned", 953, 4661762)):
        charge = profile.profiles["M", variant]
        require(charge.correct == charge.tested == 10_000, "full width-two discharge", variant, charge)
        require((charge.paper, charge.peak_ticks, charge.total_ticks) == (6, peak, total),
                "width-two Mul charges", variant, charge)
        print(f"Width-two Mul {variant} 10000/10000, paper {charge.paper}, "
              f"peak {charge.peak_ticks}, total {charge.total_ticks} ticks")
    phase("Exact C2 catalogue replay", start)

    regimes = (
        (100, 12432, 10000, False, ("prepared", "RE"), {("S", "M")}, 12432, 13410889),
        (100, 16384, 10000, False, ("interned", "RR"), set(), 15104, 13261836),
        (120, 13000, 990, False, ("prepared", "inverse"), {("S", "M"), ("D", "Q")}, 12608, 13460616),
        (120, 16384, 10000, True, ("prepared", "scan"), {("S", "M"), ("S", "Q")}, 14880, 11675309),
        (120, 16384, 990, True, ("interned", "inverse"), {("D", "Q")}, 14704, 12302147),
    )
    start = perf_counter()
    for bound, budget, ticks, forward_only, variants, covers, bits, objective in regimes:
        catalogue = c5.arithmetic_catalogue(profile, bound=bound, budget=budget,
                                            ticks=ticks, forward_only=forward_only)
        for faithful in (False, True):
            solved = c5.solve_mastery_dag(catalogue, faithful=faithful)
            require(solved.status == "OPTIMAL" and solved.design.objective == solved.bound,
                    "proven arithmetic optimum", bound, budget, ticks, faithful, solved)
            design = solved.design
            selected = design.rehearsals["M"].variant, design.rehearsals["Q"].variant
            require((selected, design.covers, design.bits, design.objective)
                    == (variants, covers, bits, objective), "arithmetic regime", design)
            if not faithful:
                check_link(profile, design, bound)
        print(f"Arithmetic N={bound} L={budget} T={ticks} forward-only={forward_only}, "
              f"{'/'.join(variants)}, {sorted(covers)}, {bits} bits, J={objective}")
    phase("Five joint arithmetic regimes in both order modes", start)


def verify_scale():
    start = perf_counter()
    for h, faithful, expected in ((50, False, 7105), (50, True, 8362),
                                  (100, False, 14148), (100, True, 16770)):
        solved = c5.solve_mastery_dag(c5.scale_catalogue(h), faithful=faithful)
        require(solved.status == "OPTIMAL" and solved.design.objective == solved.bound == expected,
                "structured scale optimum", h, faithful, solved)
        design = solved.design
        print(f"Scale {h:3} {'faithful' if faithful else 'compulsory':10} "
              f"J={design.objective}, {len(design.skills)}/{len(design.covers)}/{len(design.order)} "
              f"skills/covers/pairs, {design.bits} bits, solve {solved.solve_seconds:.3f} s", flush=True)
    blocked = c5.solve_mastery_dag(c5.scale_catalogue(50, ticks=89))
    require(blocked.status == "INFEASIBLE", "terminal groups survive time filtering", blocked)
    phase("Four curriculum-scale optima and one infeasible time cap", start)


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    add = c3b.prepare_add()
    mul = verify_mul(add)
    prime = verify_prime(add)
    verify_oracle()
    verify_arithmetic(add, mul, prime)
    verify_scale()
    phase("Complete C3b and C5 verification", start)


if __name__ == "__main__":
    main()
