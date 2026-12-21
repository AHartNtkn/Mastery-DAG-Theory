"""Replayed Euclid witnesses for the conditional R3 backend checks."""

from collections import Counter
from dataclasses import replace

from mastery_dag.r01.domains import geometry
from mastery_dag.r01.model import (
    Atom, Format, Law, Presentation, PublicType, Representation, Request, Theory, eq, fun, var,
)
from mastery_dag.r01.primitive import Wire
from mastery_dag.r01.replay import verify
from mastery_dag.r01.sleep import (
    Instruction, Plan, add_body, align_sample, concrete_binding, mapped_child, open_cut, sleep,
)
from verify_r1a import Proof, geometry_corpus, occurrence_replay, verify_geometry_goals, verify_plan


def distance(a, b):
    return fun("d", "length", a, b)


def angle(a, o, b):
    return fun("alpha", "angle", a, o, b)


def r2c_presentation():
    """R2c §2's twenty local laws and three public requests."""
    a, b, c, o, f, p, m, x, y, z, u, w = (var(s, "point") for s in "abcofpmxyzuw")
    r, s = (var(t, "length") for t in "rs")
    d, ang = distance, angle

    def atom(predicate, *args):
        return Atom(predicate, args)

    def add(left, right):
        return fun("+", "length", left, right)

    zero = fun("0", "length")
    ab = d(a, b)
    circles = (atom("D", a, b), atom("<", ab, add(r, r)))
    opposite = (atom("H", a, b, o, f), atom("H", o, f, a, b))
    arms = (eq(d(x, o), d(y, u)), eq(d(z, o), d(w, u)))
    specifications = (
        ((a, b), (atom("D", a, b),), (), (atom("<", zero, ab),)),
        ((r, s), (atom("<", zero, s),), (), (atom("<", r, add(r, s)),)),
        ((a, b, r), circles, (c,), (atom("O", a, r, c), atom("O", b, r, c), atom("N", a, c, b))),
        ((a, b, r, o), (*circles, atom("N", a, o, b)), (f,),
         (atom("O", a, r, f), atom("O", b, r, f), atom("H", a, b, o, f))),
        ((a, r, c), (atom("O", a, r, c),), (), (eq(d(a, c), r),)),
        ((a, o, b), (atom("N", a, o, b),), (p,), (atom("R", o, b, p), atom("O", o, d(o, a), p))),
        ((a, o, b, p), (atom("N", a, o, b), atom("R", o, b, p)), (), (atom("N", a, o, p),)),
        ((a, o, b), (atom("N", a, o, b),), (), (atom("D", a, b),)),
        ((a, b, o, f), (atom("H", a, b, o, f),), (), (atom("D", o, f),)),
        ((a, b, o, f), (atom("D", a, b), atom("D", o, f), eq(d(a, o), d(b, o)),
                        eq(d(a, f), d(b, f))), (), (atom("H", o, f, a, b),)),
        ((a, o, b, f), opposite, (), (atom("I", a, o, b, f),)),
        ((a, o, b, p, f), (atom("I", a, o, p, f), atom("R", o, b, p)), (), (atom("I", a, o, b, f),)),
        ((a, o, b, f), (atom("I", a, o, b, f),), (m,), (atom("B", a, m, b), atom("R", o, f, m))),
        ((a, b, o, m, f), (atom("B", o, m, f), eq(d(a, o), d(b, o)), eq(d(a, f), d(b, f))),
         (), (eq(d(a, m), d(b, m)),)),
        ((x, o, z, y, u, w), (*arms, eq(d(x, z), d(y, w))), (), (eq(ang(x, o, z), ang(y, u, w)),)),
        ((x, o, z, y, u, w), (*arms, eq(ang(x, o, z), ang(y, u, w))), (), (eq(d(x, z), d(y, w)),)),
        ((o, b, p, z), (atom("R", o, b, p),), (), (eq(ang(b, o, z), ang(p, o, z)),)),
        ((a, o, f, m), (atom("R", o, f, m),), (), (eq(ang(a, o, f), ang(a, o, m)),)),
        ((a, b), (), (), (eq(ab, d(b, a)),)),
        ((a, o, b, f), opposite, (m,), (atom("B", a, m, b), atom("B", o, m, f))),
    )
    laws = tuple(Law(str(i), *spec) for i, spec in enumerate(specifications, 1))
    arities = {"D": 2, "N": 3, "H": 4, "R": 3, "I": 4, "B": 3}
    predicates = {k: ("point",) * n for k, n in arities.items()}
    predicates.update({"O": ("point", "length", "point"), "<": ("length", "length")})
    theory = Theory(
        ("point", "length", "angle"),
        {"d": (("point", "point"), "length"), "alpha": (("point",) * 3, "angle"),
         "+": (("length", "length"), "length"), "0": ((), "length")},
        predicates, laws,
    )
    point = Format("point")
    requests = (
        Request((a, b), (), (("c", point),), (atom("D", a, b),), (eq(d(a, c), ab), eq(d(b, c), ab))),
        Request((a, o, b), (), (("f", point),), (atom("N", a, o, b),),
                (atom("I", a, o, b, f), eq(ang(a, o, f), ang(b, o, f)))),
        Request((a, b), (), (("m", point),), (atom("D", a, b),),
                (atom("B", a, m, b), eq(d(a, m), d(b, m)))),
    )
    return Presentation(theory, Representation({"point": PublicType("point")}, {}), requests)


def apex_region(proof, a, b, distinct):
    ab = distance(a, b)
    positive = proof.law("1", a, b, premises=(distinct,))
    small = proof.law("2", ab, ab, premises=(positive,))
    joint = proof.law("3", a, b, ab, premises=(distinct, small))
    c = proof.literal(joint)
    ac = proof.law("5", a, ab, c, premises=(Wire(joint.event, 1),))
    bc = proof.law("5", b, ab, c, premises=(Wire(joint.event, 2),))
    return c, (ac, bc), Wire(joint.event, 3), small


def angle_region(proof, a, o, b, noncollinear):
    d = distance
    ray = proof.law("6", a, o, b, premises=(noncollinear,))
    p = proof.literal(ray)
    ray_mark = Wire(ray.event, 1)
    n = proof.law("7", a, o, b, p, premises=(noncollinear, ray_mark))
    distinct = proof.law("8", a, o, p, premises=(n,))
    positive = proof.law("1", a, p, premises=(distinct,))
    ap = d(a, p)
    small = proof.law("2", ap, ap, premises=(positive,))
    joint = proof.law("4", a, p, ap, o, premises=(distinct, small, n))
    f = proof.literal(joint)
    af = proof.law("5", a, ap, f, premises=(Wire(joint.event, 1),))
    pf = proof.law("5", p, ap, f, premises=(Wire(joint.event, 2),))
    same_f = proof.trans(af, proof.sym(pf))
    ao = proof.law("19", a, o)
    po = proof.law("19", p, o)
    op = proof.law("5", o, d(o, a), p, premises=(Wire(ray.event, 2),))
    same_o = proof.trans(ao, proof.sym(proof.trans(po, op)))
    side = Wire(joint.event, 3)
    distinct_of = proof.law("9", a, p, o, f, premises=(side,))
    other_side = proof.law("10", a, p, o, f, premises=(distinct, distinct_of, same_o, same_f))
    inner = proof.law("11", a, o, p, f, premises=(side, other_side))
    full_inner = proof.law("12", a, o, b, p, f, premises=(inner, ray_mark))
    reflexive = proof.step("refl", d(f, o))
    bisects_p = proof.law("15", a, o, f, p, o, f, premises=(same_o, reflexive, same_f))
    ray_angle = proof.law("17", o, b, p, f, premises=(ray_mark,))
    bisects = proof.subst(bisects_p, (1,), proof.sym(ray_angle))
    return f, full_inner, bisects


def midpoint_a(proof, a, b, o, radii, noncollinear):
    f, inner, bisects = angle_region(proof, a, o, b, noncollinear)
    joint = proof.law("13", a, o, b, f, premises=(inner,))
    m = proof.literal(joint)
    ray = Wire(joint.event, 2)
    same_o = proof.trans(radii[0], proof.sym(radii[1]))
    a_angle = proof.law("18", a, o, f, m, premises=(ray,))
    left = proof.trans(proof.sym(a_angle), bisects)
    b_angle = proof.law("18", b, o, f, m, premises=(ray,))
    same_m_angle = proof.trans(left, b_angle)
    reflexive = proof.step("refl", distance(m, o))
    same_m = proof.law("16", a, o, m, b, o, m, premises=(same_o, reflexive, same_m_angle))
    return m, (Wire(joint.event, 1), same_m)


def midpoint_b(proof, a, b, o, radii, noncollinear, distinct, small):
    ab = distance(a, b)
    joint = proof.law("4", a, b, ab, o, premises=(distinct, small, noncollinear))
    f = proof.literal(joint)
    af = proof.law("5", a, ab, f, premises=(Wire(joint.event, 1),))
    bf = proof.law("5", b, ab, f, premises=(Wire(joint.event, 2),))
    same_o = proof.trans(radii[0], proof.sym(radii[1]))
    same_f = proof.trans(af, proof.sym(bf))
    side = Wire(joint.event, 3)
    distinct_of = proof.law("9", a, b, o, f, premises=(side,))
    other_side = proof.law("10", a, b, o, f, premises=(distinct, distinct_of, same_o, same_f))
    intersection = proof.law("20", a, o, b, f, premises=(side, other_side))
    m = proof.literal(intersection)
    same_m = proof.law("14", a, b, o, m, f, premises=(Wire(intersection.event, 2), same_o, same_f))
    return m, (Wire(intersection.event, 1), same_m)


def finish(proof, name, goals):
    root = proof.emit(name)
    spelling = proof.sym(proof.step("define", proof.read(root), (), None))

    def occurrences(term, path):
        if term == name:
            yield path
        else:
            for i, arg in enumerate(term.args):
                yield from occurrences(arg, (*path, i))

    checked = []
    for goal in goals:
        for i, arg in enumerate(proof.literal(goal).args):
            for path in occurrences(arg, (i,)):
                goal = proof.subst(goal, path, spelling)
        checked.append(goal)
    return proof.sample((root,), tuple(checked))


def r2c_corpus():
    presentation = r2c_presentation()
    apex, angle_request, midpoint = presentation.requests
    rows = []
    for i, request in enumerate((apex, angle_request, midpoint, midpoint)):
        proof = Proof(presentation, request, ())
        if i == 1:
            name, *goals = angle_region(proof, *proof.kernel.names, Wire(-1, 3))
        else:
            a, b = proof.kernel.names
            distinct = Wire(-1, 2)
            o, radii, noncollinear, small = apex_region(proof, a, b, distinct)
            if i == 0:
                name, goals = o, radii
            elif i == 2:
                name, goals = midpoint_a(proof, a, b, o, radii, noncollinear)
            else:
                name, goals = midpoint_b(proof, a, b, o, radii, noncollinear, distinct, small)
        assert proof.length == (5, 25, 40, 16)[i]
        row = finish(proof, name, goals)
        assert proof.length == (11, 32, 47, 23)[i]
        depths = [v.depth for v in proof.kernel.vertices if v.action.op == "law"
                  and presentation.theory.laws[v.action.args[0]].witnesses]
        assert max(depths) == (1, 2, 4, 3)[i]
        rows.append(row)
    return tuple(rows)


def by_size(dictionary):
    return {len(skill.steps): i for i, skill in enumerate(dictionary.library)}


def selected(dictionary, mask):
    return tuple(skill for i, skill in enumerate(dictionary.library) if mask & (1 << i))


def mask_members(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


def attainable(repertoire, eligible):
    """Endpoints of all irreversible histories, including intermediate sets."""
    reached = {0}
    for mastery in range(repertoire + 1):
        if mastery in reached:
            for head in mask_members(repertoire & ~mastery):
                if eligible(mastery, head):
                    reached.add(mastery | (1 << head))
    return reached


def r2b_dictionary():
    from mastery_dag.r01.reintegrated import conditional_plan

    corpus, _ = geometry_corpus()
    learned = sleep(corpus)
    verify_plan(corpus, learned.plan, learned.certificates, learned.aligned)
    i1, transfer = corpus[0][0].requests
    for row, request in zip(corpus, (i1, transfer, transfer), strict=True):
        verify_geometry_goals(row, request)
    assert (learned.raw_j, learned.j, learned.setup, learned.replay) == (928, 528, 432, 96)
    return conditional_plan(corpus, learned=learned)


def instruction(sample, callee, skill, indices):
    cut = open_cut(sample.kernel, indices)
    return Instruction(tuple(indices), callee, concrete_binding(skill, cut))


def factored_skill(sample, cut, library, sites):
    children = []
    for offset, indices, callee in sites:
        child = open_cut(sample.kernel, indices)
        context, ports = mapped_child(library[callee], child, cut, offset)
        children.append((callee, context, ports))
    return add_body(cut.skill, library, (children,))


def r2b_union_plan():
    """Add U, the checked transfer prefix through radius before E emission."""
    from mastery_dag.r01.reintegrated import checked_plan
    from mastery_dag.r01.replay import slice_run

    corpus, _ = geometry_corpus()
    learned = sleep(corpus)
    presentation, transfer, raw, certificate, receipts = corpus[1]
    prefix, rename = verify(presentation, transfer, raw, certificate)
    # The paper corpus exports names and records name-goal receipt sinks.
    # U keeps the first answer and the complete ray head, including E.
    request = replace(transfer, outputs=transfer.outputs[:1])
    answers = rename.map(certificate.answers[:1])
    sinks = rename.map(receipts)
    sliced = slice_run(prefix, answers, (), sinks)
    assert tuple(i for i, _ in sliced.vertices) == tuple(range(22))
    sample = align_sample(presentation, request, raw, replace(sliced, observations=()), sinks)
    cut = open_cut(sample.kernel, range(22))
    library = learned.library
    u = factored_skill(sample, cut, library, ((0, range(12), 0),))
    plan = Plan(library + (u,), learned.plan.runs + ((instruction(sample, 2, u, range(22)),),))
    return checked_plan(learned.aligned + (sample,), plan)


def check_r2b(solve):
    from mastery_dag.r01.reintegrated import Case, Prompt, Settings, Task, compile_rows, evaluate_wake

    def prompts():
        presentation, _, _ = geometry()
        return tuple(Prompt(presentation, request, ()) for request in presentation.requests)

    def rebuild(bounds):
        i1, transfer = prompts()
        tasks = tuple(Task((Case(prompt, 3400),), bound)
                      for prompt, bound in zip((i1, transfer), bounds, strict=True))
        return compile_rows(r2b_dictionary(), tasks, Settings(224))

    dictionary = r2b_dictionary()
    i1, transfer = prompts()
    sizes = by_size(dictionary)
    s, t = sizes[12], sizes[23]
    sm, tm = 1 << s, 1 << t
    full = sm | tm
    costs = tuple(dictionary.preparation(full, head, mastery).cost
                  for head, mastery in ((s, 0), (t, 0), (t, sm)))
    assert costs == (208, 384, 224), costs
    assert dictionary.preparation(tm, t, 0).cost == 384

    transfers = {}
    for mode in ("committed", "best"):
        for projection in ((), (0, 1)):
            runs = tuple(evaluate_wake(transfer, selected(dictionary, mask), cap=3400,
                                       projection=projection, mode=mode)
                         for mask in (0, sm, tm, full))
            costs = tuple(run.cost for run in runs)
            transfers[mode, projection] = costs
            expected = (3353, 3216, 438, 442) if projection else (3350, 3213, 434, 438)
            assert costs == expected, (mode, projection, costs)
            if projection:
                checkpoints = tuple(run.checkpoint_cost for run in runs)
                assert checkpoints == (504, 209, 210, 214 if mode == "committed" else 213)
                for run in runs:
                    route = run.winner
                    assert route.checkpoints[0].certificate.answers == route.run.certificate.answers[:1]
            if mode == "committed":
                ledgers = []
                for run in runs:
                    counts = Counter()
                    for _, event, ticks, _ in run.winner.run.ledger.log:
                        counts[event] += ticks
                    ledgers.append((counts["raw"] // 16, counts["proposal"], counts["chart"],
                                    counts["focus"] + counts["guards"]))
                chart = (31, 22, 10, 10) if projection else (28, 19, 6, 6)
                assert ledgers == [(205, 42, chart[0], 0), (194, 34, chart[1], 56),
                                   (25, 0, chart[2], 28), (25, 0, chart[3], 32)], ledgers
    print("R2b transfer tables (empty, S, T, ST)", transfers)

    for mode, expected in (("best", (504, 209, 210, 213)), ("committed", (504, 209, 210, 214))):
        runs = tuple(evaluate_wake(i1, selected(dictionary, mask), cap=504, mode=mode)
                     for mask in (0, sm, tm, full))
        assert tuple(run.cost for run in runs) == expected, (mode, tuple(run.cost for run in runs))
    for cap, mode, mask, success in (
        (209, "best", sm, 209), (209, "best", full, None),
        (210, "best", tm, 210), (210, "best", full, None),
        (213, "best", full, 213), (213, "committed", full, None),
    ):
        result = evaluate_wake(i1, selected(dictionary, mask), cap=cap, mode=mode)
        assert result.cost == success, (cap, mode, mask, result.cost)

    solve("R2b Euclid", lambda: rebuild((214, 438)), (1087, 2, 1, 432, 652, 1))
    solve("R2b commitment boundary", lambda: rebuild((213, 438)), None)

    union = r2b_union_plan()
    sizes = by_size(union)
    s, t, u = (sizes[n] for n in (12, 23, 22))
    sm, tm, um = (1 << i for i in (s, t, u))
    full = sm | tm | um
    assert union.preparation(full, t, sm | um).cost == 228
    checkpoint = {}
    for mask in (sm, sm | tm, sm | um):
        checkpoint[mask] = evaluate_wake(i1, selected(union, mask), cap=214, mode="committed").cost
    assert checkpoint == {sm: 209, sm | tm: 214, sm | um: 214}, checkpoint

    def gate(mastery, head):
        if 1 << head == sm:
            return mastery == 0
        return bool(mastery & sm) and checkpoint[mastery] <= 209

    reached = attainable(full, gate)
    assert reached == {0, sm, sm | tm, sm | um}, reached
    print("R2b I.1: best 209→213, committed 209→214, ST and SU reachable, STU unreachable")


def r2c_disjunctive_plan(corpus):
    """A shares G with the angle proof and the five-action apex with B."""
    from mastery_dag.r01.reintegrated import checked_plan

    _, angle_row, a_row, b_row = corpus
    angle_sample, a_sample, b_sample = (align_sample(*row) for row in (angle_row, a_row, b_row))
    e_region = range(5)
    g_region = range(5, 30)
    a_region = range(47)
    e = open_cut(a_sample.kernel, e_region).skill
    g = open_cut(a_sample.kernel, g_region).skill
    a = factored_skill(a_sample, open_cut(a_sample.kernel, a_region), (e, g),
                      ((0, e_region, 0), (5, g_region, 1)))

    def remainder(sample, first):
        return tuple(Instruction((i,)) for i in range(first, len(sample.kernel.vertices)))

    runs = (
        (instruction(angle_sample, 1, g, range(25)), *remainder(angle_sample, 25)),
        (instruction(a_sample, 2, a, a_region),),
        (instruction(b_sample, 0, e, e_region), *remainder(b_sample, 5)),
    )
    return checked_plan((angle_sample, a_sample, b_sample), Plan((e, g, a), runs))


def check_r2c():
    from mastery_dag.r01.reintegrated import Prompt, conditional_plan, evaluate_wake
    from mastery_dag.r01.skills import receipts, trials

    corpus = r2c_corpus()
    doubled = corpus * 2
    learned = sleep(doubled)
    assert learned.completed
    assert (learned.raw_j, learned.j, learned.setup, learned.replay) == (3616, 1840, 1556, 284)
    verify_plan(doubled, learned.plan, learned.certificates, learned.aligned)
    dictionary = conditional_plan(doubled, learned=learned)
    sizes = by_size(dictionary)
    g, a, angle, b, apex = (sizes[n] for n in (25, 47, 32, 23, 11))
    gm = 1 << g
    full = (1 << len(dictionary.library)) - 1

    helpful = set()
    for head in mask_members(full):
        for background in range(full + 1):
            if background & (1 << head):
                continue
            baseline = dictionary.preparation(full, head, background).cost
            for tail in mask_members(full & ~background & ~(1 << head)):
                if dictionary.preparation(full, head, background | (1 << tail)).cost < baseline:
                    helpful.add((tail, head))
    assert helpful == {(g, a), (g, angle)}, helpful
    for head, expected in ((a, (768, 402)), (angle, (528, 162))):
        assert tuple(dictionary.preparation(full, head, m).cost for m in (0, gm)) == expected
        assert expected[1] <= 416 < expected[0]
    for head, expected in ((g, 416), (b, 384), (apex, 192)):
        assert dictionary.preparation(full, head, 0).cost == expected
    midpoint = Prompt(*corpus[2][:3])
    for head, depth, run, mastery in ((a, 4, 2, gm | (1 << a)), (b, 3, 3, 1 << b)):
        result = evaluate_wake(midpoint, selected(dictionary, 1 << head), cap=150, mode="committed")
        assert result.cost is None
        assert any(depth in skip[-1] for skip in result.runs[0].run.skips), result.runs[0].run.skips
        proof, _ = verify(*corpus[run][:3], learned.certificates[run])
        skill = dictionary.library[head]
        prefix, trial, _ = occurrence_replay(corpus[run], proof, 0, skill)
        focus = tuple(resource for _, resource in trial.ports)
        bucket = tuple(s for s in selected(dictionary, mastery) if s.bucket == skill.bucket)
        record = receipts(prefix)
        passing = tuple(s for s in bucket if next(trials(s, prefix, focus, record), None) is not None)
        assert passing == (skill,)
        assert 24 + sum(s.p + s.g for s in bucket) + len(passing) == 28

    disjunctive = r2c_disjunctive_plan(corpus)
    sizes = by_size(disjunctive)
    e, g, a = (sizes[n] for n in (5, 25, 47))
    em, gm, am = (1 << i for i in (e, g, a))
    full = em | gm | am
    assert tuple(disjunctive.preparation(full, head, 0).cost for head in (e, g, a)) == (96, 416, 768)
    assert tuple(disjunctive.preparation(full, a, m).cost for m in (em, gm)) == (720, 397)
    reached = attainable(full, lambda m, s: disjunctive.preparation(full, s, m).cost <= 720)
    assert em | am in reached and gm | am in reached and am not in reached
    print("R2c: G→A 768→402, G→Angle 528→162, B foundation at 384")
    print("R2c: disjunctive A costs 768 / 720 after E0 / 397 after G; intersection unreachable")
