"""Checked conditional witnesses for the R2a part of Stage 2."""

from dataclasses import replace
from mastery_dag.r01.graph_id import graph_key
from mastery_dag.r01.model import (
    Atom, Constructor, Format, Law, Presentation, PublicType, Representation, Request,
    Term, Test, Theory, Tree, eq, fun, var,
)
from mastery_dag.r01.peer import PeerSearch, act, decode, form_spelling, same_prefix
from mastery_dag.r01.primitive import InvalidAction, Wire, at
from mastery_dag.r01.replay import slice_run, start, verify
from mastery_dag.r01.sleep import (
    Instruction, Plan, Prices, align_sample, child_reference, concrete_binding, mapped_child,
    open_cut, reprice,
)


TICKS = Prices(execution=16, preparation=16, header=16, retrieval=16,
               parameter=1, guard=1, success=1)


def zx():
    def sort(m, n):
        return f"D{m}{n}"

    widths = range(1, 5)
    sorts = tuple(sort(m, n) for m in widths for n in widths)
    functions = {p: ((), "D11") for p in ("I", "S", "P", "T")}
    functions.update({"D": ((), "D12"), "M": ((), "D21"), "V": ((), "D22")})
    for m in widths:
        for n in widths:
            for p in widths:
                functions[f"comp{m}{n}{p}"] = (sort(m, n), sort(n, p)), sort(m, p)
    for m in widths:
        for n in widths:
            for p in range(1, 5 - m):
                for q in range(1, 5 - n):
                    functions[f"tensor{m}{n}{p}{q}"] = (sort(m, n), sort(p, q)), sort(m + p, n + q)

    def node(symbol, *args):
        return fun(symbol, functions[symbol][1], *args)

    def comp(a, b):
        return node(f"comp{a.sort[1:]}{b.sort[2]}", a, b)

    def tensor(a, b):
        return node(f"tensor{a.sort[1:]}{b.sort[1:]}", a, b)

    I, S, P, T, D, M, V = tuple(node(p) for p in ("I", "S", "P", "T", "D", "M", "V"))
    H = comp(tensor(D, D), comp(tensor(I, tensor(V, I)), tensor(M, M)))
    x, y, z = (var(s, "D11") for s in ("x", "y", "z"))
    equations = (
        ((), comp(T, T), P),
        ((), comp(S, S), P),
        ((), I, comp(S, T)),
        ((), H, comp(M, D)),
        ((x, y, z), comp(comp(x, y), z), comp(x, comp(y, z))),
        ((x,), comp(I, x), x),
    )
    laws = tuple(Law(name, vs, (), (), (eq(l, r),))
                 for name, (vs, l, r) in zip(("TT", "SS", "ST", "H", "assoc", "left"), equations))
    constructors = {label: Constructor(label, result, args,
                    node(label, *(Term("child", i, sort) for i, sort in enumerate(args))))
                    for label, (args, result) in functions.items()}
    representation = Representation({s: PublicType(s) for s in sorts}, constructors)
    a, b, w = (var(s, "D22") for s in ("a", "b", "w"))
    request = Request((), (("a", Format("D22")), ("b", Format("D22"))),
                      (("w", Format("D22", (Test("label", label="P"),))),),
                      (), (eq(comp(a, b), w),))
    presentation = Presentation(Theory(sorts, functions, {}, laws), representation, (request,))
    return presentation, request, (I, S, P, T, D, M, V, H), comp, tensor


def tree(term):
    return Tree(term.kind if term.kind == "name" else "node", term.symbol, tuple(map(tree, term.args)))


def compose_prefix(presentation, request, raw, comp):
    kernel = start(presentation, request, raw)
    observations = []
    proofs = tuple(decode(kernel, h, observations)[0] for h in kernel.roots)
    subject = comp(*(kernel.ptr(h) for h in kernel.roots))
    current = act(kernel, "cong", subject, tuple(enumerate(proofs)))
    return kernel, observations, current


def equality_step(kernel, current, law, path, args=(), reverse=False, imports=()):
    proof = act(kernel, "law", law, args, imports)
    if reverse:
        proof = act(kernel, "sym", proof)
    return act(kernel, "subst", current, path, proof)


def zx_plan():
    presentation, request, (I, S, P, T, D, M, V, H), comp, tensor = zx()
    rows = (
        (tensor(P, I), tensor(comp(T, T), I), (1, 0, 0), 0, 51),
        (tensor(P, I), tensor(comp(S, S), I), (1, 0, 0), 1, 51),
        (tensor(comp(S, T), I), tensor(I, I), (1, 0, 0), 2, 49),
        (comp(M, D), H, (1, 0), 3, 91),
        (tensor(comp(S, P), I), tensor(T, I), (1, 0, 0), 4, 59),
    )
    samples, cuts, regions = [], [], []
    for a, w, path, index, expected_size in rows:
        raw = tree(a), tree(V)
        kernel, observations, current = compose_prefix(presentation, request, raw, comp)
        begin = len(kernel.vertices)
        if index == 4:
            local = act(kernel, "refl", comp(S, P))
            local = equality_step(kernel, local, 0, (1, 1), reverse=True)
            local = equality_step(kernel, local, 4, (1,), (S, T, T), reverse=True)
            local = equality_step(kernel, local, 2, (1, 0), reverse=True)
            local = equality_step(kernel, local, 5, (1,), (T,))
        else:
            local = act(kernel, "sym", act(kernel, "law", index, (), ()))
        end = len(kernel.vertices)
        current = act(kernel, "subst", current, path, local)
        spelling = comp(w, V)
        answer = form_spelling(kernel, tree(spelling), spelling)
        decoded, _ = decode(kernel, answer, observations)
        proof = act(kernel, "trans", current, act(kernel, "sym", decoded))
        certificate = slice_run(kernel, (answer,), (proof,), observations)
        sample = align_sample(presentation, request, raw, certificate)
        assert len(sample.kernel.vertices) == expected_size
        region = tuple(range(begin, end))
        samples.append(sample)
        cuts.append(open_cut(sample.kernel, region))
        regions.append(region)

    library = [cut.skill for cut in cuts]
    big = library[-1]
    children = []
    for callee, offset in ((0, 1), (2, 7)):
        region = regions[-1][offset:offset + 2]
        child = open_cut(samples[-1].kernel, region)
        context, ports = mapped_child(library[callee], child, cuts[-1], offset)
        children.append(child_reference(big, library[callee], callee, context, ports))
    library[-1] = replace(big, calls=tuple(children))
    runs = []
    for i, (sample, region, cut) in enumerate(zip(samples, regions, cuts)):
        before = tuple(Instruction((j,)) for j in range(region[0]))
        after = tuple(Instruction((j,)) for j in range(region[-1] + 1, len(sample.kernel.vertices)))
        runs.append(before + (Instruction(region, i, concrete_binding(library[i], cut)),) + after)
    return presentation, request, (I, S, P, T, D, M, V, H), comp, tensor, tuple(samples), Plan(
        tuple(library), tuple(runs))


def choose(node, path, target, key=None):
    matches = [(move, child) for move, child in node.children
               if move.path == path and at(child.equation, path) == target
               and (key is None or move.key == key)]
    assert matches
    return matches[0]


def port_key(skill, presentation, event, reverse=False):
    return "graph", graph_key(skill, presentation.theory, mark=Wire(event)), reverse


def raw_key(presentation, index, reverse=False):
    return "law", index, presentation.theory.laws[index].canonical()[0], 0, reverse


def endpoints(node):
    if node.endpoint_cost is not None:
        yield node.endpoint_cost
    for _, child in node.children:
        yield from endpoints(child)


def check_zx_paths(presentation, request, constants, comp, tensor, library):
    from mastery_dag.r01.reintegrated import Case
    from mastery_dag.r01.task_search import Prompt

    I, S, P, T, D, M, V, H = constants
    phase_raw = tree(tensor(comp(S, P), I)), tree(V)
    width_raw = tree(comp(M, D)), tree(V)
    summaries = []
    for raw in (phase_raw, width_raw):
        two = PeerSearch(presentation, request, raw, library, depth=2).run()
        four = PeerSearch(presentation, request, raw, library, depth=4).run()
        assert same_prefix(two.tree, four.tree, 2)
        assert two.prefix_counts == four.prefix_counts[:3]
        assert min(endpoints(two.tree)) == two.cost
        assert min(endpoints(four.tree)) == four.cost
        verify(presentation, request, raw, two.certificate)
        verify(presentation, request, raw, four.certificate)
        summaries.append((two.prefix_counts, four.prefix_counts, two.cost, four.cost))
        root = four.tree
        if raw == phase_raw:
            for i, gate in ((0, T), (1, S)):
                path = (1, 0, 0, 1)
                _, split = choose(root, path, comp(gate, gate), port_key(library[i], presentation, 1))
                _, returned = choose(split, path, P, port_key(library[i], presentation, 0))
                _, split_again = choose(returned, path, comp(gate, gate), port_key(library[i], presentation, 1))
                choose(split_again, path, P, port_key(library[i], presentation, 0))
            path = (1, 0, 0)
            _, grow = choose(root, path + (1,), comp(T, T), port_key(library[0], presentation, 1))
            _, associate = choose(grow, path, comp(comp(S, T), T), raw_key(presentation, 4, True))
            _, simplify = choose(associate, path + (0,), I, port_key(library[2], presentation, 1))
            choose(simplify, path, T, raw_key(presentation, 5))
            w_move, _ = choose(root, path, T, port_key(library[4], presentation, 11))
            assert len(w_move.actions) == 13 and w_move.raw_ticks == 16
        else:
            path = (1, 0)
            _, parallel = choose(root, path, H, port_key(library[3], presentation, 1))
            _, returned = choose(parallel, path, comp(M, D), port_key(library[3], presentation, 0))
            _, parallel_again = choose(returned, path, H, port_key(library[3], presentation, 1))
            choose(parallel_again, path, comp(M, D), port_key(library[3], presentation, 0))
            D, M = constants[4:6]
            wrong_middle = tensor(tensor(I, V), I)
            near = comp(tensor(D, D), comp(wrong_middle, tensor(M, M)))
            near_raw = tree(near), tree(V)
            near_kernel, _, near_proof = compose_prefix(presentation, request, near_raw, comp)
            _, edges = PeerSearch(presentation, request, near_raw, library, depth=1).successors(
                near_kernel, near_proof)
            assert not any(move.path == path and at(prefix.literal(proof), path) == comp(M, D)
                           for move, prefix, proof in edges)
        prompt = Prompt(presentation, request, raw)
        passing = Case(prompt, two.cost, mode="peer", depth=2).evaluate(library)
        capped = Case(prompt, two.cost - 1, mode="peer", depth=2).evaluate(library)
        assert passing.cost == two.cost and capped.cost is None and capped.stop == "tick_cap"
        assert same_prefix(passing.tree, capped.tree, 2)
        del four
    return tuple(summaries)


def guarded():
    sort = "r"
    x, y, z, g, b = (var(s, sort) for s in ("x", "y", "z", "g", "b"))

    def mul(a, b):
        return fun("mul", sort, a, b)

    def inv(a):
        return fun("inv", sort, a)

    def unit(a):
        return Atom("Unit", (a,))

    one = fun("1", sort)
    functions = {"1": ((), sort), "mul": ((sort, sort), sort), "inv": ((sort,), sort)}
    laws = (
        Law("left", (x,), (), (), (eq(mul(one, x), x),)),
        Law("assoc", (x, y, z), (), (), (eq(mul(mul(x, y), z), mul(x, mul(y, z))),)),
        Law("cancel", (x,), (unit(x),), (), (eq(mul(x, inv(x)), one),)),
    )
    request = Request((g, b), (("x", Format(sort)),), (("y", Format(sort)),),
                      (unit(g),), (eq(mul(g, y), x),))
    constructors = {label: Constructor(label, sort, args,
                    fun(label, sort, *(Term("child", i, sort) for i in range(len(args)))))
                    for label, (args, _) in functions.items()}
    presentation = Presentation(Theory((sort,), functions, {"Unit": (sort,)}, laws),
                                Representation({sort: PublicType(sort)}, constructors), (request,))
    g, b = (Term("name", i, sort) for i in range(2))
    X = mul(mul(g, inv(g)), b)
    raw = (tree(X),)
    kernel = start(presentation, request, raw)
    observations = []
    current, _ = decode(kernel, kernel.roots[0], observations)
    given = Wire(-1, 3)
    assert kernel.literal(given) == unit(g)
    original = kernel.fork()
    original_eq = current
    current = equality_step(kernel, current, 0, (1,), (X,), reverse=True)
    begin = len(kernel.vertices)
    current = equality_step(kernel, current, 2, (1, 0), (g,), reverse=True, imports=(given,))
    cut = open_cut(kernel, (begin, begin + 1))
    skill = cut.skill
    assert (skill.p, skill.g) == (1, 1)
    current = equality_step(kernel, current, 1, (1,), (g, inv(g), X))
    current = equality_step(kernel, current, 2, (1, 1, 1, 0), (g,), imports=(given,))
    current = equality_step(kernel, current, 0, (1, 1, 1), (b,))
    output = mul(inv(g), b)
    answer = form_spelling(kernel, tree(output), output)
    decoded, _ = decode(kernel, answer, observations)
    goal = act(kernel, "cong", mul(g, kernel.ptr(answer)), ((1, decoded),))
    final = act(kernel, "trans", goal, act(kernel, "sym", current))
    certificate = slice_run(kernel, (answer,), (final,), observations)
    verify(presentation, request, raw, certificate)
    assert len(certificate.vertices) == 55
    sample = align_sample(presentation, request, raw, certificate)
    region = begin, begin + 1
    cut = open_cut(sample.kernel, region)
    instructions = tuple(Instruction((j,)) for j in range(begin)) + (
        Instruction(region, 0, concrete_binding(skill, cut)),
    ) + tuple(Instruction((j,)) for j in range(begin + 2, len(sample.kernel.vertices)))
    price = reprice((sample,), Plan((skill,), (instructions,)), TICKS, weights=(10,))
    assert price.setup + price.replay == 8718
    return presentation, request, raw, original, original_eq, skill, (mul, inv, one, g, b, X, given)


def check_guarded():
    p, q, raw, prefix, current, skill, (mul, inv, one, g, b, X, given) = guarded()
    search = PeerSearch(p, q, raw, (skill,), depth=0)
    after = (
        ((1,), mul(one, X), None),
        ((1, 0), mul(g, inv(g)), port_key(skill, p, 1)),
        ((1,), mul(g, mul(inv(g), X)), None),
        ((1, 1, 1, 0), one, port_key(skill, p, 0)),
        ((1, 1, 1), b, None),
    )
    for path, target, key in after:
        scan, edges = search.successors(prefix, current)
        assert scan.retrievals == (((g,), 19), ((b,), 18))
        if key is not None:
            assert all(move.focus != (b,) for move, _, _ in edges if move.key == key)
        choice = next((entry for entry in edges if
                       entry[0].path == path and at(entry[1].literal(entry[2]), path) == target
                       and (key is None or entry[0].key == key)), None)
        assert choice is not None
        move, prefix, current = choice
        if key is not None:
            assert move.imports == (given,)
    assert prefix.literal(current).args[1] == mul(g, mul(inv(g), b))

    # On a checked working reflexivity, literal peer paths include both equation sides.
    other = prefix.fork()
    bad = mul(b, inv(b))
    reflexivity = act(other, "refl", bad)
    _, edges = search.successors(other, reflexivity)
    assert {move.path[0] for move, _, _ in edges} == {0, 1}
    assert not any(at(k.literal(w), move.path) == one and move.path in ((0,), (1,))
                   for move, k, w in edges)
    return 55, ((g.symbol, 19), (b.symbol, 18)), 8718


def check_residual_choices():
    x = var("x", "u")
    z = fun("z", "d")
    law = Law("erase", (x,), (), (), (eq(fun("f", "d", x), z),))
    functions = {"a": ((), "u"), "b": ((), "u"), "z": ((), "d"), "f": (("u",), "d")}
    request = Request((), (), (), (), ())
    representation = Representation({}, {})

    def explore(symbols):
        theory = Theory(("d", "u"), symbols, {}, (law,))
        presentation = Presentation(theory, representation, (request,))
        kernel = start(presentation, request, ())
        search = PeerSearch(presentation, request, (), depth=1)
        return search.explore(kernel, act(kernel, "refl", z))

    result = explore(functions)
    assert result.prefix_counts == (1, 4)
    assert dict(result.scan_events)["residual"] == 4
    assert {(m.path, m.terms[0].symbol) for m, _ in result.tree.children} == {
        ((0,), "a"), ((0,), "b"), ((1,), "a"), ((1,), "b"),
    }
    try:
        explore(functions | {"loop": (("u",), "u")})
    except InvalidAction as error:
        assert "infinitely many writable terms" in str(error)
    else:
        raise AssertionError("A depth cap cannot bound infinite residual choices")


def check_peer():
    from mastery_dag.r01.reintegrated import checked_plan

    p, q, constants, comp, tensor, samples, plan = zx_plan()
    price = reprice(samples, plan, TICKS, weights=(10,) * 5)
    assert price.definitions == (48, 48, 48, 48, 186)
    assert price.setup + price.replay == 46388
    dictionary = checked_plan(samples, plan, prices=TICKS)
    ids = {graph_key(skill, p.theory): i for i, skill in enumerate(dictionary.library)}
    canonical = tuple(ids[graph_key(skill, p.theory)] for skill in plan.library)
    F_T, _, C, _, W = canonical
    full = (1 << len(plan.library)) - 1
    background = (1 << F_T) | (1 << C)
    assert dictionary.preparation(full, W, background).cost == 186
    assert dictionary.reference(W) == 17
    assert tuple(dictionary.preparation(full, W, background ^ (1 << u)).cost - 186
                 for u in (F_T, C)) == (11, 11)
    for s in range(len(plan.library)):
        if s != W:
            assert dictionary.preparation(full, s, full ^ (1 << s)).cost == 48
    arcs = {(canonical[child], parent) for parent, skill in enumerate(dictionary.library)
            for child in skill.prerequisites}
    assert arcs == {(F_T, W), (C, W)}
    assert all(len(dictionary.library[child].steps) < len(dictionary.library[head].steps)
               for child, head in arcs)
    paths = check_zx_paths(p, q, constants, comp, tensor, plan.library)
    guard = check_guarded()
    check_residual_choices()
    print(f"R2a ZX: W 208 -> 197 -> 186; both cover marginals 11; peer trees {paths}")
    print(f"R2a guarded: 55-vertex fresh replay, Unit receipt in both directions; retrievals {guard[1]}")
    return paths, guard
