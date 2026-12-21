"""Finite V/U spelling joins. A chart recipe never publishes a fact."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from .model import Tree


@dataclass(frozen=True, slots=True)
class Recipe:
    tree: Tree
    size: int
    join: tuple

    def key(self):
        return self.size, self.tree, self.join


def profile(tree, radius):
    return Tree(tree.kind, tree.label if tree.kind == "node" else "",
                tuple(profile(t, radius - 1) for t in tree.children) if radius else ())


def chart(graph, representation, fmt, names, debit, checkpoint):
    radius = max((test.radius() for test in fmt.forbidden), default=0)
    rows = {}
    constructors = sorted(representation.constructors.values(), key=lambda c: c.label)

    def offer(new, type_, argument, result, item):
        key = type_, argument, result, profile(item.tree, radius)
        old = new.get(key, rows.get(key))
        if old is None or item.key() < old.key():
            new[key] = item

    def body_matches(expr, hole, children, available):
        if expr.kind == "hole":
            yield hole, children
        elif expr.kind == "child":
            idx = expr.symbol
            if expr.args:
                arg_matches = body_matches(expr.args[0], hole, children, available)
            else:
                arg_matches = ((None, children),)
            for argument, slots in arg_matches:
                for result, item in available[idx].get(argument, ()):
                    yield result, {**slots, idx: item}
        else:
            def arguments(index, keys, slots):
                if index == len(expr.args):
                    bucket = graph.apps.get((expr.kind, expr.symbol, expr.sort, keys))
                    if bucket:
                        yield graph.root(next(iter(bucket))), slots
                    return
                for key, next_slots in body_matches(expr.args[index], hole, slots, available):
                    yield from arguments(index + 1, keys + (key,), next_slots)

            yield from arguments(0, (), children)

    while True:
        checkpoint()
        new = {}
        available = defaultdict(lambda: defaultdict(list))
        for (type_, argument, result, _), item in rows.items():
            if fmt.permits(item.tree, False):
                available[type_][argument].append((result, item))
        for name in names:
            offer(new, name.sort, None, graph.class_of(name),
                  Recipe(Tree("name", name.symbol), 1, ()))
        for ctor in constructors:
            view = tuple(available[t] for t in ctor.children)
            if any(not v for v in view):
                continue
            type_ = representation.types[ctor.result]
            args = graph.classes(type_.hole) if type_.hole else (None,)
            for arg in args:
                for result, slots in body_matches(ctor.body, arg, {}, view):
                    items = tuple(slots[i] for i in range(len(view)))
                    tree = Tree("node", ctor.label, tuple(r.tree for r in items))
                    recipe = Recipe(tree, 1 + sum(r.size for r in items),
                                    (result, *tuple(r.join for r in items)))
                    offer(new, ctor.result, arg, result, recipe)
        if not new:
            break
        for key in sorted(new):
            debit("chart", 1, key)
            rows[key] = new[key]
    valid = [(c, recipe) for (type_, arg, c, _), recipe in rows.items()
             if type_ == fmt.type and arg is None and fmt.permits(recipe.tree, True)]
    return valid


def answer(graph, representation, request, names, name_env, debit, checkpoint):
    per_format = {}
    for _, fmt in request.outputs:
        if fmt not in per_format:
            per_format[fmt] = chart(graph, representation, fmt, names, debit, checkpoint)
    matches = []
    for choices in product(*(per_format[fmt] for _, fmt in request.outputs)):
        env = {**name_env, **{key: c for (key, _), (c, _) in zip(request.outputs, choices)}}
        if next(graph.join(request.goals, env), None) is not None:
            recipes = tuple(r for _, r in choices)
            key = (sum(r.size for r in recipes), tuple(r.key() for r in recipes),
                   tuple(sorted(env.items())))
            matches.append((key, recipes))
    if matches:
        return min(matches, key=lambda p: p[0])[1]
    return None
