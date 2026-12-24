"""Bottom-up observational equivalence and conditional synthesis."""

from collections import defaultdict
from functools import lru_cache, reduce
from itertools import islice, product
from operator import or_

from .scan import Code, CodeRef, L, MAX_TABLE_AXIS, Module, N, O, r
from . import words


def show(e):
    (o, *a) = e
    if o == 'x':
        return repr(a[0])
    if o == 's':
        return f'{a[0]} {a[2]} {a[1]}'
    if o == 'l':
        return '[' + repr(a[0]) + ']'
    if o == 'c':
        return a[0] + '(' + ','.join(map(show, a[1])) + ')' + ('' if a[2] is None else '.' + str(a[2]))
    if o == 'i':
        return '(' + show(a[0]) + '=' + show(a[1]) + '?' + show(a[2]) + ':' + show(a[3]) + ')'
    if o == 'm':
        return f'relabel({show(a[0])}, {a[1]})'
    if o == '~':
        return show(a[0]) + '~' + show(a[1])
    return str(a[0]) + '{' + ','.join((str(k) + '=' + show(x) for (k, x) in a[1])) + '}'


def _children(expr):
    if expr[0] == 'c':
        return expr[2]
    if expr[0] == 'g':
        return tuple(value for _, value in expr[2])
    if expr[0] == 'm':
        return expr[1:2]
    return expr[1:] if expr[0] in ('i', '~') else ()


def evaluator(expression, paths, library):
    """Build a proposal evaluator for the exact callees used by a fitted body."""
    indices = {path: index for index, path in enumerate(paths)}
    calls = {}

    def collect(expr):
        if expr[0] == 'c':
            calls[expr[1]] = library[expr[1]]
        for child in _children(expr):
            collect(child)

    collect(expression)

    def evaluate(args):
        def value(expr):
            op, *params = expr
            if op == 'x':
                return args[indices[params[0]]]
            if op == 's':
                word = words.split(args[indices[params[0]]], *params[1:])
                if not word:
                    raise LookupError
                return word
            if op == 'l':
                return params[0]
            if op == '~':
                return value(params[0]) + value(params[1])
            if op == 'i':
                return value(params[2] if value(params[0]) == value(params[1]) else params[3])
            if op == 'm':
                word = value(params[0])
                if len(word) != 1:
                    raise LookupError
                return (dict(params[1])[word[0]],)
            name, operands, port = params
            child = calls[name]
            result = child.evaluate(tuple(map(value, operands)))
            if not result:
                raise LookupError
            return result[child.ports.index(port)]

        try:
            if expression[0] == 'g':
                return tuple(value(term) for _, term in expression[2])
            return (value(expression),)
        except LookupError:
            return None

    return evaluate


def compileexpr(expr, lib):
    c = Code()
    E = c.emit
    deps = set()

    def collect(e):
        if e[0] == 'c':
            deps.add(e[1])
        for child in _children(e):
            collect(child)
    collect(expr)
    used = set().union(*(lib[h][3] for h in deps))
    free = [i for i in range(14, 5, -1) if i not in used]
    if len(free) < 2:
        return
    (pc, F) = free[:2]
    if deps:
        E(O.COPY, r[pc], r[15])
    E(O.ALLOC, r[F], L(0))
    loc = {}

    def save(key):
        j = len(loc)
        if j >= 14:
            raise OverflowError
        if j == 6:
            E(O.ALLOC, r[3], L(0))
            E(O.LINK, r[F], 7, r[3])
        if j >= 6:
            c.path(3, F, (7,))
        E(O.LINK, r[F if j < 6 else 3], j if j < 6 else j - 6, r[0])
        loc[key] = j

    def load(key):
        j = loc[key]
        c.path(0, F, (j,) if j < 6 else (7, j - 6))

    def copy_word():
        c.path(2, F, (6,))
        c.reverse(0, 2, 3)
        c.reverse(2, 0, 3, False)

    def inputs(e):
        if e[0] in ('x', 's') and e not in loc:
            E(O.COPY, r[5], r[0])
            if e[0] == 's':
                words.emit_split(c, *e[1:])
            else:
                c.path(0, 5, e[1])
                copy_word()
            save(e)
            E(O.COPY, r[0], r[5])
        for child in _children(e):
            inputs(child)

    def store(e):
        if e not in loc:
            gen(e)
            save(e)

    def gen(e):
        (op, *a) = e
        if op in ('x', 's'):
            load(e)
        if op == 'l':
            for (j, b) in enumerate(reversed(a[0])):
                if j:
                    E(O.COPY, r[1], r[0])
                E(O.ALLOC, r[0], L(b))
                if j:
                    E(O.LINK, r[0], N, r[1])
        if op == '~':
            store(a[1])
            gen(a[0])
            if a[0][0] != 'l':
                copy_word()
            E(O.COPY, r[4], r[0])
            E(O.COPY, r[1], r[0])
            j = len(c.c)
            c.path(2, 1, (N,))
            z = E(O.EQ, r[2], L(None), 0)
            E(O.COPY, r[1], r[2])
            E(O.JUMP, j)
            c.patch(z)
            load(a[1])
            E(O.LINK, r[1], N, r[0])
            E(O.COPY, r[0], r[4])
        if op == 'c':
            (h, args, k) = a
            key = e[:3]
            if key in loc:
                load(key)
            else:
                for u in args:
                    store(u)
                E(O.ALLOC, r[1], L(lib[h][0]))
                for j, term in enumerate(args):
                    load(term)
                    if term in args[:j]:
                        # Reuse the computed value, with distinct occurrences
                        # in the borrowed envelope for repeated word arguments.
                        copy_word()
                    E(O.LINK, r[1], j, r[0])
                E(O.COPY, r[0], r[1])
                E(O.CALL, r[15], CodeRef(h))
                if k is not None:
                    save(key)
            if k is not None:
                c.path(0, 0, (k,))
        if op == 'm':
            gen(a[0])
            table = c.tab({(source,): (target, 0) for source, target in a[1]})
            E(O.READ, r[1], r[0])
            E(O.PROBE, table, r[1], L(0), r[1], r[2])
            E(O.ALLOC, r[0], r[1])
        if op == 'g':
            for (k, u) in a[1]:
                store(u)
            E(O.ALLOC, r[1], L(a[0]))
            linked = set()
            for (k, u) in a[1]:
                load(u)
                if u in linked:
                    copy_word()
                E(O.LINK, r[1], k, r[0])
                linked.add(u)
            E(O.COPY, r[0], r[1])
        if op == 'i':
            (x, y, u, v) = a
            store(x)
            store(y)
            load(x)
            E(O.COPY, r[4], r[0])
            load(y)
            j = len(c.c)
            mismatch = [E(O.EQ, r[4], L(None), 0), E(O.EQ, r[0], L(None), 0)]
            E(O.READ, r[1], r[4])
            E(O.READ, r[2], r[0])
            diff = E(O.NE, r[1], r[2], 0)
            c.path(4, 4, (N,))
            c.path(0, 0, (N,))
            E(O.JUMP, j)
            c.patch(*mismatch)
            diff2 = E(O.NE, r[4], r[0], 0)
            old = loc.copy()
            gen(u)
            end = E(O.JUMP, 0)
            loc.clear()
            loc.update(old)
            c.patch(diff, diff2)
            gen(v)
            c.patch(end)
            loc.clear()
            loc.update(old)
    try:
        inputs(expr)
        gen(expr)
    except OverflowError:
        return
    if deps:
        E(O.COPY, r[15], r[pc])
    E(O.RETURN, r[15])
    return (show(expr), Module('target', c.c, c.t), deps)


def expressions(xs, goals, shape, lib, rd, alpha, scans):
    n = len(next(iter(goals.values())))
    Y = list(goals.values())
    sol = [[] for y in Y]
    leaves = {}
    tests = []
    decisions = {}
    for name, (_, _, decision, _, ends) in scans.items():
        if name not in lib or not decision:
            continue
        codes = {word for word in ends if word is not None}
        symbols = {word[0] for word in codes if len(word) == 1}
        if 1 < len(symbols) == len(codes) and max(symbols) - min(symbols) < MAX_TABLE_AXIS:
            decisions[name] = codes

    def note(e, v):
        for (a, y) in zip(sol, Y):
            if y == v:
                a.append(e)
    base = list(xs)
    letters = [(a,) for a in alpha]
    C = letters.copy()
    if base:
        first = min(range(n), key=lambda i: tuple(((len(xs[e][i]), xs[e][i]) for e in base)))
        C.extend((y[first] for y in Y))
    if len(base) == 1:
        v = xs[base[0]]
        ids = sorted(range(n), key=lambda i: (len(v[i]), v[i]))
        for y in Y:
            for i in ids[:2]:
                C.append(y[i])
            if len(set(y)) <= 4:
                for (i, j) in zip(ids, ids[1:]):
                    if y[i] != y[j]:
                        C.extend((v[i], v[j]))
    const = {('l', w): (w,) * n for w in dict.fromkeys(C)}
    leaves.update(xs)
    leaves.update(const)
    for (e, v) in leaves.items():
        note(e, v)
    if rd == 0:
        for e in base:
            for a in letters:
                for k in range(1, 4):
                    for left in (0, 1):
                        w = a * k
                        t = ('l', w)
                        ex = ('~', t, e) if left else ('~', e, t)
                        val = tuple((w + u if left else u + w for u in xs[e]))
                        if any((sum((x == z for (x, z) in zip(y, val))) >= n // 4 for y in Y)):
                            leaves[ex] = val
                            note(ex, val)
            for u in const:
                tests.append((e, u, xs[e], const[u]))
    else:
        idx = tuple(dict.fromkeys([0, n - 1] + [(j * 71 + 17) % n for j in range(12)]))
        possible = tuple(set(row) for row in zip(*leaves.values()))
        can_split = any(all(answer in options for answer, options in zip(y, possible)) for y in Y)

        def sample(v):
            return tuple((v[i] for i in idx))
        V = {e: sample(v) for (e, v) in leaves.items()}
        Y0 = list(map(sample, Y))
        readouts = [(target, sampled, options) for target, sampled, options in zip(Y, Y0, sol)
                    if all(len(word) == 1 for word in target) and len(set(target)) > 1]
        available = base.copy()

        @lru_cache(128)
        def full(e):
            if e in leaves:
                return leaves[e]
            (_, h, args, p) = e
            results = (lib[h][2](row) if all(row) else None
                       for row in zip(*(full(term) for term in args)))
            index = lib[h].ports.index(p)
            return tuple(result[index] if result else None for result in results)
        seen = set(V.values())
        depth = {e: 0 for e in V}
        for d in range(1, rd + 1):
            new = []
            for (h, (tag, arity, fn, used, ports)) in lib.items():
                start = len(new)
                opt = available + (list(const) if d == 1 else [])
                for args in product(opt, repeat=arity):
                    if max((depth[e] for e in args)) != d - 1 or all((e[0] == 'l' for e in args)):
                        continue
                    if d == 3 and sum(depth[e] for e in args) > 3:
                        continue
                    literals = any((e[0] == 'l' for e in args))
                    vs = []
                    want = Y0
                    if d == 1:
                        keep = True
                    else:
                        keep = d < rd and len(new) - start < 48
                    for (j, a) in enumerate(zip(*(V[e] for e in args))):
                        z = fn(a)
                        if not z:
                            break
                        vs.append(z)
                        if not keep and all((y[j] not in z for y in want)):
                            break
                    if len(vs) != len(idx):
                        continue
                    for (l, p) in enumerate(ports):
                        v = tuple((z[l] for z in vs))
                        e = ('c', h, args, p)
                        if v in Y0 and v not in [V[a] for a in args]:
                            note(e, full(e))
                        if d == 1 and h in decisions:
                            for target, sampled, options in readouts:
                                if len(set(zip(v, sampled))) != len(set(v)) or len(set(v)) != len(set(sampled)):
                                    continue
                                column = full(e)
                                pairs = set(zip(column, target))
                                if set(column) == decisions[h] and len(pairs) == len(decisions[h]) == len(set(target)):
                                    options.append(('m', e, tuple(sorted((a[0], b[0]) for a, b in pairs))))
                        if can_split and d == 1 and (len(set(v)) <= 4 or not literals):
                            col = full(e)
                            if None not in col:
                                constants = [('l', w) for w in sorted(set(col)) if len(w) == 1]
                                for u in constants:
                                    leaves.setdefault(u, (u[1],) * n)
                                for u in (*constants, *(arg for arg in args if arg in xs)):
                                    matched = sum(x == y for x, y in zip(col, leaves[u]))
                                    if 2 <= matched <= n - 2:
                                        tests.append((e, u, col, leaves[u]))
                        if (d == 2 and rd == 3 and len(ports) > 1 and not literals
                                and v not in seen and any(tuple(z[i] for z in vs) in Y0
                                                          for i in range(len(ports)))):
                            seen.add(v)
                            V[e] = v
                            depth[e] = d
                            new.insert(0, e)
                        if not literals and v not in seen and keep and max(map(len, v)) <= 6:
                            seen.add(v)
                            V[e] = v
                            depth[e] = d
                            new.append(e)
            available += new[:384]
        full.cache_clear()
    if tests:

        def mask(a, b):
            return int.from_bytes(bytes((x == y for (x, y) in zip(a, b))), 'little')
        allm = int.from_bytes(bytes([1]) * n, 'little')
        for (out, y) in zip(sol, Y):
            M = {mask(v, y): e for (e, v) in reversed(list(leaves.items()))}
            if not M or not allm == reduce(or_, M):
                continue

            def leaf(m):
                return next((e for (k, e) in M.items() if k & m == m), None)
            groups = defaultdict(list)
            for (e, u, a, b) in tests:
                k = mask(a, b)
                if k and k != allm:
                    groups[e].append((k, u))
            for (e, G) in groups.items():

                def split(m, d):
                    u = leaf(m)
                    if u:
                        return u
                    if not d:
                        return
                    for (k, t) in G:
                        if min((k & m).bit_count(), (m & ~k).bit_count()) < 2:
                            continue
                        a = split(m & k, d - 1)
                        if a:
                            b = split(m & ~k, d - 1)
                            if b:
                                return ('i', e, t, a, b)
                z = split(allm, 1) or split(allm, 2)
                if z:
                    out.append(z)
    for (j, a) in enumerate(sol):
        direct = [v for v in a if v[0] == 'x']
        if direct:
            sol[j] = direct[:1]
    for x in product(*sol):
        yield (('g', shape[0], tuple(zip(shape[1], x))) if shape else x[0])


def wider_expressions(sources, goals, shape, library, scans):
    """Search full fitting columns for call compositions and equality conditionals."""
    outputs = tuple(goals.values())
    size = len(outputs[0])
    raw = tuple(sources)
    alphabet = sorted({symbol for column in (*sources.values(), *outputs)
                       for word in column for symbol in word})
    literals = {('l', (symbol,)): ((symbol,),) * size for symbol in alphabet}
    columns = sources | literals
    seen = set(columns.values())
    solutions = [[] for _ in outputs]
    limit = len(columns) + min(768, max(96, 131072 // size))

    def direct(expr, column):
        for result, target in zip(solutions, outputs):
            if column == target and len(result) < 12:
                result.append(expr)

    for item in columns.items():
        direct(*item)

    def invoke(name, args, *, keep=True):
        entry = library[name]
        operands = tuple(columns[arg] for arg in args)
        keep = keep and len(columns) < limit
        if not keep:
            for index in (0, size // 2, size - 1):
                row = tuple(column[index] for column in operands)
                result = entry.evaluate(row) if all(row) else None
                if not result or all(output[index] not in result for output in outputs):
                    return ()
        values = tuple(entry.evaluate(row) if all(row) else None for row in zip(*operands))
        added = []
        for index, port in enumerate(entry.ports):
            column = tuple(value[index] if value else None for value in values)
            if column in operands:
                continue
            expr = ('c', name, args, port)
            direct(expr, column)
            if keep and column not in seen and len(columns) < limit:
                if sum(value is not None for value in column) >= 2:
                    columns[expr] = column
                    seen.add(column)
                    added.append(expr)
        return added

    unary = [name for name, entry in library.items() if entry.arity == 1]
    binary = [name for name, entry in library.items() if entry.arity == 2]
    outer = binary if size <= 128 else [name for name in binary if name in scans]
    for name, entry in library.items():
        if len(raw) ** entry.arity > 128:
            continue
        for args in product(raw, repeat=entry.arity):
            invoke(name, args)
    for name in outer:
        for field, literal in product(raw, literals):
            invoke(name, (field, literal))
            invoke(name, (literal, field))

    level = tuple(expr for expr in columns if expr[0] == 'c')
    parallel = defaultdict(list)
    transforms = defaultdict(list)
    for expr in level:
        if len(expr[2]) == 1:
            transforms[expr[1]].append(expr)
    for family in transforms.values():
        for first, second in product(family, repeat=2):
            if first == second:
                continue
            for name in outer:
                for expr in invoke(name, (first, second)):
                    parallel[name, first[2], second[2], expr[-1]].append(expr)

    for inner in level:
        args = inner[2]
        if len(set(args)) != len(args) or None in columns[inner] or len(set(columns[inner])) <= 2:
            continue
        for name in unary:
            invoke(name, (inner,))
        for field in raw:
            if field in args:
                continue
            for name in outer:
                for pair in ((inner, field), (field, inner)):
                    for parent in invoke(name, pair):
                        if size > 128 or None in columns[parent]:
                            continue
                        for child in pair:
                            for final in binary:
                                for terms in ((parent, child), (child, parent)):
                                    invoke(final, terms, keep=False)

    if size >= 4 and any(not options for options in solutions):
        _conditionals(columns, raw, level, parallel, outputs, solutions)
    for combo in islice(product(*solutions), 192):
        yield ('g', shape[0], tuple(zip(shape[1], combo))) if shape else combo[0]


def _conditionals(columns, raw, level, parallel, outputs, solutions):
    size = len(outputs[0])
    full = (1 << size) - 1

    def mask(left, right):
        return int.from_bytes(bytes(
            sum((a == b) << bit for bit, (a, b) in enumerate(zip(left[i:i + 8], right[i:i + 8])))
            for i in range(0, size, 8)), 'little')

    groups = defaultdict(dict)
    for test in (*raw, *level):
        column = columns[test]
        if None in column:
            continue
        constants = (('l', word) for word in sorted(set(column)) if len(word) == 1)
        for rhs in (*raw, *constants):
            other = columns.get(rhs)
            partition = mask(column, other if other is not None else (rhs[1],) * size)
            if min(partition.bit_count(), (full ^ partition).bit_count()) >= 2:
                groups[test].setdefault(partition, rhs)

    for target, options in zip(outputs, solutions):
        if options:
            continue
        covers = {}
        for expr, column in columns.items():
            matched = mask(column, target)
            if matched.bit_count() >= 2:
                covers.setdefault(matched, expr)
        if reduce(or_, covers, 0) != full:
            continue

        # Keep computed arms with the same call structure when they explain both branches.
        for test in raw:
            for partition, rhs in groups[test].items():
                for family in parallel.values():
                    if len(family) < 2:
                        continue
                    positive = next((expr for expr in family
                                     if mask(columns[expr], target) & partition == partition), None)
                    negative = next((expr for expr in family
                                     if mask(columns[expr], target) | partition == full), None)
                    if positive and negative:
                        options.append(('i', test, rhs, positive, negative))

        def fit(predicates, depth):
            @lru_cache(4096)
            def visit(rows, remaining):
                for cover, expr in covers.items():
                    if rows & cover == rows:
                        return expr
                if remaining:
                    for partition, (test, rhs) in predicates.items():
                        yes, no = rows & partition, rows & ~partition
                        if min(yes.bit_count(), no.bit_count()) < 2:
                            continue
                        first = visit(yes, remaining - 1)
                        if first is not None and (second := visit(no, remaining - 1)) is not None:
                            return 'i', test, rhs, first, second

            result = visit(full, depth)
            visit.cache_clear()
            return result

        for test, predicates in groups.items():
            tree = fit({partition: (test, rhs) for partition, rhs in predicates.items()}, 2)
            if tree:
                options.append(tree)
