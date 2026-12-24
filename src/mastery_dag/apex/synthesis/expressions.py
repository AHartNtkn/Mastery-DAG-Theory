"""Bottom-up observational equivalence and conditional synthesis."""

from collections import defaultdict
from functools import lru_cache, reduce
from itertools import product
from operator import or_

from .scan import Code, CodeRef, L, Module, N, O, r


def show(e):
    (o, *a) = e
    if o == 'x':
        return repr(a[0])
    if o == 'l':
        return '[' + repr(a[0]) + ']'
    if o == 'c':
        return a[0] + '(' + ','.join(map(show, a[1])) + ')' + ('' if a[2] is None else '.' + str(a[2]))
    if o == 'i':
        return '(' + show(a[0]) + '=' + show(a[1]) + '?' + show(a[2]) + ':' + show(a[3]) + ')'
    if o == '~':
        return show(a[0]) + '~' + show(a[1])
    return str(a[0]) + '{' + ','.join((str(k) + '=' + show(x) for (k, x) in a[1])) + '}'


def compileexpr(expr, lib):
    c = Code()
    E = c.emit
    deps = set()

    def collect(e):
        if e[0] == 'c':
            deps.add(e[1])
            for a in e[2]:
                collect(a)
        if e[0] == 'g':
            for (k, a) in e[2]:
                collect(a)
        if e[0] in ('i', '~'):
            for a in e[1:]:
                collect(a)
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
        if j >= 15:
            raise OverflowError
        if j == 7:
            E(O.ALLOC, r[3], L(0))
            E(O.LINK, r[F], 7, r[3])
        if j >= 7:
            c.path(3, F, (7,))
        E(O.LINK, r[F if j < 7 else 3], j if j < 7 else j - 7, r[0])
        loc[key] = j

    def load(key):
        j = loc[key]
        c.path(0, F, (j,) if j < 7 else (7, j - 7))

    def inputs(e):
        if e[0] == 'x' and e not in loc:
            E(O.COPY, r[5], r[0])
            c.path(1, 5, e[1])
            c.path(2, 5, (N,))
            c.reverse(1, 2, 3)
            c.reverse(2, 1, 3, False)
            E(O.COPY, r[0], r[1])
            save(e)
            E(O.COPY, r[0], r[5])
        if e[0] in ('~', 'i'):
            for a in e[1:]:
                inputs(a)
        if e[0] == 'c':
            for a in e[2]:
                inputs(a)
        if e[0] == 'g':
            for (k, a) in e[2]:
                inputs(a)

    def gen(e):
        (op, *a) = e
        if op == 'x':
            load(e)
        if op == 'l':
            for (j, b) in enumerate(reversed(a[0])):
                if j:
                    E(O.COPY, r[1], r[0])
                E(O.ALLOC, r[0], L(b))
                if j:
                    E(O.LINK, r[0], N, r[1])
        if op == '~':
            gen(a[1])
            E(O.COPY, r[4], r[0])
            gen(a[0])
            E(O.COPY, r[1], r[0])
            j = len(c.c)
            c.path(2, 1, (N,))
            z = E(O.EQ, r[2], L(None), 0)
            E(O.COPY, r[1], r[2])
            E(O.JUMP, j)
            c.patch(z)
            E(O.LINK, r[1], N, r[4])
        if op == 'c':
            (h, args, k) = a
            key = e[:3]
            if key in loc:
                load(key)
            else:
                for u in args:
                    if u not in loc:
                        gen(u)
                        save(u)
                E(O.ALLOC, r[1], L(lib[h][0]))
                for j, term in enumerate(args):
                    load(term)
                    if term in args[:j]:
                        # Reuse the computed value, with distinct occurrences
                        # in the borrowed envelope for repeated word arguments.
                        c.path(2, 1, (N,))
                        c.reverse(0, 2, 3)
                        c.reverse(2, 0, 3, False)
                    E(O.LINK, r[1], j, r[0])
                E(O.COPY, r[0], r[1])
                E(O.CALL, r[15], CodeRef(h))
                if k is not None:
                    save(key)
            if k is not None:
                c.path(0, 0, (k,))
        if op == 'g':
            for (k, u) in a[1]:
                if u not in loc:
                    gen(u)
                    save(u)
            E(O.ALLOC, r[1], L(a[0]))
            for (k, u) in a[1]:
                load(u)
                E(O.LINK, r[1], k, r[0])
            E(O.COPY, r[0], r[1])
        if op == 'i':
            (x, y, u, v) = a
            gen(x)
            E(O.COPY, r[4], r[0])
            gen(y)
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


def expressions(xs, goals, shape, lib, rd, alpha, basic):
    n = len(next(iter(goals.values())))
    Y = list(goals.values())
    sol = [[] for y in Y]
    leaves = {}
    tests = []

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

        def sample(v):
            return tuple((v[i] for i in idx))
        V = {e: sample(v) for (e, v) in leaves.items()}
        Y0 = list(map(sample, Y))
        available = base.copy()

        @lru_cache(None)
        def full(e):
            if e in leaves:
                return leaves[e]
            (_, h, args, p) = e
            results = (lib[h][2](row) if all(row) else None
                       for row in zip(*(full(term) for term in args)))
            return tuple(result[p or 0] if result else None for result in results)
        seen = set(V.values())
        depth = {e: 0 for e in V}
        for d in range(1, rd + 1):
            new = []
            total = 0
            for (h, (tag, arity, fn, used, ports)) in lib.items():
                start = len(new)
                opt = available + (list(const) if d == 1 else [])
                for args in product(opt, repeat=arity):
                    if max((depth[e] for e in args)) != d - 1 or all((e[0] == 'l' for e in args)):
                        continue
                    if d == 3 and (sum((depth[e] for e in args)) > 3 or h not in basic):
                        continue
                    if (d == 2 and rd == 3 and all(depth[e] for e in args)
                            and not any(a[0] == 'c' and a[1] not in basic for a in args)):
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
                        if d == 1 and any((len(set(y)) <= 3 for y in Y)):
                            if len(set(v)) <= 4 or not literals:
                                col = full(e)
                                if None not in col:
                                    for w in sorted(set(col)):
                                        if len(w) == 1:
                                            leaves.setdefault(('l', w), (w,) * n)
                                    for u in [('l', w) for w in sorted(set(col)) if len(w) == 1] + base:
                                        if u in args or u[0] == 'l':
                                            if any((x == y for (x, y) in zip(col, leaves[u]))):
                                                tests.append((e, u, col, leaves[u]))
                        if (d == 2 and rd == 3 and len(ports) > 1 and not literals
                                and v not in seen and any(tuple(z[i] for z in vs) in Y0
                                                          for i in range(len(ports)))):
                            seen.add(v)
                            V[e] = v
                            depth[e] = d
                            new.insert(0, e)
                        if (not literals and v not in seen and keep
                                and (d == 1 or len(ports) > 1 or h in basic) and max(map(len, v)) <= 6):
                            seen.add(v)
                            V[e] = v
                            depth[e] = d
                            new.append(e)
            available += new[:384]
    if (not rd or any((len(set(y)) <= 3 for y in Y))) and tests:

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
                        if not k & m or not m & ~k:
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
