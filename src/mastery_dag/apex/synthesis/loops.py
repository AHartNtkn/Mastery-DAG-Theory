"""Action graph folds, coupled walks, and iterative reductions."""

from .scan import Code, CodeRef, L, Module, N, O, r, scan


def wordnorm(w, b):
    while len(w) > 1 and w[0] == b:
        w = w[1:]
    return w


def fold(X, Y, scans):
    for driver in (0, 1):
        D = {}
        A = set()
        for (x, y) in zip(X, Y):
            w = x[driver]
            A.update(w)
            if len(w) == 1:
                D.setdefault(w[0], {})[x[1 - driver]] = y
        if set(D) != A:
            continue
        common = sorted(set.intersection(*(set(v) for v in D.values())))
        if len(common) < 3:
            continue
        V = {tuple((D[a][x] for x in common)): a for a in sorted(A)}
        if len(V) != len(A):
            continue
        for (v, seed) in V.items():
            if len(set(v)) != 1 or len(v[0]) != 1:
                continue
            for (h, t) in scans.items():
                if t[2] or t[0] != -1:
                    continue
                for rev in (False, True):

                    def act(s, x):
                        return scan(t, (x, s) if rev else (s, x))
                    p = {}
                    s = v
                    while len(p) < len(A) - 1:
                        nxt = tuple((act(a, x) for (a, x) in zip(s, common)))
                        if nxt not in V or V[nxt] == seed or V[nxt] in p:
                            break
                        p[V[nxt]] = V[s]
                        s = nxt
                    if len(p) != len(A) - 1:
                        continue
                    for insertion in [()] + [(a,) for a in sorted(A)]:
                        spec = (driver, h, rev, seed, v[0], p, insertion)
                        fn = foldfn(spec, t)
                        if all((fn(x) == (y,) for (x, y) in zip(X, Y))):
                            yield (spec, fn)


def foldfn(spec, t):
    (driver, h, rev, seed, v, p, ins) = spec

    def f(x):
        s = v
        for a in x[driver]:
            s = wordnorm(s + ins, t[1])
            while a != seed:
                if a not in p:
                    return
                s = scan(t, (x[1 - driver], s) if rev else (s, x[1 - driver]))
                if not s:
                    return
                a = p[a]
        return (s,)
    return f


def foldcode(spec, tag, b, writes):
    free = [index for index in range(7, 15) if index not in writes]
    if len(free) < 4:
        return
    cue, cursor, other_word, resume = free[:4]
    (d, h, rev, seed, v, p, ins) = spec
    c = Code()
    E = c.emit
    E(O.COPY, r[resume], r[15])
    E(O.ALLOC, r[other_word], L(seed))
    c.path(1, 0, (1 - d,))
    c.path(2, 0, (N,))
    c.reverse(1, 2, 3)
    c.reverse(2, 1, 3, False)
    E(O.LINK, r[other_word], 0, r[1])
    c.path(cursor, 0, (d,))
    E(O.ALLOC, r[0], L(v[0]))
    loop = len(c.c)
    if ins:
        E(O.READ, r[1], r[0])
        skip = E(O.EQ, r[1], L(b), 0)
        E(O.COPY, r[2], r[0])
        j = len(c.c)
        c.path(1, 2, (N,))
        z = E(O.EQ, r[1], L(None), 0)
        E(O.COPY, r[2], r[1])
        E(O.JUMP, j)
        c.patch(z)
        E(O.ALLOC, r[1], L(ins[0]))
        E(O.LINK, r[2], N, r[1])
        c.patch(skip)
    E(O.READ, r[cue], r[cursor])
    c.path(cursor, cursor, (N,))
    j = len(c.c)
    z = E(O.EQ, r[cue], L(seed), 0)
    E(O.PROBE, c.tab({(a,): (u, 0) for (a, u) in p.items()}), r[cue], L(0), r[cue], r[1])
    c.path(1, other_word, (0,))
    E(O.ALLOC, r[2], L(tag))
    E(O.LINK, r[2], int(rev), r[0])
    E(O.LINK, r[2], 1 - int(rev), r[1])
    E(O.COPY, r[0], r[2])
    E(O.CALL, r[15], CodeRef(h))
    E(O.JUMP, j)
    c.patch(z)
    E(O.NE, r[cursor], L(None), loop)
    E(O.COPY, r[15], r[resume])
    E(O.RETURN, r[15])
    return Module('target', c.c, c.t)


def reduce_search(X, Y, scans, ops, alpha):
    for action, (fn, index) in ops.items():
        name, _ = action
        for i in (0, 1):
            for rotate in (False, True):

                def step(x, fn=fn, index=index, i=i, rot=rotate):
                    z = fn((x[i], x[1 - i]))
                    if not z:
                        return
                    a = [*x]
                    a[i] = z[index]
                    return tuple(a[::-1] if rot else a)
                guards = []
                for (k, t) in scans.items():
                    if t[2]:
                        for y in sorted(set(t[4]) - {None}):
                            guards.append(((k, i, y), lambda x, t=t, y=y, i=i: scan(t, (x[i], x[1 - i])) == y))
                for j in (0, 1):
                    for a in alpha:
                        guards.append(((None, j, (a,)), lambda x, j=j, a=a: x[j] == (a,)))
                for (guard, stop) in reversed(guards):
                    if name in scans and not any(stop(x) for x in X) or all(stop(x) for x in X):
                        continue

                    def trace(x, step=step, stop=stop):
                        seen = set()
                        while not stop(x):
                            if x in seen or len(seen) >= 256:
                                return
                            seen.add(x)
                            x = step(x)
                            if not x or any((len(w) > 8 for w in x)):
                                return
                        return (x, len(seen))
                    tr = []
                    possible = [{0, 1, 2} for _ in Y[0]]
                    obs = [{} for _ in Y[0]]
                    for (x, y) in zip(X, Y):
                        z = trace(x)
                        if not z:
                            break
                        (u, n) = z
                        tr.append(z)
                        for (l, v) in enumerate(y):
                            for j in (0, 1):
                                if u[j] != v:
                                    possible[l].discard(j)
                            if obs[l].setdefault(n, v) != v:
                                possible[l].discard(2)
                        if not all(possible):
                            break
                    else:
                        if max((n for (_, n) in tr)) < 2:
                            continue
                        out = []
                        for (l, P) in enumerate(possible):
                            if min(P) < 2:
                                out.append(min(P))
                                continue
                            a = obs[l]
                            if len(a) < 3 or 0 not in a or len(a[0]) != 1:
                                break
                            opts = []
                            for (k, t) in scans.items():
                                if t[2]:
                                    continue
                                for b in alpha:
                                    w = a[0]
                                    for n in range(1, max(a) + 1):
                                        w = scan(t, (w, (b,)))
                                        if not w or w != a.get(n, w):
                                            break
                                    else:
                                        opts.append((k, a[0][0], b))
                            if not opts:
                                break
                            out.append(opts[0])
                        else:

                            def run(x, trace=trace, out=out):
                                z = trace(x)
                                if not z:
                                    return
                                (u, n) = z
                                v = []
                                for m in out:
                                    if type(m) == int:
                                        v.append(u[m])
                                        continue
                                    (k, a, b) = m
                                    w = (a,)
                                    for _ in range(n):
                                        w = scan(scans[k], (w, (b,)))
                                        if not w:
                                            return
                                    v.append(w)
                                return tuple(v)
                            yield ((action, i, rotate, guard, tuple(out)), run)


class Kernel(Code):

    def apply(self, t, x, y):
        E = self.emit
        (d, b, final, T, ends) = t
        assert d < 0
        E(O.COPY, r[1], r[x])
        E(O.COPY, r[2], r[y])
        E(O.COPY, r[5], L(0))
        j = len(self.c)
        E(O.READ, r[3], r[1])
        E(O.COPY, r[4], L(b))
        skip = E(O.EQ, r[2], L(None), 0)
        E(O.READ, r[4], r[2])
        self.path(2, 2, (N,))
        self.patch(skip)
        done = []
        for (q, D) in enumerate(T):
            skip = E(O.NE, r[5], L(q), 0)
            E(O.PROBE, self.tab(D), r[3], r[4], r[3], r[5])
            done.append(E(O.JUMP, 0))
            self.patch(skip)
        E(O.FAIL)
        self.patch(*done)
        if not final:
            E(O.RELABEL, r[1], r[3])
        E(O.COPY, r[3], r[1])
        self.path(1, 1, (N,))
        E(O.NE, r[1], L(None), j)
        z = E(O.NE, r[2], L(None), 0)
        if final:
            end = E(O.JUMP, 0)
        else:
            end = E(O.EQ, r[5], L(0), 0)
        self.patch(z)
        E(O.ALLOC, r[1], L(b))
        E(O.LINK, r[3], N, r[1])
        E(O.JUMP, j)
        self.patch(end)

    def finish(self, x, b):
        E = self.emit
        self.path(1, 0, (N,))
        self.reverse(x, 1, 2, False)
        j = len(self.c)
        E(O.READ, r[2], r[1])
        z = E(O.NE, r[2], L(b), 0)
        self.path(2, 1, (N,))
        a = E(O.EQ, r[2], L(None), 0)
        E(O.COPY, r[1], r[2])
        E(O.JUMP, j)
        self.patch(z, a)


def reducecode(spec, scans, shape, stream=None):
    ((h, _), i, rot, (g, j, y), out) = spec
    c = Kernel()
    E = c.emit
    b = scans[h][1]
    for a in (0, 1):
        if a == stream:
            c.path(11, 0, (a,))
            E(O.ALLOC, r[7 + a], L(b))
            continue
        c.path(1, 0, (a,))
        c.path(7 + a, 0, (N,))
        c.reverse(1, 7 + a, 2)
    for m in out:
        if type(m) == tuple:
            (k, u, v) = m
            E(O.ALLOC, r[9], L(u))
            E(O.ALLOC, r[10], L(v))
    outer = len(c.c)
    if stream is not None:
        E(O.READ, r[2], r[11])
        c.path(11, 11, (N,))
        for a in [7 + stream] + ([9] if any((type(m) == tuple for m in out)) else []):
            E(O.ALLOC, r[1], r[2] if a != 9 else L(b))
            E(O.LINK, r[1], N, r[a])
            E(O.COPY, r[a], r[1])
    loop = len(c.c)
    if g:
        c.apply(scans[g], 7 + j, 8 - j)
        end = [E(O.EQ, r[5], L(q), 0) for (q, w) in enumerate(scans[g][4]) if y == w]
    else:
        assert y == (b,)
        E(O.COPY, r[1], r[7 + j])
        z = len(c.c)
        E(O.READ, r[2], r[1])
        a = E(O.NE, r[2], L(b), 0)
        c.path(1, 1, (N,))
        E(O.NE, r[1], L(None), z)
        end = [E(O.JUMP, 0)]
        c.patch(a)
    c.apply(scans[h], 7 + i, 8 - i)
    if rot:
        E(O.COPY, r[1], r[7])
        E(O.COPY, r[7], r[8])
        E(O.COPY, r[8], r[1])
    for m in out:
        if type(m) == tuple:
            c.apply(scans[m[0]], 9, 10)
    E(O.JUMP, loop)
    c.patch(*end)
    if stream is not None:
        E(O.NE, r[11], L(None), outer)
    if shape:
        E(O.ALLOC, r[11], L(shape[0]))
    for (l, m) in enumerate(out):
        c.finish(7 + m if type(m) == int else 9, b)
        if shape:
            E(O.LINK, r[11], shape[1][l], r[1])
    E(O.COPY, r[0], r[11 if shape else 1])
    E(O.RETURN, r[15])
    return Module('target', c.c, c.t)


def inlinefold(spec, t):
    (d, h, rev, seed, v, p, ins) = spec
    c = Kernel()
    E = c.emit
    c.path(1, 0, (1 - d,))
    c.path(8, 0, (N,))
    c.reverse(1, 8, 2)
    c.path(9, 0, (d,))
    E(O.ALLOC, r[7], L(v[0]))
    loop = len(c.c)
    if ins:
        E(O.ALLOC, r[1], L(ins[0]))
        E(O.LINK, r[1], N, r[7])
        E(O.COPY, r[7], r[1])
    E(O.READ, r[10], r[9])
    c.path(9, 9, (N,))
    j = len(c.c)
    z = E(O.EQ, r[10], L(seed), 0)
    E(O.PROBE, c.tab({(a,): (u, 0) for (a, u) in p.items()}), r[10], L(0), r[10], r[1])
    c.apply(t, 7, 8)
    E(O.JUMP, j)
    c.patch(z)
    E(O.NE, r[9], L(None), loop)
    c.finish(7, t[1])
    E(O.COPY, r[0], r[1])
    E(O.RETURN, r[15])
    return Module('target', c.c, c.t)


def coupled(X, Y, S):
    for i in range(2):
        cols = {}
        for (x, y) in zip(X, Y):
            cols.setdefault(x[i], {})[x[1 - i]] = y
        if len(cols) < 3 or len({frozenset(c) for c in cols.values()}) != 1:
            continue
        A = sorted({a for w in cols for a in w})
        for (h, t) in S.items():
            if t[2]:
                continue
            for b in A:
                edges = {u: scan(t, (u, (b,))) for u in cols}
                for (e, V) in cols.items():
                    if len(e) != 1 or len(set(V.values())) != 1 or len(next(iter(V.values()))) != 1:
                        continue
                    reached = {e}
                    while 1:
                        old = len(reached)
                        reached.update((u for (u, v) in edges.items() if v in reached))
                        if len(reached) == old:
                            break
                    if len(reached) != len(cols):
                        continue
                    for (k, g) in S.items():
                        if g[2] or g[1] != t[1]:
                            continue
                        if all(scan(g, (cols[edges[u]][x], x)) == y
                               for u in cols if u != e for x, y in cols[u].items()):
                            yield (i, h, b, e[0], k, next(iter(V.values()))[0])


def coupledcode(spec, S):
    (i, h, b, end, k, seed) = spec
    c = Kernel()
    E = c.emit
    for j in (0, 1):
        c.path(1, 0, (i ^ j,))
        c.path(7 + j, 0, (N,))
        c.reverse(1, 7 + j, 2)
    E(O.ALLOC, r[9], L(b))
    E(O.ALLOC, r[10], L(seed))
    loop = len(c.c)
    E(O.READ, r[1], r[7])
    go = E(O.NE, r[1], L(end), 0)
    c.path(1, 7, (N,))
    j = len(c.c)
    done = E(O.EQ, r[1], L(None), 0)
    E(O.READ, r[2], r[1])
    c.path(1, 1, (N,))
    E(O.EQ, r[2], L(S[h][1]), j)
    c.patch(go)
    c.apply(S[h], 7, 9)
    c.apply(S[k], 10, 8)
    E(O.JUMP, loop)
    c.patch(done)
    c.finish(10, S[k][1])
    E(O.COPY, r[0], r[1])
    E(O.RETURN, r[15])
    return Module('target', c.c, c.t)


def reduce_calls(spec, scans, library, shape, stream=None):
    """Lower a reduction with checked calls and a private paper frame."""
    (action, port), lane, rotate, (guard, tested_lane, on_exit), readouts = spec
    callees = {action} | ({guard} if guard else set())
    writes = set().union(*(library[name].writes for name in callees))
    available = [register for register in range(8, 15) if register not in writes]
    if len(available) < 2:
        return None, callees
    resume, frame = available[:2]
    if stream is not None and action not in scans:
        return None, callees
    code = Kernel()
    emit = code.emit
    cursor, tally, fixed, envelope, result = (3, 4, 5, 6, 7)
    pad = scans[action][1] if action in scans else None
    counter = next((out for out in readouts if isinstance(out, tuple)), None)

    def get(register, slot):
        code.path(register, frame, (slot,))

    def put(slot, register):
        emit(O.LINK, r[frame], slot, r[register])

    def word_call(name, first, second):
        get(0, envelope)
        emit(O.RELABEL, r[0], L(library[name].tag))
        for port, state_slot in enumerate((first, second)):
            get(1, state_slot)
            emit(O.LINK, r[0], port, r[1])
        emit(O.CALL, r[15], CodeRef(name))

    def append(slot, letter, *, reverse=False):
        get(1, slot)
        if reverse:
            emit(O.ALLOC, r[2], letter)
            emit(O.LINK, r[2], N, r[1])
            put(slot, 2)
            return
        emit(O.READ, r[3], r[1])
        keep = emit(O.NE, r[3], L(pad), 0)
        code.path(3, 1, (N,))
        keep_long = emit(O.NE, r[3], L(None), 0)
        emit(O.RELABEL, r[1], letter)
        done = emit(O.JUMP, 0)
        code.patch(keep, keep_long)
        code.seek_tail(1, 3)
        emit(O.ALLOC, r[2], letter)
        emit(O.LINK, r[1], N, r[2])
        code.patch(done)

    emit(O.COPY, r[resume], r[15])
    emit(O.ALLOC, r[frame], L(0))
    emit(O.ALLOC, r[1], L(0))
    put(envelope, 1)
    for side in (0, 1):
        code.path(1, 0, (side,))
        get(2, N)
        code.reverse(1, 2, 3)
        code.reverse(2, 1, 3, False)
        if side == stream:
            put(cursor, 1)
            emit(O.ALLOC, r[1], L(pad))
        put(side, 1)
    if counter:
        _, seed, letter = counter
        for slot, symbol in ((tally, seed), (fixed, letter)):
            emit(O.ALLOC, r[1], L(symbol))
            put(slot, 1)

    outer = code.here()
    if stream is not None:
        get(1, cursor)
        emit(O.READ, r[4], r[1])
        code.path(1, 1, (N,))
        put(cursor, 1)
        append(stream, r[4])
        if counter:
            append(tally, L(pad), reverse=True)

    repeat = code.here()
    if guard:
        word_call(guard, tested_lane, 1 - tested_lane)
        emit(O.READ, r[1], r[0])
        done = emit(O.EQ, r[1], L(on_exit[0]), 0)
    else:
        get(1, tested_lane)
        emit(O.READ, r[2], r[1])
        skip = emit(O.NE, r[2], L(on_exit[0]), 0)
        code.path(1, 1, (N,))
        done = emit(O.EQ, r[1], L(None), 0)
        code.patch(skip)
    word_call(action, lane, 1 - lane)
    if port is not None:
        code.path(0, 0, (port,))
    if rotate:
        get(1, 1 - lane)
        put(lane, 1)
    put(1 - lane if rotate else lane, 0)
    if counter:
        get(0, tally)
        get(7, fixed)
        code.apply(scans[counter[0]], 0, 7)
    emit(O.JUMP, repeat)
    code.patch(done)

    if stream is not None:
        get(1, cursor)
        emit(O.NE, r[1], L(None), outer)
    if shape:
        emit(O.ALLOC, r[1], L(shape[0]))
        put(result, 1)
    for index, out in enumerate(readouts):
        if isinstance(out, int):
            get(1, out)
        else:
            get(4, tally)
            emit(O.COPY, r[0], r[frame])
            code.finish(4, pad)
        if shape:
            get(2, result)
            emit(O.LINK, r[2], shape[1][index], r[1])
    if shape:
        get(0, result)
    else:
        emit(O.COPY, r[0], r[1])
    emit(O.COPY, r[15], r[resume])
    return code.done(), callees
