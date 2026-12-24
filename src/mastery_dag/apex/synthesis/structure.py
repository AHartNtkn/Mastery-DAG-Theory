"""Incidence, word and tree structural searches."""

from itertools import permutations, product
from functools import lru_cache

from .scan import Code, CodeRef, L, N, O, R, r


nil = L(None)


class TreeCode(Code):

    def node(self, root, base):
        j = base

        def allocate(t):
            nonlocal j
            if isinstance(t, int):
                return r[t]
            (a, children) = t
            node = r[j]
            j += 1
            self.emit(O.ALLOC, node, L(a))
            for (k, c) in children:
                self.emit(O.LINK, node, k, allocate(c))
            return node
        return allocate(root)


def slots(g, i):
    return tuple(((k, v) for (k, v) in enumerate(g.links[i]) if v is not None))


def read(graph, node, seen=None):
    if seen is None:
        seen = set()
    if node in seen:
        raise ValueError("word contexts require tree witnesses")
    seen.add(node)
    return graph.labels[node], tuple((slot, read(graph, child, seen))
                                     for slot, child in slots(graph, node))


def word(g, i):
    w = []
    while i is not None and len(w) < 12:
        if any((k != N for (k, v) in slots(g, i))):
            return
        w.append(g.labels[i])
        i = g.links[i][N]
    if i is None and w:
        return tuple(w)


def paths(g, i, p=()):
    yield (p, i)
    if len(p) < 5:
        for (k, v) in slots(g, i):
            yield from paths(g, v, p + (k,))


def fixed(rows):
    y = rows[0][1][0]
    if len(y.labels) > 12 or any((a[0].links != y.links for (x, a) in rows)):
        return
    pp = [dict(paths(x, x.entries[0])) for (x, a) in rows]
    common = set.intersection(*(set(row) for row in pp)) - {()}
    sources = {tuple(raw.labels[found[path]] for found, (raw, _) in zip(pp, rows)): path
               for path in sorted(common, reverse=True)}
    out = []
    c = TreeCode()
    E = c.emit
    for (j, col) in enumerate(zip(*(a[0].labels for (x, a) in rows)), 1):
        if len(set(col)) == 1:
            out.append('[' + str(col[0]) + ']')
            E(O.ALLOC, r[j], L(col[0]))
        elif col in sources:
            p = sources[col]
            out.append(''.join(map(str, p)))
            E(O.COPY, r[j], r[0])
            for k in p:
                E(O.FOLLOW, r[j], r[j], k)
            E(O.READ, r[j], r[j])
            E(O.ALLOC, r[j], r[j])
        else:
            return
    for i in range(len(y.labels)):
        for (k, v) in slots(y, i):
            E(O.LINK, r[i + 1], k, r[v + 1])
    E(O.COPY, r[0], r[1 + y.entries[0]])
    yield ('B(' + ','.join(out) + ')', c.done(), set())


def subst(t, d):
    if type(t) == int:
        return d[t]
    (a, ch) = t
    return (a, tuple(((k, subst(u, d)) for (k, u) in ch)))


def fmt(t):
    if type(t) == int:
        return {3: 'z', 4: 's'}[t]
    return str(t[0]) + ('(' + ','.join((str(k) + '=' + fmt(u) for (k, u) in t[1])) + ')' if t[1] else '')


def word_fold(port, xs, ys):
    try:
        trees = [read(answer, answer.entries[0]) for answer in ys]
    except ValueError:
        return
    for rev in (False, True):
        events = [w[::-1] if rev else w for w in xs]
        witness = next(((word, answer) for word, answer in zip(events, ys)
                        if len(word) == 2 and word[0] != word[1] and len(answer.labels) <= 12), None)
        if not witness:
            continue
        (w, t) = witness
        leaves = [i for i in range(len(t.labels)) if not slots(t, i)]
        for (a, b) in permutations(leaves, 2):
            if (t.labels[a], t.labels[b]) != w:
                continue

            def context(i):
                if i in (a, b):
                    return 3 if i == a else 4
                return (t.labels[i], tuple(((k, context(v)) for (k, v) in slots(t, i))))
            term = context(t.entries[0])

            def execute(ws):
                z = (ws[0], ())
                for s in ws[1:]:
                    z = subst(term, {3: z, 4: (s, ())})
                return z
            if not all(execute(word) == tree for word, tree in zip(events, trees)):
                continue
            c = TreeCode()
            E = c.emit
            E(O.FOLLOW, r[1], r[0], port)
            if rev:
                E(O.FOLLOW, r[5], r[0], N)
                loop = c.here()
                E(O.READ, r[2], r[1])
                E(O.ALLOC, r[4], r[2])
                E(O.LINK, r[4], N, r[5])
                E(O.COPY, r[5], r[4])
                E(O.FOLLOW, r[1], r[1], N)
                E(O.NE, r[1], nil, loop)
                E(O.COPY, r[1], r[5])
            E(O.READ, r[2], r[1])
            E(O.ALLOC, r[3], r[2])
            loop = c.here()
            E(O.FOLLOW, r[1], r[1], N)
            done = E(O.EQ, r[1], nil, 0)
            E(O.READ, r[2], r[1])
            E(O.ALLOC, r[4], r[2])
            E(O.COPY, r[3], c.node(term, 5))
            E(O.JUMP, loop)
            c.patch(done)
            E(O.COPY, r[0], r[3])
            yield ('W' + ('-' if rev else '+') + '(' + str(port) + ',' + fmt(term) + ')', c.done(), set())


def selectors(args, ws, targets):
    if any((len(b) != 1 for (a, b) in ws)) or not any((len(a) > 1 for (a, b) in ws)):
        return
    if any((len(y) > len(a) for ((a, b), y) in zip(ws, targets))):
        return
    alpha = sorted(set((s for (a, b) in ws for s in a + b)))
    if len(alpha) > 20:
        return
    for mark in [None] + alpha:
        traces = sorted(
            (tuple((symbol, 0 if symbol != other[0] else 2 if symbol == mark else 1)
                   for symbol in word), target)
            for (word, other), target in zip(ws, targets)
        )
        tab = {}
        fuel = 4000

        def search(i, j, k, q):
            nonlocal fuel
            while i < len(traces):
                (trace, y) = traces[i]
                if k + len(trace) - j < len(y):
                    return
                if j == len(trace):
                    if k != len(y):
                        return
                    i += 1
                    j = k = q = 0
                    continue
                (s, u) = trace[j]
                if (q, u) not in tab:
                    for out in [None] + (['s', y[k]] if k < len(y) else []):
                        for state in range(2):
                            if fuel <= 0:
                                return
                            fuel -= 1
                            tab[q, u] = (out, state)
                            ans = search(i, j, k, q)
                            del tab[q, u]
                            if ans:
                                return ans
                    return
                (out, q) = tab[q, u]
                j += 1
                if out is not None:
                    if k == len(y) or y[k] != (s if out == 's' else out):
                        return
                    k += 1
            return tab.copy()
        fit = search(0, 0, 0, 0)
        if fit:
            c = TreeCode()
            E = c.emit
            E(O.FOLLOW, r[1], r[0], args[0])
            E(O.FOLLOW, r[2], r[0], args[1])
            E(O.READ, r[2], r[2])
            E(O.FOLLOW, r[0], r[0], N)
            E(O.COPY, r[7], r[0])
            E(O.COPY, r[3], L(0))
            loop = c.here()
            E(O.READ, r[4], r[1])
            E(O.COPY, r[5], L(0))
            miss = E(O.NE, r[4], r[2], 0)
            E(O.COPY, r[5], L(1))
            if mark is not None:
                no = E(O.NE, r[4], L(mark), 0)
                E(O.COPY, r[5], L(2))
                c.patch(no)
            c.patch(miss)
            skip = []
            emit = []
            desc = []
            for ((q, u), (o, nxt)) in sorted(fit.items()):
                desc.append(f"{q}{u}>{(o if o is not None else '-')}/{nxt}")
                p = E(O.NE, r[3], L(q), 0)
                b = E(O.NE, r[5], L(u), 0)
                E(O.COPY, r[3], L(nxt))
                if o is not None:
                    E(O.ALLOC, r[6], r[4] if o == 's' else L(o))
                    emit.append(E(O.JUMP, 0))
                else:
                    skip.append(E(O.JUMP, 0))
                c.patch(p, b)
            E(O.FAIL)
            c.patch(*emit)
            z = E(O.NE, r[0], nil, 0)
            E(O.COPY, r[0], r[6])
            p = E(O.JUMP, 0)
            c.patch(z)
            E(O.LINK, r[7], N, r[6])
            c.patch(p)
            E(O.COPY, r[7], r[6])
            c.patch(*skip)
            E(O.FOLLOW, r[1], r[1], N)
            E(O.NE, r[1], nil, loop)
            yield (f'E({args[0]},{args[1]},{mark},' + ','.join(desc) + ')', c.done(), set())
            return


def compile_tree(port, fields, actions, lib):
    deps = {a for (a, d) in actions.values() if a in lib}
    used = set().union(*(lib[a][3] for a in deps))
    available = sorted(set(range(8, 15)) - used)
    if len(available) < 2:
        return
    (top, pc) = map(R, available[-2:])
    pending = [v for v in r[7:15] if v not in (top, pc)]
    c = TreeCode()
    E = c.emit
    if deps:
        E(O.COPY, pc, r[15])
    E(O.FOLLOW, r[1], r[0], port)
    E(O.FOLLOW, top, r[0], N)
    enters = []
    exits = []
    for i in range(len(pending) + 1):
        enters.append(c.here())
        E(O.READ, r[2], r[1])
        E(O.ALLOC, r[3], r[2])
        E(O.LINK, r[3], N, top)
        E(O.COPY, top, r[3])
        E(O.FOLLOW, r[4], r[1], fields[0])
        leaf = E(O.EQ, r[4], nil, 0)
        if i < len(pending):
            E(O.FOLLOW, pending[i], r[1], fields[1])
            E(O.COPY, r[1], r[4])
            descend = E(O.JUMP, 0)
        else:
            E(O.FAIL)
        c.patch(leaf)
        E(O.ALLOC, r[5], r[2])
        E(O.LINK, top, 0, r[5])
        again = c.here()
        E(O.FOLLOW, r[1], r[1], N)
        end = E(O.EQ, r[1], nil, 0)
        E(O.READ, r[2], r[1])
        E(O.ALLOC, r[6], r[2])
        E(O.LINK, r[5], N, r[6])
        E(O.COPY, r[5], r[6])
        E(O.JUMP, again)
        c.patch(end)
        if i:
            E(O.COPY, r[1], pending[i - 1])
            E(O.JUMP, enters[i - 1])
        else:
            exits.append(E(O.JUMP, 0))
        if i < len(pending):
            c.patch(descend)
    c.patch(*exits)
    E(O.FOLLOW, r[7], r[0], N)
    reduce = c.here()
    E(O.FOLLOW, r[1], top, 0)
    leaf = E(O.NE, r[1], nil, 0)
    E(O.READ, r[1], top)
    E(O.FOLLOW, r[2], r[7], 0)
    E(O.FOLLOW, r[7], r[7], 1)
    E(O.FOLLOW, r[3], r[7], 0)
    E(O.FOLLOW, r[7], r[7], 1)
    E(O.LINK, top, 1, r[7])
    ends = []
    for (tag, (a, d)) in actions.items():
        skip = E(O.NE, r[1], L(tag), 0)
        (x, y) = (r[3], r[2]) if d else (r[2], r[3])
        if a is None:
            E(O.COPY, r[0], x)
        elif a is False:
            E(O.COPY, r[0], x)
            tail = c.here()
            E(O.FOLLOW, r[4], x, N)
            found = E(O.EQ, r[4], nil, 0)
            E(O.COPY, x, r[4])
            E(O.JUMP, tail)
            c.patch(found)
            E(O.LINK, x, N, y)
        else:
            E(O.ALLOC, r[0], L(lib[a][0]))
            E(O.LINK, r[0], 0, x)
            E(O.LINK, r[0], 1, y)
            E(O.CALL, r[15], CodeRef(a))
        ends.append(E(O.JUMP, 0))
        c.patch(skip)
    E(O.FAIL)
    c.patch(*ends)
    E(O.LINK, top, 0, r[0])
    go = E(O.JUMP, 0)
    c.patch(leaf)
    E(O.LINK, top, 1, r[7])
    c.patch(go)
    E(O.COPY, r[7], top)
    E(O.FOLLOW, top, top, N)
    E(O.NE, top, nil, reduce)
    E(O.FOLLOW, r[0], r[7], 0)
    if deps:
        E(O.COPY, r[15], pc)
    return (c.done(), deps)


def tree(port, xs, ys, lib):
    tags = set()
    fields = set()

    def parse(g, i, depth):
        w = word(g, i)
        if w:
            return (None, w)
        p = slots(g, i)
        if len(p) != 2 or depth >= 6 or any((k == N for (k, j) in p)):
            raise ValueError()
        fields.add(tuple((k for (k, j) in p)))
        tags.add(g.labels[i])
        return (g.labels[i], tuple((parse(g, j, depth + 1) for (k, j) in p)))
    try:
        ts = [parse(g, i, 0) for (g, i) in xs]
    except ValueError:
        return
    if len(fields) != 1 or not 2 <= len(tags) <= 3:
        return
    tags = sorted(tags)
    fs = fields.pop()
    choices = [(a, d) for a in [None, False] + [k for k in lib if lib[k][1] == 2][:24] for d in (0, 1)]

    @lru_cache(maxsize=16384)
    def invoke(k, args):
        return lib[k][2](args)

    def evaltree(t):
        (tag, ch) = t
        if tag is None:
            return ch
        (a, d) = acts[tag]
        (x, y) = map(evaltree, ch)
        if d:
            (x, y) = (y, x)
        if not x or not y:
            return
        if a is None:
            return x
        if a is False:
            return x + y
        return invoke(a, (x, y))
    n = 0
    for (j, plan) in enumerate(product(choices, repeat=len(tags))):
        if j >= 8192:
            return
        if lib and (not any((a in lib for (a, d) in plan))):
            continue
        acts = dict(zip(tags, plan))
        if not all((evaltree(t) == y for (t, y) in zip(ts, ys))):
            continue
        ans = compile_tree(port, fs, acts, lib)
        if ans:
            desc = ','.join((str(t) + '=' + {None: 'P', False: '~'}.get(a, a) + str(d) for (t, (a, d)) in acts.items()))
            yield ('T(' + str(port) + ',' + desc + ')', *ans)
            n += 1
            if n >= 8:
                return


def generate(rows, lib):
    if not lib:
        yield from fixed(rows)
    ys = [a[0] for (x, a) in rows]
    targets = [word(y, y.entries[0]) for y in ys]
    fields = tuple((k for (k, v) in slots(rows[0][0], rows[0][0].entries[0])))
    if N in fields or any((tuple((k for (k, v) in slots(x, x.entries[0]))) != fields for (x, a) in rows)):
        return
    ins = {k: [(g, g.links[g.entries[0]][k]) for (g, a) in rows] for k in fields}
    words = {k: [word(g, i) for (g, i) in ins[k]] for k in fields}
    if not lib and all(targets):
        for (a, b) in permutations(fields, 2):
            if all(words[a]) and all(words[b]):
                yield from selectors((a, b), list(zip(words[a], words[b])), targets)
    if len(fields) != 1:
        return
    k = fields[0]
    if not lib and (not all(targets)) and all(words[k]):
        yield from word_fold(k, words[k], ys)
    if all(targets) and (not all(words[k])):
        yield from tree(k, ins[k], targets, lib)
