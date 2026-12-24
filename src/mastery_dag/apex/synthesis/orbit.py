"""Filtered action paths over bounded words."""

from functools import lru_cache
from itertools import permutations, product

from .scan import Code, CodeRef, L, Module, N, O, paths, r, scan, slots


def unpack(g, shape):
    (tag, h, t, nil) = shape
    i = 0
    ws = []
    visited = set()
    while slots(g, i):
        if i in visited or slots(g, i) != tuple(sorted((h, t))) or g.labels[i] != tag:
            return
        visited.add(i)
        w = paths(g, g.links[i][h]).get(())
        if not w:
            return
        ws.append(w)
        i = g.links[i][t]
    if g.labels[i] == nil:
        return tuple(ws)


def shapes(G):
    a = {g.labels[0] for g in G}
    if len(a) == 2 and all((len(g.labels) == 1 for g in G)):
        for (hit, miss) in permutations(sorted(a)):
            yield (None, [g.labels[0] == hit for g in G], hit, miss)
    nil = sorted({v for g in G for (v, s) in zip(g.labels, g.links) if not any((i is not None for i in s))})
    for tag in sorted(a):
        for (h, t) in permutations(slots(next((g for g in G if g.labels[0] == tag)), 0), 2):
            for end in nil:
                shape = (tag, h, t, end)
                Y = [unpack(g, shape) for g in G]
                if None not in Y:
                    yield (shape, Y, None, None)


def discover(X, Y, shape, A, S, library, unbox, include_inline):
    pool = set(X)

    @lru_cache(None)
    def op(j, flip, a, b):
        if flip:
            (a, b) = (b, a)
        q = 0
        out = []
        for ab in zip(a, b):
            (u, q) = S[j][3][q][ab]
            out.append(u)
        return (tuple(out), q)
    actions = [(j, flip, q) for j in S for flip in (False, True) for q in range(len(S[j][3]))]
    for (j, f, q) in actions:
        for a in A:
            edges = {}
            for x in X:
                (z, t) = op(j, f, x, a)
                if t == q and z in pool:
                    edges[x] = z
            if len(edges) != len(X) - 1:
                continue
            chain = list(pool - set(edges.values()))
            if len(chain) != 1:
                continue
            while chain[-1] in edges and len(chain) <= len(X):
                chain.append(edges[chain[-1]])
            if len(chain) != len(X):
                continue
            for drop in range(1 if shape else 3):
                path = chain[:len(chain) - drop]
                if path[-1] not in A or any((v not in A for v in chain[len(path):])):
                    continue
                outside = {y for (x, y) in zip(X, Y) if x not in path}
                if len(outside) > 1:
                    continue
                out = next(iter(outside), None)
                runs = [(x, path[path.index(x):], y) for (x, y) in zip(X, Y) if x in path]
                if shape and any((tuple((d for d in reversed(ds) if d in y)) != y for (_, ds, y) in runs)):
                    continue
                motion = (j, f, q, a, path[-1], chain[len(path):], out)

                def matches(predicate, skip_first=False):
                    for x, ds, y in runs:
                        for d in ds[skip_first:]:
                            result = predicate(x, d)
                            if result is None or shape and result != (d in y):
                                return False
                            if result and not shape:
                                if not y:
                                    return False
                                break
                        else:
                            if not shape and y:
                                return False
                    return True

                for (k, b, p) in actions if include_inline else ():
                    for source in (0, 1):
                        for dest in (0, 1, *A):

                            def predicate(x, d, k=k, b=b, p=p, source=source, dest=dest):
                                z, w = (x, d) if source == 0 else (d, x)
                                goal = (x, d)[dest] if isinstance(dest, int) else dest
                                seen = set()
                                while z not in seen and len(seen) < 128:
                                    seen.add(z)
                                    z, t = op(k, b, z, w)
                                    if t != p:
                                        return False
                                    if z == goal:
                                        return True

                            if matches(predicate):
                                yield motion, (k, b, p, source, dest), None, False, predicate, op

                vertices = {x: unbox(x) for x in path}
                sample = next(((x, ds, y) for x, ds, y in runs if y), None)
                if sample is None:
                    continue
                x, ds, y = sample
                for name, entry in library.items():
                    arguments = ((1,),) if entry.arity == 1 else ((0, 1), (1, 0)) if entry.arity == 2 else ()
                    for order in arguments:
                        def read(source, vertex, entry=entry, order=order, vertices=vertices):
                            args = (source, vertex)
                            return entry.evaluate(tuple(vertices.get(args[i]) or unbox(args[i]) for i in order))

                        for index, port in enumerate(entry.ports):
                            # Every positive example must expose a singleton hit somewhere on its path.
                            labels = {result[index][0] for d in ds if not shape or d in y
                                      if (result := read(x, d)) and len(result[index]) == 1}
                            for label in sorted(labels):
                                def predicate(x, d, read=read, index=index, label=label):
                                    result = read(x, d)
                                    if result is not None:
                                        return result[index] == (label,)

                                for skip_first in (False, True) if not shape and len(order) == 2 else (False,):
                                    if matches(predicate, skip_first):
                                        yield (motion, None, (name, order, port, label), skip_first,
                                               predicate, op)


def unpack_word(code, registers, blank):
    emit = code.emit
    for register in registers:
        emit(O.COPY, register, blank)
    done = []
    for i in range(len(registers)):
        emit(O.READ, registers[0], r[0])
        emit(O.FOLLOW, r[0], r[0], N)
        done.append(emit(O.EQ, r[0], L(None), 0))
        for m in range(min(i + 1, len(registers) - 1), 0, -1):
            emit(O.COPY, registers[m], registers[m - 1])
    emit(O.FAIL)
    code.patch(*done)


def build_calls(port, shape, hit, miss, S, motion, callee, skip_first, library, alphabet):
    action, flip, state, argument, last, skips, out = motion
    name, order, projection, label = callee
    entry = library[name]
    available = [register for register in range(14, 5, -1) if register not in entry.writes]
    if len(available) < 2:
        return
    resume, frame, *saved = available
    # Exported decisions leave two free registers for the next caller's frame.
    if not shape:
        saved = saved[:-2]
    low_node = saved[0] if saved else 1
    low_value = saved[1] if len(saved) > 1 else 2
    lane = order.index(1)
    code = Code()
    emit = code.emit
    _, pad, _, tables, _ = S[action]
    descriptors = [code.tab(table) for table in tables]
    digits = tuple(slot for slot in range(4) if slot != N)
    envelope, accumulator, cursor = 4, 5, 6
    identity_upper = all(
        tables[state][(letter, value) if flip else (value, letter)] == (value, state)
        for value in alphabet for letter in argument[1:]
    )

    def get(register, *path):
        code.path(register, frame, path)

    def put(slot, register):
        emit(O.LINK, r[frame], slot, r[register])

    def finish(result):
        if shape:
            get(0, accumulator)
        else:
            emit(O.ALLOC, r[0], L(result))
        emit(O.COPY, r[15], r[resume])
        emit(O.RETURN, r[15])

    def root():
        ends = []
        for slot in reversed(digits[1:]):
            get(1, slot)
            emit(O.READ, r[2], r[1])
            ends.append(emit(O.NE, r[2], L(pad), 0))
        get(1, digits[0])
        code.patch(*ends)
        get(0, envelope)
        emit(O.LINK, r[0], lane, r[1])
        if shape:
            put(cursor, 1)

    def probe(i, letter, *, node=1, value=2):
        row, column = r[value], L(letter)
        if flip:
            emit(O.COPY, r[4], column)
            row, column = r[4], r[value]

        def run(index):
            emit(O.PROBE, descriptors[index], row, column, r[value], r[3])

        if i and identity_upper and len(tables) == 2:
            run(1 - state)
        elif i and len(tables) > 1:
            carry = emit(O.NE, r[3], L(0), 0)
            run(0)
            done = emit(O.JUMP, 0)
            code.patch(carry)
            run(1)
            code.patch(done)
        else:
            run(0)
        emit(O.RELABEL, r[node], r[value])

    emit(O.COPY, r[resume], r[15])
    emit(O.ALLOC, r[frame], L(0))
    emit(O.ALLOC, r[1], L(entry.tag))
    put(envelope, 1)
    if len(order) == 2:
        code.path(1, 0, (port,))
        get(2, N)
        code.reverse(1, 2, 3)
        code.reverse(2, 1, 3, False)
        get(2, envelope)
        emit(O.LINK, r[2], 1 - lane, r[1])
    code.path(0, 0, (port,))
    initial = r[1:4]
    unpack_word(code, initial, L(pad))
    illegal = []
    if identity_upper:
        alphabet_test = code.tab({(letter,): (0, 0) for letter in alphabet})
        for register in initial:
            emit(O.PROBE, alphabet_test, register, L(0), r[4], r[5])
            illegal.append(emit(O.NE, r[4], L(0), 0))
    for word in skips:
        unequal = [emit(O.NE, register, L(letter), 0) for register, letter in zip(initial, word)]
        finish(hit if out else miss)
        code.patch(*unequal)
    for i, (slot, letter) in enumerate(zip(digits, initial)):
        emit(O.ALLOC, r[4], letter)
        if i:
            emit(O.LINK, r[4], N, r[5])
        put(slot, 4)
        if i < len(digits) - 1:
            emit(O.COPY, r[5], r[4])
    if saved:
        get(low_node, digits[0])
    if len(saved) > 1:
        emit(O.COPY, r[low_value], initial[0])
    root()
    if shape:
        emit(O.ALLOC, r[1], L(shape[3]))
        put(accumulator, 1)

    start = emit(O.JUMP, 0) if skip_first else None
    outer = code.here()
    get(0, envelope)
    emit(O.CALL, r[15], CodeRef(name))
    if projection is not None:
        code.path(0, 0, (projection,))
    emit(O.READ, r[1], r[0])
    mismatch = emit(O.NE, r[1], L(label), 0)
    code.path(0, 0, (N,))
    long = emit(O.NE, r[0], L(None), 0)
    if shape:
        tag, item, tail, _ = shape
        get(0, cursor)
        copy_done = []
        for i, slot in enumerate(digits):
            node = 1 if i else low_node
            value = 2 if i else low_value
            if node == 1:
                get(node, slot)
            if value == 2:
                emit(O.READ, r[value], r[node])
            if i:
                emit(O.ALLOC, r[3], r[value])
                emit(O.LINK, r[3], N, r[4])
                emit(O.COPY, r[4], r[3])
            else:
                emit(O.ALLOC, r[4], r[value])
            if i < len(digits) - 1:
                copy_done.append(emit(O.EQ, r[0], r[node], 0))
        code.patch(*copy_done)
        get(1, accumulator)
        emit(O.ALLOC, r[2], L(tag))
        emit(O.LINK, r[2], item, r[4])
        emit(O.LINK, r[2], tail, r[1])
        put(accumulator, 2)
    else:
        finish(hit)
    code.patch(mismatch, long)
    if start is not None:
        code.patch(start)
    if low_node == 1:
        get(low_node, digits[0])
    if low_value == 2:
        emit(O.READ, r[low_value], r[low_node])
    different = emit(O.NE, r[low_value], L(last[0]), 0)
    if shape:
        get(0, cursor)
    else:
        get(0, envelope, lane)
    wider = emit(O.NE, r[0], r[low_node], 0)
    finish(miss)
    code.patch(different, wider)
    probe(0, argument[0], node=low_node, value=low_value)
    # On an identity upper column the borrowed word spine stays canonical.
    if identity_upper:
        emit(O.EQ, r[3], L(state), outer)
    settled = []
    for i, (slot, letter) in enumerate(zip(digits[1:], argument[1:]), 1):
        get(1, slot)
        emit(O.READ, r[2], r[1])
        probe(i, letter)
        if identity_upper and i < len(digits) - 1:
            settled.append(emit(O.EQ, r[3], L(state), 0))
    bad = emit(O.NE, r[3], L(state), 0)
    code.patch(*settled)
    root()
    emit(O.JUMP, outer)
    code.patch(bad, *illegal)
    emit(O.FAIL)
    return Module('target', code.c, code.t)


def build(port, shape, hit, miss, S, motion, inline, *, calling=None):
    j, f, q, a, last, skips, out = motion
    C = Code()
    E = C.emit
    (X, D, U) = (r[1:4], r[4:7], r[7:10])
    Q = r[10]
    blank = L(S[j][1])
    k, b, p, source, dest = inline
    tabs = {v: [C.tab(t) for t in S[v][3]] for v in dict.fromkeys((j, k))}

    def step(v, flip, state, x, y):
        for (i, (u, w)) in enumerate(zip(x, y)):

            row, column = (w, u) if flip else (u, w)
            if isinstance(row, L):
                E(O.COPY, r[12], row)
                row = r[12]

            def probe(n):
                E(O.PROBE, tabs[v][n], row, column, u, Q)
            if not i or len(tabs[v]) == 1:
                probe(0)
            else:
                branch = E(O.NE, Q, L(0), 0)
                probe(0)
                skip = E(O.JUMP, 0)
                C.patch(branch)
                probe(1)
                C.patch(skip)
        return E(O.NE, Q, L(state), 0)

    def literal(word):
        return tuple((L(s) for s in word))

    def unequal(x, y):
        return [E(O.NE, u, w, 0) for (u, w) in zip(x, y)]

    def finish():
        if calling:
            E(O.COPY, r[15], r[14])
        E(O.RETURN, r[15])

    def answer(v):
        E(O.ALLOC, r[0], L(v))
        finish()

    if calling:
        # The immutable input survives by copy in a private frame. The
        # changing envelope is reused only between returned activations.
        tag, eligible = calling
        E(O.COPY, r[14], r[15])
        E(O.ALLOC, r[13], L(0))
        C.path(1, 0, (port,))
        C.path(2, 13, (N,))
        C.reverse(1, 2, 3)
        C.reverse(2, 1, 3, False)
        E(O.LINK, r[13], 0, r[1])
        for slot, symbol in ((1, a[0]), (3, tag), (4, blank.value)):
            E(O.ALLOC, r[1], L(symbol))
            E(O.LINK, r[13], slot, r[1])

    E(O.FOLLOW, r[0], r[0], port)
    unpack_word(C, X, blank)
    for v in skips:
        neq = unequal(X, literal(v))
        answer(hit if out else miss)
        C.patch(*neq)
    if shape:
        E(O.ALLOC, r[0], L(shape[3]))
    for (u, w) in zip(D, X):
        E(O.COPY, u, w)
    outer = len(C.c)
    for (u, w) in zip(U, (X, D)[source]):
        E(O.COPY, u, w)
    inner = len(C.c)
    no = step(k, b, p, U, (D, X)[source])
    goal = (X, D)[dest] if isinstance(dest, int) else literal(dest)
    for (u, w) in zip(U, goal):
        E(O.NE, u, w, inner)
    if not shape:
        answer(hit)
    else:
        (tag, h, t, nil) = shape
        E(O.ALLOC, r[11], L(tag))
        E(O.LINK, r[11], t, r[0])
        E(O.COPY, r[0], r[11])
        E(O.ALLOC, r[11], D[0])
        for i in range(1, len(D)):
            high = [E(O.NE, u, blank, 0) for u in D[i:]]
            skip = E(O.JUMP, 0)
            C.patch(*high)
            E(O.ALLOC, r[12], D[i])
            E(O.LINK, r[12], N, r[11])
            E(O.COPY, r[11], r[12])
            C.patch(skip)
        E(O.LINK, r[0], h, r[11])
    C.patch(no)
    neq = unequal(D, literal(last))
    if not shape:
        answer(miss)
    else:
        finish()
    C.patch(*neq)
    if calling:
        wide = [E(O.NE, register, blank, 0) for register in D[1:]]
        eligible_branches = [E(O.EQ, D[0], L(label), 0) for label in eligible]
        fallback = E(O.JUMP, 0)
        C.patch(*eligible_branches)
        if shape:
            E(O.LINK, r[13], 5, r[0])
        C.path(11, 13, (4,))
        E(O.RELABEL, r[11], D[0])
        C.path(12, 13, (1,))
        C.path(0, 13, (3,))
        E(O.LINK, r[0], int(f), r[11])
        E(O.LINK, r[0], 1 - int(f), r[12])
        E(O.CALL, r[15], CodeRef(j))
        unpack_word(C, D, blank)
        C.path(0, 13, (0,))
        unpack_word(C, X, blank)
        if shape:
            C.path(0, 13, (5,))
        E(O.JUMP, outer)
        C.patch(*wide, fallback)
    bad = step(j, f, q, D, literal(a))
    E(O.JUMP, outer)
    C.patch(bad)
    E(O.FAIL)
    return Module('target', C.c, C.t)


def generate(rows, scans, library, *, include_inline=True, predicates=None):
    callable_entries = library if predicates is None else {
        name: entry for name, entry in library.items() if name in predicates
    }
    if not include_inline and not callable_entries:
        return
    if len(rows) < 4:
        return
    items = [paths(x) for (x, _) in rows]
    if len(items[0]) != 1:
        return
    port = next(iter(items[0]))
    if len(port) != 1 or any((list(a) != [port] for a in items)):
        return
    W = [a[port] for a in items]
    if len(set(W)) < len(W) or max(map(len, W)) > 3:
        return
    alpha = sorted({s for w in W for s in w})
    for (shape, Y, hit, miss) in shapes([y[0] for (x, y) in rows]):
        for pad in alpha:
            required = tuple(product(alpha, repeat=2))
            S = {name: transducer for name, transducer in scans.items()
                 if transducer[:3] == (-1, pad, False) and len(transducer[3]) <= 2
                 and all(all(cue in table and table[cue][0] in alpha for cue in required)
                         for table in transducer[3])}
            if not S:
                continue

            def box(w):
                return w[::-1] + (pad,) * (3 - len(w))

            def unbox(w, pad=pad):
                while len(w) > 1 and w[-1] == pad:
                    w = w[:-1]
                return w[::-1]

            if any((len(w) > 1 and w[0] == pad for w in W)):
                continue
            A = [box((a,)) for a in alpha]
            goals = [tuple((box(w) for w in y)) for y in Y] if shape else Y
            for motion, inline, callee, skip_first, predicate, step in discover(
                    list(map(box, W)), goals, shape, A, S, callable_entries, unbox, include_inline):
                j, f, q, a, last, skips, out = motion

                def op(i, rev, t, x, y):
                    return f'{i}^{t}({y},{x})' if rev else f'{i}^{t}({x},{y})'
                soil = op(j, f, q, 'd', a[0])
                end = f'cons{shape}' if shape else f'?{hit}/{miss}'
                skip = f' {tuple((v[0] for v in skips))}→{(hit if out else miss)}' if skips else ''

                def evaluate(args, motion=motion, predicate=predicate, step=step,
                             skip_first=skip_first, pad=pad, hit=hit, miss=miss, alphabet=frozenset(alpha)):
                    word, = args
                    if not word or len(word) > 3 or len(word) > 1 and word[0] == pad or set(word) - alphabet:
                        return
                    j, f, q, a, last, skips, out = motion
                    x = d = word[::-1] + (pad,) * (3 - len(word))
                    if x in skips:
                        return ((hit if out else miss,),)
                    seen = set()
                    check = not skip_first
                    while d not in seen:
                        seen.add(d)
                        if check:
                            result = predicate(x, d)
                            if result is None:
                                return
                            if result:
                                return ((hit,),)
                        if d == last:
                            return ((miss,),)
                        d, state = step(j, f, d, a)
                        if state != q:
                            return
                        check = True

                if inline:
                    k, b, p, source, dest = inline
                    hook = op(k, b, p, 'u', 'dx'[source])
                    goal = 'xd'[dest] if isinstance(dest, int) else dest[0]
                    test = f"{'xd'[source]}:{hook}+→{goal}"
                else:
                    name, order, projection, label = callee
                    fields = ','.join('xd'[i] for i in order)
                    project = '' if projection is None else f'.{projection}'
                    test = f"{name}({fields}){project}={label}" + (' after start' if skip_first else '')
                desc = f"P{pad}[{soil}..{last[0]};{test}]{end}{skip}"
                args = (port[0], shape, hit, miss, S, motion)
                body = (build(*args, inline) if inline
                        else build_calls(*args, callee, skip_first, library, alpha))
                yield desc, body, {callee[0]} if callee else set(), None if shape else evaluate
                if inline and library[j].writes.isdisjoint({13, 14}):
                    # The all-width inline path remains valid. A real call
                    # replaces each eligible singleton-to-singleton step,
                    # keeping the added paper charge bounded by the alphabet.
                    eligible = []
                    for letter in alpha:
                        operands = ((letter,), (a[0],))
                        if f:
                            operands = operands[::-1]
                        state, emitted = 0, []
                        for cue in zip(*(box(word) for word in operands)):
                            value, state = S[j][3][state][cue]
                            emitted.append(value)
                        actual = scan(S[j], operands)
                        if state == q and actual and len(actual) == 1 and box(actual) == tuple(emitted):
                            eligible.append(letter)
                    if eligible:
                        yield desc + ' call', build(*args, inline, calling=(library[j].tag, eligible)), {j}, (
                            None if shape else evaluate)
