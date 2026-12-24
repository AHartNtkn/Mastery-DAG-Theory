"""Stationary residual learning and C2 lowering."""

from itertools import product

from ...c123 import c1, c2
from ...c123.c2 import Op as O, Reg as R, Lit as L, ins as I
from ..linkage import Module, CodeRef


N = c1.NEXT
MAX_TABLE_AXIS = 1 << 4


def slots(graph, node):
    return tuple(slot for slot, child in enumerate(graph.links[node]) if child is not None)


def paths(graph, node=0, path=(), *, word_limit=12):
    """Collect bounded paths to nonempty NEXT-only word leaves."""
    if len(path) > 5:
        return {}
    children = slots(graph, node)
    if set(children) <= {N}:
        letters = []
        limit = min(word_limit, len(graph.labels)) if word_limit is not None else len(graph.labels)
        while node is not None:
            if len(letters) >= limit or set(slots(graph, node)) - {N}:
                return {}
            letters.append(graph.labels[node])
            node = graph.links[node][N]
        return {path: tuple(letters)}
    return {
        word_path: word
        for slot in children
        for word_path, word in paths(graph, graph.links[node][slot], path + (slot,),
                                     word_limit=word_limit).items()
    }


def _events(row, direction, pad, extra):
    words = tuple(word[::direction] for word in row)
    for position in range(max(map(len, words)) + extra):
        yield tuple(word[position] if position < len(word) else pad for word in words)


def _residual_machine(inputs, outputs, direction, pad, decision):
    prefix = [{}]
    for row, answer in zip(inputs, outputs):
        width = max(map(len, row))
        symbols = answer[::direction]
        if not decision and (len(symbols) > width + 1 or len(symbols) > 1 and symbols[-1] == pad):
            return
        state = 0
        for position, cue in enumerate(_events(row, direction, pad, not decision)):
            emission = None if decision else symbols[position] if position < len(symbols) else pad
            if cue not in prefix[state]:
                prefix[state][cue] = emission, len(prefix)
                prefix.append({})
            observed, state = prefix[state][cue]
            if observed != emission:
                return
        if decision and prefix[state].setdefault(None, answer) != answer:
            return

    # Identical finite residuals share one state before compatible completion.
    indices, residuals, reference = {}, [], {}
    for node in reversed(range(len(prefix))):
        residual = {cue: value if cue is None else (value[0], reference[value[1]])
                    for cue, value in prefix[node].items()}
        key = frozenset(residual.items())
        if key not in indices:
            indices[key] = len(residuals)
            residuals.append(residual)
        reference[node] = indices[key]

    def merge(first, second):
        changed = residuals.copy()
        redirects = {}
        pending = [(first, second)]

        def representative(state):
            while state in redirects:
                state = redirects[state]
            return state

        while pending:
            left, right = map(representative, pending.pop())
            if left == right:
                continue
            redirects[right] = left
            table = changed[left] = changed[left].copy()
            for cue, value in changed[right].items():
                previous = table.setdefault(cue, value)
                if cue is None:
                    if previous != value:
                        return
                elif previous[0] != value[0]:
                    return
                else:
                    pending.append((previous[1], value[1]))

        return [({} if state in redirects else
                 {cue: value if cue is None else (value[0], representative(value[1]))
                  for cue, value in table.items()})
                for state, table in enumerate(changed)]

    marked = [reference[0]]
    while True:
        fringe = {next_state for state in marked
                  for cue, value in residuals[state].items() if cue is not None
                  for next_state in (value[1],) if next_state not in marked}
        if not fringe:
            break
        successor = max(fringe, key=lambda state: (len(residuals[state]), state))
        for state in marked:
            trial = merge(state, successor)
            if trial is not None and all(trial[state] for state in marked):
                residuals = trial
                break
        else:
            marked.append(successor)
            if len(marked) > 4:
                return

    tables = [{cue: (0 if decision else value[0], marked.index(value[1]))
               for cue, value in residuals[state].items() if cue is not None}
              for state in marked]
    if all(tables):
        return direction, pad, decision, tables, [residuals[state].get(None) for state in marked]


def scan(transducer, row):
    direction, pad, decision, tables, ends = transducer
    state, output = 0, []
    for cue in _events(row, direction, pad, not decision):
        step = tables[state].get(cue)
        if step is None:
            return
        symbol, state = step
        output.append(symbol)
    if decision:
        return ends[state]
    while len(output) > 1 and output[-1] == pad:
        output.pop()
    return tuple(output[::direction])


def _learn(inputs, outputs):
    alphabet = sorted({letter for row in inputs for word in row for letter in word})
    if max(alphabet) - min(alphabet) >= MAX_TABLE_AXIS:
        return
    sentinel = next((letter for letter in range(c2.MISS) if letter not in alphabet
                     and max(alphabet[-1], letter) - min(alphabet[0], letter) < MAX_TABLE_AXIS), None)
    pads = alphabet if sentinel is None else (*alphabet, sentinel)
    modes = (True, False) if all(len(answer) == 1 for answer in outputs) else (False,)
    for decision, direction, pad in product(modes, (-1, 1), pads):
        learned = _residual_machine(inputs, outputs, direction, pad, decision)
        if learned and all(scan(learned, row) == answer for row, answer in zip(inputs, outputs)):
            yield learned


r = tuple(map(R, range(c2.DATA_WORDS)))


class Code:

    def __init__(self):
        self.c = []
        self.t = []

    def emit(self, op, *a):
        self.c.append(I(op, *a))
        return len(self.c) - 1

    def here(self):
        return len(self.c)

    def done(self):
        self.emit(O.RETURN, r[-1])
        return Module("target", self.c, self.t)

    def patch(self, *ix):
        for i in ix:
            self.c[i] = I(self.c[i].op, *self.c[i].args[:-1], len(self.c))

    def path(self, to, src, p):
        if not p:
            self.emit(O.COPY, r[to], r[src])
        for k in p:
            self.emit(O.FOLLOW, r[to], r[src], k)
            src = to

    def tab(self, entries):
        entries = {cue + (0,) * (2 - len(cue)): pair for cue, pair in entries.items()}
        rows, columns = zip(*entries)
        first_row, first_column = min(rows), min(columns)
        rectangle = tuple(
            tuple(entries.get((row, column)) for column in range(first_column, max(columns) + 1))
            for row in range(first_row, max(rows) + 1)
        )
        self.t.append(c2.Table(first_row, first_column, rectangle))
        return len(self.t) - 1

    def reverse(self, x, z, tmp, copy=True):
        E = self.emit
        j = len(self.c)
        if copy:
            E(O.READ, r[tmp], r[x])
            E(O.ALLOC, r[tmp], r[tmp])
            E(O.LINK, r[tmp], N, r[z])
            E(O.COPY, r[z], r[tmp])
            E(O.FOLLOW, r[x], r[x], N)
        else:
            E(O.FOLLOW, r[tmp], r[x], N)
            E(O.LINK, r[x], N, r[z])
            E(O.COPY, r[z], r[x])
            E(O.COPY, r[x], r[tmp])
        E(O.NE, r[x], L(None), j)

    def seek_tail(self, cursor, scratch):
        """Find the last handle of a nonempty borrowed word."""
        start = self.here()
        self.path(scratch, cursor, (N,))
        done = self.emit(O.EQ, r[scratch], L(None), 0)
        self.emit(O.COPY, r[cursor], r[scratch])
        self.emit(O.JUMP, start)
        self.patch(done)

    def seek_previous(self, cursor, path, previous, scratch):
        self.path(previous, 0, path)
        first = self.emit(O.EQ, r[previous], r[cursor], 0)
        start = self.here()
        self.path(scratch, previous, (N,))
        found = self.emit(O.EQ, r[scratch], r[cursor], 0)
        self.emit(O.COPY, r[previous], r[scratch])
        self.emit(O.JUMP, start)
        self.patch(first)
        self.path(previous, 0, (N,))
        self.patch(found)
        self.emit(O.COPY, r[cursor], r[previous])

    def scanner(self, pp, t, *, rescan=False):
        E = self.emit
        (d, b, final, T, ends) = t
        for (j, p) in enumerate(pp, 1):
            if d < 0 and rescan:
                self.path(j, 0, p)
                self.seek_tail(j, 7)
            elif d < 0:
                self.path(3, 0, p)
                self.path(j, 0, (N,))
                self.reverse(3, j, 4)
            else:
                self.path(j, 0, p)
        if len(pp) < 2:
            self.path(2, 0, (N,))
        self.path(6, 0, (N,))
        E(O.COPY, r[5], L(0))
        start = len(self.c)
        if final:
            go = E(O.NE, r[1], L(None), 0)
            end = E(O.EQ, r[2], L(None), 0)
            self.patch(go)
        else:
            E(O.COPY, r[8 if rescan else 0], L(0))
        flag = 8 if rescan else 0
        for j in range(1, len(pp) + 1):
            E(O.COPY, r[j + 2], L(b))
            skip = E(O.EQ, r[j], L(None), 0)
            E(O.READ, r[j + 2], r[j])
            if d < 0 and rescan:
                self.seek_previous(j, pp[j - 1], 7, 8)
            else:
                E(O.FOLLOW, r[j], r[j], N)
            if not final:
                E(O.COPY, r[8 if rescan else 0], L(1))
            self.patch(skip)
        done = []
        for (i, D) in enumerate(T):
            skip = E(O.NE, r[5], L(i), 0)
            E(O.PROBE, self.tab(D), r[3], r[4] if len(pp) > 1 else L(0), r[3], r[5])
            done.append(E(O.JUMP, start if final else 0))
            self.patch(skip)
        E(O.FAIL)
        if final:
            self.patch(end)
            for (i, y) in enumerate(ends):
                if y:
                    skip = E(O.NE, r[5], L(i), 0)
                    E(O.ALLOC, r[0], L(y[0]))
                    E(O.RETURN, r[15])
                    self.patch(skip)
            E(O.FAIL)
        else:
            self.patch(*done)
            if rescan:
                real_event = E(O.NE, r[flag], L(0), 0)
                empty_fill = E(O.EQ, r[3], L(b), 0)
                self.patch(real_event)
            E(O.ALLOC, r[3], r[3])
            E(O.LINK, r[3], N, r[6])
            E(O.COPY, r[6], r[3])
            E(O.NE, r[flag], L(0), start)
            if rescan:
                self.patch(empty_fill)
            j = len(self.c)
            E(O.READ, r[3], r[6])
            a = E(O.NE, r[3], L(b), 0)
            E(O.FOLLOW, r[3], r[6], N)
            z = E(O.EQ, r[3], L(None), 0)
            E(O.COPY, r[6], r[3])
            E(O.JUMP, j)
            self.patch(a, z)
            if d > 0:
                self.reverse(6, 1, 3, False)
                E(O.COPY, r[0], r[1])
            else:
                E(O.COPY, r[0], r[6])
            E(O.RETURN, r[15])
        return Module('target', self.c, self.t)


def stationary_scans(inputs, outputs):
    """Require closed transitions on the varying core alphabet of each axis."""
    core = set()
    for column in zip(*inputs):
        for position in range(max(map(len, column))):
            letters = {word[position] for word in column if position < len(word)}
            if len(letters) > 1:
                core.update(letters)
    observed = {letter for row in inputs for word in row for letter in word}
    for transducer in _learn(inputs, outputs):
        _, pad, _, tables, _ = transducer
        if pad in observed and pad not in core:
            continue
        if all(all(cue in table for cue in product(core, repeat=len(inputs[0]))) for table in tables):
            yield transducer
