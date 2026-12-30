"""Work on the board: one rule at a time, and one mark at a time.

Each mark remembers what was set off by it, so that after the work is done it can be
said which pieces finishing that mark took.
"""
from collections import defaultdict, deque

from rules import Place, Square, Var, names

EDGE = 12          # the board ends here: a blank beyond a blank is seen at once


class Board:
    """Compiles the rules into Python functions, one for each item of a cue that can come last."""

    def __init__(self, prog):
        self.facts, self.rules = prog.facts, prog.rules
        self.ids = {}
        self.fixes, self.lookup = {}, {}
        self.on_mark, self.on_sign = defaultdict(list), []
        for n, r in enumerate(self.rules):
            for j in range(len(r.body)):
                self.number("rule", n, j)
        for f, rows in self.facts.items():       # all numbers are given out in advance
            width = len(rows[0])
            for known in range(1, 1 << width):
                given = tuple(i for i in range(width) if known >> i & 1)
                if len(given) < width and self.settles(f, given):
                    self.number("fact", f, given)
        # Using a fact in a rule is another piece for each direction in which it is used.
        self.ways = {self.number("rule", n, j): {g: self.number("rule", n, j, g) for g in
                                                 {i[2] for i in list(self.ids) if i[:2] == ("fact", t.rel)}}
                     for n, r in enumerate(self.rules) for j, t in enumerate(r.body) if t.rel in self.facts}
        self.source = "\n".join(self._compile(n, k) for n, r in enumerate(self.rules)
                                for k, i in enumerate(r.head)
                                if i.rel not in ("=", "!=") or isinstance(i.args[0], Square) or self._is_square(r, i))
        env = {}
        exec(self.source, env)
        for n, r in enumerate(self.rules):
            for k, i in enumerate(r.head):
                f = env.get(f"r{n}_{k}")
                if f:
                    (self.on_sign if i.rel in ("=", "!=") else self.on_mark[i.rel]).append(f)

    def number(self, *rule):
        return self.ids.setdefault(rule, len(self.ids))

    def settles(self, f, given):
        """Do these entries of a fact always settle the others?"""
        if (f, given) not in self.fixes:
            seen = {}
            ok = True
            for row in self.facts[f]:
                ok &= seen.setdefault(tuple(row[i] for i in given), row) == row
            self.fixes[f, given] = ok
            self.lookup[f, given] = seen
        return self.fixes[f, given]

    @staticmethod
    def _is_square(rule, item):
        """`s = '<'` looks into a square; `i != 0` and `x != 3` compare what is already known."""
        v = item.args[0]
        places = {p.base for t in rule.head + rule.body for a in t.args for p in _places(a)}
        signs = {t.args[1] for t in rule.head if t.rel == "=" and isinstance(t.args[1], Var)}
        return isinstance(v, Var) and v not in places and v not in signs and not isinstance(item.args[1], Var)

    def _compile(self, n, first):
        r = self.rules[n]
        out, ind, have = [f"def r{n}_{first}(b, new, m0):"], 1, set()
        tests = [i for i in r.head if i.rel == "!=" and not isinstance(i.args[0], Square) and not self._is_square(r, i)]
        looks = [i for i in r.head if i not in tests]

        def w(s):
            out.append("    " * ind + s)

        fail = "return"

        def value(t):
            if isinstance(t, Var):
                return "v_" + t.name.replace("~", "_").replace(".", "_")
            if isinstance(t, Place):
                return str(t.off) if t.base is None else f"({value(t.base)}{t.off:+d})"
            if isinstance(t, Square):
                return f"({value(t.line)}, {value(t.place)})"
            return repr(t)

        def bind(t, e):
            if all(v in have for v in names(t)):
                w(f"if {value(t)} != {e}: {fail}")
            elif isinstance(t, Var):
                w(f"{value(t)} = {e}")
                have.add(t)
            elif isinstance(t, Place):
                w(f"{value(t.base)} = {e} - ({t.off})")
                have.add(t.base)
            else:
                w(f"if type({e}) is not tuple: {fail}")
                bind(t.line, f"{e}[0]")
                bind(t.place, f"{e}[1]")

        def check():
            for t in list(tests):
                if all(v in have for v in names(t)):
                    w(f"if {value(t.args[0])} == {value(t.args[1])}: {fail}")
                    tests.remove(t)

        def sign(i, e):
            if i.rel == "!=":
                w(f"if {e} == {value(i.args[1])}: {fail}")
            else:
                bind(i.args[1], e)

        i = r.head[first]
        if i.rel in ("=", "!="):
            w("c, x = new")
            sign(i, "x")
            bind(i.args[0], "c")
        else:
            w("a = new")
            for k, t in enumerate(i.args):
                bind(t, f"a[{k}]")
        check()
        looks.remove(i)
        marked = ["m0"] if i.rel not in ("=", "!=") else []
        while looks:
            k = len(looks)
            ready = [i for i in looks if i.rel in ("=", "!=") and all(v in have for v in names(i.args[0]))]
            if ready:
                i = ready[0]
                w(f"g{k} = b.signs.get({value(i.args[0])})")
                w(f"if g{k} is None: {fail}")
                sign(i, f"g{k}")
            else:
                marks = [i for i in looks if i.rel not in ("=", "!=")]
                joined = [(i, p) for i in marks for p, t in enumerate(i.args) if names(t) and all(v in have for v in names(t))]
                if joined:
                    i, p = joined[0]
                    w(f"for a{k}, m{k} in b.index.get(({i.rel!r}, {p}, {value(i.args[p])}), ()):")
                elif marks:
                    i = marks[0]
                    w(f"for a{k}, m{k} in b.index.get({i.rel!r}, ()):")
                else:
                    i = next(i for i in looks if isinstance(i.args[0], Square) and i.args[0].line in have)
                    w(f"for x{k}, m{k} in tuple(b.lines.get({value(i.args[0].line)}, {{}}).items()):")
                ind += 1
                fail = "continue"
                if i.rel in ("=", "!="):
                    sign(i, f"m{k}")
                    bind(i.args[0].place, f"x{k}")
                else:
                    for q, t in enumerate(i.args):
                        bind(t, f"a{k}[{q}]")
                    marked.append(f"m{k}")
            check()
            looks.remove(i)
        assert not tests, (n, tests)
        w(f"m = ({''.join(x + ', ' for x in marked)})")
        seen = names(r.head)
        fresh = [v for v in dict.fromkeys(names(r.body)) if v not in seen]
        if fresh:
            key = ", ".join(value(v) for v in dict.fromkeys(seen))
            w(f"f = b.fresh(({n}, {key}))")
        squares = _square_variables(r, fresh, self.facts)
        for k, v in enumerate(fresh):
            w(f"{value(v)} = " + (f"((f, {k}), 0)" if v in squares else f"(f, {k})"))
        for j, i in enumerate(r.body):
            piece = self.number("rule", n, j)
            if i.rel == "=":
                w(f"b.write({value(i.args[0])}, {value(i.args[1])}, m, {piece})")
            else:
                w(f"b.mark({i.rel!r}, ({''.join(value(t) + ', ' for t in i.args)}), m, {piece})")
        return "\n".join(out)

    # one piece of work -----------------------------------------------------

    def fresh(self, key):
        return self.names.setdefault(key, len(self.names))

    def mark(self, rel, args, parents, piece):
        """Write a mark. `parents` are the marks in the cue."""
        self.steps += 1
        new = (rel, args) not in self.seen
        if new:
            self.seen[rel, args] = len(self.marks)
            self.marks.append((rel, args))
            self.queue.append((rel, args, len(self.marks) - 1))
        self.links.append((parents, piece, self.seen[rel, args]))

    def write(self, square, sign, parents, piece):
        self.steps += 1
        old = self.written.setdefault(square, sign)
        assert old == sign, f"{square} holds {old}, and now {sign}"
        self.links.append((parents, piece, None))
        if square not in self.seen:
            self.seen[square] = None
            self.queue.append((None, (square, sign), None))
            line, i = square
            if sign == "_" and i:
                step = 1 if i > 0 else -1
                for k in range(i + step, step * EDGE, step):
                    if (line, k) not in self.written:
                        self.written[line, k] = sign
                        self.seen[line, k] = None
                        self.queue.append((None, ((line, k), sign), None))

    def fill(self, rel, args, m):
        """Use a fact, if what is known settles the rest."""
        given, vals, unknown = [], [], []
        for i, a in enumerate(args):
            if type(a) is tuple:
                s = self.signs.get(a)
                if s is None:
                    unknown.append((i, a))
                    continue
                a = s
            given.append(i)
            vals.append(a)
        given = tuple(given)
        if not unknown or not given or not self.settles(rel, given):
            return
        if all(a in self.written for _, a in unknown):
            return
        row = self.lookup[rel, given].get(tuple(vals))
        assert row, (rel, args, vals)
        self.way[m] = given
        piece = self.number("fact", rel, given)
        for i, a in unknown:
            self.write(a, row[i], (m,), piece)

    def run(self, marks, signs, limit=2000000):
        """Start from what is on the board, and go on until no rule adds anything."""
        self.names, self.seen, self.queue = {}, {}, deque()
        self.signs, self.lines, self.index, self.written = {}, {}, {}, {}
        self.watch, self.marks, self.links, self.way = defaultdict(list), [], [], {}
        self.steps = 0
        for square, sign in signs:
            self.write(square, sign, (), None)
        for rel, args in marks:
            self.mark(rel, args, (), None)
        self.links, self.steps = [], 0
        while self.queue:
            assert self.steps < limit
            rel, args, m = self.queue.popleft()
            if rel is None:
                square, sign = args
                self.signs[square] = self.lines.setdefault(square[0], {})[square[1]] = sign
                for f in self.on_sign:
                    f(self, args, m)
                for fact in self.watch.get(square, ()):
                    self.fill(*fact)
                continue
            if rel in self.facts:
                for a in args:
                    if type(a) is tuple:
                        self.watch[a].append((rel, args, m))
                self.fill(rel, args, m)
                continue
            self.index.setdefault(rel, []).append((args, m))
            for p, a in enumerate(args):
                self.index.setdefault((rel, p, a), []).append((args, m))
            for f in self.on_mark.get(rel, ()):
                f(self, args, m)
        return self

    def uses(self):
        """For everything that was written: the piece that wrote it, together with
        all the pieces that were then set off by it."""
        done, out = [0] * len(self.marks), set()
        by = defaultdict(list)
        links = []
        for parents, piece, child in self.links:
            if piece in self.ways:
                if child not in self.way:      # it followed from something else already
                    continue
                piece = self.ways[piece][self.way[child]]
            links.append((parents, piece, child))
        for link in links:
            for p in link[0]:
                by[p].append(link)
        for p in reversed(range(len(self.marks))):
            for _, piece, child in by[p]:
                done[p] |= 1 << piece
                if child is not None and child > p:
                    done[p] |= done[child]
        for _, piece, child in links:
            out.add((piece, 1 << piece | (done[child] if child is not None else 0)))
        return out


def _places(t):
    return [t.place] if isinstance(t, Square) else [t] if isinstance(t, Place) else []


def _square_variables(rule, fresh, facts):
    """Free squares, as opposed to free lines."""
    lines = {i.line for t in rule.body for i in t.args if isinstance(i, Square)}
    out = {a for t in rule.body if t.rel in facts or t.rel == "=" for a in t.args if isinstance(a, Var)}
    out |= {a for t in rule.body for a in t.args if isinstance(a, Var) and a in rule_squares(rule)}
    return {v for v in fresh if v in out and v not in lines}


SQUARE_ARGS = defaultdict(set)      # relation -> positions that hold a square


def rule_squares(rule):
    return {a for t in rule.body for p, a in enumerate(t.args) if p in SQUARE_ARGS[t.rel]}


def find_square_args(prog):
    """Which arguments of a mark are squares? Those that are looked into, or used in a fact."""
    SQUARE_ARGS.clear()
    while True:
        before = sum(map(len, SQUARE_ARGS.values()))
        for r in prog.rules:
            sq = {a for t in r.head + r.body for p, a in enumerate(t.args)
                  if isinstance(a, Var) and (t.rel in prog.facts or p in SQUARE_ARGS[t.rel])}
            sq |= {t.args[0] for t in r.body if t.rel == "=" and isinstance(t.args[0], Var)}
            sq |= {t.args[0] for t in r.head if t.rel in ("=", "!=") and Board._is_square(r, t)}
            for t in r.head + r.body:
                if t.rel not in ("=", "!="):
                    SQUARE_ARGS[t.rel] |= {p for p, a in enumerate(t.args) if a in sq or isinstance(a, Square)}
        if sum(map(len, SQUARE_ARGS.values())) == before:
            return
