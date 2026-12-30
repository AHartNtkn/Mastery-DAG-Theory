"""Rules on a chalkboard, in the style of Constraint Handling Rules.

A board holds lines of squares and marks that say what is to be done with them.
Nothing is nested: a mark mentions lines, squares, places and signs, and a square
holds one sign.

    facts sum(w, x, u) for w in 0..10, x in 0..9 where u = w + x
        what is known by heart; it fills whichever squares follow from the others
    tail(R, Z, i), i != 0 ==> tail(R, Z, i-1).
        a rule: the cue, and what is written when it is seen
    X[i+1] != '_'
        the square of line X at place i+1 is filled, and not with '_' (blank)
    ask add(X, Y -> Z)
        a question: X and Y are given, Z is wanted

A name that occurs only on the right of ==> is a free line or square. Programs are
combined by putting their rules together.
"""
import itertools
import re
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Place:              # base + off; base is None for a fixed place
    base: object
    off: int


@dataclass(frozen=True)
class Square:
    line: object
    place: object         # Place


@dataclass(frozen=True)
class Item:
    """rel(args), or for rel "=" / "!=": a square or variable and what it holds."""
    rel: str
    args: tuple


@dataclass
class Rule:
    head: list
    body: list


@dataclass
class Program:
    facts: dict = field(default_factory=dict)     # name -> rows
    rules: list = field(default_factory=list)
    asks: dict = field(default_factory=dict)      # name -> number of given arguments


TOKEN = re.compile(r"\s*(==>|!=|->|'[^']*'|[A-Za-z_]\w*|-?\d+|[()\[\],.=+-])")


def tokens(text):
    out, i = [], 0
    text = text.rstrip()
    while i < len(text):
        m = TOKEN.match(text, i)
        assert m, text[i:i + 40]
        t = m[1]
        # In i-1 the sign is an operator
        if re.fullmatch(r"-\d+", t) and out and re.fullmatch(r"[A-Za-z_]\w*", out[-1]):
            out += ["-", t[1:]]
        else:
            out.append(t)
        i = m.end()
    return out


class Reader:
    def __init__(self, text):
        self.t, self.i = tokens(text), 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, want=None):
        t = self.peek()
        assert want is None or t == want, (want, self.t[max(0, self.i - 10):self.i + 5])
        self.i += 1
        return t

    def term(self):
        t = self.take()
        if t[0] == "'":
            return t[1:-1]
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        v = Var(t)
        if self.peek() == "[":
            self.take()
            p = self.term()
            self.take("]")
            return Square(v, p if isinstance(p, Place) else Place(None, p) if isinstance(p, int) else Place(p, 0))
        if self.peek() in ("+", "-"):
            sign = 1 if self.take() == "+" else -1
            return Place(v, sign * int(self.take()))
        return v

    def item(self):
        if self.t[self.i + 1] == "(":
            name, args = self.take(), []
            self.take("(")
            while self.peek() != ")":
                args.append(self.term())
                if self.peek() == ",":
                    self.take()
            self.take(")")
            return Item(name, tuple(args))
        left, op = self.term(), self.take()
        assert op in ("=", "!=")
        return Item(op, (left, self.term()))

    def items(self, end):
        out = [self.item()]
        while self.peek() == ",":
            self.take()
            out.append(self.item())
        self.take(end)
        return out


def parse(text):
    prog, rest = Program(), []
    for line in re.sub(r"(?m)^#.*$|\s#.*$", "", text).splitlines():
        if line.startswith("facts "):
            m = re.fullmatch(r"facts (\w+)\(([^)]*)\) for (.*?)(?: where (.*))?", line.strip())
            loops = re.sub(r"(\d+)\.\.(\d+)", lambda r: f"range({r[1]}, {int(r[2]) + 1})", m[3])
            gens = " ".join(f"for {g}" for g in re.split(r",\s*(?=\w+ in )", loops))
            for w in (m[4] or "").split("; "):
                if w:
                    names, value = w.split(" = ", 1)
                    gens += f" for {names} in [{value}]"
            rows = eval(f"[({m[2]},) {gens}]")
            prog.facts[m[1]] = sorted(set(rows), key=repr)
        elif line.startswith("ask "):
            m = re.fullmatch(r"ask (\w+)\((.*) -> .*\)", line.strip())
            prog.asks[m[1]] = m[2].count(",") + 1
        else:
            rest.append(line)
    r = Reader("\n".join(rest))
    while r.peek():
        prog.rules.append(Rule(r.items("==>"), r.items(".")))
    known = {i.rel for x in prog.rules for i in x.head} | set(prog.facts)
    size = {}
    for x in prog.rules:
        for i in x.head + x.body:
            if i.rel not in ("=", "!="):
                assert size.setdefault(i.rel, len(i.args)) == len(i.args), i
        for i in x.body:
            assert i.rel in known | {"="} or i.rel == "entry", f"nothing is done with {i.rel}"
    return prog


# Terms ----------------------------------------------------------------------

def names(t):
    """The variables in a term, an item or a list of them, in order."""
    if isinstance(t, Var):
        return [t]
    if isinstance(t, Place):
        return names(t.base) if t.base is not None else []
    if isinstance(t, Square):
        return names(t.line) + names(t.place)
    if isinstance(t, Item):
        return names(t.args)
    if isinstance(t, (list, tuple)):
        return list(itertools.chain.from_iterable(map(names, t)))
    return []


def put(t, s):
    """Replace variables in a term or an item."""
    if isinstance(t, Var):
        return s.get(t, t)
    if isinstance(t, Place):
        if t.base is None:
            return t
        b = s.get(t.base, t.base)
        if isinstance(b, Place):
            return Place(b.base, b.off + t.off) if b.base is not None else b.off + t.off
        return b + t.off if isinstance(b, int) else Place(b, t.off)
    if isinstance(t, Square):
        p = put(t.place, s)
        return Square(put(t.line, s), Place(None, p) if isinstance(p, int) else p)
    if isinstance(t, Item):
        return Item(t.rel, tuple(put(a, s) for a in t.args))
    return t


def show(t):
    if isinstance(t, Var):
        return t.name
    if isinstance(t, Place):
        return str(t.off) if t.base is None else t.base.name + (f"{t.off:+d}" if t.off else "")
    if isinstance(t, Square):
        return f"{show(t.line)}[{show(t.place)}]"
    if isinstance(t, Item):
        if t.rel in ("=", "!="):
            return f"{show(t.args[0])} {t.rel} {show(t.args[1])}"
        return f"{t.rel}({', '.join(map(show, t.args))})"
    if isinstance(t, Rule):
        return ", ".join(map(show, t.head)) + " ==> " + ", ".join(map(show, t.body))
    return repr(t)
