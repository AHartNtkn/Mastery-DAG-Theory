"""Try every combination of methods, and compare what each takes to learn and to use.

    python3 choose.py methods.jsonl      about 20 minutes on 4 processors
    python3 choose.py                    show what is in methods.jsonl

What is compared: pieces from rules, facts to know by heart, and marks written on the
problems tried. They are not added up. A combination is left out only if another one is
at least as good on all three.
"""
import itertools
import json
import multiprocessing as mp
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

import problems
from board import Board, find_square_args
from decompose import decompose
from rules import Program, Reader, Rule, Square, parse

HERE = Path(__file__).parent


def read_methods(base):
    """mark -> [(name, rules)], with the rules of arithmetic.txt first."""
    text = (HERE / "arithmetic-methods.txt").read_text()
    facts = "\n".join(l for l in (HERE / "arithmetic.txt").read_text().splitlines() if l.startswith("facts"))
    out = {}
    for block in re.split(r"(?m)^method ", text)[1:]:
        title, body = block.split("\n", 1)
        marks, name = title.split(": ", 1)
        out.setdefault(marks, [("as in arithmetic.txt", None)]).append((name, body))
    return out


def combine(base, texts):
    """Put the chosen methods in, and take out every rule that nothing leads to any more."""
    rules, asks = list(base.rules), base.asks
    for body in filter(None, texts):
        new = read_rules(body)
        marks = {r.head[0].rel for r in new}
        rules = [r for r in rules if r.head[0].rel not in marks] + new
    live = set(asks) | {"num"}
    while True:
        more = {i.rel for r in rules if any(h.rel in live for h in r.head) for i in r.body} - live
        if not more:
            break
        live |= more
    rules = [r for r in rules if all(h.rel in live for h in r.head if h.rel not in ("=", "!="))]
    used = {i.rel for r in rules for i in r.body}
    return Program({f: v for f, v in base.facts.items() if f in used}, rules, asks)


def read_rules(body):
    r, out = Reader(re.sub(r"(?m)^#.*$", "", body)), []
    while r.peek():
        out.append(Rule(r.items("==>"), r.items(".")))
    return out


def tried():
    """Every question on a spread of its problems."""
    seen = Counter()
    for q, given, right in problems.problems(1):
        seen[q] += 1
        if seen[q] % {"comparedecimals": 151, "compare": 151, "add": 151, "subtract": 101, "multiply": 41,
                      "divide": 31, "tomixed": 61, "gcd": 23, "value": 61, "worth": 61, "round": 61,
                      "comparefractions": 53, "addfractions": 29, "subtractfractions": 19}.get(q, 11) == 1:
            yield q, given, right


def mentions(item):
    """How many things a mark or a filled square mentions: lines, places and signs."""
    return sum(2 if isinstance(a, Square) else 1 for a in item.args)


def measure(texts):
    prog = decompose(combine(BASE, texts))
    find_square_args(prog)
    board = Board(prog)
    work, wrong, used = Counter(), [], set()
    for q, given, right in PROBLEMS:
        board.run(*given)
        if problems.answer(board, q, right) != right:
            wrong.append((q, given))
        work[q] += board.steps
        used |= {p for p, _ in board.uses()}
    names = {n: p for p, n in board.ids.items()}
    facts = sum(len(prog.facts[names[p][1]]) for p in used if names[p][0] == "fact")
    return dict(rules=sum(len(r.body) for r in prog.rules), facts=facts, cue=max(len(r.head) for r in prog.rules),
                size=sum(sum(map(mentions, r.head + [i])) for r in prog.rules for i in r.body), work=work, wrong=wrong)


BASE = parse((HERE / "arithmetic.txt").read_text())
PROBLEMS = list(tried())


def study(key):
    r = measure([METHODS[m][k][1] for m, k in zip(METHODS, key)])
    return key, r["rules"], r["size"], r["facts"], dict(r["work"]), len(r["wrong"])


METHODS = read_methods(BASE)

def report(path):
    rows = {}
    for line in open(path):
        key, pieces, size, facts, work, wrong = json.loads(line)
        assert not wrong, key
        rows[tuple(key)] = pieces, facts, sum(work.values())
    def told(key):
        return "; ".join(f"{m}: {v[k][0]}" for (m, v), k in zip(METHODS.items(), key) if k) or "all as in arithmetic.txt"
    best = [k for k, r in rows.items()
            if not any(s != r and all(x <= y for x, y in zip(s, r)) for s in rows.values())]
    print(len(rows), "combinations, all answers right. Not beaten on everything by another one:")
    for k in sorted(best, key=lambda k: rows[k][2]):
        print("  %d pieces, %d facts, %d marks written | %s" % (*rows[k], told(k)))
    print("One method changed, with everything else the same, over all combinations:")
    for i, (m, v) in enumerate(METHODS.items()):
        for n in range(1, len(v)):
            pairs = [(rows[k], rows[k[:i] + (0,) + k[i + 1:]]) for k in rows if k[i] == n]
            d = [a[0] - b[0] for a, b in pairs]
            w = [a[2] / b[2] for a, b in pairs]
            print(f"  {m}: {v[n][0]} | pieces {min(d):+d} to {max(d):+d} | work x{min(w):.2f} to x{max(w):.2f}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        report(HERE / "methods.jsonl")
        sys.exit()
    keys = list(itertools.product(*(range(len(v)) for v in METHODS.values())))
    with mp.Pool() as pool, open(sys.argv[1], "w") as out:
        for r in pool.imap_unordered(study, keys):
            print(json.dumps(r), file=out, flush=True)
