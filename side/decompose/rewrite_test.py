"""Does the result depend on how the author wrote the program?

Each trial erases the author's names for groups of steps, cuts random new groups,
shuffles everything, and decomposes the result.

    python3 rewrite_test.py arithmetic.txt 200
"""
import multiprocessing as mp
import random
import sys
from collections import Counter

from decompose import decompose, helpers, unfold
from rules import Item, Program, Rule, names, parse, show


def rewritten(prog, seed):
    rng = random.Random(seed)
    prog = unfold(prog)
    rules, new = [], []
    for r in prog.rules:
        body = list(r.body)
        for _ in range(rng.randrange(4)):
            if len(body) < 3:
                break
            part = [rng.choice(body)]
            for _ in range(rng.randrange(1, len(body) - 1)):
                near = [i for i in body if i not in part and set(names(i)) & set(names(part))]
                if near:
                    part.append(rng.choice(near))
            rest = [i for i in body if i not in part]
            args = sorted(set(names(part)) & set(names(rest + r.head)), key=lambda v: v.name)
            rng.shuffle(args)
            if len(part) > 1 and args:
                mark = Item(f"mine{len(new)}", tuple(args))
                rng.shuffle(part)
                new.append(Rule([mark], part))
                body = rest + [mark]
        rng.shuffle(body)
        rules.append(Rule(r.head, body))
    rules += new
    rng.shuffle(rules)
    return Program(prog.facts, rules, prog.asks)


def result(prog):
    """What each group comes down to, and how many pieces there are."""
    d = decompose(prog)
    group = {n: r for n, r in helpers(d).items() if n.startswith("group") or n in prog.asks}

    def flat(n):
        out = Counter()
        for i in group[n].body:
            out += flat(i.rel) if i.rel in group else Counter([i.rel])
        return out
    return Counter(tuple(sorted(flat(n).items())) for n in group), sum(len(r.body) for r in d.rules)


def trial(seed):
    prog = parse(open(sys.argv[1]).read())
    return result(prog if seed is None else rewritten(prog, seed))


if __name__ == "__main__":
    n = int(sys.argv[2])
    with mp.Pool() as pool:
        first, *others = pool.map(trial, [None, *range(n)], 1)
    print(f"as written: {sum(first[0].values())} groups with a name, {first[1]} pieces from rules")
    print(f"{sum(o == first for o in others)} of {n} rewritten programs give the same result")
    print("pieces from rules:", dict(Counter(o[1] for o in others)))
    diff = Counter()
    for o in others:
        for x in o[0] - first[0]:
            diff["extra", x] += 1
        for x in first[0] - o[0]:
            diff["missing", x] += 1
    for (w, x), k in diff.most_common(8):
        print(k, w, dict(x))
