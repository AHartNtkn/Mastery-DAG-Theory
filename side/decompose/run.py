"""Decompose a program, check it, and write down the DAG.

    python3 run.py arithmetic      about 10 seconds
    python3 run.py arithmetic 2    more and larger problems, about 30 seconds
    python3 run.py french
"""
import subprocess
import shutil
import sys
from collections import defaultdict
from functools import partial
from pathlib import Path

import problems
from compare_dag import compare
from decompose import arrows, bits, decompose, helpers, unfold
from rules import Rule, parse, show
from work import study

HERE = Path(__file__).parent
FACTS = {("sum", (0, 1)): "sums of digits", ("sum", (0, 2)): "differences: 15 - 8", ("times", (0, 1)): "times tables",
         ("digits", (0, 1)): "which digit is larger", ("half", (0,)): "is it 5 or more?", ("aller", (0,)): "forms of aller",
         ("etre", (0,)): "forms of être", ("ending", (0,)): "endings for -er", ("letter", (0,)): "copy a letter"}


def text(W, piece):
    p, prog = W["pieces"][piece], W["prog"]
    if p[0] == "fact":
        names = "abcd"[:len(prog.facts[p[1]][0])]
        found = ", ".join(n for i, n in enumerate(names) if i not in p[2])
        return FACTS.get(p[1:3]) or f"{p[1]}({', '.join(names)}), to find {found}"
    r = prog.rules[p[1]]
    return show(Rule(r.head, [r.body[p[2]]]))


def write_list(W, path):
    """Every piece with the pieces that come right before it."""
    can, _, before = W["order"]
    depth = {}

    def level(b):
        if b not in depth:
            depth[b] = 1 + max((level(a) for a in bits(before[b])), default=0)
        return depth[b]
    pieces = sorted(can, key=lambda b: (level(b), W["pieces"][b][0], b))
    number = {b: n + 1 for n, b in enumerate(pieces)}
    near = defaultdict(list)
    for a, b in arrows(before):
        near[b].append(number[a])
    lines = [f"{number[b]}. `{text(W, b)}`" + (f" after {', '.join(map(str, sorted(near[b])))}" if near[b] else "")
             for b in pieces]
    path.write_text(f"# The pieces of {path.stem.split('-')[0]}\n\nWritten by run.py. "
                    f"{len(pieces)} pieces, {len(arrows(before))} arrows, {max(depth.values())} levels.\n\n"
                    + "\n".join(lines) + "\n")
    return len(pieces), len(arrows(before)), max(depth.values())


def draw(W, path, labels):
    """The whole questions, the facts, and the groups that were found, without the small steps."""
    can, _, before = W["order"]
    prog, own = W["prog"], defaultdict(set)
    for b in can:
        p = W["pieces"][b]
        if p[0] == "fact":
            if p[1:3] in FACTS:
                own[FACTS[p[1:3]], "fact"].add(b)
        elif prog.rules[p[1]].head[0].rel in labels:
            rel = prog.rules[p[1]].head[0].rel
            asked = labels[rel] in {labels.get(q) for q in prog.asks}
            own[labels[rel], "asked" if asked else "found"].add(b)
    # The same rule as for pieces: j comes before k if everything that can need k can need j.
    takes = {k: {j for j in own if j == k or any(can[b] >> a & 1 for b in own[k] for a in own[j])} for k in own}
    need = {k: {j for j in takes[k] if j != k and all(j in takes[c] for c in own if k in takes[c])} for k in own}
    out = ['digraph { rankdir=BT; nodesep=0.25; ranksep=0.5; node [fontname="Helvetica", fontsize=13, shape=box, style="rounded,filled", color="#888888"]; edge [color="#777777", arrowsize=0.7];']
    colour = {"fact": "#fdf0c4", "asked": "#dbe9fb", "found": "#d9f2df"}
    for (label, sort) in own:
        out.append(f'"{label}" [fillcolor="{colour[sort]}"];')
    for k in own:
        for j in need[k]:
            if k in need[j]:
                continue
            if not any(j in need[c] and c in need[k] and k not in need[c] and c not in need[j] for c in own if c not in (j, k)):
                out.append(f'"{j[0]}" -> "{k[0]}";')
    out.append("}")
    dot = "\n".join(out)
    if shutil.which("dot"):
        for kind in ("svg", "png"):
            subprocess.run(["dot", f"-T{kind}", "-Gdpi=130" if kind == "png" else "-Gdpi=72", "-o", path.with_suffix("." + kind)],
                           input=dot.encode(), check=True)


if __name__ == "__main__":
    name, size = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1
    source = parse((HERE / f"{name}.txt").read_text())
    prog = decompose(source)
    make, answer = {"arithmetic": (problems.problems, problems.answer),
                    "french": (problems.french, problems.french_answer)}[name]
    print("rules as written:", len(source.rules), "| after unfolding:", len(unfold(source).rules),
          "| after sharing:", len(prog.rules))
    for n, r in helpers(prog).items():
        if n.startswith("group"):
            print("   ", show(r))
    W = study(prog, partial(make, size), answer)
    print(sum(W["count"].values()), "problems,", len(W["wrong"]), "wrong", W["wrong"][:3])
    print("most marks in a cue:", max(len(r.head) for r in prog.rules), "| most marks written for one problem:", W["steps"])
    print("%d pieces, %d arrows, %d levels" % write_list(W, HERE / f"{name}-pieces.md"))
    if name == "arithmetic":
        compare(W)
        import labels
        draw(W, HERE / name, labels.find(prog))
