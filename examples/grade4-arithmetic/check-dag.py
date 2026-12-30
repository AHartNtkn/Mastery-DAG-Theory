#!/usr/bin/env python3
"""Check the mastery DAG in DAG.md and draw it."""
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
from shutil import which
import subprocess
from textwrap import fill

HERE = Path(__file__).resolve().parent
BENCHMARK = HERE.parent.parent / "benchmarks" / "grade4_tasks.py"


def rows(text, heading):
    """The cells of the table under a heading, without its two header lines."""
    section = text.split(f"\n## {heading}\n")[1].split("\n## ")[0]
    lines = [line for line in section.splitlines() if line.startswith("|")]
    return [[cell.strip() for cell in line.strip("|").split("|")] for line in lines[2:]]


def cases(file, name):
    """A Lean definition by cases, with the names on the right side of each case."""
    body = (HERE / file).read_text().split(f"\ndef {name} ")[1].split("\n\n")[0]
    found = {}
    for line in body.splitlines()[1:]:
        left, right = line.split("=>")
        for case in re.findall(r"\.(\w+)", left):
            found[case] = set(re.findall(r"\.(\w+)", right))
    return found


def main():
    text = (HERE / "DAG.md").read_text()
    skills = {name: task.strip("`") for name, _, _, task in rows(text, "Skills")}
    in_lean = {name: lean.strip("`") for name, lean, _, _ in rows(text, "Skills")}
    if len(skills) != len(rows(text, "Skills")):
        raise SystemExit("Two skills have the same name.")
    edges = [(first, then) for first, then, _ in rows(text, "Edges")]
    if len(edges) != len(set(edges)):
        raise SystemExit("An edge is listed twice.")

    unknown = {skill for edge in edges for skill in edge} - skills.keys()
    if unknown:
        raise SystemExit(f"Not in the table of skills: {sorted(unknown)}")

    direct = {skill: {first for first, then in edges if then == skill} for skill in skills}
    earlier = {}
    for skill in TopologicalSorter(direct).static_order():  # raises CycleError on a cycle
        earlier[skill] = direct[skill].union(*(earlier[first] for first in direct[skill]))
    for first, then in edges:
        if any(first in earlier[other] for other in direct[then]):
            raise SystemExit(f"Already follows from other edges: {first} → {then}")

    tasks = re.findall(r'_task\(\s*"(\w+)"', BENCHMARK.read_text())
    named = [task for task in skills.values() if task]
    if sorted(named) != sorted(tasks):
        raise SystemExit(f"Each task needs exactly one skill. Tasks: {sorted(tasks)}. Named: {sorted(named)}")

    listed = {in_lean[skill]: {in_lean[first] for first in direct[skill]} for skill in skills}
    if listed != cases("SkillRules.lean", "direct"):
        raise SystemExit("The skills or edges are not those of `direct` in SkillRules.lean.")
    anchors = {task.lower(): skill for task, (skill,) in cases("Covering.lean", "anchor").items()}
    if anchors != {task.replace("_", ""): in_lean[skill] for skill, task in skills.items() if task}:
        raise SystemExit("The tasks are not beside the same skills as in `anchor` in Covering.lean.")

    print(f"{len(skills)} skills, {len(edges)} edges, {len(tasks)} tasks covered.")
    if not which("dot"):
        print("The DAG is fine. The diagram is not redrawn, because Graphviz's dot is not installed.")
        return

    def quoted(string):
        return json.dumps(string, ensure_ascii=False)

    lines = [
        "digraph mastery {",
        'graph [rankdir=TB, bgcolor="#f8fafc", pad=0.3, nodesep=0.25, ranksep=0.6, labelloc=t, fontname="DejaVu Sans", '
        'fontsize=16, label="Arrows point from a skill to one that is learned after it. Blue skills complete a task."];',
        'node [shape=box, style="rounded,filled", fontname="DejaVu Sans", fontsize=12, color="#94a3b8", '
        'fontcolor="#172554", fillcolor=white];',
        'edge [color="#64748b", arrowsize=0.65];',
    ]
    for skill, task in skills.items():
        lines.append(f"{quoted(skill)} [label={quoted(fill(skill, 20))}" + (', color="#1e3a8a", fillcolor="#dbeafe"];' if task else "];"))
    for first, then in edges:
        lines.append(f"{quoted(first)} -> {quoted(then)};")
    subprocess.run(["dot", "-Tsvg", "-o", str(HERE / "dag.svg")], input="\n".join(lines + ["}"]), text=True, check=True)


if __name__ == "__main__":
    main()
