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


def main():
    text = (HERE / "DAG.md").read_text()
    skills = {name: task.strip("`") for name, _, task in rows(text, "Skills")}
    if len(skills) != len(rows(text, "Skills")):
        raise SystemExit("Two skills have the same name.")
    edges = {(first, then): status for first, then, _, status in rows(text, "Edges")}
    if len(edges) != len(rows(text, "Edges")):
        raise SystemExit("An edge is listed twice.")

    unknown = {skill for edge in edges for skill in edge} - skills.keys()
    if unknown:
        raise SystemExit(f"Not in the table of skills: {sorted(unknown)}")
    if set(edges.values()) - {"draft", "proved"}:
        raise SystemExit("The status of an edge is draft or proved.")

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

    print(f"{len(skills)} skills, {len(edges)} edges, {len(tasks)} tasks covered by name.")
    if not which("dot"):
        print("The DAG is fine. The diagram is not redrawn, because Graphviz's dot is not installed.")
        return

    def quoted(string):
        return json.dumps(string, ensure_ascii=False)

    lines = [
        "digraph mastery {",
        'graph [rankdir=TB, bgcolor="#f8fafc", pad=0.3, nodesep=0.25, ranksep=0.6, labelloc=t, fontname="DejaVu Sans", '
        'fontsize=16, label="Arrows point from a skill to one that is learned after it. Blue skills complete a task. '
        'Dashed arrows are draft judgments, and solid ones are proved."];',
        'node [shape=box, style="rounded,filled", fontname="DejaVu Sans", fontsize=12, color="#94a3b8", '
        'fontcolor="#172554", fillcolor=white];',
        'edge [color="#64748b", arrowsize=0.65];',
    ]
    for skill, task in skills.items():
        lines.append(f"{quoted(skill)} [label={quoted(fill(skill, 20))}" + (', color="#1e3a8a", fillcolor="#dbeafe"];' if task else "];"))
    for (first, then), status in edges.items():
        lines.append(f"{quoted(first)} -> {quoted(then)} [style={'solid' if status == 'proved' else 'dashed'}];")
    subprocess.run(["dot", "-Tsvg", "-o", str(HERE / "dag.svg")], input="\n".join(lines + ["}"]), text=True, check=True)


if __name__ == "__main__":
    main()
