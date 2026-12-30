"""Compare with the DAG of 32 skills that was made by hand (examples/grade4-arithmetic/DAG.md)."""
import re
from pathlib import Path

from decompose import bits, helpers

HAND = Path(__file__).parents[2] / "examples/grade4-arithmetic/DAG.md"

# Which pieces do the job of a hand-made skill: facts used in a direction, or rules for these marks.
JOB = {
    "digit sums": [("sum", (0, 1))], "column addition": ["add"], "digit differences": [("sum", (0, 2))],
    "column subtraction": ["subtract"], "times tables": [("times", (0, 1))], "multiplying by one digit": ["along"],
    "comparing whole numbers": ["compare"], "place value": ["worth"], "rounding": ["round"],
    "long multiplication": ["multiply"], "long division": ["divide"], "greatest common divisor": ["gcd"],
    "least common multiple": ["lcm"], "listing factors": ["factors"], "recognizing primes": ["prime"],
    "evaluating expressions": ["value", "single", "product", "term", "whole"], "lowest terms": ["reduce"],
    "comparing fractions": ["comparefractions"], "adding fractions": ["addfractions"],
    "subtracting fractions": ["subtractfractions"], "multiplying a fraction by a whole number": ["scale"],
    "mixed number to improper fraction": ["toimproper"], "improper fraction to mixed number": ["tomixed"],
    "fraction to decimal": ["todecimal"], "decimal to fraction": ["fromdecimal"], "comparing decimals": ["comparedecimals"],
}


def compare(W):
    prog, pieces = W["prog"], W["pieces"]
    before = W["order"][0]
    own = {}
    for skill, jobs in JOB.items():
        own[skill] = {b for b in before for j in jobs
                      if (pieces[b][:3] == ("fact", *j) if isinstance(j, tuple)
                          else pieces[b][0] == "rule" and prog.rules[pieces[b][1]].head[0].rel == j)}
        assert own[skill], skill
    # What doing the skill can take, apart from its own first steps.
    part = {a: {x for b in own[a] for x in bits(before[b]) if x not in own[a] or pieces[x][0] == "fact"} for a in own}
    made = {(a, b) for a in own for b in own
            if a != b and (part[a] < part[b] or any(before[y] & sum(1 << x for x in own[a]) for y in own[b]))}
    print("the same skill:", [(a, b) for a in own for b in own if a < b and part[a] == part[b]])
    text = HAND.read_text().split("| Learn first | Then | Why |")[1].split("\n\n")[0]
    hand = {tuple(c.strip() for c in row.strip("|").split("|")[:2]) for row in text.splitlines()[2:]}
    follow = set(hand)
    while True:
        more = {(a, d) for a, b in follow for c, d in follow if b == c} - follow
        if not more:
            break
        follow |= more
    both = {(a, b) for a, b in hand if a in own and b in own}
    print(len(hand), "arrows by hand,", len(both), "between skills that have a counterpart,",
          len(both & made), "of them found")
    for a, b in sorted(both - made):
        print("    not found:", a, "->", b)
    print("the other way round:", {(a, b) for a, b in made if (b, a) in follow} or "none")
