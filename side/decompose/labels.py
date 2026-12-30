"""Plain names for the drawing. The groups are recognized by what they contain."""
from decompose import helpers

ASKED = {
    "add": "adding", "subtract": "subtracting", "multiply": "long multiplication", "divide": "long division",
    "compare": "comparing", "worth": "place value", "round": "rounding", "value": "evaluating expressions", "single": "evaluating expressions",
    "product": "evaluating expressions", "term": "evaluating expressions", "whole": "evaluating expressions",
    "prime": "is it prime?", "gcd": "greatest common divisor", "lcm": "least common multiple", "factors": "listing factors",
    "reduce": "lowest terms", "comparefractions": "comparing fractions", "addfractions": "adding fractions",
    "subtractfractions": "subtracting fractions", "scale": "fraction times a number", "toimproper": "mixed to improper",
    "tomixed": "improper to mixed", "todecimal": "fraction to decimal", "fromdecimal": "decimal to fraction",
    "comparedecimals": "comparing decimals", "along": "multiplying by one digit", "strip": "leaving out zeros in front",
}
FOUND = [  # a group that contains these is given this name
    ({"judge", "next"}, "one digit of a quotient"), ({"reduce", "multiply"}, "common bottom, then lowest terms"),
    ({"verdict", "divide"}, "trying one divisor"), ({"found", "divide"}, "trying one factor"),
    ({"column", "over", "used"}, "setting up columns"),
]


def find(prog):
    out = dict(ASKED)
    for n, r in helpers(prog).items():
        for inside, label in FOUND:
            if n.startswith("group") and inside <= {i.rel for i in r.body}:
                out[n] = label
    return out
