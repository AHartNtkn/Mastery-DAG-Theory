"""Compare teaching orders for I9 witness G. Run PYTHONPATH=src python -m scripts.compare_i9_edits."""

from mastery_dag.i9 import Invalid, Prices, Problem, run, verify
from scripts.verify_i9 import cases, witness_g


def main():
    # GU computes adjacent XORs. GV copies the input down a row, then calls GU.
    data = cases()
    requests, definitions = witness_g(data)
    proposals = [
        ("Independent", set()),
        ("GU → GV", {("GU", "GV")}),
        ("GV → GU", {("GV", "GU")}),
    ]
    for prices in (Prices(c=11, gamma=100), Prices()):
        problem = Problem(requests, prices=prices)
        print(f"Load threshold {prices.c}, excess load price {prices.gamma}")
        for label, edges in proposals:
            try:
                score, _, _, peaks = verify(problem, definitions, set(requests), edges)
            except Invalid:
                print(f"  {label}: rejected")
                continue
            print(f"  {label}: J={score}, GU peak={peaks['GU']}, GV peak={peaks['GV']}")

    # Orders and prices do not affect execution. Replay the fixed library once.
    count = 0
    for root in requests:
        for question in data[root][1]:
            run(problem, definitions, root, question)
            count += 1
    print(f"Fixed library passed all {count} held-out sheets.")


if __name__ == "__main__":
    main()
