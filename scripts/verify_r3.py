#!/usr/bin/env python3
"""Run the R3 Stage 2 verification suite on cold and conditional inputs."""

import argparse
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

from mastery_dag.r01.domains import DOMAINS
from mastery_dag.r01.model import Constructor, Format, Law, Presentation, PublicType
from mastery_dag.r01.model import Representation, Request, Theory, eq, fun, var
from mastery_dag.r01.r3_solvers import branch_and_bound, compare_feasible_families
from mastery_dag.r01.r3_solvers import cp_sat, direct_oracle, verify_certificate
from mastery_dag.r01.reintegrated import (
    Case, Manifest, Prompt, Settings, Task, construct_r0, verify_construction,
)


def trace(run):
    return (run.stop, tuple(run.ledger.log), run.attempts, run.calls, run.skips,
            tuple(run.kernel.vertices), run.certificate)


def signatures(compilation, certificate):
    d = compilation.dictionary
    evidence = tuple((key, evaluation.cost,
                      tuple((route.choices, trace(route.run), route.checkpoints)
                            for route in evaluation.runs))
                     for key, evaluation in compilation.evaluations.items())
    payload = (d.ids, d.plan, d.certificates, d.sites, compilation.cuts,
               tuple(trace(run) for run in d.training), evidence, certificate)
    return sha256(repr(payload).encode()).hexdigest()


def compare_solvers(rows, certificate):
    exhaustive = direct_oracle(rows)
    sat = cp_sat(rows)
    family = compare_feasible_families(rows)
    assert certificate.winner == sat == exhaustive == min(family, default=None)
    return exhaustive, len(family)


UNSPECIFIED = object()


def finish(label, compiled, certificate, winner, count, expected):
    assert expected is UNSPECIFIED or (winner[:6] if winner else None) == expected, (label, winner)
    print(f"{label}  key={winner}  feasible={count}  sha256={signatures(compiled, certificate)}",
          flush=True)
    return winner


def solve(label, rebuild, expected=UNSPECIFIED):
    compiled = rebuild()
    certificate = branch_and_bound(compiled.rows)
    winner, count = compare_solvers(compiled.rows, certificate)

    def regenerated_rows():
        fresh = rebuild()
        assert signatures(fresh, certificate) == signatures(compiled, certificate)
        return fresh.rows

    assert verify_certificate(certificate, regenerated_rows) == winner
    return finish(label, compiled, certificate, winner, count, expected)


def solve_cold(label, manifest, expected=UNSPECIFIED):
    result = construct_r0(manifest)
    winner, count = compare_solvers(result.compilation.rows, result.certificate)
    assert verify_construction(result) == winner
    finish(label, result.compilation, result.certificate, winner, count, expected)
    return result.compilation


def two_switches():
    sorts = ("X", "Y")
    functions, constructors, laws, requests = {}, {}, [], []
    for sort in sorts:
        a, b = (fun(sort + letter, sort) for letter in "ab")
        flip = sort + "f"
        functions.update({a.symbol: ((), sort), b.symbol: ((), sort), flip: ((sort,), sort)})
        constructors.update({c.symbol: Constructor(c.symbol, sort, (), c) for c in (a, b)})
        x, y = var("x", sort), var("y", sort)

        def twice(t):
            return fun(flip, sort, fun(flip, sort, t))

        laws.append(Law(flip, (x,), (), (), (eq(twice(x), x),)))
        requests.append(Request((), (), (("y", Format(sort)),), (), (eq(y, twice(a)),)))
    return Presentation(Theory(sorts, functions, {}, tuple(laws)),
                        Representation({s: PublicType(s) for s in sorts}, constructors),
                        tuple(requests))


def check_switches():
    p = two_switches()
    training = tuple((req, (), 3) for req in p.requests)

    def manifest(bounds, mode):
        tasks = tuple(Task((Case(Prompt(p, q, ()), 200, mode=mode),), bound)
                      for q, bound in zip(p.requests, bounds))
        return Manifest(p, training, tasks, Settings(112), discovery_cap=126)

    best = solve_cold("Switches best-branch", manifest((34, 34), "best"),
                      (294, 2, 0, 224, 68, 0))
    d = best.dictionary
    assert d.source == "cold" and len(d.ids) == 2
    assert all(run.stop == "checked" and run.ledger.ticks == 126
               and len(run.certificate.vertices) == 6 for run in d.training)
    rounds = (d.learned.raw_j, *(row[-1] * 16 for row in d.learned.rounds))
    assert rounds == (576, 475, 380) and d.learned.j == 380, rounds
    assert tuple((skill.p, skill.g) for skill in d.library) == ((0, 0), (0, 0))
    pairs = tuple(tuple(best.evaluations[V, q, 0].cost for q in range(2)) for V in range(4))
    assert pairs == ((126, 126), (33, 161), (161, 33), (34, 34)), pairs
    solve_cold("Switches 33/33", manifest((33, 33), "best"), None)
    committed = solve_cold("Switches committed 34/34", manifest((34, 34), "committed"), None)
    assert tuple(committed.evaluations[3, q, 0].cost for q in range(2)) == (34, 64)
    print(f"Switches cold ticks=126  Sleep={rounds}  best={pairs}  committed XY=(34, 64)", flush=True)


def check_manifests():
    profiles = {
        "words": (1215, (2019, 1, 0, 832, 1186, 0), (7802, 8432, 1186, 1215)),
        "decimal": (135371, (45884, 1, 0, 480, 45403, 0), (135161, 135371)),
        "geometry": (3037, (3406, 1, 0, 368, 3037, 0), (3350, 3037)),
    }
    for name, domain in DOMAINS.items():
        p, training, (_, request, raw) = domain()
        bound, expected_key, expected_costs = profiles[name]
        prompts = (Prompt(p, request, raw),)
        if name == "decimal":
            # Both lift variants tie in Sleep. The canonical winner is worse on
            # held-out transfer, so include the two familiar inputs in this profile.
            prompts += tuple(Prompt(p, q, r) for _, q, r in training)
        cases = tuple(Case(prompt, 1 << 20, Fraction(1, len(prompts))) for prompt in prompts)
        training_rows = tuple((q, r, 1) for _, q, r in training)
        manifest = Manifest(p, training_rows, (Task(cases, bound),), Settings(4096))
        compiled = solve_cold(name, manifest, expected_key)
        d = compiled.dictionary
        assert d.source == "cold" and all(run.stop == "checked" for run in d.training)
        costs = tuple(compiled.evaluations[V, 0, 0].cost for V in range(d.full + 1))
        assert costs == expected_costs
        print(f"{name}  training={tuple(run.ledger.ticks for run in d.training)}  "
              f"Sleep={d.learned.raw_j, d.learned.j}  held-out={costs}", flush=True)
        if name == "decimal":
            familiar = tuple(tuple(compiled.evaluations[V, 0, x].cost for x in (1, 2))
                             for V in range(d.full + 1))
            assert familiar == ((3301, 3301), (419, 419))
            held_out = Case(prompts[0], 6353)
            solve_cold("decimal held-out 6353", Manifest(p, training_rows,
                       (Task((held_out,), 6353),), Settings(4096)), None)


def worker():
    from r3_euclid_checks import check_r2b, check_r2c
    from r3_peer_checks import check_peer

    check_switches()
    check_r2b(solve)
    check_peer()
    check_r2c()
    check_manifests()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--single-seed", action="store_true", help="run at the current hash seed")
    args = parser.parse_args()
    if args.single_seed:
        worker()
        return
    outputs = []
    for seed in ("42", "17"):
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED=seed)
        print(f"PYTHONHASHSEED={seed}", flush=True)
        with subprocess.Popen([sys.executable, str(Path(__file__).resolve()), "--single-seed"],
                              stdout=subprocess.PIPE, text=True, env=env) as proc:
            lines = []
            for line in proc.stdout:
                print(line, end="", flush=True)
                lines.append(line)
            if proc.wait():
                raise SystemExit(f"R3 verification failed at hash seed {seed}")
            outputs.append(lines)
    assert outputs[0] == outputs[1], "hash seeds changed R3 evidence"
    print("R3 verification passed with identical evidence at hash seeds 42 and 17.")


if __name__ == "__main__":
    main()
