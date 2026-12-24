"""Verify the audited C3d fit, charged production replay and faithful C5 solve."""

import sys
from collections import Counter
from dataclasses import replace
from functools import partial
from itertools import product
from time import perf_counter

from mastery_dag.c123 import c1, c2, c5
from reference_grade4 import c3d, grade4_c1 as grade4


ADD, SUB = grade4.ADD_TAG, grade4.SUBTRACT_TAG
DIVREM, EXACT = grade4.DIVIDE_REMAINDER, grade4.EXACT_DIVIDE
MULTCOMP, MIXED = grade4.MULTIPLICATIVE_COMPARISON, grade4.IMPROPER_TO_MIXED
PRICED = {"Add": ADD, "Sub": SUB, "DivRem": DIVREM, "ExactDiv": EXACT,
          "ImproperToMixed": MIXED}
EXTRA = {
    DIVREM: ((100, 3), (169, 1), (170, 1), (9_999_999, 1),
             (9_999_999, 9_999_999), (1_000_000, 9_999_999)),
    EXACT: ((9_999_999, 1),),
    MULTCOMP: ((9_999_999, 1),),
    MIXED: ((1000, 1), (1000, 1000)),
}


def verify_fit(fit, benchmarks):
    reserved = {pair for tasks in (benchmarks, c3d.DIVISION_REQUESTS)
                for pairs in tasks.values() for pair in pairs}
    expected = []
    for n, d in product(range(31), range(1, 10)):
        spelling = str(n)
        if all((int(spelling[:end]), d) not in reserved for end in range(1, len(spelling) + 1)):
            expected.append((n, d))
    assert len(expected) == 267 and fit.training == tuple(expected)
    assert (3, 5) in reserved and (30, 5) not in reserved and (30, 5) not in fit.training
    stats = fit.stats
    assert (stats.first_trials, stats.cyclic, stats.first_matches, stats.second_trials,
            stats.second_checks, stats.fold_trials, stats.fold_checks) == (
                88, 30, 1, 440, 1304, 2116, 4194,
            )

    notation = fit.notation
    blank, one = notation.digits[:2]
    assert fit.codec.reverse and fit.codec.blank == blank
    assert len(fit.tables) == 4
    for index, table in enumerate(fit.tables):
        state = index % 2
        assert (table.row_origin, table.col_origin) == (0, 0)
        assert len(table.rows) == 10 and all(len(row) == 10 for row in table.rows)
        for x, y in product(notation.alphabet, repeat=2):
            symbol, successor = table.rows[x][y]
            a, b, emitted = (notation.value((digit,)) for digit in (x, y, symbol))
            assert successor in (0, 1)
            if index < 2:
                assert a + b + state == emitted + 10 * successor
            else:
                assert b - a - state == emitted - 10 * successor

    assert len(fit.pairs) == 2
    for live, pair in enumerate(fit.pairs):
        assert (pair.driver, pair.remainder, pair.seed) == (0, 1, blank)
        assert (pair.first.operation, pair.first.live, pair.first.literal) == ("I", 1, None)
        assert (pair.second.operation, pair.second.live, pair.second.literal) == ("F", live, one)

    assert len(fit.folds) == 6
    for pair in fit.pairs:
        assert {(fold.reverse, fold.first.side, fold.first.literal,
                 fold.second.side, fold.second.literal) for fold in fit.folds if fold.pair == pair} == {
                     (False, 1, None, 1, blank),
                     (True, -1, None, 0, None),
                     (True, -1, None, -1, blank),
                 }
    assert not fit.folds[0].reverse and fit.folds[0].pair == fit.pairs[0]
    givens = notation.word(100), notation.word(3)
    for fold in fit.folds:
        assert fit.run_fold(fold, givens) == (
            notation.word(3 if fold.reverse else 33), notation.word(1),
        )

    for tag in (EXACT, MULTCOMP, MIXED):
        route = fit.routes[tag]
        if tag == MIXED:
            assert (route.paths, route.arguments, route.outputs, route.answer_tag) == (
                ((0, 0), (0, 1)), (0, 1), (2, 3, 1), grade4.MIXED,
            )
            expected_counts = 225, 1, 8, 64
        else:
            assert (route.paths, route.arguments, route.outputs, route.answer_tag) == (
                ((0,), (1,)), (1, 0), (2,), None,
            )
            expected_counts = 85, 1, 2, 4
        assert (route.rows, route.supported, route.direct_trials, route.joined_trials) == expected_counts


def training_prompts(fit):
    exact = tuple((n, d) for n, d in fit.training if n % d == 0)
    difference = tuple((n, d) for n, d in fit.training if n >= d)
    return {ADD: fit.training, SUB: difference, DIVREM: fit.training,
            EXACT: exact, MULTCOMP: exact, MIXED: difference}


def division_cost(tag, n, d, prefix):
    """Independent meter from Revision 1, before the external tick cap."""
    q, r = divmod(n, d)
    width, parameter_width = len(str(n)), len(str(d))
    quotient_width = width if prefix else len(str(q))
    dispatch = {DIVREM: 11, EXACT: 9, MULTCOMP: 10, MIXED: 19 + 7 * parameter_width}[tag]

    def trim(capacity, value):
        return 6 * (capacity - len(str(value))) + 2 + 2 * (value == 0)

    load_driver = 13 * width - 3 if prefix else 9 * width
    finish = 11 + 5 * (width + quotient_width) + trim(width, r) + trim(quotient_width, q)
    ticks = dispatch + 7 * parameter_width + 4 + load_driver + finish
    stages = (enumerate(map(int, str(q).zfill(width)), 1) if prefix else ((width, q),))
    for stage_width, successes in stages:
        attempt = 6 + (stage_width >= parameter_width) + 12 * stage_width
        attempt += 2 * min(stage_width, parameter_width)
        ticks += (successes + 1) * attempt + 12 * successes
    if not prefix:
        ticks += 11 * sum(q // 10**j for j in range(1, quotient_width)) + 3 * (quotient_width - 1)
    paper = parameter_width + 2 * width + quotient_width + (tag in (DIVREM, MIXED))
    if tag == MIXED:
        paper += parameter_width
    return ticks, paper


def replay_corpus(variants, notation, training, benchmarks):
    records = {}
    for name, linked in variants.items():
        machine = c2.Machine(linked.image)
        for tag, examples in training.items():
            required = set((*examples, *benchmarks.get(tag, ())))
            cases = dict.fromkeys((*examples, *benchmarks.get(tag, ()),
                                   *c3d.DIVISION_REQUESTS.get(tag, ()), *EXTRA.get(tag, ())))
            for n, d in cases:
                raw = c3d.division_prompt(tag, n, d, notation)
                run = machine.run(raw, submission=True)
                key = name, tag, n, d
                if tag in benchmarks:
                    ticks, paper = division_cost(tag, n, d, name == "prefix")
                    assert run.ticks == min(10_000, ticks), (key, run.ticks, ticks)
                    if ticks <= 10_000:
                        assert run.paper == paper, (key, run.paper, paper)
                    if ticks > 10_000:
                        assert (n, d) not in required and name == "single", (key, ticks)
                        assert run.reason == "tick limit" and run.submission is None, key
                        records[key] = run.ticks, run.paper, run.reason, None
                        continue
                assert run.reason is None and c3d.division_accepts(raw, run.submission, notation), (
                    key, run.reason, run.submission,
                )
                answer = run.submission
                if notation != c1.DECIMAL:
                    answer = replace(answer, labels=tuple(
                        notation.value((symbol,)) if symbol in notation.alphabet else symbol
                        for symbol in answer.labels
                    ))
                records[key] = run.ticks, run.paper, run.reason, answer
    return records


def verify_cutoffs(variants, notation, records):
    for n, d, single, prefix in (
        (999, 7, (8416, 11, None), (541, 11, None)),
        (999, 1, (10_000, 10, "tick limit"), (1431, 11, None)),
        (9_999_999, 1, (10_000, 17, "tick limit"), (4979, 23, None)),
    ):
        assert records["single", DIVREM, n, d][:3] == single
        assert records["prefix", DIVREM, n, d][:3] == prefix
    assert records["single", DIVREM, 169, 1][:3] == (9979, 11, None)
    assert records["single", DIVREM, 170, 1][:3] == (10_000, 10, "tick limit")
    machine = c2.Machine(variants["single"].image, skill_limits=None)
    for n, ticks, paper, reason in (
        (170, 10_047, 11, None),
        (340, 19_946, 11, None),
        (341, 20_000, 11, "tick limit"),
        (999, 20_000, 10, "tick limit"),
        (9_999_999, 20_000, 18, "tick limit"),
    ):
        raw = c3d.division_prompt(DIVREM, n, 1, notation)
        run = machine.run(raw, submission=True)
        assert (run.ticks, run.paper, run.reason) == (ticks, paper, reason), (n, run)
        assert (run.submission is not None and c3d.division_accepts(raw, run.submission, notation)) == (
            reason is None
        )


def verify_calls(variants, notation):
    for name, linked in variants.items():
        machine = c2.Machine(linked.image)
        for tag in (DIVREM, EXACT, MULTCOMP, MIXED):
            run = machine.run(c3d.division_prompt(tag, 12, 3, notation), trace=True)
            assert run.reason is None and all(probe[-1] is not None for probe in run.probes)
            stack = []
            calls = Counter()
            for event in run.trace:
                op = linked.image.code[event.pc].op
                if op == c2.Op.CALL:
                    callee = linked.routines[event.next_pc]
                    if callee == "DivRem":
                        assert not stack
                    if callee in ("Add", "Sub"):
                        assert stack == ["DivRem"]
                    stack.append(callee)
                    calls[callee] += 1
                elif op == c2.Op.RETURN:
                    stack.pop()
            assert not stack
            assert calls["DivRem"] == 1 and calls["Add"] == 4
            assert calls["Sub"] == (10 if name == "single" else 11)


def verify_firewall(variants, notation):
    number = notation.word
    cases = (
        (c3d.division_prompt(DIVREM, 14, 3, notation), True),
        (c3d.division_prompt(MIXED, 7, 5, notation), True),
        (c1.render_words(DIVREM, (number(14), None)), False),
        (c1.render_words(DIVREM, (number(14), (77,))), False),
        (c1.render_words(108, ()), False),
        (c1.render_words(DIVREM, (number(14), number(0))), False),
    )
    accepts = partial(c3d.division_accepts, notation=notation)
    observations = {}
    for name, linked in variants.items():
        machine = c2.Machine(linked.image, skill_limits=None)
        outcomes = []
        for raw, eligible in cases:
            run = c1.firewall_pair(machine, raw, eligible=lambda _: eligible, accepts=accepts,
                                   expected=lambda _: None)
            assert accepts(raw, run.submission) == eligible
            outcomes.append((run.ticks, run.paper, run.reason))
        observations[name] = tuple(outcomes)
    return observations


def verify_catalogue(variants, notation, training, benchmarks, records):
    workloads = {}
    accepts = partial(c3d.division_accepts, notation=notation)
    for head, tag in PRICED.items():
        cases = dict.fromkeys((*training[tag], *benchmarks.get(tag, ()),
                               *c3d.DIVISION_REQUESTS.get(tag, ())))
        if tag == DIVREM:
            del cases[999, 1]
        workloads[head] = tuple((c3d.division_prompt(tag, n, d, notation), accepts) for n, d in cases)
        assert all(records[name, tag, n, d][2] is None for name in variants for n, d in cases)
    assert tuple(map(len, workloads.values())) == (267, 225, 277, 92, 230)
    catalogue = c3d.c3d_catalogue(variants, workloads)
    expected_prices = {"single": (17199, 15399, 98380, 48221, 81903),
                       "prefix": (17199, 15399, 70483, 27472, 68605)}
    for name, prices in expected_prices.items():
        charged = {row.head: row.price for row in catalogue.rehearsals if row.atoms == {name}}
        assert tuple(charged[head] for head in PRICED) == prices
    assert catalogue.atom_bits == {"single": 12_352, "prefix": 12_480}
    assert catalogue.budget == 16_384 < sum(catalogue.atom_bits.values())

    covers = {("Add", "DivRem"), ("Sub", "DivRem"),
              ("DivRem", "ExactDiv"), ("DivRem", "ImproperToMixed")}
    order = covers | set(product(("Add", "Sub"), ("ExactDiv", "ImproperToMixed")))
    single_only = replace(catalogue, atom_bits={"single": 12_352},
                          rehearsals=tuple(row for row in catalogue.rehearsals if row.atoms == {"single"}),
                          deployments=tuple(row for row in catalogue.deployments if row.atoms == {"single"}))
    for candidates, winner, objective in ((catalogue, "prefix", 398_329),
                                          (single_only, "single", 522_217)):
        result = c5.solve_mastery_dag(candidates, faithful=True)
        assert result.status == "OPTIMAL" and result.design is not None, result
        design = result.design
        assert design.objective == result.bound == objective and design.atoms == {winner}
        assert design.skills == set(PRICED) and design.covers == covers and design.order == order
    print("C5 faithful optimum 398,329 (prefix) vs. 522,217 (single), with four covers and eight strict pairs")


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    start = perf_counter()
    benchmarks = c3d.division_benchmarks()
    assert tuple(len(benchmarks[tag]) for tag in (DIVREM, EXACT, MULTCOMP, MIXED)) == (5, 5, 5, 3)
    original = None
    for notation in (c1.DECIMAL, c1.DecimalFormat(tuple(reversed(c1.DECIMAL.digits)))):
        fit = c3d.discover_division(notation)
        verify_fit(fit, benchmarks)
        training = training_prompts(fit)
        assert tuple(map(len, training.values())) == (267, 225, 267, 85, 85, 225)
        variants = {name: c3d.link_c3d(fit, prefix=(name == "prefix")) for name in ("single", "prefix")}
        for name, linked in variants.items():
            expected_code = 172 if name == "single" else 176
            assert linked.image == c2.Image.from_bytes(linked.image.canonical_bytes)
            assert linked.image.counts == (expected_code, 4, 400, 20)
            assert linked.image.bits == 32 * (expected_code + 4) + 16 * (400 + 20)
        records = replay_corpus(variants, notation, training, benchmarks)
        verify_cutoffs(variants, notation, records)
        verify_calls(variants, notation)
        firewall = verify_firewall(variants, notation)
        if original is None:
            original = fit, variants, training, records, firewall
        else:
            assert fit.routes == original[0].routes
            for normal, renamed in zip(original[0].tables, fit.tables, strict=True):
                for a, b in product(range(10), repeat=2):
                    symbol, state = normal.rows[a][b]
                    assert renamed.rows[9 - a][9 - b] == (9 - symbol, state)
            assert records == original[3]
            assert firewall == original[4]
    print("C3d search: 267 rows, 88 first-action, 440 second-action, and 2,116 fold trials")
    print(f"C2 replay: {len(records) // 2:,} prompts per image and encoding, including all 18 benchmarks")
    print("C2 images: 12,352 / 12,480 bits. Prefix 999/1 at 1,431 ticks and 9,999,999/1 at 4,979")
    print("Digit renaming, single-step cutoffs, and six firewall pairs passed")
    assert not any(name == "ortools" or name.startswith("ortools.") for name in sys.modules)
    fit, variants, training, records, _ = original
    verify_catalogue(variants, fit.notation, training, benchmarks, records)
    print(f"Complete C3d verification ({perf_counter() - start:.3f} s)")


if __name__ == "__main__":
    main()
