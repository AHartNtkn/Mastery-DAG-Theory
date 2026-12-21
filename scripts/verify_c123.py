#!/usr/bin/env python3
"""Reproduce the C1/C2/C3a audit with deterministic JSON on stdout.

Set PYTHONDONTWRITEBYTECODE=1 and PYTHONHASHSEED before startup.
Timings go to stderr so the two complete reports can be compared.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from itertools import chain, islice
from pathlib import Path
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag.c123 import c1, c2, c3a


DRAFT_SHA256 = "88675e9119e97c0253a2c7b5795df49d00790594b64abc502bde39b21aefb55e"
DRAFT_ADD_LAYOUTS = {
    "000": ((61, 6, 600, 20), 12064, 1892792, 109),
    "001": ((58, 4, 400, 20), 8704, 1877652, 106),
    "010": ((58, 4, 400, 20), 8704, 1877652, 107),
    "011": ((64, 6, 600, 20), 12160, 1902792, 109),
    "100": ((64, 6, 600, 20), 12160, 1902792, 109),
    "101": ((58, 4, 400, 20), 8704, 1877652, 107),
    "110": ((58, 4, 400, 20), 8704, 1877652, 106),
    "111": ((61, 6, 600, 20), 12064, 1892792, 109),
}
DRAFT_ADD_RUNS = {
    2: ((10000, 7, 95, 898282, 20450, 9450), (5050, 7, 106, 489685, 13070, 2025)),
    3: (
        (1000000, 10, 128, 122096332, 2545400, 1444500),
        (500500, 10, 145, 64999435, 1551395, 445500),
    ),
}
DRAFT_PRIME = {
    "RR": ((14, 2, 100, 2), 2144, 10, 1000),
    "RQ": ((15, 3, 66, 7), 1744, 11, 1091),
    "RE": ((16, 3, 56, 7), 1616, 12, 1127),
    "QR": ((15, 3, 80, 8), 1984, 11, 1091),
    "QQ": ((16, 4, 60, 8), 1728, 12, 1182),
    "QE": ((17, 4, 54, 9), 1680, 13, 1163),
}


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def phase(name, start):
    print(f"{name}: {perf_counter() - start:.3f}s", file=sys.stderr, flush=True)


def mask_name(layout):
    return "".join(str(int(bit)) for bit in layout.mask)


def round_trip(image):
    decoded = c2.Image.from_bytes(image.canonical_bytes)
    require(decoded.canonical_bytes == image.canonical_bytes, "encoded image round trip")
    require(len(decoded.canonical_bytes) * 8 == image.bits, "image bit count")
    return decoded


def rejects(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("invalid C2 image or calibration was accepted")


def verify_machine():
    """Exercise C2 behavior beyond the two fitted instruction schedules."""
    start = perf_counter()
    op, reg, lit, ins = c2.Op, c2.Reg, c2.Lit, c2.ins
    raw = c1.render_words(20, ((3,), (4,)))
    image = c2.Image((
        ins(op.CALL, reg(15), 3),
        ins(op.STOP, reg(1)),
        ins(op.FAIL),
        ins(op.COPY, reg(14), reg(15)),
        ins(op.CALL, reg(15), 7),
        ins(op.RELABEL, reg(1), lit(9)),
        ins(op.RETURN, reg(14)),
        ins(op.ALLOC, reg(1), lit(4)),
        ins(op.RETURN, reg(15)),
    ), ())
    replay = c2.Machine(round_trip(image)).charged_replay(raw, mode=20, bound=2)
    require(replay.replay.output == (9,) and replay.replay.ticks == 8, "explicit continuations")
    require(tuple(step.pc for _, _, step in replay.steps()) == (0, 3, 4, 7, 8, 5, 6, 1),
            "charged PC and instruction trace")
    require(replay.replay.used == (20, 1, 8, image.bits), "charged resource profile")

    table = c2.Table(3, 4, (((6, 7), None, (6, 7)),))
    probe = c2.Image((
        ins(op.COPY, reg(1), lit(3)),
        ins(op.COPY, reg(2), lit(4)),
        ins(op.PROBE, 0, reg(1), reg(2), reg(2), reg(1)),
        ins(op.PROBE, 0, reg(1), lit(4), reg(3), reg(4)),
        ins(op.COPY, reg(5), lit(3)),
        ins(op.PROBE, 0, reg(5), lit(5), reg(3), reg(4)),
        ins(op.ALLOC, reg(0), reg(2)),
        ins(op.STOP, reg(0)),
    ), (table,))
    require(probe.counts == (8, 1, 4, 1), "holes, even padding, and pair interning")
    result = c2.Machine(round_trip(probe)).run(raw, trace=True)
    require(result.output == (6,) and result.ticks == 8, "probe reads before writing")
    require([event[-1] for event in result.probes] == [(6, 7), None, None],
            "one tick for an out-of-range cue and a hole")
    require(result.trace[3].registers[3:5] == result.trace[5].registers[3:5],
            "both misses write the same pair")
    rejects(lambda: c2.Image((ins(op.JUMP, 1),), ()))
    rejects(lambda: c2.Image((ins(op.STOP, reg(16)),), ()))
    rejects(lambda: c2.Table(0, 0, ((None,) * 17,)))
    rejects(lambda: c2.Image((ins(op.FAIL),) * 257, ()))
    rejects(lambda: c2.Machine(image, c2.Limits(attention=19)))
    rejects(lambda: c2.Machine(image, skill_limits=c2.SkillLimits(bits=image.bits - 1)))

    loop = c2.Image((ins(op.JUMP, 0),), ())
    for cap, expected in ((c2.SkillLimits(), 10000), (None, 20000)):
        result = c2.Machine(loop, skill_limits=cap).run(raw)
        require((result.ticks, result.reason) == (expected, "tick limit"), "meter before next tick")
    fill = c2.Image((ins(op.ALLOC, reg(1), lit(2)), ins(op.JUMP, 0)), ())
    result = c2.Machine(fill).run(raw)
    require((result.paper, result.ticks, result.reason) == (192, 385, "paper limit"),
            "detached cells count, including attempted allocation tick")
    illegal = c2.Image((ins(op.LINK, reg(0), 7, lit(None)),), ())
    result = c2.Machine(illegal).run(raw, trace=True)
    require((result.ticks, result.reason, result.final_paper) == (1, "invalid paper link", ()),
            "prompt is immutable")
    phase("C2 encoding, opcodes, and resource enforcement", start)


def add_cell(tag, state, first, second, output, next_state):
    """Offline certificate in printed field order."""
    if tag == c1.ADD_MODES[0].tag:
        return first + second + state == output + 10 * next_state
    if tag == c1.ADD_MODES[1].tag:
        return second - first - state == output - 10 * next_state
    return first - second - state == output - 10 * next_state


def compare_draft(differences, name, measured, draft):
    if measured != draft:
        differences.append({"item": name, "measured": measured, "draft": draft})


def verify_search_boundaries():
    """Exercise codecs, rectangles and decision depths beyond the reference domains."""
    start = perf_counter()
    quotient = c3a.residual_quotient(((0, (4, c1.NO)), (1, (5, c1.NO)), (2, (4, c1.NO))))
    require(quotient.classes == ((0, 2), (1,)), "equal answers do not erase distinct support")

    words = ((4,), (5,), (4, 5), (5, 5))
    tag = 24
    expected = {}
    for a in words:
        for b in words:
            length = max(len(a), len(b))
            left = a + (4,) * (length - len(a))
            right = b + (4,) * (length - len(b))
            expected[a, b] = tuple(map(max, left, right))
    modes = (c3a.ChainMode(tag, (0, 1), 2),)
    acquisition = c3a.acquire_chain(
        ((tag, pair) for pair in expected), modes, (4, 5), lambda h: iter(words),
        lambda mode, pair, answer: expected[pair] == answer,
    )
    layouts = [
        layout for layout in c3a.fit_chain(acquisition, modes, (4, 5)).layouts
        if not layout.codec.reverse and layout.codec.blank == 4
    ]
    require(layouts and all(c3a.verify_chain_certificate(layout) for layout in layouts),
            "printed-order codec and local certificate")

    def accept(raw, output, answer):
        return output == answer

    workload = tuple((c1.render_words(tag, pair), output) for pair, output in expected.items())
    require(c3a.winner(c3a.rank_replays(layouts, workload, accept)) is not None,
            "printed-order reversal and symbolic padding")

    decision_cases = (
        (((4,), c1.YES),),
        (((4,), c1.NO), ((5, 4), c1.YES)),
        tuple(((a, b), c1.YES if 5 in (a, b) else c1.NO)
              for a in (4, 5) for b in (4, 5)),
    )
    for depth, rows in enumerate(decision_cases):
        fit = c3a.fit_decision(rows, tag)
        require(fit.depth == depth and len(fit.layouts) == (9 if depth == 2 else 1),
                ("generic decision layouts", depth))
        workload = tuple((c1.render_words(tag, (word,)), (answer,)) for word, answer in rows)
        require(all(summary.failure is None for summary in c3a.rank_replays(fit.layouts, workload, accept)),
                ("generic decision replay", depth))
    sparse = c3a.fit_decision((((4, 4), c1.NO), ((4, 5), c1.YES), ((5, 5), c1.YES)), tag)
    require(sparse.depth == 2 and not sparse.layouts, "unseen positions are not negative evidence")
    phase("Generic residual, printed-order and decision boundary checks", start)


def acquire_add(notation, training, modes):
    validators = {mode.tag: c1.AddVerifier(2, mode, notation) for mode in c1.ADD_MODES}
    by_input = {(p.tag, p.words): p for p in chain.from_iterable(training)}

    def accepts(tag, words, answer):
        return validators[tag].accepts_prompt(by_input[tag, words], answer)

    return c3a.acquire_chain(by_input, modes, notation.alphabet, notation.shortlex, accepts)


def add_fitting(differences):
    start = perf_counter()
    modes = tuple(
        c3a.ChainMode(mode.tag, mode.ports[:2], mode.ports[2]) for mode in c1.ADD_MODES
    )
    training = tuple(tuple(c1.add_slice(2, mode)) for mode in c1.ADD_MODES)
    acquisition = acquire_add(c1.DECIMAL, training, modes)
    report = c3a.fit_chain(acquisition, modes, c1.DECIMAL.alphabet)
    require(acquisition.solved == 20100 and len(acquisition.rows) == 10000, "Add acquisition size")
    compare_draft(differences, "Add offline tests", acquisition.tests, (1000000, 171700, 171700))
    survivors = [analysis for analysis in report.codecs if analysis.failed_word is None]
    require(len(report.codecs) == 20 and len(survivors) == 1, "Add codec round trips")
    fit = survivors[0]
    require(fit.codec.reverse and fit.codec.blank == 0, "Add traversal and blank")
    cut_counts = tuple((cut.prefix_count, len(cut.classes)) for cut in fit.cuts)
    edge_counts = tuple(map(len, fit.edges))
    compare_draft(differences, "Add cut counts", cut_counts, ((1, 1), (100, 2), (10000, 2), (10000, 1)))
    compare_draft(differences, "Add edge counts", edge_counts, (100, 200, 2))
    require(fit.cut_bound_rejections == (1,), "one-state cut bound")
    require(Counter(outcome for _, outcome in fit.assignment_outcomes) == {"conflict": 3, "fitted": 1},
            "all two-state labellings")
    require(tuple(map(mask_name, report.layouts)) == tuple(DRAFT_ADD_LAYOUTS), "eight masks")
    workload = []
    for group, mode in zip(training, c1.ADD_MODES, strict=True):
        verifier = c1.AddVerifier(2, mode)
        workload.extend((prompt.raw, verifier.expected(prompt)) for prompt in group)
    replays = c3a.rank_replays(report.layouts, workload, lambda raw, output, expected: output == expected)
    scores = {}
    for replay in replays:
        layout = replay.layout
        mask = mask_name(layout)
        require(replay.failure is None, ("training coverage", mask, replay))
        require(c3a.verify_chain_certificate(layout, add_cell, acquisition=acquisition),
                ("cut and cell certificate", mask))
        score = layout.image.counts, layout.image.bits, replay.total_ticks, replay.peak_t
        compare_draft(differences, f"Add mask {mask}", score, DRAFT_ADD_LAYOUTS[mask])
        scores[mask] = score

    winner = c3a.winner(replays).layout
    require(mask_name(winner) == "001" and winner.image.bits == 8704, "frozen Add winner")
    frozen = round_trip(winner.image)
    for prompt in (training[0][0], training[1][-1], training[2][-1]):
        require(c2.Machine(winner.image).run(prompt.raw, trace=True)
                == c2.Machine(frozen).run(prompt.raw, trace=True), "binary replay round trip")
    phase("Add discovery and training replay", start)

    start = perf_counter()
    control = c1.DecimalFormat(digits=tuple(reversed(range(10))))
    renamed_training = tuple(tuple(c1.add_slice(2, mode, control)) for mode in c1.ADD_MODES)
    renamed_acquisition = acquire_add(control, renamed_training, modes)
    renamed = c3a.fit_chain(renamed_acquisition, modes, control.alphabet)
    require(tuple(map(mask_name, renamed.layouts)) == tuple(DRAFT_ADD_LAYOUTS), "renamed layouts")
    renamed_winner = renamed.layouts[1]
    require(renamed_winner.codec.reverse and renamed_winner.codec.blank == 9, "renamed blank")
    conjugated = {
        (tag, state, 9 - a, 9 - b): (9 - output, next_state)
        for tag, state, a, b, (output, next_state) in winner.logical_cells()
    }
    require(
        conjugated == {
            (tag, state, a, b): pair
            for tag, state, a, b, pair in renamed_winner.logical_cells()
        } and len(conjugated) == 600,
        "all directional cells conjugate",
    )
    require(c3a.verify_chain_certificate(
        renamed_winner,
        lambda tag, q, a, b, u, r: add_cell(tag, q, 9 - a, 9 - b, 9 - u, r),
        acquisition=renamed_acquisition,
    ), "conjugated cells with unchanged states")
    machine = c2.Machine(renamed_winner.image)
    for group, mode in zip(renamed_training, c1.ADD_MODES, strict=True):
        verifier = c1.AddVerifier(2, mode, control)
        for prompt in group:
            result = machine.run(prompt.raw)
            require(verifier.accepts_prompt(prompt, result.output), ("renamed replay", prompt.words))
    phase("Symbol-renaming control", start)
    return winner, frozen, {
        "layouts": scores,
        "acquisition_tests": acquisition.tests,
        "cut_counts": cut_counts,
        "edge_counts": edge_counts,
        "canonical_image_sha256": frozen.sha256,
        "draft_json_sha256": DRAFT_SHA256,
        "renamed_blank": renamed_winner.codec.blank,
        "renamed_logical_cells": len(conjugated),
    }


def add_replay(layout, image, width, differences):
    machine = c2.Machine(image)
    sites = {pc: state for pc, tags, state in layout.probe_sites}
    results = []
    physical_positions = set()
    for mode_index, mode in enumerate(c1.ADD_MODES):
        start = perf_counter()
        verifier = c1.AddVerifier(width, mode)
        by_state = Counter()
        positions = set()
        state_one_positions = set()
        paper_peak = tick_peak = total_ticks = count = 0
        for prompt in c1.add_slice(width, mode):
            result = machine.run(prompt.raw, profile=True)
            answer = result.output
            if not verifier.accepts_prompt(prompt, answer):
                raise AssertionError(("C1 Add coverage", width, mode_index, prompt.words, answer))
            first, second = prompt.words
            m, n = len(first), len(second)
            k = max(m, n)
            if len(result.probes) != k + 1:
                raise AssertionError(("emission count", prompt.words, result.probes))
            state = 0
            state_one = 0
            for i, (pc, table, a, b, pair) in enumerate(result.probes):
                first_cue = first[-1 - i] if i < m else 0
                second_cue = second[-1 - i] if i < n else 0
                if mode_index == 0:
                    arithmetic = first_cue + second_cue + state
                    next_state = int(arithmetic >= 10)
                elif mode_index == 1:
                    arithmetic = second_cue - first_cue - state
                    next_state = int(arithmetic < 0)
                else:
                    arithmetic = first_cue - second_cue - state
                    next_state = int(arithmetic < 0)
                    first_cue, second_cue = second_cue, first_cue
                if (sites[pc], a, b, pair) != (
                    state, first_cue, second_cue, (arithmetic % 10, next_state)
                ):
                    raise AssertionError(("Add probe", width, mode_index, prompt.words, result.probes))
                positions.add((table, a, b))
                if state:
                    state_one_positions.add((a, b))
                state_one += state
                state = next_state
            if state:
                raise AssertionError(("Add terminal state", prompt.words, state))
            j = k + 1 if mode_index else state_one
            trim = 6 * (k + 1 - len(answer)) + (4 if answer == (0,) else 2)
            expected_ticks = (5 if mode_index == 0 else 6) + 5 + 10 * (m + n) + 12 * (k + 1) + j + trim
            expected_paper = m + n + k + 1
            if (result.paper, result.ticks) != (expected_paper, expected_ticks):
                raise AssertionError(("Add cost", width, mode_index, prompt.words, result, expected_paper, expected_ticks))
            by_state[0] += k + 1 - state_one
            by_state[1] += state_one
            count += 1
            total_ticks += result.ticks
            paper_peak = max(paper_peak, result.paper)
            tick_peak = max(tick_peak, result.ticks)
        row = count, paper_peak, tick_peak, total_ticks, by_state[0], by_state[1]
        expected = DRAFT_ADD_RUNS[width][min(mode_index, 1)]
        require(count == expected[0], ("Add slice cardinality", width, mode_index, count))
        compare_draft(differences, f"Add width {width} mode {mode_index}", row, expected)
        if mode_index:
            require(len(state_one_positions) == (45 if width == 2 else 100),
                    ("inverse state-one coverage", width, mode_index))
        results.append({
            "mode": mode_index, "stats": row, "physical_positions": len(positions),
            "state_one_positions": len(state_one_positions),
        })
        physical_positions.update(positions)
        phase(f"Add width {width} mode {mode_index}, {count:,} accepted and cost-checked", start)
    if width == 3:
        require(len(physical_positions) == 400, "all frozen table cells exercised")
    return {"modes": results, "physical_positions": len(physical_positions)}


def prime_data(bound):
    verifier = c1.PrimeVerifier(bound)
    prompts = tuple(c1.prime_slice(bound))
    by_word = {prompt.words[0]: prompt for prompt in prompts}
    rows = c3a.acquire_decision(
        by_word, lambda word, answer: verifier.accepts_prompt(by_word[word], (answer,)),
    )
    return prompts, rows


def prime_fitting(differences):
    start = perf_counter()
    prompts, rows = prime_data(100)
    report = c3a.fit_decision(rows, c1.PRIME_TAG)
    require(report.depth == 2 and report.key_count == 100, "Prime prefix depth and key count")
    row_classes, col_classes = report.classes
    require(len(row_classes.symbols) == 6 and len(col_classes.symbols) == 5, "Prime axis classes")
    require(all(value is None for value in row_classes.constants)
            and col_classes.symbols[-1] == (0, 2, 4, 5, 6, 8)
            and col_classes.constants == (None, None, None, None, c1.NO), "Prime constant class")
    require(tuple("".join(layout.axes) for layout in report.layouts) == tuple(DRAFT_PRIME), "Prime axes")
    validator = c1.PrimeVerifier(100)
    workload = tuple((prompt.raw, validator.expected(prompt)) for prompt in prompts)
    replays = c3a.rank_replays(report.layouts, workload, lambda raw, output, expected: output == expected)
    scores = {}
    for replay in replays:
        layout = replay.layout
        axes = "".join(layout.axes)
        require(replay.failure is None and replay.correct == 101, ("Prime coverage", axes, replay))
        require(c3a.verify_decision_certificate(layout), ("Prime local certificate", axes))
        machine = c2.Machine(round_trip(layout.image))
        votes = Counter()
        lookup = Counter()
        for prompt in prompts:
            result = machine.run(prompt.raw, profile=True, submission=True)
            require(validator.accepts(prompt.raw, result.submission), ("Prime C1 replay", axes, prompt))
            require(result.paper == 1, ("Prime paper", axes, prompt))
            votes[result.output[0]] += 1
            for pc, table, a, b, pair in result.probes:
                require(pair is not None, ("Prime miss", axes, prompt))
                if pc == layout.final_probe_pc:
                    lookup[table, a, b] += 1
        require(votes == {c1.NO: 76, c1.YES: 25}, ("Prime decisions", axes, votes))
        score = layout.image.counts, layout.image.bits, replay.peak_t, replay.total_ticks
        compare_draft(differences, f"Prime {axes}", score, DRAFT_PRIME[axes])
        scores[axes] = {"score": score, "binary_probes": sum(lookup.values()), "binary_positions": len(lookup)}
    require(scores["RR"]["binary_probes"] == 91, "Prime RR binary probes")
    require(scores["RE"]["binary_probes"] == scores["RE"]["binary_positions"] == 36, "Prime RE residual")
    sweep = {}
    for budget, expected in ((32768, "RR"), (1800, "RQ"), (1650, "RE"), (1600, None)):
        fitting = c3a.rank_replays(
            report.layouts, workload, lambda raw, output, answer: output == answer, budget=budget,
        )
        pick = c3a.winner(fitting, budget)
        axes = None if pick is None else "".join(pick.layout.axes)
        require(axes == expected, ("Prime budget winner", budget, axes))
        sweep[budget] = axes
    for bound in range(102):
        _, slice_rows = prime_data(bound)
        fit = c3a.fit_decision(slice_rows, c1.PRIME_TAG)
        require((fit.depth is None) == (bound == 101), ("Prime horizon", bound, fit.depth))
    require(not fit.layouts and fit.conflict == ((1, 0), (1, 0, 1)), "Prime horizon witness")
    phase("Prime layouts, budget sweep, and horizon", start)
    return report.layouts, {"layouts": scores, "sweep": sweep, "first_failed_horizon": 101}


def firewall(image, prime_layouts):
    begin = perf_counter()
    machine = c2.Machine(image)
    counts = {}
    for width in (2, 3):
        start = perf_counter()
        eligible_count = malformed_count = 0
        for mode in c1.ADD_MODES:
            verifier = c1.AddVerifier(width, mode)
            cases = c1.add_slice(width, mode)
            if width == 3:
                # Starting at ordinal zero in every mode, take every 997th prompt.
                cases = islice(cases, 0, None, 997)
            for prompt in cases:
                c1.firewall_pair(
                    machine, prompt.raw, eligible=verifier.eligible,
                    accepts=verifier.accepts, expected=verifier.expected_raw,
                )
                eligible_count += 1
            for trial in c1.malformed_add(width, mode):
                require(not verifier.eligible(trial.raw), ("Add malformed fixture", trial.name))
                c1.firewall_pair(
                    machine, trial.raw, eligible=verifier.eligible,
                    accepts=verifier.accepts, expected=verifier.expected_raw,
                )
                malformed_count += 1
        require((eligible_count, malformed_count) == (20100 if width == 2 else 2010, 21),
                ("Add firewall count", width, eligible_count, malformed_count))
        counts[f"add_width_{width}"] = eligible_count, malformed_count
        phase(f"Add width {width} firewall, {eligible_count + malformed_count:,} pairs", start)

    start = perf_counter()
    verifier = c1.PrimeVerifier(100)
    eligible_count = malformed_count = 0
    for decision in prime_layouts:
        machine = c2.Machine(decision.image)
        for prompt in c1.prime_slice(100):
            c1.firewall_pair(
                machine, prompt.raw, eligible=verifier.eligible,
                accepts=verifier.accepts, expected=verifier.expected_raw,
            )
            eligible_count += 1
        for trial in c1.malformed_prime(100):
            require(not verifier.eligible(trial.raw), ("Prime malformed fixture", trial.name))
            c1.firewall_pair(
                machine, trial.raw, eligible=verifier.eligible,
                accepts=verifier.accepts, expected=verifier.expected_raw,
            )
            malformed_count += 1
    require((eligible_count, malformed_count) == (606, 42), "Prime firewall count")
    counts["prime"] = eligible_count, malformed_count
    phase(f"Prime firewall, {eligible_count + malformed_count:,} pairs", start)
    phase("Firewall total", begin)
    return counts


def main():
    if not sys.dont_write_bytecode:
        raise SystemExit("Run with PYTHONDONTWRITEBYTECODE=1.")
    begin = perf_counter()
    verify_machine()
    verify_search_boundaries()
    differences = []
    winner, frozen, add = add_fitting(differences)
    prime_layouts, prime = prime_fitting(differences)
    counts = firewall(frozen, prime_layouts)
    add["width_2"] = add_replay(winner, frozen, 2, differences)
    add["width_3"] = add_replay(winner, frozen, 3, differences)
    print(json.dumps({
        "add": add,
        "prime": prime,
        "firewall": counts,
        "draft_numeric_differences": differences,
    }, indent=2, sort_keys=True))
    phase("Complete verification", begin)


if __name__ == "__main__":
    main()
