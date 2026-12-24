#!/usr/bin/env python3
"""Run the Grade 4 S1 probe. Standard output is one JSON record per observation."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from multiprocessing import get_context
from multiprocessing.connection import wait
from pathlib import Path
import signal
import sys
from time import monotonic
import traceback
from urllib.parse import quote

from mastery_dag.r01.model import (
    Constructor, Format, Law, Presentation, PublicType, Representation, Request, Theory,
    eq, fun, subterms, var,
)
from mastery_dag.r01.r3_solvers import branch_and_bound, verify_certificate
from mastery_dag.r01.reintegrated import (
    Case, Settings, Task, compile_rows, conditional_plan, discover,
)
from mastery_dag.r01.replay import verify
from mastery_dag.r01.sleep import sleep
from mastery_dag.r01.task_search import Prompt
from mastery_dag.r01.trace_io import dumps
from mastery_dag.r01.wake import CAP, Wake


# This scope audit is diagnostic metadata and never enters T, R, Q, Wake or Sleep.
# I: structural symbolic contract in engine scope. II: R0 contract beyond that interface.
# III: direct positive-logic boundary. IV: verbal/contextual modeling. V: F1 diagram.
TOPIC_SCOPE = {
    "1.1.1": ("I", "Public expression syntax and a value equality."),
    "1.1.2": ("II", "Exact natural division needs a divisibility domain test; broader quotient semantics need a declared representation."),
    "1.1.3": ("IV", "Choose the arithmetic from a verbal scenario."),
    "1.1.4": ("IV", "Choose and compose operations from a verbal scenario."),
    "1.2.1": ("I", "A supplied equation supports a controlled symbolic multiplicative comparison."),
    "1.2.2": ("IV", "Interpret comparison statements before writing equations."),
    "1.2.3": ("IV", "Select the comparison and its quantities from a story."),
    "1.2.4": ("I", "Extend a pattern when the symbolic rule is supplied; the title gives no rule family."),
    "1.2.5": ("IV", "Recognition from examples alone needs a convention for intended rules; a specified symbolic family would be a different contract."),
    "2.3.1": ("II", "Digit value at a selected position of a numeral needs a positional decomposition certificate or a semantic neighborhood test."),
    "2.3.2": ("II", "The same positional contract at greater width; width alone is structurally expressible."),
    "2.3.3": ("I", "A bounded controlled number-name grammar can share the numeral's value."),
    "2.3.4": ("I", "The same controlled grammar supports the reverse conversion."),
    "2.3.5": ("I", "Positional expression syntax plus value equality in a declared width band."),
    "2.3.6": ("I", "Positional expression syntax to canonical numeral by equality."),
    "2.3.7": ("I", "Equivalent place counts with a public target grouping and value equality."),
    "2.3.8": ("I", "Additional widths or grouping targets have the same form; title gives no further guards."),
    "2.3.9": ("I", "Positive source-place count can be structural; equality and a one-unit change specify a selected regrouping."),
    "2.4.1": ("I", "Positive comparison evidence and an explicit order tag; digit strategy is not required by the goal."),
    "2.4.2": ("I", "Strict additive-gap evidence or equality can certify a three-way order tag."),
    "2.4.3": ("I", "Same comparison goal at wider digit positions; strategy discovery is unverified."),
    "2.4.4": ("II", "General variable-place rounding needs a multiple and interval certificate; fixed-scale syntax can avoid the witness."),
    "2.4.5": ("II", "Next-multiple and rounding interval evidence at a selected place."),
    "2.4.6": ("II", "Same rounding contract at a digit boundary; a 9 does not provide a carry axiom."),
    "3.5.1": ("I", "Sum equality on canonical two-digit operands."),
    "3.5.2": ("I", "Same sum equality with a three-digit operand."),
    "3.5.3": ("I", "Same sum equality on two three-digit operands."),
    "3.5.4": ("I", "Same sum equality with a five-digit width bound."),
    "3.5.5": ("I", "Same sum equality with a seven-digit width bound."),
    "3.5.6": ("I", "An extra addend is additional public expression syntax."),
    "3.5.7": ("II", "Once the estimation rule is declared, a variable-place rounding certificate uses auxiliary value evidence."),
    "3.6.1": ("II", "A natural difference on arbitrary paired fields needs a solvability requirement, such as an additive gap."),
    "3.6.2": ("I", "Positive most-significant digits and the operand widths already ensure the natural difference exists."),
    "3.6.3": ("II", "Same-width operands need a solvability test for natural outputs."),
    "3.6.4": ("II", "A five-digit maximum width does not ensure that the minuend is larger."),
    "3.6.5": ("II", "A seven-digit maximum width does not ensure that the minuend is larger."),
    "3.6.6": ("II", "Requires a specified estimation criterion, with rounding evidence and any natural difference applicability guard."),
    "4.7.1": ("I", "A stated factor pair and its product are related by a multiplication equation."),
    "4.7.2": ("III", "An exhaustive factor list needs completeness; a particular factor witness is positive."),
    "4.7.3": ("III", "Nonexistence of a nontrivial factorization is outside the direct positive fragment; compositeness has a positive witness."),
    "4.7.4": ("I", "Specified multiplier or finitely many requested initial multiples can be expressed by product equations."),
    "4.7.5": ("II", "Positive least-common-multiple certification can use a divisor and Bézout witnesses once positive inputs are specified."),
    "4.7.6": ("I", "One exhibited multiplier demonstrates both factor and multiple relations; unrestricted yes/no decisions include negative cases."),
    "4.7.7": ("II", "Divisibility plus a Bézout certificate gives a positive greatest-common-factor contract."),
    "4.8.1": ("I", "A power-of-ten product is a value equality over numerals."),
    "4.8.2": ("I", "Same product contract; efficient use of the spelling is an empirical question."),
    "4.8.3": ("I", "A stated scale supports a factored spelling with the same value."),
    "4.8.4": ("I", "Products of numerals with trailing zeros have the same multiplication contract."),
    "4.8.5": ("II", "A general repeated-sum spelling needs evidence of repeat count and equality of the repeated operands."),
    "4.8.6": ("II", "A symbolic subtraction chain needs value tests connecting consecutive steps and any natural-domain restrictions."),
    "4.8.7": ("II", "Declaring the estimation rule permits a symbolic task with rounding certificates."),
    "4.9.1": ("V", "Area-grid representation of a two-by-one-digit product."),
    "4.9.2": ("V", "Area-grid representation at greater width."),
    "4.9.3": ("I", "Symbolic product and place-value equality; no prewritten partial-product procedure."),
    "4.9.4": ("I", "Same symbolic product contract for wider multiplicands."),
    "4.9.5": ("V", "Area-grid representation with both factors two-digit."),
    "4.9.6": ("I", "Same symbolic product contract with both factors two-digit."),
    "5.10.1": ("II", "A general inverse-multiplication task returning an exact natural quotient needs divisibility admission."),
    "5.10.2": ("V", "Visual explanation of a remainder."),
    "5.10.3": ("II", "A remainder without an explicit quotient needs auxiliary quotient evidence and a bound."),
    "5.10.4": ("I", "The four quantities can be identified within a supplied, controlled division notation."),
    "5.10.5": ("II", "Euclidean identity plus a strict remainder bound expressed with an additive witness."),
    "5.10.6": ("IV", "Context decides whether to round up, discard or retain the remainder."),
    "5.10.7": ("I", "Fixed power-of-ten exact divisions can use inputs with the corresponding trailing-zero spelling."),
    "5.10.8": ("II", "Exact inverse multiplication on raw fields needs an existence test, or a remainder contract on general inputs."),
    "5.10.9": ("II", "Positional quotient computation still needs exactness admission or a bounded remainder certificate."),
    "5.10.10": ("II", "A specified estimation rule permits a symbolic task with rounding and quotient evidence."),
    "5.11.1": ("V", "Area model for two-by-one-digit division."),
    "5.11.2": ("V", "Area model with a wider dividend."),
    "5.11.3": ("V", "Further area-model continuation; no additional symbolic contract is specified."),
    "5.11.4": ("II", "Partial-quotient work can use a symbolic sum of multiples; the exact domain needs divisibility admission."),
    "5.11.5": ("II", "Partial-quotient identity with a proper remainder needs a remainder bound certificate."),
    "5.11.6": ("II", "Symbolic partial quotients at greater width retain the exactness or remainder condition."),
    "6.12.1": ("V", "Visual fraction models."),
    "6.12.2": ("V", "Number-line representation of fractions."),
    "6.12.3": ("I", "A controlled unit-fraction grammar names mathematically specified denominator values."),
    "6.12.4": ("I", "The controlled grammar can include a numerator and denominator."),
    "6.12.5": ("I", "Fraction and quotient notation can denote the same rational value with a structurally positive denominator."),
    "6.13.1": ("II", "An improper-only input class or answer needs a numerator/denominator value guard."),
    "6.13.2": ("V", "Visual mixed-number models."),
    "6.13.3": ("V", "Number-line representation of mixed numbers."),
    "6.13.4": ("II", "A canonical mixed division result needs proof that the fractional remainder is proper."),
    "6.13.5": ("II", "Improper-to-mixed identity needs a proper remainder; improper-only input may also need an admission test."),
    "6.13.6": ("II", "Natural mixed-number syntax alone cannot require a proper fractional component with variable denominator."),
    "6.14.1": ("V", "Area model supplies fraction equivalence."),
    "6.14.2": ("I", "Cross-product equality with stated or requested positive denominators; no minimum-size claim."),
    "6.14.3": ("II", "Smallest shared denominator can be certified by positive common-multiple and Bézout evidence."),
    "6.14.4": ("II", "Cross-product equality proves equivalence; primitive form additionally needs Bézout witnesses."),
    "6.15.1": ("I", "Cross-products of fractions with positive denominators admit a symbolic order tag."),
    "6.15.2": ("I", "Positive symbolic comparison to a supplied unit benchmark."),
    "6.15.3": ("I", "Positive symbolic comparison to one-half via cross-multiplication."),
    "6.15.4": ("V", "Shared-denominator comparison of visual fraction models."),
    "6.15.5": ("I", "Positive common denominator and equivalent numerators can be exhibited explicitly; no least-denominator demand."),
    "6.16.1": ("V", "Visual model for adding same-denominator fractions."),
    "6.16.2": ("I", "One shared positive denominator and numerator equality express the sum."),
    "6.16.3": ("II", "Unsigned numerator subtraction needs a solvability requirement on same-denominator inputs."),
    "6.16.4": ("IV", "Story-to-equation modeling for fraction addition."),
    "6.16.5": ("IV", "Story-to-equation modeling for fraction subtraction."),
    "6.16.6": ("V", "A visual split of a fraction into addends."),
    "6.16.7": ("I", "A specified finite additive decomposition has a symbolic equality contract."),
    "6.17.1": ("II", "Canonical mixed input and output need variable-denominator properness tests."),
    "6.17.2": ("II", "Properness and unsigned subtraction applicability need value/domain conditions."),
    "6.17.3": ("II", "Changing spellings does not remove properness and subtraction domain limits."),
    "6.17.4": ("IV", "Story-to-equation modeling for mixed-number addition."),
    "6.17.5": ("IV", "Story-to-equation modeling for mixed-number subtraction."),
    "6.18.1": ("V", "Visual multiplication of a unit fraction."),
    "6.18.2": ("V", "Visual multiplication of a general fraction."),
    "6.18.3": ("I", "General positive-denominator product via numerator equality, without requiring reduction."),
    "6.18.4": ("IV", "Story-to-equation modeling for fraction multiplication."),
    "6.18.5": ("II", "A simplest-form result requires a coprimality certificate even when an unsimplified product is easy to express."),
    "6.19.1": ("I", "Designated decimal scales can be represented by syntax with ordinary place-value meanings."),
    "6.19.2": ("V", "Decimal placement on a number line."),
    "6.19.3": ("I", "Compare scaled values from fixed-precision decimal spellings."),
    "6.19.4": ("I", "A power-of-ten denominator and the corresponding decimal scale are structural; arbitrary finite decimal representability needs a test."),
    "6.19.5": ("II", "General mixed input needs properness and, at a fixed requested precision, a representability condition."),
    "6.19.6": ("I", "Power-of-ten output denominator can follow the public notation; requesting lowest terms adds a coprimality test."),
    "6.19.7": ("II", "General mixed spelling requires properness or an equivalent remainder certificate."),
    "6.19.8": ("I", "Sums of decimal fractions have a value-equality contract via stated decimal scales."),
    "7.20.1": ("I", "Controlled length-unit labels and conversion definitions; selecting an appropriate unit in a scenario is contextual."),
    "7.20.2": ("I", "Controlled mass-unit labels and conversion definitions."),
    "7.20.3": ("I", "Controlled time-unit labels and conversion definitions."),
    "7.20.4": ("I", "Controlled volume-unit labels and conversion definitions."),
    "7.20.5": ("I", "Metric length conversion is equality of quantities under stated unit meanings."),
    "7.20.6": ("I", "Customary length conversion with supplied unit semantics."),
    "7.20.7": ("I", "Volume conversion with supplied unit semantics."),
    "7.20.8": ("I", "Mass conversion with supplied unit semantics."),
    "7.20.9": ("I", "Duration conversion with supplied unit semantics."),
    "7.21.1": ("V", "Constructing and reading a line plot."),
    "7.21.2": ("V", "Line plots with fractional values."),
    "7.22.1": ("V", "Recognize geometric objects in the depicted setting; symbolic type declarations would be a separate contract."),
    "7.22.2": ("V", "Identification and measurement of depicted angles."),
    "7.22.3": ("V", "Circle-based representation of angles; symbolic turn-to-degree conversion would fit a quantity equality."),
    "7.22.4": ("V", "Protractor diagram and instrument reading."),
    "7.22.5": ("I", "For given degree measures the named classes have positive equality definitions."),
    "7.22.6": ("I", "For given degree measures the three named open intervals have positive order definitions."),
    "7.22.7": ("V", "Sort figures using their depicted angle properties."),
    "7.22.8": ("I", "Add supplied degree measures as scalar quantities."),
    "7.22.9": ("II", "Symbolic missing-measure problems can use angle equations and admissibility bounds; diagram-based instances are V."),
    "7.22.10": ("V", "Recognition of line relations in figures; a supplied symbolic line theory would be a separate contract."),
    "7.22.11": ("V", "Rectangle modeling uses a diagrammatic representation."),
}


def audit_topics(syllabus):
    """Join the local E3 inventory with one explicit scope judgment per topic."""
    import re

    pattern = re.compile(r"^- `(\d+\.\d+\.\d+)` · (.+)$", re.MULTILINE)
    inventory = pattern.findall(syllabus.read_text(encoding="utf-8"))
    identifiers = [identifier for identifier, _ in inventory]
    expected_units = (9, 15, 13, 20, 16, 45, 22)
    unit_counts = tuple(
        sum(identifier.startswith(f"{unit}.") for identifier in identifiers)
        for unit in range(1, 8)
    )
    if len(identifiers) != len(set(identifiers)) or unit_counts != expected_units:
        raise ValueError("E3 topic inventory has duplicate IDs or unexpected unit counts")
    if set(identifiers) != TOPIC_SCOPE.keys():
        raise ValueError("E3 topic inventory and scope audit IDs differ")
    return [
        {"id": identifier, "unit": int(identifier.split(".")[0]), "topic": title,
         "class": TOPIC_SCOPE[identifier][0], "reason": TOPIC_SCOPE[identifier][1]}
        for identifier, title in inventory
    ]


def audit_totals(topics):
    """Return a complete unit-by-class count, including zero cells."""
    from collections import Counter

    units = range(1, 8)
    scope_classes = ("I", "II", "III", "IV", "V")
    counts = Counter((row["unit"], row["class"]) for row in topics)
    result = {
        str(unit): {category: counts[unit, category] for category in scope_classes}
        for unit in units
    }
    result["total"] = {
        category: sum(counts[unit, category] for unit in units)
        for category in scope_classes
    }
    return result


def emit(row):
    print(json.dumps(row, ensure_ascii=False, sort_keys=True, default=str), flush=True)


def worker(pipe, fn, args):
    begun = monotonic()
    try:
        result = fn(*args)
    except Exception as error:
        result = {
            "stop": "error",
            "exception": type(error).__name__,
            "cause": str(error),
            "traceback": traceback.format_exc(),
            "seconds": monotonic() - begun,
        }, None
    try:
        pipe.send(result)
    finally:
        pipe.close()


def bounded(jobs, concurrency):
    """Run each job in a fresh fork with a hard wall deadline."""
    context = get_context("fork")
    pending = iter(jobs)
    active = {}
    try:
        while True:
            while len(active) < concurrency:
                job = next(pending, None)
                if job is None:
                    break
                index, fn, args, seconds = job
                read, write = context.Pipe(duplex=False)
                process = context.Process(target=worker, args=(write, fn, args))
                begun = monotonic()
                process.start()
                write.close()
                active[read] = (index, process, begun, seconds)
            if not active:
                return
            remaining = min(begun + seconds for _, _, begun, seconds in active.values()) - monotonic()
            ready = wait(active, timeout=max(0, remaining))
            for read, (index, process, begun, seconds) in tuple(active.items()):
                elapsed = monotonic() - begun
                if read in ready:
                    try:
                        row, extra = read.recv()
                    except EOFError:
                        process.join(timeout=0.1)
                        row, extra = {
                            "stop": "error", "cause": f"worker exited without a result ({process.exitcode})",
                            "seconds": elapsed,
                        }, None
                elif elapsed >= seconds:
                    process.kill()
                    row, extra = {
                        "stop": "timeout", "cause": "hard wall backstop, no engine result returned",
                        "seconds": elapsed,
                    }, None
                else:
                    continue
                del active[read]
                read.close()
                process.join(timeout=0.1)
                if process.is_alive():
                    process.kill()
                    process.join()
                yield index, row, extra
    finally:
        for pipe, (_, process, _, _) in active.items():
            process.kill()
            process.join()
            pipe.close()


def tree_text(tree):
    if not tree.children:
        return str(tree.label)
    return f"{tree.label}({', '.join(map(tree_text, tree.children))})"


def scope_features(request):
    features = []
    if request.requirements:
        features.append("required theory tests")
    if request.goal_witnesses:
        features.append("existential goal witnesses")
    if any(fmt.consequences for _, fmt in request.inputs + request.outputs):
        features.append("theory tests in formats")
    return features


def stalled_chart(search):
    """Inspect the final chart after an actual stalled stop."""
    chart = search.paid_chart
    evidence = {
        "chart_sizes": [len(rows) for rows in chart.roots],
        "chart_examples": [[tree_text(r.tree) for _, r in rows[:8]] for rows in chart.roots],
    }
    if (len(search.request.outputs) == 1 and len(search.request.goals) == 1
            and search.request.goals[0].predicate == "="):
        output = search.request.outputs[0][0]
        for answer, fixed in (search.request.goals[0].args, search.request.goals[0].args[::-1]):
            if (answer.kind == "var" and answer.symbol == output
                    and all(t.kind != "var" or t.symbol != output for t in subterms(fixed))):
                target = search.graph.lookup(fixed, chart.name_env)
                evidence["grounded_target_class"] = target
                evidence["target_in_output_chart"] = any(c == target for c, _ in chart.roots[0])
    return evidence


class ExternalWakeDeadline(Exception):
    """The diagnostic wall timer interrupted an overdue production run."""


def save_wake_trace(directory, benchmark, arm, ledger, kernel, calls, checked_calls, certificate):
    filename = f"{quote(benchmark.label, safe='')}-{arm}.json"
    trace = (tuple(ledger.log), kernel.sources, tuple(kernel.vertices), tuple(calls),
             tuple(checked_calls), certificate)
    (directory / filename).write_text(dumps(trace) + "\n")
    return filename


def wake_job(benchmark, library, seconds, arm, trace_dir, interrupt_on_overrun=True):
    p, request, raw = benchmark.presentation, benchmark.request, benchmark.raw
    near_deadline = []
    interrupted = []
    search = None

    def frames(frame):
        return [
            f"{Path(where.filename).name}:{where.lineno}:{where.name}"
            for where in traceback.extract_stack(frame, limit=12)
        ]

    def sample_stack(signum, frame):
        near_deadline.extend(frames(frame))

    def interrupt(signum, frame):
        if monotonic() < begun + seconds:
            sample_stack(signum, frame)
            signal.setitimer(signal.ITIMER_REAL, max(1e-6, begun + seconds + 0.25 - monotonic()))
            return
        interrupted.extend(frames(frame))
        raise ExternalWakeDeadline

    begun = monotonic()
    signal.signal(signal.SIGALRM, interrupt if interrupt_on_overrun else sample_stack)
    signal.setitimer(signal.ITIMER_REAL, seconds * 0.9)
    try:
        # Use the object behind wake() so the probe can read the stopped chart.
        search = Wake(p, request, raw, library, cap=CAP, seconds=seconds)
        run = search.run()
    except ExternalWakeDeadline:
        row = {
            "stop": "timeout", "cause": "external interrupt after cooperative deadline",
            "seconds": monotonic() - begun,
            "near_deadline_stack": near_deadline, "interrupted_stack": interrupted,
        }
        if search is not None:
            events = Counter(event for _, event, _, _ in search.ledger.log)
            row.update(
                ticks=search.ledger.ticks, raw=sum(search.raw.values()),
                raw_actions=dict(search.raw), paid_raw_events=events["raw"],
                completed_kernel_vertices=len(search.kernel.vertices),
                partial_triggers=search.graph.work.get("partial_triggers", 0),
                work=dict(search.graph.work), chart_rows=events["chart"], proposals=events["proposal"],
                graph_terms=len(search.graph.terms), graph_classes=len(search.graph.members),
            )
            if trace_dir is not None:
                row["trace"] = save_wake_trace(trace_dir, benchmark, arm, search.ledger,
                                               search.kernel, search.calls, (), None)
        return row, None
    except ValueError as error:
        features = scope_features(request)
        if not features or str(error) != "Revision 6 requires structural formats and unquantified goals":
            raise
        return {
            "stop": "rejected", "cause": str(error), "scope_features": features,
            "ticks": 0, "raw": 0, "raw_actions": {}, "partial_triggers": 0,
            "seconds": monotonic() - begun, "slice": None, "replay": "no certificate",
        }, None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

    certificate = run.certificate
    replay = "no certificate"
    replay_seconds = None
    if certificate is not None:
        replay_start = monotonic()
        try:
            verify(p, request, raw, certificate)
        except (ValueError, KeyError) as error:
            replay = f"fail: {type(error).__name__}: {error}"
            certificate = None
        else:
            replay = "pass"
        replay_seconds = monotonic() - replay_start

    actions = Counter(v.action.op for v in run.kernel.vertices)
    if actions != run.raw + run.expanded:
        raise RuntimeError("engine action counter differs from primitive kernel")
    events = Counter(event for _, event, _, _ in run.ledger.log)
    law_actions = Counter(p.theory.laws[v.action.args[0]].label for v in run.kernel.vertices
                          if v.action.op == "law")
    causes = {
        "checked": "certificate returned",
        "exhausted": "next event would cross the tick cap",
        "stalled": "no answer recipe, new primitive row or eligible library call",
        "wall limit": "cooperative wall checkpoint",
    }
    row = {
        "stop": "timeout" if run.stop == "wall limit" else run.stop,
        "engine_stop": run.stop,
        "cause": causes.get(run.stop, run.stop),
        "ticks": run.ledger.ticks,
        "raw": sum(run.raw.values()),
        "raw_actions": dict(run.raw),
        "law_actions": dict(law_actions),
        "expanded": sum(run.expanded.values()),
        "expanded_actions": dict(run.expanded),
        "calls": len(run.calls),
        "checked_calls": len(run.checked_calls),
        "partial_triggers": run.work.get("partial_triggers", 0),
        "work": run.work,
        "graph_terms": len(search.graph.terms),
        "graph_classes": len(search.graph.members),
        "proposals": events["proposal"],
        "chart_rows": events["chart"],
        "focus_attempts": len(run.attempts),
        "slice": None if run.certificate is None else len(run.certificate.vertices),
        "seconds": run.seconds,
        "replay": replay,
        "replay_seconds": replay_seconds,
        "answers": [tree_text(tree) for tree in run.answers],
    }
    if row["stop"] == "timeout":
        row["near_deadline_stack"] = near_deadline
    elif row["stop"] == "stalled":
        row.update(stalled_chart(search))
    if trace_dir is not None:
        row["trace"] = save_wake_trace(trace_dir, benchmark, arm, run.ledger, run.kernel,
                                       run.calls, run.checked_calls, run.certificate)
    return row, certificate


def sleep_job(corpus, seconds):
    learned = sleep(corpus, seconds=seconds, memory=False)
    theory = corpus[0][0].theory
    skills = []
    for i, skill in enumerate(learned.library):
        skills.append({
            "id": i,
            "p": skill.p,
            "g": skill.g,
            "ports": skill.ports,
            "slots": skill.slots,
            "imports": [repr(item) for item in skill.imports],
            "probes": skill.probes,
            "operations": [
                theory.laws[action.args[0]].label if action.op == "law" else action.op
                for action, _ in skill.steps
            ],
            "steps": [repr(step) for step in skill.steps],
            "nested": [(offset, callee) for offset, callee, *_ in skill.calls],
        })
    return {
        "stop": "completed" if learned.completed else "timeout",
        "H": len(learned.library),
        "raw_J": learned.raw_j, "J": learned.j,
        "setup": learned.setup, "replay": learned.replay,
        "counts": learned.counts, "seconds": learned.seconds,
        "skills": skills, "edges": learned.edges,
        "occurrences": [
            {"run": i, "callee": instruction.callee, "vertices": instruction.vertices}
            for i, run in enumerate(learned.plan.runs) for instruction in run
            if instruction.callee is not None
        ],
    }, learned


def tasks_for(benchmarks):
    by_request = {}
    for benchmark in benchmarks:
        prompt = Prompt(benchmark.presentation, benchmark.request, benchmark.raw)
        by_request.setdefault(benchmark.request, []).append(prompt)
    return tuple(Task(tuple(Case(prompt, CAP, Fraction(1, len(prompts))) for prompt in prompts), CAP)
                 for prompts in by_request.values())


def table_size(size, cases):
    return {
        "H": size,
        "repertoires": 2**size,
        "planned_terminal_evaluations": cases * 2**size,
        "planned_preparation_rows": size * 3**(size - 1) if size else 0,
    }


def sizing_control(size):
    """Separate synthetic R0 theory with one independent involution per sort."""
    sorts = tuple(f"S{i}" for i in range(size))
    functions, constructors, laws, requests = {}, {}, [], []
    for sort in sorts:
        point = fun(f"{sort}_a", sort)
        symbol = f"{sort}_f"
        functions[point.symbol] = (), sort
        functions[symbol] = (sort,), sort
        constructors[point.symbol] = Constructor(point.symbol, sort, (), point)

        def twice(term):
            return fun(symbol, sort, fun(symbol, sort, term))

        x, y = var("x", sort), var("y", sort)
        laws.append(Law("involution", (x,), (), (), (eq(twice(x), x),)))
        requests.append(Request((), (), (("y", Format(sort)),), (), (eq(y, twice(point)),)))
    point = fun(f"{sorts[0]}_a", sorts[0])
    control = Request((), (), (), (), (eq(point, point),))
    presentation = Presentation(
        Theory(sorts, functions, {}, tuple(laws)),
        Representation({sort: PublicType(sort) for sort in sorts}, constructors),
        (*requests, control),
    )
    return presentation, tuple((request, (), 3) for request in requests), control


class TableDeadline(Exception):
    pass


def sizing_job(size, seconds, mib, sleep_seconds):
    """Measure the production table compiler with a deliberately cheap terminal check."""
    import resource

    presentation, training, control = sizing_control(size)
    begin = monotonic()
    dictionary = discover(presentation, training, sleep_seconds=sleep_seconds)
    discovered = len(dictionary.ids)
    if not all(run.stop == "checked" for run in dictionary.training) or discovered != size:
        raise RuntimeError(f"sizing control discovered {discovered} skills, expected {size}")
    discovery_seconds = monotonic() - begin
    task = Task((Case(Prompt(presentation, control, ()), CAP),), CAP)
    progress = {}
    stack = []

    def capture(frame):
        if frame.f_code is compile_rows.__code__:
            columns = frame.f_locals
            progress.update({name: columns.get(name) for name in ("V", "s", "M")})
            progress.update({name: len(columns.get(name, {}))
                             for name in ("evaluations", "cuts", "load", "charge")})

    def interrupt(signum, frame):
        while frame is not None:
            stack.append(frame.f_code.co_name)
            capture(frame)
            frame = frame.f_back
        raise TableDeadline

    original_limit = resource.getrlimit(resource.RLIMIT_AS)
    limit_bytes = mib * 2**20
    resource.setrlimit(resource.RLIMIT_AS, (limit_bytes, original_limit[1]))
    signal.signal(signal.SIGALRM, interrupt)
    begin = monotonic()
    signal.setitimer(signal.ITIMER_REAL, seconds)
    expected = table_size(size, 1)
    try:
        compiled = compile_rows(dictionary, (task,), Settings(4096))
        progress = {"evaluations": len(compiled.evaluations), "cuts": len(compiled.cuts)}
        if (progress["evaluations"] != expected["planned_terminal_evaluations"]
                or progress["cuts"] != expected["planned_preparation_rows"]):
            raise RuntimeError("sizing control did not produce the exact table index")
        stop = "compiled"
    except TableDeadline:
        stop = "timeout"
    except MemoryError as error:
        resource.setrlimit(resource.RLIMIT_AS, original_limit)
        trace = error.__traceback__
        while trace is not None:
            capture(trace.tb_frame)
            trace = trace.tb_next
        stop = "address space limit"
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        resource.setrlimit(resource.RLIMIT_AS, original_limit)
    return {
        **expected, "stop": stop, "compile_seconds": monotonic() - begin,
        "discovery_and_sleep_seconds": discovery_seconds, "R1a_edges": dictionary.learned.edges,
        "progress": progress, "deadline_stack": stack,
        "max_rss_MiB": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024,
    }, None


def compile_progress(frame):
    columns = frame.f_locals
    progress = {name: columns[name] for name in ("V", "q", "x", "s", "M") if name in columns}
    progress.update({name: len(columns.get(name, {}))
                     for name in ("evaluations", "cuts", "load", "charge")})
    return progress


def r3_job(corpus, learned, benchmarks, seconds):
    progress = {}
    stack = []
    phase = "checked plan"

    def set_phase(value):
        nonlocal phase
        phase = value

    def interrupt(signum, frame):
        while frame is not None:
            code = frame.f_code
            stack.append(f"{Path(code.co_filename).name}:{frame.f_lineno}:{code.co_name}")
            if code is compile_rows.__code__:
                progress["compiler"] = compile_progress(frame)
            search = frame.f_locals.get("search")
            if isinstance(search, Wake):
                progress["case_wake"] = {
                    "ticks": search.ledger.ticks, "raw_actions": dict(search.raw),
                    "partial_triggers": search.graph.work.get("partial_triggers", 0),
                    "calls": len(search.calls), "graph_terms": len(search.graph.terms),
                }
            frame = frame.f_back
        raise TableDeadline

    signal.signal(signal.SIGALRM, interrupt)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    started = monotonic()
    try:
        return compile_and_solve(corpus, learned, benchmarks, set_phase)
    except TableDeadline:
        return {
            "stop": "timeout", "cause": f"R3 wall limit during {phase}",
            "seconds": monotonic() - started, "progress": progress,
            "interrupted_stack": stack,
        }, None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

def compile_and_solve(corpus, learned, benchmarks, set_phase):
    start = monotonic()
    dictionary = conditional_plan(corpus, learned=learned)
    checked_plan_seconds = monotonic() - start
    tasks = tasks_for(benchmarks)
    settings = Settings(threshold=CAP)
    set_phase("table compilation")
    start = monotonic()
    compilation = compile_rows(dictionary, tasks, settings)
    compile_seconds = monotonic() - start
    set_phase("exact optimization")
    start = monotonic()
    certificate = branch_and_bound(compilation.rows)
    solve_seconds = monotonic() - start
    set_phase("certificate verification and fresh table compilation")
    start = monotonic()

    def regenerate():
        fresh = conditional_plan(corpus, learned=learned)
        return compile_rows(fresh, tasks, settings).rows

    winner = verify_certificate(certificate, regenerate)
    verify_seconds = monotonic() - start
    if winner != certificate.winner:
        raise RuntimeError("exact R3 certificate disagrees with regenerated prices")
    size = table_size(len(dictionary.ids), len(benchmarks))
    if (len(compilation.evaluations) != size["planned_terminal_evaluations"]
            or len(compilation.cuts) != size["planned_preparation_rows"]):
        raise RuntimeError("R3 row counts differ from the exact table index")
    return {
        **size, "status": "infeasible" if winner is None else "optimal",
        "stop": "completed",
        "source": dictionary.source,
        "canonical_to_sleep_ids": dictionary.order,
        "checked_plan_seconds": checked_plan_seconds, "compile_seconds": compile_seconds,
        "solve_seconds": solve_seconds, "verify_seconds": verify_seconds,
        "terminal_evaluations": len(compilation.evaluations),
        "preparation_rows": len(compilation.cuts),
        "feasible_repertoires": len(compilation.rows.demands),
        "winner": winner,
        "winning_sleep_skills": None if winner is None else [dictionary.order[i] for i in winner[-2]],
        "winning_sleep_edges": None if winner is None else [
            [dictionary.order[i], dictionary.order[j]] for i, j in winner[-1]
        ],
        "terminal_costs": [
            {"repertoire": mask, "profile": profile, "case": case, "ticks": result.cost}
            for (mask, profile, case), result in compilation.evaluations.items()
        ],
    }, None


def wake_records(benchmarks, library, arm, args):
    jobs = ((i, wake_job, (b, library, args.wake_seconds, arm, args.trace_dir,
                          args.interrupt_on_overrun),
             args.wake_seconds + 5) for i, b in enumerate(benchmarks))
    records = {}
    for i, row, certificate in bounded(jobs, args.jobs):
        benchmark = benchmarks[i]
        row = {"stage": arm, "family": benchmark.family, "prompt": benchmark.label,
               "held_out": benchmark.held_out, "ticks": None, "raw": None,
               "raw_actions": None, "partial_triggers": None, "slice": None,
               "replay": "no certificate", **row}
        emit(row)
        records[benchmark.label] = row, certificate
    return records


def paired(benchmark, cold, learned):
    left, right = cold["replay"] == "pass", learned["replay"] == "pass"
    wall_reach = "gain" if right and not left else "loss" if left and not right else "tie"
    tick_intervals = []
    known_through = CAP
    for row in (cold, learned):
        if row["stop"] == "timeout":
            # A successful extraction can still follow the last paid event.
            known_through = min(known_through, max(-1, (row.get("ticks") or 0) - 1))
        elif row["stop"] not in {"checked", "exhausted", "stalled", "rejected"}:
            known_through = -1
    thresholds = (cold["ticks"] if left else CAP + 1, learned["ticks"] if right else CAP + 1)
    points = sorted({0, known_through + 1, *(t for t in thresholds if t <= known_through)})
    labels = {(False, False): "neither", (True, False): "cold only",
              (False, True): "learned only", (True, True): "both"}
    for lo, hi in zip(points, points[1:]):
        tick_intervals.append((lo, hi - 1, labels[tuple(lo >= t for t in thresholds)]))
    if known_through < CAP:
        tick_intervals.append((known_through + 1, CAP, "unresolved"))
    emit({"stage": "transfer", "prompt": benchmark.label, "family": benchmark.family,
          "cold_stop": cold["stop"], "learned_stop": learned["stop"], "reach": wall_reach,
          "ticks_saved": cold["ticks"] - learned["ticks"] if left and right else None,
          "paired_tick_intervals": tick_intervals})


def presentation_groups(benchmarks):
    groups = []
    for benchmark in benchmarks:
        for group in groups:
            if benchmark.presentation == group[0].presentation:
                group.append(benchmark)
                break
        else:
            groups.append([benchmark])
    return groups


def end_to_end(benchmarks, cold, args):
    for group_index, group in enumerate(presentation_groups(benchmarks)):
        seeds = [b for b in group if not b.held_out and cold[b.label][1] is not None]
        group_name = {"group": group_index, "families": sorted({b.family for b in group})}
        if not seeds:
            emit({"stage": "sleep", **group_name, "stop": "unavailable",
                  "cause": "no independently replayed seed certificates"})
            continue

        corpus = tuple((b.presentation, b.request, b.raw, cold[b.label][1]) for b in seeds)
        jobs = [(0, sleep_job, (corpus, args.sleep_seconds), args.sleep_seconds + 5)]
        (_, result, learned), = bounded(jobs, 1)
        emit({"stage": "sleep", **group_name, "training": [b.label for b in seeds], **result})
        if learned is None:
            continue

        seeded_families = {benchmark.family for benchmark in seeds}
        held_out = [b for b in group if b.held_out and b.family in seeded_families]
        learned_runs = wake_records(held_out, learned.library, "wake2", args)
        for benchmark in held_out:
            paired(benchmark, cold[benchmark.label][0], learned_runs[benchmark.label][0])

        # The exact task family is the independently checked seed subset. The separately
        # measured holdouts remain out of this in-sample optimization.
        size = table_size(len(learned.library), len(seeds))
        common = {"stage": "r3", **group_name, **size, "tasks": [b.label for b in seeds]}
        if not learned.completed:
            emit({**common, "stop": "unavailable", "cause": "production Sleep did not finish"})
            continue
        jobs = [(0, r3_job, (corpus, learned, seeds, args.r3_seconds), args.r3_seconds + 5)]
        (_, result, _), = bounded(jobs, 1)
        emit({**common, **result})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=("audit", "wake", "all", "r3-scale"), default="all")
    parser.add_argument("--wake-seconds", type=float, default=15)
    parser.add_argument("--sleep-seconds", type=float, default=60)
    parser.add_argument("--r3-seconds", type=float, default=60)
    parser.add_argument("--scale-size", type=int, action="append",
                        help="synthetic R3 control dictionary size, repeat for multiple sizes")
    parser.add_argument("--scale-memory-mib", type=int, default=1024)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--interrupt-on-overrun", action=argparse.BooleanOptionalAction, default=True,
                        help="capture counters by interrupting Wake if it overruns its deadline")
    parser.add_argument("--family", action="append", default=[], help="repeat to select families")
    parser.add_argument("--trace-dir", type=Path, help="optional directory for complete Wake traces")
    args = parser.parse_args()
    if (min(args.wake_seconds, args.sleep_seconds, args.r3_seconds, args.jobs,
            args.scale_memory_mib, *(args.scale_size or (1,))) <= 0):
        parser.error("timeouts, job count, scale sizes and scale memory limit must be positive")
    if args.stage == "r3-scale":
        sizes = tuple(args.scale_size or (11, 12, 13))
        jobs = ((size, sizing_job, (size, args.r3_seconds, args.scale_memory_mib, args.sleep_seconds),
                 args.r3_seconds + args.sleep_seconds + 5) for size in sizes)
        for size, row, _ in bounded(jobs, 1):
            emit({"stage": "r3_scale_control", "domain": "independent involutions",
                  **table_size(size, 1), "wall_seconds": args.r3_seconds,
                  "address_space_MiB": args.scale_memory_mib, **row})
        return
    if args.stage in {"audit", "all"}:
        syllabus = (Path(__file__).resolve().parents[1] / "docs/research/responses"
                    / "E3-grade4-math-academy-syllabus.md")
        audit = audit_topics(syllabus)
        for row in audit:
            emit({"stage": "topic_audit", **row})
        emit({"stage": "topic_totals", "counts": audit_totals(audit)})
    if args.stage == "audit":
        return
    from reference_grade4.grade4_r0 import benchmarks

    cases = tuple(b for b in benchmarks() if not args.family or b.family in args.family)
    if not cases or len({b.label for b in cases}) != len(cases):
        parser.error("expected a nonempty selection with distinct prompt labels")
    if args.trace_dir is not None:
        args.trace_dir.mkdir(parents=True, exist_ok=True)
    emit({"stage": "configuration", "tick_cap": CAP, "wake_seconds": args.wake_seconds,
          "sleep_seconds": args.sleep_seconds, "r3_seconds": args.r3_seconds, "jobs": args.jobs,
          "interrupt_on_overrun": args.interrupt_on_overrun,
          "python": sys.version.split()[0], "tasks": len(cases)})
    cold = wake_records(cases, (), "cold", args)
    if args.stage == "all":
        end_to_end(cases, cold, args)


if __name__ == "__main__":
    main()
