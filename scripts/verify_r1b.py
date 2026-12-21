#!/usr/bin/env python3
"""Verify Revision 6 Wake, its paired experiment and the separate nested call."""

import argparse
from collections import Counter
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import mkdtemp

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag.r01.cut_count import fixed_slice_counts
from mastery_dag.r01.domains import DOMAINS
from mastery_dag.r01.model import Format, Term, Test, TheoryTest, eq, fun, resources, var
from mastery_dag.r01.primitive import Action, Handle, InvalidAction, Kernel
from mastery_dag.r01.replay import start, verify
from mastery_dag.r01.skills import expansion, kind, receipts, trials
from mastery_dag.r01.sleep import serial, sleep
from mastery_dag.r01.trace_io import dumps, loads
from mastery_dag.r01.wake import CAP, wake
from verify_r1a import geometry_corpus, verify_geometry_goals, verify_plan


def digest(obj):
    return sha256(dumps(obj).encode()).hexdigest()


def observations(kernel, request, presentation, raw):
    if request.inputs:
        symbol, fmt = request.inputs[0]
        sort = presentation.representation.types[fmt.type].value
        left = var(symbol, sort)
        right = next((fun(name, sort) for name, sig in sorted(presentation.theory.functions.items())
                      if sig == ((), sort)), left)
    else:
        left, right = request.names[:2]
    altered = replace(
        request,
        inputs=tuple((k, Format(f.type, (Test("exists"),))) for k, f in request.inputs),
        outputs=tuple((k, Format(f.type, (Test("exists"),))) for k, f in request.outputs),
        goals=(),
        requirements=(TheoryTest((), (eq(left, right),)),),
    )
    candidate = start(presentation, altered, raw)
    assert candidate.sources == kernel.sources
    for vertex in kernel.vertices:
        assert candidate.apply(vertex.action) == vertex
    for action in (Action("admit", ()), Action("normalize", ()), Action("answer", ()),
                   Action("entails", ()), Action("format", ()),
                   Action("read", (Handle(10**9, "unobtained"),))):
        errors = []
        for subject in (kernel.fork(), candidate.fork()):
            try:
                subject.apply(action)
            except InvalidAction as error:
                errors.append(str(error))
        assert len(errors) == 2 and errors[0] == errors[1]
    assert Kernel.operations == {
        "read", "follow", "form", "emit", "define", "law", "refl", "sym", "trans", "cong", "subst"}


def binder_depths(vertices):
    return Counter(v.depth for v in vertices if v.action.op == "law"
                   and any(isinstance(obj, Term) and obj.kind == "name" for obj in v.outputs))


def replay_call(sample, vertices, begin, skill, ports, imports, terms):
    """Check the recorded call against an independently replayed entry prefix."""
    prefix = start(*sample)
    for vertex in vertices[:begin]:
        assert prefix.apply(vertex.action) == vertex
    assert set(terms) == set(range(len(skill.slots)))
    trial = next((trial for trial in trials(skill, prefix, ports, receipts(prefix))
                  if tuple(actual for _, actual in trial.ports) == ports and trial.imports == imports
                  and all(terms[i] == term for i, term in trial.slots.items())), None)
    assert trial is not None
    mapping = trial.mapping(terms)
    assert all(terms[i].sort == sort and resources(terms[i]) == mapping.support(support)
               for i, (sort, support) in enumerate(skill.slots))
    replayed, mapping = expansion(skill, prefix, trial, terms)
    assert replayed.vertices[begin:] == vertices[begin:begin + len(skill.steps)]
    return mapping


def audit_wake(run, presentation, request, raw, library):
    observations(run.kernel, request, presentation, raw)
    assert (run.certificate is not None) == (run.stop == "checked")
    if run.certificate is not None:
        verify(presentation, request, raw, run.certificate)
    vertices = run.kernel.vertices
    assert Counter(v.action.op for v in vertices) == run.raw + run.expanded
    assert all(depth <= 2 for depth in binder_depths(vertices))
    assert run.work.get("depth_skips", 0) == len(run.skips)

    attempts = iter(run.attempts)
    selected_imports = {}
    balance = 0
    pending = None
    for cumulative, event, debit, data in run.ledger.log:
        if event == "focus":
            assert pending is None
            tier, focus, source = data
            bucket = tuple(sorted(map(kind, focus)))
            compatible = tuple(i for i, skill in enumerate(library) if skill.bucket == bucket)
            assert compatible and debit == 24 + sum(library[i].p + library[i].g for i in compatible)
            pending = tier, focus, source, compatible
        elif event == "guards":
            tier, focus, source, compatible, passing, selected = next(attempts)
            assert pending == (tier, focus, source, compatible) and data == (tier, focus)
            assert debit == len(passing) == len(set(passing)) and set(passing) <= set(compatible)
            if selected is not None:
                key, imports = selected
                assert key[0] in passing and key not in selected_imports
                selected_imports[key] = imports
            pending = None
        else:
            assert pending is None and event in {"raw", "proposal", "chart"}
            assert debit == (16 if event == "raw" else 1)
        balance += debit
        assert balance == cumulative <= run.ledger.cap
    assert pending is None or run.stop == "exhausted"
    assert balance == run.ledger.ticks and next(attempts, None) is None
    assert selected_imports.keys() == {key for key, _ in run.calls}
    sample = (presentation, request, raw)
    for (i, binding), indices in run.calls:
        skill = library[i]
        assert indices == tuple(range(indices[0], indices[0] + len(skill.steps)))
        ports, terms = binding
        replay_call(sample, vertices, indices[0], skill, ports,
                    selected_imports[i, binding], dict(terms))


def record(run):
    counts = Counter(event for _, event, _, _ in run.ledger.log)
    spend = Counter()
    for _, event, debit, _ in run.ledger.log:
        spend[event] += debit
    by_m = Counter((len(bucket), len(passing)) for _, _, _, bucket, passing, _ in run.attempts)
    return {
        "stop": run.stop,
        "ticks": run.ledger.ticks,
        "raw": sum(run.raw.values()),
        "raw_actions": dict(run.raw),
        "proposals": counts["proposal"],
        "chart_rows": counts["chart"],
        "focus_attempts": counts["focus"],
        "focus_ticks": spend["focus"],
        "passing_guards": spend["guards"],
        "competitors": {f"{m}/{a}": n for (m, a), n in sorted(by_m.items())},
        "calls": len(run.calls),
        "expanded": sum(run.expanded.values()),
        "expanded_actions": dict(run.expanded),
        "slice": len(run.certificate.vertices) if run.certificate else None,
        "slice_calls": [len(vertices) for _, vertices in run.checked_calls],
        "depths": dict(run.depths),
        "binders": dict(binder_depths(run.kernel.vertices)),
        "depth_skips": len(run.skips),
        "work": run.work,
        "seconds": run.seconds,
        "verification_seconds": run.verification_seconds,
        "answers": serial(run.answers),
        "fingerprint": digest(trace_data(run)),
    }


def trace_data(run):
    return (run.stop, tuple(run.ledger.log), run.kernel.sources, tuple(run.kernel.vertices),
            run.attempts, run.calls, run.checked_calls, run.certificate, run.answers, run.skips)


def ranges(primitive, learned):
    # Deadlines are not abstract stopping events. A timeout only certifies the
    # paid prefix over the integer caps it actually reached.
    known = min(*(r.ledger.ticks if r.stop == "wall limit" else CAP for r in (primitive, learned)),
                CAP)
    result = []
    thresholds = [r.ledger.ticks if r.stop == "checked" else CAP + 1 for r in (primitive, learned)]
    points = sorted({0, known + 1, *(t for t in thresholds if t <= known)})
    for lo, end in zip(points, points[1:]):
        p, l = (lo >= threshold for threshold in thresholds)
        result.append([lo, end - 1, "both" if p and l else "primitive" if p else "learned" if l else "neither"])
    if known < CAP:
        result.append([known + 1, CAP, "unresolved"])
    return result


def run_prompt(name, label, presentation, request, raw, library, args, directory):
    run = wake(presentation, request, raw, library, seconds=args.wake_seconds)
    audit_wake(run, presentation, request, raw, library)
    summary = record(run)
    (directory / f"{name}-{label}.trace.json").write_text(dumps(trace_data(run)) + "\n")
    if args.check_caps and run.stop == "checked":
        ticks = run.ledger.ticks
        below = wake(presentation, request, raw, library, cap=ticks - 1,
                     seconds=args.wake_seconds)
        at = wake(presentation, request, raw, library, cap=ticks,
                  seconds=args.wake_seconds)
        audit_wake(below, presentation, request, raw, library)
        audit_wake(at, presentation, request, raw, library)
        assert below.stop == "exhausted" and at.stop == "checked", (name, label)
        assert below.ledger.log == run.ledger.log[:len(below.ledger.log)], (name, label)
        assert below.kernel.vertices == run.kernel.vertices[:len(below.kernel.vertices)], (name, label)
        at_fingerprint = digest(trace_data(at))
        assert at_fingerprint == summary["fingerprint"], (name, label)
        summary["cap_boundary"] = {
            "checked": ticks,
            "exhausted": ticks - 1,
            "checked_fingerprint": at_fingerprint,
            "exhausted_fingerprint": digest(trace_data(below)),
        }
        (directory / f"{name}-{label}.below.trace.json").write_text(dumps(trace_data(below)) + "\n")
    print(json.dumps({"experiment": name, "prompt": label, **summary}, sort_keys=True), flush=True)
    return run, summary


def train(name, presentation, corpus, args, directory):
    learned = sleep(corpus, seconds=args.sleep_seconds, memory=args.trace_memory)
    assert verify_plan(corpus, learned.plan, learned.certificates, learned.aligned) == (
        learned.price.setup, learned.price.replay, learned.price.occurrences, learned.price.reserves)
    rounds = tuple((pack, m, p, g, outer, int(16 * j))
                   for pack, m, p, g, outer, j in learned.rounds)
    training_result = {
        "domain": name,
        "sleep": {
            "counts": learned.counts,
            "completed_local_search": learned.completed,
            "training_slice_sizes": [len(sample[3].vertices) for sample in corpus],
            "raw_j_ticks": learned.raw_j,
            "j_ticks": learned.j,
            "setup_ticks": learned.setup,
            "corpus_replay_ticks": learned.replay,
            "seconds": learned.seconds,
            "peak_traced_bytes": learned.peak_bytes,
            "sites": serial(learned.sites),
            "prerequisites": learned.edges,
            "rounds": [{"uses": len(pack), "actions": m, "p": p, "g": g,
                        "outer_first": outer, "j_ticks": j} for pack, m, p, g, outer, j in rounds],
            "skills": [{"actions": len(s.steps), "p": s.p, "g": s.g,
                        "ports": s.ports, "slots": s.slots, "imports": len(s.imports),
                        "probes": s.probes, "nested": [(offset, callee) for offset, callee, *_ in s.calls],
                        "ops": [a.op if a.op != "law" else presentation.theory.laws[a.args[0]].label
                                for a, _ in s.steps]} for s in learned.library],
            "fingerprint": digest((learned.plan, learned.certificates, learned.sinks, rounds)),
        },
    }
    if args.count_cuts:
        training_result["sleep"]["fixed_slice_counts"] = [
            fixed_slice_counts(sample[3]) for sample in corpus]
    print(json.dumps(training_result, sort_keys=True), flush=True)
    (directory / f"{name}-sleep.json").write_text(dumps((learned.library, learned.sites)) + "\n")
    return learned, training_result["sleep"]


def experiment(name, args, directory):
    presentation, training, held_out = DOMAINS[name]()
    corpus, rows = [], {}

    def run_one(label, request, raw, library):
        run, rows[label] = run_prompt(name, label, presentation, request, raw, library, args, directory)
        return run

    for label, request, raw in training:
        run = run_one(label, request, raw, ())
        if run.certificate is not None:
            corpus.append((presentation, request, raw, run.certificate))
    learned, training_result = train(name, presentation, corpus, args, directory)
    _, request, raw = held_out
    primitive = run_one("primitive", request, raw, ())
    trained = run_one("learned", request, raw, learned.library)
    coverage = ranges(primitive, trained)
    print(json.dumps({"domain": name, "cap_ranges": coverage,
                      "zero_verdict_channels": True}, sort_keys=True), flush=True)
    return {"wake": rows, "sleep": training_result, "cap_ranges": coverage,
            "zero_verdict_channels": True}


def nested_dispatch(args, directory):
    name = "nested_geometry"
    presentation, _, (label, request, raw) = DOMAINS["geometry"]()
    corpus, _ = geometry_corpus()
    learned, training_result = train(name, presentation, corpus, args, directory)
    assert learned.completed
    for i, (certificate, sinks) in enumerate(zip(learned.certificates, learned.sinks, strict=True)):
        verify_geometry_goals((*corpus[i][:3], certificate, sinks),
                              presentation.requests[int(i > 0)])
    assert tuple(len(skill.steps) for skill in learned.library) == (12, 23)
    assert learned.edges == ((0, 1),)

    run, summary = run_prompt(name, label, presentation, request, raw, learned.library,
                              args, directory)
    assert run.stop == "checked" and len(run.calls) == 1
    ((skill, binding), indices), = run.calls
    assert skill == 1 and len(indices) == sum(run.expanded.values()) == 23
    assert indices == tuple(range(indices[0], indices[0] + 23))
    expansion = tuple(run.kernel.vertices[i] for i in indices)
    assert binder_depths(expansion) == {1: 1, 2: 1}
    assert run.checked_calls == run.calls
    sample = (presentation, request, raw)
    imports = next(selected[1] for _, _, _, _, _, selected in run.attempts if selected is not None)
    call_ports, call_terms = binding
    mapping = replay_call(sample, run.kernel.vertices, indices[0], learned.library[skill],
                          call_ports, imports, dict(call_terms))
    for offset, child, ports, imports, terms in learned.library[skill].calls:
        child_ports, child_imports, child_terms = mapping.map((ports, imports, terms))
        replay_call(sample, run.kernel.vertices, indices[0] + offset, learned.library[child],
                    child_ports, child_imports, dict(enumerate(child_terms)))
    return {"wake": {label: summary}, "sleep": training_result, "zero_verdict_channels": True}


def stable(value):
    if isinstance(value, dict):
        return {key: stable(item) for key, item in value.items()
                if key not in {"seconds", "verification_seconds", "peak_traced_bytes"}}
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--domain", action="append", choices=tuple(DOMAINS))
    parser.add_argument("--trace-dir", type=Path)
    parser.add_argument("--wake-seconds", type=float, default=120)
    parser.add_argument("--sleep-seconds", type=float, default=120)
    parser.add_argument("--trace-memory", action="store_true", help="measure Sleep allocation peak")
    parser.add_argument("--check-caps", action="store_true", help="rerun each success at its first cap and below")
    parser.add_argument("--count-cuts", action="store_true",
                        help="also count all cuts and single inference blocks of fixed slices")
    parser.add_argument("--compare", type=Path, help="check exact event fingerprints against a prior summary")
    parser.add_argument("--replay", type=Path, help="independently replay a saved successful Wake trace")
    parser.add_argument("--prompt", help="manifest label to use with --replay")
    args = parser.parse_args()
    if args.replay:
        if len(args.domain or ()) != 1 or not args.prompt:
            parser.error("--replay requires one --domain and the manifest --prompt")
        presentation, training, held_out = DOMAINS[args.domain[0]]()
        prompts = {label: (req, raw) for label, req, raw in (*training, held_out)}
        if args.prompt not in prompts:
            parser.error(f"--prompt must be one of {', '.join(prompts)}")
        request, raw = prompts[args.prompt]
        certificate = loads(args.replay.read_text())[7]
        if certificate is None:
            parser.error("trace has no checked certificate")
        kernel, _ = verify(presentation, request, raw, certificate)
        print(f"Independently verified {len(kernel.vertices)} primitive vertices.")
        if args.count_cuts:
            print(json.dumps(fixed_slice_counts(certificate), sort_keys=True))
        return 0
    directory = args.trace_dir or Path(mkdtemp(prefix="r1b-"))
    directory.mkdir(parents=True, exist_ok=True)
    domains = args.domain or DOMAINS
    summary = {name: experiment(name, args, directory) for name in domains}
    if "geometry" in domains:
        summary["nested_geometry"] = nested_dispatch(args, directory)
    if args.compare:
        previous = json.loads(args.compare.read_text())
        for name, result in summary.items():
            assert json.dumps(stable(result), sort_keys=True) == json.dumps(
                stable(previous[name]), sort_keys=True), name
            print(f"{name}: identical ordered traces, certificates, Sleep plan and cap checks", flush=True)
    (directory / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(f"Trace data and summary: {directory}", flush=True)
    return int(any(not v["sleep"]["completed_local_search"]
                   or any(r["stop"] != "checked" for r in v["wake"].values())
                   for v in summary.values()))


if __name__ == "__main__":
    raise SystemExit(main())
