#!/usr/bin/env python3
"""Run the R1b Revision 4 paired experiment and write replayable trace data."""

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
from mastery_dag.r01.model import Format, Test, TheoryTest, eq, fun, var
from mastery_dag.r01.primitive import Action, Handle, InvalidAction, Kernel
from mastery_dag.r01.replay import start, verify
from mastery_dag.r01.sleep import serial, sleep
from mastery_dag.r01.trace_io import dumps, loads
from mastery_dag.r01.wake import CAP, wake
from verify_r1a import verify_plan


def encode(obj):
    return dumps(obj)


def digest(obj):
    return sha256(encode(obj).encode()).hexdigest()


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


def record(run):
    counts = Counter(event for _, event, _, _ in run.ledger.log)
    by_m = Counter((m, a) for _, m, a, _ in run.attempts)
    return {
        "stop": run.stop,
        "ticks": run.ledger.ticks,
        "raw": sum(run.raw.values()),
        "raw_actions": dict(run.raw),
        "proposals": counts["proposal"],
        "chart_rows": counts["chart"],
        "focus_attempts": counts["focus"],
        "competitors": {f"{m}/{a}": n for (m, a), n in sorted(by_m.items())},
        "calls": len(run.calls),
        "expanded": sum(run.expanded.values()),
        "expanded_actions": dict(run.expanded),
        "slice": len(run.certificate.vertices) if run.certificate else None,
        "slice_calls": [len(vertices) for _, vertices in run.checked_calls],
        "depths": dict(run.depths),
        "binders": dict(Counter(v.depth for v in run.kernel.vertices if v.action.op == "law"
                                and any(getattr(out, "kind", None) == "name" for out in v.outputs))),
        "work": run.work,
        "seconds": run.seconds,
        "verification_seconds": run.verification_seconds,
        "answers": serial(run.answers),
        "fingerprint": digest(trace_data(run)),
    }


def trace_data(run):
    return (run.stop, tuple(run.ledger.log), run.kernel.sources, tuple(run.kernel.vertices),
            run.attempts, run.calls, run.checked_calls, run.certificate, run.answers)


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


def experiment(name, args, directory):
    presentation, training, held_out = DOMAINS[name]()
    corpus, rows = [], {}

    def run_one(label, request, raw, library):
        run = wake(presentation, request, raw, library, seconds=args.wake_seconds)
        observations(run.kernel, request, presentation, raw)
        if run.certificate:
            verify(presentation, request, raw, run.certificate)
        summary = record(run)
        (directory / f"{name}-{label}.trace.json").write_text(encode(trace_data(run)) + "\n")
        print(json.dumps({"domain": name, "prompt": label, **summary}, sort_keys=True), flush=True)
        rows[label] = summary
        return run

    for label, request, raw in training:
        run = run_one(label, request, raw, ())
        if run.certificate:
            corpus.append((presentation, request, raw, run.certificate))
    learned = sleep(corpus, seconds=args.sleep_seconds, memory=args.trace_memory)
    if learned.completed:
        assert verify_plan(corpus, learned.plan, learned.certificates, learned.aligned) == (
            learned.price.setup, learned.price.replay, learned.price.occurrences, learned.price.reserves)
    training_result = {
        "domain": name,
        "sleep": {
            "counts": learned.counts,
            "completed_local_search": learned.completed,
            "raw_j_ticks": learned.raw_j,
            "j_ticks": learned.j,
            "setup_ticks": learned.setup,
            "corpus_replay_ticks": learned.replay,
            "seconds": learned.seconds,
            "peak_traced_bytes": learned.peak_bytes,
            "sites": serial(learned.sites),
            "prerequisites": learned.edges,
            "rounds": [{"uses": len(pack), "actions": m, "p": p, "g": g,
                        "outer_first": outer, "j_ticks": int(16 * j)}
                       for pack, m, p, g, outer, j in learned.rounds],
            "skills": [{"actions": len(s.steps), "p": s.p, "g": s.g,
                        "ports": s.ports, "slots": s.slots, "probes": s.probes,
                        "ops": [a.op if a.op != "law" else presentation.theory.laws[a.args[0]].label
                                for a, _ in s.steps]} for s in learned.library],
            "fingerprint": digest((learned.plan, learned.certificates, learned.raw_j, learned.j)),
        },
    }
    if args.count_cuts:
        training_result["sleep"]["fixed_slice_counts"] = [
            fixed_slice_counts(cert) for _, _, _, cert in corpus]
    print(json.dumps(training_result, sort_keys=True), flush=True)
    (directory / f"{name}-sleep.json").write_text(encode((learned.library, learned.sites)) + "\n")
    _, request, raw = held_out
    primitive = run_one("primitive", request, raw, ())
    trained = run_one("learned", request, raw, learned.library)
    if args.check_caps:
        for run, library in ((primitive, ()), (trained, learned.library)):
            if run.stop == "checked":
                ticks = run.ledger.ticks
                below = wake(presentation, request, raw, library, cap=ticks - 1,
                             seconds=args.wake_seconds)
                at = wake(presentation, request, raw, library, cap=ticks,
                          seconds=args.wake_seconds)
                assert below.stop == "exhausted"
                assert digest(trace_data(run)) == digest(trace_data(at))
                verify(presentation, request, raw, at.certificate)
    coverage = ranges(primitive, trained)
    print(json.dumps({"domain": name, "cap_ranges": coverage,
                      "zero_verdict_channels": True, "cap_boundaries_rerun": args.check_caps}), flush=True)
    return {"wake": rows, **training_result, "cap_ranges": coverage}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--domain", action="append", choices=tuple(DOMAINS))
    parser.add_argument("--trace-dir", type=Path)
    parser.add_argument("--wake-seconds", type=float, default=120)
    parser.add_argument("--sleep-seconds", type=float, default=120)
    parser.add_argument("--trace-memory", action="store_true", help="measure Sleep allocation peak")
    parser.add_argument("--check-caps", action="store_true", help="rerun both sides of each success threshold")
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
    summary = {}
    previous = json.loads(args.compare.read_text()) if args.compare else None
    for name in args.domain or DOMAINS:
        result = experiment(name, args, directory)
        if previous:
            before = previous[name]
            assert result["sleep"]["fingerprint"] == before["sleep"]["fingerprint"], name
            assert result["sleep"]["rounds"] == before["sleep"]["rounds"], name
            assert {k: v["fingerprint"] for k, v in result["wake"].items()} == {
                k: v["fingerprint"] for k, v in before["wake"].items()}, name
            assert result["cap_ranges"] == before["cap_ranges"], name
            print(f"{name}: identical ordered events, certificates, selected library and cap ranges",
                  flush=True)
        summary[name] = result
    (directory / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(f"Trace data and summary: {directory}", flush=True)
    return int(any(not v["sleep"]["completed_local_search"]
                   or any(r["stop"] == "wall limit" for r in v["wake"].values())
                   for v in summary.values()))


if __name__ == "__main__":
    raise SystemExit(main())
