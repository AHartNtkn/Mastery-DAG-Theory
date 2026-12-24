"""G1 bounded program discovery from solved public graphs."""

from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from itertools import product
from collections.abc import Callable
from typing import NamedTuple

from ...c123 import c1, c2
from ..linkage import CodeRef, Module
from . import expressions as oe, incidence, loops, orbit, structure, words
from .scan import Code, L, N, O, paths, r, scan, slots, stationary_scans

EVALUATOR_CACHE = 4096


@dataclass(frozen=True, slots=True)
class Problem:
    key: object
    rows: tuple[tuple[c1.Incidence, tuple[c1.Incidence, ...]], ...]
    closed_domain: bool = False


@dataclass(frozen=True, slots=True)
class Candidate:
    key: object
    description: str
    module: Module
    dependencies: tuple['Candidate', ...]
    writes: frozenset[int]


class WordEntry(NamedTuple):
    tag: int
    arity: int
    evaluate: Callable
    writes: frozenset[int]
    ports: tuple[int | None, ...]


def _word_library(library):
    def project(evaluate):
        def word(args):
            result = evaluate(args)
            return result and result[0]
        return word

    return {name: WordEntry(item.tag, item.arity, project(item.evaluate), item.writes, item.ports)
            for name, item in library.items() if item.ports == (None,)}


def _columns(rows, *, word_limit=12):
    inputs = [paths(raw, word_limit=word_limit) for raw, _ in rows]
    outputs = [paths(answers[0], word_limit=word_limit) for _, answers in rows]
    common = sorted(set.intersection(*(set(row) for row in inputs)) - {()})
    sources = {('x', path): tuple(row[path] for row in inputs) for path in common}
    shape = None
    goals = {}
    if all(() in row for row in outputs):
        goals[()] = tuple(row[()] for row in outputs)
    elif all(row and all(len(path) == 1 for path in row) for row in outputs):
        roots = {(answers[0].labels[0], slots(answers[0], 0)) for _, answers in rows}
        if len(roots) == 1:
            shape = roots.pop()
            if shape[1] == tuple(path[0] for path in outputs[0]):
                goals = {path: tuple(row[path] for row in outputs) for path in outputs[0]}
    flat = common == [(index,) for index in range(len(common))] and all(
        slots(raw, 0) == tuple(range(len(common))) for raw, _ in rows)
    return common, sources, goals, shape, flat


def _writes(module, dependencies):
    writes = set().union(*(dep.writes for dep in dependencies))
    for instruction in module.code:
        op, args = instruction.op, instruction.args
        if op in (O.COPY, O.READ, O.FOLLOW, O.ALLOC, O.CALL):
            writes.add(args[0].index)
        elif op == O.PROBE:
            writes.update(register.index for register in args[-2:])
    return frozenset(writes)


def _scan_result(transducer, args):
    result = scan(transducer, args)
    return (result,) if result else None


def _streaming(readout, outputs, lane, pad):
    def evaluate(inputs):
        state = list(inputs)
        state[lane] = (pad,)
        accumulator = (pad,)
        for letter in inputs[lane]:
            state[lane] = loops.wordnorm(state[lane] + (letter,), pad)
            result = readout(tuple(state))
            if not result:
                return
            for output, word in zip(outputs, result):
                if isinstance(output, int):
                    state[output] = word
                else:
                    if len(word) != 1:
                        return
                    accumulator = loops.wordnorm(accumulator + word, pad)
        return tuple(state[output] if isinstance(output, int) else accumulator for output in outputs)
    return evaluate


def _closed_table(inputs, outputs):
    if any(len(word) != 1 for row in inputs for word in row):
        return
    letters = {word[0] for row in inputs for word in row}
    table = {tuple(word[0] for word in row): answer for row, answer in zip(inputs, outputs)}
    if set(table) != set(product(letters, repeat=2)) or max(map(len, outputs)) > 2:
        return
    if max(letters) - min(letters) >= 1 << 4:
        return
    blank = next(letter for letter in sorted(c1.PUBLIC.labels)
                 if all(letter not in word for word in outputs))
    code = Code()
    for register in (1, 2):
        code.path(register, 0, (register - 1,))
        code.emit(O.READ, r[register], r[register])
    descriptor = code.tab({row: word + (blank,) * (2 - len(word)) for row, word in table.items()})
    code.emit(O.PROBE, descriptor, r[1], r[2], r[3], r[4])
    code.emit(O.ALLOC, r[0], r[3])
    done = code.emit(O.EQ, r[4], L(blank), 0)
    code.emit(O.ALLOC, r[1], r[4])
    code.emit(O.LINK, r[0], N, r[1])
    code.patch(done)
    return code.done()


def synthesize(problems, certify):
    """Freeze each lower-rank library using fitting certificates (bits, ticks, paper)."""
    from . import sequences

    problems = tuple(problems)
    by_key = {problem.key: problem for problem in problems}
    results = {problem.key: [] for problem in problems}
    seen = {problem.key: set() for problem in problems}
    library = {}
    transducers = {}
    modules = {}
    primary = {}
    alternatives = {}
    exposure_keys = {}
    expression_library = {}
    expression_keys = set()
    fresh = set()

    @lru_cache(None)
    def action_parameters(name):
        rows = by_key[modules[name].key].rows
        fitted = [paths(raw, word_limit=1) for raw, _ in rows]
        return tuple(tuple(dict.fromkeys(row[(port,)][0] for row in fitted if (port,) in row))
                     for port in range(2))

    for round_number in range(6):
        extension = round_number >= 4
        pending = {}
        pending_expressions = {}
        exposed = {}
        for problem in problems:
            rows = problem.rows
            if not rows or any(not answers for _, answers in rows):
                continue
            common, sources, goals, shape, flat = _columns(rows, word_limit=None if extension else 12)
            inputs = list(zip(*sources.values()))
            outputs = list(zip(*goals.values()))
            letters = sorted({letter for columns in (sources, goals) for values in columns.values()
                              for word in values for letter in word})
            tag = rows[0][0].labels[0]
            available = library | expression_library if extension else library
            active = {name: value for name, value in available.items() if modules[name].key != problem.key}
            binary = {name: t for name, t in transducers.items()
                      if name in active and active[name].arity == 2 and t[0] < 0}
            evaluators = {}

            def publish_expression(candidate, evaluate):
                if (evaluate is None or not flat or not common or problem.key in primary
                        or problem.key in expression_keys or problem.key in pending_expressions):
                    return
                entry = WordEntry(tag, len(common), lru_cache(EVALUATOR_CACHE)(evaluate), candidate.writes,
                                  shape[1] if shape else (None,))
                pending_expressions[problem.key] = candidate.module.name, entry

            def accept(description, body, deps, evaluate=None, transducer=None, *,
                       prefer=False, expose=False, expression=False):
                if body is None:
                    return
                signature = body.code, body.tables
                if signature in seen[problem.key]:
                    if expression:
                        candidate = next((item for item in results[problem.key]
                                          if (item.module.code, item.module.tables) == signature), None)
                        if candidate is not None:
                            publish_expression(candidate, evaluate)
                    return
                seen[problem.key].add(signature)
                dependencies = tuple(modules[name] for name in sorted(deps))
                identity = sha256(repr((tag, signature)).encode()).hexdigest()
                module = Module(f'g1-{identity}', *signature)
                candidate = Candidate(problem.key, description, module, dependencies, _writes(module, dependencies))
                meters = certify(problem, candidate)
                if meters is None:
                    return
                modules[module.name] = candidate
                results[problem.key].append(candidate)
                if expression:
                    publish_expression(candidate, evaluate)
                elif evaluate is not None and (flat or transducer is not None) and (expose or problem.key not in primary):
                    ports = shape[1] if shape else (None,)
                    arity = len(common) if transducer is None else len(next(iter(transducer[3][0])))
                    cached = evaluators.setdefault(evaluate, lru_cache(EVALUATOR_CACHE)(evaluate))
                    entry = WordEntry(tag, arity, cached, candidate.writes, ports)
                    if problem.key not in primary and (problem.key not in pending or prefer):
                        pending[problem.key] = candidate, entry, transducer
                    if expose:
                        # Keep one expansion representative for the same dependency
                        # interfaces and fitting costs. The checked routes still
                        # retain their actual module identities for linked sharing.
                        key = arity, ports, frozenset(dep.key for dep in dependencies), meters
                        known = exposure_keys.setdefault(problem.key, set())
                        if key not in known:
                            known.add(key)
                            exposed.setdefault(problem.key, {})[module.name] = entry
                return candidate

            def accept_lowered(description, body, deps, lower, evaluate=None, *, expose=False, expression=False):
                accept(description, body, deps, evaluate, expose=expose, expression=expression)
                # Allocate the caller's frame for the exact body it will call.
                for name in sorted(deps):
                    for alternate, entry in alternatives.get(modules[name].key, {}).items():
                        if alternate == name:
                            continue
                        variant = lower(active | {name: entry})
                        if variant is None:
                            continue
                        code = tuple(c2.ins(ins.op, *ins.args[:-1], CodeRef(alternate))
                                     if ins.op == O.CALL and ins.args[-1] == CodeRef(name)
                                     else ins for ins in variant.code)
                        accept(description + ' (alternate callee)', Module(variant.name, code, variant.tables),
                               deps - {name} | {alternate}, None if expression else evaluate, expose=expose)

            if extension:
                if round_number == 4 and sources and goals:
                    for row in words.generate(sources, goals, shape):
                        accept(*row, expression=True)
                for row in sequences.generate(rows, active, action_parameters):
                    accept(*row)
                if not sources or not goals:
                    continue
                spans = words.split_columns(sources)
                if not spans and any(item.dependencies and '?' not in item.description
                                     for item in results[problem.key]):
                    continue
                proposals = oe.wider_expressions(sources | spans, goals, shape, active, transducers)
                dependencies = set()
                for expression in proposals:
                    compiled = oe.compileexpr(expression, active)
                    if compiled is None:
                        continue
                    description, body, deps = compiled
                    key = frozenset(deps)
                    if key in dependencies:
                        continue
                    dependencies.add(key)
                    accept(description, body, deps, oe.evaluator(expression, common, active), expression=True)
                    if len(dependencies) == 12:
                        break
                continue

            if round_number == 0:
                scan_ports, scan_sources, scan_goals, scan_shape, scan_flat = (
                    (common, sources, goals, shape, flat) if flat and goals
                    else _columns(rows, word_limit=None)
                )
                if scan_flat and len(scan_ports) in (1, 2) and scan_shape is None and () in scan_goals:
                    scan_inputs = list(zip(*scan_sources.values()))
                    scan_outputs = scan_goals[()]
                    for transducer in stationary_scans(scan_inputs, scan_outputs):
                        direction, pad, decision, tables, _ = transducer
                        description = f'{"D" if decision else "S"}{direction} pad={pad} states={len(tables)}'

                        def evaluate(args, t=transducer):
                            return _scan_result(t, args)

                        accept(description, Code().scanner(scan_ports, transducer),
                               set(), evaluate, transducer, expose=problem.key not in pending)
                        if direction < 0:
                            accept(description + ' rescan', Code().scanner(scan_ports, transducer, rescan=True),
                                   set(), evaluate, transducer,
                                   prefer=problem.key in pending and transducer is pending[problem.key][2])
                    if problem.closed_domain and len(scan_ports) == 2:
                        accept('Closed square', _closed_table(scan_inputs, scan_outputs), set())
            if round_number == 0:
                for row in incidence.generate(rows):
                    accept(*row)
            if round_number in (1, 2, 3):
                orbit_library = active | {
                    name: entry for key, variants in alternatives.items() if key != problem.key
                    for name, entry in variants.items()
                }
                predicates = {1: (), 2: None, 3: fresh}[round_number]
                for row in orbit.generate(rows, binary, orbit_library,
                                          include_inline=round_number == 1, predicates=predicates):
                    accept(*row, expose=bool(row[2]))
            if round_number <= 2:
                tree_count = sum(candidate.description.startswith('T') for candidate in results[problem.key])
                for row in structure.generate(rows, _word_library(active)):
                    if row[0].startswith('T') and tree_count >= 3:
                        break
                    if accept(*row) and row[0].startswith('T'):
                        tree_count += 1

            if not sources or not goals:
                continue
            if flat and len(common) == 2 and round_number in (1, 2):
                if round_number == 1 and not shape:
                    for spec in loops.coupled(inputs, goals[()], binary):
                        accept(f'C{spec}', loops.coupledcode(spec, binary), set())
                    found = set()
                    for spec, evaluate in loops.fold(inputs, goals[()], binary):
                        driver, child, reverse, *_ = spec
                        if (driver, reverse) in found:
                            continue
                        found.add((driver, reverse))
                        if not reverse:
                            accept(f'F{spec} inline', loops.inlinefold(spec, binary[child]), set(), evaluate)

                        def lower(library):
                            entry = library[child]
                            return loops.foldcode(spec, entry.tag, binary[child][1], entry.writes)

                        accept_lowered(f'F{spec} call', lower(active), {child}, lower, evaluate, expose=True)

                operations = {
                    (name, port): (entry.evaluate, index)
                    for name, entry in active.items()
                    if entry.arity == 2 and (
                        round_number == 1 and name in binary and not binary[name][2]
                        or round_number == 2 and name not in transducers
                    )
                    for index, port in enumerate(entry.ports)
                }
                for spec, evaluate in loops.reduce_search(inputs, outputs, binary, operations, letters):
                    (child, _), _, rotate, (guard, _, stop), readouts = spec
                    description = f'R{spec}'

                    def lower_calls(description, evaluate, stream=None, *, expose=False):
                        def lower(library):
                            return loops.reduce_calls(spec, binary, library, shape, stream)

                        body, deps = lower(active)
                        accept_lowered(description + ' call', body, deps, lambda library: lower(library)[0],
                                       evaluate, expose=expose)

                    if child not in binary:
                        if rotate and not guard and len(readouts) == 1 and isinstance(readouts[0], int):
                            lower_calls(description, evaluate, expose=True)
                        continue
                    pad = binary[child][1]
                    if (not guard and stop != (pad,)) or len(set(readouts)) != len(readouts):
                        continue
                    if sum(isinstance(out, tuple) for out in readouts) > 1:
                        continue
                    accept(description, loops.reducecode(spec, binary, shape), set(), evaluate)
                    lower_calls(description, evaluate)
                    if not rotate:
                        for stream in (0, 1):
                            if stream not in readouts:
                                continue
                            streaming = _streaming(evaluate, readouts, stream, pad)
                            if all(streaming(args) == answer for args, answer in zip(inputs, outputs)):
                                accept(f'W{stream}{description}', loops.reducecode(spec, binary, shape, stream),
                                       set(), streaming, prefer=bool(shape))
                                lower_calls(f'W{stream}{description}', streaming, stream, expose=bool(shape))

            dependencies = set()
            for expression in oe.expressions(sources, goals, shape, active, round_number, letters, transducers):
                compiled = oe.compileexpr(expression, active)
                if compiled is None:
                    continue
                description, body, deps = compiled
                key = frozenset(deps)
                if key in dependencies:
                    continue
                evaluate = oe.evaluator(expression, common, active)
                if (body.code, body.tables) in seen[problem.key]:
                    accept(description, body, deps, evaluate, expression=True)
                    continue
                if len(dependencies) >= 4:
                    break
                dependencies.add(key)
                def lower(library):
                    variant = oe.compileexpr(expression, library)
                    return variant[1] if variant else None

                accept_lowered(description, body, deps, lower, evaluate, expression=True)

        fresh = set()
        for key, (candidate, entry, transducer) in pending.items():
            primary[key] = candidate
            name = candidate.module.name
            library[name] = entry
            fresh.add(name)
            if transducer is not None:
                transducers[name] = transducer
        for key, variants in exposed.items():
            alternatives.setdefault(key, {}).update(variants)
            fresh.update(variants)
        for key, (name, entry) in pending_expressions.items():
            if key not in primary:
                expression_keys.add(key)
                expression_library[name] = entry
        if extension and not pending_expressions:
            break
    return {key: tuple(rivals) for key, rivals in results.items()}
