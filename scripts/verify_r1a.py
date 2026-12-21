#!/usr/bin/env python3
"""Check the R1a Revision 4 worked corpora using the production R0 kernel."""

import argparse
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from mastery_dag.r01.domains import chain, decimal, geometry, words
from mastery_dag.r01.model import fun, instantiate
from mastery_dag.r01.primitive import Action, Handle, Wire
from mastery_dag.r01.replay import Certificate, Renaming, replay_vertex, slice_run, start, verify


class Proof:
    def __init__(self, presentation, request, raw):
        self.presentation = presentation
        self.request = request
        self.raw = raw
        self.kernel = start(presentation, request, raw)
        self.laws = {law.label: i for i, law in enumerate(presentation.theory.laws)}
        self.observations = []

    @property
    def length(self):
        return len(self.kernel.vertices)

    def step(self, op, *args):
        self.kernel.apply(Action(op, args))
        return Wire(self.length - 1)

    def law(self, label, *args, premises=()):
        return self.step("law", self.laws[label], args, premises)

    def literal(self, wire):
        return self.kernel.literal(wire)

    def read(self, handle):
        wire = self.step("read", handle)
        self.observations.append(wire)
        return wire

    def follow(self, read):
        edge = self.step("follow", read, 0)
        self.observations.append(edge)
        return edge, self.literal(Wire(edge.event, 1))

    def form(self, label, *children):
        return self.literal(self.step("form", label, children))

    def emit(self, name):
        return self.literal(self.step("emit", name))

    def sym(self, wire):
        return self.step("sym", wire)

    def trans(self, left, right):
        return self.step("trans", left, right)

    def subst(self, proof, path, equality):
        return self.step("subst", proof, path, equality)

    def change(self, proof, path, label, *args, reverse=False):
        equality = self.law(label, *args)
        return self.subst(proof, path, self.sym(equality) if reverse else equality)

    def sample(self, answers, goals):
        certificate = slice_run(self.kernel, answers, goals, self.observations)
        assert tuple(i for i, _ in certificate.vertices) == tuple(range(self.length))
        verify(self.presentation, self.request, self.raw, certificate)
        return self.presentation, self.request, self.raw, certificate


@dataclass(frozen=True)
class Region:
    name: str
    run: int
    indices: tuple


def decimal_corpus():
    presentation, training, _ = decimal()
    request = training[0][1]

    def add(x, y):
        return fun("+", "N", x, y)

    def mul(x, y):
        return fun("*", "N", x, y)

    zero, one = (fun(s, "N") for s in ("0", "1"))
    numbers = [zero, one]
    for _ in range(2, 11):
        numbers.append(add(numbers[-1], one))
    ten = numbers[10]

    def spelling(digits):
        return chain(["first" + digits[0], *("digit" + d for d in digits[1:])], "empty")

    def decode(p, root):
        read = p.read(root)
        edge, child = p.follow(read)
        proof = p.step("define", read, (edge,), None)
        argument = p.literal(proof).args[1].args[0]
        while True:
            read = p.read(child)
            if p.literal(read).label == "empty":
                return p.trans(proof, p.step("define", read, (), argument))
            edge, child = p.follow(read)
            definition = p.step("define", read, (edge,), argument)
            proof = p.trans(proof, definition)
            argument = p.literal(definition).args[1].args[0]

    def numeral_sum(p, x, count):
        assert count >= 2
        proof = p.sym(p.law("add associativity", numbers[x], numbers[count - 1], one))
        for k in range(count - 1, 1, -1):
            path = (1,) + (0,) * (count - k)
            proof = p.change(proof, path, "add associativity",
                             numbers[x], numbers[k - 1], one, reverse=True)
        return proof

    def carry(p, x, u, v, f, low):
        mark = p.length
        high = mul(ten, x)
        proof = p.law("add associativity", high, u, v)
        proof = p.subst(proof, (1, 1), low)
        proof = p.change(proof, (1,), "add associativity", high, ten, f, reverse=True)
        proof = p.change(proof, (1, 0, 1), "multiply identity", ten, reverse=True)
        proof = p.change(proof, (1, 0), "distribution", ten, x, one, reverse=True)
        assert p.length - mark == 11
        return proof, tuple(range(mark, p.length))

    def columns(p, a, b, u, v, f, low):
        s, s_indices = carry(p, add(a, b), u, v, f, low)
        mark = p.length
        left, right = mul(ten, a), mul(ten, b)
        proof = p.sym(p.law("add associativity", add(left, u), right, v))
        proof = p.change(proof, (1, 0), "add associativity", left, u, right)
        proof = p.change(proof, (1, 0, 1), "add commutativity", u, right)
        proof = p.change(proof, (1, 0), "add associativity", left, right, u, reverse=True)
        proof = p.change(proof, (1, 0, 0), "distribution", ten, a, b, reverse=True)
        proof = p.trans(proof, s)
        r_indices = tuple(range(mark, p.length))
        assert len(r_indices) == 13
        return proof, s_indices, r_indices

    corpus, marks = [], []
    examples = (("47", "58", "105"), ("36", "85", "121"), ("999", "1", "1000"))
    for run, (left, right, result) in enumerate(examples):
        p = Proof(presentation, request, (spelling(left), spelling(right)))
        left_root, right_root = p.kernel.roots
        left_decoded, right_decoded = decode(p, left_root), decode(p, right_root)
        initial = p.step("refl", add(p.kernel.ptr(left_root), p.kernel.ptr(right_root)))
        initial = p.subst(initial, (1, 0), left_decoded)
        initial = p.subst(initial, (1, 1), right_decoded)

        if run == 0:
            split = numeral_sum(p, 3, 5)
            low = p.step("refl", add(numbers[7], numbers[8]))
            low = p.subst(low, (1, 1), p.sym(split))
            low = p.change(low, (1,), "add associativity",
                           numbers[7], numbers[3], numbers[5], reverse=True)
            low = p.subst(low, (1, 0), numeral_sum(p, 7, 3))
            aligned, s_indices, r_indices = columns(
                p, numbers[4], numbers[5], numbers[7], numbers[8], numbers[5], low)
            marks.extend((Region("S", run, s_indices), Region("R", run, r_indices),
                          Region("T", run, s_indices + r_indices)))
            calculation = p.subst(aligned, (1, 0, 1, 0), numeral_sum(p, 4, 5))
            final_path = (1, 0, 1)
        elif run == 1:
            low = p.sym(p.law("add associativity", numbers[6], numbers[4], one))
            low = p.subst(low, (1, 0), numeral_sum(p, 6, 4))
            aligned, s_indices, r_indices = columns(
                p, numbers[3], numbers[8], numbers[6], numbers[5], one, low)
            marks.extend((Region("S", run, s_indices), Region("R", run, r_indices),
                          Region("T", run, s_indices + r_indices)))
            high = p.step("refl", add(add(numbers[3], numbers[8]), one))
            high = p.change(high, (1, 0), "add associativity",
                            numbers[3], numbers[7], one, reverse=True)
            high = p.subst(high, (1, 0, 0), numeral_sum(p, 3, 7))
            high = p.change(high, (1,), "add associativity", ten, one, one)
            high = p.change(high, (1, 0), "multiply identity", ten, reverse=True)
            calculation = p.subst(aligned, (1, 0, 1), high)
            final_path = None
        else:
            low = p.sym(p.law("add identity", ten))
            prefix = add(mul(ten, numbers[9]), numbers[9])
            outer, outer_ids = carry(p, prefix, numbers[9], one, zero, low)
            inner, inner_ids = carry(p, numbers[9], numbers[9], one, zero, low)
            marks.extend((Region("S", run, outer_ids), Region("S", run, inner_ids)))
            calculation = p.subst(outer, (1, 0, 1), inner)
            final_path = (1, 0, 1, 0, 1)

        if final_path is not None:
            calculation = p.change(calculation, final_path, "add identity", ten, reverse=True)
            calculation = p.change(calculation, final_path + (0,), "multiply identity",
                                   ten, reverse=True)
        output = p.form("empty")
        for digit in reversed(result[1:]):
            output = p.form("digit" + digit, output)
        output = p.form("first" + result[0], output)
        decoded = p.sym(decode(p, output))
        goal = p.trans(p.trans(initial, calculation), decoded)
        corpus.append(p.sample((output,), (goal,)))
    return tuple(corpus), tuple(marks)


def words_corpus():
    presentation, training, _ = words()
    request = training[0][1]

    def mul(x, y):
        return fun("mul", "group", x, y)

    def inv(x):
        return fun("inv", "group", x)

    e, a = (fun(s, "group") for s in "ea")
    corpus, marks = [], []

    for run, word in enumerate(("aA", "baA", "aAb")):
        p = Proof(presentation, request, (chain(word, "empty"),))
        root, = p.kernel.roots
        if word == "baA":
            r = p.read(root)
            edge, input_ = p.follow(r)
            prefix = p.step("define", r, (edge,), None)
        else:
            input_ = root

        mark = p.length
        read_a = p.read(input_)
        edge_a, q = p.follow(read_a)
        read_A = p.read(q)
        edge_A, tail = p.follow(read_A)
        first = p.step("define", read_a, (edge_a,), None)
        second = p.step("define", read_A, (edge_A,), None)
        y = p.kernel.ptr(tail)
        z = inv(inv(y))
        line = p.law("associativity", e, y, inv(y))
        inverse_y = p.law("right inverse", y)
        line = p.subst(line, (1, 1), inverse_y)
        line = p.change(line, (1,), "right identity", e)
        line = p.subst(line, (1,), p.sym(inverse_y))
        unit = p.sym(p.law("right identity", mul(e, y)))
        inverse_y_inv = p.law("right inverse", inv(y))
        unit = p.subst(unit, (1, 1), p.sym(inverse_y_inv))
        unit = p.change(unit, (1,), "associativity", mul(e, y), inv(y), z, reverse=True)
        unit = p.subst(unit, (1, 0), line)
        unit = p.change(unit, (1,), "associativity", y, inv(y), z)
        unit = p.subst(unit, (1, 1), inverse_y_inv)
        unit = p.change(unit, (1,), "right identity", y)
        proof = p.subst(first, (1, 1), second)
        proof = p.change(proof, (1,), "associativity", a, inv(a), y, reverse=True)
        proof = p.change(proof, (1, 0), "right inverse", a)
        proof = p.trans(proof, unit)
        assert p.length - mark == 34
        marks.append(Region("S", run, tuple(range(mark, p.length))))

        if word == "baA":
            tail_definition = p.step("define", p.read(tail), (), None)
            proof = p.subst(prefix, (1, 1), proof)
            proof = p.subst(proof, (1, 1), tail_definition)
            out = p.form("b", p.form("empty"))
            read = p.read(out)
            edge, empty = p.follow(read)
            read_empty = p.read(empty)
            definition = p.step("define", read, (edge,), None)
            definition = p.subst(definition, (1, 1), p.step("define", read_empty, (), None))
            proof = p.trans(proof, p.sym(definition))
            assert p.literal(proof).args == (p.kernel.ptr(root), p.kernel.ptr(out))
        else:
            out = tail
            read = p.read(out)
            if word == "aAb":
                _, empty = p.follow(read)
                p.read(empty)
        corpus.append(p.sample((out,), (proof,)))
    return tuple(corpus), tuple(marks)


def geometry_corpus():
    presentation, _, _ = geometry()
    i1, transfer = presentation.requests

    def d(x, y):
        return fun("d", "length", x, y)

    def c(x, y):
        return fun("c", "circle", x, y)

    corpus, marks = [], []
    for run, request in enumerate((i1, transfer, transfer)):
        p = Proof(presentation, request, ())
        a, b = p.kernel.names
        ab = d(a, b)
        positive = p.law("separation", a, b, premises=(Wire(-1, 2),))
        increment = p.law("increment", ab, ab, premises=(positive,))
        mirror = p.law("distance symmetry", a, b)
        first = p.subst(increment, (1, 1), mirror)
        second = p.subst(increment, (0,), mirror)
        cross = p.law("crossing", a, b, b, a, premises=(first, first, second))
        joint = p.law("intersection", c(a, b), c(b, a), premises=(cross,))
        witness = p.literal(joint)
        ac = p.law("radius", a, b, witness, premises=(Wire(joint.event, 1),))
        bc = p.law("radius", b, a, witness, premises=(Wire(joint.event, 2),))
        bc = p.trans(bc, p.sym(mirror))
        out = p.emit(witness)
        answers, goals = (out,), (ac, bc)
        assert p.length == 12
        marks.append(Region("S", run, tuple(range(p.length))))

        if request is transfer:
            cb = p.trans(p.law("distance symmetry", witness, b), bc)
            pac = p.subst(positive, (1,), p.sym(ac))
            pcb = p.subst(positive, (1,), p.sym(cb))
            dac = p.law("converse separation", a, witness, premises=(pac,))
            dcb = p.law("converse separation", witness, b, premises=(pcb,))
            ray = p.law("ray", a, witness, b, premises=(dac, dcb))
            extension = p.literal(ray)
            radius = p.law("radius", witness, b, extension, premises=(Wire(ray.event, 2),))
            answers += (p.emit(extension),)
            goals += (Wire(ray.event, 1), radius)
            assert p.length == 23
            marks.append(Region("T", run, tuple(range(p.length))))
        paper_request = replace(request, goals=())
        paper_certificate = Certificate(tuple(enumerate(p.kernel.vertices)), p.kernel.sources,
                                        answers, (), ())
        sample = presentation, paper_request, (), paper_certificate, goals
        verify_geometry_goals(sample, request)
        corpus.append(sample)

        # Request goals refer to output handles, whereas the proof refers to names.
        spelling_c = p.sym(p.step("define", p.read(out), (), None))
        first_goal = p.subst(goals[0], (0, 1), spelling_c)
        second_goal = p.subst(goals[1], (0, 1), spelling_c)
        if request is transfer:
            spelling_e = p.sym(p.step("define", p.read(answers[1]), (), None))
            betweenness = p.subst(p.subst(goals[2], (1,), spelling_c), (2,), spelling_e)
            distance = p.subst(p.subst(goals[3], (0, 0), spelling_c), (1, 0), spelling_c)
            distance = p.subst(distance, (0, 1), spelling_e)
            goals = (first_goal, second_goal, betweenness, distance)
        else:
            goals = (first_goal, second_goal)
        p.sample(answers, goals)
    return tuple(corpus), tuple(marks)


def verify_geometry_goals(sample, original_request):
    """Check the paper's name-token goals at the actual emitted leaves."""
    presentation, request, raw, certificate = sample[:4]
    kernel, rename = verify(presentation, request, raw, certificate)
    emitted = {v.outputs[0]: v.action.args[0]
               for v in kernel.vertices if v.action.op == "emit"}
    binding = {var.symbol: name for var, name in zip(original_request.names, kernel.names)}
    binding.update((key, emitted[rename.map(handle)]) for (key, _), handle
                   in zip(original_request.outputs, certificate.answers))
    assert len(sample) == 5
    assert tuple(kernel.literal(rename.map(wire)) for wire in sample[4]) == tuple(
        instantiate(goal, binding) for goal in original_request.goals)


def occurrence_replay(sample, proof, begin, skill):
    """Instantiate the open definition against a separate, freshly replayed prefix."""
    from mastery_dag.r01.primitive import ProbeCache
    from mastery_dag.r01.skills import (
        Substitution, Trial, apply_step, expansion, match_literal, port_resource,
    )
    from mastery_dag.r01.sleep import open_cut

    end = begin + len(skill.steps)
    cut = open_cut(proof, tuple(range(begin, end)))
    assert (skill.ports, skill.probes) == (cut.skill.ports, cut.skill.probes)
    identity = Substitution()
    identity.handles = {h.id: h for h in cut.forward.handles.values()}
    identity.names = {n.symbol: n for n in cut.forward.names.values()}
    identity.wires = {w: w for w in cut.forward.wires.values()}
    terms = {}

    def match(expected, actual):
        if isinstance(expected, Action):
            return expected.op == actual.op and match(expected.args, actual.args)
        if isinstance(expected, tuple):
            return len(expected) == len(actual) and all(match(x, y) for x, y in zip(expected, actual))
        return match_literal(expected, actual, identity, skill, terms)

    assert match(skill.imports, cut.skill.imports)
    assert match(skill.steps, cut.skill.steps)
    inverse = Substitution()
    inverse.handles = {normalized.id: proof.handles[actual]
                       for actual, normalized in cut.forward.handles.items()}
    concrete_names = {t.symbol: t for t in proof.producer if not isinstance(t, Handle)}
    inverse.names = {normalized.symbol: concrete_names[actual]
                     for actual, normalized in cut.forward.names.items()}
    terms = {i: inverse.map(term) for i, term in terms.items()}
    ports = tuple((port_resource(i, skill.ports), actual) for i, actual in enumerate(cut.ports))
    assert set(terms) == set(range(len(skill.slots)))

    prefix = start(*sample[:3])
    for v in proof.vertices[:begin]:
        assert prefix.apply(v.action) == v
    concrete = Trial(ports, cut.imports, terms, ProbeCache())
    private = prefix.fork(concrete.probe_cache)
    probe_mapping = concrete.mapping()
    for i in skill.probes:
        apply_step(private, probe_mapping, i, skill.steps[i])
    reexpanded, mapping = expansion(skill, prefix, concrete, terms)
    assert reexpanded.vertices[begin:] == proof.vertices[begin:end]
    return prefix, concrete, mapping


def check_primitive_order(sample, body, proof):
    order = tuple(v for instruction in body for v in instruction.vertices)
    assert sorted(order) == list(range(len(sample.kernel.vertices)))
    prefix = start(sample.presentation, sample.request, sample.raw)
    rename = Renaming()
    for i, (old, new) in enumerate(zip(sample.kernel.sources, prefix.sources, strict=True)):
        rename.bind(old, new)
        rename.wires[Wire(-1, i)] = Wire(-1, i)
    for index, expected in zip(order, proof.vertices, strict=True):
        assert replay_vertex(prefix, rename, index, sample.kernel.vertices[index]) == expected
    return rename


def verify_plan(corpus, plan, certificates, aligned=None):
    """Replay each written definition at every unfolding and reprice from literal prefixes."""
    from collections import defaultdict
    from mastery_dag.r01.skills import receipts, trials

    library = plan.library
    written = Counter(callee for skill in library for _, callee, *_ in skill.calls)
    written.update(step.callee for run in plan.runs for step in run if step.callee is not None)
    assert all(written[callee] >= 2 for callee in range(len(library))), written
    reserves = defaultdict(Fraction)
    exposed = defaultdict(Fraction)
    occurrences = []

    def expand(run, proof, begin, callee, owner, parent_binding=None):
        skill = library[callee]
        prefix, actual, mapping = occurrence_replay(corpus[run], proof, begin, skill)
        focus = tuple(resource for _, resource in actual.ports)
        if parent_binding is not None:
            actual_terms = tuple(actual.slots[i] for i in range(len(actual.slots)))
            assert parent_binding == (focus, actual.imports, actual_terms)
        compatible = tuple((i, other) for i, other in enumerate(library) if other.bucket == skill.bucket)
        record = receipts(prefix)
        passed = 1 + sum(next(trials(other, prefix, focus, record), None) is not None
                         for i, other in compatible if i != callee)
        price = Fraction(24 + sum(other.p + other.g for _, other in compatible) + passed, 16)
        reserves[owner] = max(reserves[owner], price)
        occurrences.append((run, begin, owner, callee, price))
        for index, (offset, child, ports, imports, terms) in enumerate(skill.calls):
            assert len(library[child].steps) < len(skill.steps)
            binding = mapping.map((ports, imports, terms))
            child_price = expand(run, proof, begin + offset, child, (callee, offset),
                                 binding)
            exposed[owner, index] = max(exposed[owner, index], child_price)
        return price

    for run, (sample, certificate, body) in enumerate(zip(corpus, certificates, plan.runs, strict=True)):
        proof, _ = verify(*sample[:3], certificate)
        rename = check_primitive_order(aligned[run], body, proof) if aligned is not None else None
        offset = 0
        for index, instruction in enumerate(body):
            if instruction.callee is not None:
                binding = rename.map(instruction.binding) if rename is not None else None
                expand(run, proof, offset, instruction.callee, (-1 - run, index), binding)
            offset += len(instruction.vertices)
        assert offset == len(proof.vertices)

    definitions = tuple(
        1 + len(skill.steps) - sum(len(library[child].steps) for _, child, *_ in skill.calls)
        + sum(reserves[i, offset] for offset, *_ in skill.calls)
        for i, skill in enumerate(library)
    )
    for index, skill in enumerate(library):
        for offset, child, *_binding in skill.calls:
            owner = (index, offset)
            body = library[child]
            residual = len(body.steps) - sum(len(library[g].steps) for _, g, *_ in body.calls)
            residual += sum(exposed[owner, j] for j in range(len(body.calls)))
            assert reserves[owner] < residual <= definitions[child] - 1
    replay = sum(1 if instruction.callee is None else reserves[-1 - i, k]
                 for i, body in enumerate(plan.runs) for k, instruction in enumerate(body))
    return sum(definitions), replay, tuple(occurrences), dict(reserves)


def decimal_reference_scores(corpus, marks):
    """Independently verify the stated flat and nested placements on concrete prefixes."""
    from mastery_dag.r01.sleep import (
        Instruction, Plan, child_reference, lift, mapped_child, open_cut,
    )

    kernels = tuple(verify(*sample)[0] for sample in corpus)
    presentation = corpus[0][0]
    cuts = {name: tuple(open_cut(kernels[r.run], r.indices) for r in marks if r.name == name)
            for name in ("S", "R", "T")}
    regrouping, _ = lift(cuts["S"], presentation, True)
    remainder, _ = lift(cuts["R"], presentation, True)
    assert [(skill.p, skill.g) for skill in (regrouping, remainder)] == [(4, 1), (5, 1)]

    def score(parent, nested):
        runs = []
        unaffected = 0
        for run, kernel in enumerate(kernels):
            starts = {r.indices[0]: r for r in marks if r.run == run and (
                (r.name == "T" or (r.name == "S" and run == 2)) if nested else r.name != "T")}
            body = []
            index = 0
            while index < len(kernel.vertices):
                region = starts.get(index)
                if region is None:
                    body.append(Instruction((index,)))
                    unaffected += 1
                else:
                    body.append(Instruction(region.indices, int(region.name != "S")))
                index += len(body[-1].vertices)
            runs.append(tuple(body))
        plan = Plan((regrouping, parent), tuple(runs))
        setup, replay, occurrences, reserves = verify_plan(corpus, plan, tuple(c[3] for c in corpus))
        assert unaffected == 226 and len(occurrences) == 6
        return setup + replay - unaffected, sorted(16 * r for r in reserves.values())

    flat = score(remainder, False)
    nested = []
    context, ports = mapped_child(regrouping, cuts["S"][0], cuts["T"][0], 0)
    for outer_first in (True, False):
        aligned, _ = lift(cuts["T"], presentation, outer_first, (context,))
        call = child_reference(aligned, regrouping, 0, context, ports)
        nested.append(score(replace(aligned, calls=(call,)), True))

    assert flat == (Fraction(635, 16), [36] * 3 + [37] * 3)
    assert nested == [(Fraction(601, 16), [37] * 5), (Fraction(594, 16), [35] * 2 + [36] * 3)]
    return flat[0], nested[0][0], nested[1][0]


def check_worked(name, corpus, marks):
    from mastery_dag.r01.sleep import inline, inline_locations, reprice, sleep
    from mastery_dag.r01.trace_io import dumps

    result = sleep(corpus)
    assert result.completed, name
    setup, replay, occurrences, reserves = verify_plan(corpus, result.plan, result.certificates, result.aligned)
    unfolded = len(occurrences)
    assert (setup, replay, unfolded) == (result.price.setup, result.price.replay, result.price.unfolded)
    assert reserves == result.price.reserves
    assert occurrences == result.price.occurrences
    for owner, index in inline_locations(result.plan):
        candidate = inline(result.plan, owner, index, result.aligned)
        assert reprice(result.aligned, candidate).key >= result.price.key, (owner, index)
    assert 16 * (setup + replay) == result.j
    assert result.edges == tuple((child, parent) for parent, skill in enumerate(result.library)
                                 for child in sorted({call[1] for call in skill.calls}))

    if name == "geometry":
        for run, certificate in enumerate(result.certificates):
            presentation, request, raw = corpus[run][:3]
            verify_geometry_goals((presentation, request, raw, certificate, result.sinks[run]),
                                  presentation.requests[int(run > 0)])

    decimal_scores = decimal_reference_scores(corpus, marks) if name == "decimal" else None
    raw_region = sum(len(region.indices) for region in marks if region.name in (
        ("S", "R") if name == "decimal" else ("S",) if name == "words" else ("T",)))
    if name == "geometry":
        raw_region += len(marks[0].indices)
    unaffected = Fraction(result.raw_j, 16) - raw_region
    accepted = tuple((len(pack), m, p, g, outer, Fraction(j))
                     for pack, m, p, g, outer, j in result.rounds)
    signatures = tuple((q, m, p, g, score - unaffected) for q, m, p, g, _outer, score in accepted)
    expected = {
        "decimal": ((4, 11, 4, 1, Fraction(91, 2)), (2, 24, 4, 1, Fraction(594, 16))),
        "words": ((3, 34, 1, 4, Fraction(325, 8)),),
        "geometry": ((3, 12, 2, 1, Fraction(161, 4)), (2, 23, 2, 1, Fraction(33))),
    }[name]
    match = signatures[:len(expected)] == expected
    if name == "decimal":
        match &= len(accepted) >= 2 and accepted[0][4] and not accepted[1][4]
        match &= any((len(result.library[child].steps), len(result.library[parent].steps)) == (11, 24)
                     for child, parent in result.edges)
    elif name == "words":
        match &= tuple(len(s.steps) for s in result.library) == (34,)
        match &= setup + replay - unaffected == Fraction(325, 8)
    else:
        match &= result.edges == ((0, 1),)
        match &= setup + replay == 33

    history = tuple((pack, m, p, g, outer, str(j)) for pack, m, p, g, outer, j in result.rounds)
    trace = dumps((result.plan, result.certificates, result.sinks, history,
                   tuple(sorted(result.counts.items())), str(setup), str(replay), unfolded))
    fingerprint = sha256(trace.encode()).hexdigest()
    print(f"{name}: {tuple(len(c[3].vertices) for c in corpus)} raw actions by run, "
          f"library {tuple(len(skill.steps) for skill in result.library)}, edges {result.edges}, "
          f"J={setup + replay}, unfolded calls={unfolded}, fingerprint={fingerprint}", flush=True)
    for i, (q, m, p, g, outer, score) in enumerate(accepted):
        affected = f", worked-region J={score - unaffected}" if i < len(expected) else ""
        print(f"  accepted q={q} m={m} p={p} g={g}, "
              f"{'outer-first' if outer else 'descending-first'}, corpus J={score}{affected}", flush=True)
    if decimal_scores is not None:
        flat, outer, descending = decimal_scores
        print(f"  paper discrepancy verified: flat S,R costs {flat}, outer-first S→T costs {outer}, "
              f"and the prescribed best-lift rule selects descending-first S→T at {int(16 * descending)}/16",
              flush=True)
    if not match:
        print(f"  FAILED: expected first accepted packs {expected} and worked final structure", flush=True)
    return match


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--single-seed", action="store_true",
                        help="run once with the current hash seed")
    args = parser.parse_args()
    if args.single_seed:
        cases = (("decimal", decimal_corpus), ("words", words_corpus), ("geometry", geometry_corpus))
        results = [check_worked(name, *build()) for name, build in cases]
        return int(not all(results))

    command = (sys.executable, str(Path(__file__).resolve()), "--single-seed")
    outputs = []
    for seed in ("42", "17"):
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED=seed)
        run = subprocess.run(command, env=env, stdout=subprocess.PIPE, text=True, check=False)
        outputs.append(run.stdout)
        if run.returncode:
            print(run.stdout, end="")
            return run.returncode
    print(outputs[0], end="")
    if outputs[0] != outputs[1]:
        print("FAILED: results for PYTHONHASHSEED=17 differ")
        print(outputs[1], end="")
        return 1
    print("Identical plans, expansion certificates, acceptance history and counts at hash seeds 42 and 17.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
