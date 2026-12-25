"""Executable checks of the H3 replay and optimization contract."""

from dataclasses import replace
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from os import write
from socket import socketpair
from struct import pack as frame_length
from time import monotonic
import unittest
from unittest.mock import Mock, patch
import warnings

from mastery_dag.h1 import (
    BOOL, REF, Box, Clause, Def, EnumDecl, Guard, GuardKind as G, Library,
    Op, Profile, Prompt, PublicSignature, RawRecord, Table, Term, TreeDecl, Variant,
    canonical_skill, decode, run,
)
from mastery_dag.h1.codec import _image
from mastery_dag.h2.model import TaskRow, TaskSpec, checked_image
from mastery_dag.h3 import Parameters, Problem, certify, solve, verify
from mastery_dag.h3.bounds import Relaxation, dual_order
from mastery_dag.h3 import engine
from mastery_dag.h3.engine import Budget, ResourceLimit, comparison, proof_record
from mastery_dag.h3.graph import allowed, edge_order, inspect
from mastery_dag.h3.incumbent import Incumbents
from mastery_dag.h3.exact import Sums, encode_sum
from mastery_dag.h3.pricing import FULL, Lesson, replay
from mastery_dag.h3.trace import Ownership, Records, pack, unpack


def clause(*boxes, kind=G.TRUE, wires=(), aux=0):
    return Clause(Guard(kind, wires, aux), boxes)


def box(op, *wires, aux=0):
    return Box(op, wires, aux)


def tree(*variants):
    return TreeDecl(tuple(Variant(v) for v in variants))


def problem(signature, sorts, libraries, task_rows, **prices):
    tasks = []
    ids = []
    for name, rows in task_rows:
        tasks.append(TaskSpec(name, tuple(
            TaskRow(prompt, lambda actual, expected=expected: actual == expected, expected)
            for prompt, expected in rows)))
        ids.append(tuple(f"{name}/{i}" for i in range(len(rows))))
    pool = tuple(checked_image(lib, signature, sorts, Profile())[0] for lib in libraries)
    return Problem(signature, sorts, tasks, pool, Parameters(relative_gap=0, **prices), ids)


def walkthrough_a(cap=32, **prices):
    signature = PublicSignature(entries=(BOOL, 3, 3), answer=3)
    sorts = (EnumDecl(3),)
    matrix = ((1, 2, 0), (0, 2, 1), (2, 0, 1))
    rows = tuple((i, j, a) for i, row in enumerate(matrix) for j, a in enumerate(row))
    definition = Def((BOOL, 3, 3, 3), (
        clause(box(Op.TABLE, 1, 2, 3), kind=G.ATOM, wires=(0,)),
        clause(box(Op.TABLE, 1, 3, 2), kind=G.ATOM, wires=(0,), aux=1),
    ))
    lib = Library(sorts, (Table((3, 3, 3), rows),), (definition,), 0)
    tasks = (
        ("Give", tuple((Prompt(signature, (), (0, i, j)), (a,)) for i, j, a in rows)),
        ("Find", tuple((Prompt(signature, (), (1, i, a)), (j,))
                       for i, a, j in ((0, 0, 2), (0, 1, 0), (1, 2, 1), (2, 2, 0)))),
    )
    return problem(signature, sorts, (lib,), tasks, H=11, w_stage=7, auto_cap=cap, **prices)


def walkthrough_b(**prices):
    signature = PublicSignature(entries=(3,), answer=4)
    sorts = (tree((), (5, 3), (5, 3), (5, 3)),
             tree((), (BOOL, REF, 4), (BOOL, REF, 4), (BOOL, REF, 4)),
             tree((6,)), tree((7,)), tree((8,)), tree((REF, REF, REF, REF)))
    q = Def((REF, REF, REF, REF, BOOL), (
        clause(box(Op.EQUAL, 0, 1), kind=G.ATOM, wires=(4,)),
        clause(box(Op.EQUAL, 2, 3), kind=G.ATOM, wires=(4,), aux=1),
    ))
    projections = (box(Op.CONSTRUCTOR, 2, 4, aux=8), box(Op.CONSTRUCTOR, 4, 5, aux=9),
                   box(Op.CONSTRUCTOR, 5, 6, aux=10),
                   box(Op.CONSTRUCTOR, 6, 7, 8, 9, 10, aux=11),
                   box(Op.SPLIT, 7, 8, 9, 10, 11, aux=1))
    helper = Def((5, BOOL, REF, REF, REF), (clause(
        box(Op.CONSTRUCTOR, 0, 5, aux=8), box(Op.CONSTRUCTOR, 5, 6, aux=9),
        box(Op.CONSTRUCTOR, 6, 7, aux=10), box(Op.CONSTRUCTOR, 7, 2, 3, 4, 8, aux=11),
        box(Op.SPLIT, 2, 3, 4, 8, 1, aux=1)),))
    entries = []
    for factored in (False, True):
        arms = [clause(box(Op.CONSTRUCTOR, 1, aux=4), kind=G.TAG, wires=(0,))]
        for tag in (1, 2, 3):
            shared = (box(Op.CALL, 2, 11, 7, 8, 9, aux=2),) if factored else projections
            arms.append(clause(box(Op.CONSTRUCTOR, 0, 2, 3, aux=tag), *shared,
                               box(Op.CALL, 3, 12), box(Op.CONSTRUCTOR, 1, 11, 6 + tag, 12,
                                                        aux=4 + tag),
                               kind=G.TAG, wires=(0,), aux=tag))
        entries.append(Def((3, 4), arms))

    def prompt(term):
        return Prompt(signature, (RawRecord(0, ()),) * 4, (term,))

    def node(tag, payload, tail):
        return Term(tag, (Term(8, (Term(9, (Term(10, (Term(11, payload),)),)),)), tail))

    payloads = ((0, 1, 2, 3), (0, 0, 2, 3), (0, 1, 2, 2), (0, 0, 2, 2))
    end = Term(0, ())
    rows = [(prompt(end), (4,))]
    for tag in (1, 2, 3):
        for i, payload in enumerate(payloads):
            rows.append((prompt(node(tag, payload, end)), (4 + tag, int(i != 0), payload[tag-1], 4)))
        next_tag = tag % 3 + 1
        rows.append((prompt(node(tag, payloads[0], node(next_tag, payloads[1], end))),
                     (4 + tag, 0, payloads[0][tag-1], 4 + next_tag, 1, payloads[1][next_tag-1], 4)))
    libraries = (Library(sorts, (), (entries[0], q), 0), Library(sorts, (), (entries[1], q, helper), 0))
    return problem(signature, sorts, libraries, (("Recursion", rows),), H=14, w_stage=F(1, 2), **prices)


def wrappers(lengths):
    signature = PublicSignature(entries=(3,), answer=BOOL)
    sorts = (tree((), (3,)),)
    helper = Def((3, BOOL), (
        clause(box(Op.LITERAL, 1), kind=G.TAG, wires=(0,)),
        clause(box(Op.CONSTRUCTOR, 0, 2, aux=1), box(Op.CALL, 2, 1, aux=2),
               kind=G.TAG, wires=(0,), aux=1),
    ))
    roots = tuple(Def((3, BOOL), (clause(box(Op.CALL, 0, 1, aux=i)),)) for i in (1, 2))
    rows = []
    for length in lengths:
        term = Term(0, ())
        for _ in range(length):
            term = Term(1, (term,))
        rows.append((Prompt(signature, (), (term,)), (0,)))
    return problem(signature, sorts, (Library(sorts, (), (*roots, helper), 0),),
                   (("Wrap", rows),), H=3000, auto_cap=1, alpha=F(1, 2))


def mode_example(table, cap):
    signature = PublicSignature(entries=(BOOL, BOOL), answer=BOOL)
    call = Op.TABLE if table else Op.CALL
    extra = () if table else (Def((BOOL, BOOL), (clause(*(box(Op.EQUAL, 0, 1) for _ in range(10))),)),)
    aux = 0 if table else 1
    arms = []
    for arm in (0, 1):
        # Five distinct scans can all bind separate outputs. Five calls exercise
        # both mask directions at the same helper sites.
        ports = [(1, i) if arm == 0 else (i, 1) for i in range(2, 7)]
        work = [box(call, *pair, aux=aux) for pair in ports]
        if table:
            work.append(box(Op.EQUAL, 1, 1))
        else:
            work.append(box(Op.EQUAL, 1, 2))
        arms.append(clause(*work, kind=G.ATOM, wires=(0,), aux=arm))
    library = Library((), (Table((BOOL, BOOL), ((0, 0), (1, 1))),) if table else (),
                      (Def((BOOL, BOOL, BOOL), arms), *extra), 0)
    tasks = tuple((str(arm), ((Prompt(signature, (), (arm, 0)), (0,)),)) for arm in (0, 1))
    return problem(signature, (), (library,), tasks, H=100,
                   auto_cap=((("def", 1), cap), (("def", 2), cap),
                             (("table", 1), cap), (("table", 2), cap)))


def layered():
    signature = PublicSignature(entries=(REF,), answer=3)
    sorts = (tree((REF,), (3,)),)
    leaf = Def((REF, 3), (clause(box(Op.CONSTRUCTOR, 2, 0),
                                box(Op.CONSTRUCTOR, 3, 2, aux=1),
                                box(Op.CONSTRUCTOR, 1, 3, aux=1)),))
    layers = tuple(Def((REF, 3), (clause(box(Op.CALL, 0, 2, aux=child),
                                        box(Op.CONSTRUCTOR, 1, 2, aux=1)),))
                   for child in (1, 2, 3))
    tasks = tuple((str(i), ((Prompt(signature, (RawRecord(0, ()),) * (i + 1), (i,)),
                             (1, 1, 1, 1, 1, 0, i)),)) for i in range(57))
    library = Library(sorts, (), (*layers, leaf), 0)
    caps = tuple((("def", canonical_skill(library, i), 1), 1) for i in (1, 2, 3))
    p = problem(signature, sorts, (library,), tasks, H=F(41, 8), c=F(41, 8),
                w_stage=1, w_edge=2, auto_cap=caps, wall_clock=10)
    return replace(p, parameters=replace(p.parameters, relative_gap=F(1, 20)))


def replay_pool():
    signature = PublicSignature(entries=(3,), answer=3)
    sorts = (EnumDecl(8),)
    libraries = []
    for i in range(24):
        table = Table((3, 3), (*((v, v) for v in range(7)), (7, i // 3)))
        leaf = Def((3, 3), (clause(box(Op.TABLE, 0, 1)),))
        chain = tuple(Def((3, 3), (clause(box(Op.CALL, 0, 1, aux=j + 1)),))
                      for j in range(2 + i % 3))
        libraries.append(Library(sorts, (table,), (*chain, leaf), 0))
    tasks = tuple((str(t), tuple((Prompt(signature, (), (v,)), (v,))
                                for r in range(64 + (t != 6)) for v in ((t + r) % 7,)))
                  for t in range(7))
    return problem(signature, sorts, libraries, tasks, H=100, c=100, wall_clock=60)


def repeated_layers():
    p = layered()
    tasks = tuple(replace(task, rows=task.rows * (8 - (i >= 55)))
                  for i, task in enumerate(p.tasks))
    test_ids = tuple(tuple(f"{i}/{j}" for j in range(len(task.rows))) for i, task in enumerate(tasks))
    return replace(p, tasks=tasks, test_ids=test_ids,
                   parameters=replace(p.parameters, H=F(49, 8), c=F(49, 8),
                                      wall_clock=30, relative_gap=F(1, 100)))


def images(p, raw=False):
    return replay(p, Budget(30).check, raw=raw)[0]


def cost(value):
    return tuple((k, F(n // 2 if n % 2 == 0 else -(n + 1) // 2, d)) for k, n, d in value)


def rational_cost(value):
    return dict(cost(value)).get(1, F())


def replace_item(t, i, value):
    return (*t[:i], value, *t[i+1:])


class Walkthroughs(unittest.TestCase):
    def test_a(self):
        for cap, expected in ((32, "72.276626"), (1, "72.276626"), (0, "73.026626")):
            with self.subTest(cap=cap):
                p = walkthrough_a(cap)
                self.assertEqual(sha256(p.pool[0]).hexdigest(),
                                 "95ed9d02e9dc79ce05cac55fef3d55c66dffd95ac239f47f4e4457f034dba8b3")
                result = solve(p)
                self.assertEqual(result.status, "optimal")
                self.assertEqual(rational_cost(result.total), F(expected))
                certificate = certify(p, result)
                self.assertTrue(verify(p, certificate))
                expected_edges = ((((("task", 0), FULL), (("task", 1), FULL)),) if cap else ())
                self.assertEqual(certificate[5], expected_edges)

    def test_b(self):
        p = walkthrough_b()
        self.assertEqual(tuple(map(len, p.pool)), (202, 191))
        self.assertEqual(tuple(sha256(blob).hexdigest() for blob in p.pool), (
            "bc55e672b6aa82364088bcdee83e62574f3a0a9951433419ddf7ff01278fc9c8",
            "e8454c69d77f21aa749ecb8dec5f5291bfa2783a06ce1b765ccc8b27afef8a8b",
        ))
        for item, expected in zip(p.pool, ("214.880090", "195.392114")):
            single = replace(p, pool=(item,))
            result = solve(single)
            self.assertEqual(result.status, "optimal")
            self.assertEqual(rational_cost(result.total), F(expected))
            self.assertTrue(verify(single, certify(single, result)))
        for cap, expected in ((32, "195.392114"), (1, "195.517114")):
            current = replace(p, parameters=replace(p.parameters, auto_cap=cap))
            result = solve(current)
            self.assertEqual(rational_cost(result.total), F(expected))
            self.assertEqual(result.certificate[5], (
                ((("def", 1, 1), FULL), (("task", 0), 1)),
                ((("def", 2, 31), FULL), (("def", 1, 1), FULL)),
                ((("task", 0), 1), (("task", 0), FULL)),
            ))
            self.assertTrue(verify(current, certify(current, result)))

    def test_b_repetition_and_pool_policies(self):
        p = walkthrough_b()
        weights = (("ENTRY", F(1, 2)), ("CONSTRUCTOR", 1), ("SPLIT", 1), ("CALL", 1),
                   ("EQUAL", 1), ("IDENTITY", 0))
        caps = ((("def", 1), 32), (("def", 31), 1), (("table", 31), 2), (("def", 255), 0))
        p = replace(p, parameters=replace(p.parameters, alpha=F(1, 2), w_j=weights, auto_cap=caps))
        result = solve(p)
        self.assertEqual(result.status, "optimal")
        self.assertEqual(cost(result.certificate[8][-1]), (
            (1, F("191.142114") + F(21, 8)), (2, F(7, 8)), (3, F(1, 8))))
        self.assertTrue(verify(p, certify(p, result)))

        structural = {}
        for image in images(p):
            for mode in image.modes:
                key = image.sites.structural_mode(mode)
                structural[key] = 32 if mode[-1] == 1 else 1
        empty = Def((), (clause(),))
        zero_key = _image(Library((), (), (empty,), 0))
        structural["def", zero_key, 0] = 29
        structural["table", ((2,), ((0,),)), 1] = 3
        p = replace(p, parameters=replace(p.parameters, auto_cap=tuple(structural.items())))
        selected = solve(p)
        self.assertEqual(selected.total, result.total)
        self.assertTrue(verify(p, certify(p, selected)))

        # Replace the exact small proofs by real LP prices from both images.
        packed = images(p)
        records = []
        for image in packed:
            (group,) = image.components()
            relaxation = Relaxation(image, group)
            rules, _ = relaxation.seed()
            proof, _ = relaxation.lp(rules, 3)
            self.assertEqual(proof[0], "dual")
            records.append((proof_record(group, proof),))
        certificate = certify(p, selected.certificate[2], selected.certificate[4],
                              selected.certificate[5], proofs=tuple(records))
        self.assertTrue(verify(p, certificate))

    def test_packed_every_occurrence(self):
        for p in (walkthrough_a(), walkthrough_b(), wrappers((1, 2, 99, 100, 500)),
                  mode_example(False, 1), mode_example(True, 1), layered()):
            for image in images(p):
                lib = decode(image.blob, p.signature)
                for where, record in image.records.items():
                    task, row = where
                    raw = run(lib, p.tasks[task].rows[row].prompt, trace_events=True)
                    restored = unpack(record, image.sites, image.dictionary)
                    self.assertEqual((raw.invocations, raw.events, raw.ticks, raw.peak_paper),
                                     (restored.invocations, restored.events,
                                      restored.ticks, restored.peak_paper))
                    own = Ownership(raw, image.sites, raw=True)
                    self.assertEqual(own.descriptions, image.ownership(where).descriptions)
        for p, expected in ((walkthrough_a(), (221,)), (walkthrough_b(), (1022, 1139))):
            self.assertEqual(tuple(sum(map(len, i.records.values())) for i in images(p)), expected)

    def test_mode_familiarity(self):
        for table in (False, True):
            for cap in (0, 1):
                image = images(mode_example(table, cap))[0]
                for mask, task in ((1, 0), (2, 1)):
                    target = (("task", task), FULL)
                    mode = "table" if table else "def"
                    helper = 0 if table else 1
                    other = 3 - mask
                    constant = 2 if table else 7
                    expected = ((F(99, 8), F(113, 8)) if table else (F(165, 4), F(365, 8)))
                    if not cap:
                        expected = (15, 15) if table else (50, 50)
                    for grants, answer in (
                        (((mode, helper, mask), FULL), expected[0]),
                        (((mode, helper, other), FULL), expected[1]),
                        (target, expected[1]),
                        ((("task", 1 - task), FULL), expected[1]),
                    ):
                        load, _ = image.load(target, frozenset({grants}))
                        self.assertEqual(dict(load)[1] - constant, answer)

    def test_depths_and_monotonicity(self):
        image = images(wrappers((1, 2, 99, 100, 500)))[0]
        shallow, deep = (image.ownership((0, i)).descriptions[0] for i in (0, 4))
        self.assertEqual(shallow[2], ((0, 1), (1, 1), (2, 2)))
        self.assertEqual(deep[2], ((0, 1), (1, 1), (2, 501)))
        self.assertEqual(shallow[3:], deep[3:])
        self.assertIn((("task", 0), 3), image.lessons)
        image = images(wrappers((99, 100)))[0]
        self.assertEqual([k for (s, k) in image.vertices if s == ("def", 2, 1) and k != FULL],
                         [0, 1, 3, 7, 15, 31, 63])
        target = (("task", 0), FULL)
        preparation = frozenset()
        previous = image.load(target, preparation)[0]
        for vertex in image.vertices:
            if vertex != target:
                preparation |= {vertex}
                current = image.load(target, preparation)[0]
                self.assertLessEqual(image.a.cmp(current, previous), 0)
                previous = current


class LoadOracle:
    """A separate object per replay with exact, configurable synthetic lessons."""

    def __init__(self, blob, p, check, deployment, size, cold=2, warm=1, chain=False):
        self.blob, self.p, self.check = blob, p, check
        self.deployment, self.cold, self.warm = deployment, cold, warm
        self.a = Sums(p.alpha, check)
        self.vertices = tuple((("task", i), FULL) for i in range(size))
        self.lessons = {v: Lesson(True, ((i, 0, "def", 0),), frozenset(), frozenset())
                        for i, v in enumerate(self.vertices)}
        self.offers = {v: frozenset(self.vertices) - {v} for v in self.vertices}
        if chain:
            self.offers = {v: frozenset(self.vertices[max(0, i - 1):i])
                           for i, v in enumerate(self.vertices)}
        self.meters = ((1, 1),) * size

    def components(self):
        return (self.vertices,)

    def load(self, vertex, prepared=frozenset()):
        self.check()
        prepared = prepared & self.offers[vertex]
        cold = self.cold[vertex[0][1]] if isinstance(self.cold, tuple) else self.cold
        return self.a(self.warm if prepared else cold), self.lessons[vertex].exercises[0]

    def loads(self, vertex, prepared):
        yield self.load(vertex, prepared)


def oracle_pool(specs, **parameters):
    p = Parameters(**parameters)
    blobs = tuple(bytes([i]) for i in range(len(specs)))
    problem = replace(walkthrough_a(), pool=blobs, parameters=p)
    replays = []

    def make(problem, check, *, raw):
        images = [LoadOracle(blob, problem.parameters, check, *spec)
                  for blob, spec in zip(problem.pool, specs)]
        replays.append((raw, images))
        return images, ("oracle", problem.pool, problem.parameters.relative_gap.as_integer_ratio())

    return problem, replays, patch.object(engine, "replay", side_effect=make)


class I3Checks(unittest.TestCase):
    def test_packed_raw_prices_and_certificate(self):
        a = walkthrough_a(1, alpha=F(1, 2))
        b = walkthrough_b(alpha=F(1, 2), auto_cap=1)
        for p in (walkthrough_a(), walkthrough_b(), a, b, layered(),
                  mode_example(True, 1), mode_example(False, 1)):
            packed, manifest = replay(p, Budget(30).check, raw=False)
            raw, raw_manifest = replay(p, Budget(30).check, raw=True)
            self.assertEqual(manifest, raw_manifest)
            for encoded, direct in zip(packed, raw):
                self.assertEqual(encoded.meters, direct.meters)
                self.assertEqual(encoded.deployment, direct.deployment)
                self.assertEqual(encoded.lessons, direct.lessons)
                groups = encoded.components()
                self.assertEqual(groups, direct.components())
                self.assertEqual(encoded.offers, direct.offers)
                sites = {site: i for i, site in enumerate(encoded.dictionary)}
                for where in encoded.records:
                    independent = direct.trace(where)
                    self.assertEqual(encoded.trace(where), independent)
                    self.assertEqual(encoded.records[where], pack(independent, direct.sites, sites))
                for group in groups:
                    for vertex in group:
                        grants = allowed(group, vertex)
                        preparations = (frozenset(), grants, *(grants - {u} for u in encoded.offers[vertex] & grants))
                        for prepared in preparations:
                            self.assertEqual(tuple(encoded.loads(vertex, prepared)),
                                             tuple(direct.loads(vertex, prepared)))
                            self.assertEqual(encoded.load(vertex, prepared), direct.load(vertex, prepared))
            result = solve(p)
            self.assertTrue(result.meets_target)
            original = result.certificate
            i = p.pool.index(original[2])
            image = packed[i]
            graph = inspect(image, image.vertices, original[4], original[5])
            self.assertEqual(engine.recital(image, manifest, graph, image.components(), original[9]),
                             certify(p, result))
            self.assertTrue(verify(p, original))

    def test_pool_lp_closes_without_small_batches(self):
        p, replays, mocked = oracle_pool(
            [(100 + i % 4, 10 + i % 3) for i in range(24)],
            H=2, c=1, w_stage=1, w_edge=1, gamma=1, relative_gap=0, wall_clock=10)
        start = monotonic()
        with mocked, patch.object(engine, "small_batches", side_effect=AssertionError("enumeration")):
            with warnings.catch_warnings(record=True) as emitted:
                warnings.simplefilter("always")
                result = solve(p)
                self.assertEqual(result.status, "optimal")
                self.assertEqual(rational_cost(result.total), 120)
                self.assertEqual(result.lower, result.total)
                proofs = {record[1] for rs in result.certificate[9][0] for record in rs}
                self.assertIn("dual", proofs)
                self.assertLessEqual(proofs, {"dual", "floor", "zero"})
                self.assertEqual(certify(p, result), result.certificate)
                self.assertTrue(verify(p, result.certificate))
            self.assertEqual(emitted, [])
        self.assertEqual([raw for raw, _ in replays], [False, True, True, True])
        self.assertEqual(len({id(images[0]) for _, images in replays}), 4)
        self.assertLess(monotonic() - start, 10)

    def test_full_replay_timing_shapes(self):
        for p, expected in ((replay_pool(), {10, 11, 12}), (repeated_layers(), {60})):
            with self.subTest(images=len(p.pool)):
                self.assertEqual(sum(len(task.rows) for task in p.tasks), 454)
                packed = images(p)
                self.assertEqual({len(group) for image in packed for group in image.components()}, expected)
                with patch.object(engine, "small_batches", side_effect=AssertionError("enumeration")):
                    result = solve(p)
                self.assertTrue(result.meets_target)
                if len(p.pool) > 1:
                    self.assertEqual(result.status, "optimal")
                self.assertEqual(certify(p, result), result.certificate)
                self.assertTrue(verify(p, result.certificate))

    def test_matching_floor_chain(self):
        p, _, mocked = oracle_pool([(100, 60, (1,) + (2,) * 59, 1, True)],
                                   H=1, c=1, w_stage=1, w_edge=1, gamma=1,
                                   relative_gap=0, wall_clock=10)
        with mocked, patch.object(engine, "small_batches", side_effect=AssertionError("enumeration")):
            result = solve(p)
            self.assertEqual(result.status, "optimal")
            self.assertEqual(rational_cost(result.total), 219)
            self.assertEqual(len(result.certificate[5]), 59)
            self.assertTrue(verify(p, certify(p, result)))

    def test_barrier_and_small_proof_match_exhaustive_graphs(self):
        p, replays, mocked = oracle_pool([(100, 2, 4, 1), (101, 3, 4, 1), (500, 3)],
                                        H=4, c=1, w_stage=1, w_edge=1, gamma=1,
                                        relative_gap=0, wall_clock=10)
        priced, separated, enumerated = set(), set(), set()
        attempts = []
        lp, additions, small = Relaxation.lp, Relaxation.additions, engine.small_batches

        def weak(relaxation, *args):
            blob = relaxation.image.blob
            attempts.append(blob)
            if blob == p.pool[1] and attempts.count(blob) == 1:
                self.assertIn(p.pool[0], priced)
                return None, None
            _, primal = lp(relaxation, *args)
            self.assertIsNotNone(primal)
            priced.add(blob)
            return engine.ZERO, primal

        def separate(relaxation, *args):
            yield from additions(relaxation, *args)
            separated.add(relaxation.image.blob)

        def enumerate_after_barrier(image, *args):
            self.assertGreaterEqual(attempts.count(p.pool[1]), 2)
            self.assertEqual(priced, set(p.pool[:2]))
            self.assertEqual(separated, priced)
            self.assertIn(image.blob, priced)
            enumerated.add(image.blob)
            return small(image, *args)

        with (mocked, patch.object(Relaxation, "lp", weak), patch.object(Relaxation, "additions", separate),
              patch.object(engine, "small_batches", enumerate_after_barrier)):
            result = solve(p)
            self.assertEqual(result.status, "optimal")
            self.assertTrue(enumerated)
            self.assertTrue(verify(p, certify(p, result)))
        prices = []
        for image in replays[0][1]:
            edges = sorted(((u, v) for u in image.vertices for v in image.vertices if u != v), key=edge_order)
            for size in range(len(edges) + 1):
                for covers in combinations(edges, size):
                    try:
                        graph = inspect(image, image.vertices, image.vertices, covers)
                    except ValueError:
                        continue
                    prices.append(image.deployment + dict(graph.cost)[1])
        self.assertEqual(rational_cost(result.total), min(prices))

    def test_no_lp_share_keeps_exact_behind_barrier(self):
        p, _, mocked = oracle_pool([(100, 2, 4, 1)], H=4, c=1, w_stage=1, w_edge=1,
                                   gamma=1, relative_gap=0, wall_clock=10)
        budget = Budget(10)
        with mocked:
            images, _ = engine.replay(p, budget.check, raw=False)
        pool = engine.PoolSearch(images, tuple(image.components() for image in images), budget)
        search, = pool.states[0].searches
        with (patch.object(budget, "spendable", return_value=0),
              patch.object(Relaxation, "lp", side_effect=AssertionError("unfunded LP")),
              patch.object(engine, "small_batches", side_effect=AssertionError("early exact search"))):
            list(pool.sweep())
            self.assertFalse(pool.enumerate_turn(search))
        with patch.object(Relaxation, "lp", return_value=(engine.ZERO, None)) as lp:
            list(pool.sweep())
            lp.assert_called_once()
        self.assertTrue(pool.barrier_clear())

    def test_lp_primal_separates_before_small_batches_without_duals(self):
        native, additions, small = Budget.native_lp, Relaxation.additions, engine.small_batches
        for missing in (True, False):
            with self.subTest(missing=missing):
                p, _, mocked = oracle_pool([(100, 2, 4, 1)], H=4, c=1, w_stage=1, w_edge=1,
                                           gamma=1, relative_gap=0, wall_clock=10)
                events = []

                def incomplete_duals(budget, *args, **kwargs):
                    result = native(budget, *args, **kwargs)
                    self.assertTrue(result.success)
                    if missing:
                        result.ineqlin.marginals = None
                    else:
                        result.lower.marginals[0] = float("nan")
                    return result

                def separate(relaxation, rules, primal):
                    yield from additions(relaxation, rules, primal)
                    events.append("separated")

                def enumerate_after_separation(*args):
                    self.assertIn("separated", events)
                    events.append("enumerated")
                    return small(*args)

                with (mocked, patch.object(Budget, "native_lp", incomplete_duals),
                      patch.object(Relaxation, "additions", separate),
                      patch.object(Relaxation, "check_dual", side_effect=AssertionError("dual bound")),
                      patch.object(engine, "small_batches", enumerate_after_separation)):
                    result = solve(p)
                    self.assertEqual(result.status, "optimal")
                    self.assertIn("enumerated", events)
                    self.assertTrue(verify(p, certify(p, result)))

    def test_parked_exact_resumes_after_polish_stalls(self):
        for other_wins in (False, True):
            with self.subTest(other_wins=other_wins):
                # Image 0 controls the open gap, but its heuristic starts stall.
                # Image 1 parks at its first upper. Image 2 parks on deployment.
                specs = [(162, 13, 1, 1), (180, 2, 10, 9 if other_wins else 1)]
                if other_wins:
                    specs.append((181, 2, 10, 1))
                p, _, mocked = oracle_pool(specs, H=10, c=1, w_stage=1, w_edge=2,
                                           gamma=1, relative_gap=F(1, 10), wall_clock=10)
                events = []
                repair = Incumbents.repair_trials

                def stalled_repair(incumbents, *args, **kwargs):
                    if incumbents.image.blob != b"\x00":
                        return (yield from repair(incumbents, *args, **kwargs))
                    yield None

                def stalled_polish(incumbents, graph):
                    events.append(("polish", incumbents.image.blob))
                    yield None

                exact = engine.small_batches

                def delayed_exact(image, component, graph):
                    for _ in range(2):
                        events.append(("exact", image.blob))
                        yield graph
                    return (yield from exact(image, component, graph))

                with (mocked, patch.object(Incumbents, "repair_trials", stalled_repair),
                      patch.object(Incumbents, "polish_trials", stalled_polish),
                      patch.object(engine, "small_batches", delayed_exact)):
                    result = solve(p)
                    self.assertTrue(result.meets_target)
                    expected = bytes([2 if other_wins else 1])
                    self.assertEqual(result.certificate[2], expected)
                    self.assertLess(rational_cost(result.total), 200)
                    self.assertGreaterEqual(events.count(("exact", expected)), 2)
                    self.assertLess(events.index(("polish", expected)), events.index(("exact", expected)))
                    kinds = {record[1] for rs in result.certificate[9][0] for record in rs}
                    self.assertLessEqual(kinds, {"zero", "floor", "dual", "exclude-dual"})
                    self.assertTrue(verify(p, certify(p, result)))

    def test_parked_improvement_yields_to_open_exact_rounds(self):
        p, _, mocked = oracle_pool([(162, 2, 1, 1), (180, 2, 10, 9), (181, 2, 10, 9)],
                                   H=10, c=1, w_stage=1, w_edge=2, gamma=1,
                                   relative_gap=F(1, 10), wall_clock=10)
        open_blob, *parked_blobs = p.pool
        events = []
        repair = Incumbents.repair_trials
        exact = engine.small_batches

        def stalled_open_repair(incumbents, *args, **kwargs):
            if incumbents.image.blob != open_blob:
                return (yield from repair(incumbents, *args, **kwargs))
            yield None

        def slow_polish(incumbents, graph):
            for _ in range(4):
                events.append(incumbents.image.blob)
                yield from (None for _ in range(engine.TRIALS))

        def delayed_exact(image, component, graph):
            self.assertEqual(image.blob, open_blob)
            for _ in range(24):
                events.append(open_blob)
                yield graph
            return (yield from exact(image, component, graph))

        with (mocked, patch.object(Relaxation, "lp", return_value=(engine.ZERO, None)),
              patch.object(Incumbents, "repair_trials", stalled_open_repair),
              patch.object(Incumbents, "polish_trials", slow_polish),
              patch.object(engine, "small_batches", delayed_exact)):
            result = solve(p)
            self.assertTrue(result.meets_target)
            self.assertEqual(result.certificate[2], open_blob)
            self.assertTrue(verify(p, result.certificate))
        parked_visits = [blob for blob in events if blob in parked_blobs]
        self.assertCountEqual(parked_visits[:2], parked_blobs)
        self.assertEqual(parked_visits[:4], parked_visits[:2] * 2)
        self.assertFalse(any(a in parked_blobs and b in parked_blobs
                             for a, b in zip(events, events[1:])), events)

    def test_feasible_survives_interruption_after_certificate_check(self):
        p = walkthrough_a()
        check = engine.check_certificate
        for phase in ("bookkeeping", "bound check"):
            with self.subTest(phase=phase):
                checked = []
                interrupted = []

                def check_then_interrupt(images, manifest, components, certificate, *args):
                    if certificate[9] is not None:
                        self.assertEqual(phase, "bound check")
                        self.assertEqual(len(checked), 1)
                        interrupted.append(phase)
                        raise ResourceLimit("bound check interrupted")
                    result = check(images, manifest, components, certificate, *args)
                    checked.append(result)
                    return result

                def interrupt_bookkeeping():
                    if phase == "bookkeeping" and checked and not interrupted:
                        interrupted.append(phase)
                        raise ResourceLimit("post-check bookkeeping interrupted")
                    return monotonic()

                with (patch.object(engine, "check_certificate", side_effect=check_then_interrupt),
                      patch.object(engine, "monotonic", interrupt_bookkeeping)):
                    result = solve(p)
                self.assertEqual(interrupted, [phase])
                self.assertEqual(len(checked), 1)
                self.assertIs(result, checked[0])
                self.assertEqual(result.status, "feasible")
                self.assertIsNone(result.lower)
                self.assertIsNone(result.certificate[9])
                self.assertTrue(verify(p, certify(p, result)))

    def test_record_cleanup_after_temporary_file_failure(self):
        records = Records.__new__(Records)
        with patch("mastery_dag.h3.trace.TemporaryFile", side_effect=PermissionError):
            with self.assertRaises(PermissionError):
                records.__init__()
        records.__del__()

    def test_native_deadline_covers_partial_messages(self):
        budget = Budget(2)
        parent, worker = socketpair()
        with parent, worker:
            budget.connection = parent
            parent.setblocking(False)
            write(worker.fileno(), frame_length("!i", 100) + b"incomplete")
            with self.assertRaises(TimeoutError):
                budget.await_worker(monotonic() + 0.02)
            with self.assertRaises(TimeoutError):
                budget.send_worker(b" " * 1024**2, monotonic() + 0.02)

    def test_native_partial_message_restarts_worker(self):
        for ready in (False, True):
            with self.subTest(ready=ready):
                budget = Budget(10)
                self.addCleanup(budget.close_worker)
                parent, peer = socketpair()
                self.addCleanup(peer.close)
                parent.setblocking(False)
                worker = Mock(pid=None)
                budget.worker, budget.connection, budget.worker_ready = worker, parent, ready
                write(peer.fileno(), frame_length("!i", 100) + b"incomplete")
                with patch.object(engine.os, "readv", wraps=engine.os.readv) as reads:
                    def check():
                        if ready and reads.call_count == 2:
                            raise ResourceLimit("H3 wall-clock budget exhausted")

                    with patch.object(budget, "check", side_effect=check):
                        if ready:
                            with self.assertRaises(ResourceLimit):
                                budget.native_lp([1.0], deadline=monotonic() + 1, share=1,
                                                 method="highs-ds")
                        else:
                            self.assertIsNone(budget.native_lp([1.0], deadline=monotonic() + 0.05,
                                                               share=1, method="highs-ds"))
                    self.assertEqual(reads.call_count, 2)
                worker.kill.assert_called_once_with()
                worker.wait.assert_called_once_with()
                self.assertIsNone(budget.worker)
                self.assertIsNone(budget.connection)
                self.assertFalse(budget.worker_ready)
                self.assertEqual(parent.fileno(), -1)
                result = budget.native_lp([1.0], deadline=monotonic() + 5, share=1,
                                          method="highs-ds", bounds=[(2, None)])
                self.assertTrue(result.success)
                self.assertEqual(tuple(result.x), (2.0,))
                budget.close_worker()

    def test_small_proof_timeout_preserves_compact_gap(self):
        p, _, mocked = oracle_pool([(100, 2, 4, 1)], H=4, c=1, w_stage=1, w_edge=1,
                                   gamma=1, relative_gap=0, wall_clock=10)
        original = engine.check_proof
        checked = []

        def interrupt(image, group, kind, data, value):
            checked.append(kind)
            if kind == "small":
                self.assertIn("floor", checked[:-1])
                raise ResourceLimit("small proof interrupted")
            return original(image, group, kind, data, value)

        with mocked:
            with (patch.object(Relaxation, "lp", return_value=(engine.ZERO, None)),
                  patch.object(engine, "check_proof", side_effect=interrupt)):
                result = solve(p)
            self.assertEqual(checked[-1], "small")
            self.assertEqual(result.status, "feasible")
            self.assertFalse(result.meets_target)
            self.assertEqual(rational_cost(result.lower), 102)
            self.assertEqual(rational_cost(result.gap[0]),
                             rational_cost(result.total) - rational_cost(result.lower))
            self.assertTrue(verify(p, certify(p, result)))

    def test_singleton_infeasible_and_zero_upper(self):
        p, _, mocked = oracle_pool([(0, 1, 2, 2)], H=1, relative_gap=0, wall_clock=10)
        with mocked, patch.object(Relaxation, "lp", side_effect=AssertionError("singleton LP")):
            result = solve(p)
            self.assertEqual(result.status, "infeasible")
            _, kind, rows, _ = result.certificate[2][0][0]
            self.assertEqual(kind, "exclude-dual")
            self.assertEqual(tuple(row[0] for row in rows), ("infeasible", "obligation"))
            self.assertTrue(verify(p, certify(p, result)))

        p, _, mocked = oracle_pool([(1, 2), (0, 1, 0, 0), (2, 3)], H=1, c=0,
                                   w_stage=0, w_edge=0, gamma=0, relative_gap=0, wall_clock=10)
        budgets, memory_samples = [], []

        class ObservedBudget(Budget):
            def __init__(self, seconds):
                super().__init__(seconds)
                budgets.append(self)

            def memory(self):
                memory = super().memory()
                memory_samples.append(memory)
                return memory

        with (mocked, patch.object(Relaxation, "lp", side_effect=AssertionError("dominated LP")),
              patch.object(engine, "Budget", ObservedBudget)):
            result = solve(p)
            budget, = budgets
            self.assertLess(budget.checks, 256)
            self.assertGreaterEqual(len(memory_samples), 2)
            self.assertGreater(budget.stats["peak_bytes"], 0)
            self.assertEqual(budget.stats["peak_bytes"], max(memory_samples))
            self.assertEqual(result.status, "optimal")
            self.assertEqual(result.total, ())
            self.assertEqual(result.gap, ((), encode_sum(Sums(F(0), lambda: None)(1))))
            self.assertTrue(verify(p, certify(p, result)))

    def test_failed_first_repair_advances_round_robin(self):
        p, _, mocked = oracle_pool([(100, 2), (101, 2), (102, 2)], H=2, c=2,
                                   w_stage=1, relative_gap=F(1, 20), wall_clock=10)
        visits = []
        repair = Incumbents.repair_trials

        def fail_cheapest(incumbents, *args, **kwargs):
            blob = incumbents.image.blob
            visits.append(blob)
            if blob != b"\x00":
                return (yield from repair(incumbents, *args, **kwargs))
            yield None

        with mocked, patch.object(Incumbents, "repair_trials", fail_cheapest):
            result = solve(p)
            self.assertEqual(visits, [b"\x00", b"\x01"])
            self.assertTrue(result.meets_target)
            self.assertEqual(result.certificate[2], b"\x01")
            self.assertTrue(verify(p, certify(p, result)))


class CertificateChecks(unittest.TestCase):
    def test_bad_parameters(self):
        cases = (dict(w_j=True), dict(w_j=(("UNKNOWN", 1),)), dict(w_j=(("ROW", float("inf")),)),
                 dict(w_j=(("ROW", True),)), dict(w_j=(("ENTRY", 1), ("ENTRY", 2))),
                 dict(auto_cap=((("def", True), 1),)), dict(auto_cap=((("def", 256), 1),)),
                 dict(auto_cap=((("table", 32), 1),)), dict(auto_cap=((("def", b"bad", 0), 1),)),
                 dict(alpha=True), dict(relative_gap=1), dict(wall_clock=-1))
        for case in cases:
            with self.subTest(case=case), self.assertRaises(ValueError):
                Parameters(H=11, **case)
        with self.assertRaisesRegex(ValueError, "misses observed"):
            solve(walkthrough_a(w_j=(("ENTRY", 1),)))

    def test_feasibility_tampering(self):
        p = walkthrough_a()
        cert = solve(p).certificate
        edge = cert[5][0]
        bad_vertex = (("task", False), FULL)
        self.assertFalse(verify(p, replace_item(cert, 4, (bad_vertex, cert[4][1]))))
        self.assertFalse(verify(p, replace_item(cert, 5, (*cert[5], edge[::-1]))))
        self.assertFalse(verify(p, replace_item(cert, 5, (edge[::-1],))))
        self.assertFalse(verify(p, replace_item(cert, 8, replace_item(cert[8], 0, ()))))
        bound = replace_item(cert[9], 0, ((),))
        self.assertFalse(verify(p, replace_item(cert, 9, bound)))
        self.assertFalse(verify(p, replace_item(cert, 9, list(cert[9]))))
        proof = cert[9][0][0][0]
        malformed = ((replace_item(proof, 1, None),),)
        self.assertFalse(verify(p, replace_item(cert, 9, replace_item(cert[9], 0, malformed))))
        reverse = tuple(reversed(edge))
        with self.assertRaisesRegex(ValueError, "non-strict"):
            certify(p, p.pool[0], cert[4], (reverse,))
        low = replace(p, parameters=replace(p.parameters, H=10))
        _, low_manifest = replay(low, Budget(30).check, raw=True)
        self.assertFalse(verify(low, replace_item(cert, 1, low_manifest)))
        with self.assertRaisesRegex(ValueError, "exceeds H"):
            certify(low, p.pool[0], cert[4], cert[5])

    def test_dual_tampering(self):
        p = walkthrough_b(alpha=F(1, 2), c=F(1, 2))
        p = replace(p, pool=p.pool[1:])
        result = solve(p)
        image, = images(p)
        group, = image.components()
        relaxation = Relaxation(image, group)
        rules, _ = relaxation.seed()
        proof, _ = relaxation.lp(rules, 3)
        certificates = ((proof_record(group, proof),),)
        cert = certify(p, p.pool[0], result.certificate[4], result.certificate[5],
                       proofs=certificates)
        self.assertTrue(verify(p, cert))

        def mutate(rows):
            record = replace_item(certificates[0][0], 2, rows)
            return replace_item(cert, 9, replace_item(cert[9], 0, ((record,),)))

        rows = proof[1]
        first = rows[0]
        self.assertFalse(verify(p, mutate((replace_item(first, 3, (10**9, 1)), *rows[1:]))))
        hinge_rows = []
        for tag in ("cold-hinge", "hinge-exclusion"):
            rule = next(rule for rule in sorted(rules, key=dual_order)
                        if rule[0] == tag and rule[2][-1][0] and rule[2][-2][0])
            hinge_rows.append((*rule, (1, 1024)))
        hinge_rows = tuple(hinge_rows)
        hinge_proof = proof_record(group, ("dual", hinge_rows, ()))
        hinges = certify(p, p.pool[0], result.certificate[4], result.certificate[5],
                         proofs=((hinge_proof,),))
        self.assertTrue(verify(p, hinges))
        for row_index, row in enumerate(hinge_rows):
            tag, vertex, args, multiplier = row
            for floor_index in (-1, -2):
                bad = (tag, vertex, replace_item(args, len(args) + floor_index, (999, 1)),
                       multiplier)
                tampered = replace_item(hinge_proof, 2, replace_item(hinge_rows, row_index, bad))
                bound = replace_item(hinges[9], 0, ((tampered,),))
                self.assertFalse(verify(p, replace_item(hinges, 9, bound)))

    def test_unusable_lp_results(self):
        from numpy import zeros
        from scipy.optimize import OptimizeResult

        image, = images(walkthrough_a())
        group, = image.components()
        relaxation = Relaxation(image, group)
        rules, _ = relaxation.seed()
        primal = [0.0] * len(relaxation.fees)
        marginals = zeros(len(rules))
        nonfinite = marginals.copy()
        nonfinite[0] = float("nan")
        feasible = dict(status=0, success=True, x=primal, ineqlin=OptimizeResult(marginals=marginals),
                        lower=OptimizeResult(marginals=zeros(len(primal))))
        for fields in (dict(x=None), dict(x=primal[:-1]), dict(x=[float("inf"), *primal[1:]])):
            result = OptimizeResult(feasible | fields)
            with self.subTest(fields=fields), patch("scipy.optimize.linprog", return_value=result):
                self.assertEqual(relaxation.lp(rules, 1), (None, None))

        for fields in (dict(ineqlin=None), dict(ineqlin=OptimizeResult()),
                       dict(ineqlin=OptimizeResult(marginals=nonfinite)), dict(lower=None),
                       dict(lower=OptimizeResult()),
                       dict(lower=OptimizeResult(marginals=[float("inf"), *primal[1:]]))):
            result = OptimizeResult(feasible | fields)
            with self.subTest(fields=fields), patch("scipy.optimize.linprog", return_value=result):
                self.assertEqual(relaxation.lp(rules, 1), (None, dict.fromkeys(relaxation.fees, F(0))))

        excluded = OptimizeResult(status=2, success=False)
        for prices in (None, [float("inf"), *marginals[1:]]):
            alternative = OptimizeResult(success=True, x=prices)
            results = excluded, alternative
            with self.subTest(prices=prices), patch("scipy.optimize.linprog", side_effect=results):
                self.assertEqual(relaxation.lp(rules, 1), (None, None))

    def test_large_three_layer_component(self):
        p = layered()
        image, = images(p)
        group, = image.components()
        self.assertEqual(len(group), 60)
        start = monotonic()
        result = solve(p)
        self.assertTrue(result.meets_target)
        solver_certificate = certify(p, result)
        self.assertTrue(verify(p, solver_certificate))
        self.assertEqual(len([v for v in solver_certificate[4] if v[0][0] == "def"]), 3)
        relaxation = Relaxation(image, group)
        rules, _ = relaxation.seed()
        proof, _ = relaxation.lp(rules, 3)
        self.assertEqual(proof[0], "dual")
        certificate = certify(p, p.pool[0], solver_certificate[4], solver_certificate[5],
                              proofs=((proof_record(group, proof),),))
        self.assertTrue(verify(p, certificate))
        self.assertGreater(rational_cost(certificate[9][1]), image.deployment)
        _, passes = comparison(image, cost(certificate[8][-1]), cost(certificate[9][1]))
        self.assertTrue(passes)
        self.assertLess(monotonic() - start, 10)

    def test_non_dyadic_dual_separation(self):
        p = layered()
        # The seed LP lies outside this gap. The separated LP closes it.
        p = replace(p, tasks=p.tasks[:10], test_ids=p.test_ids[:10],
                    parameters=replace(p.parameters, c=3, w_edge=F(1, 10), relative_gap=F(9, 500)))
        image, = images(p)
        group, = image.components()
        self.assertGreater(len(group), 12)
        relaxation = Relaxation(image, group)
        seed, evidence = relaxation.seed()
        with warnings.catch_warnings(record=True) as emitted:
            warnings.simplefilter("always")
            result = solve(p)
        self.assertEqual(emitted, [])
        self.assertTrue(result.meets_target)
        certificate = certify(p, result)
        self.assertTrue(verify(p, certificate))
        ((record,),) = certificate[9][0]
        _, kind, prices, lower = record
        self.assertEqual(kind, "dual")
        floor_value = relaxation.forced_floor(evidence)
        self.assertLess(image.a.cmp(floor_value, cost(lower)), 0)
        _, floor_passes = comparison(image, cost(result.total), image.a.add(image.a(image.deployment), floor_value))
        self.assertFalse(floor_passes)
        self.assertTrue({"cold-edge", "cold-hinge"} <= {tag for tag, *_ in prices})
        self.assertTrue(any(price[:3] not in seed for price in prices))

        floor = proof_record(group, ("floor", evidence, floor_value))
        floor_cert = certify(p, p.pool[0], certificate[4], certificate[5], proofs=((floor,),))
        self.assertTrue(verify(p, floor_cert))
        (target, excluded), *rest = evidence
        for pair in ((target, target), (excluded, target)):
            tampered = replace_item(floor, 2, (pair, *rest))
            bound = replace_item(floor_cert[9], 0, ((tampered,),))
            self.assertFalse(verify(p, replace_item(floor_cert, 9, bound)))

    def test_unstarted_image_counts_deployment_and_verifier_replays_pool(self):
        p = walkthrough_b()
        result = solve(replace(p, pool=p.pool[:1]))
        visits = {}

        def counted(row, key):
            def accepts(output):
                visits[key] = visits.get(key, 0) + 1
                return row.accepts(output)
            return replace(row, accepts=accepts)

        p = replace(p, tasks=tuple(
            replace(task, rows=tuple(counted(row, (t, r)) for r, row in enumerate(task.rows)))
            for t, task in enumerate(p.tasks)))
        pool = images(p)
        proof = tuple(tuple(proof_record(group, ("zero", (), ())) for group in image.components())
                      for image in pool)
        cert = certify(p, p.pool[0], result.certificate[4], result.certificate[5], proofs=proof)
        visits.clear()
        self.assertTrue(verify(p, cert))
        self.assertEqual(visits, {(0, i): 2 for i in range(16)})
        self.assertEqual(rational_cost(cert[9][1]), min(image.deployment for image in pool))

    def test_all_infeasible_replays_exclusion(self):
        p = walkthrough_a(0)
        p = replace(p, parameters=replace(p.parameters, H=10))
        result = solve(p)
        self.assertEqual(result.status, "infeasible")
        cert = certify(p, result)
        self.assertEqual(cert[2][0][0][1], "exclude-dual")
        self.assertTrue(verify(p, cert))
        self.assertFalse(verify(p, replace_item(cert, 2, ((),))))
        large = layered()
        large = replace(large, parameters=replace(large.parameters, H=3))
        excluded = solve(large)
        self.assertEqual(excluded.status, "infeasible")
        exclusion = certify(large, excluded)
        self.assertEqual(exclusion[2][0][0][1], "exclude-dual")
        self.assertTrue(verify(large, exclusion))
        record = exclusion[2][0][0]
        obligation = next(price for price in record[2] if price[0] == "obligation")
        for prices in ((), (obligation,)):
            tampered = replace_item(record, 2, prices)
            self.assertFalse(verify(large, replace_item(exclusion, 2, ((tampered,),))))

    def test_exact_arithmetic_canonical_and_near_cancel(self):
        a = Sums(F(1, 2), lambda: None)
        self.assertEqual(a.ranks(((2, F(-1)), (8, F(2)))), ())
        self.assertEqual(a.sign(a.ranks(((1, F(-707106781186547524400844362104849, 10**33)),
                                         (2, F(1))))), 1)
        self.assertEqual(encode_sum(a.ranks(((8, F(2)),))), ((2, 2, 1),))

    def test_budget_stop(self):
        p = walkthrough_a(wall_clock=0)
        self.assertEqual(solve(p).status, "unknown")


if __name__ == "__main__":
    unittest.main(verbosity=2)
