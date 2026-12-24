"""Executable checks of the H3 replay and optimization contract."""

from dataclasses import replace
from fractions import Fraction as F
from hashlib import sha256
from time import monotonic
import unittest
from unittest.mock import patch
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
from mastery_dag.h3.engine import Budget, comparison, proof_record
from mastery_dag.h3.exact import Sums, encode_sum
from mastery_dag.h3.pricing import FULL, replay
from mastery_dag.h3.trace import Ownership, unpack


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
        feasible = dict(status=0, success=True, x=primal, ineqlin=OptimizeResult(marginals=marginals))
        for fields in (dict(x=None), dict(x=[float("inf"), *primal[1:]]), dict(ineqlin=None),
                       dict(ineqlin=OptimizeResult(marginals=None)),
                       dict(ineqlin=OptimizeResult(marginals=nonfinite))):
            result = OptimizeResult(feasible | fields)
            with self.subTest(fields=fields), patch("scipy.optimize.linprog", return_value=result):
                self.assertEqual(relaxation.lp(rules, 1), (None, None))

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
        self.assertEqual(cert[2][0][0][1], "exclude-small")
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
