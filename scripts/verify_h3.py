"""Executable checks of the H3 replay and optimization contract."""

from dataclasses import replace
from fractions import Fraction as F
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
    canonical_skill,
)
from mastery_dag.h1.codec import _image
from mastery_dag.h2.model import TaskRow, TaskSpec, checked_image
from mastery_dag.h3 import Parameters, Problem, solve, verify
from mastery_dag.h3.bounds import Relaxation
from mastery_dag.h3 import engine
from mastery_dag.h3.engine import Budget, ComponentBound, ResourceLimit, comparison
from mastery_dag.h3.graph import allowed, edge_order, inspect
from mastery_dag.h3.incumbent import Incumbents
from mastery_dag.h3.exact import Sums
from mastery_dag.h3.pricing import FULL, Lesson, replay
from mastery_dag.i1 import codec as i1_codec, syntax as i1
from mastery_dag.i1.canonical import canonical_order_key
from mastery_dag.i1.pricing import DEFAULT_WEIGHTS


def clause(*boxes, kind=G.TRUE, wires=(), aux=0):
    return Clause(Guard(kind, wires, aux), boxes)


def box(op, *wires, aux=0):
    return Box(op, wires, aux)


def tree(*variants):
    return TreeDecl(tuple(Variant(v) for v in variants))


def problem(signature, sorts, libraries, task_rows, *, dialect="h1", **prices):
    tasks = []
    ids = []
    for name, rows in task_rows:
        tasks.append(TaskSpec(name, tuple(
            TaskRow(prompt, lambda actual, expected=expected: actual == expected, expected)
            for prompt, expected in rows)))
        ids.append(tuple(f"{name}/{i}" for i in range(len(rows))))
    if dialect == "i1":
        pool = tuple(i1_codec.encode(lib, signature) for lib in libraries)
    else:
        pool = tuple(checked_image(lib, signature, sorts, Profile())[0] for lib in libraries)
    return Problem(signature, sorts, tasks, pool, Parameters(relative_gap=0, **prices), ids,
                   dialect=dialect)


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


def images(p):
    return replay(p, Budget(30).check)


def rational_cost(value):
    return dict(value).get(1, F())


def with_bounds(p, result, pool, proofs):
    groups = tuple(image.components() for image in pool)
    lower = engine.bound_value(pool, groups, proofs, engine.check_proof)
    image = pool[p.pool.index(result.image)]
    gap, passes = comparison(image, result.total, lower)
    status = "optimal" if lower == result.total else "within_gap" if passes else "feasible"
    return replace(result, status=status, lower=lower, gap=gap, meets_target=passes, proof=proofs)


class Walkthroughs(unittest.TestCase):
    def test_a(self):
        for cap, expected in ((32, "72.276626"), (1, "72.276626"), (0, "73.026626")):
            with self.subTest(cap=cap):
                p = walkthrough_a(cap)
                result = solve(p)
                self.assertEqual(result.status, "optimal")
                self.assertEqual(rational_cost(result.total), F(expected))
                self.assertTrue(verify(p, result))
                expected_edges = ((((("task", 0), FULL), (("task", 1), FULL)),) if cap else ())
                self.assertEqual(result.graph.covers, expected_edges)

    def test_b(self):
        p = walkthrough_b()
        self.assertEqual(tuple(map(len, p.pool)), (202, 191))
        for item, expected in zip(p.pool, ("214.880090", "195.392114")):
            single = replace(p, pool=(item,))
            result = solve(single)
            self.assertEqual(result.status, "optimal")
            self.assertEqual(rational_cost(result.total), F(expected))
            self.assertTrue(verify(single, result))
        for cap, expected in ((32, "195.392114"), (1, "195.517114")):
            current = replace(p, parameters=replace(p.parameters, auto_cap=cap))
            result = solve(current)
            self.assertEqual(rational_cost(result.total), F(expected))
            self.assertEqual(result.graph.covers, (
                ((("def", 1, 1), FULL), (("task", 0), 1)),
                ((("def", 2, 31), FULL), (("def", 1, 1), FULL)),
                ((("task", 0), 1), (("task", 0), FULL)),
            ))
            self.assertTrue(verify(current, result))

    def test_b_repetition_and_pool_policies(self):
        p = walkthrough_b()
        weights = (("ENTRY", F(1, 2)), ("CONSTRUCTOR", 1), ("SPLIT", 1), ("CALL", 1),
                   ("EQUAL", 1), ("IDENTITY", 0))
        caps = ((("def", 1), 32), (("def", 31), 1), (("table", 31), 2), (("def", 255), 0))
        p = replace(p, parameters=replace(p.parameters, alpha=F(1, 2), w_j=weights, auto_cap=caps))
        result = solve(p)
        self.assertEqual(result.status, "optimal")
        self.assertEqual(result.total, (
            (1, F("191.142114") + F(21, 8)), (2, F(7, 8)), (3, F(1, 8))))
        self.assertTrue(verify(p, result))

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
        self.assertTrue(verify(p, selected))

        # Check real LP bounds for both images against independent replay.
        pool = images(p)
        records = []
        for image in pool:
            (group,) = image.components()
            relaxation = Relaxation(image, group)
            rules, _ = relaxation.seed()
            proof, _ = relaxation.lp(rules, 3)
            self.assertEqual(proof[0], "dual")
            records.append((ComponentBound(group, *proof[:2]),))
        self.assertTrue(verify(p, with_bounds(p, selected, pool, tuple(records))))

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


def ibox(op, *wires, aux=0):
    return i1.Box(op, wires, aux)


class I1Checks(unittest.TestCase):
    def test_walkthrough_b(self):
        op = i1.Op
        sorts = (EnumDecl(8), i1.WordDecl(3), EnumDecl(5), i1.WordDecl(5))
        signature = i1.PublicSignature(entries=(4, 6), answer=4)
        rows = tuple((a, b, state, (a+b+state) % 8, int(a+b+state >= 8))
                     for a in range(8) for b in range(5) for state in range(2))
        table = Table((3, 5, BOOL, 3, BOOL), rows)
        root = i1.Def((4, 6, 4), (i1.Clause(boxes=(
            ibox(op.EMPTY, 3, aux=4), ibox(op.LITERAL, 4),
            ibox(op.CALL, 0, 1, 4, 3, 2, aux=1))),))
        sweep = i1.Def((4, 6, BOOL, 4, 4), (
            i1.Clause(i1.Guard(i1.GuardKind.NONEMPTY, (0,)), (
                ibox(op.END_R, 0, 5, 6, aux=4), ibox(op.END_R, 1, 7, 8, aux=6),
                ibox(op.TABLE, 5, 7, 2, 9, 10), ibox(op.END_L, 11, 9, 3, aux=4),
                ibox(op.CALL, 6, 8, 10, 11, 4, aux=1))),
            i1.Clause(i1.Guard(i1.GuardKind.EMPTY, (0,)), (
                ibox(op.EMPTY, 1, aux=6), ibox(op.EQUAL, 3, 4))),
        ))
        library = i1.Library(sorts, (table,), (root, sweep), 0)
        tasks = tuple((str(n), ((Prompt(signature, (), ((7,) * n, (4,) * n)),
                                 (n, *((4,) * (n - 1)), 3)),)) for n in (1, 5, 20))
        p = problem(signature, sorts, (library,), tasks, dialect="i1", H=100, c=100, gamma=0)
        image, = images(p)
        self.assertEqual(len(image.blob) * 8, 2328)
        self.assertEqual(image.meters, ((9582, 424), (43734, 1048), (171804, 3328)))
        trained = (("table", 0, 7), FULL)
        for i, n in enumerate((1, 5, 20)):
            target = (("task", i), FULL)
            self.assertEqual(rational_cost(image.load(target)[0]), F(41, 8) + n * F(17, 4))
            self.assertEqual(rational_cost(image.load(target, frozenset({trained}))[0]),
                             F(41, 8) + n * F(5, 2))
        limited, = images(replace(p, parameters=replace(p.parameters, auto_cap=1)))
        self.assertEqual(rational_cost(limited.load((("task", 2), FULL), frozenset({trained}))[0]),
                         F(721, 8) - F(7, 4))
        result = solve(p)
        self.assertEqual(result.status, "optimal")
        self.assertTrue(verify(p, result))

    def test_two_image_semantic_selection(self):
        op = i1.Op
        sorts = (i1.WordDecl(BOOL),)
        signature = i1.PublicSignature(entries=(3, 3, 3, BOOL), answer=BOOL)
        table = Table((BOOL, BOOL), ((0, 0), (1, 1)))
        compare = ibox(op.EQUAL, 0, 1)
        pin = ibox(op.LITERAL, 3)
        dispatches = ((compare, pin, ibox(op.TABLE, 3, 4)),
                      (compare, ibox(op.EQUAL, 1, 2), pin, ibox(op.EQUAL, 3, 4)))
        libraries = tuple(i1.Library(sorts, tables, (
            i1.Def((3, 3, 3, BOOL, BOOL), (i1.Clause(boxes=boxes),)),), 0)
                          for tables, boxes in zip(((table,), ()), dispatches))
        prompt = Prompt(signature, (), ((0, 1), (0, 1), (0, 1), 0))
        p = problem(signature, sorts, libraries, (("Compare", ((prompt, (0,)),)),),
                    dialect="i1", H=F(21, 4), c=0)
        cheap, costly = images(p)
        task = (("task", 0), FULL)
        self.assertEqual([rational_cost(image.load(task)[0]) for image in (cheap, costly)],
                         [F(21, 4), F(11, 2)])
        result = solve(p)
        self.assertEqual(result.status, "optimal")
        self.assertEqual(result.image, cheap.blob)
        self.assertTrue(verify(p, result))
        witness, = cheap.lessons[task].exercises
        evidence = frozenset({("site", (0, 0, 0), 0), ("site", (-1, -1, -1), 0)})
        self.assertEqual(rational_cost(cheap.evaluate(witness, frozenset(), evidence)),
                         F(21, 4) - F(7, 16) * F(5, 4))

        weights = dict(DEFAULT_WEIGHTS)
        for changes in ({"ROW": 2}, {"COMPARE_PAIR": 1}, {"COMPARE_PAIR": 0}, {"EQUAL": F(1, 8)}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                replace(p, parameters=replace(p.parameters, w_j=tuple((weights | changes).items())))
        for missing in ("COMPARE_PAIR", "ROW"):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "misses observed"):
                incomplete = tuple((name, amount) for name, amount in weights.items() if name != missing)
                images(replace(p, parameters=replace(p.parameters, w_j=incomplete)))

    def test_equality_only_weights_without_row(self):
        signature = i1.PublicSignature(entries=(3, 3), answer=3)
        sorts = (i1.WordDecl(BOOL),)
        root = i1.Def((3, 3, 3), (i1.Clause(boxes=(
            ibox(i1.Op.EQUAL, 0, 1), ibox(i1.Op.EQUAL, 0, 2))),))
        library = i1.Library(sorts, (), (root,), 0)
        prompt = Prompt(signature, (), ((1,), (1,)))
        weights = (("ENTRY", 1), ("EQUAL", F(1, 2)), ("COMPARE_PAIR", F(1, 4)))
        p = problem(signature, sorts, (library,), (("Equal", ((prompt, (1, 1)),)),),
                    dialect="i1", H=3, w_j=weights)
        image, = images(p)
        self.assertEqual(rational_cost(image.load((("task", 0), FULL))[0]), F(9, 4))
        for name, amount in (("ROW", 2), ("COMPARE_PAIR", F(1, 2))):
            with self.subTest(name=name), self.assertRaises(ValueError):
                changed = tuple((dict(weights) | {name: amount}).items())
                replace(p, parameters=replace(p.parameters, w_j=changed))

    def test_seek_observations_follow_their_site(self):
        op = i1.Op
        signature = i1.PublicSignature(entries=(3, BOOL), answer=BOOL)
        sorts = (i1.WordDecl(BOOL), i1.FocusDecl(3))
        root = i1.Def((3, BOOL, BOOL), (i1.Clause(boxes=(
            ibox(op.START_L, 0, 3, aux=4), ibox(op.SEEK_L, 3, 1, 4, 2, aux=4))),))
        library = i1.Library(sorts, (), (root,), 0)
        tasks = (("Seek", tuple((Prompt(signature, (), (word, 1)), (found,))
                                for word, found in (((0, 1), 1), ((0, 0), 0)))),)
        p = problem(signature, sorts, (library,), tasks, dialect="i1", H=3)
        image, = images(p)
        task = (("task", 0), FULL)
        for witness, positions in zip(image.lessons[task].exercises, (2, 3)):
            load = F(17 + positions, 8)
            self.assertEqual(rational_cost(image.evaluate(witness, frozenset(), frozenset())),
                             load)
            site = (0, 0, 1)
            prepared = frozenset({("site", site, 0)})
            self.assertEqual(rational_cost(image.evaluate(witness, frozenset(), prepared)),
                             load - F(7, 16) * (1 + F(positions, 8)))
            other_depth = frozenset({("site", site, 1)})
            self.assertEqual(rational_cost(image.evaluate(witness, frozenset(), other_depth)), load)

    def test_label_table_caps_and_fact_locality(self):
        op = i1.Op
        signature = i1.PublicSignature(entries=(3, i1.LABEL, BOOL), answer=BOOL,
                                       labels=frozenset({0, 70000}))
        head = signature.entries + (BOOL,)
        tables = (Table((i1.LABEL, BOOL, BOOL), ((0, 0, 0), (1, 1, 1))),
                  Table((BOOL, i1.LABEL, BOOL), ((0, 0, 0), (1, 1, 1))))
        clauses = (
            i1.Clause(i1.Guard(i1.GuardKind.ATOM, (0,), 0), (ibox(op.TABLE, 1, 2, 3),)),
            i1.Clause(i1.Guard(i1.GuardKind.ATOM, (0,), 1), (ibox(op.TABLE, 2, 1, 3, aux=1),)),
            i1.Clause(i1.Guard(i1.GuardKind.ATOM, (0,), 2), (ibox(op.TABLE, 1, 3, 2),)),
        )
        sorts = (EnumDecl(3),)
        library = i1.Library(sorts, tables, (i1.Def(head, clauses),), 0)
        tasks = tuple((str(i), ((Prompt(signature, (), (i, 70000, 1)), (1,)),)) for i in range(3))
        p = problem(signature, sorts, (library,), tasks, dialect="i1", H=3)
        image, = images(p)
        keys = tuple(sorted(image.sites.table_keys, key=canonical_order_key))
        self.assertEqual(keys[0][0][0], 2)
        self.assertEqual(keys[1][0][0], ("Label", (0, 70000)))
        caps = ((("table", keys[1], 3), 1), (("table", keys[0], 3), 1),
                (("table", keys[1], 5), 1))
        p = replace(p, parameters=replace(p.parameters, auto_cap=caps))
        image, = images(p)
        task = (("task", 0), FULL)
        witness, = image.lessons[task].exercises
        self.assertEqual(rational_cost(image.evaluate(witness, frozenset(), frozenset({("fact", 0, 1)}))),
                         F(17, 8))
        self.assertEqual(rational_cost(image.evaluate(witness, frozenset(), frozenset({("fact", 1, 1)}))), 3)
        cross_mask = frozenset({(("table", 0, 5), FULL)})
        other_table = frozenset({(("table", 1, 3), FULL)})
        self.assertEqual(rational_cost(image.load(task, cross_mask)[0]), F(17, 8))
        self.assertEqual(rational_cost(image.load(task, other_table)[0]), 3)
        self.assertTrue(verify(p, solve(p)))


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

    def make(problem, check):
        images = [LoadOracle(blob, problem.parameters, check, *spec)
                  for blob, spec in zip(problem.pool, specs)]
        replays.append(images)
        return images

    return problem, replays, patch.object(engine, "replay", side_effect=make)


class I3Checks(unittest.TestCase):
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
                proofs = {record.kind for rs in result.proof for record in rs}
                self.assertIn("dual", proofs)
                self.assertLessEqual(proofs, {"dual", "floor", "zero"})
                self.assertTrue(verify(p, result))
            self.assertEqual(emitted, [])
        self.assertEqual(len(replays), 3)
        self.assertEqual(len({id(pool[0]) for pool in replays}), 3)
        self.assertLess(monotonic() - start, 10)

    def test_full_replay_timing_shapes(self):
        for p, expected in ((replay_pool(), {10, 11, 12}), (repeated_layers(), {60})):
            with self.subTest(images=len(p.pool)):
                self.assertEqual(sum(len(task.rows) for task in p.tasks), 454)
                pool = images(p)
                self.assertEqual({len(group) for image in pool for group in image.components()}, expected)
                with patch.object(engine, "small_batches", side_effect=AssertionError("enumeration")):
                    result = solve(p)
                self.assertTrue(result.meets_target)
                if len(p.pool) > 1:
                    self.assertEqual(result.status, "optimal")
                self.assertTrue(verify(p, result))

    def test_matching_floor_chain(self):
        p, _, mocked = oracle_pool([(100, 60, (1,) + (2,) * 59, 1, True)],
                                   H=1, c=1, w_stage=1, w_edge=1, gamma=1,
                                   relative_gap=0, wall_clock=10)
        with mocked, patch.object(engine, "small_batches", side_effect=AssertionError("enumeration")):
            result = solve(p)
            self.assertEqual(result.status, "optimal")
            self.assertEqual(rational_cost(result.total), 219)
            self.assertEqual(len(result.graph.covers), 59)
            self.assertTrue(verify(p, result))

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
            self.assertTrue(verify(p, result))
        prices = []
        for image in replays[0]:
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
            images = engine.replay(p, budget.check)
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
                    self.assertTrue(verify(p, result))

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
                    self.assertEqual(result.image, expected)
                    self.assertLess(rational_cost(result.total), 200)
                    self.assertGreaterEqual(events.count(("exact", expected)), 2)
                    self.assertLess(events.index(("polish", expected)), events.index(("exact", expected)))
                    kinds = {record.kind for rs in result.proof for record in rs}
                    self.assertLessEqual(kinds, {"zero", "floor", "dual", "exclude-dual"})
                    self.assertTrue(verify(p, result))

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
            self.assertEqual(result.image, open_blob)
            self.assertTrue(verify(p, result))
        parked_visits = [blob for blob in events if blob in parked_blobs]
        self.assertCountEqual(parked_visits[:2], parked_blobs)
        self.assertEqual(parked_visits[:4], parked_visits[:2] * 2)
        self.assertFalse(any(a in parked_blobs and b in parked_blobs
                             for a, b in zip(events, events[1:])), events)

    def test_feasible_survives_interruption_after_graph_check(self):
        p = walkthrough_a()
        for phase in ("bookkeeping", "bound check"):
            with self.subTest(phase=phase):
                checked = []

                def check_then_interrupt(problem, result, **kwargs):
                    if result.proof is not None:
                        self.assertEqual(phase, "bound check")
                        raise ResourceLimit("bound check interrupted")
                    self.assertTrue(verify(problem, result, **kwargs))
                    checked.append(result)
                    return True

                def interrupt_bookkeeping():
                    if phase == "bookkeeping" and checked:
                        raise ResourceLimit("post-check bookkeeping interrupted")
                    return monotonic()

                with (patch.object(engine, "verify", side_effect=check_then_interrupt),
                      patch.object(engine, "monotonic", interrupt_bookkeeping)):
                    result = solve(p)
                self.assertEqual(len(checked), 1)
                self.assertIs(result, checked[0])
                self.assertEqual(result.status, "feasible")
                self.assertIsNone(result.lower)
                self.assertIsNone(result.proof)
                self.assertTrue(verify(p, result))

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

    def test_native_framing_error_restarts_worker(self):
        budget = Budget(10)
        self.addCleanup(budget.close_worker)
        parent, peer = socketpair()
        with peer:
            budget.connection = parent
            budget.worker = worker = Mock(pid=None)
            parent.setblocking(False)
            write(peer.fileno(), frame_length("!i", -1))
            self.assertIsNone(budget.native_lp([1.0], deadline=monotonic() + 1, share=1))
            worker.kill.assert_called_once_with()
            worker.wait.assert_called_once_with()
            result = budget.native_lp([1.0], deadline=monotonic() + 5, share=1,
                                      method="highs-ds", bounds=[(2, None)])
            self.assertEqual(tuple(result.x), (2.0,))

    def test_small_proof_timeout_preserves_compact_gap(self):
        p, _, mocked = oracle_pool([(100, 2, 4, 1)], H=4, c=1, w_stage=1, w_edge=1,
                                   gamma=1, relative_gap=0, wall_clock=10)
        original = engine.check_proof
        checked = []

        def interrupt(image, bound):
            checked.append(bound.kind)
            if bound.kind == "small":
                self.assertIn("floor", checked[:-1])
                raise ResourceLimit("small proof interrupted")
            return original(image, bound)

        with mocked:
            with (patch.object(Relaxation, "lp", return_value=(engine.ZERO, None)),
                  patch.object(engine, "check_proof", side_effect=interrupt)):
                result = solve(p)
            self.assertEqual(checked[-1], "small")
            self.assertEqual(result.status, "feasible")
            self.assertFalse(result.meets_target)
            self.assertEqual(rational_cost(result.lower), 102)
            self.assertEqual(result.gap, (rational_cost(result.total) - rational_cost(result.lower))
                             / rational_cost(result.total))
            self.assertTrue(verify(p, result))

    def test_singleton_infeasible_and_zero_upper(self):
        p, _, mocked = oracle_pool([(0, 1, 2, 2)], H=1, relative_gap=0, wall_clock=10)
        with mocked, patch.object(Relaxation, "lp", side_effect=AssertionError("singleton LP")):
            result = solve(p)
            self.assertEqual(result.status, "infeasible")
            (bound,), = result.proof
            self.assertEqual(bound.kind, "exclude-dual")
            self.assertEqual(tuple(row[0] for row in bound.data), ("infeasible", "obligation"))
            self.assertTrue(verify(p, result))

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
            self.assertEqual(result.gap, F(0))
            self.assertTrue(verify(p, result))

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
            self.assertEqual(result.image, b"\x01")
            self.assertTrue(verify(p, result))


class MathematicalChecks(unittest.TestCase):
    def test_bad_parameters(self):
        cases = (dict(w_j=True), dict(w_j=(("UNKNOWN", 1),)), dict(w_j=(("ROW", float("inf")),)),
                 dict(w_j=(("ROW", True),)), dict(w_j=(("ENTRY", 1), ("ENTRY", 2))),
                 dict(auto_cap=((("def", True), 1),)), dict(auto_cap=((("def", 256), 1),)),
                 dict(auto_cap=((("table", 32), 1),)),
                 dict(alpha=True), dict(relative_gap=1), dict(wall_clock=-1))
        for case in cases:
            with self.subTest(case=case), self.assertRaises(ValueError):
                Parameters(H=11, **case)
        with self.assertRaisesRegex(ValueError, "misses observed"):
            solve(walkthrough_a(w_j=(("ENTRY", 1),)))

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
        self.assertTrue(verify(p, result))
        self.assertEqual(len([v for v in result.graph.vertices if v[0][0] == "def"]), 3)
        relaxation = Relaxation(image, group)
        rules, _ = relaxation.seed()
        proof, _ = relaxation.lp(rules, 3)
        self.assertEqual(proof[0], "dual")
        bounded = with_bounds(p, result, [image], ((ComponentBound(group, *proof[:2]),),))
        self.assertTrue(verify(p, bounded))
        self.assertGreater(rational_cost(bounded.lower), image.deployment)
        self.assertTrue(bounded.meets_target)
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
        self.assertTrue(verify(p, result))
        self.assertEqual(result.status, "within_gap")
        ((bound,),) = result.proof
        self.assertEqual(bound.kind, "dual")
        floor_value = relaxation.forced_floor(evidence)
        self.assertLess(image.a.cmp(floor_value, engine.check_proof(image, bound)), 0)
        self.assertTrue({"cold-edge", "cold-hinge"} <= {tag for tag, *_ in bound.data})
        self.assertTrue(any(price[:3] not in seed for price in bound.data))
        floor = with_bounds(p, result, [image], ((ComponentBound(group, "floor", evidence),),))
        self.assertFalse(floor.meets_target)
        self.assertTrue(verify(p, floor))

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
        proof = tuple(tuple(ComponentBound(group, "zero", ()) for group in image.components())
                      for image in pool)
        bounded = with_bounds(p, result, pool, proof)
        visits.clear()
        self.assertTrue(verify(p, bounded))
        self.assertEqual(visits, {(0, i): 2 for i in range(16)})
        self.assertEqual(rational_cost(bounded.lower), min(image.deployment for image in pool))

    def test_all_infeasible_replays_exclusion(self):
        for p, ceiling in ((walkthrough_a(0), 10), (layered(), 3)):
            p = replace(p, parameters=replace(p.parameters, H=ceiling))
            result = solve(p)
            self.assertEqual(result.status, "infeasible")
            self.assertEqual(result.proof[0][0].kind, "exclude-dual")
            self.assertTrue(verify(p, result))

    def test_exact_arithmetic_canonical_and_near_cancel(self):
        a = Sums(F(1, 2), lambda: None)
        self.assertEqual(a.ranks(((2, F(-1)), (8, F(2)))), ())
        self.assertEqual(a.sign(a.ranks(((1, F(-707106781186547524400844362104849, 10**33)),
                                         (2, F(1))))), 1)
        self.assertEqual(a.ranks(((8, F(2)),)), ((2, F(1)),))

    def test_budget_stop(self):
        p = walkthrough_a(wall_clock=0)
        self.assertEqual(solve(p).status, "unknown")


if __name__ == "__main__":
    unittest.main(verbosity=2)
