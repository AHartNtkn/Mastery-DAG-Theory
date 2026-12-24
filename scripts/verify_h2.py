"""Abstract executable verification of uniform H1 library learning."""

from dataclasses import replace
from fractions import Fraction
from itertools import product
from random import Random
import unittest
from unittest.mock import patch

from mastery_dag.h1 import (
    BOOL, REF, Box, Clause, Def, EnumDecl, Guard, GuardKind, Library, Op, Profile,
    Prompt, RawRecord, Table, Term, TreeDecl, Variant, decode, run,
)
from mastery_dag.h2 import (
    Budget, Pricing, PublicSignature, TaskRow, TaskSpec, evaluate_frozen, learn, verify,
)
from mastery_dag.h2.model import Work
from mastery_dag.h2.reuse import ReuseIndex
from mastery_dag.h2.sleep import consolidate, extract, factor


def row(signature, entries, output, *, records=(), solved=True, accepts=None):
    if accepts is None:
        accepts = lambda actual: actual == output
    return TaskRow(Prompt(signature, records, entries), accepts, output if solved else None)


def tree(*variants):
    return TreeDecl(tuple(Variant(fields) for fields in variants))


def walkthrough_a():
    sorts = (EnumDecl(3),)
    sig = PublicSignature((BOOL, 3, 3), answer=3)
    give = tuple(row(sig, (0, a, b), (answer,))
                 for a, answers in enumerate(((1, 2, 0), (0, 2, 1), (2, 0, 1)))
                 for b, answer in enumerate(answers))
    find = tuple(row(sig, (1, a, b), (answer,))
                 for a, b, answer in ((0, 0, 2), (0, 1, 0), (1, 2, 1), (2, 2, 0)))
    return sorts, sig, (TaskSpec("Give", give), TaskSpec("Find", find))


def walkthrough_b():
    sorts = (
        tree((), (5, 3), (5, 3), (5, 3)),
        tree((), (BOOL, REF, 4), (BOOL, REF, 4), (BOOL, REF, 4)),
        tree((6,)), tree((7,)), tree((8,)), tree((REF, REF, REF, REF)),
    )
    sig = PublicSignature((3,), answer=4)
    records = (RawRecord(0),) * 4
    payload = {
        "N": (0, 1, 2, 3), "L": (0, 0, 2, 3),
        "R": (0, 1, 2, 2), "D": (0, 0, 2, 2),
    }

    def exercise(cells):
        source = Term(0)
        answer = (4,)
        for tag, code in reversed(cells):
            atoms = payload[code]
            quad = Term(11, atoms)
            wrapped = Term(8, (Term(9, (Term(10, (quad,)),)),))
            source = Term(tag, (wrapped, source))
            answer = (tag + 4, int(code != "N"), atoms[tag - 1], *answer)
        return row(sig, (source,), answer, records=records)

    inputs = [exercise(())]
    for tag in range(1, 4):
        inputs.extend(exercise(((tag, code),)) for code in payload)
        inputs.append(exercise(((tag, "N"), (tag % 3 + 1, "L"))))
    return sorts, sig, (TaskSpec("Read", inputs),), exercise


def library(sorts, head, boxes, *, tables=(), helpers=()):
    return Library(sorts, tables, (Def(head, (Clause(boxes=boxes),)), *helpers), 0)


class VerifyH2(unittest.TestCase):
    def test_walkthrough_a(self):
        sorts, sig, tasks = walkthrough_a()
        learned = learn(tasks, sig, sorts)
        self.assertFalse(learned.truncated, learned.truncations)
        frozen = learned.frozen
        self.assertIsNotNone(frozen, learned.uncovered)
        self.assertEqual((frozen.training_report.B, frozen.training_report.T,
                          frozen.training_report.P, frozen.training_report.C),
                         (53, 12226, 144, 143))
        self.assertEqual([item.phase for item in learned.ledger
                          if len(item.coverage) == 2 and item.phase != "sleep"],
                         ["reuse"])
        self.assertEqual([len(group) for group in learned.counterexamples], [6, 2])
        lib = decode(frozen.image, sig)
        self.assertEqual(len(lib.tables), 1)
        self.assertEqual(len(lib.definitions), 1)
        self.assertEqual([arm.boxes for arm in lib.definitions[0].clauses],
                         [(Box(Op.TABLE, (1, 2, 3)),), (Box(Op.TABLE, (1, 3, 2)),)])
        table_modes = {(mode.mask, len(mode.runs)) for mode in learned.modes
                       if mode.kind == "table" and mode.image == frozen.image}
        self.assertEqual(table_modes, {(3, 9), (5, 4)})
        unseen = tuple(row(sig, (1, a, b), (z,)) for a, b, z in
                       ((0, 2, 1), (1, 0, 0), (1, 1, 2), (2, 0, 1), (2, 1, 2)))
        report = evaluate_frozen(frozen, unseen)
        self.assertTrue(report.passed)
        self.assertEqual(tuple(r.output[0] for r in report.runs), (1, 0, 2, 1, 2))

    def test_walkthrough_b(self):
        sorts, sig, tasks, exercise = walkthrough_b()
        learned = learn(tasks, sig, sorts)
        self.assertFalse(learned.truncated, learned.truncations)
        frozen = learned.frozen
        self.assertIsNotNone(frozen, learned.uncovered)
        inline = next(r for r in learned.ledger if r.phase == "synthesis")
        self.assertEqual((inline.report.B, inline.report.T, inline.report.P, inline.report.C),
                         (202, 62090, 680, 248))
        self.assertEqual((frozen.training_report.B, frozen.training_report.T,
                          frozen.training_report.P, frozen.training_report.C),
                         (191, 66914, 752, 269))
        self.assertLess(frozen.training_report.J, inline.report.J)
        lib = decode(frozen.image, sig)
        self.assertEqual([d.sorts for d in lib.definitions], [(3, 4), (REF, REF, REF, REF, BOOL),
                                                            (5, BOOL, REF, REF, REF)])
        for arm in lib.definitions[0].clauses[1:]:
            call = arm.boxes[1]
            self.assertEqual((call.op, call.auxiliary), (Op.CALL, 2))
            outside = {wire for box in (*arm.boxes[:1], *arm.boxes[2:]) for wire in box.wires}
            self.assertEqual(len(set(call.wires) - outside), 2)
        report = evaluate_frozen(frozen, (exercise(((1, "R"), (3, "N"), (2, "D"))),))
        self.assertTrue(report.passed)
        self.assertEqual(report.runs[0].output, (5, 1, 0, 7, 0, 2, 6, 1, 0, 4))

    def test_alias_cut(self):
        sorts = (EnumDecl(3),)
        sig = PublicSignature((BOOL, 3, 3), answer=3)
        support = Table((3, 3), ((0, 0), (1, 0), (2, 2)))
        clauses = tuple(
            Clause(Guard(GuardKind.ATOM, (0,), arm),
                   (Box(Op.TABLE, actuals), Box(Op.EQUAL, (2, 3))))
            for arm, actuals in enumerate(((1, 1), (1, 2))))
        original = Library(sorts, (support,), (Def((BOOL, 3, 3, 3), clauses),), 0)
        factored = next(move for move in factor(original, sig, Work(10000))
                        if move.definitions[-1].clauses[0].boxes == (Box(Op.TABLE, (0, 1)),))
        calls = [clause.boxes[0] for clause in factored.definitions[0].clauses]
        self.assertEqual([call.wires for call in calls], [(1, 1), (1, 2)])
        self.assert_all_prompts_equal(original, factored, sig, product(range(2), range(3), range(3)))

    def assert_all_prompts_equal(self, original, rewritten, signature, entries):
        for values in entries:
            prompt = Prompt(signature, (), values)
            before = run(original, prompt)
            after = run(rewritten, prompt)
            self.assertEqual((after.status, after.output), (before.status, before.output), values)

    def test_mode_consolidation(self):
        sorts = (EnumDecl(3),)
        sig = PublicSignature((BOOL, 3), answer=3)
        relation = ((0, 1), (1, 2), (2, 0))
        tables = (Table((3, 3), relation), Table((3, 3), tuple(sorted((b, a) for a, b in relation))))
        one = Def((3, 3), (Clause(boxes=(Box(Op.TABLE, (0, 1)),)),))
        two = Def((3, 3), (Clause(boxes=(Box(Op.TABLE, (0, 1), 1),)),))
        arms = tuple(Clause(Guard(GuardKind.ATOM, (0,), atom),
                            (Box(Op.CALL, ports, atom + 1),))
                     for atom, ports in enumerate(((1, 2), (2, 1))))
        original = Library(sorts, tables, (Def((BOOL, 3, 3), arms), one, two), 0)
        merged_defs = next(move for move in consolidate(original, sig, Work(10000))
                           if len(move.definitions) == 2)
        self.assertEqual([arm.boxes[0].wires for arm in merged_defs.definitions[0].clauses],
                         [(1, 2), (1, 2)])
        merged_tables = next(move for move in consolidate(merged_defs, sig, Work(10000))
                             if len(move.tables) == 1)
        self.assert_all_prompts_equal(original, merged_defs, sig, product(range(2), range(3)))
        self.assert_all_prompts_equal(original, merged_tables, sig, product(range(2), range(3)))

    def test_exact_table_extraction_includes_unseen_tuples(self):
        sorts = (EnumDecl(3),)
        sig = PublicSignature((3,), answer=3)
        turn = Table((3, 3), ((0, 1), (1, 2), (2, 0)))
        helper = Def((3, 3), (
            Clause(Guard(GuardKind.ATOM, (0,), 0), (Box(Op.LITERAL, (1,), 1),)),
            Clause(Guard(GuardKind.ELSE), (Box(Op.TABLE, (0, 1)),)),
        ))
        original = library(sorts, (3, 3), (Box(Op.CALL, (0, 2), 1), Box(Op.TABLE, (2, 1))),
                           tables=(turn,), helpers=(helper,))
        extracted = next(extract(original, sig, Work(10000)))
        boxes = extracted.definitions[0].clauses[0].boxes
        self.assertEqual(len(boxes), 1)
        self.assertEqual(extracted.tables[boxes[0].auxiliary].rows, ((0, 2), (1, 0), (2, 1)))
        image, training = verify(extracted, (row(sig, (0,), (2,)),), sig, sorts)
        self.assertFalse(training.failures)
        packed = decode(image, sig)
        self.assert_all_prompts_equal(original, packed, sig, ((0,), (1,), (2,)))

    def test_latent_pair_csp_preserves_unseen_composition(self):
        from mastery_dag.h2.joins import _latent_completions
        from mastery_dag.h2.search import Solver

        sorts = (EnumDecl(3),)
        sig = PublicSignature((3, BOOL, BOOL), answer=3)
        base = library(sorts, (3, BOOL, BOOL, 3), ())
        turns = (1, 2, 0)
        targets = tuple(turns[s] if a or b else s for s in range(3)
                        for a, b in ((0, 0), (0, 1), (1, 0)))
        inputs = tuple((s, a, b) for s in range(3) for a, b in ((0, 0), (0, 1), (1, 0)))
        rows = tuple(row(sig, items, (out,)) for items, out in zip(inputs, targets))
        solver = Solver(base, sig, Profile(), Budget(g=2), Work(100000),
                        ReuseIndex(base, exclude=(0,)), rows)
        draft = solver.initial(base, rows)
        final, wire = next(_latent_completions(solver, draft, 3, targets, 3))
        boxes = solver.emit(final, (wire,), pinned=(3,))
        self.assertEqual([(box.op, box.auxiliary) for box in boxes], [(Op.TABLE, 0)] * 2)
        lib = library(sorts, (3, BOOL, BOOL, 3), boxes, tables=final.library.tables)
        image, report = verify(lib, rows, sig, sorts)
        self.assertFalse(report.failures)
        packed = decode(image, sig)
        for state in range(3):
            result = run(packed, Prompt(sig, (), (state, 1, 1)))
            self.assertEqual((result.status, result.output), ("success", (turns[turns[state]],)))

    def test_general_lower_uses_witness(self):
        from mastery_dag.h2.search import Solver

        sig = PublicSignature((REF,), labels=frozenset({0, 1, 2}), answer=BOOL)
        test = Def((REF, BOOL), tuple(
            Clause(Guard(GuardKind.ATOM, (1,), w),
                   (Box(Op.LABEL, (0, 2)), Box(Op.LITERAL, (2,), w))) for w in range(2)))
        base = library((), (REF, BOOL), (), helpers=(test,))
        values = (1, 1, 0)
        rows = tuple(row(sig, (0,), (out,), records=(RawRecord(label),))
                     for label, out in enumerate(values))
        solver = Solver(base, sig, Profile(), Budget(d=1, g=2, h=2), Work(100000),
                        ReuseIndex(base, exclude=(0,)), rows)
        draft = solver.initial(base, rows)
        final, wire = next(solver.solve(draft, BOOL, values, lambda got: got == values, pinned=1))
        boxes = solver.emit(final, (wire,), pinned=(1,))
        self.assertEqual(len(boxes), 1)
        self.assertEqual(boxes[0].op, Op.SPLIT)
        lower = final.library.definitions[boxes[0].auxiliary]
        self.assertEqual(lower.clauses, (Clause(boxes=(Box(Op.CALL, (0, 1), 1),)),))
        lib = library(final.library.sorts, (REF, BOOL), boxes, helpers=final.library.definitions[1:])
        self.assertFalse(verify(lib, rows, sig, ())[1].failures)

    def test_split_search_excludes_entry_paths_and_depth_two(self):
        from mastery_dag.h2.joins import lower, probe
        from mastery_dag.h2.search import Solver

        sig = PublicSignature((BOOL,), answer=BOOL)
        leaf = Def((BOOL,), (Clause(boxes=(Box(Op.LITERAL, (0,), 1),)),))
        reaches_entry = Def((BOOL,), (Clause(boxes=(Box(Op.CALL, (0, 0)),)),))
        middle = Def((BOOL,), (Clause(boxes=(Box(Op.SPLIT, (0,), 1),)),))
        deep = Def((BOOL,), (Clause(boxes=(Box(Op.SPLIT, (0,), 3),)),))
        calls_deep = Def((BOOL,), (Clause(boxes=(Box(Op.CALL, (0,), 4),)),))
        splits_to_entry_path = Def((BOOL,), (Clause(boxes=(Box(Op.SPLIT, (0,), 2),)),))
        base = library((), (BOOL, BOOL), (Box(Op.EQUAL, (0, 1)),),
                       helpers=(leaf, reaches_entry, middle, deep, calls_deep, splits_to_entry_path))
        wanted = (0, 1)
        rows = tuple(row(sig, (n,), (n,)) for n in wanted)
        solver = Solver(base, sig, Profile(), Budget(d=1, h=2, g=3), Work(100000),
                        None, rows)
        state = solver.initial(base, rows)

        with patch("mastery_dag.h2.search.probe", wraps=probe) as cover_probe:
            covered = next(solver._cover(state, wanted, level=1))
        self.assertEqual(covered[0].wires[covered[1]].values, wanted)
        calls = {args[3][0].auxiliary for args, _ in cover_probe.call_args_list
                 if args[3][0].op == Op.CALL}
        self.assertEqual(calls, {1, 3})

        solver.budget = replace(solver.budget, g=2)
        with (patch("mastery_dag.h2.joins.probe", wraps=probe) as lower_probe,
              patch("mastery_dag.h2.joins._lower_guards", return_value=((Guard(),),))):
            lowered = list(lower(solver, state, BOOL, wanted, lambda v: v == wanted, None, 1))
        self.assertTrue(lowered)
        calls = {box.auxiliary for args, _ in lower_probe.call_args_list
                 for clause in args[0].definitions[-1].clauses for box in clause.boxes
                 if box.op == Op.CALL}
        self.assertEqual(calls, {1, 3})

    def test_cover_fits_budget_with_repeated_ground_wires(self):
        from mastery_dag.h2.search import Solver

        sig = PublicSignature((BOOL,), answer=BOOL)
        base = library((), (BOOL, BOOL), (), tables=(Table((BOOL,) * 5, ((1,) * 5,)),))
        wanted = (0, 1)
        rows = tuple(row(sig, (n,), (n,)) for n in wanted)
        solver = Solver(base, sig, Profile(), Budget(h=2, g=3), Work(20), None, rows)
        state = solver.initial(base, rows)
        with patch.object(solver, "primitive_candidates", return_value=()):
            final, wire = next(solver._cover(state, wanted, level=1))
        self.assertEqual(final.wires[wire].values, wanted)
        self.assertEqual(final.library.definitions[-1].clauses[0].boxes,
                         (Box(Op.TABLE, (0,) * 5),))

    def test_elementary_skips_inadmissible_observation_representative(self):
        from mastery_dag.h2.search import Solver

        sig = PublicSignature((REF, REF), slots=("next",), answer=REF)
        base = library((), (REF, REF, REF), ())
        rows = (row(sig, (0, 0), (1,), records=(RawRecord(0, (1,)), RawRecord(0, (0,)))),)
        solver = Solver(base, sig, Profile(), Budget(d=1, g=1), Work(100), None, rows)
        state = solver.initial(base, rows)
        state.wires[0] = replace(state.wires[0], depth=1)
        result = state.next_wire
        first = Box(Op.LINK, (0, result))
        self.assertEqual(solver.probe(state, first, (0,), (result,)), ((1,),))
        self.assertIsNone(solver.add_probed(state, first, (0,), (result,), (REF,)))
        final, wire = next(solver._elementary(state, REF, lambda v: v == (1,)))
        self.assertEqual(solver.emit(final, (wire,)), (Box(Op.LINK, (1, result)),))

    def test_joins_does_not_enqueue_duplicate_computed_recursive_calls(self):
        from mastery_dag.h2.joins import joins
        from mastery_dag.h2.search import Solver

        sig = PublicSignature((3,), answer=BOOL)
        base = library((EnumDecl(3),), (3, BOOL), (), tables=(Table((3, 3), ((2, 1),)),))
        rows = (row(sig, (2,), (1,)),)
        guards = (Guard(GuardKind.ATOM, (0,), 1), Guard(GuardKind.ELSE))
        solver = Solver(base, sig, Profile(), Budget(d=2, g=3), Work(1000), None,
                        (row(sig, (1,), (1,)),), guards=guards, occupied=(0, 1))
        state = solver.initial(base, rows)
        actual = state.next_wire

        def extensions(_, draft):
            if not draft.nodes:
                yield Box(Op.TABLE, (0, actual)), (0,), (actual,), (3,), 1

        def completed(_, _initial, draft, *_args):
            calls = tuple(node.inputs for node in draft.nodes if node.box.op == Op.CALL)
            if calls:
                yield calls

        with (patch("mastery_dag.h2.joins._extensions", extensions),
              patch("mastery_dag.h2.joins._completions", completed)):
            self.assertEqual(list(joins(solver, state, BOOL, None, lambda _: True, None, 1)),
                             [((actual,),)])

    def test_deferred_obligation_constrains_later_predicate_only_arm(self):
        from mastery_dag.h2.search import Solver, Wire, spelling, synthesize

        sig = PublicSignature((3,), answer=4)
        sorts = (tree((3,), ()), tree((), ()))
        base = library(sorts, (3, 4), ())
        smaller, larger = Term(1), Term(0, (Term(1),))
        recursive = row(sig, (larger,), (3,))
        predicate = row(sig, (smaller,), (2,), solved=False, accepts=lambda _: True)
        budget = Budget(d=2, h=1, g=3)
        candidates = synthesize(base, sig, Profile(), budget, Work(10000),
                                (recursive, predicate))
        final = next(lib for lib in candidates
                     if any(box.op == Op.CALL and box.auxiliary == 0
                            for box in lib.definitions[0].clauses[0].boxes))
        for example in (recursive, predicate):
            result = run(final, example.prompt)
            self.assertEqual((result.status, result.output), ("success", (3,)))

        rows = (recursive, row(sig, (Term(0, (larger,)),), (3,), solved=False))
        solver = Solver(base, sig, Profile(), replace(budget, h=2), Work(100), None, (),
                        guards=(Guard(),), occupied=(0,))
        state = solver.initial(base, rows)
        state.wires.update({2: Wire(3, (smaller, smaller)), 3: Wire(BOOL, (0, 1))})
        guards = (Guard(GuardKind.ATOM, (3,), 0), Guard(GuardKind.ELSE))

        def recursive_only(self, subset, sort, wanted, match, *, level, pinned):
            yield from self.recursive(subset, sort, wanted, fresh=(2,), level=level, pinned=pinned)

        with patch.object(Solver, "solve", recursive_only):
            _, _, values, obligations = next(solver._arms(
                state, 4, None, lambda group, values: True, guards, ((0,), (1,)),
                level=2, pinned=1))
        self.assertEqual({i: spelling(value) for i, value in values.items()}, {0: (3,), 1: (3,)})
        self.assertEqual({spelling(r.prompt.entries[0]) for r in obligations}, {(1,)})
        self.assertFalse(solver.memo)

    def test_cegis_checks_all_occurrences(self):
        sorts = (EnumDecl(3), EnumDecl(10))
        sig = PublicSignature((3, 4), answer=BOOL)
        examples = tuple(row(sig, (a, b), (int((a, b) == (2, 4)),))
                         for a, b in product(range(3), range(10)))
        result = learn((TaskSpec("mark", examples),), sig, sorts)
        self.assertIsNotNone(result.frozen, result.uncovered)
        self.assertIn(("mark", 24), result.counterexamples[0])
        self.assertEqual(len(result.frozen.training_report.runs), 30)
        self.assertEqual(result.frozen.training_report.runs[24].output, (1,))
        self.assertTrue(evaluate_frozen(result.frozen, examples).passed)
        packed = decode(result.frozen.image, sig)
        _, duplicate = verify(packed, (*examples, examples[24]), sig, sorts)
        report = result.frozen.training_report
        self.assertEqual((duplicate.B, duplicate.P), (report.B, report.P))
        self.assertEqual(duplicate.T - report.T, report.runs[24].ticks)

    def test_predicate_only_join_and_tight_budgets(self):
        sig = PublicSignature((REF,), slots=("next",), answer=REF)
        records = tuple(RawRecord(0, (to,)) for to in (1, 2, 0))
        rows = tuple(row(sig, (a,), (out,), records=records, solved=False)
                     for a, out in enumerate((2, 0, 1)))
        tasks = (TaskSpec("follow", rows),)
        tiny = learn(tasks, sig, (), schedule=(Budget(b=1),))
        self.assertTrue(tiny.truncated)
        self.assertIsNone(tiny.frozen)
        self.assertEqual(tiny.uncovered, ("follow",))
        for budget in (Budget(d=1, g=2, h=1, b=1000), Budget(d=2, g=1, h=1, b=1000)):
            limited = learn(tasks, sig, (), schedule=(budget,))
            self.assertIsNone(limited.frozen, budget)
        result = learn(tasks, sig, (), schedule=(Budget(d=2, g=2, h=1, b=4000),))
        self.assertIsNotNone(result.frozen, result.truncations)
        packed = decode(result.frozen.image, sig)
        self.assertEqual([box.op for box in packed.definitions[0].clauses[0].boxes],
                         [Op.LINK, Op.LINK])
        no_clock = learn(tasks, sig, (), profile=Profile(T=1), schedule=(Budget(b=30),))
        self.assertIsNone(no_clock.frozen)
        self.assertTrue(no_clock.truncated)
        no_sleep = learn(tasks, sig, (), sleep_budget=0)
        self.assertIsNotNone(no_sleep.frozen)
        self.assertTrue(any(item[0] == "sleep" for item in no_sleep.truncations))

    def test_exact_prices_and_per_run_load(self):
        sorts, sig, tasks = walkthrough_a()
        learned = learn(tasks, sig, sorts)
        packed = decode(learned.frozen.image, sig)
        rows = [row for task in tasks for row in task.rows]
        price = Pricing(c_B=Fraction(2, 3), c_T=Fraction(3, 5), c_P=Fraction(5, 7),
                        c_C=Fraction(7, 11), alpha=0.6, rho=0.5, w_j=1.25,
                        auto_cap=1, prepared=lambda _: ((0, 7),))
        image, report = verify(packed, rows, sig, sorts, pricing=price)
        Random(87).shuffle(rows)
        self.assertEqual(verify(packed, rows, sig, sorts, pricing=price)[1].J, report.J)
        self.assertEqual(learn(tuple(TaskSpec(t.task_id, reversed(t.rows)) for t in tasks),
                               sig, sorts, pricing=price).frozen.image, image)
        for name, measure in (("c_B", report.B), ("c_T", report.T),
                              ("c_P", report.P), ("c_C", report.C)):
            changed = replace(price, **{name: getattr(price, name) + 1})
            self.assertEqual(verify(packed, rows, sig, sorts, pricing=changed)[1].J - report.J,
                             measure)
        for changed in (replace(price, alpha=0), replace(price, rho=1),
                        replace(price, auto_cap={(0, 7): 0}), replace(price, w_j=2)):
            self.assertGreater(verify(packed, rows, sig, sorts, pricing=changed)[1].C, report.C)
        with self.assertRaises(ValueError):
            Pricing(c_T=0)
        with self.assertRaises(ValueError):
            Pricing(w_j=-1)
        with self.assertRaises(ValueError):
            Pricing(alpha=1)
        for name, value in product(("c_B", "c_T", "c_P", "c_C"),
                                   (float("inf"), float("nan"), True)):
            with self.subTest(price=name, value=value), self.assertRaises(ValueError):
                Pricing(**{name: value})
        for name in ("w_j", "auto_cap", "prepared"):
            nested = Pricing(**{name: lambda _: lambda _: 0})
            with self.subTest(policy=name), self.assertRaises(ValueError):
                nested.settings(packed)
        with self.assertRaisesRegex(ValueError, "non-finite cognitive load"):
            verify(packed, rows, sig, sorts, pricing=Pricing(w_j=1e308))

    def test_space_time_prices_change_sleep_selection(self):
        sorts, sig, tasks, _ = walkthrough_b()
        price = Pricing(c_T=1, c_P=1, c_C=1)
        learned = learn(tasks, sig, sorts, pricing=price)
        self.assertEqual(learned.frozen.training_report.B, 202)
        self.assertEqual(learned.frozen.pricing, price)

    def test_deep_structural_spelling(self):
        sig = PublicSignature((3,), answer=3)
        sorts = (tree((), (3,)),)
        value = Term(0)
        for _ in range(1200):
            value = Term(1, (value,))
        expected = (1,) * 1200 + (0,)
        rows = (row(sig, (value,), expected),)
        learned = learn((TaskSpec("identity", rows),), sig, sorts,
                        schedule=(Budget(d=1, g=1),))
        self.assertIsNotNone(learned.frozen)
        self.assertEqual(learned.frozen.training_report.runs[0].output, expected)

    def test_recursive_posting_supplies_missing_smaller_input(self):
        sig = PublicSignature((3,), answer=4)
        sorts = (tree((), (3,)), tree((), (4,)))
        zero = Term(0)
        one = Term(1, (zero,))
        two = Term(1, (one,))
        three = Term(1, (two,))
        training = (row(sig, (zero,), (2,)), row(sig, (two,), (3, 3, 2)),
                    row(sig, (three,), (3, 3, 3, 2)))
        result = learn((TaskSpec("shape", training),), sig, sorts)
        self.assertIsNotNone(result.frozen, result.truncations)
        lib = decode(result.frozen.image, sig)
        self.assertTrue(any(box.op == Op.CALL and box.auxiliary == 0
                            for arm in lib.definitions[0].clauses for box in arm.boxes))
        self.assertTrue(evaluate_frozen(result.frozen, (row(sig, (one,), (3, 2)),)).passed)

    def test_recursive_posting_rejects_immutable_routes(self):
        from mastery_dag.h2.search import Posting, Solver

        sig = PublicSignature((3,), answer=BOOL)
        sorts = (EnumDecl(3),)
        guards = (Guard(GuardKind.ATOM, (0,), 0), Guard(GuardKind.ATOM, (0,), 1),
                  Guard(GuardKind.ELSE))
        base = Library(sorts, (), (Def((3, BOOL), tuple(Clause(g) for g in guards)),), 0)
        rows = (row(sig, (2,), (1,)),)
        for occupied in ((2,), (0, 2)):
            solver = Solver(base, sig, Profile(), Budget(), Work(1000), None, rows,
                            guards=guards, occupied=occupied, restart=occupied)
            state = solver.initial(base, rows)
            index = state.next_wire
            state = solver.add(state, Box(Op.LITERAL, (index,), 0), (),
                               (index,), ((0,),), (3,))
            choices = tuple(solver.recursive(state, BOOL, (1,), computed=True, fresh=(index,)))
            if 0 in occupied:
                self.assertEqual(len(choices), 1)
                event, result = solver.posting(*choices[0])
                self.assertIsInstance(event, Posting)
                self.assertIsNone(result)
            else:
                self.assertFalse(choices)

    def test_large_box_bound_does_not_bypass_work_budget(self):
        sig = PublicSignature(answer=REF)
        tasks = (TaskSpec("absent", (row(sig, (), (None,), solved=False),)),)
        result = learn(tasks, sig, (), schedule=(Budget(d=1, h=1, g=20_000_000, b=7),))
        self.assertTrue(result.truncated)
        self.assertIsNone(result.frozen)

    def test_public_case_guard_order_and_uncovered_else(self):
        sig = PublicSignature((3,), answer=BOOL)
        sorts = (EnumDecl(3),)
        tasks = (TaskSpec("first", (row(sig, (0,), (0,)),)),
                 TaskSpec("second", (row(sig, (1,), (1,)),)))
        learned = learn(tasks, sig, sorts)
        self.assertIsNotNone(learned.frozen)
        lib = decode(learned.frozen.image, sig)
        self.assertEqual(tuple(arm.guard for arm in lib.definitions[0].clauses),
                         (Guard(GuardKind.ATOM, (0,), 0), Guard(GuardKind.ELSE)))
        first_wake = decode(learned.ledger[0].image, sig)
        self.assertFalse(first_wake.definitions[0].clauses[1].boxes)

    def test_lifted_partition_pins_output_and_leaves_unobserved_else_empty(self):
        sorts = (tree((5,)), tree((), ()), EnumDecl(3))
        sig = PublicSignature((3,), answer=4)
        rows = (row(sig, (Term(0, (0,)),), (1,)), row(sig, (Term(0, (1,)),), (2,)))
        learned = learn((TaskSpec("mark", rows),), sig, sorts,
                        schedule=(Budget(d=2, h=2, g=4),))
        self.assertIsNotNone(learned.frozen, learned.truncations)
        packed = decode(learned.frozen.image, sig)
        entry, helper = packed.definitions
        self.assertEqual([box.op for box in entry.clauses[0].boxes], [Op.CONSTRUCTOR, Op.CALL])
        self.assertEqual(helper.sorts, (5, 4))
        self.assertEqual(tuple(arm.boxes for arm in helper.clauses),
                         ((Box(Op.CONSTRUCTOR, (1,), 1),), (Box(Op.CONSTRUCTOR, (1,), 2),), ()))
        self.assertEqual(helper.clauses[-1].guard, Guard(GuardKind.ELSE))


if __name__ == "__main__":
    unittest.main(verbosity=2)
