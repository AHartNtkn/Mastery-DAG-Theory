"""Verification of the I1 image, paid machine and cognitive trace."""

from collections import UserString
from dataclasses import replace
from decimal import Inexact, localcontext
from fractions import Fraction
from types import MappingProxyType
import unittest

from mastery_dag import h1, i1
from mastery_dag.i1.runtime import _Machine


LENGTHS = (1, 5, 20)
ENUM, WORD, OTHER_ENUM, OTHER_WORD = range(3, 7)
RHO = Fraction(1, 8)


class _StringSubclass(str):
    pass


def _rule(api, sorts, *boxes):
    return api.Def(sorts, (api.Clause(boxes=boxes),))


def _arm(api, kind, wire, operand, *boxes):
    return api.Clause(api.Guard(kind, (wire,), operand), boxes)


def _tree(mark, length, *, nil=0, cons=1):
    value = h1.Term(nil)
    for _ in range(length):
        value = h1.Term(cons, (mark, value))
    return value


def _h1_boundaries():
    C, E, F = h1.Op.CONSTRUCTOR, h1.Op.EQUAL, h1.Op.CALL
    tag = h1.GuardKind.TAG
    sorts = h1.EnumDecl(8), h1.TreeDecl((h1.Variant(), h1.Variant((ENUM, WORD))))
    box = h1.Box
    first = _rule(h1, (WORD, ENUM), box(C, (0, 1, 2), 1))
    last = _rule(h1, (WORD, ENUM), box(C, (0, 2, 3), 1), box(F, (2, 3, 1), 1))
    dispatch = h1.Def((ENUM, WORD, ENUM), (
        _arm(h1, tag, 1, 1, box(F, (1, 2))),
        _arm(h1, tag, 1, 0, box(E, (0, 2))),
    ))
    forward = h1.Def((WORD, ENUM, WORD), (
        _arm(h1, tag, 0, 1, box(C, (0, 3, 4), 1), box(F, (4, 1, 5)),
             box(C, (2, 3, 5), 1)),
        _arm(h1, tag, 0, 0, box(C, (2, 1, 0), 1)),
    ))
    inverse = _rule(h1, (WORD, ENUM, WORD), box(C, (0, 3, 4), 1),
                    box(F, (3, 4, 1, 2), 1))
    unwind = h1.Def((ENUM, WORD, ENUM, WORD), (
        _arm(h1, tag, 1, 1, box(F, (1, 2, 4)), box(C, (3, 0, 4), 1)),
        _arm(h1, tag, 1, 0, box(E, (0, 2)), box(E, (3, 1))),
    ))
    return {name: h1.Library(sorts, (), definitions, 0) for name, definitions in (
        ("First", (first,)), ("Last", (last, dispatch)),
        ("F", (forward,)), ("I", (inverse, unwind)),
    )}


def _i1_boundaries():
    sorts = i1.EnumDecl(8), i1.WordDecl(ENUM)
    return {name: i1.Library(sorts, (), (_rule(i1, head, i1.Box(op, wires, WORD)),), 0)
            for name, head, op, wires in (
                ("First", (WORD, ENUM), i1.Op.END_L, (0, 1, 2)),
                ("Last", (WORD, ENUM), i1.Op.END_R, (0, 1, 2)),
                ("F", (WORD, ENUM, WORD), i1.Op.END_R, (2, 1, 0)),
                ("I", (WORD, ENUM, WORD), i1.Op.END_R, (0, 1, 2)),
            )}


def _sweep_rows():
    return tuple((i, j, c, (i + j + c) % 8, int(i + j + c >= 8))
                 for i in range(8) for j in range(5) for c in range(2))


def _h1_sweep():
    b = h1.Box
    op, kind = h1.Op, h1.GuardKind
    sorts = (h1.EnumDecl(8), h1.TreeDecl((h1.Variant(), h1.Variant((ENUM, WORD)))),
             h1.EnumDecl(5), h1.TreeDecl((h1.Variant(), h1.Variant((OTHER_ENUM, OTHER_WORD)))))
    entry = _rule(h1, (WORD, OTHER_WORD, WORD), b(op.CALL, (0, 1, 3, 2), 1))
    sweep = h1.Def((WORD, OTHER_WORD, h1.BOOL, WORD), (
        _arm(h1, kind.TAG, 0, 1, b(op.CONSTRUCTOR, (0, 4, 5), 1),
             b(op.CONSTRUCTOR, (1, 6, 7), 3), b(op.CALL, (5, 7, 8, 9), 1),
             b(op.CALL, (4, 6, 8, 10, 2), 2), b(op.CONSTRUCTOR, (3, 10, 9), 1)),
        _arm(h1, kind.TAG, 0, 0, b(op.CONSTRUCTOR, (1,), 2),
             b(op.LITERAL, (2,), 0), b(op.EQUAL, (3, 0))),
    ))
    gate = h1.Def((ENUM, OTHER_ENUM, h1.BOOL, ENUM, h1.BOOL), tuple(
        _arm(h1, kind.ATOM, 2, carry, b(op.TABLE, (0, 1, 2, 3, 4))) for carry in (1, 0)
    ))
    table = h1.Table(gate.sorts, _sweep_rows())
    return h1.Library(sorts, (table,), (entry, sweep, gate), 0)


def _i1_sweep():
    b = i1.Box
    op, kind = i1.Op, i1.GuardKind
    sorts = i1.EnumDecl(8), i1.WordDecl(ENUM), i1.EnumDecl(5), i1.WordDecl(OTHER_ENUM)
    entry = _rule(i1, (WORD, OTHER_WORD, WORD), b(op.EMPTY, (3,), WORD),
                  b(op.LITERAL, (4,), 0), b(op.CALL, (0, 1, 4, 3, 2), 1))
    sweep = i1.Def((WORD, OTHER_WORD, i1.BOOL, WORD, WORD), (
        _arm(i1, kind.NONEMPTY, 0, 0, b(op.END_R, (0, 5, 6), WORD),
             b(op.END_R, (1, 7, 8), OTHER_WORD), b(op.TABLE, (5, 7, 2, 9, 10)),
             b(op.END_L, (11, 9, 3), WORD), b(op.CALL, (6, 8, 10, 11, 4), 1)),
        _arm(i1, kind.EMPTY, 0, 0, b(op.EMPTY, (1,), OTHER_WORD), b(op.EQUAL, (3, 4))),
    ))
    table = i1.Table((ENUM, OTHER_ENUM, i1.BOOL, ENUM, i1.BOOL), _sweep_rows())
    return i1.Library(sorts, (table,), (entry, sweep), 0)


def _check_caps(case, api, program, prompt, result, meters):
    exact = api.Profile(*meters)
    case.assertEqual(api.run(program, prompt, profile=exact, trace_events=True), result)
    for cap, requirement in zip("APTL", meters):
        below = replace(exact, **{cap: requirement - 1})
        with case.subTest(cap=cap):
            if cap == "L":
                with case.assertRaisesRegex(ValueError, "exceeds L"):
                    api.run(program, prompt, profile=below)
            else:
                exhausted = api.run(program, prompt, profile=below)
                case.assertEqual((exhausted.status, exhausted.exhausted, exhausted.output),
                                 ("exhausted", cap, None))


class CheckedRuns(unittest.TestCase):
    def _run_prompt(self, program, prompt):
        result = i1.run(program, prompt, trace_events=True)
        if result.status == "success":
            _check_caps(self, i1, program, prompt, result,
                        (result.peak_attention, result.peak_paper, result.ticks, result.image_bits))
        return result

    def _run(self, program, entries, **signature_fields):
        return self._run_prompt(program, _prompt(program, entries, **signature_fields))


class Walkthroughs(CheckedRuns):
    def _replay(self, api, program, entries, output, meters):
        attention, paper, ticks, bits = meters
        head = program.definitions[program.entry].sorts
        signature = api.PublicSignature(head[:-1], answer=head[-1])
        prompt = api.Prompt(signature, (), entries)
        image = api.encode(program, signature)
        self.assertEqual(len(image) * 8, bits)
        program = api.decode(image, signature)
        self.assertEqual(api.encode(program, signature), image)
        result = api.run(program, prompt, trace_events=True)
        self.assertEqual((result.status, result.output), ("success", output))
        self.assertEqual((result.peak_attention, result.peak_paper, result.ticks),
                         (attention, paper, ticks))
        if api is i1:
            self.assertEqual(result.image_bits, bits)
        _check_caps(self, api, program, prompt, result, meters)
        return result

    def test_two_boundaries_and_reversible_extension(self):
        # Each tuple records peak fields, ticks, image bits and cold load.
        h1_expected = {
            "First": ((144, 420, 216, 2), (192, 500, 216, 2), (372, 800, 216, 2)),
            "Last": ((188, 784, 448, 4), (244, 3112, 448, 16), (424, 11842, 448, 61)),
            "F": ((248, 1266, 360, 6), (512, 4330, 360, 22), (1472, 15820, 360, 82)),
            "I": ((284, 1990, 528, 10), (540, 5918, 528, 30), (1500, 20648, 528, 105)),
        }
        i1_boundary = ((132, 480, 184, 9 * RHO), (148, 544, 184, 9 * RHO),
                       (208, 784, 184, 9 * RHO))
        i1_expected = {
            "First": i1_boundary, "Last": i1_boundary,
            "F": ((236, 860, 192, 2), (252, 1196, 192, 2), (312, 2456, 192, 2)),
            "I": ((140, 588, 192, 9 * RHO), (156, 924, 192, 9 * RHO),
                  (216, 2184, 192, 9 * RHO)),
        }
        for api, programs, expected in ((h1, _h1_boundaries(), h1_expected),
                                         (i1, _i1_boundaries(), i1_expected)):
            for name, program in programs.items():
                for n, (paper, ticks, bits, cold) in zip(LENGTHS, expected[name]):
                    with self.subTest(dialect=api.__name__, query=name, n=n):
                        m = n + (name == "I")
                        line = _tree(7, m) if api is h1 else (7,) * m
                        entries = (line,) if name in ("First", "Last") else (line, 7)
                        q = n + (name == "F")
                        output = (7,) if name in ("First", "Last") else (
                            (1, 7) * q + (0,) if api is h1 else (q,) + (7,) * q
                        )
                        result = self._replay(api, program, entries, output, (6, paper, ticks, bits))
                        self.assertEqual(api.cognitive_load(result, rho=RHO, auto_cap=32), cold)

    def test_two_state_sweep(self):
        h1_expected = (
            (420, 9334, 2608, 94, 185 * RHO),
            (1044, 43326, 2608, 450, 765 * RHO),
            (3324, 170796, 2608, 1785, 2940 * RHO),
        )
        i1_expected = (
            (424, 9582, 2328, 75 * RHO, 61 * RHO),
            (1048, 43734, 2328, 211 * RHO, 141 * RHO),
            (3328, 171804, 2328, 721 * RHO, 441 * RHO),
        )
        for api, program, expected in ((h1, _h1_sweep(), h1_expected),
                                        (i1, _i1_sweep(), i1_expected)):
            for n, (paper, ticks, bits, cold, prepared) in zip(LENGTHS, expected):
                with self.subTest(dialect=api.__name__, n=n):
                    values = (4,) * (n - 1) + (3,)
                    if api is h1:
                        entries = _tree(7, n), _tree(4, n, nil=2, cons=3)
                        output = tuple(token for value in values for token in (1, value)) + (0,)
                    else:
                        entries = ((7,) * n, (4,) * n)
                        output = (n, *values)
                    result = self._replay(api, program, entries, output, (6, paper, ticks, bits))
                    self.assertEqual(api.cognitive_load(result, rho=RHO, auto_cap=32), cold)
                    grants = ({"prepared": ((2, 7),)} if api is h1 else
                              {"prepared_tables": ((0, 7),)})
                    self.assertEqual(api.cognitive_load(result, rho=RHO, auto_cap=32, **grants),
                                     prepared)
                    if api is i1:
                        observed = [event for event in result.events if event.kind == "TABLE"]
                        self.assertEqual([(event.mask, event.matched) for event in observed],
                                         [(7, (78,))] + [(7, (79,))] * (n - 1))
                        cap = n - 1
                        self.assertEqual(api.cognitive_load(result, rho=RHO, auto_cap=cap, **grants),
                                         cold - cap * Fraction(7, 4))

            head = program.definitions[program.entry].sorts
            raw = (h1.Term(0), h1.Term(2)) if api is h1 else ((), ())
            prompt = api.Prompt(api.PublicSignature(head[:-1]), (), raw)
            empty = api.run(program, prompt) if api is h1 else self._run_prompt(program, prompt)
            self.assertEqual((empty.status, empty.output), ("success", (0,)))


FOCUS = 5
WORD_SORTS = (i1.EnumDecl(8), i1.WordDecl(ENUM), i1.FocusDecl(WORD))


def _box(name, *wires, aux=0):
    return i1.Box(i1.Op[name], wires, aux)


def _program(head, *boxes, sorts=WORD_SORTS, tables=(), dependencies=()):
    return i1.Library(sorts, tables, (_rule(i1, head, *boxes), *dependencies), 0)


def _prompt(program, entries, **signature_fields):
    head = program.definitions[program.entry].sorts
    records = signature_fields.pop("records", ())
    return i1.Prompt(i1.PublicSignature(head[:-1], answer=head[-1], **signature_fields),
                     records, entries)


class _DispatchMeter(_Machine):
    """Observe paid work at elementary dispatch boundaries without changing it."""

    def __init__(self, program, prompt):
        super().__init__(program, prompt, i1.Profile(), True)
        self.ledger = []
        self.charges = None

    def elementary(self, frame, box):
        if box.op < i1.Op.EMPTY:
            return super().elementary(frame, box)
        before = self.ticks, self.paper.live
        self.charges = []
        super().elementary(frame, box)
        self.ledger.append((box.op.name, before, (self.ticks, self.paper.live), self.charges))
        self.charges = None

    def tick(self, ticks):
        if self.charges is not None:
            self.charges.append(("tick", ticks, self.paper.live))
        return super().tick(ticks)

    def merge(self, frame, cell, value):
        if self.charges is not None:
            self.charges.append(("merge", self.ticks, self.paper.live))
        return super().merge(frame, cell, value)


class Formation(CheckedRuns):
    def test_all_sort_records_and_canonical_auxiliaries(self):
        sort_a = (i1.EnumDecl(8), i1.WordDecl(ENUM), i1.FocusDecl(WORD),
                  i1.TreeDecl((i1.Variant((WORD,)),)), i1.WordDecl(i1.LABEL),
                  i1.WordDecl(i1.BOOL))
        sort_b = (i1.FocusDecl(6), i1.TreeDecl((i1.Variant((6,)),)),
                  i1.EnumDecl(8), i1.WordDecl(5))
        a = _program((WORD, 6), _box("START_L", 0, 3, aux=FOCUS),
                     _box("CALL", 3, 1, aux=1), sorts=sort_a,
                     dependencies=(_rule(i1, (FOCUS, 6), _box("START_L", 2, 0, aux=FOCUS),
                                         _box("CONSTRUCTOR", 1, 2)),))
        b = _program((6, 4), _box("START_L", 0, 21, aux=3), _box("CALL", 21, 1, aux=1),
                     sorts=sort_b,
                     dependencies=(_rule(i1, (3, 4), _box("START_L", 18, 0, aux=3),
                                         _box("CONSTRUCTOR", 1, 18)),))
        pa, pb = _prompt(a, ((2, 7),)), _prompt(b, ((2, 7),))
        for program, prompt in ((a, pa), (b, pb)):
            data = i1.encode(program, prompt.signature)
            replay = i1.decode(data, prompt.signature)
            self.assertEqual(i1.encode(replay, prompt.signature), data)
            self.assertEqual(self._run_prompt(replay, prompt).output, (0, 2, 2, 7))
        self.assertEqual(i1.canonical_key(a, pa.signature), i1.canonical_key(b, pb.signature))
        self.assertNotEqual(i1.canonical_key(a, pa.signature),
                            i1.canonical_key(a, replace(pa.signature, labels=frozenset({0, 5}))))
        # Focus can be reached only through an auxiliary and local wire.
        local = _program((WORD, WORD), _box("START_L", 0, 2, aux=FOCUS),
                         _box("START_L", 1, 2, aux=FOCUS))
        self.assertEqual(len(i1.decode(i1.canonical_skill(local, 0)).sorts), 3)

    def test_forbidden_sorts_and_guards(self):
        base = _program((WORD, WORD), _box("EQUAL", 0, 1))
        invalid = (
            replace(base, sorts=(*WORD_SORTS, i1.WordDecl(ENUM))),
            replace(base, sorts=(*WORD_SORTS, i1.FocusDecl(WORD))),
            replace(base, sorts=(*WORD_SORTS, i1.WordDecl(i1.REF))),
            replace(base, sorts=(*WORD_SORTS, i1.FocusDecl(ENUM))),
            replace(base, sorts=(*WORD_SORTS, i1.TreeDecl((i1.Variant((FOCUS,)),)))),
            replace(base, tables=(i1.Table((WORD,), ((0,),)),)),
            replace(base, tables=(i1.Table((FOCUS,), ((0,),)),)),
            _program((FOCUS, WORD), _box("START_L", 1, 0, aux=FOCUS)),
            _program((WORD, FOCUS), _box("START_L", 0, 1, aux=FOCUS)),
            _program((WORD, WORD), _box("START_L", 0, 1, aux=WORD)),
            _program((WORD, WORD), _box("EMPTY", 0, aux=ENUM)),
            _program((WORD, WORD), _box("LITERAL", 0, aux=0)),
            _program((i1.REF, i1.REF), _box("SEEK_LINK", 0, 2, 1, 3, aux=6)),
        )
        for program in invalid:
            with self.subTest(program=program), self.assertRaises(ValueError):
                i1.validate(program)
        for kind in (i1.GuardKind.EMPTY, i1.GuardKind.NONEMPTY):
            other = (i1.GuardKind.NONEMPTY if kind == i1.GuardKind.EMPTY
                     else i1.GuardKind.EMPTY)
            arms = (_arm(i1, kind, 0, 0, _box("EQUAL", 0, 1)),
                    _arm(i1, other, 0, 0, _box("EQUAL", 0, 1)))
            for bad in (replace(arms[1].guard, kind=kind), replace(arms[1].guard, wires=(1,)),
                        replace(arms[1].guard, auxiliary=1), replace(arms[1].guard, wires=())):
                changed = i1.Def((WORD, WORD), (arms[0], replace(arms[1], guard=bad)))
                with self.assertRaises(ValueError):
                    i1.validate(replace(base, definitions=(changed,)))
            program = replace(base, definitions=(i1.Def((WORD, WORD), arms),))
            for word in ((), (2,)):
                self.assertEqual(self._run(program, (word,)).output, (len(word), *word))

    def test_direct_label_tables(self):
        label = i1.LABEL
        codes = (0, 49, 800, *(1000 + x for x in range(12)), 2**32 - 1)
        sig = i1.PublicSignature((label,), codes, absence_label=800, answer=label)
        rows = tuple((i, 15 - i) for i in reversed(range(16)))
        program = _program((label, label), _box("TABLE", 0, 1), sorts=(),
                           tables=(i1.Table((label, label), rows),))
        data = i1.encode(program, sig)
        with self.assertRaises(ValueError):
            i1.validate(program)
        with self.assertRaises(ValueError):
            i1.decode(data)
        self.assertEqual(i1.decode(data, sig).tables[0].rows, tuple(sorted(rows)))
        self.assertEqual(i1.encode(i1.decode(data, sig), sig), data)
        for rank in range(16):
            raw = i1.Prompt(sig, (), (codes[rank],))
            run = self._run_prompt(program, raw)
            self.assertEqual(run.output, (codes[15 - rank],))
            self.assertEqual(run.events[-1].matched, (rank,))
        key = i1.table_key(program, 0, sig)
        self.assertEqual(key, ((("Label", codes),) * 2, tuple(sorted(rows))))
        enum_key = ((2, ("Label", codes)), ((0, 0),))
        self.assertEqual(i1.canonical_order_key(key), (1, (((1, codes),) * 2, tuple(sorted(rows)))))
        self.assertLess(i1.canonical_order_key(enum_key), i1.canonical_order_key(key))
        skill = i1.canonical_skill(program, 0, sig)
        self.assertEqual(i1.canonical_order_key(skill), (0, skill))
        other_codes = replace(sig, labels=tuple(47 if c == 49 else c for c in codes))
        self.assertEqual(i1.canonical_skill(program, 0, other_codes), skill)
        self.assertNotEqual(i1.canonical_skill_key(program, 0, sig),
                            i1.canonical_skill_key(program, 0, other_codes))
        wider = replace(sig, labels=sig.labels | {41})
        for action in (lambda: i1.validate(program, wider), lambda: i1.decode(data, wider),
                       lambda: i1.validate(program, replace(sig, labels={0, 800}))):
            with self.assertRaises(ValueError):
                action()
        table = i1.Table((label,), ((2,),))
        small = replace(sig, labels={0, 800})
        for invalid, signature in (
            (table, small), (replace(table, rows=((True,),)), small),
            (replace(table, rows=((0,), (0,))), small), (replace(table, rows=()), small),
            (replace(table, rows=((0, 0),)), small), (replace(table, sorts=(True,)), small),
            (replace(table, sorts=(i1.REF,)), small), (table, None), (table, wider),
            (replace(table, rows=((0,),) * 201), sig),
        ):
            with self.subTest(table=invalid), self.assertRaises(ValueError):
                i1.table_key(replace(program, tables=(invalid,)), 0, signature)
        for code in (-1, 2**32, True):
            with self.assertRaises(ValueError):
                replace(sig, labels=sig.labels | {code})
        with self.assertRaises(ValueError):
            i1.validate(_program((label,), _box("LITERAL", 0, aux=800), sorts=()),
                        replace(sig, entries=()))
        # The wider alphabet is still valid for a non-tabular Label read.
        read = _program((i1.REF, label), _box("LABEL", 0, 1), sorts=())
        self.assertEqual(self._run(read, (None,), labels=wider.labels, absence_label=800).output, (800,))

    def test_codec_truncation_padding_and_bit_mutations(self):
        label = i1.LABEL
        guarded = i1.Def((WORD, WORD), tuple(
            _arm(i1, kind, 0, 0, _box("EQUAL", 0, 1))
            for kind in (i1.GuardKind.EMPTY, i1.GuardKind.NONEMPTY)))
        cases = (
            ("end", _program((WORD, WORD), _box("END_R", 0, 2, 1, aux=WORD)), {}),
            ("label", _program((label, label), _box("TABLE", 0, 1), sorts=(),
                               tables=(i1.Table((label, label), ((0, 2), (1, 0))),)),
             {"labels": (0, 300, 900)}),
            ("mixed", _program((ENUM, label), _box("TABLE", 0, 1),
                               sorts=(i1.EnumDecl(8),),
                               tables=(i1.Table((ENUM, label), ((0, 2), (1, 0))),)),
             {"labels": (0, 300, 900)}),
            ("focus", _program((WORD, ENUM), _box("START_L", 0, 2, aux=FOCUS),
                               _box("MOVE_L", 2, 1, 3, aux=FOCUS)), {}),
            ("guards", i1.Library(WORD_SORTS, (), (guarded,), 0), {}),
        )
        for name, program, fields in cases:
            signature = _prompt(program, (), **fields).signature
            data = i1.encode(program, signature)
            key = i1.canonical_key(program, signature)
            with self.subTest(image=name):
                for size in range(len(data)):
                    with self.assertRaises(ValueError):
                        i1.decode(data[:size], signature)
                for corrupt in (data + b"\0", bytes([255]) + data[1:]):
                    with self.assertRaises(ValueError):
                        i1.decode(corrupt, signature)
                rejected = 0
                for bit in range(len(data) * 8):
                    changed = bytearray(data)
                    changed[bit // 8] ^= 1 << (bit % 8)
                    try:
                        decoded = i1.decode(bytes(changed), signature)
                    except ValueError:
                        rejected += 1
                    else:
                        # Some flips encode another well-formed program.
                        self.assertNotEqual(i1.canonical_key(decoded, signature), key,
                                            (name, bit))
                        self.assertEqual(i1.encode(decoded, signature), bytes(changed))
                self.assertGreater(rejected, len(data) * 4)
                self.assertLess(rejected, len(data) * 8)


class Machine(CheckedRuns):
    def test_mirror_boundaries_and_moves(self):
        for word in ((), (4,), (1, 2, 4)):
            observed = []
            for side, source in (("L", word), ("R", word[::-1])):
                start, move = "START_" + side, "MOVE_" + side
                opposite = "MOVE_" + ("R" if side == "L" else "L")
                program = _program((WORD, ENUM), _box(start, 0, 2, aux=FOCUS),
                                   _box(move, 2, 1, 3, aux=FOCUS),
                                   _box(opposite, 3, 1, 2, aux=FOCUS))
                result = self._run(program, (source,))
                self.assertEqual((result.status, result.output),
                                 ("success", (word[0],)) if word else ("inconsistent", None))
                if word:
                    self.assertEqual(result.events[-1].compare_pairs, len(word))
                observed.append((result.ticks, result.peak_paper, result.live_paper))
                end = _program((WORD, WORD), _box("END_" + side, 0, 2, 1, aux=WORD))
                stripped = self._run(end, (source,))
                expected = source[1:] if side == "L" else source[:-1]
                self.assertEqual(stripped.output, (len(expected), *expected) if word else None)
            self.assertEqual(*observed)

    def test_start_inverse_and_move_conflict_port_order(self):
        for word in ((), (4,), (4, 3)):
            program = _program((WORD, WORD), _box("START_R", 0, 2, aux=FOCUS),
                               _box("START_R", 1, 2, aux=FOCUS))
            self.assertEqual(self._run(program, (word,)).output, (len(word), *word))
            mismatch = _program((WORD, WORD), _box("START_R", 0, 2, aux=FOCUS),
                                _box("START_L", 1, 2, aux=FOCUS))
            self.assertEqual(self._run(mismatch, (word,)).status,
                             "inconsistent" if word else "success")
        for start, ports, expected in (
            ("START_L", (3, 1, 4), (634, 204, 136)),
            ("START_R", (4, 1, 3), (650, 204, 140)),
        ):
            program = _program((WORD, ENUM, i1.BOOL), _box(start, 0, 3, aux=FOCUS),
                               _box("MOVE_L", *ports, aux=FOCUS), _box("LITERAL", 2))
            result = self._run(program, ((3,), 2))
            self.assertEqual(result.status, "inconsistent")
            self.assertEqual((result.ticks, result.peak_paper, result.live_paper), expected)
            machine = _DispatchMeter(program, _prompt(program, ((3,), 2)))
            self.assertEqual(machine.execute(), ("inconsistent", None))
            name, before, after, charges = machine.ledger[-1]
            self.assertEqual((name, before), ("MOVE_L", (590, 140)))
            if start == "START_L":
                self.assertEqual(after, (634, 140))
                self.assertEqual(charges, [("tick", 4, 140)] * 11 + [("merge", 634, 140)])
            else:
                self.assertEqual(after, (650, 144))
                self.assertEqual(charges, [("tick", 4, 140)] * 11 +
                                 [("tick", 16, 140), ("merge", 650, 144),
                                  ("merge", 650, 144)])

    def test_word_versions_and_raw_spans(self):
        record = 6
        program = _program(
            (WORD, ENUM, ENUM, record),
            _box("START_R", 0, 4, aux=FOCUS),
            _box("END_R", 5, 1, 0, aux=WORD),
            _box("END_R", 6, 2, 0, aux=WORD),
            _box("END_R", 5, 9, 7, aux=WORD),
            _box("END_R", 8, 2, 7, aux=WORD),
            _box("MOVE_R", 4, 10, 11, aux=FOCUS),
            _box("CONSTRUCTOR", 3, 5, 6, 8, 10),
            sorts=(*WORD_SORTS, i1.TreeDecl((i1.Variant((WORD, WORD, WORD, ENUM)),))))
        for length in (1, 3, 4, 8, 9, 31, 32, 33):
            with self.subTest(length=length):
                word = tuple(k % 8 for k in range(length))
                result = self._run(program, (word, 6, 5))
                self.assertEqual(result.output, (0, length + 1, *word, 6, length + 1, *word, 5,
                                                 length + 1, *word, 5, word[-1]))

        share = _program((WORD, WORD, WORD), _box("EQUAL", 0, 1), _box("EQUAL", 0, 2))
        x, y = tuple(range(8)), tuple(list(range(8)))
        shared, copied = self._run(share, (x, x)), self._run(share, (x, y))
        self.assertEqual(shared, copied)
        self.assertEqual(shared.events[1].compare_pairs, 8)
        different = self._run(share, (x, (0, 1, 7, 3, 4, 5, 6, 7)))
        self.assertEqual((different.status, different.events[-1].compare_pairs), ("inconsistent", 3))
        ordinary = _program((WORD, WORD, WORD), _box("EQUAL", 0, 2))
        plain = self._run(ordinary, (x, x))
        self.assertEqual(shared.ticks - plain.ticks, 126 + 16 + 8 * 92)

    def test_exponentially_shared_tree_still_obeys_raw_paper_cap(self):
        tree = i1.TreeDecl((i1.Variant(), i1.Variant((3, 3))))
        program = _program((3, i1.BOOL), _box("LITERAL", 1), sorts=(tree,))
        term = i1.Term(0)
        for _ in range(80):
            term = i1.Term(1, (term, term))
        for cap in (0, 64, 4096):
            prompt = _prompt(program, (term,))
            result = i1.run(program, prompt, profile=replace(i1.Profile(), P=cap))
            self.assertEqual((result.status, result.exhausted), ("exhausted", "P"))

    def test_independent_builds_and_alias_conflicts(self):
        build = _program((WORD, ENUM, ENUM, WORD), _box("END_L", 4, 1, 0, aux=WORD),
                         _box("END_L", 5, 2, 0, aux=WORD), _box("EQUAL", 4, 5),
                         _box("EQUAL", 4, 3))
        same = self._run(build, ((1, 2), 3, 3))
        self.assertEqual(same.output, (3, 3, 1, 2))
        self.assertEqual(same.events[3].compare_pairs, 3)
        wrong = self._run(build, ((1, 2), 3, 4))
        self.assertEqual((wrong.status, wrong.events[-1].compare_pairs), ("inconsistent", 1))
        alias = _program((WORD, ENUM), _box("END_L", 0, 1, 0, aux=WORD))
        result = self._run(alias, ((4,),))
        self.assertEqual((result.status, result.events[-1].compare_pairs), ("inconsistent", 0))
        actual = _program((WORD, ENUM, WORD), _box("END_R", 0, 1, 2, aux=WORD))
        for n in (1, 5, 20):
            correct = self._run(actual, ((7,) * n, 7))
            wrong = self._run(actual, ((7,) * n, 6))
            self.assertEqual((wrong.status, wrong.ticks, wrong.peak_paper, wrong.live_paper),
                             ("inconsistent", 396 + 16 * n, 132 + 4 * n, 92 + 4 * n))
            self.assertEqual(correct.output, (n - 1,) + (7,) * (n - 1))
        machine = _DispatchMeter(actual, _prompt(actual, ((7,), 6)))
        self.assertEqual(machine.execute(), ("inconsistent", None))
        self.assertEqual(machine.ledger[-1], ("END_R", (368, 100), (412, 100),
                                              [("tick", 4, 100)] * 11 + [("merge", 412, 100)]))

    def test_scans_with_hit_miss_and_sleep(self):
        for side, word in (("L", (1, 4, 2)), ("R", (2, 4, 1))):
            program = _program((WORD, ENUM, i1.BOOL),
                               _box("START_" + side, 0, 3, aux=FOCUS),
                               _box("SEEK_" + side, 3, 1, 4, 2, aux=FOCUS))
            for marks, symbol, answer, positions in ((word, 4, 1, 2), (word, 7, 0, 4),
                                                       ((), 4, 0, 1), ((4,), 4, 1, 1)):
                result = self._run(program, (marks, symbol))
                self.assertEqual((result.output, result.events[-1].scan_positions),
                                 ((answer,), positions))
            stalled = replace(program, definitions=(_rule(
                i1, (WORD, ENUM, i1.BOOL),
                _box("SEEK_" + side, 3, 1, 4, 2, aux=FOCUS),
                _box("START_" + side, 0, 3, aux=FOCUS)),))
            self.assertEqual([(e.mask, e.scan_positions) for e in self._run(stalled, (word, 4)).events
                              if e.kind.startswith("SEEK")], [(2, 0), (3, 2)])
            hit = _program((WORD, ENUM, ENUM), _box("START_" + side, 0, 3, aux=FOCUS),
                           _box("SEEK_" + side, 3, 1, 4, 5, aux=FOCUS),
                           _box("MOVE_" + side, 4, 2, 6, aux=FOCUS))
            self.assertEqual(self._run(hit, (word, 4)).output, (2,))
            opposite = "R" if side == "L" else "L"
            miss = _program((WORD, ENUM, WORD), _box("START_" + side, 0, 3, aux=FOCUS),
                            _box("SEEK_" + side, 3, 1, 4, 5, aux=FOCUS),
                            _box("START_" + opposite, 2, 4, aux=FOCUS))
            self.assertEqual(self._run(miss, (word, 7)).output, (len(word), *word))
        linked = _program((i1.REF, i1.LABEL, i1.BOOL), _box("SEEK_LINK", 0, 1, 3, 2), sorts=())
        path = (i1.RawRecord(4, (1,)), i1.RawRecord(5))
        kwargs = dict(labels=(0, 4, 5, 7), slots=("next",), records=path)
        for source, target, answer, count in ((0, 4, 1, 1), (0, 5, 1, 2),
                                              (0, 7, 0, 3), (None, 0, 0, 1)):
            result = self._run(linked, (source, target), **kwargs)
            self.assertEqual((result.output, result.events[-1].scan_positions), ((answer,), count))
        endpoint = _program((i1.REF, i1.LABEL, i1.REF),
                            _box("SEEK_LINK", 0, 1, 2, 3), sorts=())
        for entry, expected in (((0, 4), 0), ((0, 5), 1), ((0, 7), None)):
            self.assertEqual(self._run(endpoint, entry, **kwargs).output, (expected,))
        cycle = (i1.RawRecord(4, (1,)), i1.RawRecord(5, (0,)))
        prompt = _prompt(linked, (0, 7), **(kwargs | {"records": cycle}))
        result = i1.run(linked, prompt, profile=replace(i1.Profile(), T=900), trace_events=True)
        self.assertEqual((result.status, result.exhausted, result.output), ("exhausted", "T", None))
        with self.assertRaises(ValueError):
            i1.pack_trace(result)

    def test_failed_split_scans_and_attention_cap(self):
        witness = _rule(i1, (WORD, i1.BOOL),
                        _box("START_L", 0, 2, aux=FOCUS), _box("LITERAL", 3, aux=4),
                        _box("LITERAL", 4, aux=0), _box("SEEK_L", 2, 3, 5, 4, aux=FOCUS))
        program = _program((WORD, i1.BOOL), _box("SPLIT", 0, 1, aux=1),
                           dependencies=(witness,))
        prompt = _prompt(program, ((2, 4),))
        result = self._run_prompt(program, prompt)
        self.assertEqual((result.output, result.peak_attention), ((0,), 7))
        self.assertEqual([(e.owner, e.scan_positions) for e in result.events if e.kind == "SEEK_L"],
                         [(1, 2), (2, 2)])
        packet = i1.pack_trace(result)
        self.assertEqual(i1.unpack_trace(packet), result)
        i1.verify_replay(packet, self._run_prompt(program, prompt))

        middle = _rule(i1, (WORD, i1.BOOL), _box("SPLIT", 0, 1, aux=2))
        nested = replace(program, definitions=(program.definitions[0], middle, witness))
        prompt = _prompt(nested, ((2, 4),))
        nested_run = self._run_prompt(nested, prompt)
        self.assertEqual((nested_run.status, nested_run.output, nested_run.peak_attention,
                          nested_run.peak_paper, nested_run.ticks, nested_run.live_paper),
                         ("success", (1,), 8, 376, 2992, 76))
        self.assertEqual([call.parent for call in nested_run.invocations], [None, 0, 1, 1])
        self.assertEqual([(e.owner, e.mask, e.scan_positions) for e in nested_run.events
                          if e.kind == "SEEK_L"], [(2, 11, 2), (3, 11, 2)])
        machine = _DispatchMeter(nested, prompt)
        self.assertEqual(machine.execute(), ("success", (1,)))
        self.assertEqual(tuple(machine.events), nested_run.events)
        self.assertEqual([(before, after) for op, before, after, _ in machine.ledger
                          if op == "SEEK_L"],
                         [((1408, 252), (1528, 256)), ((2512, 260), (2632, 264))])

    def test_primitive_execution_and_formation_cap_boundaries(self):
        label = i1.LABEL
        cases = []
        for side in "LR":
            cases.extend((
                ("End_" + side, _program((WORD, WORD), _box("END_" + side, 0, 2, 1, aux=WORD)),
                 ((4,),), {}, (0,)),
                ("Move_" + side, _program((WORD, ENUM), _box("START_" + side, 0, 2, aux=FOCUS),
                                          _box("MOVE_" + side, 2, 1, 3, aux=FOCUS)),
                 ((4,),), {}, (4,)),
                ("Seek_" + side, _program((WORD, ENUM, i1.BOOL),
                                          _box("START_" + side, 0, 3, aux=FOCUS),
                                          _box("SEEK_" + side, 3, 1, 4, 2, aux=FOCUS)),
                 ((4, 3), 4), {}, (1,)),
            ))
        cases.extend((
            ("SeekLink", _program((i1.REF, label, i1.BOOL), _box("SEEK_LINK", 0, 1, 3, 2),
                                  sorts=()), (0, 5),
             dict(labels=(0, 4, 5), slots=("next",),
                  records=(i1.RawRecord(4, (1,)), i1.RawRecord(5))), (1,)),
            ("Label table", _program((label, label), _box("TABLE", 0, 1), sorts=(),
                                     tables=(i1.Table((label, label), ((0, 1), (1, 0))),)),
             (0,), dict(labels=(0, 300)), (300,)),
        ))
        for name, program, entries, fields, answer in cases:
            with self.subTest(primitive=name):
                result = self._run(program, entries, **fields)
                self.assertEqual((result.status, result.output), ("success", answer))

    def test_seek_setup_scratch_release_and_inverse_stalls(self):
        word = _program((WORD, ENUM, i1.BOOL), _box("START_L", 0, 3, aux=FOCUS),
                        _box("SEEK_L", 3, 1, 4, 2, aux=FOCUS))
        link = _program((i1.REF, i1.LABEL, i1.BOOL), _box("SEEK_LINK", 0, 1, 3, 2), sorts=())
        fields = dict(labels=(0, 4, 5), slots=("next",),
                      records=(i1.RawRecord(4, (1,)), i1.RawRecord(5)))
        cases = (
            (word, ((1, 4, 2), 4), {}, (1,), (856, 200, 80), (616, 136), (800, 96),
             22, 720, ("merge", 736, 140)),
            (word, ((), 4), {}, (0,), (724, 188, 68), (568, 124), (668, 84),
             1, 588, ("merge", 604, 128)),
            (link, (0, 5), fields, (1,), (522, 156, 64), (382, 116), (482, 72),
             5, None, ("merge", 418, 116)),
            (link, (None, 0), fields, (0,), (506, 156, 64), (382, 116), (466, 72),
             1, None, ("merge", 402, 116)),
        )
        for program, entries, kwargs, answer, meters, start, end, reads, descriptor, merge in cases:
            prompt = _prompt(program, entries, **kwargs)
            result = self._run_prompt(program, prompt)
            machine = _DispatchMeter(program, prompt)
            self.assertEqual(machine.execute(), ("success", answer))
            self.assertEqual(tuple(machine.events), result.events)
            self.assertEqual((machine.ticks, machine.paper.peak, machine.paper.live), meters)
            name, before, after, charges = machine.ledger[-1]
            self.assertIn(name, ("SEEK_L", "SEEK_LINK"))
            self.assertEqual((before, after), (start, end))
            setup = [("tick", 16, start[1])] + [("tick", 4, start[1] + 4)] * reads
            if descriptor is not None:
                self.assertEqual(descriptor, start[0] + 16 + 4 * reads)
                setup.append(("tick", 16, start[1]))
            self.assertEqual(charges[:len(setup) + 1], setup + [merge])
        inverse_word = replace(word, definitions=(_rule(
            i1, word.definitions[0].sorts, _box("START_L", 0, 3, aux=FOCUS),
            _box("SEEK_L", 4, 1, 3, 2, aux=FOCUS)),))
        inverse_link = replace(link, definitions=(_rule(
            i1, link.definitions[0].sorts, _box("SEEK_LINK", 3, 1, 0, 2)),))
        for program, entries, kwargs, meters in (
            (inverse_word, ((1, 4, 2), 4), {}, (616, 200, 132)),
            (inverse_link, (0, 5), fields, (382, 156, 112)),
        ):
            machine = _DispatchMeter(program, _prompt(program, entries, **kwargs))
            self.assertEqual(machine.execute(), ("stuck", None))
            self.assertEqual((machine.ticks, machine.paper.peak, machine.paper.live), meters)
            self.assertEqual((machine.events[-1].mask, machine.events[-1].scan_positions), (6, 0))
            _, before, after, charges = machine.ledger[-1]
            self.assertEqual((after, charges), (before, []))

    def test_word_guard_waits_for_the_whole(self):
        gate = i1.Def((WORD, i1.BOOL), (
            _arm(i1, i1.GuardKind.EMPTY, 0, 0, _box("LITERAL", 1)),
            _arm(i1, i1.GuardKind.NONEMPTY, 0, 0, _box("LITERAL", 1, aux=1)),
        ))
        program = _program((i1.BOOL,), _box("CALL", 1, 0, aux=1),
                           _box("EMPTY", 1, aux=WORD), dependencies=(gate,))
        result = self._run(program, ())
        self.assertEqual(result.output, (0,))
        self.assertEqual([(e.mask, e.owner) for e in result.events if e.kind == "CALL"],
                         [(0, 0), (1, 0)])

    def test_tree_comparison_and_repeated_word_emission(self):
        sorts = (*WORD_SORTS, i1.TreeDecl((i1.Variant((WORD, WORD)),)))
        program = _program((6, 6, 6), _box("EQUAL", 0, 1), _box("EQUAL", 0, 2), sorts=sorts)
        x = (3, 4)
        entry = i1.Term(0, (x, x))
        same = self._run(program, (entry, entry))
        copied = self._run(program, (entry, i1.Term(0, (tuple(list(x)), tuple(list(x))))))
        self.assertEqual(same, copied)
        self.assertEqual(same.output, (0, 2, 3, 4, 2, 3, 4))
        self.assertEqual(same.events[1].compare_pairs, 4)
        wrong = self._run(program, (entry, i1.Term(0, (x, (3, 5)))))
        self.assertEqual((wrong.status, wrong.events[-1].compare_pairs), ("inconsistent", 4))
        shorter = self._run(program, (entry, i1.Term(0, (x, (3,)))))
        self.assertEqual((shorter.status, shorter.events[-1].compare_pairs), ("inconsistent", 2))


class Pricing(CheckedRuns):
    def test_equal_table_keys_tie_limits_and_keep_separate_budgets(self):
        table = i1.Table((ENUM, i1.BOOL), ((2, 1),))
        program = _program((ENUM, i1.BOOL), _box("TABLE", 0, 2, aux=1), _box("TABLE", 0, 1),
                           tables=(table, table))
        result = self._run(program, (2,))
        key = result.events[1].table_key
        self.assertEqual([(e.table_index, e.mask, e.table_key) for e in result.events[1:]],
                         [(0, 1, key), (1, 1, key)])
        grants = dict(prepared_tables=((0, 1), (1, 1)))
        self.assertEqual(i1.cognitive_load(result), 5)
        self.assertEqual(i1.cognitive_load(result, auto_cap=1,
                                           prepared_tables=((key, 1),),
                                           familiar_facts=((key, 0),)), 5)
        for cap in (1, {("table", 1): 1}, [(("table", 1), 1)],
                    [(("table", key, 1), 1)], {("table", key, 1): 1}):
            with self.subTest(cap=cap):
                self.assertEqual(i1.cognitive_load(result, auto_cap=cap, **grants),
                                 Fraction(3, 2))
                certificate = i1.certify_pricing(result, auto_cap=cap, **grants)
                i1.verify_pricing(certificate, self._run(program, (2,)))
                self.assertEqual(dict(certificate.caps),
                                 {("def", i1.canonical_skill(program, 0), 1):
                                  int(isinstance(cap, int)), ("table", key, 1): 1})
        one_lesson = i1.preparation(result, scan=1)
        self.assertEqual(i1.cognitive_load(result, auto_cap=1, **one_lesson), 3 + 2 * RHO)
        shared = replace(program, definitions=(
            _rule(i1, program.definitions[0].sorts, _box("TABLE", 0, 2),
                  _box("TABLE", 0, 1)),))
        self.assertEqual(i1.cognitive_load(self._run(shared, (2,)), auto_cap=1, **grants),
                         Fraction(13, 4))

    def test_equal_definition_keys_keep_separate_budgets(self):
        leaf = _rule(i1, (ENUM, ENUM), _box("EQUAL", 0, 1))
        program = _program((ENUM, ENUM), _box("CALL", 0, 2, aux=1),
                           _box("CALL", 0, 1, aux=2), dependencies=(leaf, leaf))
        result = self._run(program, (3,))
        reordered = i1.Library(program.sorts, (), (leaf, leaf, _rule(
            i1, (ENUM, ENUM), _box("CALL", 0, 2), _box("CALL", 0, 1, aux=1))), 2)
        self.assertEqual(self._run(reordered, (3,)), result)
        first = i1.preparation(result, owner=1)["prepared"]
        second = i1.preparation(result, owner=2)["prepared"]
        key = i1.canonical_skill(program, 1)
        self.assertEqual(key, i1.canonical_skill(program, 2))
        caps = [(("def", key, 1), 1)]
        self.assertEqual(i1.cognitive_load(result, prepared=first, auto_cap=caps), 4 + RHO)
        self.assertEqual(i1.cognitive_load(result, prepared=first | second, auto_cap=caps),
                         3 + 2 * RHO)
        self.assertEqual(i1.cognitive_load(result, prepared=((1, 1),), auto_cap=caps,
                                           policy="first_use"), 4 + RHO)
        self.assertEqual(i1.cognitive_load(result, prepared=((key, 1),), auto_cap=caps,
                                           policy="first_use"), 5)
        # Rooted cap keys may have an internal focus port.
        focus = _rule(i1, (FOCUS, WORD), _box("START_L", 1, 0, aux=FOCUS))
        internal = _program((WORD, WORD), _box("START_L", 0, 2, aux=FOCUS),
                            _box("CALL", 2, 1, aux=1), dependencies=(focus,))
        trace = self._run(internal, ((3,),))
        mode = "def", i1.canonical_skill(internal, 1), 1
        self.assertEqual(dict(i1.resolve_caps((trace,), [(mode, 1)]))[mode], 1)

    def test_cap_policy_rejects_every_invalid_entry(self):
        table = i1.Table((ENUM, i1.BOOL), ((2, 1), (3, 0)))
        program = _program((ENUM, i1.BOOL), _box("TABLE", 0, 1), tables=(table,))
        result = self._run(program, (2,))
        key = result.events[-1].table_key
        skill = i1.canonical_skill(program, 0)
        invalid = (
            True, 1.0, -1, "1", {("tabel", 1): 1}, {"arbitrary": 1}, {(1, 1): 1},
            [(("table", 1),)], [(["table", 1], 1)], [(("table", 1), 1)] * 2,
            {("table", 1): -1}, {("table", 1): True}, {("table", 1): Fraction(1)},
            {("table", False): 1}, {("table", 32): 1}, {("def", 256): 1},
            {("table", key, 4): 1}, {("def", skill, 4): 1},
            {("def", b"bogus", 0): 1}, {("def", skill + b"\0", 0): 1},
            [(("table", ([8, 2], ((2, 1),)), 0), 1)],
            {("table", (key[0], key[1][::-1]), 1): 1},
            {("table", (key[0], ((2, True),)), 1): 1},
            {("table", (key[0], ((8, 1),)), 1): 1},
            [(("table", 1), 1), (("table", key, 1), 1)],
            *(policy for kind in (UserString("table"), _StringSubclass("table"))
              for mode in ((kind, 1), (kind, key, 1))
              for policy in ({mode: 1}, [(mode, 1)])),
        )
        for cap in invalid:
            for check in (i1.cognitive_load, i1.certify_pricing):
                with self.subTest(cap=cap, check=check.__name__), self.assertRaises(ValueError):
                    check(result, auto_cap=cap)
        self.assertEqual(i1.cognitive_load(result, auto_cap={("table", 31): 1}), 3)
        unobserved = ((8, 2), ((4, 1),))
        self.assertEqual(i1.cognitive_load(result, auto_cap={("table", unobserved, 1): 1}), 3)
        certificate = i1.certify_pricing(result)
        with self.assertRaises(ValueError):
            i1.verify_pricing(replace(certificate, caps=certificate.caps * 2), result)
        label = i1.LABEL
        direct = _program((label, label), _box("TABLE", 0, 1), sorts=(),
                          tables=(i1.Table((label, label), ((0, 1),)),))
        labeled = self._run(direct, (0,), labels=(0, 300))
        _, rows = labeled.events[-1].table_key
        for codes in ((False, 300), (0, 300.0)):
            malformed = ((("Label", codes),) * 2, rows)
            with self.assertRaises(ValueError):
                i1.certify_pricing(labeled, auto_cap={("table", malformed, 1): 1})
        certificate = i1.certify_pricing(labeled)
        for tag in (UserString("Label"), _StringSubclass("Label")):
            malformed = (((tag, (0, 300)),) * 2, rows)
            cap = (("table", malformed, 1), 0)
            for check in (i1.cognitive_load, i1.certify_pricing):
                with self.subTest(tag=type(tag), check=check.__name__):
                    with self.assertRaisesRegex(ValueError, "invalid table cap columns"):
                        check(labeled, auto_cap=(cap,))
            caps = tuple(cap if mode[0] == "table" else (mode, limit)
                         for mode, limit in certificate.caps)
            with self.subTest(tag=type(tag), check="replay"):
                with self.assertRaisesRegex(ValueError, "invalid table cap columns"):
                    i1.verify_pricing(replace(certificate, caps=caps), labeled)

        other = self._run(_program((ENUM, ENUM), _box("EQUAL", 0, 1)), (2,))
        resolved = i1.resolve_caps((result, other), [(("table", 1), 1)])
        self.assertEqual(len(resolved), 3)
        self.assertEqual(sum(value for _, value in resolved), 1)
        certificate = i1.certify_pricing(result, auto_cap=resolved)
        self.assertEqual(certificate.caps, resolved)
        i1.verify_pricing(certificate, result)
        self.assertEqual(i1.certify_pricing(other, auto_cap=resolved).caps, resolved)

    def test_pricing_rejects_nonexact_table_key_tags(self):
        label = i1.LABEL
        program = _program((label, label), _box("TABLE", 0, 1), sorts=(),
                           tables=(i1.Table((label, label), ((0, 1),)),))
        result = self._run(program, (0,), labels=(0, 300))
        event = result.events[-1]
        columns, rows = event.table_key
        certificate = i1.certify_pricing(result)
        i1.verify_pricing(certificate, result)

        for tag in (UserString("Label"), _StringSubclass("Label")):
            key = (((tag, columns[0][1]), *columns[1:]), rows)
            forged = replace(result, events=(*result.events[:-1], replace(event, table_key=key)))
            for check in (i1.cognitive_load, i1.certify_pricing):
                with self.subTest(tag=type(tag), check=check.__name__):
                    with self.assertRaisesRegex(ValueError, "invalid trace table"):
                        check(forged)
            with self.subTest(tag=type(tag), check="verify_pricing result"):
                with self.assertRaisesRegex(ValueError, "invalid trace table"):
                    i1.verify_pricing(certificate, forged)
            sites = tuple((location, kind, key if location == event.site else table, index)
                          for location, kind, table, index in certificate.trace.sites)
            trace = replace(certificate.trace, sites=sites)
            with self.subTest(tag=type(tag), check="verify_pricing trace"):
                with self.assertRaisesRegex(ValueError, "invalid trace table"):
                    i1.verify_pricing(replace(certificate, trace=trace), result)

    def test_entry_sentinel_has_no_site_familiarity(self):
        program = _program((ENUM, ENUM), _box("EQUAL", 0, 1))
        result = self._run(program, (4,))
        self.assertEqual(i1.cognitive_load(result, auto_cap=1,
                                           familiar_sites=((result.events[0].site, 0),)), 2)
        exposure = i1.preparation(result)["familiar_sites"]
        self.assertEqual(len(exposure), 1)
        self.assertEqual(i1.cognitive_load(result, auto_cap=1, familiar_sites=exposure),
                         Fraction(25, 16))
        certificate = i1.certify_pricing(result, w_j=[("ENTRY", RHO), ("EQUAL", 1 - RHO)])
        self.assertEqual(certificate.load, 1)
        with self.assertRaises(ValueError):
            i1.verify_pricing(replace(certificate, load=True), result)

    def test_ranked_load_rejects_noncanonical_terms(self):
        table = i1.Table((ENUM, i1.BOOL), ((2, 0), (2, 1)))
        program = _program((ENUM, i1.BOOL), _box("TABLE", 0, 1), tables=(table,))
        result = self._run(program, (2,))
        certificate = i1.certify_pricing(result, alpha=Fraction(1, 2))
        load = certificate.load
        first, second = load.terms
        i1.verify_pricing(certificate, result)
        for terms in (
            ((first[0], first[1] + 1), first, second),
            (first, second, (3, Fraction(0))),
            (second, first),
            ((True, first[1]), second),
            ((0, first[1]), second),
            (first, (second[0], True)),
            (first, (second[0], 1)),
        ):
            with self.subTest(terms=terms):
                forged = replace(load, terms=terms)
                for left, right in ((load, forged), (forged, load)):
                    with self.assertRaisesRegex(ValueError, "invalid ranked load terms"):
                        left == right
                with self.assertRaisesRegex(ValueError, "invalid ranked load terms"):
                    i1.verify_pricing(replace(certificate, load=forged), result)

    def test_supported_rows_and_fact_familiarity(self):
        rows = ((2, 1), (1, 1), (1, 0))
        program = _program((ENUM, i1.BOOL), _box("TABLE", 0, 1),
                           tables=(i1.Table((ENUM, i1.BOOL), rows),))
        for atom, status, support in ((0, "inconsistent", ()), (1, "stuck", (0, 1)),
                                       (2, "success", (2,))):
            result = self._run(program, (atom,))
            event = result.events[-1]
            self.assertEqual((result.status, event.matched), (status, support))
            self.assertEqual(i1.cognitive_load(result), 2 + len(support))
            self.assertEqual(i1.unpack_trace(i1.pack_trace(result)), result)
        result = self._run(program, (2,))
        self.assertEqual(i1.cognitive_load(result, familiar_facts=((0, 2),), auto_cap=1),
                         2 + RHO)
        self.assertEqual(i1.cognitive_load(result, familiar_facts=((0, 2),)), 3)
        self.assertEqual(i1.cognitive_load(result, prepared_tables=((0, 1),), auto_cap=1),
                         1 + 2 * RHO)
        self.assertEqual(i1.cognitive_load(result, prepared_tables=((0, 3),), auto_cap=1), 3)
        scan = i1.preparation(result, scan=1)
        self.assertEqual(i1.cognitive_load(result, scan=1, auto_cap=1, **scan), 2 * RHO)
        self.assertEqual(i1.cognitive_load(result, scan=1, auto_cap=1,
                                           familiar_facts=((0, 2),)), 1 + RHO)
        alias = _program((ENUM, i1.BOOL), _box("TABLE", 0, 0), _box("LITERAL", 1, aux=1),
                         tables=(i1.Table((ENUM, ENUM), ((2, 1), (2, 2))),))
        self.assertEqual(self._run(alias, (2,)).events[1].matched, (1,))

    def test_frozen_price_validation(self):
        result = self._run(_i1_boundaries()["First"], ((7,),))
        prices = (("ENTRY", 1), ("END_INSPECT", 0.1))
        resolved = i1.resolve_prices((result,), prices)
        self.assertEqual(resolved["END_INSPECT"], Fraction(0.1))
        self.assertEqual(i1.cognitive_load(result, w_j=prices), 1 + Fraction(0.1))
        self.assertEqual(i1.cognitive_load(result, w_j=resolved), 1 + Fraction(0.1))
        with self.assertRaises(TypeError):
            resolved.weights["ENTRY"] = -9
        duplicate = (*prices, ("ROW", 2), ("ROW", 1))
        for weights in (duplicate, (*prices, ("ROW", 1), ("ROW", 1)),
                        (*prices, ("ROW", 2)), (("ENTRY", -9),),
                        (*prices, (UserString("ROW"), 1)),
                        (*prices, (_StringSubclass("ROW"), 1))):
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                replace(resolved, weights=weights)
        for weights in (None, duplicate, dict(resolved),
                        MappingProxyType({"ENTRY": Fraction(1)}),
                        MappingProxyType({"ENTRY": 1, "END_INSPECT": RHO}),
                        MappingProxyType({"ENTRY": Fraction(-9), "END_INSPECT": RHO}),
                        MappingProxyType(dict(resolved) | {_StringSubclass("ROW"): Fraction(1)})):
            forged = object.__new__(type(resolved))
            if weights is not None:
                object.__setattr__(forged, "weights", weights)
            for check in (i1.cognitive_load, i1.certify_pricing):
                with self.subTest(weights=weights, check=check.__name__), self.assertRaises(ValueError):
                    check(result, w_j=forged)
        self.assertEqual(len(i1.DEFAULT_WEIGHTS), 21)
        invalid = (
            1, True, {"ENTRY": 1, "END_INSPECT": RHO}, ((0, 1),), (("entry", 1),),
            ("ENTRY",), (("ENTRY",),), (("ENTRY", 1, 2),), (("ENTRY", 1),),
            (*prices, ("ENTRY", 1)), (*prices, ("ROW", 2)), (*prices, ("CALL", 0)),
            (*prices, ("MOVE", 1)), (*prices, ("MOVE", float("inf"))),
            (*prices, ("MOVE", float("-inf"))), (*prices, ("CALL", float("nan"))),
            (*prices, ("MOVE", True)), (*prices, ("MOVE", -1)), (*prices, ("MOVE", "1/8")),
            (*prices, ("LITERAL", Fraction(1, 10))), (*prices, ("LINK", 1j)),
            (*prices, (UserString("ROW"), 1)), (*prices, (_StringSubclass("ROW"), 1)),
            (("ENTRY", RHO), ("END_INSPECT", RHO)),
        )
        for w_j in invalid:
            with self.subTest(w_j=w_j), self.assertRaises(ValueError):
                i1.resolve_prices((result,), w_j)
        later = self._run(_i1_boundaries()["F"], ((7,), 7))
        with self.assertRaises(ValueError):
            i1.resolve_prices((result, later), prices)
        self.assertEqual(i1.resolve_prices((result, later), (*prices, ("END_BUILD", 2)))["END_BUILD"], 2)
        for parameters in ({"alpha": 1}, {"alpha": True}, {"rho": 0}, {"rho": 2}, {"auto_cap": -1}):
            with self.assertRaises(ValueError):
                i1.cognitive_load(result, **parameters)

    def test_raw_and_packed_interleaved_ranks_and_restrictions(self):
        callee = _rule(i1, (WORD, ENUM, i1.BOOL),
                       _box("SEEK_L", 3, 1, 4, 2, aux=FOCUS),
                       _box("START_L", 0, 3, aux=FOCUS))
        program = _program((WORD, ENUM, i1.BOOL, i1.BOOL),
                           _box("CALL", 0, 1, 4, aux=1), _box("CALL", 0, 1, 3, aux=1),
                           _box("CALL", 0, 1, 2, aux=1), dependencies=(callee,))
        result = self._run(program, ((1, 7), 7, 1))
        events = [(event.owner, event.mask, event.scan_positions)
                  for event in result.events if event.kind == "SEEK_L"]
        self.assertEqual(events, [(1, 2, 0), (2, 2, 0), (3, 10, 0),
                                  (1, 3, 2), (2, 3, 2), (3, 11, 2)])
        packed = i1.pack_trace(result)
        decoded = i1.unpack_trace(packed)
        self.assertEqual(result, decoded)
        for corrupted in (replace(packed, dequeues=packed.dequeues[:-5]),
                          replace(packed, dequeues=packed.dequeues + packed.dequeues[-5:]),
                          replace(packed, header=packed.header[:-1]),
                          replace(packed, header=packed.header + b"\0"),
                          replace(packed, sites=packed.sites[::-1])):
            with self.assertRaises(ValueError):
                i1.unpack_trace(corrupted)
        self.assertEqual(tuple(i1.project_events(decoded.events)), tuple(i1.project_events(result.events)))
        alpha = Fraction(1, 2)
        invsqrt = tuple(k ** -0.5 for k in range(1, 5))
        cold = 4 + 2 * (sum(invsqrt[:2]) + 1) + (sum(invsqrt[:3]) +
                                                    sum(invsqrt) + sum(invsqrt[:2])) / 8
        for exercise in (result, decoded):
            self.assertAlmostEqual(float(i1.cognitive_load(exercise, alpha=alpha)), cold)
            local = 2 + (1 + sum(invsqrt[:2])) / 8
            self.assertAlmostEqual(float(i1.cognitive_load(exercise, alpha=alpha, owner=2)), local)
            grant = i1.preparation(exercise, owner=2)["prepared"]
            self.assertAlmostEqual(float(i1.cognitive_load(
                exercise, alpha=alpha, auto_cap={("def", 3): 1}, prepared=grant)),
                cold - float(1 - RHO) * local)
            seek_site = next(event.site for event in exercise.events if event.kind == "SEEK_L")
            # Each invocation owns both the sleeping and enabled Seek dequeues.
            self.assertAlmostEqual(float(i1.cognitive_load(exercise, alpha=alpha, auto_cap=2,
                                                          familiar_sites=((seek_site, 0),))),
                                   cold - float(1 - RHO) * (
                                       2 * sum(invsqrt[:2]) + 2 +
                                       (sum(invsqrt) + sum(invsqrt[:2])) / 8) / 2)
        exact = i1.cognitive_load(result, alpha=alpha, owner=2)
        self.assertEqual(exact, i1.RankedLoad(alpha, ((1, Fraction(9, 4)), (2, RHO))))
        with localcontext() as context:
            context.traps[Inexact] = True
            self.assertTrue(Fraction(23, 10) < exact < Fraction(12, 5))
            self.assertAlmostEqual(float(exact), local)

    def test_preparation_distinguishes_visible_arms_and_descendant_modes(self):
        table = i1.Table((ENUM, i1.BOOL), ((2, 0), (3, 1)))
        gate = i1.Def((ENUM, i1.BOOL), (
            _arm(i1, i1.GuardKind.ATOM, 0, 2, _box("TABLE", 0, 1)),
            i1.Clause(i1.Guard(i1.GuardKind.ELSE), (_box("TABLE", 0, 1),)),
        ))
        program = _program((ENUM, i1.BOOL), _box("CALL", 0, 1, aux=1),
                           tables=(table,), dependencies=(gate,))
        source, target = (self._run(program, (value,)) for value in (2, 3))
        for owner in (None, 1):
            evidence = i1.preparation(source, owner=owner)
            self.assertEqual(i1.cognitive_load(target, owner=owner, auto_cap=1, **evidence),
                             Fraction(57, 16) if owner is None else 2)
            self.assertEqual(i1.cognitive_load(source, owner=owner, auto_cap={("def", 1): 1},
                                               **evidence),
                             (4 if owner is None else 2) * RHO)
        with self.assertRaisesRegex(ValueError, "structural descriptions"):
            i1.cognitive_load(target, prepared=((0, 1),), auto_cap=1)

        # Same description, but the two scans support disjoint facts.
        straight = _program((ENUM, i1.BOOL), _box("TABLE", 0, 1), tables=(table,))
        before, after = (self._run(straight, (value,)) for value in (2, 3))
        grants = i1.preparation(before)
        self.assertEqual(grants["prepared"], i1.preparation(after)["prepared"])
        self.assertNotEqual(grants["familiar_facts"], i1.preparation(after)["familiar_facts"])
        self.assertEqual(i1.cognitive_load(after, auto_cap={("def", 1): 1}, **grants), 3 * RHO)

        ambiguous = i1.Table((ENUM, i1.BOOL), ((2, 0), (2, 1), (3, 1)))
        conditional_scan = _program(
            (ENUM, i1.BOOL), _box("TABLE", 0, 2), _box("TABLE", 2, 1, aux=1),
            tables=(ambiguous, i1.Table((i1.BOOL, i1.BOOL), ((1, 1),))),
        )
        before, after = (self._run(conditional_scan, (value,)) for value in (2, 3))
        old = next(iter(i1.preparation(before)["prepared"]))
        new = next(iter(i1.preparation(after)["prepared"]))
        self.assertEqual((old.mode, old.arm, old.profile), (new.mode, new.arm, new.profile))
        self.assertNotEqual(old.table_modes, new.table_modes)
        self.assertEqual(i1.cognitive_load(after, auto_cap=1, prepared=(old,)), 5)
        self.assertEqual(i1.cognitive_load(after, auto_cap=1, prepared=(new,)), 5 * RHO)

    def test_site_familiarity_discounts_attached_comparisons(self):
        program = _program((WORD, WORD, WORD), _box("EQUAL", 0, 1), _box("EQUAL", 0, 2))
        result = self._run(program, ((3, 4), (3, 4)))
        event = result.events[1]
        self.assertEqual((event.mask, event.compare_pairs), (3, 2))
        self.assertEqual(i1.cognitive_load(result), Fraction(13, 4))
        self.assertEqual(i1.cognitive_load(result, auto_cap=1,
                                           familiar_sites=((event.site, 0),)),
                         Fraction(13, 4) - Fraction(7, 16) * Fraction(5, 4))

    def test_owner_depth_includes_delegated_recursion(self):
        walk = i1.Def((WORD, i1.BOOL), (
            _arm(i1, i1.GuardKind.EMPTY, 0, 0, _box("LITERAL", 1)),
            _arm(i1, i1.GuardKind.NONEMPTY, 0, 0, _box("END_L", 0, 2, 3, aux=WORD),
                 _box("CALL", 3, 1, aux=1)),
        ))
        program = _program((WORD, i1.BOOL), _box("CALL", 0, 1, aux=1), dependencies=(walk,))
        one, two = (self._run(program, (word,)) for word in ((4,), (4, 5)))
        first, second = i1.preparation(one), i1.preparation(two)
        self.assertEqual(next(iter(first["prepared"])).depth, 1)
        self.assertEqual(next(iter(second["prepared"])).depth, 2)
        self.assertEqual(next(iter(i1.preparation(two, owner=3)["prepared"])).depth, 0)
        # The matching tail and terminal literal compete for a single slot.
        self.assertEqual(i1.cognitive_load(two), Fraction(21, 4))
        self.assertEqual(i1.cognitive_load(two, auto_cap=1, **first),
                         Fraction(21, 4) - Fraction(7, 16) * Fraction(9, 8))
        self.assertEqual(i1.cognitive_load(two, auto_cap=2, **first),
                         Fraction(21, 4) - Fraction(7, 16) * Fraction(17, 8))

    def test_independent_omission_margins_from_opposite_mask_facts(self):
        table = i1.Table((ENUM, i1.BOOL), ((2, 0), (3, 1)))
        reverse = tuple(_arm(i1, i1.GuardKind.ATOM, 0, bit,
                             _box("LITERAL", 2, aux=bit), _box("TABLE", 3, 2),
                             _box("TABLE", 4, 2, aux=1)) for bit in (0, 1))
        forward = i1.Clause(i1.Guard(i1.GuardKind.ELSE),
                            (_box("TABLE", 0, 3), _box("TABLE", 1, 2, aux=1)))
        program = i1.Library(WORD_SORTS, (table, table),
                             (i1.Def((ENUM, ENUM, i1.BOOL), (*reverse, forward)),), 0)
        targets = tuple(self._run(program, inputs) for inputs in ((2, 3), (3, 2)))
        self.assertEqual([run.output for run in targets], [(1,), (0,)])
        lessons = tuple(self._run(program, (bit, 0)) for bit in (0, 1, 0))
        self.assertEqual([run.output for run in lessons], [(0,), (1,), (0,)])
        for bit, run in zip((0, 1, 0), lessons):
            self.assertEqual([(e.table_index, e.mask, e.matched) for e in run.events[2:]],
                             [(0, 2, (bit,)), (1, 2, (bit,))])

        same_row = self._run(program, (2, 2))
        lesson = i1.preparation(lessons[0], scan=2)
        self.assertEqual(i1.cognitive_load(same_row, scan=1, auto_cap=1, **lesson), 1 + RHO)
        self.assertEqual(i1.cognitive_load(same_row, scan=2, auto_cap=1, **lesson), 2)
        key = same_row.events[2].table_key
        self.assertEqual(i1.cognitive_load(same_row, scan=2, auto_cap={("table", key, 1): 1},
                                           familiar_facts=((key, 0),),
                                           prepared_tables=((key, 1),)), 2)

        sources = tuple({fact for index in (2, 3)
                         for fact in i1.preparation(run, scan=index)["familiar_facts"]}
                        for run in lessons)
        for omitted, expected in ((None, Fraction(13, 4)), (0, Fraction(13, 4)),
                                  (1, Fraction(33, 8)), (2, Fraction(13, 4))):
            facts = frozenset().union(*(source for index, source in enumerate(sources)
                                        if index != omitted))
            loads = []
            for entries in ((2, 3), (3, 2)):
                replay = self._run(program, entries)
                certificate = i1.certify_pricing(replay, auto_cap={("table", 1): 1},
                                                 familiar_facts=facts)
                i1.verify_pricing(certificate, self._run(program, entries))
                # Entry and both requests cost one, regardless of how facts were taught.
                direct = 3 + sum(RHO if ((replay.context, event.table_index), row) in facts else 1
                                 for event in replay.events[1:] for row in event.matched)
                self.assertEqual(certificate.load, direct)
                loads.append(certificate.load)
            self.assertEqual(max(loads), expected)

    def test_derived_fact_exposure_cannot_lower_only_one_tied_maximum(self):
        table = i1.Table((ENUM, i1.BOOL), ((2, 0), (3, 1)))
        program = _program((ENUM, i1.BOOL), _box("TABLE", 0, 1), tables=(table,))
        source = self._run(program, (2,))
        facts = i1.preparation(source, scan=1)["familiar_facts"]
        loads = [i1.cognitive_load(self._run(program, (atom,)), auto_cap=1, familiar_facts=facts)
                 for atom in (2, 3)]
        self.assertEqual(loads, [2 + RHO, 3])
        self.assertEqual(max(loads), 3)
        different = replace(program, tables=(replace(table, rows=((3, 1),)),))
        self.assertEqual(i1.cognitive_load(self._run(different, (3,)), auto_cap=1,
                                           **i1.preparation(source, scan=1)), 3)

    def test_maximum_saving_and_first_use_are_distinct(self):
        callee = _rule(i1, (WORD, ENUM, i1.BOOL), _box("START_L", 0, 3, aux=FOCUS),
                       _box("SEEK_L", 3, 1, 4, 2, aux=FOCUS))
        program = _program((WORD, WORD, ENUM, i1.BOOL),
                           _box("CALL", 0, 2, 4, aux=1), _box("CALL", 1, 2, 3, aux=1),
                           dependencies=(callee,))
        result = self._run(program, ((7,), (1, 2, 3, 7), 7))
        cold = i1.cognitive_load(result)
        prepared = dict(prepared=i1.preparation(result, owner=1)["prepared"], auto_cap=1)
        first_use = dict(prepared=((1, 3),), auto_cap=1)
        self.assertEqual(i1.cognitive_load(result, **prepared), cold - (1 - RHO) * Fraction(13, 8))
        self.assertEqual(i1.cognitive_load(result, **first_use, policy="first_use"),
                         cold - (1 - RHO) * Fraction(10, 8))
        root = i1.preparation(result)["prepared"]
        self.assertEqual(i1.cognitive_load(result, prepared=root | prepared["prepared"],
                                           auto_cap=1), RHO * cold)
        huge = i1.resolve_prices((result,), (
            ("ENTRY", 10**400), ("CALL", 10**400), ("SEEK", 10**400),
            ("START", RHO), ("SCAN_POSITION", RHO)))
        score = i1.cognitive_load(result, w_j=huge, alpha=Fraction(1, 2))
        self.assertTrue(4 * 10**400 < score < 5 * 10**400)
        for policy, grants in (("maximum", prepared), ("first_use", first_use)):
            certificate = i1.certify_pricing(result, alpha=Fraction(1, 2), policy=policy, **grants)
            replayed = self._run(program, ((7,), (1, 2, 3, 7), 7))
            i1.verify_pricing(certificate, replayed)
            with self.assertRaises(ValueError):
                i1.verify_pricing(replace(certificate, load=0), replayed)

    def test_packed_counts_and_replay_validation(self):
        seek = _program((WORD, ENUM, i1.BOOL), _box("START_L", 0, 3, aux=FOCUS),
                        _box("SEEK_L", 3, 1, 4, 2, aux=FOCUS))
        result = self._run(seek, ((1,) * 128 + (7,), 7))
        packet = i1.pack_trace(result)
        self.assertTrue(packet.dequeues.endswith(b"\x81\x01\0"))
        self.assertEqual(i1.unpack_trace(packet), result)
        for payload in (packet.dequeues[:-1], b"\x80\0" + packet.dequeues[1:],
                        packet.dequeues[:-3] + b"\0\0",
                        packet.dequeues[:-3] + b"\xff\xff\xff\xff\x07\0"):
            with self.assertRaises(ValueError):
                i1.unpack_trace(replace(packet, dequeues=payload))
        for invalid in (
            replace(packet, header=packet.header[:-2] + bytes((2, 3))),
            replace(packet, header=packet.header[:-1] + bytes((8,))),
            replace(packet, dequeues=packet.dequeues[:2] + bytes((8,)) + packet.dequeues[3:]),
        ):
            with self.assertRaises(ValueError):
                i1.unpack_trace(invalid)
        altered = replace(packet, dequeues=packet.dequeues[:-3] + b"\x82\x01\0")
        with self.assertRaises(ValueError):
            i1.verify_replay(altered, result)
        table = _program((ENUM, i1.BOOL), _box("TABLE", 0, 1),
                         tables=(i1.Table((ENUM, i1.BOOL), ((3, 1),)),))
        bitmap = i1.pack_trace(self._run(table, (3,)))
        self.assertTrue(bitmap.dequeues.endswith(b"\x01\0\0"))
        with self.assertRaises(ValueError):
            i1.unpack_trace(replace(bitmap, dequeues=bitmap.dequeues[:-3] + b"\x81\0\0"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
