"""Abstract, domain-independent checks of the H1 image and paid machine."""

from collections import Counter
from dataclasses import asdict, replace
from itertools import product
from math import isclose
import json
import unittest

from mastery_dag.h1 import (
    BOOL, LABEL, REF, Box, Clause, Def, EnumDecl, Guard, GuardKind, Library, Op,
    Profile, Prompt, PublicSignature, RawRecord, Table, Term, TreeDecl, Variant,
    canonical_key, canonical_skill, cognitive_load, decode, encode, run, validate,
)


TOKEN = 3
TREE = 3
DEFAULT = PublicSignature()
LATIN = (
    (0, 0, 0), (0, 1, 2), (0, 2, 1),
    (1, 0, 2), (1, 1, 1), (1, 2, 0),
    (2, 0, 1), (2, 1, 0), (2, 2, 2),
)


def box(op, *wires, aux=0):
    return Box(op, wires, aux)


def literal(wire, atom):
    return box(Op.LITERAL, wire, aux=atom)


def rule(sorts, *boxes):
    return Def(sorts, (Clause(boxes=boxes),))


def arm(atom, *boxes, wire=0):
    return Clause(Guard(GuardKind.ATOM, (wire,), atom), boxes)


def tag_arm(tag, answer):
    return Clause(Guard(GuardKind.TAG, (0,), tag), (literal(1, answer),))


def library(entry, *dependencies, sorts=(), tables=()):
    return Library(sorts, tables, (entry, *dependencies), 0)


def prompt(sorts=(), entries=(), *, records=(), labels=(0,), slots=(), absence=0):
    signature = PublicSignature(sorts, labels, slots, absence)
    return Prompt(signature, records, entries)


def split_program(witness, *dependencies, prebound=None, sorts=(), context=()):
    result = len(context)
    boxes = () if prebound is None else (literal(result, prebound),)
    return library(rule((*context, BOOL), *boxes,
                        box(Op.SPLIT, *range(len(context) + 1), aux=1)),
                   witness, *dependencies, sorts=sorts)


def chain_program():
    # The same chain drives all masks. Its second table use connects the
    # intermediate token to a fixed token using the very same relation.
    chain = rule((TOKEN, TOKEN, TOKEN), box(Op.TABLE, 0, 1, 3),
                 box(Op.TABLE, 3, 4, 2), literal(4, 1))
    wrappers = tuple(rule((TOKEN, TOKEN, TOKEN), box(Op.CALL, *ports, aux=3))
                     for ports in ((0, 1, 2), (0, 2, 1), (2, 0, 1)))
    return Library((EnumDecl(3),), (Table((TOKEN,) * 3, LATIN),), (*wrappers, chain), 0)


def tree_program(depth):
    # Both calls construct their own nodes. The answer is unrelated to the
    # two trees, so no tree survives retirement of the equality.
    decl = TreeDecl((Variant(), Variant((TREE,))))
    entry = rule((BOOL,), box(Op.CALL, 1, aux=1), box(Op.CALL, 2, aux=1),
                 box(Op.EQUAL, 1, 2), literal(0, 1))
    builders = tuple(rule((TREE,), box(Op.CONSTRUCTOR, 0, 1, aux=1),
                          box(Op.CALL, 1, aux=i + 2)) for i in range(depth))
    return library(entry, *builders, rule((TREE,), box(Op.CONSTRUCTOR, 0)), sorts=(decl,))


def recursive_image():
    # The two recursive definitions are reachable through forward and back
    # edges. Their second arms reach separate tables and a private tree.
    a = Def((BOOL, BOOL), (
        arm(0, box(Op.CALL, 0, 1, aux=2)),
        arm(1, box(Op.TABLE, 0, 1), box(Op.CONSTRUCTOR, 2, 3), literal(3, 1)),
    ))
    b = Def((BOOL, BOOL), (
        arm(0, box(Op.CALL, 0, 1, aux=1)),
        arm(1, box(Op.TABLE, 0, 1, aux=1)),
    ))
    return library(rule((BOOL, BOOL), box(Op.CALL, 0, 1, aux=1)), a, b,
                   sorts=(EnumDecl(3), TreeDecl((Variant((3,)),)), EnumDecl(7)),
                   tables=(Table((BOOL, BOOL), ((1, 1), (0, 0))),
                           Table((BOOL, BOOL), ((1, 0),))))


class Images(unittest.TestCase):
    def test_exact_layout_and_padding(self):
        program = library(rule((BOOL,), literal(0, 1)))
        expected = bytes((0, 0, 1, 0, 6, 0, 1, BOOL, 1,
                          0, 0, 0, 0, 1, 1, 1, 0))
        self.assertEqual(encode(program), expected)
        self.assertEqual(decode(expected, DEFAULT), program)
        for index, value in ((4, 7), (5, 1), (10, 1), (16, 32), (16, 1), (14, 255)):
            with self.subTest(index=index, byte=value), self.assertRaises(ValueError):
                decode(expected[:index] + bytes((value,)) + expected[index + 1:], DEFAULT)
        for malformed in (expected[:-1], expected + b"\x00", expected + bytes(4096)):
            with self.assertRaises(ValueError):
                decode(malformed, DEFAULT)
        with self.assertRaisesRegex(ValueError, "exceeds L"):
            decode(expected, DEFAULT, L=len(expected) * 8 - 1)
        self.assertEqual(decode(expected, DEFAULT, L=len(expected) * 8), program)

    def test_multisort_tables_recursive_calls_and_split_round_trip(self):
        recursive = recursive_image()
        merged = replace(recursive,
                         definitions=(*recursive.definitions,
                                      rule((BOOL,), box(Op.SPLIT, 0, aux=4)),
                                      rule((3,), literal(0, 2))), entry=3)
        for program, signature in (
            (merged, DEFAULT),
            (recursive, PublicSignature((BOOL,))),
            (chain_program(), PublicSignature((TOKEN, TOKEN))),
        ):
            with self.subTest(entry=program.entry, sorts=len(program.sorts)):
                image = encode(program, signature)
                decoded = decode(image, signature)
                self.assertEqual(decoded, program)
                self.assertEqual(encode(decoded, signature), image)

    def test_every_truncation_and_single_bit_image_mutation(self):
        signature = PublicSignature((BOOL,))
        image = encode(recursive_image(), signature)
        for cut in range(len(image)):
            with self.subTest(truncation=cut), self.assertRaises(ValueError):
                decode(image[:cut], signature)
        accepted = rejected = 0
        for offset, bit in product(range(len(image)), range(8)):
            modified = image[:offset] + bytes((image[offset] ^ (1 << bit),)) + image[offset + 1:]
            try:
                parsed = decode(modified, signature)
            except ValueError:
                rejected += 1
            else:
                with self.subTest(offset=offset, bit=bit):
                    self.assertEqual(encode(parsed, signature), modified)
                accepted += 1
        self.assertGreater(accepted, 0)
        self.assertGreater(rejected, accepted)

    def test_bad_declarations_and_calls(self):
        colors = EnumDecl(3)
        good = rule((BOOL,), literal(0, 1))
        looping_split = library(rule((BOOL,), box(Op.SPLIT, 0)))
        cycle = library(rule((BOOL,), box(Op.CALL, 0, aux=1)),
                        rule((BOOL,), box(Op.CALL, 0)))
        too_deep = library(*(rule((BOOL,), box(Op.SPLIT, 0, aux=i))
                             for i in (1, 2, 3)), good)
        guarded_split_cycle = library(
            good,
            Def((BOOL,), (arm(0, box(Op.SPLIT, 0, aux=2)), arm(1))),
            Def((BOOL,), (arm(0, box(Op.CALL, 0, aux=1)), arm(1))),
        )
        invalid = (
            library(rule((BOOL,), literal(1, 0), box(Op.EQUAL, 1, 2))),
            library(rule((BOOL,), box(Op.EQUAL, 0, 1), box(Op.EQUAL, 1, 2),
                         box(Op.LABEL, 2, 3))),
            library(good, tables=(Table((BOOL,), ((0,), (0,))),)),
            library(good, tables=(Table((3,) * 5, tuple(product(range(3), repeat=5))[:201]),),
                    sorts=(colors,)),
            looping_split, cycle, too_deep, guarded_split_cycle,
            library(good, Def((3,), (arm(0), arm(1))), sorts=(colors,)),
            library(good, Def((3, 3), (arm(0), arm(1, wire=1),
                                      Clause(Guard(GuardKind.ELSE)))), sorts=(colors,)),
            library(good, Def((BOOL,), (arm(0), arm(1), Clause(Guard(GuardKind.ELSE))))),
            library(good, Def((BOOL,), (arm(0), arm(0), arm(1)))),
            library(good, sorts=(TreeDecl((Variant((3,)),)),)),
            library(good, sorts=(EnumDecl(0),)),
            library(good, sorts=(EnumDecl(11),)),
            library(good, sorts=(EnumDecl(1),) * 253),
            library(good, sorts=(TreeDecl((Variant(),) * 255), TreeDecl((Variant(),)))),
            library(good, sorts=(TreeDecl((Variant((BOOL,) * 8),)),)),
            library(good, rule((BOOL,) * 9)),
            library(good, rule((), *(box(Op.LABEL, 2 * i, 2 * i + 1) for i in range(17)))),
            library(good, rule((BOOL,), *(box(Op.LABEL, 2 * i + 1, 2 * i + 2)
                                           for i in range(16)))),
            library(good, Def((3,), tuple(arm(i) for i in range(11))), sorts=(colors,)),
            library(good, rule((REF,), box(Op.LINK, 0, 0, aux=0))),
            library(good, rule((LABEL,), literal(0, 1))),
            library(good, rule((BOOL,), box(Op.SPLIT, 0, aux=2)), rule((REF,))),
        )
        for index, program in enumerate(invalid):
            with self.subTest(index=index), self.assertRaises(ValueError):
                validate(program, DEFAULT)

    def test_image_limit_checks_bytes_even_for_unused_data(self):
        rows = tuple(product(range(3), repeat=5))[:200]
        table = Table((3,) * 5, rows)
        small = library(rule((BOOL,), literal(0, 1)), sorts=(EnumDecl(3),), tables=(table,) * 7)
        large = replace(small, tables=(table,) * 9)
        raw = encode(small)
        self.assertLessEqual(len(raw) * 8, Profile().L)
        # Four-byte header, two-byte enum declaration and eight directory
        # entries precede seven 507-byte records with 200 five-column rows.
        definition_start = 4 + 2 + 8 * 2 + 7 * (7 + 500)
        self.assertEqual(raw[20:22], definition_start.to_bytes(2, "little"))
        self.assertEqual(decode(raw, DEFAULT), small)
        with self.assertRaisesRegex(ValueError, "exceeds L"):
            encode(large)
        with self.assertRaisesRegex(ValueError, "exceeds L"):
            run(large, prompt())
        larger_limit = Profile(L=32768 * 2)
        self.assertEqual(run(large, prompt(), profile=larger_limit).output, (1,))
        self.assertEqual(decode(encode(large, L=larger_limit.L), DEFAULT, L=larger_limit.L), large)

    def test_corrupt_table_and_guard_payloads(self):
        table = Table((BOOL,), ((0,), (1,)))
        program = library(rule((BOOL,), box(Op.TABLE, 0)), tables=(table,))
        image = bytearray(encode(program))
        offset = int.from_bytes(image[4:6], "little")
        self.assertEqual(image[offset:offset + 4], bytes((1, BOOL, 2, 0x10)))
        for byte in (0x00, 0x20, 0xF0):
            corrupt = image.copy()
            corrupt[offset + 3] = byte
            with self.subTest(byte=byte), self.assertRaises(ValueError):
                decode(bytes(corrupt), DEFAULT)
        guarded = library(Def((BOOL, BOOL), (arm(0, literal(1, 0)), arm(1, literal(1, 1)))))
        raw = bytearray(encode(guarded))
        start = int.from_bytes(raw[4:6], "little")
        raw[start + 4 + 8 + 3] = 0  # second arm repeats the first atom
        with self.assertRaisesRegex(ValueError, "duplicate guard"):
            decode(bytes(raw), PublicSignature((BOOL,)))

    def test_decode_rejects_out_of_order_wires_and_unused_guard_bytes(self):
        program = library(rule((BOOL,), box(Op.EQUAL, 1, 0), literal(1, 1)))
        raw = bytearray(encode(program))
        start = int.from_bytes(raw[4:6], "little")
        self.assertEqual(decode(bytes(raw), DEFAULT), program)
        # The first local is wire 1 in the low five bits of the first box's ports.
        wires = raw.copy()
        wires[start + 10] = (wires[start + 10] & 0xE0) | 2
        with self.assertRaisesRegex(ValueError, "local wires out of first-use order"):
            decode(bytes(wires), DEFAULT)
        for field, message in ((4, "unused guard operand"), (5, "unused guard operand"),
                               (6, "unused guard auxiliary")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                corrupt = raw.copy()
                corrupt[start + field] = 1
                decode(bytes(corrupt), DEFAULT)

    def test_definition_head_cannot_cross_its_record_boundary(self):
        raw = bytearray(encode(library(rule((BOOL,), literal(0, 1)), rule((BOOL,)))))
        start = int.from_bytes(raw[4:6], "little")
        raw[6:8] = (start + 2).to_bytes(2, "little")
        with self.assertRaisesRegex(ValueError, "invalid definition head"):
            decode(bytes(raw), DEFAULT)

    def test_public_answer_sort_must_match(self):
        program = library(rule((BOOL,), literal(0, 1)))
        matching = PublicSignature(answer=BOOL)
        mismatched = replace(matching, answer=REF)
        raw = encode(program, matching)
        self.assertEqual(decode(raw, matching), program)
        with self.assertRaisesRegex(ValueError, "wrong entry signature"):
            validate(program, mismatched)
        with self.assertRaisesRegex(ValueError, "wrong entry signature"):
            decode(raw, mismatched)

    def test_label_codes_and_guard_payload(self):
        labels = tuple(range(20))
        test = Def((LABEL, BOOL), (
            arm(9, literal(1, 1)), Clause(Guard(GuardKind.ELSE), (literal(1, 0),)),
        ))
        program = library(test)
        for code, expected in ((9, 1), (19, 0)):
            p = prompt((LABEL,), (code,), labels=labels)
            image = encode(program, p.signature)
            self.assertEqual(run(decode(image, p.signature), p).output, (expected,))

        through_label = library(rule((REF, BOOL), box(Op.LABEL, 0, 2),
                                     box(Op.CALL, 2, 1, aux=1)), test)
        for code, expected in ((9, 1), (256, 0)):
            p = prompt((REF,), (0,), labels=(0, 9, 256), records=(RawRecord(code),))
            image = encode(through_label, p.signature)
            result = run(decode(image, p.signature), p)
            self.assertEqual((result.status, result.output), ("success", (expected,)))

    def test_tag_partitions_round_trip_and_dispatch(self):
        sorts = (TreeDecl((Variant(), Variant((BOOL,)))), TreeDecl((Variant(),)))
        signature = PublicSignature((TREE,), answer=BOOL)
        first, second = tag_arm(0, 0), tag_arm(1, 1)
        fallback = Clause(Guard(GuardKind.ELSE), (literal(1, 1),))
        for clauses in ((first, fallback), (first, second)):
            program = library(Def((TREE, BOOL), clauses), sorts=sorts)
            validate(program, signature)
            raw = encode(program, signature)
            decoded = decode(raw, signature)
            self.assertEqual(decoded, program)
            self.assertEqual(encode(decoded, signature), raw)
            for tree, expected in ((Term(0), 0), (Term(1, (0,)), 1)):
                result = run(decoded, Prompt(signature, (), (tree,)))
                self.assertEqual((result.status, result.output), ("success", (expected,)))

        for clauses in ((first,), (first, second, fallback), (tag_arm(2, 0), fallback)):
            with self.subTest(clauses=clauses), self.assertRaisesRegex(ValueError, "partition"):
                validate(library(Def((TREE, BOOL), clauses), sorts=sorts), signature)


class Propagation(unittest.TestCase):
    def test_chain_in_all_three_masks(self):
        program = chain_program()
        edges = {(a, b): c for a, b, c in LATIN}
        outcomes = [(a, b, edges[edges[a, b], 1]) for a, b in product(range(3), repeat=2)]
        for mode, ports in enumerate(((0, 1, 2), (0, 2, 1), (1, 2, 0))):
            in_left, in_right, out = ports
            for values in outcomes:
                p = prompt((TOKEN, TOKEN), (values[in_left], values[in_right]))
                result = run(replace(program, entry=mode), p, trace_events=True)
                with self.subTest(mode=mode, values=values):
                    self.assertEqual((result.status, result.output), ("success", (values[out],)))
                    self.assertTrue(any(event.kind == "row" for event in result.events))

    def test_equality_alias_waits_for_ground(self):
        sleeping = library(rule((BOOL,), box(Op.EQUAL, 0, 0)))
        grounded = library(rule((BOOL,), box(Op.EQUAL, 0, 0), literal(0, 1)))
        waiting = run(sleeping, prompt(), trace_events=True)
        ready = run(grounded, prompt(), trace_events=True)
        self.assertEqual((waiting.status, waiting.output), ("stuck", None))
        self.assertEqual((ready.status, ready.output), ("success", (1,)))
        self.assertEqual([event.mask for event in ready.events if event.site == (0, 0, 0)],
                         [0, 3])

    def test_same_root_and_field_conflict_on_a_finite_tree(self):
        decl = TreeDecl((Variant(), Variant((TREE,))))
        program = library(rule((TREE, BOOL), box(Op.CONSTRUCTOR, 0, 0, aux=1),
                               literal(1, 1)), sorts=(decl,))
        result = run(program, prompt((TREE,), (Term(1, (Term(0),)),)), trace_events=True)
        self.assertEqual((result.status, result.output), ("inconsistent", None))
        self.assertEqual([event.site for event in result.events], [(-1, -1, -1), (0, 0, 0)])

    def test_constructor_wrong_tag_clashes(self):
        decl = TreeDecl((Variant(), Variant()))
        program = library(rule((TREE, BOOL), box(Op.CONSTRUCTOR, 0), literal(1, 1)),
                          sorts=(decl,))
        for tag, status, output in ((0, "success", (1,)), (1, "inconsistent", None)):
            result = run(program, prompt((TREE,), (Term(tag),)), trace_events=True)
            self.assertEqual((result.status, result.output), (status, output))
            self.assertEqual([event.site[2] for event in result.events],
                             [-1, 0, 1] if tag == 0 else [-1, 0])

    def test_constructor_repeated_destination_joins_sequentially(self):
        pair = TreeDecl((Variant((BOOL, BOOL)),))
        program = library(rule((TREE, BOOL), box(Op.CONSTRUCTOR, 0, 2, 2),
                               box(Op.EQUAL, 2, 1)), sorts=(pair,))
        for fields, status, output in (((0, 0), "success", (0,)),
                                       ((1, 1), "success", (1,)),
                                       ((0, 1), "inconsistent", None),
                                       ((1, 0), "inconsistent", None)):
            with self.subTest(fields=fields):
                result = run(program, prompt((TREE,), (Term(0, fields),)), trace_events=True)
                self.assertEqual((result.status, result.output), (status, output))
                self.assertEqual([(e.site[2], e.mask) for e in result.events],
                                 [(-1, 1), (0, 1), (1, 1)] if status == "success"
                                 else [(-1, 1), (0, 1)])

    def test_tag_waits_until_tree_is_ground(self):
        case = Def((TREE, BOOL), (
            tag_arm(0, 0), Clause(Guard(GuardKind.ELSE), (literal(1, 1),)),
        ))
        call = box(Op.CALL, 1, 0, aux=1)
        sorts = (TreeDecl((Variant(), Variant())),)
        sleeping = library(rule((BOOL,), call), case, sorts=sorts)
        result = run(sleeping, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output), ("stuck", None))
        self.assertEqual([e.mask for e in result.events if e.site == (0, 0, 0)], [0])
        self.assertEqual(len(result.invocations), 1)
        for tag in (0, 1):
            program = library(rule((BOOL,), call, box(Op.CONSTRUCTOR, 1, aux=tag)),
                              case, sorts=sorts)
            result = run(program, prompt(), trace_events=True)
            self.assertEqual((result.status, result.output), ("success", (tag,)))
            self.assertEqual([e.mask for e in result.events if e.site == (0, 0, 0)], [0, 1])
            self.assertEqual([e.site[1] for e in result.events if e.site[0] == 1], [tag])

    def test_guards_wait_for_every_operand_including_singleton_and_else(self):
        singleton = Def((3, BOOL), (arm(0, literal(1, 1)),))
        guarded = Def((3, BOOL), (arm(0, literal(1, 0)),
                                 Clause(Guard(GuardKind.ELSE), (literal(1, 1),))))
        for case, cardinality, value, answer in ((singleton, 1, 0, 1), (guarded, 3, 2, 1)):
            call = box(Op.CALL, 1, 0, aux=1)
            program = library(rule((BOOL,), call), case, sorts=(EnumDecl(cardinality),))
            result = run(program, prompt(), trace_events=True)
            self.assertEqual((result.status, result.output), ("stuck", None))
            self.assertEqual(len(result.events), 2)
            producer = rule((BOOL,), call, literal(1, value))
            ground = run(replace(program, definitions=(producer, case)), prompt(), trace_events=True)
            self.assertEqual(ground.output, (answer,))
            self.assertEqual([event.mask for event in ground.events if event.site == (0, 0, 0)],
                             [0, 1])

        pair = Def((REF, REF, BOOL), (
            Clause(Guard(GuardKind.SAME, (0, 1)), (literal(2, 1),)),
            Clause(Guard(GuardKind.DIFFERENT, (0, 1)), (literal(2, 0),)),
        ))
        program = library(pair)
        for entries, expected in (((None, None), 1), ((0, 0), 1), ((None, 0), 0)):
            p = prompt((REF, REF), entries, records=(RawRecord(0),))
            self.assertEqual(run(program, p).output, (expected,))

    def test_ref_guards_sleep_with_one_unknown_operand(self):
        for first, second in ((GuardKind.SAME, GuardKind.DIFFERENT),
                              (GuardKind.DIFFERENT, GuardKind.SAME)):
            case = Def((REF, REF, BOOL), tuple(
                Clause(Guard(kind, (0, 1)), (literal(2, int(kind == GuardKind.SAME)),))
                for kind in (first, second)
            ))
            for ports, initial_mask in (((0, 2, 1), 1), ((2, 0, 1), 2)):
                call = box(Op.CALL, *ports, aux=1)
                for link, expected in ((None, 0), (0, 1)):
                    p = prompt((REF,), (0,), records=(RawRecord(0, (link,)),), slots=("edge",))
                    waiting = run(library(rule((REF, BOOL), call), case), p, trace_events=True)
                    self.assertEqual((waiting.status, waiting.output), ("stuck", None))
                    self.assertEqual(len(waiting.invocations), 1)
                    self.assertEqual([e.mask for e in waiting.events if e.site == (0, 0, 0)],
                                     [initial_mask])
                    producer = rule((REF, BOOL), call, box(Op.LINK, 0, 2))
                    ready = run(library(producer, case), p, trace_events=True)
                    self.assertEqual((ready.status, ready.output), ("success", (expected,)))
                    self.assertEqual([e.mask for e in ready.events if e.site == (0, 0, 0)],
                                     [initial_mask, 3])

    def test_repeated_table_ports_filter_even_when_unknown(self):
        rows = ((0, 1, 0), (1, 0, 0), (2, 2, 1))
        program = library(rule((BOOL,), box(Op.TABLE, 1, 1, 0)), sorts=(EnumDecl(3),),
                          tables=(Table((3, 3, BOOL), rows),))
        result = run(program, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output), ("success", (1,)))
        self.assertEqual([event.mask for event in result.events if event.kind == "row"], [0] * 3)
        # All three alias pairs and all three row probes pay their full fee.
        self.assertEqual(result.ticks, 16 + 36 + 24 + 8 + 16 + 74 + 28 + 40
                         + 3 * 52 + 52 + 16 + 24)
        no_diagonal = replace(program, tables=(Table((3, 3, BOOL), rows[:2]),))
        result = run(no_diagonal, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output), ("inconsistent", None))
        self.assertEqual(len([event for event in result.events if event.kind == "row"]), 2)
        two_diagonals = replace(program, tables=(Table((3, 3, BOOL), ((0, 0, 1), rows[-1])),))
        result = run(two_diagonals, prompt(), trace_events=True)
        self.assertEqual(result.status, "stuck")
        self.assertEqual([event.mask for event in result.events if event.kind == "row"],
                         [0, 0, 4, 4])

    def test_absent_links_labels_and_identity(self):
        records = (RawRecord(4), RawRecord(4, (0,)))
        options = dict(records=records, labels=(4, 19), absence=19, slots=("edge",))
        link = library(rule((REF, REF), box(Op.LINK, 0, 1)))
        label = library(rule((REF, LABEL), box(Op.LABEL, 0, 1)))
        identity = library(rule((REF, REF, BOOL), box(Op.IDENTITY, 0, 1, 2)))
        for start, destination, code in ((None, None, 19), (0, None, 4), (1, 0, 4)):
            p = prompt((REF,), (start,), **options)
            self.assertEqual(run(link, p).output, (destination,))
            self.assertEqual(run(label, p).output, (code,))
        for left, right in product((None, 0, 1), repeat=2):
            p = prompt((REF, REF), (left, right), **options)
            self.assertEqual(run(identity, p).output, (int(left == right),))
        for malformed in (RawRecord(0), RawRecord(4, (99,))):
            with self.assertRaises(ValueError):
                run(link, prompt((REF,), (0,), **{**options, "records": (malformed,)}))

    def test_prebound_answer_conflict_is_permanent(self):
        program = library(rule((BOOL,), literal(0, 0), literal(0, 1), literal(0, 0)))
        result = run(program, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output), ("inconsistent", None))
        self.assertEqual([event.site for event in result.events],
                         [(-1, -1, -1), (0, 0, 0), (0, 0, 1)])

    def test_projection_stops_at_the_first_conflicting_port(self):
        pair = TreeDecl((Variant((BOOL, BOOL)),))
        program = library(rule((TREE, BOOL), literal(3, 0),
                               box(Op.CONSTRUCTOR, 0, 2, 3), box(Op.EQUAL, 2, 1)),
                          sorts=(pair,))
        p = prompt((TREE,), (Term(0, (1, 1)),))
        # The first projection grounds x; the second conflicts. The retained
        # equality adjacent to x must not receive a paid wake after the clash.
        expected = 32 + 20 + 54 + 32 + 8 + 32 + 36 + 74 + 54 + 40 + 24 + 12 + 28 + 40
        result = run(program, p, profile=replace(Profile(), T=expected), trace_events=True)
        self.assertEqual((result.status, result.output, result.ticks),
                         ("inconsistent", None, expected))
        self.assertEqual([event.site for event in result.events],
                         [(-1, -1, -1), (0, 0, 0), (0, 0, 1)])

    def test_root_tariff_and_live_paper(self):
        program = library(rule((BOOL,), literal(0, 1)))
        result = run(program, prompt())
        # Cell, initial call, dispatch and guard, literal install, call
        # retirement, literal dispatch and retirement, one emitted occurrence.
        expected = 16 + 36 + 24 + 8 + 36 + 28 + 24 + 28 + 24
        self.assertEqual(result.ticks, expected)
        self.assertEqual(result.live_paper, 36)
        self.assertEqual(result.peak_paper, 76)
        for resource, value in (("T", expected - 1), ("P", result.peak_paper - 1), ("A", 5)):
            limited = run(program, prompt(), profile=replace(Profile(), **{resource: value}))
            self.assertEqual((limited.status, limited.output, limited.exhausted),
                             ("exhausted", None, resource))

    def test_deep_equality_release_and_output_unfolding(self):
        depth = 120
        program = tree_program(depth)
        result = run(program, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output), ("success", (1,)))
        self.assertEqual(result.peak_attention, 6)
        self.assertEqual(result.live_paper, 36)
        self.assertEqual([e.mask for e in result.events if e.site == (0, 0, 2)], [0, 3])
        # Every nonleaf adds two calls, two sleeping and two enabled
        # constructors, and one compared pair. Its two outgoing fields are
        # visited again during release.
        expected_base = (
            3 * 16 + 36 + 24 + 8 + 2 * 36 + 54 + 36 + 28
            + 2 * (24 + 8 + 36 + 28 + 24 + 12 + 12 + 28 + 16 + 12)
            + 2 * 32 + 24 + 40 + 24 + 28 + 24
        )
        extra_per_level = (
            2 * (16 + 24 + 8 + 54 + 36 + 28 + 2 * 32 + 16 + 12 + 40 + 16 + 16 + 24)
            + 24
        )
        self.assertEqual(result.ticks, expected_base + depth * extra_per_level)
        # Peak retains both chains' cells and constructors. Installing the
        # second final call also holds two other calls, the equality, and
        # one block each for the firing operation and local substitution.
        expected_peak = 32 + 2 * (depth + 1) * 8 + 2 * depth * 28 + 3 * 20 + 28 + 8
        self.assertEqual(result.peak_paper, expected_peak)
        exact = run(program, prompt(), profile=replace(Profile(), P=expected_peak))
        tight = run(program, prompt(), profile=replace(Profile(), P=result.peak_paper - 1))
        self.assertEqual(exact.output, (1,))
        self.assertEqual((tight.status, tight.output, tight.exhausted), ("exhausted", None, "P"))

        pair = TreeDecl((Variant(), Variant((TREE, TREE))))
        shared = library(rule((TREE,), box(Op.CONSTRUCTOR, 1),
                              box(Op.CONSTRUCTOR, 0, 1, 1, aux=1)), sorts=(pair,))
        shared_result = run(shared, prompt())
        self.assertEqual(shared_result.output, (1, 0, 0))

        raw = Term(0)
        for _ in range(128):
            raw = Term(1, (raw, raw))
        identity = library(rule((TREE, TREE), box(Op.EQUAL, 0, 1)), sorts=(pair,))
        capped = run(identity, prompt((TREE,), (raw,)), profile=replace(Profile(), P=12))
        self.assertEqual((capped.status, capped.output, capped.exhausted, capped.ticks),
                         ("exhausted", None, "P", 0))

    def test_deep_inequality_releases_every_comparison_frame(self):
        depth = 100
        decl = TreeDecl((Variant(), Variant(), Variant((TREE,)), Variant((TREE,))))
        program = library(rule((TREE, TREE, BOOL), box(Op.EQUAL, 0, 1), literal(2, 1)),
                          sorts=(decl,))
        left, right = Term(0), Term(1)
        for _ in range(depth):
            left, right = Term(2, (left,)), Term(2, (right,))
        shallow = run(program, prompt((TREE, TREE), (left, Term(3, right.fields))))
        deep = run(program, prompt((TREE, TREE), (left, right)))
        for result in (shallow, deep):
            self.assertEqual((result.status, result.output), ("inconsistent", None))
        # Both runs retain the same input and box paper after the clash.
        self.assertEqual(deep.live_paper, shallow.live_paper)
        self.assertEqual(deep.ticks - shallow.ticks, depth * 24)


class Splits(unittest.TestCase):
    def test_success_clash_and_unresolved_polarities(self):
        first = split_program(rule((BOOL,)))
        second = split_program(rule((BOOL,), literal(0, 1)))
        refuted = split_program(rule((BOOL,), literal(0, 0), literal(0, 1)))
        tree = TreeDecl((Variant(), Variant((TREE,))))
        sleeping = box(Op.CONSTRUCTOR, 1, 1, aux=1)
        blocked = split_program(Def((BOOL,), (arm(0, sleeping), arm(1, literal(0, 0)))),
                                sorts=(tree,))
        stalled_then_succeeded = split_program(Def((BOOL,), (arm(0, sleeping), arm(1))),
                                               sorts=(tree,))
        adverse = split_program(rule((BOOL,)), prebound=0)
        for program, status, output, child_count in (
            (first, "success", (1,), 1), (second, "success", (1,), 2),
            (refuted, "success", (0,), 2), (blocked, "stuck", None, 2),
            (stalled_then_succeeded, "success", (1,), 2),
            (adverse, "inconsistent", None, 1),
        ):
            with self.subTest(expected=status, output=output, children=child_count):
                result = run(program, prompt(), trace_events=True)
                self.assertEqual((result.status, result.output), (status, output))
                self.assertEqual(sum(event.site[2] >= 16 for event in result.events), child_count)
                self.assertEqual(result.peak_attention, 7)
                if status == "success":
                    self.assertEqual(result.live_paper, 36)

    def test_nested_scopes_and_child_exhaustion(self):
        middle = rule((BOOL,), box(Op.SPLIT, 0, aux=2))
        nested = split_program(middle, rule((BOOL,)))
        result = run(nested, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output, result.peak_attention), ("success", (1,), 8))
        self.assertEqual(sum(event.site[2] >= 16 for event in result.events), 4)
        limited = run(nested, prompt(), profile=replace(Profile(), A=7))
        self.assertEqual((limited.status, limited.output, limited.exhausted), ("exhausted", None, "A"))
        immediate = split_program(rule((BOOL,)))
        for budget in (295, 330):
            result = run(immediate, prompt(), profile=replace(Profile(), T=budget),
                         trace_events=True)
            self.assertEqual((result.status, result.output, result.exhausted),
                             ("exhausted", None, "T"))
            self.assertTrue(any(event.site[2] >= 16 for event in result.events))

    def test_private_enum_split_releases_child_trees_before_certifying(self):
        depth = 48
        tree = TreeDecl((Variant((BOOL,)), Variant((TREE,))))
        project = box(Op.CONSTRUCTOR, 0, 2)
        root = rule((TREE, BOOL), box(Op.SPLIT, 0, 1, aux=1), project, literal(2, 1))
        witness = Def((TREE, 4), (
            arm(0, literal(1, 1), wire=1),
            arm(1, literal(1, 0), wire=1),
            arm(2, box(Op.CALL, 0, aux=2), wire=1),
        ))
        # The last arm wraps the shared context in a child-owned chain. Its
        # terminal wrong-tag projection leaves the chain for child disposal.
        builders = tuple(
            rule((TREE,), box(Op.CONSTRUCTOR, 1, 0, aux=1), box(Op.CALL, 1, aux=index + 1))
            for index in range(2, depth + 2)
        )
        clash = rule((TREE,), box(Op.CONSTRUCTOR, 0, 1))
        sorts = (tree, EnumDecl(3))
        program = library(root, witness, *builders, clash, sorts=sorts)
        p = prompt((TREE,), (Term(0, (1,)),))
        result = run(program, p, trace_events=True)
        baseline = run(library(rule((TREE, BOOL), project, literal(2, 1), literal(1, 0)),
                               sorts=sorts), p)
        self.assertEqual((baseline.status, baseline.output), ("success", (0,)))
        self.assertEqual((result.status, result.output), ("success", (0,)))
        self.assertEqual([(e.site[1], e.mask) for e in result.events if e.site[0] == 1],
                         [(0, 1), (1, 1), (2, 1)])
        self.assertEqual([inv.mask for inv in result.invocations if inv.definition == 1],
                         [3, 3, 3])
        self.assertEqual(sum(e.site[2] >= 16 for e in result.events), 3)
        self.assertEqual(result.live_paper, baseline.live_paper)

        # After releasing the chain, the machine reclaims the unused field
        # cell, returns from the split, projects the parent, checks its field
        # against the literal, and emits the certificate.
        after_release = 16 + (48 + 40) + (32 + 12 + 40) + (24 + 28 + 16) + 24
        release_start = result.ticks - after_release - depth * (24 + 16)
        paper_limit = result.peak_paper - 4
        tick_limit = release_start + (depth // 2) * 24
        for resource, cap, stopped_at in (
            ("P", paper_limit, release_start + (depth - 1) * 24),
            ("T", tick_limit, tick_limit),
        ):
            with self.subTest(resource=resource):
                limited = run(program, p, profile=replace(Profile(), **{resource: cap}),
                              trace_events=True)
                self.assertEqual((limited.status, limited.output, limited.exhausted),
                                 ("exhausted", None, resource))
                self.assertEqual(limited.ticks, stopped_at)
                self.assertEqual(limited.events, result.events[:-2])
                self.assertEqual(limited.events[-1].site, (depth + 2, 0, 0))

    def test_duplicate_context_ports_use_fresh_child_cells(self):
        witness = rule((BOOL, BOOL, BOOL), box(Op.EQUAL, 0, 1), box(Op.EQUAL, 1, 2))
        root = rule((BOOL, BOOL), box(Op.SPLIT, 0, 0, 1, aux=1))
        program = library(root, witness)
        for value in (0, 1):
            result = run(program, prompt((BOOL,), (value,)), trace_events=True)
            self.assertEqual(result.output, (1,))
            self.assertEqual([event.mask for event in result.events if event.site == (1, 0, 0)],
                             [3] * (value + 1))
            self.assertEqual(result.live_paper, 48)
            if value == 0:
                owner = 32 + 54 + 32 + 8 + 74 + 40 + 40
                setup = 56 + 3 * 16 + 74 + 40 + 8 + 2 * 54 + 52
                discharge = 2 * (32 + 40) + 3 * 16
                self.assertEqual(result.ticks, owner + setup + discharge + 56 + 52 + 24)

    def test_result_refinement_retries_an_unresolved_split(self):
        tree = TreeDecl((Variant(), Variant((TREE,))))
        child = rule((BOOL,), box(Op.CONSTRUCTOR, 1, 1, aux=1))
        program = split_program(child, sorts=(tree,))
        split, = program.definitions[0].clauses[0].boxes
        program = replace(program, definitions=(rule((BOOL,), split, literal(0, 1)), child))
        result = run(program, prompt(), trace_events=True)
        self.assertEqual((result.status, result.output), ("stuck", None))
        self.assertEqual([event.mask for event in result.events if event.site == (0, 0, 0)],
                         [0, 1])
        self.assertEqual(sum(event.site[2] >= 16 for event in result.events), 4)


class TraceAndIdentity(unittest.TestCase):
    def test_firewall_under_incompatible_offline_meanings(self):
        signature = PublicSignature((REF,), (2, 7), ("neighbor",), 2)
        raw = Prompt(signature, (RawRecord(7, (1,)), RawRecord(2)), (0,))
        witness = Def((LABEL, BOOL), (
            arm(2, literal(1, 1)), arm(7, literal(1, 0)),
        ))
        program = library(rule((REF, BOOL), box(Op.LINK, 0, 2), box(Op.LABEL, 2, 3),
                               box(Op.SPLIT, 3, 1, aux=1)), witness)
        interpretations = (
            (("mirror", "hollow"), lambda answer: answer == (1,)),
            (("hollow", "mirror"), lambda answer: answer == (0,)),
            (("closed", "closed"), lambda answer: False),
        )
        observations = []
        verdicts = []
        for meanings, judge in interpretations:
            # Prompt and Library have no field that can carry the offline model.
            model = {ref: meaning for ref, meaning in enumerate(meanings)}
            self.assertEqual(set(model), {0, 1})
            result = run(program, raw, trace_events=True)
            verdicts.append(judge(result.output))
            observations.append(json.dumps(asdict(result), sort_keys=True).encode())
        self.assertEqual(verdicts, [True, False, False])
        self.assertEqual(len(set(observations)), 1)
        plain = run(program, raw)
        traced = run(program, raw, trace_events=True)
        self.assertTrue(traced.traced)
        self.assertFalse(plain.traced)
        self.assertEqual(replace(traced, events=(), invocations=(), traced=False), plain)
        altered = replace(raw, records=(raw.records[0], RawRecord(7)))
        result = run(program, altered, trace_events=True)
        self.assertNotEqual(result.ticks, traced.ticks)
        self.assertNotEqual(result.events, traced.events)

    def test_dfs_alpha_equivalence_and_order_sensitivity(self):
        original = recursive_image()
        # New definition order B, entry, A. New private sort order tree,
        # token. Reverse table declarations and row order independently.
        a = Def((BOOL, BOOL), (
            arm(0, box(Op.CALL, 0, 1, aux=0)),
            arm(1, box(Op.TABLE, 0, 1, aux=1),
                box(Op.CONSTRUCTOR, 29, 17), literal(17, 1)),
        ))
        b = Def((BOOL, BOOL), (
            arm(0, box(Op.CALL, 0, 1, aux=2)), arm(1, box(Op.TABLE, 0, 1)),
        ))
        changed = Library(
            (TreeDecl((Variant((4,)),)), EnumDecl(3)),
            (original.tables[1], replace(original.tables[0], rows=original.tables[0].rows[::-1])),
            (b, rule((BOOL, BOOL), box(Op.CALL, 0, 1, aux=2)), a), 1,
        )
        sig = PublicSignature((BOOL,))
        validate(original, sig)
        validate(changed, sig)
        self.assertEqual(canonical_key(original), canonical_key(changed))
        self.assertEqual(canonical_skill(original, 1), canonical_skill(changed, 2))
        self.assertEqual(canonical_skill(original, 2), canonical_skill(changed, 0))
        self.assertNotEqual(canonical_skill(original, 1), canonical_skill(original, 2))
        modified = replace(a, clauses=(a.clauses[0], replace(a.clauses[1],
                           boxes=a.clauses[1].boxes[::-1])))
        self.assertNotEqual(canonical_key(original),
                            canonical_key(replace(changed, definitions=(*changed.definitions[:2], modified))))
        self.assertEqual(canonical_key(changed), canonical_key(decode(encode(changed), sig)))

    def test_canonical_key_remaps_tags_across_tree_sort_permutation(self):
        shapes = TreeDecl((Variant(), Variant((BOOL,))))
        marker = TreeDecl((Variant(),))
        variants = []
        for sorts, shape_sort, marker_sort, first_tag, marker_tag in (
            ((shapes, marker), 3, 4, 0, 2),
            ((marker, shapes), 4, 3, 1, 0),
        ):
            entry = rule((shape_sort, marker_sort, BOOL), box(Op.CALL, 0, 2, aux=1),
                         box(Op.CONSTRUCTOR, 1, aux=marker_tag))
            case = Def((shape_sort, BOOL), (tag_arm(first_tag, 0), tag_arm(first_tag + 1, 1)))
            program = library(entry, case, sorts=sorts)
            for tree, expected in ((Term(first_tag), 0), (Term(first_tag + 1, (0,)), 1)):
                p = prompt((shape_sort, marker_sort), (tree, Term(marker_tag)))
                result = run(program, p)
                self.assertEqual((result.status, result.output), ("success", (expected,)))
            variants.append(program)
        self.assertEqual(canonical_key(variants[0]), canonical_key(variants[1]))
        self.assertEqual(canonical_skill(variants[0], 1), canonical_skill(variants[1], 1))

    def test_cognitive_load_rejects_invalid_parameters(self):
        program = library(rule((BOOL,), literal(0, 1)))
        untraced = run(program, prompt())
        with self.assertRaisesRegex(ValueError, "traced run"):
            cognitive_load(untraced, alpha=True)
        result = run(program, prompt(), trace_events=True)
        empty_trace = run(program, prompt(), profile=replace(Profile(), A=0), trace_events=True)
        self.assertEqual(empty_trace.events, ())
        self.assertEqual(cognitive_load(empty_trace), 0.0)
        invalid = (-1, float("nan"), float("inf"), float("-inf"), "1", 1j, False, True)
        for parameter, values in (("alpha", (*invalid, 1)), ("rho", (*invalid, 0, 2))):
            for value in values:
                with self.subTest(parameter=parameter, value=value), self.assertRaisesRegex(
                    ValueError, "invalid cognitive-load parameters"
                ):
                    cognitive_load(result, **{parameter: value})
        mode = (result.invocations[0].definition, result.invocations[0].mask)
        for value in (*invalid, 0.5):
            for cap in (value, {mode: value}):
                with self.subTest(cap=cap), self.assertRaisesRegex(ValueError, "automatic-use cap"):
                    cognitive_load(result, auto_cap=cap)
        weights = dict.fromkeys((event.event_class for event in result.events), 0)
        self.assertEqual(cognitive_load(result, w_j=0), 0.0)
        self.assertEqual(cognitive_load(result, w_j=weights), 0.0)
        for value in invalid:
            for weight in (value, {**weights, next(iter(weights)): value},
                           {**weights, ((99, 0, 0), 0, "dequeue"): value}):
                with self.subTest(weight=weight), self.assertRaisesRegex(ValueError, "weight"):
                    cognitive_load(result, w_j=weight)

    def test_cognitive_parameters_and_ownership(self):
        p = prompt((TOKEN, TOKEN), (0, 0))
        result = run(chain_program(), p, trace_events=True)
        weights = dict.fromkeys((event.event_class for event in result.events), 1)
        prepared = {(inv.definition, inv.mask) for inv in result.invocations}
        baseline = cognitive_load(result, w_j=weights, alpha=0, rho=1, auto_cap=0,
                                  prepared=prepared)
        self.assertEqual(baseline, len(result.events))
        skilled = cognitive_load(result, w_j=weights, alpha=0, rho=0.5, auto_cap=1,
                                 prepared=prepared)
        self.assertEqual(skilled, baseline * 0.5)  # nested eligibility discounts once
        self.assertEqual(cognitive_load(result, w_j=weights, alpha=0, rho=0.5, auto_cap=0,
                                        prepared=prepared), baseline)
        familiar = cognitive_load(result, w_j=weights, alpha=0.5, rho=1, auto_cap=0,
                                  prepared=prepared)
        expected = sum(k ** -0.5 for count in Counter(e.event_class for e in result.events).values()
                       for k in range(1, count + 1))
        self.assertTrue(isclose(familiar, expected))
        self.assertLess(familiar, baseline)
        weighted_class = next(event.event_class for event in result.events if event.kind == "row")
        heavier = {**weights, weighted_class: 3}
        count = sum(event.event_class == weighted_class for event in result.events)
        self.assertTrue(isclose(cognitive_load(result, w_j=heavier, alpha=0, rho=1, auto_cap=0,
                                              prepared=prepared), baseline + 2 * count))
        self.assertEqual(result.invocations[0].parent, None)
        self.assertEqual(result.invocations[1].parent, 0)
        self.assertTrue(all(event.owner == 1 for event in result.events if event.kind == "row"))

        callee = rule((BOOL,), literal(0, 1))
        caller = rule((BOOL, BOOL), box(Op.CALL, 0, aux=1), box(Op.CALL, 0, aux=1),
                      literal(1, 1))
        repeated = run(library(caller, callee), prompt((BOOL,), (1,)), trace_events=True)
        mode = (1, 1)
        for cap, deduction in ((0, 0), (1, 0.5), (2, 1)):
            score = cognitive_load(repeated, rho=0.5, auto_cap={mode: cap}, prepared=(mode,))
            self.assertEqual(score, len(repeated.events) - deduction)


if __name__ == "__main__":
    unittest.main(verbosity=2)
