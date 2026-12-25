"""Frozen, un-split Grade 4 arithmetic target tasks.

Each task is a single pure mathematical input-output function with no
pedagogical sub-splitting (no carry/no-carry split, no single/multi-digit
split, no equal/unequal-width split, no x10/x100 shortcut split), no engine
imports, no board or scratch-row layouts, and no supplied skills.

Representation conversions (reduce_fraction, improper_to_mixed,
mixed_to_improper, fraction_to_decimal) use raw-tuple disjointness to allow
practice with different input denominators for the same value. Pure value
functions use normalized mathematical disjointness, with unordered operands
for commutative operations and comparisons.

This file is frozen as the benchmark target specification. Engines must adapt
to these tasks; these tasks must not be modified to accommodate an engine.
"""

import ast
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd as _gcd, isqrt, lcm as _lcm
from random import Random
import re
from typing import Any


@dataclass(frozen=True)
class Example:
    inputs: tuple[Any, ...]
    output: Any


@dataclass(frozen=True)
class TargetTask:
    name: str
    signature: str
    train: tuple[Example, ...]
    test: tuple[Example, ...]


def _task(name, signature, train, test) -> TargetTask:
    def shuffled(examples, split):
        rows = list(examples)
        Random(f"{name}:{split}").shuffle(rows)
        return tuple(rows)

    return TargetTask(name, signature, shuffled(train, "train"), shuffled(test, "test"))


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def _cmp(a, b) -> str:
    return "<" if a < b else ">" if a > b else "="


def _round_to_place(n: int, place: int) -> int:
    q, r = divmod(n, place)
    return (q + (2 * r >= place)) * place


def _reduce(num: int, den: int) -> tuple[int, int]:
    f = Fraction(num, den)
    return (f.numerator, f.denominator)


def _format_decimal(num: int, den: int) -> str:
    if den == 10:
        q, r = divmod(num, 10)
        return f"{q}.{r}"
    if den == 100:
        q, r = divmod(num, 100)
        return f"{q}.{r:02d}"
    raise ValueError(f"unsupported decimal denominator {den}")


def _parse_decimal(text: str) -> Fraction:
    whole, frac = text.split(".")
    return Fraction(int(whole) * (10 ** len(frac)) + int(frac), 10 ** len(frac))


def _expression(expr: str) -> tuple[int, tuple]:
    """Evaluate an expression exactly and return its literal-free AST."""
    def visit(node):
        if isinstance(node, ast.Constant):
            assert type(node.value) is int and node.value >= 0, expr
            return node.value, ()
        assert isinstance(node, ast.BinOp), expr
        a, left = visit(node.left)
        b, right = visit(node.right)
        op = type(node.op)
        if op is ast.Add:
            value = a + b
        elif op is ast.Sub:
            value = a - b
        elif op is ast.Mult:
            value = a * b
        else:
            assert op is ast.Div and b > 0 and a % b == 0, expr
            value = a // b
        assert value >= 0, expr
        return value, (op, left, right)

    assert re.fullmatch(r"[0-9+*/() -]+", expr), expr
    return visit(ast.parse(expr, mode="eval").body)


def _factors(n: int) -> tuple[int, ...]:
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return (*small, *(n // d for d in reversed(small) if d * d != n))


def _fraction_pair(a, b, c, d):
    return Fraction(a, b), Fraction(c, d)


def _fraction_whole(a, b, n):
    return frozenset((Fraction(a, b), Fraction(n)))


def _sample_pairs(rng: Random, lo: int, hi: int, count: int, exclude: set, *, ordered_ge: bool = False):
    out = []
    seen = set(exclude)
    while len(out) < count:
        a = rng.randint(lo, hi)
        b = rng.randint(lo, hi)
        if ordered_ge and a < b:
            a, b = b, a
        if (a, b) not in seen:
            seen.add((a, b))
            out.append((a, b))
    return out


def _build_add() -> TargetTask:
    rng = Random(1001)
    train_pairs = list(product(range(10), repeat=2))
    seen = set(train_pairs)
    for (lo_a, hi_a), (lo_b, hi_b), n in (
        ((10, 99), (10, 99), 200),
        ((10, 99), (0, 9), 30),
        ((0, 9), (10, 99), 30),
    ):
        added = 0
        while added < n:
            pair = (rng.randint(lo_a, hi_a), rng.randint(lo_b, hi_b))
            if pair not in seen:
                seen.add(pair)
                train_pairs.append(pair)
                added += 1

    seen.update((b, a) for a, b in train_pairs)
    test_pairs = []
    for lo, hi, n in ((10, 99, 40), (100, 999, 40), (1000, 9999, 40), (10000, 99999, 40)):
        batch = _sample_pairs(rng, lo, hi, n, seen)
        test_pairs += batch
        seen.update(batch)
    for hi_a, hi_b, n in ((999, 9, 15), (9999, 99, 15), (99999, 999, 15)):
        added = 0
        while added < n:
            a = rng.randint(hi_a // 10 + 1, hi_a)
            b = rng.randint(0, hi_b)
            pair = (b, a) if added % 2 else (a, b)
            if pair not in seen:
                seen.add(pair)
                test_pairs.append(pair)
                added += 1
    return _task(
        "add", "(a, b) -> a + b",
        tuple(Example((a, b), a + b) for a, b in train_pairs),
        tuple(Example((a, b), a + b) for a, b in test_pairs),
    )


def _build_subtract() -> TargetTask:
    rng = Random(1002)
    train_pairs = [(a, b) for a, b in product(range(10), repeat=2) if a >= b]
    seen = set(train_pairs)
    train_pairs += _sample_pairs(rng, 10, 99, 200, seen, ordered_ge=True)
    seen.update(train_pairs)
    added = 0
    while added < 50:
        pair = (rng.randint(10, 99), rng.randint(0, 9))
        if pair not in seen:
            seen.add(pair)
            train_pairs.append(pair)
            added += 1

    test_pairs = []
    for lo, hi, n in ((10, 99, 40), (100, 999, 40), (1000, 9999, 40), (10000, 99999, 40)):
        batch = _sample_pairs(rng, lo, hi, n, seen, ordered_ge=True)
        test_pairs += batch
        seen.update(batch)
    for hi_a, hi_b, n in ((999, 9, 15), (9999, 99, 15), (99999, 999, 15)):
        added = 0
        while added < n:
            a = rng.randint(hi_a // 10 + 1, hi_a)
            b = rng.randint(0, hi_b)
            if (a, b) not in seen:
                seen.add((a, b))
                test_pairs.append((a, b))
                added += 1
    return _task(
        "subtract", "(a, b) -> a - b (a >= b)",
        tuple(Example((a, b), a - b) for a, b in train_pairs),
        tuple(Example((a, b), a - b) for a, b in test_pairs),
    )


def _build_multiply() -> TargetTask:
    rng = Random(1003)
    train_pairs = list(product(range(10), repeat=2))
    seen = set(train_pairs)

    def sample(widths):
        pairs = []
        for a_digits, b_digits, count in widths:
            added = 0
            while added < count:
                a = rng.randint(0 if a_digits == 1 else 10 ** (a_digits - 1), 10 ** a_digits - 1)
                b = rng.randint(0 if b_digits == 1 else 10 ** (b_digits - 1), 10 ** b_digits - 1)
                if (a, b) in seen:
                    continue
                seen.add((a, b))
                pairs.append((a, b))
                added += 1
        return pairs

    train_pairs += sample(((2, 1, 50), (1, 2, 50), (2, 2, 100)))
    seen.update((b, a) for a, b in train_pairs)
    test_pairs = sample((
        (2, 1, 15), (1, 2, 15), (2, 2, 30), (3, 1, 15), (1, 3, 15),
        (3, 2, 10), (2, 3, 10), (3, 3, 20), (4, 1, 10), (1, 4, 10),
        (4, 2, 10), (2, 4, 10), (5, 1, 10), (1, 5, 10), (5, 2, 10), (2, 5, 10),
    ))
    return _task(
        "multiply", "(a, b) -> a * b",
        (Example((a, b), a * b) for a, b in train_pairs),
        (Example((a, b), a * b) for a, b in test_pairs),
    )


def _build_divmod() -> TargetTask:
    rng = Random(1004)
    train_pairs = [(a, b) for a in range(20) for b in range(1, 10)]
    seen = set(train_pairs)
    added = 0
    while added < 120:
        b = rng.randint(1, 9)
        a = rng.randint(0, 99) if added % 3 else b * rng.randint(1, 11)
        if (a, b) not in seen:
            seen.add((a, b))
            train_pairs.append((a, b))
            added += 1

    test_pairs = []
    for (lo_a, hi_a), (lo_b, hi_b), n in (
        ((10, 99), (1, 9), 40),
        ((100, 999), (1, 9), 40),
        ((1000, 9999), (1, 9), 30),
        ((100, 9999), (10, 25), 20),
    ):
        added = 0
        while added < n:
            pair = (rng.randint(lo_a, hi_a), rng.randint(lo_b, hi_b))
            if pair not in seen:
                seen.add(pair)
                test_pairs.append(pair)
                added += 1
    return _task(
        "divmod", "(a, b) -> (a // b, a % b) (b > 0)",
        tuple(Example((a, b), divmod(a, b)) for a, b in train_pairs),
        tuple(Example((a, b), divmod(a, b)) for a, b in test_pairs),
    )


def _build_compare() -> TargetTask:
    rng = Random(1005)
    train_pairs = list(product(range(10), repeat=2))

    def adjacent_pairs(n):
        # Crossing a place boundary makes the suffix favor the opposite order.
        for p in (1, 10, 100, 1000, 10000):
            boundary = n // p * p
            yield boundary - 1, boundary
            yield boundary + p, boundary + p - 1

    train_pairs += [(12345, 12345), *adjacent_pairs(12456), (12401, 12301)]
    test_pairs = [(56789, 56789), *adjacent_pairs(56786), (56789, 56889)]
    seen = set(train_pairs + test_pairs)
    seen.update((b, a) for a, b in test_pairs)
    for lo, hi, n in ((10, 99, 60), (100, 999, 40)):
        batch = _sample_pairs(rng, lo, hi, n, seen)
        train_pairs += batch
        seen.update(batch)
        added = 0
        while added < 15:
            a = rng.randint(lo, hi)
            b = a if added % 2 == 0 else (a // 10) * 10 + rng.randint(0, 9)
            if (a, b) not in seen:
                seen.add((a, b))
                train_pairs.append((a, b))
                added += 1
    for (lo_a, hi_a), (lo_b, hi_b), n in (((0, 9), (10, 99), 20), ((10, 99), (100, 999), 20), ((0, 9), (100, 999), 20)):
        added = 0
        while added < n:
            a, b = rng.randint(lo_a, hi_a), rng.randint(lo_b, hi_b)
            pair = (b, a) if added % 2 else (a, b)
            if pair not in seen:
                seen.add(pair)
                train_pairs.append(pair)
                added += 1

    seen.update((b, a) for a, b in train_pairs)
    for lo, hi, n in ((10, 99, 30), (100, 999, 30), (1000, 9999, 30), (10000, 99999, 30)):
        batch = _sample_pairs(rng, lo, hi, n, seen)
        test_pairs += batch
        seen.update(batch)
        added = 0
        while added < 10:
            a = rng.randint(lo, hi)
            b = a if added % 3 == 0 else (a // 10) * 10 + rng.randint(0, 9)
            if (a, b) not in seen:
                seen.add((a, b))
                test_pairs.append((a, b))
                added += 1
    for hi_a, hi_b, n in ((9999, 999, 15), (99999, 9999, 15), (99999, 99, 15)):
        added = 0
        while added < n:
            a = rng.randint(hi_a // 10 + 1, hi_a)
            b = rng.randint(0, hi_b)
            pair = (b, a) if added % 2 else (a, b)
            if pair not in seen:
                seen.add(pair)
                test_pairs.append(pair)
                added += 1
    return _task(
        "compare", "(a, b) -> '<' | '=' | '>'",
        tuple(Example((a, b), _cmp(a, b)) for a, b in train_pairs),
        tuple(Example((a, b), _cmp(a, b)) for a, b in test_pairs),
    )


def _build_round_to_place() -> TargetTask:
    rng = Random(1006)
    train_pairs = [(n, 10) for n in range(100)]
    train_pairs += [(q * p + p // 2, p) for q in (13, 99) for p in (10, 100, 1000)]
    test_pairs = [(q * p + p // 2, p) for q in (12, 59) for p in (10, 100, 1000)]
    seen = set(train_pairs + test_pairs)
    for place, lo, hi, n in ((10, 100, 999, 40), (100, 100, 9999, 50), (1000, 1000, 99999, 40)):
        added = 0
        while added < n:
            pair = (rng.randint(lo, hi), place)
            if pair not in seen:
                seen.add(pair)
                train_pairs.append(pair)
                added += 1

    for place, lo, hi, n in ((10, 100, 99999, 40), (100, 100, 99999, 40), (1000, 1000, 99999, 40)):
        added = 0
        while added < n:
            pair = (rng.randint(lo, hi), place)
            if pair not in seen:
                seen.add(pair)
                test_pairs.append(pair)
                added += 1
    return _task(
        "round_to_place", "(n, place) -> round_half_up(n, place) (n >= 0, place in {10, 100, 1000})",
        tuple(Example((n, p), _round_to_place(n, p)) for n, p in train_pairs),
        tuple(Example((n, p), _round_to_place(n, p)) for n, p in test_pairs),
    )


def _build_eval_expr() -> TargetTask:
    rng = Random(1007)
    seen = set()

    def make_expr(value, operations):
        if operations == 0:
            return str(value), 3
        op = rng.choice("+-*/")
        if op == "+":
            b = rng.randint(0, value)
            a = value - b
        elif op == "-":
            b = rng.randint(1, 12)
            a = value + b
        elif op == "*":
            b = rng.choice(_factors(value)) if value else rng.randint(1, 12)
            a = value // b
        else:
            b = rng.randint(2, 12)
            a = value * b

        left_ops = rng.randrange(operations)
        left, left_precedence = make_expr(a, left_ops)
        right, right_precedence = make_expr(b, operations - 1 - left_ops)
        precedence = 1 if op in "+-" else 2
        if left_precedence < precedence:
            left = f"({left})"
        if right_precedence <= precedence:
            right = f"({right})"
        return f"{left} {op} {right}", precedence

    def sample(count, min_ops, max_ops, excluded_shapes):
        examples = []
        while len(examples) < count:
            value = rng.randint(0, 60)
            expr, _ = make_expr(value, rng.randint(min_ops, max_ops))
            _, shape = _expression(expr)
            if expr in seen or shape in excluded_shapes:
                continue
            seen.add(expr)
            examples.append(Example((expr,), value))
        return examples

    train = sample(80, 2, 5, set())
    train_shapes = {_expression(ex.inputs[0])[1] for ex in train}
    test = sample(60, 3, 8, train_shapes)
    return _task("eval_expr", "(expr,) -> value (exact division, nonnegative intermediates)", train, test)


def _build_is_prime() -> TargetTask:
    train_ns = list(range(2, 61))
    test_ns = list(range(61, 151))
    return _task(
        "is_prime", "(n,) -> is_prime(n) (n >= 2)",
        tuple(Example((n,), _is_prime(n)) for n in train_ns),
        tuple(Example((n,), _is_prime(n)) for n in test_ns),
    )


def _build_gcd_lcm():
    rng = Random(1008)
    train_pairs = [(a, b) for a in range(1, 13) for b in range(1, 13)]
    seen = set(train_pairs)
    train_pairs += _sample_pairs(rng, 2, 48, 60, seen)
    seen.update(train_pairs)
    seen.update((b, a) for a, b in train_pairs)
    test_pairs = _sample_pairs(rng, 2, 120, 80, seen)
    return (
        _task(
            "gcd", "(a, b) -> gcd(a, b)",
            tuple(Example((a, b), _gcd(a, b)) for a, b in train_pairs),
            tuple(Example((a, b), _gcd(a, b)) for a, b in test_pairs),
        ),
        _task(
            "lcm", "(a, b) -> lcm(a, b)",
            tuple(Example((a, b), _lcm(a, b)) for a, b in train_pairs),
            tuple(Example((a, b), _lcm(a, b)) for a, b in test_pairs),
        ),
    )


def _build_fractions(division: TargetTask):
    rng = Random(1009)
    red_train = [(n, d) for d in range(1, 13) for n in range(0, d + 1)]
    seen = set(red_train)
    while len(red_train) < 150:
        pair = (rng.randint(1, 48), rng.randint(2, 48))
        if pair not in seen:
            seen.add(pair)
            red_train.append(pair)
    red_test = []
    while len(red_test) < 80:
        pair = (rng.randint(1, 120), rng.randint(2, 120))
        if pair not in seen:
            seen.add(pair)
            red_test.append(pair)
    reduce_task = _task(
        "reduce_fraction", "(num, den) -> lowest_terms(num, den)",
        tuple(Example((n, d), _reduce(n, d)) for n, d in red_train),
        tuple(Example((n, d), _reduce(n, d)) for n, d in red_test),
    )

    def sample_frac_pairs(seed, hi_d, count, exclude=(), *, ordered_ge=False):
        r = Random(seed)
        out = []
        seen = set()
        excluded = {_fraction_pair(*pair) for pair in exclude}
        if not ordered_ge:
            # Swapping operands preserves the sum and reverses the comparison.
            excluded |= {(right, left) for left, right in excluded}
        while len(out) < count:
            b = r.randint(2, hi_d)
            d = b if len(out) % 4 == 0 else r.randint(2, hi_d)
            a = r.randint(0, 2 * b)
            c = r.randint(0, 2 * d)
            left, right = _fraction_pair(a, b, c, d)
            if ordered_ge and left < right:
                a, b, c, d = c, d, a, b
                left, right = right, left
            pair = a, b, c, d
            if pair not in seen and (left, right) not in excluded:
                seen.add(pair)
                out.append(pair)
        return out

    cmp_train = sample_frac_pairs(1010, 10, 120)
    cmp_test = sample_frac_pairs(1011, 24, 80, cmp_train)
    compare_frac_task = _task(
        "compare_fraction", "(a, b, c, d) -> cmp(a/b, c/d)",
        (Example(pair, _cmp(*_fraction_pair(*pair))) for pair in cmp_train),
        (Example(pair, _cmp(*_fraction_pair(*pair))) for pair in cmp_test),
    )

    add_train = sample_frac_pairs(1012, 10, 120)
    add_test = sample_frac_pairs(1013, 20, 80, add_train)
    add_frac_task = _task(
        "add_fraction", "(a, b, c, d) -> lowest_terms(a/b + c/d)",
        (Example((a, b, c, d), _reduce(a * d + c * b, b * d)) for a, b, c, d in add_train),
        (Example((a, b, c, d), _reduce(a * d + c * b, b * d)) for a, b, c, d in add_test),
    )

    sub_train = sample_frac_pairs(1014, 10, 120, ordered_ge=True)
    sub_test = sample_frac_pairs(1015, 20, 80, sub_train, ordered_ge=True)
    sub_frac_task = _task(
        "subtract_fraction", "(a, b, c, d) -> lowest_terms(a/b - c/d) (a/b >= c/d)",
        (Example((a, b, c, d), _reduce(a * d - c * b, b * d)) for a, b, c, d in sub_train),
        (Example((a, b, c, d), _reduce(a * d - c * b, b * d)) for a, b, c, d in sub_test),
    )

    def sample_fraction_whole(limit, count, exclude=()):
        excluded = {_fraction_whole(*pair) for pair in exclude}
        rows = []
        seen = set()
        while len(rows) < count:
            d = rng.randint(2, limit)
            pair = rng.randint(0, 2 * d), d, rng.randint(0, limit)
            if pair not in seen and _fraction_whole(*pair) not in excluded:
                seen.add(pair)
                rows.append(pair)
        return rows

    mf_train = sample_fraction_whole(10, 120)
    mf_test = sample_fraction_whole(20, 80, mf_train)
    mul_frac_task = _task(
        "multiply_fraction_whole", "(num, den, n) -> lowest_terms(num * n / den)",
        (Example((a, b, n), _reduce(a * n, b)) for a, b, n in mf_train),
        (Example((a, b, n), _reduce(a * n, b)) for a, b, n in mf_test),
    )

    def sample_improper(max_den, max_whole, count, exclude):
        seen = set(exclude)
        rows = []
        while len(rows) < count:
            d = rng.randint(2, max_den)
            n = rng.randint(d, max_whole * d) if rows else rng.randint(1, max_whole) * d
            if (n, d) not in seen:
                seen.add((n, d))
                rows.append((n, d))
        return rows

    imp_train = sample_improper(12, 8, 120, (ex.inputs for ex in division.test))
    imp_test = sample_improper(25, 15, 80, (*imp_train, *(ex.inputs for ex in division.train)))
    imp_to_mixed = _task(
        "improper_to_mixed", "(num, den) -> (num // den, num % den, den) (num >= den >= 2)",
        tuple(Example((n, d), (n // d, n % d, d)) for n, d in imp_train),
        tuple(Example((n, d), (n // d, n % d, d)) for n, d in imp_test),
    )
    mixed_to_imp = _task(
        "mixed_to_improper", "(whole, rem, den) -> (whole * den + rem, den) (whole >= 1, 0 <= rem < den, den >= 2)",
        tuple(Example((n // d, n % d, d), (n, d)) for n, d in imp_train),
        tuple(Example((n // d, n % d, d), (n, d)) for n, d in imp_test),
    )

    return (
        reduce_task, compare_frac_task, add_frac_task, sub_frac_task,
        mul_frac_task, imp_to_mixed, mixed_to_imp,
    )


def _build_decimals():
    rng = Random(1016)
    f2d_train = [(0, 10)]
    f2d_test = [(0, 100)]
    seen = set(f2d_train + f2d_test)
    while len(f2d_train) < 120:
        den = 10 if rng.randrange(2) == 0 else 100
        pair = (rng.randint(0, 5 * den), den)
        if pair not in seen:
            seen.add(pair)
            f2d_train.append(pair)
    while len(f2d_test) < 80:
        den = 10 if rng.randrange(2) == 0 else 100
        pair = (rng.randint(0, 20 * den), den)
        if pair not in seen:
            seen.add(pair)
            f2d_test.append(pair)

    frac_to_dec = _task(
        "fraction_to_decimal", "(num, den) -> decimal_str with 1 or 2 fractional digits respectively (num >= 0, den in {10, 100})",
        tuple(Example((n, d), _format_decimal(n, d)) for n, d in f2d_train),
        tuple(Example((n, d), _format_decimal(n, d)) for n, d in f2d_test),
    )
    train_values = {Fraction(n, d) for n, d in f2d_train}
    d2f_test = [(n, d) for n, d in f2d_test if Fraction(n, d) not in train_values]
    available = [(n, d) for d in (10, 100) for n in range(20 * d + 1)
                 if (n, d) not in seen and Fraction(n, d) not in train_values]
    d2f_test += Random(1019).sample(available, len(f2d_test) - len(d2f_test))
    dec_to_frac = _task(
        "decimal_to_fraction", "(decimal_str,) -> lowest_terms(num, den) (nonnegative decimal with exactly 1 or 2 fractional digits)",
        tuple(Example((_format_decimal(n, d),), _reduce(n, d)) for n, d in f2d_train),
        tuple(Example((_format_decimal(n, d),), _reduce(n, d)) for n, d in d2f_test),
    )

    def make_dec(whole: int) -> str:
        den = rng.choice((10, 100))
        return _format_decimal(whole * den + rng.randrange(den), den)

    dcmp_train = [("1.0", "1.00"), ("3.70", "3.7"), ("0.09", "0.1"), ("4.2", "4.23")]
    dcmp_train += [
        (f"{d}.{d}{d}", f"{d}.{d}{d + 1}") if d % 2 == 0 else (f"{d}.{d}{d + 1}", f"{d}.{d}{d}")
        for d in range(9)
    ]
    dcmp_test = [("2.5", "2.50"), ("8.00", "8.0"), ("0.2", "0.08"), ("5.63", "5.6")]
    dcmp_test += [
        (f"{11 + d}.{(d + 3) % 10}{d}", f"{11 + d}.{(d + 3) % 10}{d + 1}") if d % 2 else
        (f"{11 + d}.{(d + 3) % 10}{d + 1}", f"{11 + d}.{(d + 3) % 10}{d}")
        for d in range(9)
    ]
    seen_dc = set(dcmp_train + dcmp_test)
    for rows, other, count, max_whole in ((dcmp_train, dcmp_test, 120, 9), (dcmp_test, dcmp_train, 80, 99)):
        excluded = {frozenset(map(_parse_decimal, pair)) for pair in other}
        while len(rows) < count:
            a = rng.randint(0, max_whole)
            b = a if len(rows) % 2 == 0 else rng.randint(0, max_whole)
            pair = make_dec(a), make_dec(b)
            if pair not in seen_dc and frozenset(map(_parse_decimal, pair)) not in excluded:
                seen_dc.add(pair)
                rows.append(pair)

    cmp_dec = _task(
        "compare_decimal", "(a, b) -> '<' | '=' | '>'",
        tuple(Example((a, b), _cmp(_parse_decimal(a), _parse_decimal(b))) for a, b in dcmp_train),
        tuple(Example((a, b), _cmp(_parse_decimal(a), _parse_decimal(b))) for a, b in dcmp_test),
    )
    return (frac_to_dec, dec_to_frac, cmp_dec)


def _build_factors() -> TargetTask:
    rng = Random(1017)
    squares = (121, 169, 256)
    test_ns = (*squares, *rng.sample([n for n in range(101, 1000) if n not in squares], 77))
    return _task(
        "factors", "(n,) -> sorted_positive_divisors(n) (n >= 1)",
        (Example((n,), _factors(n)) for n in range(1, 101)),
        (Example((n,), _factors(n)) for n in test_ns),
    )


def _build_place_value() -> TargetTask:
    rng = Random(1018)
    def sample(widths, positions):
        return [(n, 10**position) for width in widths for position in positions
                for n in rng.sample(range(0 if width == 1 else 10**(width - 1), 10**width), 8)]

    train = sample(range(1, 5), range(4))
    test = sample(range(5, 7), range(6))
    return _task(
        "place_value",
        "(n, place) -> digit_at_place(n, place) * place (n >= 0, place in {1, 10, 100, 1000, 10000, 100000})",
        (Example((n, p), n // p % 10 * p) for n, p in train),
        (Example((n, p), n // p % 10 * p) for n, p in test),
    )


def grade4_tasks() -> tuple[TargetTask, ...]:
    """Return the complete frozen, un-split Grade 4 arithmetic target-task suite."""
    gcd_task, lcm_task = _build_gcd_lcm()
    division = _build_divmod()
    return (
        _build_add(),
        _build_subtract(),
        _build_multiply(),
        division,
        _build_compare(),
        _build_round_to_place(),
        _build_eval_expr(),
        _build_is_prime(),
        gcd_task,
        lcm_task,
        *_build_fractions(division),
        *_build_decimals(),
        _build_factors(),
        _build_place_value(),
    )


def verify_suite(tasks: tuple[TargetTask, ...]) -> None:
    def decimal(text):
        assert re.fullmatch(r"[0-9]+\.[0-9]{1,2}", text), text
        return Fraction(text)

    def fraction_digits(n, d):
        assert d in (10, 100), d
        digits = len(str(d)) - 1
        value = str(n).zfill(digits + 1)
        return f"{value[:-digits]}.{value[-digits:]}"

    def place_value(n, p):
        assert p in (1, 10, 100, 1000, 10000, 100000), p
        return int(str(n).zfill(len(str(p)))[-len(str(p))]) * p

    def round_half_up(n, p):
        assert p in (10, 100, 1000), p
        return n + p // 2 - (n + p // 2) % p

    def improper(n, d):
        assert n >= d >= 2, (n, d)
        return (*divmod(n, d), d)

    def mixed(w, r, d):
        assert w >= 1 and 0 <= r < d and d >= 2, (w, r, d)
        return (w * d + r, d)

    oracles = {
        "add": lambda a, b: a + b,
        "subtract": lambda a, b: a - b,
        "multiply": lambda a, b: a * b,
        "divmod": divmod,
        "compare": _cmp,
        "round_to_place": round_half_up,
        "eval_expr": lambda e: _expression(e)[0],
        "is_prime": lambda n: n >= 2 and all(n % d for d in range(2, n)),
        "gcd": _gcd,
        "lcm": _lcm,
        "reduce_fraction": lambda n, d: Fraction(n, d).as_integer_ratio(),
        "compare_fraction": lambda *args: _cmp(*_fraction_pair(*args)),
        "add_fraction": lambda a, b, c, d: (Fraction(a, b) + Fraction(c, d)).as_integer_ratio(),
        "subtract_fraction": lambda a, b, c, d: (Fraction(a, b) - Fraction(c, d)).as_integer_ratio(),
        "multiply_fraction_whole": lambda a, b, n: (Fraction(a, b) * n).as_integer_ratio(),
        "improper_to_mixed": improper,
        "mixed_to_improper": mixed,
        "fraction_to_decimal": fraction_digits,
        "decimal_to_fraction": lambda text: decimal(text).as_integer_ratio(),
        "compare_decimal": lambda a, b: _cmp(decimal(a), decimal(b)),
        "factors": lambda n: tuple(d for d in range(1, n + 1) if n % d == 0),
        "place_value": place_value,
    }
    by_name = {t.name: t for t in tasks}
    assert len(tasks) == len(by_name) and by_name.keys() == oracles.keys(), "incorrect task names"

    normalized = {
        **dict.fromkeys(("add", "multiply", "gcd", "lcm", "compare"), lambda *row: frozenset(row)),
        "compare_decimal": lambda *row: frozenset(map(decimal, row)),
        "compare_fraction": lambda *row: frozenset(_fraction_pair(*row)),
        "add_fraction": lambda *row: frozenset(_fraction_pair(*row)),
        "subtract_fraction": _fraction_pair,
        "multiply_fraction_whole": _fraction_whole,
        "decimal_to_fraction": decimal,
    }
    for task in tasks:
        train_in = {ex.inputs for ex in task.train}
        test_in = {ex.inputs for ex in task.test}
        assert train_in and test_in, f"empty split in {task.name}"
        assert len(train_in) == len(task.train), f"duplicate train in {task.name}"
        assert len(test_in) == len(task.test), f"duplicate test in {task.name}"
        assert train_in.isdisjoint(test_in), f"train/test overlap in {task.name}"
        if task.name in normalized:
            key = normalized[task.name]
            train_values = {key(*row) for row in train_in}
            assert train_values.isdisjoint(key(*row) for row in test_in), (
                f"normalized train/test overlap in {task.name}"
            )

        for ex in task.train + task.test:
            assert all(n >= 0 for n in ex.inputs if isinstance(n, int)), (task.name, ex)
            if task.name in ("is_prime", "factors", "gcd", "lcm"):
                assert all(n >= (2 if task.name == "is_prime" else 1) for n in ex.inputs), (task.name, ex)
            expected = oracles[task.name](*ex.inputs)
            assert type(ex.output) is type(expected) and ex.output == expected, (
                f"oracle mismatch in {task.name}: {ex}"
            )
            if isinstance(ex.output, int):
                assert ex.output >= 0, (task.name, ex)
            if isinstance(ex.output, tuple):
                assert all(type(n) is int and n >= 0 for n in ex.output), (task.name, ex)

    division, imp = by_name["divmod"], by_name["improper_to_mixed"]
    assert {ex.inputs for ex in division.test}.isdisjoint(ex.inputs for ex in imp.train)
    assert {ex.inputs for ex in imp.test}.isdisjoint(ex.inputs for ex in division.train)

    def digit_key(n):
        s = str(n)
        return len(s), s[:2], s[-1]

    def decimal_key(s):
        whole, frac = s.split(".")
        return int(whole), frac

    def branches(shape):
        if shape:
            yield shape
            yield from branches(shape[1])
            yield from branches(shape[2])

    expr_shapes = []
    for split in ("train", "test"):
        def rows(name):
            return getattr(by_name[name], split)

        shapes = {_expression(ex.inputs[0])[1] for ex in rows("eval_expr")}
        expr_shapes.append(shapes)
        nodes = {node for shape in shapes for node in branches(shape)}
        assert {node[0] for node in nodes} == {ast.Add, ast.Sub, ast.Mult, ast.Div}, split
        assert any(op is ast.Div and right for op, _, right in nodes), split
        assert any(right and right[0] is ast.Sub or
                   (op in (ast.Mult, ast.Div) and left and left[0] is ast.Sub)
                   for op, left, right in nodes), split
        assert any(any(child[1] or child[2] for child in (left, right) if child)
                   for _, left, right in nodes), split

        compare = rows("compare")
        for key in (digit_key, str):
            assert any(_cmp(*map(key, ex.inputs)) != ex.output for ex in compare), (split, key)
        assert any(ex.output == "=" and len(str(ex.inputs[0])) == 5 for ex in compare), split
        positions = set()
        for ex in compare:
            a, b = sorted(ex.inputs)
            if b - a == 1 and len(str(a)) == len(str(b)) == 5:
                positions.add(next(i for i, (x, y) in enumerate(zip(str(a), str(b))) if x != y))
        assert positions == set(range(5)), (split, positions)

        compare_decimal = rows("compare_decimal")
        decimal_pairs = [(*map(decimal_key, ex.inputs), ex.output) for ex in compare_decimal]
        for key in (lambda f: f, lambda f: f[0], lambda f: (f[0], f[1:] > "0")):
            assert any(_cmp((wa, key(fa)), (wb, key(fb))) != out
                       for (wa, fa), (wb, fb), out in decimal_pairs), (split, key)
        assert {min(int(fa[1]), int(fb[1])) for (wa, fa), (wb, fb), _ in decimal_pairs
                if wa == wb and len(fa) == len(fb) == 2 and fa[0] == fb[0]
                and abs(int(fa[1]) - int(fb[1])) == 1} == set(range(9)), split
        different_precision = []
        for (wa, fa), (wb, fb), out in decimal_pairs:
            if wa == wb and len(fa) != len(fb):
                different_precision.append((fa, fb, out))
        assert any(out == "=" for _, _, out in different_precision), split
        assert any(out != "=" and any(len(f) == 2 and f.startswith("0") and int(f) > 0 for f in (fa, fb))
                   for fa, fb, out in different_precision), split

        for place in (10, 100, 1000):
            ties = [n for n, p in (ex.inputs for ex in rows("round_to_place"))
                    if p == place and n % p == p // 2]
            assert any(n // place % 10 != 9 for n in ties), (split, place)
            assert any(n // place % 10 == 9 for n in ties), (split, place)

        widths = {tuple(len(str(n)) for n in ex.inputs) for ex in rows("multiply")}
        assert any(a > b for a, b in widths) and any(a < b for a, b in widths), split
        if split == "test":
            assert {(3, 3), (4, 2), (5, 1), (1, 5), (5, 2), (2, 5)} <= widths, widths
            assert max(max(pair) for pair in widths) == 5, widths

        assert any(ex.output[1] == 0 for ex in rows("improper_to_mixed")), split
        assert any(ex.inputs[1] == 0 for ex in rows("mixed_to_improper")), split
        assert any(ex.inputs[0] == 0 for ex in rows("fraction_to_decimal")), split
        if split == "train":
            assert any(decimal(ex.inputs[0]) == 0 for ex in rows("decimal_to_fraction")), split
        for name in ("fraction_to_decimal", "decimal_to_fraction"):
            strings = (ex.output if name == "fraction_to_decimal" else ex.inputs[0] for ex in rows(name))
            assert {len(text.split(".")[1]) for text in strings} == {1, 2}, (name, split)

        places = rows("place_value")
        width = 4 if split == "train" else 6
        assert max(len(str(ex.inputs[0])) for ex in places) == width, split
        assert {ex.inputs[1] for ex in places if ex.output > 0} >= {10**i for i in range(width)}, split

    for task in tasks:
        assert len(task.train) >= 50 and len(task.test) >= 50, task.name
    assert expr_shapes[0].isdisjoint(expr_shapes[1]), "train/test expression AST overlap"
    assert len(expr_shapes[1]) >= 15, "too few novel test expression shapes"
    factors = by_name["factors"]
    max_train = max(n for (n,) in (ex.inputs for ex in factors.train))
    larger = [n for (n,) in (ex.inputs for ex in factors.test) if n > max_train]
    assert any(_is_prime(n) for n in larger)
    assert any(not _is_prime(n) and n % 2 == 1 for n in larger)
    assert any(isqrt(n) ** 2 == n for n in larger)
    test_numbers = {ex.inputs[0] for ex in by_name["place_value"].test}
    for width in (5, 6):
        assert sum(len(str(n)) == width for n in test_numbers) >= 20, width


if __name__ == "__main__":
    suite = grade4_tasks()
    verify_suite(suite)
    for task in suite:
        print(f"{task.name:24s} train={len(task.train):4d}  test={len(task.test):4d}  {task.signature}")
