"""Bare Grade 4 public inscriptions and offline C1 acceptance relations.

Sample tuples name diagnostic workloads. Only the written syntax enters C2.
"""

from collections.abc import Callable
from dataclasses import dataclass

from mastery_dag.c123 import c1
from mastery_dag.c123.c3b import MUL_TAG

ADD_TAG, MISSING_TAG, SUBTRACT_TAG = (mode.tag for mode in c1.ADD_MODES)
LESS, EQUAL, GREATER, POINT = range(12, 16)
EXPR_ADD, EXPR_MUL, COUNTS, PAIR, FRACTION, MIXED, CONS, NIL = range(32, 40)
(
    EVALUATE, MULTIPLICATIVE_COMPARISON, EXPAND, CONTRACT, REGROUP, COMPARE,
    ROUND10, PRIMES_UP_TO, DIVISORS, GCF, LCM, EXACT_DIVIDE, DIVIDE_REMAINDER,
    FRACTION_ADD, FRACTION_TIMES_WHOLE, MIXED_TO_IMPROPER, IMPROPER_TO_MIXED,
    REDUCE, FRACTION_TO_DECIMAL, DECIMAL_TO_FRACTION, M_TO_CM, HR_TO_MIN,
) = range(40, 62)
_FIELD_SLOTS = (*c1.FIELD_SLOTS, 3)
_ARITIES = {EXPR_ADD: 2, EXPR_MUL: 2, COUNTS: 2, PAIR: 2, FRACTION: 2,
            MIXED: 3, CONS: 2, NIL: 0}


@dataclass(frozen=True, slots=True)
class Form:
    """A public constructor applied to independently written fields."""

    tag: int
    fields: tuple["Value", ...]


Value = int | c1.Word | Form
Arguments = tuple[Value, ...]
Check = Callable[[Value], bool]


def render(value: Value) -> c1.Incidence:
    """Render syntax only. Numbers and atomic spellings are successor words."""
    labels: list[int] = []
    links: list[tuple[int | None, ...]] = []

    def node(label: int) -> int:
        labels.append(label)
        links.append(c1.EMPTY_SLOTS)
        return len(labels) - 1

    def write(value: Value) -> int:
        if isinstance(value, Form):
            if len(value.fields) > len(_FIELD_SLOTS):
                raise ValueError("too many public fields")
            root = node(value.tag)
            row = list(c1.EMPTY_SLOTS)
            for slot, child in zip(_FIELD_SLOTS, value.fields):
                row[slot] = write(child)
            links[root] = tuple(row)
            return root

        word = c1.DECIMAL.word(value) if type(value) is int else value
        occurrences = tuple(map(node, word))
        for first, second in zip(occurrences, occurrences[1:]):
            row = list(c1.EMPTY_SLOTS)
            row[c1.NEXT] = second
            links[first] = tuple(row)
        return occurrences[0]

    root = write(value)
    return c1.Incidence(tuple(labels), tuple(links), (root,))


def _word_value(word: c1.Word) -> Value:
    number = c1.DECIMAL.value(word)
    return word if number is None else number


def _read(raw: c1.Incidence, prompt: tuple[int, int] | None = None) -> Value | None:
    if raw.vocabulary != c1.PUBLIC:
        return None
    seen: set[int] = set()

    def mark(index: int) -> tuple[int | None, ...]:
        if index in seen:
            raise ValueError("repeated occurrence")
        seen.add(index)
        return raw.links[index]

    def read(index: int, template: tuple[int, int] | None = None) -> Value:
        tag = raw.labels[index]
        if template is not None or tag in _ARITIES:
            expected, arity = (tag, _ARITIES[tag]) if template is None else template
            slots = _FIELD_SLOTS[:arity]
            row = mark(index)
            if tag != expected or any((target is not None) != (slot in slots)
                                      for slot, target in enumerate(row)):
                raise ValueError("incorrect fields")
            return Form(tag, tuple(read(row[slot]) for slot in slots))

        word = []
        while index is not None:
            row = mark(index)
            if any(target is not None for slot, target in enumerate(row) if slot != c1.NEXT):
                raise ValueError("incorrect word")
            word.append(raw.labels[index])
            index = row[c1.NEXT]
        return _word_value(tuple(word))

    try:
        return read(raw.entries[0], prompt)
    except (ValueError, RecursionError):
        return None


def _any_prompt(*_givens: Value) -> bool:
    return True


@dataclass(frozen=True, slots=True)
class Family:
    name: str
    unit: int
    tag: int
    inputs: tuple[Check, ...]
    output_kind: str
    output: Check
    relation: Callable[..., bool]
    seed: tuple[Arguments, ...]
    held: tuple[Arguments, ...]
    promise: Callable[..., bool] = _any_prompt

    @property
    def arity(self) -> int:
        return len(self.inputs)

    def raw(self, *givens: Value) -> c1.Incidence:
        if not self._valid(givens):
            raise ValueError(f"givens outside the {self.name} prompt domain")
        return render(Form(self.tag, givens))

    def _valid(self, givens: Arguments) -> bool:
        return (len(givens) == self.arity
                and all(check(value) for check, value in zip(self.inputs, givens))
                and self.promise(*givens))

    def _givens(self, raw: c1.Incidence) -> Arguments | None:
        form = _read(raw, (self.tag, self.arity))
        if isinstance(form, Form) and self._valid(form.fields):
            return form.fields
        return None

    def eligible(self, raw: c1.Incidence) -> bool:
        return self._givens(raw) is not None

    def accepts(self, raw: c1.Incidence, answer: c1.Incidence | c1.Word | None) -> bool:
        givens = self._givens(raw)
        if givens is None or answer is None:
            return False
        result = _read(answer) if isinstance(answer, c1.Incidence) else _word_value(answer)
        return result is not None and self.output(result) and self.relation(*givens, result)


def _number(value: Value) -> bool:
    return type(value) is int and value >= 0


def _within(lo: int, hi: int) -> Check:
    return lambda value: _number(value) and lo <= value <= hi


_whole = _within(0, 9_999_999)
_digit = _within(0, 9)
_positive_digit = _within(1, 9)
_positive_small = _within(1, 100)


def _has_fields(value: Value, tag: int, *checks: Check) -> bool:
    return (isinstance(value, Form) and value.tag == tag
            and len(checks) == len(value.fields)
            and all(check(field) for check, field in zip(checks, value.fields)))


def _expanded(tens: int, ones: int) -> Form:
    return Form(EXPR_ADD, (Form(EXPR_MUL, (tens, 10)), ones))


def _expanded_valid(value: Value) -> bool:
    return _has_fields(value, EXPR_ADD, lambda term: _has_fields(
        term, EXPR_MUL, _positive_digit, lambda base: base == 10), _digit)


def _product_term(value: Value) -> bool:
    return _has_fields(value, EXPR_MUL, _whole, _whole)


def _mixed_expression_valid(value: Value) -> bool:
    def operand(term: Value) -> bool:
        return _whole(term) or _product_term(term)

    return (_has_fields(value, EXPR_ADD, operand, operand)
            and any(_product_term(term) for term in value.fields))


def _expression_value(expression: Value) -> int:
    if type(expression) is int:
        return expression
    left, right = map(_expression_value, expression.fields)
    return left + right if expression.tag == EXPR_ADD else left * right


def _counts_valid(value: Value) -> bool:
    return _has_fields(value, COUNTS, _number, _number)


def _pair_valid(value: Value) -> bool:
    return _has_fields(value, PAIR, _number, _number)


def _fraction(numerator: int, denominator: int) -> Form:
    return Form(FRACTION, (numerator, denominator))


def _fraction_valid(value: Value) -> bool:
    return (_has_fields(value, FRACTION, _number, _number) and value.fields[1] > 0)


def _small_fraction(value: Value) -> bool:
    return _fraction_valid(value) and all(field <= 1_000 for field in value.fields)


def _mixed(whole: int, numerator: int, denominator: int) -> Form:
    return Form(MIXED, (whole, numerator, denominator))


def _mixed_valid(value: Value) -> bool:
    return (_has_fields(value, MIXED, _number, _number, _number)
            and value.fields[1] < value.fields[2])


def _small_mixed(value: Value) -> bool:
    return _mixed_valid(value) and all(field <= 100 for field in value.fields)


def _fixed_valid(value: Value) -> bool:
    return (isinstance(value, tuple) and len(value) in (3, 4)
            and value[:2] == (0, POINT) and all(_digit(digit) for digit in value[2:]))


def _fixed_fraction(value: Value) -> bool:
    return _fraction_valid(value) and value.fields[0] < value.fields[1] in (10, 100)


def _fixed_matches(fraction: Form, decimal: c1.Word) -> bool:
    digits = decimal[2:]
    numerator = sum(digit * 10 ** i for i, digit in enumerate(reversed(digits)))
    fraction_numerator, denominator = fraction.fields
    return fraction_numerator * 10 ** len(digits) == numerator * denominator


def _divides(divisor: int, value: int) -> bool:
    return divisor > 0 and value % divisor == 0


def _prime(value: int) -> bool:
    return value >= 2 and all(not _divides(d, value) for d in range(2, value))


def _sequence(value: Value) -> tuple[int, ...] | None:
    items = []
    while _has_fields(value, CONS, _number, lambda tail: isinstance(tail, Form)):
        item, value = value.fields
        items.append(item)
    return tuple(items) if value == Form(NIL, ()) else None


def _list_valid(value: Value) -> bool:
    return _sequence(value) is not None


def _enumerates(answer: Form, bound: int, member: Callable[[int], bool]) -> bool:
    items = _sequence(answer)
    return (all(1 <= item <= bound for item in items)
            and all(left < right for left, right in zip(items, items[1:]))
            and all((n in items) == member(n) for n in range(1, bound + 1)))


def _gcf(x: int, y: int, answer: int) -> bool:
    return (_divides(answer, x) and _divides(answer, y)
            and all(not (_divides(d, x) and _divides(d, y))
                    for d in range(answer + 1, min(x, y) + 1)))


def _lcm(x: int, y: int, answer: int) -> bool:
    return (0 < answer <= x * y and _divides(x, answer) and _divides(y, answer)
            and all(not (_divides(x, m) and _divides(y, m)) for m in range(1, answer)))


def _regroup(original: Form, answer: Form) -> bool:
    tens, ones = original.fields
    new_tens, new_ones = answer.fields
    return new_tens + 1 == tens and 10 * new_tens + new_ones == 10 * tens + ones


def _remainder(total: int, divisor: int, answer: Form) -> bool:
    quotient, remainder = answer.fields
    return total == divisor * quotient + remainder and remainder < divisor


def _fraction_sum(x: Form, y: Form, answer: Form) -> bool:
    return answer.fields == (x.fields[0] + y.fields[0], x.fields[1])


def _fraction_product(fraction: Form, multiplier: int, answer: Form) -> bool:
    numerator, denominator = fraction.fields
    return answer.fields == (numerator * multiplier, denominator)


def _same_mixed(mixed: Form, fraction: Form) -> bool:
    whole, numerator, denominator = mixed.fields
    return fraction.fields == (whole * denominator + numerator, denominator)


def _reduced(original: Form, answer: Form) -> bool:
    x, y = original.fields
    a, b = answer.fields
    return (b <= y and a * y == b * x
            and all(not (_divides(d, a) and _divides(d, b)) for d in range(2, b + 1)))


def _product(x: int, y: int, answer: int) -> bool:
    return x * y == answer


def _sum(x: int, y: int, answer: int) -> bool:
    return x + y == answer


def _comparison(x: int, y: int, answer: c1.Word) -> bool:
    return answer == ((LESS,) if x < y else (GREATER,) if x > y else (EQUAL,))


def _decision(answer: Value) -> bool:
    return isinstance(answer, tuple) and c1.decision_value(answer) is not None


_pair = (_whole, _whole)
_small_pair = (_positive_small, _positive_small)
_add_seed = ((7, 8), (19, 1), (29, 1), (39, 1), (23, 14), (47, 58))
_add_held = ((199, 1), (127, 85), (9_999_999, 1), (675_432, 1_284_567))
_mul_seed = ((3, 4), (6, 7), (12, 3), (23, 4), (12, 13))
_mul_held = ((24, 17), (103, 9), (419, 27), (9_999, 9))
_prime_seed = tuple((n,) for n in range(101))
_prime_extension = tuple((n,) for n in range(101, 121))

FAMILIES = (
    Family("mixed_expression", 1, EVALUATE, (_mixed_expression_valid,), "number",
           _number, lambda term, answer: _expression_value(term) == answer,
           ((Form(EXPR_ADD, (2, Form(EXPR_MUL, (3, 4)))),),
            (Form(EXPR_ADD, (Form(EXPR_MUL, (3, 5)), 2)),)),
           ((Form(EXPR_ADD, (Form(EXPR_MUL, (2, 6)), Form(EXPR_MUL, (3, 4)))),),)),
    Family("multiplicative_comparison", 1, MULTIPLICATIVE_COMPARISON, _pair, "number",
           _number, lambda base, target, factor: base * factor == target,
           ((3, 12), (7, 21), (5, 5)), ((11, 121), (17, 1_700)), _divides),
    Family("standard_to_expanded", 2, EXPAND, (_within(10, 99),), "expanded",
           _expanded_valid, lambda number, answer: _expression_value(answer) == number,
           ((34,), (21,)), ((90,), (67,))),
    Family("expanded_to_standard", 2, CONTRACT, (_expanded_valid,), "number",
           _number, lambda expression, answer: _expression_value(expression) == answer,
           ((_expanded(3, 4),), (_expanded(2, 1),)),
           ((_expanded(9, 0),), (_expanded(6, 7),))),
    Family("regroup", 2, REGROUP, (lambda value: _has_fields(value, COUNTS, _positive_digit, _digit),),
           "counts", _counts_valid, _regroup,
           ((Form(COUNTS, (3, 4)),), (Form(COUNTS, (2, 1)),)),
           ((Form(COUNTS, (5, 9)),), (Form(COUNTS, (1, 0)),))),
    Family("compare", 2, COMPARE, _pair, "order",
           lambda value: value in ((LESS,), (EQUAL,), (GREATER,)), _comparison,
           ((19, 20), (34, 43), (21, 21), (9, 7), (29, 10)),
           ((99, 100), (9_999_999, 9_999_999), (307, 301))),
    Family("round10", 2, ROUND10, (_whole,), "number", _number,
           lambda n, answer: answer % 10 == 0 and answer - 5 <= n < answer + 5,
           ((14,), (15,), (99,), (80,)), ((9_999_995,), (905,), (0,))),
    Family("add", 3, ADD_TAG, _pair, "number", _number, _sum, _add_seed, _add_held),
    Family("missing_addend", 3, MISSING_TAG, _pair, "number",
           _number, lambda x, z, y: _sum(x, y, z),
           ((7, 15), (47, 105), (19, 20)), ((127, 212), (1, 1_000_000)), lambda x, z: x <= z),
    Family("subtract", 3, SUBTRACT_TAG, _pair, "number",
           _number, lambda z, y, x: _sum(x, y, z),
           ((15, 7), (42, 18), (23, 23)), ((212, 85), (1_000_000, 1)), lambda z, y: y <= z),
    Family("times10", 4, MUL_TAG, (_whole, lambda factor: factor == 10), "number",
           _number, _product, ((23, 10), (8, 10)), ((380, 10), (9_999, 10))),
    Family("times100", 4, MUL_TAG, (_whole, lambda factor: factor == 100), "number",
           _number, _product, ((4, 100), (23, 100)), ((999, 100), (9_999, 100))),
    Family("multiply", 4, MUL_TAG, _pair, "number", _number, _product, _mul_seed, _mul_held),
    Family("prime100", 4, c1.PRIME_TAG, (_within(0, 100),), "decision",
           _decision,
           lambda n, answer: c1.decision_value(answer) == _prime(n), _prime_seed, ()),
    Family("prime120", 4, c1.PRIME_TAG, (_within(0, 120),), "decision",
           _decision,
           lambda n, answer: c1.decision_value(answer) == _prime(n), _prime_seed, _prime_extension),
    Family("primes_up_to", 4, PRIMES_UP_TO, (_within(0, 100),), "list", _list_valid,
           lambda bound, answer: _enumerates(answer, bound, _prime), ((1,), (30,)), ((100,),)),
    Family("divisors", 4, DIVISORS, (_positive_small,), "list", _list_valid,
           lambda n, answer: _enumerates(answer, n, lambda d: _divides(d, n)),
           ((1,), (12,), (25,)), ((97,), (100,))),
    Family("gcf", 4, GCF, _small_pair, "number",
           _number, _gcf, ((12, 18), (5, 7), (24, 24)), ((45, 75), (84, 98))),
    Family("lcm", 4, LCM, _small_pair, "number",
           _number, _lcm, ((4, 6), (5, 7), (8, 8)), ((75, 100), (97, 98))),
    Family("exact_divide", 5, EXACT_DIVIDE, _pair, "number",
           _number, lambda y, z, x: _product(y, x, z),
           ((3, 12), (7, 84), (8, 0)), ((8, 120), (97, 1_164)), _divides),
    Family("divide_remainder", 5, DIVIDE_REMAINDER, _pair, "pair",
           _pair_valid, _remainder, ((14, 3), (12, 3), (3, 5)),
           ((149, 12), (0, 4)), lambda _total, divisor: divisor > 0),
    Family("fraction_add", 6, FRACTION_ADD, (_small_fraction, _small_fraction), "fraction",
           _fraction_valid, _fraction_sum,
           ((_fraction(2, 5), _fraction(1, 5)), (_fraction(3, 7), _fraction(2, 7))),
           ((_fraction(7, 15), _fraction(8, 15)),), lambda x, y: x.fields[1] == y.fields[1]),
    Family("fraction_times_whole", 6, FRACTION_TIMES_WHOLE, (_small_fraction, _whole), "fraction",
           _fraction_valid, _fraction_product,
           ((_fraction(2, 5), 3), (_fraction(1, 7), 2)),
           ((_fraction(3, 7), 4), (_fraction(5, 6), 11))),
    Family("mixed_to_improper", 6, MIXED_TO_IMPROPER, (_small_mixed,), "fraction",
           _fraction_valid, _same_mixed, ((_mixed(1, 2, 5),),), ((_mixed(4, 3, 7),),)),
    Family("improper_to_mixed", 6, IMPROPER_TO_MIXED, (_small_fraction,), "mixed",
           _mixed_valid, lambda fraction, mixed: _same_mixed(mixed, fraction),
           ((_fraction(7, 5),),), ((_fraction(23, 6),), (_fraction(10, 5),)),
           lambda fraction: fraction.fields[0] >= fraction.fields[1]),
    Family("reduce_fraction", 6, REDUCE, (_small_fraction,), "fraction",
           _fraction_valid, _reduced, ((_fraction(6, 8),), (_fraction(11, 13),)),
           ((_fraction(42, 70),), (_fraction(0, 12),))),
    Family("fraction_to_decimal", 6, FRACTION_TO_DECIMAL, (_fixed_fraction,), "decimal",
           _fixed_valid, _fixed_matches, ((_fraction(3, 10),), (_fraction(7, 10),)),
           ((_fraction(37, 100),), (_fraction(5, 100),))),
    Family("decimal_to_fraction", 6, DECIMAL_TO_FRACTION, (_fixed_valid,), "fraction",
           _fixed_fraction, lambda decimal, fraction: _fixed_matches(fraction, decimal),
           (((0, POINT, 3),), ((0, POINT, 7),)), (((0, POINT, 3, 7),), ((0, POINT, 0, 5),))),
    Family("m_to_cm", 7, M_TO_CM, (_whole,), "number", _number,
           lambda m, cm: 100 * m == cm, ((1,), (3,)), ((12,), (105,))),
    Family("hr_to_min", 7, HR_TO_MIN, (_whole,), "number", _number,
           lambda hr, minute: 60 * hr == minute, ((1,), (2,)), ((12,), (36,))),
    Family("angle_add", 7, ADD_TAG, (_within(0, 360), _within(0, 360)), "number", _number,
           _sum, ((35, 55), (20, 30)), ((125, 55), (179, 181)), lambda x, y: x + y <= 360),
)

BY_NAME = {family.name: family for family in FAMILIES}
