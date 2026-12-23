"""Bare symbolic Grade 4 relations and finite deployment strata.

The strata select public givens. The acceptance predicates are offline and
independent of every executable route and stage proposed for those givens.
"""

from dataclasses import dataclass

from ..c123 import c1, grade4_c1 as base

(
    EXPR_DIV, EVALUATE_DIV, PATTERN_ADD, PATTERN_MUL, PATTERN_RECOGNIZE,
    DIGIT_VALUE, EXPAND_3DIGIT, CONTRACT_3DIGIT, REGROUP_HUNDREDS, ROUND100, ROUND1000,
    ADD_THREE, ESTIMATE_ADD, ESTIMATE_SUB, IS_FACTOR, IS_MULTIPLE,
    MULTIPLES_LIST, ESTIMATE_MUL, TRAILING_ZERO_FORM,
    REMAINDER_ONLY, DIV_BY_10, DIV_BY_100, DIV_BY_1000, ESTIMATE_DIV,
    IS_IMPROPER, SCALE_EQUIVALENT_FRACTION, LEAST_COMMON_DENOMINATOR,
    FRACTION_COMPARE, FRACTION_COMPARE_HALF, FRACTION_COMPARE_UNIT,
    FRACTION_SUB, FRACTION_DECOMPOSE, MIXED_ADD, MIXED_SUB, FRACTION_TIMES_WHOLE_REDUCED,
    DECIMAL_COMPARE, MIXED_TO_DECIMAL, DECIMAL_TO_MIXED, DECIMAL_FRACTION_ADD,
    KM_TO_M, FT_TO_IN, YD_TO_FT, KG_TO_G, LB_TO_OZ, L_TO_ML, MIN_TO_SEC, DAY_TO_HR,
    ANGLE_MISSING, ANGLE_CLASSIFY_SPECIAL, ANGLE_CLASSIFY_RANGE, RECT_PERIMETER, RECT_AREA,
) = range(62, 114)
(
    ZERO_ANGLE, ACUTE, RIGHT, OBTUSE, STRAIGHT, REFLEX, FULL_TURN,
    ARITHMETIC_PATTERN, GEOMETRIC_PATTERN,
) = ((label,) for label in range(115, 124))

Form = base.Form
fraction = base._fraction
mixed = base._mixed
whole = base._whole
positive = base._within(1, 9_999_999)
small = base._positive_small
number = base._number
number_pair = (whole, whole)
fraction_pair = (base._small_fraction, base._small_fraction)
order_symbols = ((base.LESS,), (base.EQUAL,), (base.GREATER,))


def _order(value):
    return value in order_symbols


def _decision(answer, truth):
    return c1.decision_value(answer) == truth


def _unsigned_difference(a, b, answer):
    return a == b + answer


def _binary(tag, left, right):
    return Form(tag, (left, right))


def _unary(*values):
    return tuple((value,) for value in values)


def _case(name, unit, tag, inputs, output_kind, output, relation, strata,
          *, promise=base._any_prompt, family_type=base.Family):
    seed, *held = strata.values()
    family = family_type(name, unit, tag, inputs, output_kind, output, relation,
                         seed, tuple(row for block in held for row in block), promise)
    return family, strata


def _numeric(name, unit, tag, inputs, relation, strata, **kwargs):
    return _case(name, unit, tag, inputs, "number", number, relation, strata, **kwargs)


def _evaluate(term):
    if whole(term):
        return term
    if not isinstance(term, Form) or len(term.fields) != 2:
        return None
    left, right = map(_evaluate, term.fields)
    if left is None or right is None:
        return None
    if term.tag == base.EXPR_MUL:
        return left * right
    if term.tag == EXPR_DIV and right > 0 and left % right == 0:
        return left // right
    return None


def _mixed_expression(term):
    if not isinstance(term, Form) or term.tag not in (EXPR_DIV, base.EXPR_MUL):
        return False
    opposite = base.EXPR_MUL if term.tag == EXPR_DIV else EXPR_DIV
    return (
        all(whole(field) or base._has_fields(field, opposite, whole, whole)
            or base._has_fields(field, term.tag, whole, whole) for field in term.fields)
        and any(base._has_fields(field, opposite, whole, whole) for field in term.fields)
        and _evaluate(term) is not None
    )


@dataclass(frozen=True, slots=True)
class _ExpressionFamily(base.Family):
    def _givens(self, raw):
        if raw.vocabulary != c1.PUBLIC or raw.labels[raw.entries[0]] != self.tag:
            return None
        seen = set()

        def read(node, depth):
            if node is None or node in seen:
                raise ValueError("missing or reused expression occurrence")
            tag = raw.labels[node]
            if tag not in (self.tag, base.EXPR_MUL, EXPR_DIV):
                word = c1._chain_nodes(raw, node, c1.NEXT, seen)
                value = c1.DECIMAL.value(word)
                if value is None:
                    raise ValueError("invalid expression leaf")
                return value
            slots = (0,) if depth == 0 else c1.FIELD_SLOTS
            if depth > 2 or (depth > 0 and tag == self.tag):
                raise ValueError("expression outside the public grammar")
            seen.add(node)
            links = raw.links[node]
            if any((neighbor is not None) != (slot in slots)
                   for slot, neighbor in enumerate(links)):
                raise ValueError("invalid expression fields")
            return Form(tag, tuple(read(links[slot], depth + 1) for slot in slots))

        try:
            fields = read(raw.entries[0], 0).fields
        except ValueError:
            return None
        return fields if self._valid(fields) else None


def _m(left, right):
    return _binary(base.EXPR_MUL, left, right)


def _q(dividend, divisor):
    return _binary(EXPR_DIV, dividend, divisor)


def _pattern(a, b, c):
    if b - a == c - b > 0:
        return ARITHMETIC_PATTERN
    if a > 0 and b > a and b % a == 0 and b * b == a * c:
        return GEOMETRIC_PATTERN
    return None


def _expanded(hundreds, tens, ones):
    return _binary(base.EXPR_ADD, _m(hundreds, 100), base._expanded(tens, ones))


def _expanded_valid(value):
    return base._has_fields(
        value, base.EXPR_ADD,
        lambda term: base._has_fields(term, base.EXPR_MUL, base._positive_digit,
                                      lambda place: place == 100),
        lambda suffix: base._has_fields(
            suffix, base.EXPR_ADD,
            lambda term: base._has_fields(term, base.EXPR_MUL, base._digit,
                                          lambda place: place == 10),
            base._digit,
        ),
    )


def _counts(hundreds, tens, ones):
    return _binary(base.COUNTS, hundreds, _binary(base.COUNTS, tens, ones))


def _counts_valid(value):
    return base._has_fields(value, base.COUNTS, number, base._counts_valid)


def _canonical_counts(value):
    return base._has_fields(
        value, base.COUNTS, base._positive_digit,
        lambda suffix: base._has_fields(suffix, base.COUNTS, base._digit, base._digit),
    )


def _regroup_hundreds(original, answer):
    hundreds, suffix = original.fields
    tens, ones = suffix.fields
    return answer == _counts(hundreds - 1, tens + 10, ones)


def _round(number, place):
    return ((number + place // 2) // place) * place


def _round_relation(place):
    return lambda value, answer: answer % place == 0 and (
        answer - place // 2 <= value < answer + place // 2
    )


def _rounded_family(name, tag, place, strata):
    return _numeric(name, 2, tag, (whole,), _round_relation(place),
                    {label: _unary(*values) for label, values in strata.items()})


def _fixed_scale(name, unit, tag, factor, strata):
    return _numeric(name, unit, tag, (whole,), lambda value, answer: answer == factor * value,
                    {label: _unary(*values) for label, values in strata.items()})


def _fixed_exact_division(name, tag, divisor, strata):
    return _numeric(name, 5, tag, (whole,), lambda value, answer: divisor * answer == value,
                    {label: _unary(*values) for label, values in strata.items()},
                    promise=lambda value: value % divisor == 0)


def _trailing_zero_form(value, answer):
    significant, power = answer.fields
    return (significant > 0 and significant % 10 != 0 and significant * power == value
            and power in tuple(10 ** exponent for exponent in range(7)))


def _same_denominator(left, right):
    return left.fields[1] == right.fields[1]


def _scale_fraction(value, denominator, answer):
    numerator, old_denominator = value.fields
    return (answer.fields[1] == denominator
            and answer.fields[0] * old_denominator == numerator * denominator)


def _compare_fractions(left, right, answer):
    a, b = left.fields
    c, d = right.fields
    return base._comparison(a * d, c * b, answer)


def _mixed_numerator(value):
    integer, numerator, denominator = value.fields
    return integer * denominator + numerator


def _fraction_subtract(left, right, answer):
    numerator, denominator = answer.fields
    return denominator == left.fields[1] and numerator + right.fields[0] == left.fields[0]


def _decomposition(left, answer):
    first, second = answer.fields
    return (first.fields[1] == second.fields[1] == left.fields[1]
            and 0 < first.fields[0] <= second.fields[0]
            and first.fields[0] + second.fields[0] == left.fields[0])


def _mixed_arithmetic(left, right, answer, *, subtract=False):
    a, b, result = map(_mixed_numerator, (left, right, answer))
    return answer.fields[2] == left.fields[2] and a == (result + b if subtract else result - b)


def _fraction_product_reduced(value, multiplier, answer):
    numerator, denominator = value.fields
    return base._reduced(fraction(numerator * multiplier, denominator), answer)


def _decimal(integer, *digits):
    return (*c1.DECIMAL.word(integer), base.POINT, *digits)


def _fixed_parts(decimal):
    if not isinstance(decimal, tuple) or decimal.count(base.POINT) != 1:
        return None
    point = decimal.index(base.POINT)
    left, right = decimal[:point], decimal[point + 1:]
    integer = c1.DECIMAL.value(left)
    if integer is None or len(right) not in (1, 2) or not all(map(base._digit, right)):
        return None
    denominator = 10 ** len(right)
    numerator = sum(digit * 10 ** i for i, digit in enumerate(reversed(right)))
    return integer, numerator, denominator


def _fixed(value):
    return _fixed_parts(value) is not None


def _compare_decimals(left, right, answer):
    a, b, c = _fixed_parts(left)
    x, y, z = _fixed_parts(right)
    return base._comparison((a * c + b) * z, (x * z + y) * c, answer)


def _mixed_to_decimal(value, answer):
    whole_part, numerator, denominator = _fixed_parts(answer)
    integer, part, divisor = value.fields
    return integer == whole_part and part * denominator == numerator * divisor


def _decimal_fraction_add(left, right, answer):
    a, b = left.fields
    c, d = right.fields
    n, scale = answer.fields
    return scale == max(b, d) and n * b * d == scale * (a * d + b * c)


def _special_angle(angle):
    return {0: ZERO_ANGLE, 90: RIGHT, 180: STRAIGHT, 360: FULL_TURN}.get(angle)


def _angle_range(angle):
    return (ACUTE if angle < 90 else RIGHT if angle == 90 else
            OBTUSE if angle < 180 else STRAIGHT if angle == 180 else REFLEX)


def _estimate_dividend(dividend, divisor, place):
    return _round(dividend, place) % divisor == 0


NEW_CASES = (
    _numeric("mixed_expr_div", 1, EVALUATE_DIV, (_mixed_expression,),
             lambda term, answer: _evaluate(term) == answer, {
                 "division within product": _unary(_m(_q(24, 3), 2), _m(4, _q(45, 9)),
                                                  _m(_q(56, 7), _q(16, 4))),
                 "product within division": _unary(_q(_m(7, 8), 4), _q(72, _m(3, 4)),
                                                  _q(_m(16, 15), _m(2, 5))),
             }, family_type=_ExpressionFamily),
    _numeric("pattern_add", 1, PATTERN_ADD, (whole, positive), base._sum, {
        "steps": ((7, 3), (12, 7), (0, 4)), "carry": ((19, 4), (96, 15), (995, 9)),
    }),
    _numeric("pattern_mul", 1, PATTERN_MUL, (whole, base._within(2, 100)), base._product, {
        "small factors": ((4, 2), (5, 3), (7, 4)), "wider products": ((0, 7), (11, 12), (23, 5)),
    }),
    _case("pattern_recognize", 1, PATTERN_RECOGNIZE, (whole,) * 3, "pattern class",
          lambda answer: answer in (ARITHMETIC_PATTERN, GEOMETRIC_PATTERN),
          lambda a, b, c, answer: _pattern(a, b, c) == answer, {
              "arithmetic": ((2, 5, 8), (12, 19, 26), (0, 4, 8), (7, 14, 21)),
              "geometric": ((2, 6, 18), (3, 12, 48), (1, 2, 4), (1, 5, 25)),
          }, promise=lambda a, b, c: _pattern(a, b, c) is not None),
    _numeric("digit_value", 2, DIGIT_VALUE,
             (whole, lambda place: place in tuple(10 ** i for i in range(7))),
             lambda value, place, answer: value // place % 10 * place == answer, {
                 "at most four digits": ((62, 1), (420, 10), (2053, 100), (5203, 1000)),
                 "up to seven digits": ((64_502, 10_000), (504_023, 100_000),
                                        (1_905_003, 1_000_000), (9_090_090, 1000)),
             }, promise=lambda value, place: value == 0 and place == 1 or place <= value),
    _case("expand_3digit", 2, EXPAND_3DIGIT, (base._within(100, 999),), "expanded",
          _expanded_valid, lambda value, answer: base._expression_value(answer) == value, {
              "all places": _unary(123, 351, 968), "zero places": _unary(104, 580, 900),
          }),
    _numeric("contract_3digit", 2, CONTRACT_3DIGIT, (_expanded_valid,),
             lambda term, answer: base._expression_value(term) == answer, {
                 "all places": _unary(_expanded(1, 2, 3), _expanded(5, 6, 7), _expanded(9, 3, 5)),
                 "zero places": _unary(_expanded(3, 0, 9), _expanded(4, 1, 0), _expanded(5, 0, 0)),
             }),
    _case("regroup_hundreds", 2, REGROUP_HUNDREDS, (_canonical_counts,), "counts",
          _counts_valid, _regroup_hundreds, {
              "standard groups": _unary(_counts(2, 5, 3), _counts(3, 7, 4), _counts(8, 3, 7)),
              "boundary groups": _unary(_counts(1, 2, 0), _counts(9, 0, 6), _counts(1, 9, 9)),
          }),
    _rounded_family("round100", ROUND100, 100, {
        "down": (0, 49, 249), "up": (50, 150, 271), "carry": (995, 9_951, 9_999_950),
    }),
    _rounded_family("round1000", ROUND1000, 1000, {
        "down": (0, 499, 3249), "up": (500, 1525, 3451), "carry": (9950, 99_500, 9_999_500),
    }),
    _numeric("add_three", 3, ADD_THREE, (whole,) * 3, lambda a, b, c, answer: a + b + c == answer, {
        "ordinary": ((12, 34, 56), (105, 23, 76), (242, 135, 612)),
        "carries": ((98, 57, 64), (999, 8, 7), (120_005, 10_440, 8_700_067)),
    }),
    _numeric("estimate_add", 3, ESTIMATE_ADD, (*number_pair, lambda p: p in (10, 100, 1000)),
             lambda a, b, place, answer: _round(a, place) + _round(b, place) == answer, {
                 "tens": ((24, 37, 10), (15, 45, 10)),
                 "hundreds": ((149, 254, 100), (949, 195, 100)),
                 "thousands": ((4000, 2499, 1000), (9950, 5500, 1000)),
             }),
    _numeric("estimate_sub", 3, ESTIMATE_SUB, (*number_pair, lambda p: p in (10, 100, 1000)),
             lambda a, b, place, answer: _round(a, place) - _round(b, place) == answer, {
                 "tens": ((74, 37, 10), (46, 45, 10)),
                 "hundreds": ((851, 244, 100), (949, 151, 100)),
                 "thousands": ((8400, 2499, 1000), (9950, 5500, 1000)),
             }, promise=lambda a, b, _place: a >= b),
    _numeric("times1000", 4, base.MUL_TAG, (whole, lambda value: value == 1000),
             base._product, {
                 "small": ((0, 1000), (3, 1000), (24, 1000)),
                 "trailing zeros and width": ((10, 1000), (405, 1000), (1200, 1000)),
             }),
    _case("is_factor", 4, IS_FACTOR, (positive, whole), "decision", base._decision,
          lambda d, n, answer: _decision(answer, n % d == 0), {
              "yes": ((1, 17), (3, 24), (12, 12), (5, 0)),
              "no": ((4, 21), (7, 6), (12, 50), (5, 23)),
          }),
    _case("is_multiple", 4, IS_MULTIPLE, (whole, positive), "decision", base._decision,
          lambda n, d, answer: _decision(answer, n % d == 0), {
              "yes": ((18, 1), (32, 4), (14, 14), (0, 5)),
              "no": ((21, 4), (6, 7), (50, 12), (23, 5)),
          }),
    _case("multiples_list", 4, MULTIPLES_LIST, (positive, base._within(1, 6)),
          "list", base._list_valid,
          lambda n, k, answer: base._sequence(answer) == tuple(n * i for i in range(1, k + 1)), {
              "short lists": ((4, 1), (11, 2), (7, 3)),
              "longer lists": ((8, 4), (24, 5), (3, 6)),
          }),
    _numeric("estimate_mul", 4, ESTIMATE_MUL, (*number_pair, lambda p: p in (10, 100, 1000)),
             lambda a, b, place, answer: _round(a, place) * _round(b, place) == answer, {
                 "tens": ((14, 37, 10), (25, 54, 10)),
                 "hundreds": ((149, 151, 100), (249, 451, 100)),
                 "thousands": ((499, 9000, 1000), (1500, 9499, 1000)),
             }),
    _case("trailing_zero_form", 4, TRAILING_ZERO_FORM, (positive,), "pair", base._pair_valid,
          _trailing_zero_form, {
              "no or one zero": _unary(12, 90, 410), "several zeros": _unary(2300, 5000, 9_010_000),
          }),
    _numeric("remainder_only", 5, REMAINDER_ONLY, (whole, positive),
             lambda n, d, answer: n % d == answer, {
                 "exact and smaller": ((0, 4), (3, 8), (42, 7)),
                 "nonzero remainders": ((14, 3), (87, 9), (149, 12), (1_001, 33)),
             }),
    _fixed_exact_division("div_by_10", DIV_BY_10, 10, {
        "small": (0, 10, 80), "wide and trailing zeros": (1230, 9000, 1_002_030),
    }),
    _fixed_exact_division("div_by_100", DIV_BY_100, 100, {
        "small": (0, 100, 800), "wide and trailing zeros": (12_300, 9000, 1_002_000),
    }),
    _fixed_exact_division("div_by_1000", DIV_BY_1000, 1000, {
        "small": (0, 1000, 8000), "wide and trailing zeros": (123_000, 90_000, 1_002_000),
    }),
    _numeric("estimate_div", 5, ESTIMATE_DIV, (whole, positive, lambda p: p in (10, 100, 1000)),
             lambda n, d, place, answer: _round(n, place) == d * answer, {
                 "tens": ((23, 4, 10), (56, 3, 10)),
                 "hundreds": ((149, 5, 100), (451, 25, 100)),
                 "thousands": ((2499, 8, 1000), (2981, 12, 1000)),
             }, promise=_estimate_dividend),
    _case("is_improper", 6, IS_IMPROPER, (base._small_fraction,), "decision", base._decision,
          lambda value, answer: _decision(answer, value.fields[0] >= value.fields[1]), {
              "proper": _unary(fraction(0, 4), fraction(1, 2), fraction(14, 15)),
              "at or above one": _unary(fraction(5, 5), fraction(7, 5), fraction(50, 3)),
          }),
    _case("scale_equivalent_fraction", 6, SCALE_EQUIVALENT_FRACTION,
          (base._small_fraction, base._within(1, 1000)), "fraction", base._fraction_valid,
          _scale_fraction, {
              "small scales": ((fraction(2, 3), 9), (fraction(1, 4), 8), (fraction(2, 5), 20)),
              "identity and wider scales": ((fraction(5, 8), 8), (fraction(0, 7), 42),
                                           (fraction(7, 9), 99)),
          }, promise=lambda value, denominator: denominator % value.fields[1] == 0),
    _numeric("least_common_denominator", 6, LEAST_COMMON_DENOMINATOR, (small, small), base._lcm, {
        "shared factors": ((4, 6), (15, 25), (18, 24)), "equal or coprime": ((8, 8), (5, 7), (11, 9)),
    }),
    _case("fraction_compare", 6, FRACTION_COMPARE, fraction_pair, "order", _order,
          _compare_fractions, {
              "equal values": ((fraction(1, 2), fraction(2, 4)), (fraction(0, 4), fraction(0, 7))),
              "unlike denominators": ((fraction(3, 5), fraction(7, 10)),
                                     (fraction(9, 10), fraction(5, 6)),
                                     (fraction(11, 12), fraction(7, 8)),
                                     (fraction(7, 12), fraction(2, 3))),
              "same denominator": ((fraction(1, 8), fraction(3, 8)),
                                   (fraction(7, 11), fraction(6, 11))),
          }),
    _case("fraction_compare_half", 6, FRACTION_COMPARE_HALF, (base._small_fraction,),
          "order", _order, lambda value, answer: _compare_fractions(value, fraction(1, 2), answer), {
              "below or equal": _unary(fraction(1, 3), fraction(2, 4), fraction(0, 5), fraction(7, 15)),
              "above": _unary(fraction(2, 3), fraction(4, 7), fraction(8, 15), fraction(13, 10)),
          }),
    _case("fraction_compare_unit", 6, FRACTION_COMPARE_UNIT, (base._small_fraction,),
          "order", _order, lambda value, answer: _compare_fractions(value, fraction(1, 1), answer), {
              "below or equal": _unary(fraction(2, 3), fraction(7, 9), fraction(5, 5)),
              "above": _unary(fraction(7, 6), fraction(15, 8), fraction(10, 5)),
          }),
    _case("fraction_sub", 6, FRACTION_SUB, fraction_pair, "fraction", base._fraction_valid,
          _fraction_subtract, {
              "ordinary": ((fraction(3, 5), fraction(1, 5)), (fraction(5, 7), fraction(2, 7)),
                           (fraction(7, 15), fraction(2, 15))),
              "exact cancellation or improper inputs":
                  ((fraction(4, 9), fraction(4, 9)), (fraction(9, 5), fraction(2, 5)),
                   (fraction(12, 7), fraction(9, 7))),
          }, promise=lambda left, right: _same_denominator(left, right)
          and left.fields[0] >= right.fields[0]),
    _case("fraction_decompose", 6, FRACTION_DECOMPOSE, (base._small_fraction,), "fraction pair",
          lambda answer: base._has_fields(answer, base.PAIR, base._fraction_valid, base._fraction_valid),
          _decomposition, {
              "proper": _unary(fraction(2, 5), fraction(3, 7), fraction(6, 7)),
              "at or above one": _unary(fraction(4, 4), fraction(7, 4), fraction(12, 9)),
          }, promise=lambda value: value.fields[0] >= 2),
    _case("mixed_add", 6, MIXED_ADD, (base._small_mixed,) * 2, "mixed", base._mixed_valid,
          _mixed_arithmetic, {
              "without carry": ((mixed(1, 1, 5), mixed(2, 2, 5)), (mixed(3, 0, 7), mixed(2, 2, 7)),
                                (mixed(7, 9, 19), mixed(4, 3, 19))),
              "with whole-number carry": ((mixed(2, 3, 5), mixed(4, 4, 5)),
                                          (mixed(3, 1, 3), mixed(5, 2, 3)),
                                          (mixed(9, 7, 11), mixed(8, 9, 11))),
          }, promise=lambda left, right: left.fields[2] == right.fields[2]),
    _case("mixed_sub", 6, MIXED_SUB, (base._small_mixed,) * 2, "mixed", base._mixed_valid,
          lambda left, right, answer: _mixed_arithmetic(left, right, answer, subtract=True), {
              "without borrowing": ((mixed(4, 3, 5), mixed(1, 2, 5)),
                                    (mixed(3, 2, 7), mixed(3, 2, 7)),
                                    (mixed(7, 9, 19), mixed(4, 3, 19))),
              "with borrowing": ((mixed(5, 1, 5), mixed(2, 3, 5)),
                                 (mixed(3, 0, 7), mixed(2, 6, 7)),
                                 (mixed(9, 7, 11), mixed(8, 9, 11))),
          }, promise=lambda left, right: left.fields[2] == right.fields[2]
          and _mixed_numerator(left) >= _mixed_numerator(right)),
    _case("fraction_times_whole_reduced", 6, FRACTION_TIMES_WHOLE_REDUCED,
          (base._small_fraction, whole), "fraction", base._fraction_valid, _fraction_product_reduced, {
              "no common factor or zero": ((fraction(3, 7), 2), (fraction(2, 9), 4), (fraction(7, 9), 0)),
              "simplification": ((fraction(3, 8), 4), (fraction(5, 6), 12), (fraction(8, 15), 9)),
          }),
    _case("decimal_compare", 6, DECIMAL_COMPARE, (_fixed, _fixed), "order", _order, _compare_decimals, {
        "different scales": ((_decimal(0, 2), _decimal(0, 1, 9)), (_decimal(0, 4), _decimal(0, 4, 1)),
                             (_decimal(3, 4), _decimal(3, 4, 0)), (_decimal(0, 1), _decimal(0, 0, 9))),
        "same scale": ((_decimal(0, 7, 2), _decimal(0, 7, 1)), (_decimal(2, 9, 9), _decimal(3, 0, 1)),
                       (_decimal(12, 0), _decimal(2, 9))),
    }),
    _case("mixed_to_decimal", 6, MIXED_TO_DECIMAL,
          (lambda value: base._small_mixed(value) and value.fields[2] in (10, 100),),
          "decimal", _fixed, _mixed_to_decimal, {
              "tenths": _unary(mixed(1, 3, 10), mixed(7, 9, 10), mixed(12, 0, 10)),
              "hundredths": _unary(mixed(2, 5, 100), mixed(15, 29, 100), mixed(8, 60, 100)),
          }),
    _case("decimal_to_mixed", 6, DECIMAL_TO_MIXED, (_fixed,), "mixed", base._mixed_valid,
          lambda decimal, answer: answer.fields == _fixed_parts(decimal), {
              "tenths": _unary(_decimal(1, 3), _decimal(7, 9), _decimal(12, 0)),
              "hundredths": _unary(_decimal(2, 0, 5), _decimal(15, 2, 9), _decimal(8, 6, 0)),
          }),
    _case("decimal_fraction_add", 6, DECIMAL_FRACTION_ADD, (base._fixed_fraction,) * 2,
          "fraction", base._fraction_valid, _decimal_fraction_add, {
              "tenths with hundredths": ((fraction(2, 10), fraction(35, 100)),
                                         (fraction(99, 100), fraction(4, 10)),
                                         (fraction(3, 10), fraction(6, 100))),
              "same denominator": ((fraction(3, 10), fraction(2, 10)),
                                   (fraction(30, 100), fraction(15, 100)),
                                   (fraction(5, 10), fraction(5, 10))),
          }),
    _fixed_scale("km_to_m", 7, KM_TO_M, 1000, {"small": (0, 1, 7), "wider": (12, 37, 205)}),
    _fixed_scale("ft_to_in", 7, FT_TO_IN, 12, {"small": (0, 1, 8), "wider": (12, 19, 105)}),
    _fixed_scale("yd_to_ft", 7, YD_TO_FT, 3, {"small": (0, 1, 7), "wider": (14, 36, 208)}),
    _fixed_scale("kg_to_g", 7, KG_TO_G, 1000, {"small": (0, 1, 9), "wider": (16, 83, 301)}),
    _fixed_scale("lb_to_oz", 7, LB_TO_OZ, 16, {"small": (0, 1, 7), "wider": (11, 15, 102)}),
    _fixed_scale("l_to_ml", 7, L_TO_ML, 1000, {"small": (0, 1, 6), "wider": (13, 98, 275)}),
    _fixed_scale("min_to_sec", 7, MIN_TO_SEC, 60, {"small": (0, 1, 7), "wider": (15, 51, 103)}),
    _fixed_scale("day_to_hr", 7, DAY_TO_HR, 24, {"small": (0, 1, 7), "wider": (12, 31, 105)}),
    _numeric("angle_missing", 7, ANGLE_MISSING, (base._within(0, 360),) * 2, _unsigned_difference, {
        "right or straight total": ((90, 32), (180, 61), (180, 179)),
        "another adjacent total": ((129, 38), (320, 148), (73, 73), (360, 0)),
    }, promise=lambda total, given: given <= total),
    _case("angle_classify_special", 7, ANGLE_CLASSIFY_SPECIAL,
          (lambda value: number(value) and _special_angle(value) is not None,),
          "angle class", lambda answer: answer in (ZERO_ANGLE, RIGHT, STRAIGHT, FULL_TURN),
          lambda angle, answer: _special_angle(angle) == answer, {
              "zero or full turn": _unary(0, 360), "quarter and half turns": _unary(90, 180),
          }),
    _case("angle_classify_range", 7, ANGLE_CLASSIFY_RANGE, (base._within(1, 359),),
          "angle class", lambda answer: answer in (ACUTE, RIGHT, OBTUSE, STRAIGHT, REFLEX),
          lambda angle, answer: _angle_range(angle) == answer, {
              "acute, right and obtuse": _unary(1, 45, 89, 90, 91, 135, 179),
              "straight and reflex": _unary(180, 181, 229, 270, 359),
          }),
    _numeric("rect_perimeter", 7, RECT_PERIMETER, (positive, positive),
             lambda length, width, answer: 2 * (length + width) == answer, {
                 "non-square rectangles": ((2, 3), (1, 7), (24, 5)),
                 "squares and wider lengths": ((4, 4), (12, 12), (29, 36)),
             }),
    _numeric("rect_area", 7, RECT_AREA, (positive, positive), base._product, {
        "non-square rectangles": ((2, 3), (1, 7), (24, 5)),
        "squares and wider lengths": ((4, 4), (12, 12), (29, 36)),
    }),
)

NEW_FAMILIES = tuple(family for family, _ in NEW_CASES)
FAMILIES = (*base.FAMILIES, *NEW_FAMILIES)
BY_NAME = {family.name: family for family in FAMILIES}


def new_workloads():
    """Return the new family names, stratum labels and disjoint rows."""
    return {family.name: dict(strata) for family, strata in NEW_CASES}
