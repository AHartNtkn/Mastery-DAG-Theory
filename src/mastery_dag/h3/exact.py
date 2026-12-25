"""Canonical sums of repetition weights and directed dyadic comparisons."""

from collections import defaultdict
from contextlib import nullcontext
from fractions import Fraction
from functools import lru_cache
from math import isqrt


def phase(check, name):
    budget = getattr(check, "__self__", None)
    return budget.phase(name) if hasattr(budget, "phase") else nullcontext()


@lru_cache(maxsize=8192)
def rank_factor(rank, p, q):
    if not p:
        return 1, Fraction(1)
    if q >= rank.bit_length():
        return rank, Fraction(1)
    remaining = rank
    divisor = 1
    prime = 2
    while prime * prime <= remaining:
        count = 0
        while remaining % prime == 0:
            remaining //= prime
            count += 1
        divisor *= prime ** (count // q)
        prime += 1
    return rank // divisor ** q, Fraction(1, divisor ** p)


def ceil_div(a, b):
    return -(-a // b)


@lru_cache(maxsize=8192)
def interval(rank, alpha, bits):
    if rank == 1 or not alpha:
        return Fraction(1), Fraction(1)
    scale = 1 << (2 * bits)
    low, high = scale // rank, ceil_div(scale, rank)
    lower = upper = scale
    remainder = alpha.numerator
    for _ in range(bits):
        low = isqrt(low * scale)
        high = 1 + isqrt(high * scale - 1)
        bit, remainder = divmod(2 * remainder, alpha.denominator)
        if bit:
            lower = lower * low // scale
            upper = ceil_div(upper * high, scale)
    if remainder:
        lower = lower * low // scale
    return Fraction(lower, scale), Fraction(upper, scale)


@lru_cache(maxsize=256)
def rank_range(alpha, start, length):
    return Sums(alpha, lambda: None).ranks((rank, 1) for rank in range(start + 1, start + length + 1))


class Sums:
    def __init__(self, alpha, check):
        self.alpha = alpha
        self.check = check

    def __call__(self, value=0):
        return ((1, Fraction(value)),) if value else ()

    def ranks(self, terms):
        p, q = self.alpha.as_integer_ratio()
        merged = defaultdict(Fraction)
        for rank, coefficient in terms:
            root, factor = rank_factor(rank, p, q)
            merged[root] += coefficient * factor
        return tuple(sorted((rank, c) for rank, c in merged.items() if c))

    def rank_range(self, start, length, weight):
        if not self.alpha:
            return self(length * weight)
        self.check()
        if length > 256:
            return self.ranks((rank, weight) for rank in range(start + 1, start + length + 1))
        return self.scale(rank_range(self.alpha, start, length), weight)

    @staticmethod
    def add(*sums):
        merged = defaultdict(Fraction)
        for terms in sums:
            for rank, coefficient in terms:
                merged[rank] += coefficient
        return tuple(sorted((rank, c) for rank, c in merged.items() if c))

    @staticmethod
    def scale(terms, factor):
        return tuple((k, c * factor) for k, c in terms) if factor else ()

    def sub(self, a, b):
        return self.add(a, self.scale(b, -1))

    def bounds(self, terms, bits):
        lower = upper = Fraction()
        for rank, coefficient in terms:
            low, high = interval(rank, self.alpha, bits)
            if coefficient < 0:
                low, high = high, low
            lower += low * coefficient
            upper += high * coefficient
        return lower, upper

    def sign(self, terms):
        if not terms:
            return 0
        if all(c > 0 for _, c in terms):
            return 1
        if all(c < 0 for _, c in terms):
            return -1
        bits = 8
        while True:
            self.check()
            low, high = self.bounds(terms, bits)
            if low > 0:
                return 1
            if high < 0:
                return -1
            bits *= 2

    def cmp(self, a, b):
        return self.sign(self.sub(a, b))

    def excess(self, terms, threshold):
        difference = self.sub(terms, self(threshold))
        return difference if self.sign(difference) > 0 else ()

    def floor(self, terms):
        if not terms or terms[0][0] == 1 and len(terms) == 1:
            return terms[0][1] if terms else Fraction()
        lower, _ = self.bounds(terms, 32)
        return max(Fraction(), Fraction(lower * (1 << 32) // 1, 1 << 32))


def rational(value):
    return value.numerator, value.denominator


def encode_sum(terms):
    return tuple((rank, 2 * c.numerator if c >= 0 else -2 * c.numerator - 1,
                  c.denominator) for rank, c in terms)

def type_exact_equal(left, right):
    """Prevent Python numeric equality from treating booleans as record integers."""
    if type(left) is not type(right):
        return False
    if type(left) is tuple:
        return len(left) == len(right) and all(type_exact_equal(a, b) for a, b in zip(left, right))
    return left == right

