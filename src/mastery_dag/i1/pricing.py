"""Project I1 dequeues and allocate preparation over the invocation tree."""

from collections import Counter, defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from typing import NamedTuple
from decimal import (
    MAX_EMAX, MIN_EMIN, Context, Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext,
)
from fractions import Fraction
from functools import lru_cache, total_ordering
from numbers import Rational

from .canonical import canonical_skill
from .codec import _decode
from .syntax import PublicSignature, ordinal, require

_PERCEPTUAL = ("LABEL", "LINK", "EMPTY_INSPECT", "END_INSPECT", "START",
               "MOVE", "SCAN_POSITION", "COMPARE_PAIR")
DEFAULT_WEIGHTS = {
    **dict.fromkeys(("ENTRY", "CALL", "SPLIT", "CONSTRUCTOR", "EQUAL", "LITERAL",
                     "IDENTITY", "TABLE", "ROW", "EMPTY_BUILD", "END_BUILD",
                     "SEEK", "SEEK_LINK"), Fraction(1)),
    **dict.fromkeys(_PERCEPTUAL, Fraction(1, 8)),
}


def _action(event):
    kind, mask = event.kind, event.mask
    if kind == "EMPTY":
        return "EMPTY_INSPECT" if mask else "EMPTY_BUILD"
    if kind in ("END_L", "END_R"):
        return "END_BUILD" if mask == 6 else "END_INSPECT"
    if kind in ("START_L", "START_R", "MOVE_L", "MOVE_R", "SEEK_L", "SEEK_R"):
        return kind[:-2]
    return kind


class Observation(NamedTuple):
    owner: int
    site: tuple[int, int, int]
    mask: int
    kind: str
    count: int = 1
    fact: tuple | None = None

    @property
    def event_class(self):
        return self.site, self.mask, self.kind


def project_events(events):
    """Yield homogeneous runs in the exact expansion order of I1 §5."""
    for event in events:
        yield Observation(event.owner, event.site, event.mask, _action(event))
        for row in event.matched:
            yield Observation(event.owner, event.site, event.mask, "ROW",
                              fact=(event.table_index, row))
        for kind, count in (("SCAN_POSITION", event.scan_positions),
                            ("COMPARE_PAIR", event.compare_pairs)):
            if count:
                yield Observation(event.owner, event.site, event.mask, kind, count)


def _rational(value, message):
    require(isinstance(value, (Rational, float)) and not isinstance(value, bool), message)
    try:
        return Fraction(value)
    except (OverflowError, ValueError) as error:
        raise ValueError(message) from error


def resolve_prices(pool, w_j=None):
    """Resolve weights for every observation class used by the pool."""
    weights = DEFAULT_WEIGHTS if w_j is None else w_j
    prices = {}
    entries = weights.items() if isinstance(weights, Mapping) else weights
    require(isinstance(weights, (Mapping, tuple, list)), "invalid price policy")
    for key, value in entries:
        require(key in DEFAULT_WEIGHTS and key not in prices, "unknown or duplicate price key")
        price = _rational(value, "price must be a finite rational")
        require(price > 0 and (key != "ROW" or price == 1), "invalid price")
        prices[key] = price
    ceiling = min((v for k, v in prices.items() if k not in _PERCEPTUAL), default=1)
    require(all(v < min(1, ceiling) for k, v in prices.items() if k in _PERCEPTUAL),
            "perceptual prices must be strictly below one and every deliberate price")
    for result in pool:
        _completed(result)
        require(all(item.kind in prices for item in project_events(result.events)),
                "missing observed price keys")
    return prices


def _completed(result):
    require(result.traced and result.status in ("success", "inconsistent", "stuck"),
            "pricing requires a completed traced run")


@lru_cache(maxsize=4096)
def _rank_term(alpha, rank):
    """Pull perfect qth powers out of a rank when alpha is p/q."""
    q = alpha.denominator
    if q >= rank.bit_length():
        return rank, Fraction(1)
    base, factor, prime = 1, 1, 2
    while prime * prime <= rank:
        exponent = 0
        while rank % prime == 0:
            rank //= prime
            exponent += 1
        whole, remainder = divmod(exponent, q)
        factor *= prime ** whole
        base *= prime ** remainder
        prime += 1
    return base * rank, Fraction(1, factor ** alpha.numerator)


def _load(alpha, terms):
    return RankedLoad(alpha, tuple(sorted(terms.items()))) if terms.keys() - {1} else Fraction(terms[1])


@total_ordering
@dataclass(frozen=True, slots=True, eq=False)
class RankedLoad:
    """A sum of rational coefficients times base**(-alpha), with reduced bases."""

    alpha: Fraction
    terms: tuple[tuple[int, Fraction], ...]

    def _other_terms(self, other):
        if isinstance(other, RankedLoad) and other.alpha == self.alpha:
            return dict(other.terms)
        if isinstance(other, Rational):
            return {1: Fraction(other)} if other else {}
        return NotImplemented

    def __eq__(self, other):
        terms = self._other_terms(other)
        return NotImplemented if terms is NotImplemented else dict(self.terms) == terms

    def __lt__(self, other):
        terms = self._other_terms(other)
        if terms is NotImplemented:
            return NotImplemented
        difference = Counter(dict(self.terms))
        difference.subtract(terms)
        if not any(value < 0 for value in difference.values()):
            return False
        if not any(value > 0 for value in difference.values()):
            return True
        # Distinct reduced radical monomials are linearly independent over Q.
        precision = 32
        while True:
            if self._bound(difference.items(), precision, True) < 0:
                return True
            if self._bound(difference.items(), precision, False) > 0:
                return False
            precision *= 2

    def _bound(self, terms, precision, upper):
        # Widen rounded ln and exp by one ulp and direct the rational operations.
        rounding = (ROUND_FLOOR, ROUND_CEILING)
        with localcontext(Context(prec=precision, Emax=MAX_EMAX, Emin=MIN_EMIN, traps=[])) as ctx:
            total = Decimal(0)
            for base, weight in terms:
                power = Decimal(1)
                if base != 1:
                    up = upper == (weight > 0)
                    log = Decimal(base).ln()
                    log = log.next_minus() if up else log.next_plus()
                    ctx.rounding = rounding[up]
                    power = ((-log * self.alpha.numerator) / self.alpha.denominator).exp()
                    power = power.next_plus() if up else power.next_minus()
                ctx.rounding = rounding[upper]
                total += Decimal(weight.numerator) * power / weight.denominator
            return total

    def __float__(self):
        return float(self._bound(self.terms, 32, True))


@lru_cache(maxsize=32)
def _definition_keys(context):
    _, (labels, absence, slots, _), image = context
    signature = PublicSignature((), labels, slots=slots, absence_label=absence)
    library = _decode(image, signature, rooted=True)
    return tuple(canonical_skill(library, i) for i in range(len(library.definitions)))


def _modes(result):
    definitions = _definition_keys(result.context)
    modes = {("def", call.definition, call.mask): ("def", definitions[call.definition], call.mask)
             for call in result.invocations}
    modes.update({("table", event.table_index, event.mask): ("table", event.table_key, event.mask)
                  for event in result.events if event.kind == "TABLE"})
    return modes


def resolve_caps(pool, auto_cap=0):
    """Resolve structural cap limits, later applied separately to each local mode."""
    shape = None
    if ordinal(auto_cap, None):
        policy = {}
        default = auto_cap
    else:
        require(isinstance(auto_cap, (Mapping, tuple, list)), "invalid automatic-use cap policy")
        entries = auto_cap.items() if isinstance(auto_cap, Mapping) else auto_cap
        policy, default = {}, 0
        for key, limit in entries:
            require(isinstance(key, tuple) and len(key) in (2, 3) and
                    key[0] in ("def", "table") and ordinal(key[-1], 256 if key[0] == "def" else 32),
                    "invalid cap mode")
            require(shape is None or len(key) == shape, "invalid cap key shape")
            shape = len(key)
            require(ordinal(limit, None) and key not in policy, "invalid or duplicate cap")
            policy[key] = limit

    resolved = dict(policy) if shape == 3 else {}
    alphabet = None
    for result in pool:
        _completed(result)
        public = result.context[1][:3]
        require(alphabet is None or alphabet == public, "cap pool uses different public alphabets or slots")
        alphabet = public
        for key in _modes(result).values():
            resolved[key] = policy.get(key, policy.get((key[0], key[-1]), default))
    if shape == 3:
        signature = None if alphabet is None else PublicSignature(
            (), alphabet[0], slots=alphabet[2], absence_label=alphabet[1])
        for kind, key, mask in policy:
            if kind == "def":
                require(type(key) is bytes, "definition key must be bytes")
                arity = len(_decode(key, signature, rooted=True).definitions[0].sorts)
            else:
                require(type(key) is tuple and len(key) == 2 and type(key[0]) is tuple,
                        "invalid table key")
                arity = len(key[0])
            require(mask < 1 << arity, "cap mask exceeds structural arity")
    return resolved


class Description(NamedTuple):
    context: tuple
    mode: tuple
    arm: int | None
    profile: frozenset
    definition_arms: frozenset
    table_modes: frozenset

    @property
    def depth(self):
        return max(count for _, count in self.profile) - 1


def _descriptions(result):
    """Use the creation order to combine subtree observations bottom up."""
    modes = [(call.definition, call.mask) for call in result.invocations]
    arms = [None for _ in modes]
    tables = [set() for _ in modes]
    for event in result.events:
        if event.kind != "ENTRY" and arms[event.owner] is None:
            arms[event.owner] = event.site[1]
        if event.kind == "TABLE":
            tables[event.owner].add((event.table_index, event.mask))
    profiles = [Counter() for _ in modes]
    reached = [{pair} for pair in zip(modes, arms)]
    descriptions = [None for _ in modes]
    for index in reversed(range(len(modes))):
        profiles[index][modes[index][0]] += 1
        descriptions[index] = Description(result.context, modes[index], arms[index],
                                          frozenset(profiles[index].items()),
                                          frozenset(reached[index]), frozenset(tables[index]))
        parent = result.invocations[index].parent
        if parent is not None:
            profiles[parent] |= profiles[index]
            reached[parent].update(reached[index])
            tables[parent].update(tables[index])
    return descriptions


def _exercise(result, owner, scan):
    if scan is not None:
        require(owner is None and ordinal(scan, len(result.events)) and
                result.events[scan].kind == "TABLE", "invalid scan exercise")
        event = result.events[scan]
        return {event.owner}, (event,)
    require(owner is None or ordinal(owner, len(result.invocations)), "invalid invocation restriction")
    included = set()
    for index, call in enumerate(result.invocations):
        if owner is None or index == owner or call.parent in included:
            included.add(index)
    return included, (event for event in result.events if event.owner in included)


def preparation(result, *, owner=None, scan=None):
    """Return one exercise's grants and exposure for lessons of the same image."""
    _completed(result)
    _, events = _exercise(result, owner, scan)
    descriptions = _descriptions(result) if scan is None else ()
    sites, facts = set(), set()
    for event in events:
        if event.kind == "TABLE":
            facts.update(((result.context, event.table_index), row) for row in event.matched)
        elif event.kind != "ENTRY":
            sites.add(((result.context, event.site), descriptions[event.owner].depth))
    grants, tables = (), ()
    if scan is None:
        grants = (descriptions[0 if owner is None else owner],)
    else:
        event = result.events[scan]
        tables = (((result.context, event.table_index), event.mask),)
    return dict(prepared=frozenset(grants), prepared_tables=frozenset(tables),
                familiar_sites=frozenset(sites), familiar_facts=frozenset(facts))


def cognitive_load(result, *, w_j=None, alpha=0, rho=Fraction(1, 8), auto_cap=0,
                   prepared=(), prepared_tables=(), familiar_sites=(), familiar_facts=(),
                   owner=None, scan=None, policy="maximum"):
    """Price an exercise with FIFO repetition ranks and per-record budgets."""
    prices = resolve_prices((result,), w_j)
    caps = defaultdict(lambda: auto_cap)
    if not ordinal(auto_cap, None):
        limits = resolve_caps((result,), auto_cap)
        caps = {mode: limits[key] for mode, key in _modes(result).items()}
    alpha = _rational(alpha, "invalid repetition exponent")
    rho = _rational(rho, "invalid preparation discount")
    require(0 <= alpha < 1 and 0 < rho <= 1, "invalid cognitive parameters")
    require(policy in ("maximum", "first_use"), "invalid allocation policy")

    def local_evidence(entries):
        return {(key[1] if isinstance(key, tuple) and len(key) == 2 and
                 key[0] == result.context else key, value) for key, value in entries}

    prepared = set(prepared)
    prepared_tables = local_evidence(prepared_tables)
    familiar_sites = local_evidence(familiar_sites)
    familiar_facts = local_evidence(familiar_facts)
    included, events = _exercise(result, owner, scan)
    order = sorted(included)
    parents = {index: result.invocations[index].parent for index in order}
    modes = {index: ("def", call.definition, call.mask)
             for index, call in enumerate(result.invocations) if index in included}
    if policy == "first_use":
        require(scan is None and not (prepared_tables or familiar_sites or familiar_facts),
                "first-use preparation takes definition modes only")
        # Select the first uses before accounting for overlapping subtrees.
        uses, automatic = Counter(), set()
        for index in order:
            mode = modes[index]
            if mode[1:] in prepared:
                uses[mode] += 1
                if uses[mode] <= caps[mode]:
                    automatic.add(index)
    else:
        require(all(isinstance(grant, Description) for grant in prepared),
                "automatic definition preparation requires structural descriptions")
        descriptions = _descriptions(result) if prepared or familiar_sites else ()
        automatic = {index for index in order if scan is None and descriptions
                     and descriptions[index] in prepared}

    occurrences, terms = Counter(), Counter()
    direct, whole, scans = defaultdict(Counter), defaultdict(Counter), defaultdict(list)
    for event in events:
        full = Counter()
        known = Counter()
        familiar = (familiar_sites and event.kind not in ("TABLE", "ENTRY") and
                    (event.site, descriptions[event.owner].depth) in familiar_sites)
        for item in project_events((event,)):
            key = item.event_class
            first = occurrences[key] + 1
            occurrences[key] += item.count
            price = prices[item.kind]
            mass = Counter()
            if alpha:
                for rank in range(first, first + item.count):
                    base, coefficient = _rank_term(alpha, rank)
                    mass[base] += price * coefficient
            else:
                mass[1] = price * item.count
            full.update(mass)
            if item.fact is not None and item.fact in familiar_facts:
                known.update(mass)
            elif familiar:
                known.update({base: value / 2 for base, value in mass.items()})
        terms.update(full)
        whole[event.owner].update(full)
        if event.kind == "TABLE":
            mode = "table", event.table_index, event.mask
            saving = full if mode[1:] in prepared_tables else known
            if saving and caps[mode]:
                scans[event.owner].append((mode, saving))
        else:
            direct[event.owner].update(known)

    for index in reversed(order):
        if parents[index] in included:
            whole[parents[index]].update(whole[index])

    saving = _maximum_saving(alpha, order, parents, caps, modes, automatic, direct, whole, scans)
    terms.subtract({base: (1 - rho) * mass for base, mass in saving.items()})
    return _load(alpha, +terms)


def _maximum_saving(alpha, order, parents, caps, modes, automatic, direct, whole, scans):
    # Keep budget coordinates only for modes that could exhaust their cap.
    eligible = {i for i in order if caps[modes[i]] and (i in automatic or direct[i])}
    demand = Counter(modes[i] for i in eligible)
    demand.update(mode for options in scans.values() for mode, _ in options)
    limited = tuple(mode for mode, count in demand.items() if caps[mode] < count)
    limits = tuple(caps[mode] for mode in limited)
    zero = (0,) * len(limits)

    def offer(options, usage, saving):
        if usage not in options or _load(alpha, saving) > _load(alpha, options[usage]):
            options[usage] = saving

    def unit(mode):
        return tuple(int(mode == axis) for axis in limited)

    def combine(left, right):
        options = {}
        for a, x in left.items():
            for b, y in right.items():
                usage = tuple(i + j for i, j in zip(a, b))
                if all(n <= limit for n, limit in zip(usage, limits)):
                    offer(options, usage, x + y)
        return options

    # Whole-invocation credit competes with body credit, child credit and scan credit.
    options = defaultdict(lambda: {zero: Counter()})
    for index in reversed(order):
        choices = options.pop(index, {zero: Counter()})
        credits = scans[index]
        if index in eligible and direct[index]:
            credits.append((modes[index], direct[index]))
        for mode, credit in credits:
            local = {zero: Counter()}
            offer(local, unit(mode), credit)
            choices = combine(choices, local)
        if index in eligible and index in automatic:
            offer(choices, unit(modes[index]), whole[index])
        parent = parents[index] if parents[index] in parents else None
        options[parent] = combine(options[parent], choices)

    return max(options[None].values(), key=lambda saving: _load(alpha, saving))
