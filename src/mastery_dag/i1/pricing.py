"""Project I1 dequeues and allocate preparation over the invocation tree."""

from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass, replace
from decimal import (
    MAX_EMAX, MIN_EMIN, Context, Decimal, ROUND_CEILING, ROUND_FLOOR,
    ROUND_HALF_EVEN, localcontext,
)
from fractions import Fraction
from functools import lru_cache, total_ordering
from numbers import Rational
from types import MappingProxyType

from .canonical import DIALECT, canonical_order_key, canonical_skill, table_key
from .codec import _decode
from .runtime import Event, Invocation, RunResult
from .syntax import Op, PublicSignature, _check_table_rows, ordinal, require

DEFAULT_WEIGHTS = MappingProxyType({
    kind: Fraction(1, 8) if perceptual else Fraction(1)
    for kind, perceptual in (
        ("ENTRY", False), ("CALL", False), ("SPLIT", False),
        ("CONSTRUCTOR", False), ("EQUAL", False), ("LITERAL", False),
        ("IDENTITY", False), ("LABEL", True), ("LINK", True), ("TABLE", False),
        ("ROW", False), ("EMPTY_BUILD", False), ("EMPTY_INSPECT", True),
        ("END_BUILD", False), ("END_INSPECT", True), ("START", True),
        ("MOVE", True), ("SEEK", False), ("SEEK_LINK", False),
        ("SCAN_POSITION", True), ("COMPARE_PAIR", True),
    )
})
_PERCEPTUAL = frozenset(k for k, v in DEFAULT_WEIGHTS.items() if v < 1)
_ACTIONS = frozenset(DEFAULT_WEIGHTS) - {
    "ROW", "SCAN_POSITION", "COMPARE_PAIR", "EMPTY_BUILD", "EMPTY_INSPECT",
    "END_BUILD", "END_INSPECT", "START", "MOVE", "SEEK",
} | {"EMPTY", "END_L", "END_R", "START_L", "START_R", "MOVE_L", "MOVE_R",
     "SEEK_L", "SEEK_R"}
_SEEKS = {"SEEK_L", "SEEK_R", "SEEK_LINK"}


def _action(event):
    kind, mask = event.kind, event.mask
    if kind == "EMPTY":
        return "EMPTY_INSPECT" if mask else "EMPTY_BUILD"
    if kind in ("END_L", "END_R"):
        return "END_BUILD" if mask == 6 else "END_INSPECT"
    if kind in ("START_L", "START_R", "MOVE_L", "MOVE_R", "SEEK_L", "SEEK_R"):
        return kind[:-2]
    return kind


@dataclass(frozen=True, slots=True)
class Observation:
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
    """Resolve once across the frozen pool of completed traced exercises."""
    observed = set()
    for result in pool:
        _completed(result)
        observed.update(event.kind for event in project_events(result.events))
    if w_j is None:
        w_j = tuple(DEFAULT_WEIGHTS.items())
    if isinstance(w_j, _ResolvedPrices):
        weights = getattr(w_j, "weights", None)
        require(type(weights) is MappingProxyType, "invalid resolved price weights")
        entries = tuple(weights.items())
        prices = _ResolvedPrices(entries)
        require(all(type(value) is Fraction for _, value in entries), "invalid resolved price value")
    else:
        prices = _ResolvedPrices(w_j)
    require(observed <= prices.keys(), "missing observed price keys")
    return prices


@dataclass(frozen=True, slots=True, init=False)
class _ResolvedPrices(Mapping):
    weights: Mapping

    def __init__(self, weights):
        require(isinstance(weights, (list, tuple)), "prices require a sequence of pairs")
        prices = {}
        for pair in weights:
            require(isinstance(pair, (tuple, list)) and len(pair) == 2, "malformed price pair")
            key, value = pair
            require(type(key) is str and key in DEFAULT_WEIGHTS and key not in prices,
                    "unknown or duplicate price key")
            price = _rational(value, "price must be a finite rational")
            require(price > 0 and (key != "ROW" or price == 1), "invalid price")
            prices[key] = price
        ceiling = min((v for k, v in prices.items() if k not in _PERCEPTUAL), default=1)
        require(all(v < min(1, ceiling) for k, v in prices.items() if k in _PERCEPTUAL),
                "perceptual prices must be strictly below one and every deliberate price")
        object.__setattr__(self, "weights", MappingProxyType(prices))

    def __getitem__(self, key):
        return self.weights[key]

    def __iter__(self):
        return iter(self.weights)

    def __len__(self):
        return len(self.weights)


def _completed(result):
    require(result.traced and result.status in ("success", "inconsistent", "stuck"),
            "pricing requires a completed traced run")


class _Ranks:
    """Rational coefficients of integer bases raised to the shared exponent."""

    def __init__(self, alpha):
        self.alpha = alpha
        self.normalize = lru_cache(None)(self._normalize)

    def _normalize(self, rank):
        if not self.alpha:
            return 1, Fraction(1)
        q = self.alpha.denominator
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
        return base * rank, Fraction(1, factor ** self.alpha.numerator)

    def terms(self, mass, first, count):
        if not self.alpha:
            return Counter({1: mass * count})
        terms = Counter()
        for rank in range(first, first + count):
            base, coefficient = self.normalize(rank)
            terms[base] += mass * coefficient
        return terms

    @staticmethod
    def add(left, right, sign=1):
        total = left.copy()
        for base, coefficient in right.items():
            total[base] += sign * coefficient
            if not total[base]:
                del total[base]
        return total

    def _bounds(self, terms, precision):
        # ln and exp are correctly rounded in Decimal. Widen each by one ulp
        # and round intervening rational arithmetic toward its endpoint.
        def endpoint(value, side):
            if not value:
                return value
            unit = Decimal((0, (1,), value.adjusted() - precision + 1))
            return value + side * unit

        with localcontext(Context(prec=precision, Emax=MAX_EMAX, Emin=MIN_EMIN, traps=[])) as ctx:
            result = []
            for side in (-1, 1):
                directed = ROUND_FLOOR if side < 0 else ROUND_CEILING
                total = Decimal(0)
                for base, weight in terms.items():
                    direction = side if weight > 0 else -side
                    ctx.rounding = ROUND_HALF_EVEN
                    log = Decimal(base).ln()
                    # The exponent is negative, so reverse the log bound.
                    ctx.rounding = ROUND_FLOOR if direction > 0 else ROUND_CEILING
                    log = endpoint(log, -direction)
                    ctx.rounding = ROUND_FLOOR if direction < 0 else ROUND_CEILING
                    exponent = (-log * self.alpha.numerator) / self.alpha.denominator
                    ctx.rounding = ROUND_HALF_EVEN
                    power = exponent.exp()
                    ctx.rounding = ROUND_FLOOR if direction < 0 else ROUND_CEILING
                    power = endpoint(power, direction)
                    ctx.rounding = directed
                    total += Decimal(weight.numerator) * power / weight.denominator
                result.append(total)
        return result

    def greater(self, left, right):
        difference = self.add(left, right, -1)
        if not difference:
            return False
        if all(value >= 0 for value in difference.values()):
            return True
        if all(value <= 0 for value in difference.values()):
            return False
        # For fixed reduced p/q, distinct qth-power-free bases have distinct
        # prime-radical monomials, which are linearly independent over Q.
        precision = 32
        while True:
            low, high = self._bounds(difference, precision)
            if low > 0 or high < 0:
                return low > 0
            precision *= 2

    def value(self, terms):
        if not self.alpha or terms.keys() <= {1}:
            return Fraction(terms[1])
        return RankedLoad(self.alpha, tuple(sorted(terms.items())))


@total_ordering
@dataclass(frozen=True, slots=True, eq=False)
class RankedLoad:
    """An exact sum of rational coefficients times base**(-alpha)."""

    alpha: Fraction
    terms: tuple[tuple[int, Fraction], ...]

    def _checked_terms(self):
        terms = getattr(self, "terms", None)
        message = "invalid ranked load terms"
        require(type(terms) is tuple, message)
        previous = 0
        for pair in terms:
            require(type(pair) is tuple and len(pair) == 2, message)
            rank, coefficient = pair
            require(type(rank) is int and rank > previous and
                    type(coefficient) is Fraction and coefficient != 0, message)
            previous = rank
        return terms

    def _other_terms(self, other):
        if isinstance(other, RankedLoad):
            terms = other._checked_terms()
            return Counter(dict(terms)) if other.alpha == self.alpha else NotImplemented
        if isinstance(other, Rational) and not isinstance(other, bool):
            return Counter({1: Fraction(other)}) if other else Counter()
        return NotImplemented

    def __eq__(self, other):
        own_terms = self._checked_terms()
        terms = self._other_terms(other)
        if terms is NotImplemented:
            return NotImplemented
        return Counter(dict(own_terms)) == terms

    def __lt__(self, other):
        own_terms = self._checked_terms()
        terms = self._other_terms(other)
        if terms is NotImplemented:
            return NotImplemented
        return _Ranks(self.alpha).greater(terms, Counter(dict(own_terms)))

    def __float__(self):
        low, high = _Ranks(self.alpha)._bounds(dict(self._checked_terms()), 32)
        with localcontext(Context(prec=32, Emax=MAX_EMAX, Emin=MIN_EMIN, traps=[])):
            return float((low + high) / 2)


def _inside(invocations, root):
    require(root is None or ordinal(root, len(invocations)), "invalid invocation restriction")
    included = set()
    for owner, call in enumerate(invocations):
        if root is None or owner == root or call.parent in included:
            included.add(owner)
    return included


@lru_cache(maxsize=32)
def _trace_syntax(context):
    _, (labels, absence, slots, _), image = context
    signature = PublicSignature((), labels, slots=slots, absence_label=absence)
    library = _decode(image, signature, rooted=True)
    definitions = tuple(canonical_skill(library, i) for i in range(len(library.definitions)))
    tables = tuple(table_key(library, i, signature) for i in range(len(library.tables)))
    return signature, library, definitions, tables


def _exact_table_key(a, b):
    """Compare a supplied descriptor against a canonical table key."""
    if type(a) is not type(b):
        return False
    if type(b) is tuple:
        return len(a) == len(b) and all(_exact_table_key(x, y) for x, y in zip(a, b))
    return type(b) in (int, str) and a == b


def _check_table_identity(kind, table, table_index, tables):
    if kind == "TABLE":
        require(ordinal(table_index, len(tables)) and _exact_table_key(table, tables[table_index]),
                "invalid trace table")
    else:
        require(table is None and table_index is None, "unexpected table identity")


def _cap_policy(auto_cap, signature):
    if ordinal(auto_cap, None):
        return auto_cap
    require(isinstance(auto_cap, (Mapping, list, tuple)), "invalid automatic-use cap policy")
    entries = auto_cap.items() if isinstance(auto_cap, Mapping) else auto_cap
    caps = {}
    shape = None
    for pair in entries:
        require(isinstance(pair, (tuple, list)) and len(pair) == 2, "malformed cap pair")
        key, limit = pair
        require(isinstance(key, tuple) and len(key) in (2, 3) and
                (shape is None or len(key) == shape), "invalid or mixed cap key shape")
        shape = len(key)
        kind, mask = key[0], key[-1]
        require(type(kind) is str and kind in ("def", "table") and
                ordinal(mask, 256 if kind == "def" else 32),
                "invalid cap kind or mask")
        require(ordinal(limit, None), "invalid automatic-use cap")
        if shape == 3:
            structural = key[1]
            if kind == "def":
                require(isinstance(structural, bytes), "invalid definition cap key")
                try:
                    library = _decode(structural, signature, rooted=True)
                    canonical = canonical_skill(library, library.entry)
                except (IndexError, KeyError, TypeError, ValueError) as error:
                    raise ValueError("invalid definition cap key") from error
                require(structural == canonical, "noncanonical definition cap key")
                arity = len(library.definitions[library.entry].sorts)
            else:
                require(isinstance(structural, tuple) and len(structural) == 2,
                        "invalid table cap key")
                columns, rows = structural
                require(isinstance(columns, tuple), "invalid table cap columns")
                codes = tuple(sorted(signature.labels))
                label = ("Label", codes)
                require(all((ordinal(column, 11) and column > 0) or
                            (isinstance(column, tuple) and len(column) == 2 and
                             type(column[0]) is str and column[0] == "Label" and
                             isinstance(column[1], tuple) and
                             1 <= len(codes) <= 16 and
                             all(ordinal(code, 2**32) for code in column[1]) and
                             column[1] == codes)
                            for column in columns), "invalid table cap columns")
                _check_table_rows(tuple(len(codes) if column == label else column
                                        for column in columns), rows)
                require(rows == tuple(sorted(rows)), "noncanonical table cap rows")
                arity = len(columns)
            require(mask < 1 << arity, "cap mask exceeds structural arity")
        require(key not in caps, "duplicate cap key")
        caps[key] = limit
    return caps


def resolve_caps(pool, auto_cap=0):
    """Validate one policy and resolve all observed structural modes, including zeros."""
    pool = tuple(pool)
    require(bool(pool), "cap resolution requires a nonempty trace pool")
    signature, _, _, _ = _trace_syntax(pool[0].context)
    policy = _cap_policy(auto_cap, signature)
    resolved = {}
    for result in pool:
        _completed(result)
        context, _, definitions, tables = _trace_syntax(result.context)
        require(context == signature, "cap pool uses different public alphabets or slots")
        modes = [("def", definitions[call.definition], call.mask) for call in result.invocations]
        for event in result.events:
            _check_table_identity(event.kind, event.table_key, event.table_index, tables)
            if event.kind == "TABLE":
                modes.append(("table", tables[event.table_index], event.mask))
        for key in modes:
            resolved[key] = (policy.get(key, policy.get((key[0], key[2]), 0))
                             if isinstance(policy, dict) else policy)
    if isinstance(policy, dict):
        # A pool-resolved policy can include modes outside this particular run.
        for key, limit in policy.items():
            if len(key) == 3:
                resolved.setdefault(key, limit)
    return tuple(sorted(resolved.items(),
                        key=lambda item: (canonical_order_key(item[0][1]), item[0][2])))


@dataclass(frozen=True, slots=True)
class Description:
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
    require(owner is None or scan is None, "choose an invocation or a scan exercise")
    if scan is not None:
        require(ordinal(scan, len(result.events)) and result.events[scan].kind == "TABLE",
                "invalid scan exercise")
        event = result.events[scan]
        return {event.owner}, (event,)
    included = _inside(result.invocations, owner)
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
    """Price one exercise using restricted FIFO ranks and per-record budgets.

    Use preparation() for grants and exposure within the same canonical image.
    Site evidence uses (site, owner depth). Table grants and facts use the
    local table index with a mask or row ordinal, respectively.
    The independent first-use policy takes local definition modes instead.
    """
    _completed(result)
    prices = resolve_prices((result,), w_j)
    caps = dict(resolve_caps((result,), auto_cap))
    return _score(result, prices, caps, alpha, rho, prepared, prepared_tables,
                  familiar_sites, familiar_facts, owner, scan, policy)


def _score(result, prices, caps, alpha, rho, prepared, prepared_tables,
           familiar_sites, familiar_facts, owner, scan, policy):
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
    if policy == "maximum":
        require(all(isinstance(grant, Description) for grant in prepared),
                "automatic definition preparation requires structural descriptions")
    invocations = result.invocations
    _, _, definitions, tables = _trace_syntax(result.context)
    included, events = _exercise(result, owner, scan)
    descriptions = _descriptions(result) if familiar_sites or (
        prepared and policy == "maximum") else ()
    ranks = _Ranks(alpha)
    occurrences = Counter()
    terms = Counter()
    direct = {index: Counter() for index in included}
    whole = {index: Counter() for index in included}
    scans = {index: [] for index in included}
    modes = {index: ("def", invocations[index].definition, invocations[index].mask)
             for index in included}
    automatic = {index for index in included if scan is None and (
        modes[index][1:] in prepared if policy == "first_use" else
        descriptions and descriptions[index] in prepared)}

    def cap(mode):
        kind, record, mask = mode
        return caps[kind, (definitions if kind == "def" else tables)[record], mask]

    for event in events:
        full = Counter()
        known = Counter()
        familiar = (familiar_sites and event.kind not in ("TABLE", "ENTRY") and
                    (event.site, descriptions[event.owner].depth) in familiar_sites)
        for item in project_events((event,)):
            key = item.event_class
            mass = ranks.terms(prices[item.kind], occurrences[key] + 1, item.count)
            occurrences[key] += item.count
            full.update(mass)
            if item.fact is not None and item.fact in familiar_facts:
                known.update(mass)
            elif familiar:
                known.update({rank: value / 2 for rank, value in mass.items()})
        terms.update(full)
        whole[event.owner].update(full)
        if event.kind == "TABLE":
            mode = "table", event.table_index, event.mask
            saving = full if mode[1:] in prepared_tables else known
            if saving and cap(mode):
                scans[event.owner].append((mode, saving))
        else:
            direct[event.owner].update(known)

    children = {index: [] for index in included}
    roots = []
    for index in sorted(included):
        parent = invocations[index].parent
        if parent in included:
            children[parent].append(index)
        else:
            roots.append(index)
    for index in sorted(included, reverse=True):
        parent = invocations[index].parent
        if parent in included:
            whole[parent] = ranks.add(whole[parent], whole[index])

    if policy == "first_use":
        require(scan is None and not prepared_tables and not familiar_sites and not familiar_facts,
                "first-use preparation takes definition modes only")
        uses = Counter()
        covered = set()
        saving = Counter()
        for index in sorted(included):
            mode, parent = modes[index], invocations[index].parent
            enabled = index in automatic and cap(mode) > 0
            if enabled:
                uses[mode] += 1
            if parent in covered:
                covered.add(index)
            elif enabled and uses[mode] <= cap(mode):
                saving = ranks.add(saving, whole[index])
                covered.add(index)
    else:
        eligible = {index for index, mode in modes.items()
                    if cap(mode) and (index in automatic or direct[index])}
        demand = Counter(modes[index] for index in sorted(eligible))
        demand.update(mode for leaves in scans.values() for mode, _ in leaves)
        limited = tuple(mode for mode, count in demand.items() if cap(mode) < count)
        axis = {mode: index for index, mode in enumerate(limited)}
        limits = tuple(cap(mode) for mode in limited)
        zero = (0,) * len(limits)

        def unit(mode):
            if mode not in axis:
                return zero
            index = axis[mode]
            return zero[:index] + (1,) + zero[index + 1:]

        def offer(options, budget, value):
            if budget not in options or ranks.greater(value, options[budget]):
                options[budget] = value

        def combine(left, right):
            options = {}
            for a, x in left.items():
                for b, y in right.items():
                    usage = tuple(i + j for i, j in zip(a, b))
                    if all(n <= limit for n, limit in zip(usage, limits)):
                        offer(options, usage, ranks.add(x, y))
            return options

        subtrees = {}
        for index in sorted(included, reverse=True):
            options = {zero: Counter()}
            mode = modes[index]
            if index in eligible and direct[index]:
                offer(options, unit(mode), direct[index])
            for child in children[index]:
                options = combine(options, subtrees.pop(child))
            for mode, increment in scans[index]:
                choices = {zero: Counter()}
                offer(choices, unit(mode), increment)
                options = combine(options, choices)
            if index in eligible and index in automatic:
                mode = modes[index]
                offer(options, unit(mode), whole[index])
            subtrees[index] = options
        options = {zero: Counter()}
        for index in roots:
            options = combine(options, subtrees[index])
        saving = Counter()
        for candidate in options.values():
            if ranks.greater(candidate, saving):
                saving = candidate
    return ranks.value(ranks.add(terms, {k: (1 - rho) * v for k, v in saving.items()}, -1))


@dataclass(frozen=True, slots=True)
class PackedTrace:
    """Trace framing and FIFO data with an ordered site dictionary."""

    summary: RunResult
    sites: tuple[tuple, ...]
    header: bytes
    dequeues: bytes


def _unsigned(value):
    require(ordinal(value, 2**31 + 1), "invalid trace integer")
    data = bytearray()
    while value >= 128:
        data.append((value & 127) | 128)
        value >>= 7
    data.append(value)
    return data


def _entries(result):
    context = result.context
    require(isinstance(context, tuple) and len(context) == 3 and context[0] == DIALECT
            and isinstance(context[1], tuple) and isinstance(context[2], bytes),
            "missing I1 signature context")
    require(result.traced and bool(result.invocations) and result.exhausted is None,
            "missing completed traced invocations")
    require(ordinal(result.ticks, 2**31 + 1) and 6 <= result.peak_attention <= 8 and
            0 <= result.live_paper <= result.peak_paper <= 262144 and
            0 < result.image_bits <= 32768 and result.image_bits % 8 == 0 and
            (result.output is not None) == (result.status == "success"), "invalid trace meters")
    _, library, _, tables = _trace_syntax(context)
    for owner, call in enumerate(result.invocations):
        require((owner == 0 and call.parent is None) or ordinal(call.parent, owner),
                "invalid invocation parent")
        require(ordinal(call.definition, len(library.definitions)) and
                (owner != 0 or call.definition == library.entry) and
                ordinal(call.mask, 1 << len(library.definitions[call.definition].sorts)),
                "invalid invocation mode")
    return library, tables


def _site_limits(site, library, tables):
    require(isinstance(site, tuple) and len(site) == 4, "invalid trace site")
    location, kind, table, table_index = site
    require(isinstance(location, tuple) and len(location) == 3 and
            all(type(i) is int for i in location) and
            (location == (-1, -1, -1) if kind == "ENTRY" else
             0 <= location[0] < 255 and 0 <= location[1] < 10 and 0 <= location[2] < 32) and
            isinstance(kind, str) and kind in _ACTIONS, "invalid trace site")
    _check_table_identity(kind, table, table_index, tables)
    if kind == "ENTRY":
        return 0, len(library.definitions[library.entry].sorts)
    definition, arm, offset = location
    require(definition < len(library.definitions), "unknown trace definition")
    clauses = library.definitions[definition].clauses
    require(arm < len(clauses) and offset % 16 < len(clauses[arm].boxes),
            "unknown trace body site")
    box = clauses[arm].boxes[offset % 16]
    require((offset < 16 and kind == box.op.name) or
            (offset >= 16 and kind == "CALL" and box.op == Op.SPLIT), "wrong trace action")
    if kind != "TABLE":
        return 0, len(box.wires)
    require(table_index == box.auxiliary, "invalid trace table")
    return len(table[1]), len(box.wires)


def _event_check(event, result, width, arity):
    require(ordinal(event.owner, len(result.invocations)) and ordinal(event.mask, 1 << arity)
            and ordinal(event.scan_positions, 2**31 + 1)
            and ordinal(event.compare_pairs, 2**31 + 1), "invalid dequeue fields")
    call = result.invocations[event.owner]
    require((event.owner == 0 and event.mask == call.mask) if event.kind == "ENTRY" else
            event.site[0] == call.definition, "invalid trace owner")
    require(isinstance(event.matched, tuple) and
            all(ordinal(row, width) for row in event.matched)
            and tuple(sorted(set(event.matched))) == event.matched, "invalid matched rows")
    if event.kind in _SEEKS:
        require(event.mask < 16 and bool(event.scan_positions) == (event.mask & 3 == 3),
                "inconsistent scan count")
    else:
        require(event.scan_positions == 0, "unexpected scan count")
    if event.compare_pairs:
        required = {"CONSTRUCTOR": 1, "EQUAL": 3, "END_L": 5, "END_R": 5,
                    "START_L": 3, "START_R": 3, "MOVE_L": 5, "MOVE_R": 5,
                    "SEEK_L": 7, "SEEK_R": 7}.get(event.kind)
        require(required is not None and event.mask & required == required,
                "unexpected comparison count")


def _observation_ticks(event):
    return 4 * event.scan_positions + 92 * event.compare_pairs


def pack_trace(result):
    """Pack completed trace observations, preserving order and support bitmaps."""
    _completed(result)
    library, tables = _entries(result)
    require(bool(result.events) and result.events[0].kind == "ENTRY", "missing entry dequeue")
    sites = {}
    for event in result.events:
        _check_table_identity(event.kind, event.table_key, event.table_index, tables)
        site = event.site, event.kind, event.table_key, event.table_index
        require(sites.setdefault(event.site, site) == site, "inconsistent trace site")
    dictionary = tuple(sites[location] for location in sorted(sites))
    sites = {site[0]: (index, *_site_limits(site, library, tables))
             for index, site in enumerate(dictionary)}
    header = bytearray()
    for value in (len(result.invocations), len(result.events), result.ticks, result.peak_paper):
        header.extend(_unsigned(value))
    for owner, call in enumerate(result.invocations):
        for value in (0 if call.parent is None else owner - call.parent,
                      call.definition, call.mask):
            header.extend(_unsigned(value))
    data = bytearray()
    ticks = 0
    for event in result.events:
        index, width, arity = sites[event.site]
        _event_check(event, result, width, arity)
        ticks += _observation_ticks(event)
        data.extend(_unsigned(event.owner))
        data.extend(_unsigned(index))
        data.append(event.mask)
        if width:
            bitmap = sum(1 << row for row in event.matched)
            data.extend(bitmap.to_bytes((width + 7) // 8, "little"))
        data.extend(_unsigned(event.scan_positions))
        data.extend(_unsigned(event.compare_pairs))
    require(ticks <= result.ticks, "observations exceed trace ticks")
    summary = replace(result, events=(), invocations=(), ticks=0, peak_paper=0)
    return PackedTrace(summary, dictionary, bytes(header), bytes(data))


def unpack_trace(packet):
    """Decode shortest counts and reject malformed framing or unused bits."""
    result, sites, data = packet.summary, packet.sites, packet.header
    _completed(result)
    require(not result.events and not result.invocations and
            result.ticks == result.peak_paper == 0 and isinstance(data, bytes) and
            isinstance(packet.dequeues, bytes), "invalid packed trace framing")
    position = 0

    def take(size):
        nonlocal position
        end = position + size
        require(end <= len(data), "truncated packed trace")
        value = int.from_bytes(data[position:end], "little")
        position = end
        return value

    def unsigned():
        start = position
        value = 0
        for shift in range(0, 35, 7):
            byte = take(1)
            value |= (byte & 127) << shift
            if byte < 128:
                require(data[start:position] == _unsigned(value), "overlong trace integer")
                return value
        raise ValueError("invalid packed trace integer")

    owner_count, event_count, ticks, peak_paper = (unsigned() for _ in range(4))
    invocations = []
    for owner in range(owner_count):
        distance, definition, mask = unsigned(), unsigned(), unsigned()
        require((distance == 0) == (owner == 0) and distance <= owner,
                "invalid invocation parent distance")
        invocations.append(Invocation(definition, mask, owner - distance if distance else None))
    require(position == len(data), "trailing trace header data")
    result = replace(result, invocations=tuple(invocations), ticks=ticks, peak_paper=peak_paper)
    library, tables = _entries(result)
    limits = tuple(_site_limits(site, library, tables) for site in sites)
    locations = tuple(site[0] for site in sites)
    require(locations == tuple(sorted(set(locations))), "duplicate or unsorted trace site")

    data, position = packet.dequeues, 0
    events = []
    used = set()
    ticks = 0
    for _ in range(event_count):
        owner, index, mask = unsigned(), unsigned(), take(1)
        require(index < len(sites), "invalid trace site index")
        used.add(index)
        location, kind, table, table_index = sites[index]
        width, arity = limits[index]
        bitmap = take((width + 7) // 8) if width else 0
        require(bitmap >> width == 0, "nonzero table bitmap padding")
        matched = tuple(row for row in range(width) if bitmap & (1 << row))
        event = Event(owner, location, mask, kind, matched, unsigned(), unsigned(),
                      table_key=table, table_index=table_index)
        _event_check(event, result, width, arity)
        ticks += _observation_ticks(event)
        require(ticks <= result.ticks, "observations exceed trace ticks")
        require((kind == "ENTRY") == (not events) and (events or owner == 0),
                "invalid entry dequeue")
        events.append(event)
    require(bool(events) and len(used) == len(sites) and position == len(data),
            "incomplete trace site dictionary or trailing dequeues")
    return replace(result, events=tuple(events))


def verify_replay(packet, result):
    """Check packet contents against a fresh, independently executed result."""
    require(unpack_trace(packet) == result, "packed trace disagrees with replay")


@dataclass(frozen=True, slots=True)
class PricingCertificate:
    """A packed exercise, resolved scoring parameters and its exact load."""

    trace: PackedTrace
    prices: tuple
    alpha: Fraction
    rho: Fraction
    caps: tuple
    descriptions: tuple
    table_modes: tuple
    familiar_sites: tuple
    familiar_facts: tuple
    owner: int | None
    scan: int | None
    policy: str
    load: Fraction | RankedLoad


def certify_pricing(result, *, w_j=None, alpha=0, rho=Fraction(1, 8), auto_cap=0,
                    prepared=(), prepared_tables=(), familiar_sites=(), familiar_facts=(),
                    owner=None, scan=None, policy="maximum"):
    """Freeze the score inputs alongside the lossless pricing trace."""
    trace = pack_trace(result)
    prices = resolve_prices((result,), w_j)
    alpha = _rational(alpha, "invalid repetition exponent")
    rho = _rational(rho, "invalid preparation discount")
    prepared, prepared_tables = tuple(prepared), tuple(prepared_tables)
    familiar_sites, familiar_facts = tuple(familiar_sites), tuple(familiar_facts)
    caps = resolve_caps((result,), auto_cap)
    load = _score(result, prices, dict(caps), alpha, rho, prepared, prepared_tables,
                  familiar_sites, familiar_facts, owner, scan, policy)
    return PricingCertificate(trace, tuple(sorted(prices.items())), alpha, rho, caps,
                              prepared, prepared_tables, familiar_sites, familiar_facts,
                              owner, scan, policy, load)


def verify_pricing(certificate, result):
    """Recheck the trace and recompute the certified load on an independent run."""
    if type(certificate.load) is RankedLoad:
        certificate.load._checked_terms()
    verify_replay(certificate.trace, result)
    replayed = certify_pricing(
        result, w_j=certificate.prices, alpha=certificate.alpha, rho=certificate.rho,
        auto_cap=certificate.caps, prepared=certificate.descriptions,
        prepared_tables=certificate.table_modes, familiar_sites=certificate.familiar_sites,
        familiar_facts=certificate.familiar_facts, owner=certificate.owner,
        scan=certificate.scan, policy=certificate.policy)
    require(type(certificate.load) is type(replayed.load) and replayed == certificate,
            "pricing certificate disagrees with replay")
