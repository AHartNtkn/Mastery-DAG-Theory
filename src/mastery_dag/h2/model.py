"""H2's public interface, charged image and exact training score."""

from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from math import isfinite
from numbers import Real
from types import MappingProxyType

from ..h1 import (
    Clause, Def, GuardKind, Library, Op, Profile, Prompt, PublicSignature,
    Term, TreeDecl, cognitive_load, decode, encode, run, validate,
)
from ..h1.canonical import _order, _radix
from ..h1.runtime import _validate_prompt
from ..h1.syntax import constructors, ordinal, require, wire_numbers


@dataclass(frozen=True)
class TaskRow:
    """An admitted public prompt and a terminating whole-response predicate."""

    prompt: Prompt
    accepts: Callable[[tuple], bool]
    solved: tuple | None = None

    def __post_init__(self):
        require(callable(self.accepts), "row must supply an acceptance predicate")
        if self.solved is not None:
            object.__setattr__(self, "solved", tuple(self.solved))


@dataclass(frozen=True)
class TaskSpec:
    task_id: object
    rows: tuple[TaskRow, ...]

    def __post_init__(self):
        object.__setattr__(self, "rows", tuple(self.rows))
        require(self.rows and all(isinstance(row, TaskRow) for row in self.rows),
                "task needs a nonempty training multiset")


def _finite_real(value):
    try:
        return isinstance(value, Real) and not isinstance(value, bool) and isfinite(value)
    except OverflowError:
        return False


@dataclass(frozen=True)
class Pricing:
    """Fixed scalar prices and optional policies resolved on each decoded image.

    For position-dependent preparation, supply an image policy that returns
    certified modes in that image's canonical numbering.
    """

    c_B: Fraction = Fraction(1)
    c_T: Fraction = Fraction(1, 10**6)
    c_P: Fraction = Fraction(1, 10**4)
    c_C: Fraction = Fraction(1, 10**3)
    w_j: object = 1
    alpha: Real = 0
    rho: Real = 1
    auto_cap: object = 0
    prepared: object = ()

    def __post_init__(self):
        for name in ("c_B", "c_T", "c_P", "c_C"):
            value = getattr(self, name)
            require(_finite_real(value), "invalid price")
            value = Fraction(value)
            require(value > 0, "prices must be positive")
            object.__setattr__(self, name, value)
        require(_finite_real(self.alpha) and _finite_real(self.rho)
                and 0 <= self.alpha < 1 and 0 < self.rho <= 1,
                "invalid cognitive-load parameters")
        for name in ("w_j", "auto_cap"):
            value = getattr(self, name)
            if isinstance(value, Mapping):
                object.__setattr__(self, name, MappingProxyType(dict(value)))
        if not callable(self.prepared):
            object.__setattr__(self, "prepared", tuple(tuple(mode) for mode in self.prepared))
        self.settings(None)

    def settings(self, library):
        """Resolve optional image policies against the current canonical image."""
        def resolve(value):
            if callable(value) and library is not None:
                value = value(library)
                require(not callable(value), "pricing policy must return a setting")
            return value

        weight, cap, prepared = map(resolve, (self.w_j, self.auto_cap, self.prepared))
        if not callable(weight):
            values = weight.values() if isinstance(weight, Mapping) else (weight,)
            require(all(_finite_real(v) and v >= 0 for v in values), "invalid weight")
        if not callable(cap):
            values = cap.values() if isinstance(cap, Mapping) else (cap,)
            require(all(ordinal(v, None) for v in values), "invalid automatic-use cap")
        if not callable(prepared):
            prepared = tuple(tuple(mode) for mode in prepared)
            require(all(len(mode) == 2 and all(ordinal(v, None) for v in mode)
                        for mode in prepared), "invalid prepared mode")
        return dict(w_j=weight, alpha=self.alpha, rho=self.rho, auto_cap=cap,
                    prepared=prepared)


@dataclass(frozen=True)
class Budget:
    d: int = 8
    h: int = 8
    g: int = 64
    b: int = 100_000

    def __post_init__(self):
        require(all(ordinal(n, None) for n in (self.d, self.h, self.g, self.b)),
                "invalid Wake budget")


class WorkLimit(Exception):
    """An attempted expansion was beyond its allowance."""


class Work:
    def __init__(self, limit):
        require(ordinal(limit, None), "invalid work budget")
        self.remaining = limit
        self.used = 0

    def charge(self):
        if self.remaining == 0:
            raise WorkLimit
        self.remaining -= 1
        self.used += 1


@dataclass(frozen=True)
class TrainingReport:
    runs: tuple
    failures: tuple[int, ...]
    J: Fraction | None
    B: int
    T: int
    P: int
    C: Fraction
    pricing: Pricing | None


@dataclass(frozen=True)
class FrozenLibrary:
    image: bytes
    signature: PublicSignature
    public_sorts: tuple
    profile: Profile
    pricing: Pricing
    training_report: TrainingReport


@dataclass(frozen=True)
class TransferReport:
    runs: tuple
    failures: tuple[int, ...]

    @property
    def passed(self):
        return not self.failures


@dataclass(frozen=True)
class ModeRecord:
    kind: str
    record: int
    mask: int
    image: bytes
    prompts: tuple
    runs: tuple
    key: tuple


@dataclass(frozen=True)
class LedgerRecord:
    coverage: tuple
    phase: str
    image: bytes
    report: TrainingReport

    @property
    def order(self):
        return self.report.J, self.report.B, self.image


@dataclass(frozen=True)
class LearnResult:
    frozen: FrozenLibrary | None
    ledger: tuple[LedgerRecord, ...]
    modes: tuple[ModeRecord, ...]
    uncovered: tuple
    truncated: bool
    truncations: tuple
    counterexamples: tuple = ()


def structural(value):
    """A sortable unfolded key. Ref ordinals are meaningful inside a prompt."""
    return tuple((0,) if atom is None else (1, atom) for atom in spelling(value))


def unfold(value, node_type):
    """Copy a runtime tree by occurrence, using an explicit postorder stack."""
    stack = [(value, False)]
    built = []
    while stack:
        node, close = stack.pop()
        if close:
            count = len(node.fields)
            fields = built[-count:] if count else ()
            if count:
                del built[-count:]
            built.append(Term(node.tag, fields))
        elif isinstance(node, node_type):
            stack.append((node, True))
            stack.extend((field, False) for field in reversed(node.fields))
        else:
            built.append(node)
    return built[0]


def prompt_key(prompt):
    return (tuple((r.label, tuple(map(structural, r.links))) for r in prompt.records),
            tuple(map(structural, prompt.entries)))


def row_key(row):
    return (*prompt_key(row.prompt),
            () if row.solved is None else tuple(map(structural, row.solved)))


def read_spelling(library, signature, spelling):
    tags = constructors(library)
    tree_sorts = {i for i, decl in enumerate(library.sorts, 3) if isinstance(decl, TreeDecl)}
    return parse_spelling(spelling, signature.answer, tags, tree_sorts)


def parse_spelling(items, sort, tags, tree_sorts):
    atoms = iter(items)
    work = [(False, sort, 0)]
    built = []
    while work:
        close, value, count = work.pop()
        if close:
            fields = built[-count:] if count else ()
            if count:
                del built[-count:]
            built.append(Term(value, fields))
            continue
        atom = next(atoms, atoms)
        require(atom is not atoms, "incomplete solved spelling")
        if value not in tree_sorts:
            built.append(atom)
            continue
        require(ordinal(atom, len(tags)) and tags[atom][0] == value, "wrong solved tag")
        fields = tags[atom][1]
        work.append((True, atom, len(fields)))
        work.extend((False, field, 0) for field in reversed(fields))
    require(next(atoms, atoms) is atoms, "trailing solved spelling")
    return built[0]


def spelling(value):
    out = []
    stack = [value]
    while stack:
        part = stack.pop()
        if isinstance(part, Term):
            out.append(part.tag)
            stack.extend(reversed(part.fields))
        else:
            out.append(part)
    return tuple(out)


def validate_prefix(library, signature, public_sorts):
    require(isinstance(signature, PublicSignature) and signature.answer is not None,
            "learning requires a concrete public answer")
    require(library.sorts[:len(public_sorts)] == tuple(public_sorts),
            "changed public sort prefix")
    pending = [*signature.entries, signature.answer]
    public = set()
    while pending:
        sort = pending.pop()
        require(ordinal(sort, len(public_sorts) + 3), "missing public sort declaration")
        if sort < 3 or sort in public:
            continue
        public.add(sort)
        declaration = public_sorts[sort - 3]
        if isinstance(declaration, TreeDecl):
            pending.extend(field for variant in declaration.variants for field in variant.sorts)
    require(len(public) == len(public_sorts), "public prefix must be the declaration closure")


def normalize(library, signature, public_sorts):
    """Keep the public prefix and reachable records in allocation order."""
    validate_prefix(library, signature, public_sorts)
    order = _order(library, library.entry)
    sorts = sorted(set(order["sort"]) | set(range(3 + len(public_sorts))))
    sort_ids = {old: new for new, old in enumerate(sorts)}
    table_ids = {old: new for new, old in enumerate(sorted(order["table"]))}
    def_order = (library.entry, *sorted(set(order["def"]) - {library.entry}))
    def_ids = {old: new for new, old in enumerate(def_order)}
    tag_ids = {old: new for new, old in enumerate(
        tag for tag, (sort, _) in enumerate(constructors(library)) if sort in sort_ids)}

    def remap_sorts(values):
        return tuple(sort_ids[s] for s in values)

    declarations = []
    for old in sorts[3:]:
        decl = library.sorts[old - 3]
        if isinstance(decl, TreeDecl):
            decl = TreeDecl(tuple(replace(v, sorts=remap_sorts(v.sorts))
                                  for v in decl.variants))
        declarations.append(decl)
    tables = tuple(replace(t, sorts=remap_sorts(t.sorts), rows=_radix(t.rows, len(t.sorts)))
                   for t in (library.tables[old] for old in table_ids))
    definitions = []
    for old in def_order:
        definition = library.definitions[old]
        clauses = []
        for clause in definition.clauses:
            guard = clause.guard
            if guard.kind == GuardKind.TAG:
                guard = replace(guard, auxiliary=tag_ids[guard.auxiliary])
            wires = wire_numbers(len(definition.sorts), clause.boxes)
            boxes = []
            for box in clause.boxes:
                indices = {Op.CONSTRUCTOR: tag_ids, Op.TABLE: table_ids,
                           Op.CALL: def_ids, Op.SPLIT: def_ids}.get(box.op)
                aux = box.auxiliary if indices is None else indices[box.auxiliary]
                boxes.append(replace(box, auxiliary=aux, wires=tuple(wires[w] for w in box.wires)))
            clauses.append(Clause(guard, boxes))
        definitions.append(Def(remap_sorts(definition.sorts), clauses))
    return Library(declarations, tables, definitions, 0)


def checked_image(library, signature, public_sorts, profile):
    validate(library, signature)
    library = normalize(library, signature, public_sorts)
    image = encode(library, signature, L=profile.L)
    library = decode(image, signature, L=profile.L)
    validate_prefix(library, signature, public_sorts)
    require(encode(library, signature, L=profile.L) == image, "image did not round trip")
    return image, library


def _replay(library, signature, profile, rows):
    runs = []
    failures = []
    for index, row in enumerate(rows):
        require(row.prompt.signature == signature, "row has a different public interface")
        result = run(library, row.prompt, profile=profile, trace_events=True)
        runs.append(result)
        if result.status != "success" or not row.accepts(result.output):
            failures.append(index)
    return TransferReport(tuple(runs), tuple(failures))


def score_image(image, library, signature, profile, pricing, rows):
    replay = _replay(library, signature, profile, rows)
    ticks = sum(result.ticks for result in replay.runs)
    peak = max((result.peak_paper for result in replay.runs), default=0)
    load = Fraction(0)
    score = None
    resolved = None
    if not replay.failures:
        settings = pricing.settings(library)
        resolved = replace(pricing, **settings)
        weights = settings["w_j"]
        require(not isinstance(weights, Mapping) or all(
            event.event_class in weights for result in replay.runs for event in result.events
        ), "event weights must cover all observed classes")
        for result in replay.runs:
            cost = cognitive_load(result, **settings)
            require(isfinite(cost), "non-finite cognitive load")
            load += Fraction(cost)
        score = (pricing.c_B * len(image) + pricing.c_T * ticks
                 + pricing.c_P * peak + pricing.c_C * load)
    return TrainingReport(replay.runs, replay.failures, score, len(image), ticks, peak,
                          load, resolved)


def verify(library, rows, signature, public_sorts, *, profile=Profile(), pricing=Pricing()):
    """Encode, decode and replay every occurrence before certifying a score."""
    image, library = checked_image(library, signature, public_sorts, profile)
    return image, score_image(image, library, signature, profile, pricing, rows)


Verify = verify


def evaluate_frozen(frozen, rows):
    """Replay a sealed image on independently supplied rows."""
    library = decode(frozen.image, frozen.signature, L=frozen.profile.L)
    validate_prefix(library, frozen.signature, frozen.public_sorts)
    return _replay(library, frozen.signature, frozen.profile, rows)


def validate_rows(library, signature, rows):
    tags = constructors(library)
    for row in rows:
        require(row.prompt.signature == signature, "row has a different public interface")
        _validate_prompt(library, row.prompt, tags)
        if row.solved is not None:
            answer = read_spelling(library, signature, row.solved)
            answer_signature = replace(signature, entries=(signature.answer,))
            _validate_prompt(library, Prompt(answer_signature, row.prompt.records, (answer,)), tags)
            require(row.accepts(row.solved), "solved spelling fails the row predicate")
