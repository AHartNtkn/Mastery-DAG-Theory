"""Frozen inputs, admission and image-independent parameter policies."""

from dataclasses import dataclass, fields
from fractions import Fraction
from math import isfinite

from .. import h1
from ..i1 import canonical as i1_canonical, codec as i1_codec, syntax as i1_syntax
from ..i1.pricing import DEFAULT_WEIGHTS
from ..h1.codec import _Reader
from ..h1.syntax import (
    _clause_types, _guards, _strata, _validate, box_types, constructors, ordinal, require,
)
from ..h2.model import TaskSpec, normalize

H1_WEIGHTS = frozenset(("ENTRY", "ROW", *(op.name for op in h1.Op)))


def number(value):
    require(type(value) in (int, Fraction) or type(value) is float and isfinite(value),
            "expected a finite rational")
    return Fraction(value)


def rooted_arity(blob):
    """Read canonical H1 rooted syntax without imposing a public answer port."""
    require(type(blob) is bytes, "definition key must be bytes")
    reader = _Reader(blob)
    ns, nt, nd, entry = reader.take(4)
    require(nd and entry == 0, "invalid rooted definition")
    sorts = []
    for _ in range(ns):
        kind, count = reader.take(2)
        require(kind in (0, 1), "invalid sort kind")
        sorts.append(h1.EnumDecl(count) if kind == 0 else h1.TreeDecl(
            tuple(h1.Variant(reader.take(reader.byte())) for _ in range(count))))
    offsets = tuple(int.from_bytes(reader.take(2), "little") for _ in range(nt + nd))
    ends = offsets[1:] + (len(blob),)
    require(offsets[0] == reader.position and all(a < b for a, b in zip(offsets, ends)),
            "invalid rooted directory")
    tables = []
    for i in range(nt):
        width = reader.byte()
        require(1 <= width <= 5, "invalid rooted table width")
        sorts_at_table = reader.take(width)
        count = reader.byte()
        rows = tuple(tuple(reader.get(4) for _ in range(width)) for _ in range(count))
        reader.align()
        require(reader.position == ends[i], "invalid rooted table boundary")
        tables.append(h1.Table(sorts_at_table, rows))
    heads = []
    for position, end in zip(offsets[nt:], ends[nt:]):
        width = blob[position]
        require(width <= 8 and position + width + 1 < end, "invalid rooted head")
        heads.append(tuple(blob[position + 1:position + width + 1]))
    tags = constructors(h1.Library(sorts, tables, (), 0))
    table_types = tuple(t.sorts for t in tables)
    definitions = []
    for i, head in enumerate(heads, nt):
        reader.take(1 + len(head))
        count = reader.byte()
        require(1 <= count <= 10, "invalid rooted arm count")
        clauses = []
        for _ in range(count):
            kind, a, b, aux, count = reader.take(5)
            kind = h1.GuardKind(kind)
            operands = {
                h1.GuardKind.TAG: (a,), h1.GuardKind.ATOM: (a,),
                h1.GuardKind.SAME: (a, b), h1.GuardKind.DIFFERENT: (a, b),
            }.get(kind, ())
            require(count <= 16, "invalid rooted box count")
            boxes = []
            for _ in range(count):
                op, arg = h1.Op(reader.get(8)), reader.get(8)
                ports = box_types(op, arg, tags, table_types, heads)
                boxes.append(h1.Box(op, tuple(reader.get(5) for _ in ports), arg))
            reader.align()
            clauses.append(h1.Clause(h1.Guard(kind, operands, aux), boxes))
        require(reader.position == ends[i], "invalid rooted definition boundary")
        definitions.append(h1.Def(head, clauses))
    library = h1.Library(sorts, tables, definitions, 0)
    if heads[0]:
        _validate(library, None)
    else:
        # H1's formation rules apply to private definitions with no answer port.
        dummy = h1.Def((h1.BOOL,), (h1.Clause(h1.Guard(h1.GuardKind.TRUE), ()),))
        _validate(h1.Library(sorts, tables, (dummy,), 0), None)
        dependencies = []
        unconditional = {}
        for i, definition in enumerate(definitions):
            require(all(ordinal(s, len(sorts) + 3) for s in definition.sorts),
                    "invalid rooted sort")
            _guards(library, definition, tags, None)
            edges = []
            for clause in definition.clauses:
                _clause_types(library, definition.sorts, clause, tags, table_types, heads, None)
                edges.extend((b.auxiliary, b.op == h1.Op.SPLIT) for b in clause.boxes
                             if b.op in (h1.Op.CALL, h1.Op.SPLIT))
            dependencies.append(edges)
            if definition.clauses[0].guard.kind == h1.GuardKind.TRUE:
                unconditional[i] = {target for target, split in edges if not split}
        _strata(dependencies, unconditional)
    require(h1.canonical_skill(library, 0) == blob, "noncanonical definition key")
    return len(heads[0])


def table_arity(key, signature=None):
    require(type(key) is tuple and len(key) == 2, "invalid table key")
    columns, rows = key
    require(type(columns) is tuple, "invalid table columns")
    sizes = []
    for column in columns:
        if signature is not None and column == ("Label", i1_syntax.label_codes(signature)):
            require(0 < len(column[1]) <= 16, "invalid Label alphabet")
            sizes.append(len(column[1]))
        else:
            require(ordinal(column, 11) and column > 0, "invalid Enum cardinality")
            sizes.append(column)
    require(1 <= len(sizes) <= 5 and
            type(rows) is tuple and 1 <= len(rows) <= 200 and
            all(type(row) is tuple and len(row) == len(sizes) and
                all(ordinal(a, n) for a, n in zip(row, sizes)) for row in rows),
            "invalid table key")
    require(rows == tuple(sorted(set(rows))), "noncanonical table rows")
    return len(sizes)


def cap_key(key, shape):
    require(type(key) is tuple and len(key) == shape and shape in (2, 3),
            "invalid cap key shape")
    kind, mask = key[0], key[-1]
    require(type(kind) is str and kind in ("def", "table") and
            ordinal(mask, 256 if kind == "def" else 32),
            "invalid cap kind or mask")


def policy(value, weights):
    if weights and value is None:
        return None
    if not isinstance(value, (tuple, list)):
        if weights:
            value = number(value)
            require(value >= 0, "negative weight")
        else:
            require(ordinal(value, None), "invalid cap")
        return value
    result = {}
    shape = None
    for pair in value:
        require(type(pair) in (list, tuple) and len(pair) == 2, "invalid policy pair")
        key, amount = pair
        if weights:
            require(type(key) is str and key in (H1_WEIGHTS | DEFAULT_WEIGHTS.keys()), "invalid weight key")
            amount = number(amount)
            require(amount >= 0, "negative weight")
        else:
            require(type(key) is tuple, "invalid cap key")
            shape = len(key) if shape is None else shape
            cap_key(key, shape)
            require(ordinal(amount, None), "invalid cap")
        require(key not in result, "duplicate policy key")
        result[key] = amount
    return tuple(result.items())


@dataclass(frozen=True)
class Parameters:
    H: object
    alpha: object = 0
    rho: object = Fraction(1, 8)
    auto_cap: object = 32
    w_j: object = None
    w_stage: object = 1
    w_edge: object = Fraction(1, 8)
    c: object = 8
    gamma: object = 1
    c_B: object = 1
    c_T: object = Fraction(1, 10**6)
    c_P: object = Fraction(1, 10**4)
    relative_gap: object = Fraction(1, 100)
    wall_clock: object = 30

    def __post_init__(self):
        for field in fields(self):
            name = field.name
            value = getattr(self, name)
            value = policy(value, name == "w_j") if name in ("w_j", "auto_cap") else number(value)
            object.__setattr__(self, name, value)
        require(all(getattr(self, n) >= 0 for n in
                    ("H", "c", "w_stage", "w_edge", "gamma", "wall_clock")),
                "negative threshold, fee or budget")
        require(all(getattr(self, n) > 0 for n in ("c_B", "c_T", "c_P")),
                "deployment prices must be positive")
        require(0 <= self.alpha < 1 and 0 < self.rho <= 1 and 0 <= self.relative_gap < 1,
                "invalid repetition, discount or gap")


@dataclass(frozen=True)
class Problem:
    signature: h1.PublicSignature
    public_sorts: tuple
    tasks: tuple
    pool: tuple
    parameters: Parameters
    test_ids: tuple
    profile: h1.Profile = h1.Profile()
    dialect: str = "h1"

    def __post_init__(self):
        for name in ("public_sorts", "tasks", "pool", "test_ids"):
            object.__setattr__(self, name, tuple(getattr(self, name)))
        object.__setattr__(self, "test_ids", tuple(tuple(ids) for ids in self.test_ids))
        require(isinstance(self.parameters, Parameters) and isinstance(self.profile, h1.Profile),
                "invalid parameters or profile")
        require(self.dialect in ("h1", "i1"), "unknown H3 dialect")
        semantic = self.dialect == "i1"
        require(isinstance(self.signature, i1_syntax.PublicSignature) if semantic else
                isinstance(self.signature, h1.PublicSignature), "invalid public signature")
        weights = self.parameters.w_j
        if semantic and weights is not None:
            require(isinstance(weights, tuple), "I1 requires named weights")
            prices = dict(weights)
            require(prices.get("ROW", 1) == 1 and all(
                name in DEFAULT_WEIGHTS and amount > 0 for name, amount in weights),
                "invalid I1 weight policy")
            deliberate = min((amount for name, amount in weights if DEFAULT_WEIGHTS[name] == 1),
                             default=1)
            require(all(amount < min(1, deliberate) for name, amount in weights
                        if DEFAULT_WEIGHTS[name] < 1), "invalid I1 perceptual weight")
        elif isinstance(weights, tuple):
            require(dict(weights).keys() <= H1_WEIGHTS, "invalid H1 weight key")
        caps = self.parameters.auto_cap
        if isinstance(caps, tuple):
            for key, _ in caps:
                if len(key) == 3:
                    kind, structural, mask = key
                    if kind == "table":
                        arity = table_arity(structural, self.signature if semantic else None)
                    elif semantic:
                        require(type(structural) is bytes, "definition key must be bytes")
                        rooted = i1_codec._decode(structural, self.signature, rooted=True)
                        require(i1_canonical.canonical_skill(rooted, 0) == structural,
                                "noncanonical definition key")
                        arity = len(rooted.definitions[0].sorts)
                    else:
                        arity = rooted_arity(structural)
                    require(mask < 1 << arity, "cap mask exceeds structural arity")
        require(self.pool and all(type(blob) is bytes for blob in self.pool) and
                len(set(self.pool)) == len(self.pool), "expected distinct frozen byte images")
        require(self.tasks and len(self.tasks) == len(self.test_ids) and
                all(isinstance(task, TaskSpec) and len(task.rows) == len(ids) and
                    all(type(i) in (str, bytes, int) for i in ids)
                    for task, ids in zip(self.tasks, self.test_ids)), "invalid tasks or occurrence IDs")
        require(len({t.task_id for t in self.tasks}) == len(self.tasks), "duplicate task ID")
        require(all(row.prompt.signature == self.signature for t in self.tasks for row in t.rows),
                "occurrence signature mismatch")

    def admit(self, blob):
        if self.dialect == "i1":
            lib = i1_codec.decode(blob, self.signature, L=self.profile.L)
            require(lib.sorts[:len(self.public_sorts)] == self.public_sorts,
                    "image has the wrong public sort prefix")
            require(i1_codec.encode(lib, self.signature, L=self.profile.L) == blob,
                    "image did not round trip")
            return lib
        lib = h1.decode(blob, self.signature, L=self.profile.L)
        normalized = normalize(lib, self.signature, self.public_sorts)
        require(h1.encode(normalized, self.signature, L=self.profile.L) == blob and
                h1.encode(lib, self.signature, L=self.profile.L) == blob,
                "image is not normalized or did not round trip")
        return lib
