"""C4 symbolic discovery and lowering into the canonical C2 instruction set.

Discovery and exact certificates run offline. Compiled controllers see only
the public C1 inscription and carry no arithmetic or semantic oracle.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd
from types import MappingProxyType

from . import c1, c2, c3a, c5
from .c2 import Image, Lit, Op, Reg, Table, ins

_DIGITS = tuple(range(10))
_ADD_MODES = tuple(c3a.ChainMode(mode.tag, mode.ports[:2], mode.ports[2])
                   for mode in c1.ADD_MODES[:2])
I1_TAG, SEP_TAG, ZX_TAG = 24, 25, 26
IP, IM, C, PAIR, SUB, J, WHOLE, HP, HM, MEET, CLOSED = range(70, 81)
G, X, H, WIRE, PORT = 30, 34, 38, 39, 40
_FIRST, _SECOND = c1.FIELD_SLOTS
_NEXT = c1.NEXT
_OWNER, _MATE, _PARENT = 3, 4, 5
_NULL = Lit(None)


def powers_of_ten(word: c1.Word) -> tuple[int, int]:
    """Affine suffix reading from a sum of independent place contributions."""
    return 10 ** len(word), sum(digit * 10 ** i for i, digit in enumerate(reversed(word)))


def digit_fold(word: c1.Word) -> tuple[int, int]:
    """Affine suffix reading by successive decimal extensions."""
    factor, constant = 1, 0
    for digit in word:
        factor, constant = 10 * factor, 10 * constant + digit
    return factor, constant


@dataclass(frozen=True)
class DecimalSearch:
    codec: c3a.Codec
    rejected_codecs: tuple[tuple[c3a.Codec, c1.Word], ...]
    rows: tuple[tuple[int, int, int, int], ...]
    representatives: tuple[c3a.Row, ...]
    edges: tuple[c3a.Edge, ...]
    rejected_extensions: int
    tables: tuple[Table, ...]


@dataclass(frozen=True)
class DecimalDiscovery:
    powers: DecimalSearch
    fold: DecimalSearch
    image: Image


def _residual(words: c3a.Row, reading: Callable[[c1.Word], tuple[int, int]]):
    (ax, bx), (ay, by), (az, bz) = map(reading, words)
    divisor = gcd(ax, ay, az)
    constant = bx + by - bz
    if constant % divisor == 0:
        return ax // divisor, ay // divisor, -az // divisor, constant // divisor
    return None


def _decimal_search(reading: Callable[[c1.Word], tuple[int, int]]):
    rejected = []
    surviving = []
    for reverse, padding in product((False, True), _DIGITS):
        codec = c3a.Codec(reverse, padding)
        witnesses = ((1, padding), (padding, 1)) if padding else ((1, padding),)
        counterexample = next((word for word in witnesses
                               if codec.decode(codec.encode(word, len(word))) != word), None)
        if counterexample is None:
            surviving.append(codec)
        else:
            rejected.append((codec, counterexample))
    codec, = surviving
    # Reversal puts the canonical nonzero leading digit at the padding boundary.
    if codec != c3a.Codec(True, 0):
        raise ValueError("decimal search did not find the certified canonical codec")

    representatives = [((), (), ())]
    rows = [_residual(representatives[0], reading)]
    edges = []
    rejected_extensions = 0
    for source, suffixes in enumerate(representatives):
        for event in product(_DIGITS, repeat=3):
            child = tuple((digit,) + suffix for digit, suffix in zip(event, suffixes))
            row = _residual(child, reading)
            if row is None:
                rejected_extensions += 1
                continue
            if row not in rows:
                if len(rows) == 2:
                    raise ValueError("decimal search exceeded its frozen two-state bound")
                rows.append(row)
                representatives.append(child)
            edges.append((source, event, rows.index(row)))

    # C3 lowers projected actions regardless of how they were certified.
    states = tuple(range(len(rows)))
    layers = (tuple(edges),)
    assignment = (states, states)
    status, cells = c3a._impose_cells(layers, _ADD_MODES, assignment, _DIGITS,
                                     len(states), codec.blank)
    if status != "fitted":
        raise ValueError(f"decimal symbolic projection failed: {status}")
    layout = c3a._compile_chain(codec, (0, 0), _ADD_MODES, _DIGITS, assignment, layers, cells)
    tables = tuple(layout.image.tables[index] for vector in layout.vectors for index in vector)
    return DecimalSearch(codec, tuple(rejected), tuple(rows), tuple(representatives),
                         tuple(edges), rejected_extensions, tables), layout.image


def discover_decimal() -> DecimalDiscovery:
    """Fit carry and borrow from two affine presentations with zero solved rows."""
    powers, image = _decimal_search(powers_of_ten)
    fold, fold_image = _decimal_search(digit_fold)
    if powers != fold or image.canonical_bytes != fold_image.canonical_bytes:
        raise ValueError("decimal symbolic presentations disagree")
    return DecimalDiscovery(powers, fold, image)


Term = int | tuple["Term", ...]
Separation = tuple[tuple[int, Term], ...]


@dataclass(frozen=True)
class EuclidDiscovery:
    intersections: tuple[tuple[Term, bool], ...]
    normals: tuple[tuple[Term, bool], ...]
    separations: tuple[tuple[Separation, bool], ...]
    i1_term: Term
    plane_witness: Separation
    split_witness: Separation
    i1_image: Image
    plane_image: Image
    split_image: Image


def _intersection_trials():
    # In units of AB the two named leaves have first coordinates 0 and 1.
    for point in range(2):
        yield point, all((point - center) ** 2 == 1 for center in range(2))

    for sign, (p, q, s, t) in product((IP, IM), product(range(2), repeat=4)):
        radius2, second_radius2, distance2 = (q - p) ** 2, (t - s) ** 2, (s - p) ** 2
        passes = False
        if min(radius2, second_radius2, distance2) > 0:
            along = Fraction(distance2 + radius2 - second_radius2, 2 * distance2)
            height2 = Fraction(radius2, distance2) - along ** 2
            center_x = p + along * (s - p)
            # Positive height gives the unique signed square root in every allowed field.
            passes = height2 > 0 and all((center_x - center) ** 2 + height2 * distance2 == 1
                                         for center in range(2))
        yield (sign, (C, p, q), (C, s, t)), passes


# Sparse polynomials in Z[b,u,v,lambda,s,t]. A monomial is a sorted tuple
# of variable names with repeated names representing higher powers.
_Polynomial = dict[tuple[str, ...], int]


def _poly_sum(terms: Iterable[tuple[tuple[str, ...], int]]) -> _Polynomial:
    coefficients: _Polynomial = {}
    for monomial, coefficient in terms:
        coefficients[monomial] = coefficients.get(monomial, 0) + coefficient
    return {monomial: coefficient for monomial, coefficient in coefficients.items() if coefficient}


def _poly_mul(left: _Polynomial, right: _Polynomial) -> _Polynomial:
    return _poly_sum((tuple(sorted(a + b)), x * y)
                     for a, x in left.items() for b, y in right.items())


def _poly_neg(poly: _Polynomial) -> _Polynomial:
    return {monomial: -coefficient for monomial, coefficient in poly.items()}


def _vector_sub(left, right):
    return tuple(_poly_sum((*x.items(), *_poly_neg(y).items())) for x, y in zip(left, right))


def _vector_scale(poly, vector):
    return tuple(_poly_mul(poly, coordinate) for coordinate in vector)


def _normal_trials():
    b, u, v, lam, s, t = ({(name,): 1} for name in ("b", "u", "v", "lambda", "s", "t"))
    a, end, x = ({}, {}), (b, {}), (u, v)
    # The angle and side givens force Y = B - lambda X with lambda > 0.
    y = _vector_sub(end, _vector_scale(lam, x))
    points = a, end, x, y
    # Q - P = B + t(Y - B) - sX.
    displacement = _vector_sub(
        _vector_sub(end, _vector_scale(_poly_neg(t), _vector_sub(y, end))),
        _vector_scale(s, x),
    )
    differences = [
        ((SUB, i, j), _vector_sub(points[i], points[j]))
        for j, i in product(range(4), repeat=2)
    ]
    rotations = [((J, term), (_poly_neg(dy), dx)) for term, (dx, dy) in differences]
    for term, vector in (*differences, *rotations):
        projection = _poly_sum(item for left, right in zip(vector, displacement)
                               for item in _poly_mul(left, right).items())
        # A single nonzero monomial in the variables known nonzero suffices.
        passes = len(projection) == 1 and set(next(iter(projection))) <= {"b", "v", "lambda"}
        yield term, passes


_REGION_SIGNS = {WHOLE: 3, HP: 1, HM: 2}


def accepts_separation(witness: object, certified_normals: Iterable[Term]) -> bool:
    """Check the region list covers both strict sides using certified normals."""
    if not isinstance(witness, tuple):
        return False
    normals = tuple(certified_normals)
    cover = 0
    for item in witness:
        if not isinstance(item, tuple) or len(item) != 2:
            return False
        region, normal = item
        if type(region) is not int or region not in _REGION_SIGNS or normal not in normals:
            return False
        cover |= _REGION_SIGNS[region]
    return cover == 3


def _term_names(term: Term):
    if isinstance(term, int):
        yield term
    else:
        for child in term[1:]:
            yield from _term_names(child)


def _witness_trees(tag: int, witness: Term | Separation):
    if tag == I1_TAG:
        return (witness,)
    return tuple((PAIR, (region,), normal) for region, normal in witness)


def _compile_geometry(tag: int, witness: Term | Separation) -> Image:
    asm = c3a._Assembler()
    emit = asm.emit
    root, parent, first, second, cursor, temporary = map(Reg, range(6))
    frames = (first, second)
    trees = _witness_trees(tag, witness)
    emit(Op.READ, temporary, root)
    emit(Op.NE, temporary, Lit(tag), "fail")
    names = sorted({name for tree in trees for name in _term_names(tree)})
    name_regs = dict(zip(names, map(Reg, range(6, 8))))
    for name, register in name_regs.items():
        emit(Op.FOLLOW, register, root, name)
        emit(Op.READ, register, register)

    def build(tree, destination, free):
        if isinstance(tree, int):
            emit(Op.ALLOC, destination, name_regs[tree])
            return
        label, *children = tree
        emit(Op.ALLOC, destination, Lit(label))
        for slot, child in zip(c1.FIELD_SLOTS, children):
            handle = next(free)
            build(child, handle, free)
            emit(Op.LINK, destination, slot, handle)

    answer = Reg(8)
    if tag == I1_TAG:
        build(trees[0], answer, map(Reg, range(9, 15)))
    else:
        emit(Op.ALLOC, parent, Lit(MEET))
        for frame, (region, _) in zip(frames, witness):
            emit(Op.ALLOC, frame, Lit(region))
            emit(Op.LINK, frame, _PARENT, parent)
        for index, (region, _) in enumerate(witness):
            emit(Op.COPY, cursor, frames[index])
            emit(Op.READ, temporary, cursor)
            emit(Op.NE, temporary, Lit(region), "fail")
            emit(Op.FOLLOW, temporary, cursor, _PARENT)
            emit(Op.NE, temporary, parent, "fail")
            build(trees[index], Reg(8 + index), map(Reg, range(10, 15)))
            emit(Op.RELABEL, cursor, Lit(CLOSED))
            emit(Op.FOLLOW, cursor, cursor, _PARENT)
        for frame in frames[:len(witness)]:
            emit(Op.READ, temporary, frame)
            emit(Op.NE, temporary, Lit(CLOSED), "fail")
        emit(Op.RELABEL, cursor, Lit(CLOSED))
        for index in range(1, len(witness)):
            emit(Op.LINK, Reg(7 + index), _NEXT, Reg(8 + index))

    emit(Op.STOP, answer)
    asm.mark("fail")
    emit(Op.FAIL)
    return Image(asm.instructions(), ())


def discover_euclid() -> EuclidDiscovery:
    """Find bounded, universally certified witnesses for I.1 and I.27."""
    intersections = tuple(_intersection_trials())
    i1_term = next(term for term, passes in intersections if passes)
    normals = tuple(_normal_trials())
    certificates = tuple(normal for normal, passes in normals if passes)
    pairs = tuple(product(_REGION_SIGNS, certificates))
    separations = tuple((witness, accepts_separation(witness, certificates))
                        for size in range(3) for witness in product(pairs, repeat=size))
    plane = next(witness for witness, passes in separations
                 if passes and tuple(region for region, _ in witness) == (WHOLE,))
    split = next(witness for witness, passes in separations
                 if passes and tuple(region for region, _ in witness) == (HP, HM))
    return EuclidDiscovery(intersections, normals, separations, i1_term, plane, split,
                           _compile_geometry(I1_TAG, i1_term),
                           _compile_geometry(SEP_TAG, plane),
                           _compile_geometry(SEP_TAG, split))


def _incidence(labels: list[int], links: list[list[int | None]]) -> c1.Incidence:
    """Render from entry zero in C2's ordered breadth-first submission format."""
    order = [0]
    positions = {0: 0}
    for node in order:
        for target in links[node]:
            if target is not None and target not in positions:
                positions[target] = len(order)
                order.append(target)
    if len(order) != len(labels):
        raise ValueError("C4 inscription contains unreachable occurrences")
    return c1.Incidence(
        tuple(labels[node] for node in order),
        tuple(tuple(positions[target] if target is not None else None
                    for target in links[node]) for node in order),
        (0,),
    )


def geometry_prompt(tag: int, names: tuple[int, ...] | None = None) -> c1.Incidence:
    """Print only the given named roles of the selected geometry schema."""
    if tag not in (I1_TAG, SEP_TAG):
        raise ValueError("unknown C4 geometry schema")
    count = 2 if tag == I1_TAG else 4
    names = (95, 94, 93, 92)[:count] if names is None else tuple(names)
    if len(names) != count or len(set(names)) != count:
        raise ValueError("geometry prompt requires one distinct name per role")
    fields = tuple(range(1, count + 1)) + c1.EMPTY_SLOTS[count:]
    return c1.Incidence((tag, *names), (fields,) + (c1.EMPTY_SLOTS,) * count, (0,))


def geometry_answer(prompt: c1.Incidence, witness: Term | Separation) -> c1.Incidence:
    """Render a proposed symbolic witness with the names supplied by the prompt."""
    root, = prompt.entries
    tag = prompt.labels[root]
    if tag not in (I1_TAG, SEP_TAG):
        raise ValueError("unknown C4 geometry schema")
    labels: list[int] = []
    links: list[list[int | None]] = []

    def build(tree):
        node = len(labels)
        if isinstance(tree, int):
            label, children = prompt.labels[prompt.links[root][tree]], ()
        else:
            label, *children = tree
        labels.append(label)
        links.append(list(c1.EMPTY_SLOTS))
        for slot, child in zip(c1.FIELD_SLOTS, children):
            links[node][slot] = build(child)
        return node

    previous = None
    for tree in _witness_trees(tag, witness):
        node = build(tree)
        if previous is not None:
            links[previous][_NEXT] = node
        previous = node
    if previous is None:
        raise ValueError("cannot submit an empty geometry witness")
    return _incidence(labels, links)


Gaussian = tuple[int, int]
Tensor = tuple[int, tuple[Gaussian, ...]]
Vertex = tuple[int, int, int]
_ZX_ARITIES = range(4)
_ZX_PHASES = ((1, 0), (0, 1), (-1, 0), (0, -1))
_ZX_FAMILIES = {G: tuple(range(G, X)), X: tuple(range(X, H)), H: (H,), WIRE: (WIRE,)}


def _vertex_labels(m: int, n: int):
    return range(G, H + (m == n == 1))


def tensor(m: int, n: int, label: int) -> Tensor:
    """Exact row-major Gaussian integers over a common power of sqrt(2)."""
    if m not in _ZX_ARITIES or n not in _ZX_ARITIES:
        raise ValueError("ZX arity exceeds the frozen search bound")
    indices = product(range(2 ** n), range(2 ** m))
    if label == WIRE and m == n and m in (0, 1):
        return 0, tuple((int(i == j), 0) for i, j in indices)
    if label not in _vertex_labels(m, n):
        raise ValueError("unsupported ZX tensor label at the requested arity")
    if label == H:
        return 1, ((1, 0), (1, 0), (1, 0), (-1, 0))
    if label in _ZX_FAMILIES[G]:
        real, imag = _ZX_PHASES[label - G]
        entries = []
        for i, j in indices:
            all_one = i == 2 ** n - 1 and j == 2 ** m - 1
            entries.append((int(i == j == 0) + real * all_one, imag * all_one))
        return 0, tuple(entries)

    real, imag = _ZX_PHASES[label - X]
    entries = []
    for i, j in indices:
        sign = (-1) ** (i.bit_count() + j.bit_count())
        entries.append((1 + real * sign, imag * sign))
    return m + n, tuple(entries)


def contract(left: Tensor, right: Tensor, k: int) -> Tensor:
    """Join two tensors along k ordered wires by summing their common indices."""
    left_e, left_entries = left
    right_e, right_entries = right
    size = 2 ** k
    inputs, outputs = len(left_entries) // size, len(right_entries) // size
    entries = []
    for i, j in product(range(outputs), range(inputs)):
        real = imag = 0
        for inner in range(size):
            a, b = right_entries[i * size + inner]
            c, d = left_entries[inner * inputs + j]
            real += a * c - b * d
            imag += a * d + b * c
        entries.append((real, imag))
    return left_e + right_e, tuple(entries)


def tensor_key(value: Tensor) -> Tensor:
    """Canonical exact key on tensors with a common boundary and exponent <= 12."""
    exponent, entries = value
    factor = 1 << (6 - exponent // 2)
    parity = exponent % 2 if any(real or imag for real, imag in entries) else 0
    return parity, tuple((factor * real, factor * imag) for real, imag in entries)


@dataclass(frozen=True)
class ZXDiscovery:
    counts: tuple[int, int, int, int]
    identities: frozenset[Vertex]
    blocks: Mapping[tuple[int, int], Mapping[tuple[int, int], int]]
    image: Image


def discover_zx() -> ZXDiscovery:
    """Search every bounded sequential patch for exact smaller tensors."""
    vertices = {(m, n, label): tensor(m, n, label)
                for m, n in product(_ZX_ARITIES, repeat=2) for label in _vertex_labels(m, n)}
    buckets = {}
    for (m, n, label), value in vertices.items():
        buckets.setdefault((m, n, tensor_key(value)), set()).add(label)
    wires = {(m, m, tensor_key(tensor(m, m, WIRE))) for m in (0, 1)}
    identities = frozenset((m, n, label) for (m, n, label), value in vertices.items()
                           if (m, n, tensor_key(value)) in wires)

    pair_count = matching_pairs = target_hits = 0
    uniform_targets = {}
    for m, n, k in product(_ZX_ARITIES, _ZX_ARITIES, range(1, 4)):
        for a, b in product(_vertex_labels(m, k), _vertex_labels(k, n)):
            value = contract(vertices[m, k, a], vertices[k, n, b], k)
            key = m, n, tensor_key(value)
            targets = buckets.get(key, set()) | ({WIRE} if key in wires else set())
            pair_count += 1
            matching_pairs += bool(targets)
            target_hits += len(targets)
            uniform_targets.setdefault((a, b), set(targets)).intersection_update(targets)

    blocks = {}
    for left, right in product((G, X, H), repeat=2):
        cues = tuple(product(_ZX_FAMILIES[left], _ZX_FAMILIES[right]))
        for family in (WIRE, G, X, H):
            choices = {cue: min(uniform_targets[cue].intersection(_ZX_FAMILIES[family]), default=None)
                       for cue in cues}
            if None not in choices.values():
                blocks[left, right] = MappingProxyType(choices)
                break
    counts = len(vertices), pair_count, matching_pairs, target_hits
    return ZXDiscovery(counts, identities, MappingProxyType(blocks), _compile_zx(identities, blocks))


def _compile_zx(identities, blocks) -> Image:
    spider = next(block for block in blocks.values() if len(block) == 16)
    (wire_cues,) = next(tuple(block) for block in blocks.values()
                        if set(block.values()) == {WIRE})
    left_gate, right_gate = map(Lit, wire_cues)
    (identity,) = {label for _, _, label in identities}.intersection(spider.values())
    labels = tuple(sorted({left for left, _ in spider}))
    table = Table(labels[0], labels[0], tuple(
        tuple((spider[a, b], 0) for b in labels) for a in labels
    ))

    asm = c3a._Assembler()
    emit, mark = asm.emit, asm.mark
    (public, paper, public_owner, paper_owner, public_port, paper_port, mate,
     mate_owner, paper_mate, lookup, paper_lookup) = map(Reg, range(11))
    port_label = Lit(PORT)

    # Copy the vertex list and each ordered port list, retaining the owners.
    emit(Op.READ, paper, public)
    emit(Op.NE, paper, Lit(ZX_TAG), "fail")
    emit(Op.ALLOC, paper, Lit(ZX_TAG))
    for side in c1.FIELD_SLOTS:
        emit(Op.ALLOC, public_owner, port_label)
        emit(Op.LINK, paper, side, public_owner)
    emit(Op.COPY, public_owner, public)
    emit(Op.COPY, paper_owner, paper)
    mark("vertex")
    emit(Op.FOLLOW, public_owner, public_owner, _NEXT)
    emit(Op.EQ, public_owner, _NULL, "wire_pass")
    emit(Op.READ, public_port, public_owner)
    emit(Op.ALLOC, paper_port, public_port)
    emit(Op.LINK, paper_owner, _NEXT, paper_port)
    emit(Op.COPY, paper_owner, paper_port)
    for side in c1.FIELD_SLOTS:
        loop, done = f"copy_ports_{side}", f"ports_end_{side}"
        emit(Op.FOLLOW, public_port, public_owner, side)
        emit(Op.EQ, public_port, _NULL, done)
        emit(Op.ALLOC, paper_port, port_label)
        emit(Op.LINK, paper_owner, side, paper_port)
        mark(loop)
        emit(Op.LINK, paper_port, _OWNER, paper_owner)
        emit(Op.FOLLOW, public_port, public_port, _NEXT)
        emit(Op.EQ, public_port, _NULL, done)
        emit(Op.ALLOC, mate, port_label)
        emit(Op.LINK, paper_port, _NEXT, mate)
        emit(Op.COPY, paper_port, mate)
        emit(Op.JUMP, loop)
        mark(done)
    emit(Op.JUMP, "vertex")

    # Materialize every mate by lockstep owner and port walks on the two copies.
    mark("wire_pass")
    emit(Op.COPY, public_owner, public)
    emit(Op.COPY, paper_owner, paper)
    mark("source")
    emit(Op.FOLLOW, public_port, public_owner, _SECOND)
    emit(Op.FOLLOW, paper_port, paper_owner, _SECOND)
    mark("wire")
    emit(Op.EQ, public_port, _NULL, "next_owner")
    emit(Op.FOLLOW, mate, public_port, _MATE)
    emit(Op.FOLLOW, mate_owner, mate, _OWNER)
    emit(Op.NE, mate_owner, _NULL, "internal_mate")
    emit(Op.FOLLOW, paper_mate, paper, _FIRST)
    emit(Op.JUMP, "link_mates")
    mark("internal_mate")
    emit(Op.COPY, lookup, public)
    emit(Op.COPY, paper_lookup, paper)
    mark("find_owner")
    emit(Op.FOLLOW, lookup, lookup, _NEXT)
    emit(Op.FOLLOW, paper_lookup, paper_lookup, _NEXT)
    emit(Op.NE, lookup, mate_owner, "find_owner")
    emit(Op.FOLLOW, lookup, lookup, _FIRST)
    emit(Op.FOLLOW, paper_mate, paper_lookup, _FIRST)
    mark("find_port")
    emit(Op.EQ, lookup, mate, "link_mates")
    emit(Op.FOLLOW, lookup, lookup, _NEXT)
    emit(Op.FOLLOW, paper_mate, paper_mate, _NEXT)
    emit(Op.JUMP, "find_port")
    mark("link_mates")
    emit(Op.LINK, paper_port, _MATE, paper_mate)
    emit(Op.LINK, paper_mate, _MATE, paper_port)
    emit(Op.FOLLOW, public_port, public_port, _NEXT)
    emit(Op.FOLLOW, paper_port, paper_port, _NEXT)
    emit(Op.JUMP, "wire")
    mark("next_owner")
    emit(Op.FOLLOW, public_owner, public_owner, _NEXT)
    emit(Op.FOLLOW, paper_owner, paper_owner, _NEXT)
    emit(Op.NE, public_owner, _NULL, "source")

    # Recognize a singly joined pair before mutating the owned copy.
    left, right, left_label, right_label, inner_out, inner_in = map(Reg, range(2, 8))
    result, exterior_in, exterior_out, remainder, result_label, cursor = map(Reg, range(8, 14))
    emit(Op.FOLLOW, left, paper, _NEXT)
    emit(Op.EQ, left, _NULL, "fail")
    emit(Op.FOLLOW, right, left, _NEXT)
    emit(Op.EQ, right, _NULL, "fail")
    emit(Op.READ, left_label, left)
    emit(Op.READ, right_label, right)
    for vertex, side, port in ((left, _SECOND, inner_out), (right, _FIRST, inner_in)):
        emit(Op.FOLLOW, port, vertex, side)
        emit(Op.EQ, port, _NULL, "fail")
        emit(Op.FOLLOW, result, port, _NEXT)
        emit(Op.NE, result, _NULL, "fail")
    emit(Op.FOLLOW, result, inner_out, _MATE)
    emit(Op.NE, result, inner_in, "fail")
    emit(Op.FOLLOW, exterior_in, left, _FIRST)
    emit(Op.FOLLOW, exterior_out, right, _SECOND)
    emit(Op.FOLLOW, remainder, right, _NEXT)
    emit(Op.PROBE, 0, left_label, right_label, result_label, cursor)
    emit(Op.NE, result_label, Lit(c2.MISS), "fuse")
    emit(Op.NE, left_label, left_gate, "fail")
    emit(Op.NE, right_label, right_gate, "fail")
    emit(Op.JUMP, "splice")

    mark("fuse")
    emit(Op.ALLOC, result, result_label)
    emit(Op.LINK, result, _FIRST, exterior_in)
    emit(Op.LINK, result, _SECOND, exterior_out)
    emit(Op.LINK, result, _NEXT, remainder)
    emit(Op.LINK, paper, _NEXT, result)
    for side, head in enumerate((exterior_in, exterior_out)):
        loop, done = f"reattach_{side}", f"reattached_{side}"
        emit(Op.COPY, cursor, head)
        mark(loop)
        emit(Op.EQ, cursor, _NULL, done)
        emit(Op.LINK, cursor, _OWNER, result)
        emit(Op.FOLLOW, cursor, cursor, _NEXT)
        emit(Op.JUMP, loop)
        mark(done)

    emit(Op.NE, result_label, Lit(identity), "submit")
    for head in (exterior_in, exterior_out):
        emit(Op.EQ, head, _NULL, "submit")
        emit(Op.FOLLOW, cursor, head, _NEXT)
        emit(Op.NE, cursor, _NULL, "submit")

    mark("splice")
    emit(Op.FOLLOW, exterior_in, exterior_in, _MATE)
    emit(Op.FOLLOW, exterior_out, exterior_out, _MATE)
    emit(Op.LINK, exterior_in, _MATE, exterior_out)
    emit(Op.LINK, exterior_out, _MATE, exterior_in)
    emit(Op.LINK, paper, _NEXT, remainder)
    mark("submit")
    emit(Op.STOP, paper)
    mark("fail")
    emit(Op.FAIL)
    return Image(asm.instructions(), (table,))


def zx_graph(vertices: Iterable[Vertex], wires: Iterable[int]) -> c1.Incidence:
    """Render ordered vertices and a source-to-sink port permutation.

    In each direction port zero is the boundary. The other ports are indexed
    by vertex list order, then by port order. Root input is the boundary sink
    and root output is the boundary source.
    """
    vertices, wires = tuple(vertices), tuple(wires)
    _validate_zx(vertices, wires)
    labels = [ZX_TAG, PORT, PORT]
    links = [list(c1.EMPTY_SLOTS) for _ in labels]
    links[0][_FIRST], links[0][_SECOND] = 1, 2
    sinks, sources = [1], [2]
    previous = 0
    for m, n, label in vertices:
        owner = len(labels)
        labels.append(label)
        links.append(list(c1.EMPTY_SLOTS))
        links[previous][_NEXT] = owner
        previous = owner
        for side, degree, ports in ((_FIRST, m, sinks), (_SECOND, n, sources)):
            node, slot = owner, side
            for _ in range(degree):
                port = len(labels)
                labels.append(PORT)
                links.append(list(c1.EMPTY_SLOTS))
                links[port][_OWNER] = owner
                links[node][slot] = port
                ports.append(port)
                node, slot = port, _NEXT
    for source, sink_index in zip(sources, wires):
        sink = sinks[sink_index]
        links[source][_MATE] = sink
        links[sink][_MATE] = source
    return _incidence(labels, links)


def _validate_zx(vertices: tuple[Vertex, ...], wires: tuple[int, ...]) -> None:
    if len(vertices) > 12 or any(m not in _ZX_ARITIES or n not in _ZX_ARITIES
                                 or label not in _vertex_labels(m, n)
                                 for m, n, label in vertices):
        raise ValueError("invalid vertex in bounded C4 ZX inscription")
    source_owners = [None]
    sink_owners = [None]
    for i, (m, n, _) in enumerate(vertices):
        source_owners.extend([i] * n)
        sink_owners.extend([i] * m)
    if (len(wires) != len(source_owners) or len(wires) != len(sink_owners)
            or any(type(wire) is not int for wire in wires)
            or set(wires) != set(range(len(sink_owners)))):
        raise ValueError("ZX wires must bijectively join sources to sinks")

    successors = [[] for _ in vertices]
    incoming = [0] * len(vertices)
    for source, wire in zip(source_owners, wires):
        sink = sink_owners[wire]
        if source is not None and sink is not None:
            successors[source].append(sink)
            incoming[sink] += 1
    ready = [vertex for vertex, count in enumerate(incoming) if count == 0]
    for vertex in ready:
        for sink in successors[vertex]:
            incoming[sink] -= 1
            if incoming[sink] == 0:
                ready.append(sink)
    if len(ready) != len(vertices):
        raise ValueError("C4 ZX diagrams must be acyclic")


def zx_structure(raw: c1.Incidence) -> tuple[tuple[Vertex, ...], tuple[int, ...]]:
    """Read the ordered vertices and verify ownership and reciprocal mates."""
    root, = raw.entries
    if raw.labels[root] != ZX_TAG:
        raise ValueError("expected a C4 ZX inscription")
    seen = {root}
    vertices = []
    sinks, sources = [], []

    def visit(node, allowed):
        if node is None or node in seen or any(slot not in allowed and value is not None
                                               for slot, value in enumerate(raw.links[node])):
            raise ValueError("malformed ZX occurrence")
        seen.add(node)

    owner = root
    while owner is not None:
        counts = []
        for side, port_list in ((_FIRST, sinks), (_SECOND, sources)):
            port = raw.links[owner][side]
            if owner == root and port is None:
                raise ValueError("ZX inscription is missing a boundary port")
            count = 0
            while port is not None:
                allowed = (_MATE,) if owner == root else (_NEXT, _OWNER, _MATE)
                visit(port, allowed)
                expected_owner = None if owner == root else owner
                if raw.labels[port] != PORT or raw.links[port][_OWNER] != expected_owner:
                    raise ValueError("malformed ZX port ownership")
                port_list.append(port)
                count += 1
                port = raw.links[port][_NEXT]
            counts.append(count)
        if owner != root:
            vertices.append((*counts, raw.labels[owner]))
        owner = raw.links[owner][_NEXT]
        if owner is not None:
            visit(owner, (_NEXT, _FIRST, _SECOND))

    if len(seen) != len(raw.labels) or any(raw.links[root][slot] is not None
                                          for slot in range(3, len(c1.EMPTY_SLOTS))):
        raise ValueError("ZX inscription contains an unlisted occurrence")
    sink_indexes = {sink: index for index, sink in enumerate(sinks)}
    wires = []
    for source in sources:
        sink = raw.links[source][_MATE]
        if sink not in sink_indexes or raw.links[sink][_MATE] != source:
            raise ValueError("malformed ZX wire mates")
        wires.append(sink_indexes[sink])
    structure = tuple(vertices), tuple(wires)
    _validate_zx(*structure)
    return structure


def link_c4(decimal: DecimalDiscovery, euclid: EuclidDiscovery, zx: ZXDiscovery,
            *, split: bool) -> Image:
    """Link the four C4 controllers under one printed-tag dispatcher."""
    add = decimal.image
    parts = (add, euclid.i1_image, euclid.split_image if split else euclid.plane_image, zx.image)
    entry_pcs = []
    code_offset = 4
    for index, image in enumerate(parts):
        entry_pcs.append(code_offset)
        code_offset += len(image.code) - (split and index != 0)

    tag = Reg(15)
    code = [ins(Op.READ, tag, Reg(0))]
    code.extend(ins(Op.EQ, tag, Lit(value), entry)
                for value, entry in zip((I1_TAG, SEP_TAG, ZX_TAG), entry_pcs[1:]))
    tables = []
    # The eight-bit absolute descriptor address bounds C+D to 256.
    # In the split image reuse Add's existing Fail for three terminal Fail slots.
    (shared_fail,) = (entry_pcs[0] + i for i, entry in enumerate(add.code)
                      if entry.op == Op.FAIL)
    for index, (image, offset) in enumerate(zip(parts, entry_pcs)):
        share = split and index != 0
        end = len(image.code) - 1
        if share and image.code[end].op != Op.FAIL:
            raise ValueError("shared C4 failure must replace a terminal Fail")
        for entry in image.code[:end] if share else image.code:
            op, operands = entry.op, entry.args
            if op in (Op.EQ, Op.NE, Op.JUMP, Op.CALL):
                target = operands[-1]
                operands = (*operands[:-1], shared_fail if share and target == end else offset + target)
            if op == Op.PROBE:
                operands = (operands[0] + len(tables), *operands[1:])
            code.append(ins(op, *operands))
        tables.extend(image.tables)
    return Image(tuple(code), tuple(tables))


_HEADED_TAGS = {"S": c1.ADD_MODES[0].tag, "D": c1.ADD_MODES[1].tag,
                "I.1": I1_TAG, "I.27": SEP_TAG, "ZX": ZX_TAG}
Workload = Mapping[str, Iterable[tuple[c1.Incidence, c1.Incidence]]]


def c4_catalogue(plane: Image, split: Image, workloads: Mapping[str, Workload],
                 *, budget: int = 16384) -> c5.Catalogue:
    """Price equal prompt workloads for the two incompatible C4 images.

    Expected submissions are offline canonical C1 inscriptions. Each filled
    row rehearses from blank and deploys with its corresponding transfer mastered.
    """
    images = {"plane": plane, "split": split}
    if workloads.keys() != images.keys() or any(rows.keys() != _HEADED_TAGS.keys()
                                                for rows in workloads.values()):
        raise ValueError("C4 catalogue needs the complete workload for each Sep policy")
    cases = {variant: {head: tuple(rows) for head, rows in policy.items()}
             for variant, policy in workloads.items()}
    for head, tag in _HEADED_TAGS.items():
        plane_cases, split_cases = cases["plane"][head], cases["split"][head]
        if (not plane_cases or len(plane_cases) != len(split_cases)
                or any(raw != other or raw.labels[raw.entries[0]] != tag
                       or (head != "I.27" and expected != expected_other)
                       for (raw, expected), (other, expected_other)
                       in zip(plane_cases, split_cases))):
            raise ValueError(f"C4 policy workloads disagree for {head}")

    rehearsals, deployments = [], []
    for variant, image in images.items():
        machine = c2.Machine(Image.from_bytes(image.canonical_bytes))
        for head in _HEADED_TAGS:
            price = 0
            for raw, expected in cases[variant][head]:
                replay = machine.run(raw, submission=True)
                if replay.reason is not None or replay.submission != expected:
                    raise ValueError(f"uncertified C4 schedule for {head}/{variant}")
                price += replay.ticks
            rehearsals.append(c5.Schedule(head, (), (variant,), price, variant))
            deployments.append(c5.Schedule(f"{head}:deploy", (head,), (variant,), price, variant))
    return c5.Catalogue(tuple(_HEADED_TAGS), tuple(f"{head}:deploy" for head in _HEADED_TAGS),
                        {variant: image.bits for variant, image in images.items()},
                        tuple(rehearsals), tuple(deployments), budget,
                        incompatible=(("plane", "split"),))
