"""Finite controller discovery and canonical extraction from C2 control graphs."""

from collections import deque
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from functools import cache
from hashlib import sha256
from itertools import islice, permutations, product
from math import gcd
from types import MappingProxyType

from ..c123 import c1, c2, c3a, c3b, c3c, c3d, c3e, c4
from .linkage import BinaryImage, CodeRef, LinkedImage, Module, link

Op, Reg, Lit = c2.Op, c2.Reg, c2.Lit
R = tuple(map(Reg, range(c2.DATA_WORDS)))
NULL = Lit(None)
_TARGET = (Op.EQ, Op.NE, Op.JUMP, Op.CALL)


@dataclass(frozen=True, slots=True)
class Head:
    """The controller's rooted graph on numbered formal value ports."""

    graph: tuple
    _hash: int = field(init=False, compare=False, repr=False)

    def __post_init__(self):
        object.__setattr__(self, "_hash", hash(self.graph))

    def __hash__(self):
        return self._hash


@cache
def _intern_head(graph):
    return Head(graph)


def _occurrences(graph, start):
    """Least occurrence-renaming serialization for ordered named edges."""
    order = [start]
    indices = {start: 0}
    result = []
    for node in order:
        row = []
        for child in graph.links[node]:
            if child is not None and child not in indices:
                indices[child] = len(order)
                order.append(child)
            row.append(None if child is None else indices[child])
        result.append((graph.labels[node], tuple(row)))
    return tuple(result)


def _at(raw, path):
    node, = raw.entries
    for slot in path:
        node = raw.links[node][slot]
        if node is None:
            raise ValueError("unbound formal input")
    return node


@dataclass(frozen=True, slots=True)
class HeadExtraction:
    head: Head
    paths: tuple[tuple[int, ...], ...]
    tag: int
    entry: int

    def binding(self, raw):
        if raw.labels[raw.entries[0]] != self.tag:
            raise ValueError("raw tag differs from its specialized entry")
        return tuple(_occurrences(raw, _at(raw, path)) for path in self.paths)


@dataclass(frozen=True, slots=True)
class _Port:
    path: tuple


@dataclass(frozen=True, slots=True)
class _Tag:
    label: int


@dataclass(frozen=True, slots=True)
class _Resume:
    pc: int


_ROOT = _Port(())
_UNKNOWN = object()


def _argument(state, operand):
    return state[operand.index] if isinstance(operand, Reg) else operand


def _replace(state, register, value):
    return state[:register.index] + (value,) + state[register.index + 1:]


def _routing_step(code, tag, pc, state, raw=None):
    """Specialize tests on dispatch labels and expose immutable field wiring."""
    op, args = code[pc].op, code[pc].args
    if op == Op.READ and _argument(state, args[1]) == _ROOT:
        return pc + 1, _replace(state, args[0], _Tag(tag))
    if op in (Op.EQ, Op.NE):
        left, right = (_argument(state, operand) for operand in args[:2])
        if isinstance(left, _Tag) and isinstance(right, (Lit, _Tag)):
            same = left.label == (right.label if isinstance(right, _Tag) else right.value)
            return (args[-1] if same == (op == Op.EQ) else pc + 1), state
    if op == Op.COPY:
        value = _argument(state, args[1])
        if value == _ROOT or isinstance(value, _Tag) or raw is not None and isinstance(value, _Port):
            return pc + 1, _replace(state, args[0], value)
    if op == Op.JUMP and raw is not None:
        return args[0], state
    if op == Op.FOLLOW and raw is not None:
        base = _argument(state, args[1])
        slot = args[2]
        if isinstance(base, _Port) and slot != c1.NEXT:
            node = _at(raw, base.path)
            # Only descend through present constructor fields. A timing- or
            # digit-dependent cursor move belongs to the executable body.
            if raw.links[node][slot] is not None and raw.links[node][c1.NEXT] is None:
                return pc + 1, _replace(state, args[0], _Port((*base.path, slot)))
    return None


@cache
def _live_registers(code, entry):
    """Forget routing bindings after their last possible read."""
    reachable = {entry}
    pending = [entry]
    while pending:
        pc = pending.pop()
        op, args = code[pc].op, code[pc].args
        targets = args[-1:] if op in _TARGET else ()
        if op not in (Op.JUMP, Op.RETURN, Op.FAIL, Op.STOP):
            targets = (*targets, pc + 1)
        for address in targets:
            if address < len(code) and address not in reachable:
                reachable.add(address)
                pending.append(address)
    order = sorted(reachable, reverse=True)
    resumes = [set() for _ in range(c2.DATA_WORDS)]
    copies = set()
    for pc in order:
        instruction = code[pc]
        if instruction.op == Op.CALL:
            resumes[instruction.args[0].index].add(pc + 1)
        if instruction.op == Op.COPY and isinstance(instruction.args[1], Reg):
            copies.add(tuple(reg.index for reg in instruction.args))
    while any(resumes[source] - resumes[dest] for dest, source in copies):
        for dest, source in copies:
            resumes[dest].update(resumes[source])
    data = {}
    for pc in order:
        instruction = code[pc]
        op, args = instruction.op, instruction.args
        written = ()
        if op in (Op.COPY, Op.READ, Op.FOLLOW, Op.ALLOC):
            written, read = args[:1], args[1:]
        elif op == Op.PROBE:
            written, read = args[-2:], args[1:3]
        elif op == Op.CALL:
            written, read = args[:1], ()
        else:
            read = args
        if op in (Op.FAIL, Op.STOP):
            successors = ()
        elif op in (Op.CALL, Op.JUMP):
            successors = args[-1:]
        elif op in (Op.EQ, Op.NE):
            successors = (pc + 1, args[-1])
        elif op == Op.RETURN:
            successors = resumes[args[0].index]
        else:
            successors = (pc + 1,)
        data[pc] = ({reg.index for reg in read if isinstance(reg, Reg)},
                     {reg.index for reg in written},
                     tuple(addr for addr in successors if addr < len(code)))
    live = [set() for _ in code]
    changed = True
    while changed:
        changed = False
        for pc in order:
            read, written, successors = data[pc]
            values = read | (set().union(*(live[addr] for addr in successors)) - written)
            if values != live[pc]:
                live[pc] = values
                changed = True
    return tuple(map(frozenset, live))


def _target_graph(image, raw, entry, initial):
    code = image.code
    live = _live_registers(code, entry)
    tag = raw.labels[raw.entries[0]]
    state = (_ROOT,) + (_UNKNOWN,) * (c2.DATA_WORDS - 1)
    for register, value in (initial or {}).items():
        state = _replace(state, Reg(register), _Tag(value) if value is not None else _UNKNOWN)
    seen = set()
    while (change := _routing_step(code, tag, entry, state, raw)) is not None:
        if (entry, state) in seen:
            raise ValueError("nonterminating public routing prefix")
        seen.add((entry, state))
        entry, state = change
    inputs = tuple((index, value.path) for index, value in enumerate(state)
                   if index in live[entry] and isinstance(value, _Port) and value != _ROOT)
    state = tuple(_UNKNOWN if isinstance(value, _Port) and value != _ROOT else value
                  for value in state)

    return entry, inputs, _executable_graph(image, tag, entry, state)


@cache
def _executable_graph(image, tag, entry, state):
    code = image.code
    live = _live_registers(code, entry)

    def strip(pc, regs):
        seen = set()
        while (change := _routing_step(code, tag, pc, regs)) is not None:
            if (pc, regs) in seen:
                raise ValueError("nonterminating public routing tests")
            seen.add((pc, regs))
            pc, regs = change
        bound = live[pc]
        return pc, tuple(value if index in bound else _UNKNOWN
                         for index, value in enumerate(regs))

    first = strip(entry, state)
    pending = deque([first])
    indices = {first: 0}
    reached = []
    while pending:
        pc, regs = pending.popleft()
        if len(indices) > 4 * len(code) ** 2:
            raise ValueError("normalized controller exceeds graph bound")
        op, operands = code[pc].op, code[pc].args
        args = operands[:-1] if op in _TARGET else operands
        if op == Op.FOLLOW and _argument(regs, args[1]) == _ROOT:
            path = (args[2],)
            args = (args[0], _Port(path))
            label = "input"
        elif op == Op.PROBE:
            table = image.tables[args[0]]
            args = ((table.row_origin, table.col_origin, table.rows), *args[1:])
            label = op.name
        else:
            label = op.name

        # Router values may only reach the dispatch operations stripped above.
        if op in (Op.COPY, Op.READ, Op.FOLLOW, Op.ALLOC, Op.RELABEL):
            read = args[1:2] if op not in (Op.RELABEL,) else args[:2]
        elif op == Op.PROBE:
            read = args[1:3]
        elif op in (Op.EQ, Op.NE, Op.STOP, Op.RETURN, Op.LINK):
            read = args
        else:
            read = ()
        for operand in read:
            if isinstance(operand, Reg):
                value = _argument(regs, operand)
                if value == _ROOT or isinstance(value, _Tag):
                    raise ValueError("routing data escapes to an executable operation")

        if op == Op.COPY:
            value = _argument(regs, args[1])
            regs = _replace(regs, args[0], value if isinstance(value, _Resume) else _UNKNOWN)
        elif op in (Op.READ, Op.FOLLOW, Op.ALLOC):
            regs = _replace(regs, args[0], _UNKNOWN)
        elif op == Op.CALL:
            regs = _replace(regs, args[0], _Resume(pc + 1))
        elif op == Op.PROBE:
            for dest in args[-2:]:
                regs = _replace(regs, dest, _UNKNOWN)
        if op in (Op.STOP, Op.FAIL):
            successors = ()
        elif op in (Op.EQ, Op.NE):
            successors = (pc + 1, operands[-1])
        elif op == Op.JUMP:
            successors = (operands[-1],)
        elif op == Op.CALL:
            successors = (operands[-1],)
        elif op == Op.RETURN:
            continuation = _argument(regs, args[0])
            if not isinstance(continuation, _Resume):
                raise ValueError("return has no matching sealed continuation")
            successors = (continuation.pc,)
        else:
            successors = (pc + 1,)

        edges = []
        for address in successors:
            if not 0 <= address < len(code):
                raise ValueError("controller falls outside code")
            node = strip(address, regs)
            if node not in indices:
                indices[node] = len(indices)
                pending.append(node)
            edges.append(indices[node])
        reached.append((label, args, tuple(edges)))
    return tuple(reached)


def infer_head(image, raw, *, entry=0, initial=None):
    """Extract a structural identity and its transported public port wiring.

    The caller certifies the finite claimed replay domain independently. This
    split eliminates observations of the request label only when their use is
    routing, and fails closed if an executable operation needs routing data.
    """
    start, inputs, graph = _target_graph(image, raw, entry, initial)
    paths = sorted({path for _, path in inputs} | {
        arg.path for _, args, _ in graph for arg in args if isinstance(arg, _Port)
    })
    for path in paths:
        _at(raw, path)
    if len(paths) > len(c1.PUBLIC.slots):
        raise ValueError("formal port permutation exceeds the public bound")

    head, wiring = _head_wiring(graph, inputs, tuple(paths))
    return HeadExtraction(head, wiring, raw.labels[raw.entries[0]], start)


@cache
def _head_wiring(graph, inputs, paths):
    def serialize(order):
        ports = dict(zip(order, range(len(order))))
        registers = {}
        tables = {}

        def operand(value):
            if isinstance(value, Reg):
                return ("register", registers.setdefault(value.index, len(registers)))
            if isinstance(value, Lit):
                return ("symbol", -1 if value.value is None else value.value)
            if isinstance(value, _Port):
                return ("input", ports[value.path])
            if isinstance(value, tuple):
                # Number descriptors by first use, preserving whole ordered
                # cells including misses, and avoid comparing None with pairs.
                return ("table", tables.setdefault(value, len(tables)))
            return ("literal", value)

        body = tuple((label, tuple(map(operand, args)), edges) for label, args, edges in graph)
        wires = tuple(sorted((registers[reg], ports[path]) for reg, path in inputs
                             if reg in registers))
        contents = tuple((row, col, tuple(tuple((-1, -1) if pair is None else pair
                                              for pair in line) for line in cells))
                         for row, col, cells in tables)
        return body, wires, contents

    key, wiring = min((serialize(order), order) for order in permutations(paths))
    return _intern_head(key), wiring


def _headers(image):
    """Read the public label decision chain emitted by the C123 compilers."""
    first = image.code[0]
    if first.op != Op.READ or first.args[1] != R[0]:
        return {}
    tag = first.args[0]
    result = {}
    for ins in image.code[1:]:
        if ins.op != Op.EQ or ins.args[0] != tag or not isinstance(ins.args[1], Lit):
            break
        result[ins.args[1].value] = ins.args[2]
    if not result and len(image.code) > 1 and image.code[1].op == Op.NE:
        guard = image.code[1]
        if guard.args[0] == tag and isinstance(guard.args[1], Lit):
            result[guard.args[1].value] = 2
    return result


def public_entries(image):
    """Return the compiler-emitted visible tag dispatch candidates."""
    return _headers(image)


def _word_loaders(image, entry):
    loaders = []
    while entry < len(image.code):
        instruction = image.code[entry]
        if instruction.op != Op.FOLLOW or instruction.args[1] != R[0]:
            break
        dest, _, slot = instruction.args
        if slot not in c1.FIELD_SLOTS:
            break
        loaders.append((dest, slot))
        entry += 1
    return tuple(loaders), entry


@dataclass(frozen=True, slots=True)
class ConstantBinding:
    word: c1.Word
    port: int


def find_constants(rows, accepts, operation, *, notation=c1.DECIMAL, width=3, alphabet=None):
    """Try every bounded constant word in each port of a certified binary law."""
    rows = tuple(rows)
    parsed = tuple(c1.read_prompt(raw, 1) for raw in rows)
    if not rows or any(prompt is None for prompt in parsed):
        return ()
    visible = tuple(prompt.words[0] for prompt in parsed)
    # First test short printed bindings to reject impossible candidates before
    # running the law on potentially long held-out examples.
    order = sorted(range(len(rows)), key=lambda index: (len(visible[index]), visible[index]))
    matches = []
    words = notation.shortlex(width) if alphabet is None else (
        word for length in range(1, width + 1) for word in product(alphabet, repeat=length)
    )
    for word, port in product(words, range(2)):
        for index in order:
            args = (word, visible[index]) if port == 0 else (visible[index], word)
            answer = operation(*args)
            if answer is None or not accepts(rows[index], answer):
                break
        else:
            matches.append(ConstantBinding(word, port))
    return tuple(matches)


def _relocate(instruction, offset, tables):
    op, args = instruction.op, instruction.args
    if op in _TARGET:
        args = (*args[:-1], args[-1] + offset)
    elif op == Op.PROBE:
        args = (tables[args[0]], *args[1:])
    return c2.ins(op, *args)


class _Code(c3c._Code):
    def append(self, image, *, name=None):
        if name is not None:
            self.mark(name)
        offset = len(self.code)
        indices = []
        for table in image.tables:
            if table not in self.tables:
                self.tables.append(table)
            indices.append(self.tables.index(table))
        for instruction in image.code:
            linked = _relocate(instruction, offset, indices)
            self.emit(linked.op, *linked.args)
        return offset

    def binary(self):
        return BinaryImage(self.instructions(), tuple(self.tables))


def _dispatch_tag(code, tag):
    code.emit(Op.READ, R[15], R[0])
    code.emit(Op.NE, R[15], Lit(tag), "fail")


def _literal_word(code, target, scratch, word):
    code.emit(Op.ALLOC, target, Lit(word[0]))
    tail = target
    for symbol in word[1:]:
        code.emit(Op.ALLOC, scratch, Lit(symbol))
        code.emit(Op.LINK, tail, c1.NEXT, scratch)
        tail = scratch
        scratch = R[13] if scratch == R[15] else R[15]


@dataclass(frozen=True, slots=True)
class CompiledRoute:
    image: c2.Image | BinaryImage
    # The addresses refer to real compiler entries in the linked image. They
    # are intended for binding/exit checking rather than pricing metadata.
    factors: tuple[tuple[int, int], ...] = ()
    source_offset: int | None = None
    # A product shortcut changes the reached head only after an exact online
    # printed-word guard. The numbers here are the destinations of that tree.
    dispatch: tuple[tuple[int, c1.Word, int], ...] = ()
    default_entry: int = 0
    implementation: c2.Image | BinaryImage | None = None

    def __post_init__(self):
        if self.dispatch:
            _verify_printed_dispatch(self)
        elif self.default_entry != 0:
            raise ValueError("a plain route must start at its public entry")

    def entry_for(self, raw):
        if self.dispatch:
            prompt = c1.read_prompt(raw, 2)
            if prompt is None:
                raise ValueError("guarded controller requires two printed words")
            for port, word, entry in self.dispatch:
                if prompt.words[port] == word:
                    return entry
        return self.default_entry

    def extraction(self, raw):
        return infer_head(self.image, raw, entry=self.entry_for(raw))


def constant_image(binary, tag, binding, *, source_tag=None):
    """Lower a unary binding through the certified binary field loader."""
    dispatch = _headers(binary)
    source_tag = next(iter(dispatch)) if source_tag is None else source_tag
    loaders, entry = _word_loaders(binary, dispatch[source_tag])
    if {slot for _, slot in loaders} != set(c1.FIELD_SLOTS) or len(loaders) != 2:
        raise ValueError("binary controller has no separable pair of word loaders")
    if binding.port not in range(2) or not binding.word:
        raise ValueError("invalid word substitution")
    code = _Code()
    _dispatch_tag(code, tag)
    for register, slot in loaders:
        if slot != c1.FIELD_SLOTS[binding.port]:
            code.emit(Op.FOLLOW, register, R[0], c1.FIELD_SLOTS[0])
    register = next(reg for reg, slot in loaders if slot == c1.FIELD_SLOTS[binding.port])
    # The compiler owns these scratch registers before entering the body.
    _literal_word(code, register, R[15], binding.word)
    code.mark("constant/enter")
    code.emit(Op.JUMP, "constant/body")
    code.mark("fail")
    code.emit(Op.FAIL)
    offset = code.append(binary)
    code.labels["constant/body"] = offset + entry
    return CompiledRoute(code.binary(), ((offset + entry, code.labels["constant/enter"]),),
                         offset, implementation=binary)


def adapt_controller(binary, source_tag, tag, permutation=(0, 1)):
    """Lower a paid public tag/field permutation into a legacy binary entry."""
    source = _headers(binary)[source_tag]
    code = _Code()
    first = binary.code[0]
    original_tag = first.args[0]
    code.emit(Op.READ, R[15], R[0])
    code.emit(Op.NE, R[15], Lit(tag), "fail")
    loaders, end = _word_loaders(binary, source)
    if source_tag == tag and permutation == tuple(range(len(permutation))):
        return CompiledRoute(binary)
    if len(loaders) != len(permutation):
        raise ValueError("controller does not expose the proposed printed ports")
    for dest, slot in loaders:
        code.emit(Op.FOLLOW, dest, R[0], c1.FIELD_SLOTS[permutation[c1.FIELD_SLOTS.index(slot)]])
    # If the body consults a mode again, use a real symbol loaded by routing.
    # Head extraction independently rejects reliance on the alias to change
    # computation. Controllers with interleaved mode reads must use their
    # original compatible tag.
    if original_tag != R[15]:
        code.emit(Op.COPY, original_tag, R[15])
    code.emit(Op.JUMP, "adapt/body")
    code.mark("fail")
    code.emit(Op.FAIL)
    offset = code.append(binary)
    code.labels["adapt/body"] = offset + end
    return CompiledRoute(code.binary(), source_offset=offset, implementation=binary)



def _adapter_module(adapter, name, implementation):
    """Replace a private copy by a checked physical transfer to its source."""
    offset = adapter.source_offset
    if offset is None:
        raise ValueError("route has no separated implementation")
    code = []
    for ins in adapter.image.code[:offset]:
        if ins.op in _TARGET and ins.args[-1] >= offset:
            ins = c2.ins(ins.op, *ins.args[:-1], CodeRef(implementation, ins.args[-1] - offset))
        if ins.op == Op.PROBE:
            raise ValueError("pure adapter prefix cannot contain a descriptor")
        code.append(ins)
    return Module(name, tuple(code))


def constant_module(binary, tag, binding, *, name, implementation, source_tag=None,
                    routed=False):
    """Relocate a binding to an existing module without copying executable code.

    With a separately charged router the entry begins directly at the visible
    field wiring. In a standalone adapter its own public tag guard remains.
    """
    adapter = constant_image(binary, tag, binding, source_tag=source_tag)
    module = _adapter_module(adapter, name, implementation)
    if not routed:
        return module
    # Once the public router has selected the entry, its failed guard is
    # unreachable. The remaining instructions go directly into the callee.
    code = module.code[2:-1]
    if code[-1].op != Op.JUMP or not isinstance(code[-1].args[0], CodeRef):
        raise ValueError("binding does not end in a checked transfer")
    return Module(name, code)


def adapter_module(binary, source_tag, tag, *, name, implementation, permutation=(0, 1)):
    """Link a paid public field permutation into an already stored module."""
    route = adapt_controller(binary, source_tag, tag, permutation)
    return _adapter_module(route, name, implementation)


def dispatch_module(name, routes):
    """Compile one charged ordered policy over visible request symbols."""
    routes = tuple(routes)
    if not routes or len({tag for tag, _ in routes}) != len(routes):
        raise ValueError("dispatcher needs distinct public route tests")
    code = [c2.ins(Op.READ, R[15], R[0])]
    for index, (tag, target) in enumerate(routes):
        code.append(c2.ins(Op.EQ, R[15], Lit(tag), len(routes) + 2 + 2 * index))
    code.append(c2.ins(Op.FAIL))
    for _, target in routes:
        code.extend((c2.ins(Op.COPY, R[15], R[14]), c2.ins(Op.JUMP, target)))
    return Module(name, tuple(code))


def check_route(image, rows, accepts, *, limits=c2.Limits(ticks=10000)):
    """Check actual public C2 execution on every claimed entry."""
    try:
        machine = c2.Machine(image, limits, None)
    except ValueError:
        return False
    for raw in rows:
        replay = machine.run(raw, submission=True)
        if replay.reason is not None or not accepts(raw, replay.submission):
            return False
    return True


@dataclass(frozen=True, slots=True)
class Kernel:
    chain: c3a.ChainLayout
    product: c3b.MulDiscovery
    arithmetic: c3c.ArithmeticLibrary
    c123: tuple[c2.Image, ...]
    notation: c1.DecimalFormat = c1.DECIMAL


@cache
def discover_kernel(notation=c1.DECIMAL, *, extended=False):
    """Run the C123 discovery stages and retain their alternative images."""
    chain = c3b.prepare_add(notation)
    multiplier = c3b.discover_mul(chain, notation)
    arithmetic = c3c.prepare_arithmetic(notation)
    division = c3e.compile_c3e(c3e.discover_c3e(notation))
    programs = (chain.image, multiplier.prepared, multiplier.iterated,
                multiplier.interned, division.arithmetic, division.div,
                division.filter, division.mark)
    if extended:
        prime = c3b.discover_prime(chain, notation)
        pair = c3d.discover_division(notation)
        symbolic = (c4.discover_decimal(), c4.discover_euclid(), c4.discover_zx())
        programs += (
            prime.inverse, prime.scan,
            c3d.link_c3d(pair, prefix=False).image, c3d.link_c3d(pair, prefix=True).image,
            c4.link_c4(*symbolic, split=False), c4.link_c4(*symbolic, split=True),
        )
    return Kernel(chain, multiplier, arithmetic, programs, notation)


def order_routes(rows, accepts, arithmetic, *, notation=c1.DECIMAL):
    """Test the three observable exits of a whole subtraction against C1."""
    rows = tuple(rows)
    parsed = tuple(c1.read_prompt(raw, 2) for raw in rows)
    if not rows or any(prompt is None for prompt in parsed):
        return ()
    tags = {prompt.tag for prompt in parsed}
    if len(tags) != 1:
        return ()
    tag, = tags
    blank = notation.digits[0]
    outputs = tuple(sorted(c1.PUBLIC.labels))
    result = []
    for order in permutations(range(2)):
        choices = [set(outputs) for _ in range(3)]
        for raw, prompt in zip(rows, parsed):
            delta = arithmetic.sub.run(tuple(prompt.words[index] for index in order))
            outcome = 0 if delta is None else 1 if delta == (blank,) else 2
            choices[outcome].intersection_update(
                label for label in outputs if accepts(raw, (label,))
            )
            if not choices[outcome]:
                break
        else:
            if any(len(labels) != 1 for labels in choices):
                continue
            labels = tuple(next(iter(options)) for options in choices)
            if len(set(labels)) != len(labels):
                continue
            code = _Code()
            _dispatch_tag(code, tag)
            for index, port in enumerate(order, 1):
                code.emit(Op.FOLLOW, R[index], R[0], c1.FIELD_SLOTS[port])
            invocation = len(code.code)
            code.emit(Op.CALL, R[15], "difference")
            code.emit(Op.READ, R[6], R[3])
            code.emit(Op.NE, R[6], Lit(blank), "positive")
            code.emit(Op.FOLLOW, R[6], R[3], c1.NEXT)
            code.emit(Op.NE, R[6], NULL, "positive")
            code.mark("zero")
            code.emit(Op.ALLOC, R[3], Lit(labels[1]))
            code.emit(Op.STOP, R[3])
            code.mark("positive")
            code.emit(Op.ALLOC, R[3], Lit(labels[2]))
            code.emit(Op.STOP, R[3])
            code.mark("negative")
            code.emit(Op.ALLOC, R[3], Lit(labels[0]))
            code.emit(Op.STOP, R[3])
            c3c._emit_scan(code, "difference", arithmetic.sub)
            for index in range(code.labels["difference"], len(code.code)):
                op, operands = code.code[index]
                if op == Op.NE and operands[-1] == "fail":
                    if operands[:2] != (R[8], Lit(0)):
                        raise ValueError("unknown inverse scan failure condition")
                    code.code[index] = op, (*operands[:-1], "negative")
            code.mark("fail")
            code.emit(Op.FAIL)
            route = CompiledRoute(code.binary(), ((code.labels["difference"], invocation),))
            if check_route(route.image, rows, accepts):
                result.append(route)
    return tuple(result)


def _append_blanks(code, start, count, blank, name, *, stop=True):
    """Append to a fresh word, preserving the canonical single printed zero."""
    code.emit(Op.READ, R[6], start)
    code.emit(Op.EQ, R[6], Lit(blank), f"{name}/stop")
    code.emit(Op.COPY, R[4], start)
    code.mark(f"{name}/tail")
    code.emit(Op.FOLLOW, R[5], R[4], c1.NEXT)
    code.emit(Op.EQ, R[5], NULL, f"{name}/append")
    code.emit(Op.COPY, R[4], R[5])
    code.emit(Op.JUMP, f"{name}/tail")
    code.mark(f"{name}/append")
    for _ in range(count):
        code.emit(Op.ALLOC, R[5], Lit(blank))
        code.emit(Op.LINK, R[4], c1.NEXT, R[5])
        code.emit(Op.COPY, R[4], R[5])
    code.mark(f"{name}/stop")
    if stop:
        code.emit(Op.STOP, start)


def _copy_prefix(code, target, places, blank, name):
    """Copy all but the specified trailing places and expose the next digit."""
    cursor, lookahead, cue, tail, cell = R[4:9]
    code.emit(Op.COPY, lookahead, cursor)
    for _ in range(places):
        code.emit(Op.EQ, lookahead, NULL, f"{name}/short")
        code.emit(Op.FOLLOW, lookahead, lookahead, c1.NEXT)
    code.emit(Op.EQ, lookahead, NULL, f"{name}/empty")
    code.emit(Op.READ, cue, cursor)
    code.emit(Op.ALLOC, target, cue)
    code.emit(Op.COPY, tail, target)
    code.mark(f"{name}/next")
    code.emit(Op.FOLLOW, cursor, cursor, c1.NEXT)
    code.emit(Op.FOLLOW, lookahead, lookahead, c1.NEXT)
    code.emit(Op.EQ, lookahead, NULL, f"{name}/boundary")
    code.emit(Op.READ, cue, cursor)
    code.emit(Op.ALLOC, cell, cue)
    code.emit(Op.LINK, tail, c1.NEXT, cell)
    code.emit(Op.COPY, tail, cell)
    code.emit(Op.JUMP, f"{name}/next")
    code.mark(f"{name}/short")
    code.emit(Op.ALLOC, target, Lit(blank))
    code.emit(Op.COPY, cue, Lit(blank))
    code.emit(Op.JUMP, f"{name}/done")
    code.mark(f"{name}/empty")
    code.emit(Op.ALLOC, target, Lit(blank))
    code.mark(f"{name}/boundary")
    code.emit(Op.READ, cue, cursor)
    code.mark(f"{name}/done")


def _emit_rounded(code, name, places, cutoff, notation):
    blank, one, *_ = notation.digits
    code.mark(name)
    code.emit(Op.COPY, R[13], R[15])
    code.emit(Op.COPY, R[4], R[1])
    _copy_prefix(code, R[1], places, blank, f"{name}/prefix")
    code.probe({(symbol,): (one if i >= cutoff else blank, blank)
                for i, symbol in enumerate(notation.digits)}, R[6], None, R[6], R[7])
    code.emit(Op.ALLOC, R[2], R[6])
    code.emit(Op.CALL, R[15], "Add")
    _append_blanks(code, R[3], places, blank, f"{name}/restore", stop=False)
    code.emit(Op.RETURN, R[13])


def _place_routes(request, rows, arithmetic, notation, width):
    prompts = tuple(c1.read_prompt(raw, 1) for raw in rows)
    if any(prompt is None or notation.value(prompt.words[0]) is None for prompt in prompts):
        return ()
    words = tuple(prompt.words[0] for prompt in prompts)
    blank, one, *_ = notation.digits
    routes = []
    for places in range(1, width):
        if all(request.accepts(raw, _shift(word, places, blank))
               for raw, word in zip(rows, words)):
            code = _Code()
            _dispatch_tag(code, request.tag)
            code.emit(Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[0])
            c3c._copy_word(code, R[1], R[3], R[4], R[5], "copy")
            _append_blanks(code, R[3], places, blank, "extend")
            code.mark("fail")
            code.emit(Op.FAIL)
            routes.append(CompiledRoute(code.binary()))

        prefixes = tuple(word[:-places] or (blank,) for word in words)
        if all(request.accepts(raw, prefix) for raw, prefix in zip(rows, prefixes)):
            code = _Code()
            _dispatch_tag(code, request.tag)
            code.emit(Op.FOLLOW, R[4], R[0], c1.FIELD_SLOTS[0])
            _copy_prefix(code, R[3], places, blank, "prefix")
            code.emit(Op.STOP, R[3])
            code.mark("fail")
            code.emit(Op.FAIL)
            routes.append(CompiledRoute(code.binary()))

        flags = tuple(notation.digits.index(word[-places]) if len(word) >= places else 0
                      for word in words)
        if not all((request.accepts(raw, _shift(prefix, places, blank))
                    or request.accepts(raw, _shift(arithmetic.add.run((prefix, (one,))),
                                                    places, blank)))
                   for raw, prefix in zip(rows, prefixes)):
            continue
        thresholds = [cut for cut in range(1, len(notation.digits))
                      if all(request.accepts(raw, _shift(arithmetic.add.run(
                          (prefix, (one if flag >= cut else blank,))), places, blank))
                             for raw, prefix, flag in zip(rows, prefixes, flags))]
        if len(thresholds) != 1:
            continue
        cutoff, = thresholds
        code = _Code()
        _dispatch_tag(code, request.tag)
        code.emit(Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[0])
        code.emit(Op.CALL, R[15], "round")
        code.emit(Op.STOP, R[3])
        _emit_rounded(code, "round", places, cutoff, notation)
        c3c._emit_scan(code, "Add", arithmetic.add)
        code.mark("fail")
        code.emit(Op.FAIL)
        routes.append(CompiledRoute(code.binary()))
    return tuple(routes)


def round_route(rows, accepts, arithmetic, *, notation=c1.DECIMAL):
    """Fit a one-letter flag, then add it to the remaining printed prefix."""
    rows = tuple(rows)
    parsed = tuple(c1.read_prompt(raw, 1) for raw in rows)
    if not rows or any(prompt is None for prompt in parsed):
        return None
    tags = {prompt.tag for prompt in parsed}
    if len(tags) != 1:
        return None
    tag, = tags
    blank = notation.digits[0]
    options = {digit: set(notation.alphabet) for digit in notation.alphabet}
    tested = set()
    for raw, prompt in zip(rows, parsed):
        word, = prompt.words
        if not word or word[-1] not in options:
            return None
        tested.add(word[-1])
        keep = set()
        for flag in options[word[-1]]:
            high = word[:-1] or (blank,)
            value = arithmetic.add.run((high, (flag,)))
            if value is None:
                continue
            output = value if value == (blank,) else (*value, blank)
            if accepts(raw, output):
                keep.add(flag)
        if not keep:
            return None
        options[word[-1]] = keep
    if tested != options.keys() or any(len(flags) != 1 for flags in options.values()):
        return None
    flag = {digit: next(iter(flags)) for digit, flags in options.items()}
    if len(set(flag.values())) != 2:
        return None

    code = _Code()
    _dispatch_tag(code, tag)
    code.emit(Op.FOLLOW, R[4], R[0], c1.FIELD_SLOTS[0])
    code.emit(Op.FOLLOW, R[5], R[4], c1.NEXT)
    code.emit(Op.EQ, R[5], NULL, "split/single")
    code.emit(Op.READ, R[6], R[4])
    code.emit(Op.ALLOC, R[1], R[6])
    code.emit(Op.COPY, R[2], R[1])
    code.mark("split/next")
    code.emit(Op.COPY, R[4], R[5])
    code.emit(Op.FOLLOW, R[5], R[4], c1.NEXT)
    code.emit(Op.EQ, R[5], NULL, "split/flag")
    code.emit(Op.READ, R[6], R[4])
    code.emit(Op.ALLOC, R[7], R[6])
    code.emit(Op.LINK, R[2], c1.NEXT, R[7])
    code.emit(Op.COPY, R[2], R[7])
    code.emit(Op.JUMP, "split/next")
    code.mark("split/single")
    code.emit(Op.ALLOC, R[1], Lit(blank))
    code.mark("split/flag")
    code.emit(Op.READ, R[6], R[4])
    code.probe({(digit,): (value, blank) for digit, value in flag.items()},
               R[6], None, R[6], R[7])
    code.emit(Op.ALLOC, R[2], R[6])
    invocation = len(code.code)
    code.emit(Op.CALL, R[15], "prefix-add")
    _append_blanks(code, R[3], 1, blank, "restore-place")
    c3c._emit_scan(code, "prefix-add", arithmetic.add)
    code.mark("fail")
    code.emit(Op.FAIL)
    route = CompiledRoute(code.binary(), ((code.labels["prefix-add"], invocation),))
    return route if check_route(route.image, rows, accepts) else None


@dataclass(frozen=True, slots=True)
class Shortcut:
    word: c1.Word
    port: int
    scan: c3c.Scan


def _shift(word, blanks, blank):
    return word if word == (blank,) else (*word, *((blank,) * blanks))


def discover_shortcuts(rows, accepts, *, notation=c1.DECIMAL, width=3):
    """Find copying scans on printed-word strata by testing complete C1 rows."""
    groups = {}
    blank = notation.digits[0]
    allowed = set(notation.shortlex(width))
    for raw in rows:
        prompt = c1.read_prompt(raw, 2)
        if prompt is not None:
            for port, word in enumerate(prompt.words):
                if word in allowed:
                    groups.setdefault((port, word), []).append((raw, prompt.words[1 - port]))
    result = []
    for (port, word), cases in sorted(groups.items()):
        if len({visible for _, visible in cases}) < 2:
            continue
        for blanks in range(1, width):
            if not all(accepts(raw, _shift(visible, blanks, blank)) for raw, visible in cases):
                continue
            try:
                scan = c3c.fit_scan(
                    ((((digit,),), _shift((digit,), blanks, blank))
                     for digit in notation.alphabet), notation.alphabet,
                )
            except ValueError:
                continue
            if all(scan.run((visible,)) == _shift(visible, blanks, blank) for _, visible in cases):
                result.append(Shortcut(word, port, scan))
    return tuple(result)


def _printed_dispatch(code, tag, alternatives):
    """Emit the pure decision prefix and return its controller destinations."""
    _dispatch_tag(code, tag)
    arms = []
    for index, (port, word) in enumerate(alternatives):
        if port not in range(len(c1.FIELD_SLOTS)) or not word:
            raise ValueError("invalid printed-word guard")
        miss = f"guard/{index + 1}"
        code.mark(f"guard/{index}")
        code.emit(Op.FOLLOW, R[4], R[0], c1.FIELD_SLOTS[port])
        for symbol in word:
            code.emit(Op.EQ, R[4], NULL, miss)
            code.emit(Op.READ, R[5], R[4])
            code.emit(Op.NE, R[5], Lit(symbol), miss)
            code.emit(Op.FOLLOW, R[4], R[4], c1.NEXT)
        code.emit(Op.NE, R[4], NULL, miss)
        arms.append((port, word, len(code.code)))
        code.emit(Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[1 - port])
        code.emit(Op.CALL, R[15], f"shift/{index}")
        code.emit(Op.STOP, R[3])
    code.mark(f"guard/{len(arms)}")
    for register in (R[4], R[5], R[15]):
        code.emit(Op.COPY, register, R[14])
    code.emit(Op.JUMP, "generic")
    code.mark("fail")
    code.emit(Op.FAIL)
    return tuple(arms)


def _verify_printed_dispatch(route):
    if route.implementation is None or route.source_offset is None:
        raise ValueError("guarded route requires its separated fallback implementation")
    guard = route.image.code[1]
    if guard.op != Op.NE or not isinstance(guard.args[1], Lit):
        raise ValueError("guarded route lacks its visible tag test")
    tag = guard.args[1].value
    code = _Code()
    arms = _printed_dispatch(code, tag, ((port, word) for port, word, _ in route.dispatch))
    fallback = route.source_offset + _headers(route.implementation).get(tag, -1)
    if fallback != route.default_entry or route.dispatch != arms:
        raise ValueError("guarded route declares unverified head entries")
    code.labels["generic"] = fallback
    for index, (_, _, entry) in enumerate(arms):
        ins = route.image.code[entry + 1]
        if ins.op != Op.CALL:
            raise ValueError("guard arm lacks its controller transfer")
        code.labels[f"shift/{index}"] = ins.args[-1]
    if code.instructions() != route.image.code[:route.source_offset]:
        raise ValueError("printed head dispatch differs from its verified instructions")


def guarded_shortcuts(binary, shortcuts, *, source_tag=None):
    """Compile a fixed dispatcher testing every letter and end of a printed factor."""
    shortcuts = tuple(shortcuts)
    if not shortcuts:
        return CompiledRoute(binary)
    dispatch = _headers(binary)
    tag = next(iter(dispatch)) if source_tag is None else source_tag
    loaders, _ = _word_loaders(binary, dispatch[tag])
    if {slot for _, slot in loaders} != set(c1.FIELD_SLOTS):
        raise ValueError("shortcut dispatcher needs a binary printed entry")
    code = _Code()
    arms = _printed_dispatch(code, tag, ((shortcut.port, shortcut.word) for shortcut in shortcuts))
    offset = code.append(binary)
    code.labels["generic"] = offset + dispatch[tag]
    for index, shortcut in enumerate(shortcuts):
        c3c._emit_scan(code, f"shift/{index}", shortcut.scan)
    return CompiledRoute(code.binary(), source_offset=offset, dispatch=tuple(arms),
                         default_entry=offset + dispatch[tag], implementation=binary)


@dataclass(frozen=True, slots=True)
class Request:
    """A finite public population and its independent C1 answer test.

    Answers, when supplied, are a prompt-independent enumeration of the
    bounded answer format. Synthesis prompts can be drawn from a separate
    finite C1 slice and are never treated as deployment mass.
    """

    prompts: tuple[c1.Incidence, ...]
    accepts: Callable[[c1.Incidence, c1.Incidence | c1.Word], bool]
    synthesis: tuple[c1.Incidence, ...] = ()
    answers: tuple = ()
    clock: int | None = None

    def __post_init__(self):
        if not self.prompts or not callable(self.accepts):
            raise ValueError("a request needs a nonempty population and answer test")
        if len({raw.labels[raw.entries[0]] for raw in (*self.prompts, *self.synthesis)}) != 1:
            raise ValueError("one discovery request uses one visible root template")
        if self.clock is not None and (type(self.clock) is not int or self.clock < 1):
            raise ValueError("task clock must be a positive integer")

    @property
    def tag(self):
        raw = self.prompts[0]
        return raw.labels[raw.entries[0]]


def standalone_scans(request, *, notation=c1.DECIMAL, input_width=2,
                     answer_width=4, preferred=None, state_bound=8):
    """Fit C3c word scans to accepted answers on bounded public cuts."""
    proposals = tuple((
        *((label,) for label in sorted(c1.PUBLIC.labels - set(notation.alphabet))),
        *notation.shortlex(answer_width),
    ))
    if request.answers:
        rendered = []
        for answer in request.answers:
            if type(answer) is int:
                rendered.append(notation.word(answer))
            elif isinstance(answer, tuple):
                rendered.append(answer)
            elif isinstance(answer, c1.Incidence):
                word = c1.SUCCESSOR_WORD.read(answer)
                if word is not None:
                    rendered.append(word)
        proposals = tuple(dict.fromkeys(rendered))
    results = []
    rows = tuple(dict.fromkeys((*request.synthesis, *request.prompts)))
    for arity in (1, 2):
        parsed = tuple((raw, c1.read_prompt(raw, arity)) for raw in rows)
        if any(prompt is None for _, prompt in parsed):
            continue
        recordings = []
        for raw, prompt in parsed:
            if max(map(len, prompt.words)) > input_width:
                continue
            answer = preferred(*prompt.words) if preferred is not None else None
            if answer is None or not request.accepts(raw, answer):
                answer = next((word for word in proposals if request.accepts(raw, word)), None)
            if answer is None:
                continue
            if len(answer) == 1 and answer[0] not in notation.alphabet:
                answer = answer[0]
            recordings.append((prompt.words, answer))
        for width in range(1, input_width + 1):
            cut = tuple((words, answer) for words, answer in recordings
                        if max(map(len, words)) <= width)
            try:
                scan = c3c.fit_scan(cut, notation.alphabet, max_states=state_bound)
                image = c3c.compile_scan(request.tag, scan)
            except ValueError:
                continue
            if check_route(image, rows, request.accepts):
                results.append(CompiledRoute(image))
    return tuple(dict.fromkeys(results))


def decision_routes(request):
    """Retain complete C3a decision layouts on a finite Boolean C1 slice."""
    rows = tuple(dict.fromkeys((*request.synthesis, *request.prompts)))
    prompts = {parsed.words[0]: raw for raw in rows
               if (parsed := c1.read_prompt(raw, 1)) is not None}
    if len(prompts) != len(rows):
        return ()
    try:
        solved = c3a.acquire_decision(
            prompts, lambda word, answer: request.accepts(prompts[word], (answer,))
        )
        search = c3a.fit_decision(solved, request.tag)
    except ValueError:
        return ()
    return tuple(CompiledRoute(layout.image) for layout in search.layouts
                 if c3a.verify_decision_certificate(layout)
                 and check_route(layout.image, rows, request.accepts))


def structured_routes(request, arithmetic, *, notation=c1.DECIMAL):
    """Fit C3c windows, record compositions, and expression-tree bindings."""
    if not request.answers:
        return ()
    medium = c3c.grade4_c1
    rows = request.synthesis or request.prompts
    structured = []
    for raw in rows:
        fields = tuple(slot for slot, child in enumerate(raw.links[raw.entries[0]])
                       if child is not None)
        if not 1 <= len(fields) <= len(c3c._FIELDS) or fields != c3c._FIELDS[:len(fields)]:
            return ()
        givens = medium._read(raw, (request.tag, len(fields)))
        if not isinstance(givens, medium.Form):
            return ()
        answers = []
        for value in request.answers:
            goal = value if isinstance(value, c1.Incidence) else medium.render(value)
            if request.accepts(raw, goal):
                answer = medium._read(goal)
                if answer is not None:
                    answers.append(answer)
        if not answers:
            return ()
        structured.append((givens.fields, tuple(dict.fromkeys(answers))))
    proposals = []
    for fit, compile_plan in (
        (lambda: c3c.fit_routing(structured, arithmetic.add.blank),
         lambda plan: c3c.compile_routing(request.tag, plan)),
        (lambda: c3c.fit_record(structured, arithmetic),
         lambda plan: c3c.link_c3c(arithmetic, {request.tag: ("record", plan)}).image),
    ):
        try:
            plan = fit()
            if plan is not None:
                proposals.append(compile_plan(plan))
        except ValueError:
            continue
    if all(len(args) == len(answers) == 1
           and isinstance(args[0], medium.Form) and type(answers[0]) is int
           for args, answers in structured):
        try:
            binding = c3c.fit_tree(
                ((args[0], notation.word(answers[0])) for args, answers in structured),
                arithmetic,
            )
            proposals.append(c3c.link_c3c(arithmetic, {request.tag: ("tree", binding)}).image)
        except ValueError:
            pass
    return tuple(CompiledRoute(image) for image in proposals
                 if check_route(image, (*rows, *request.prompts), request.accepts))


def discover_routes(request, *, kernel=None, notation=None, constants_width=3,
                    extended=True, shortcut_bound=4):
    """Verify complete executable alternatives for one bare C1 request."""
    if notation is None:
        notation = c1.DECIMAL if kernel is None else kernel.notation
    elif kernel is not None and notation != kernel.notation:
        raise ValueError("discovery notation disagrees with the verified kernel")
    kernel = discover_kernel(notation, extended=extended) if kernel is None else kernel
    rows = tuple(dict.fromkeys((*request.prompts, *request.synthesis)))
    options = []
    for image in kernel.c123:
        if check_route(image, rows, request.accepts):
            options.append(CompiledRoute(image))
        if any(c1.read_prompt(raw, 2) is None for raw in rows):
            continue
        for source in public_entries(image):
            for mapping in permutations(range(2)):
                try:
                    candidate = adapt_controller(image, source, request.tag, mapping)
                except ValueError:
                    continue
                if check_route(candidate.image, rows, request.accepts):
                    options.append(candidate)

    binary = (kernel.product.prepared, kernel.product.iterated, kernel.product.interned)
    operations = kernel.arithmetic
    multiply = lambda left, right: operations.run("Mul", left, right)
    bindings = find_constants(rows, request.accepts, multiply, notation=notation,
                              width=constants_width)
    preferred = None
    for binding in bindings:
        for image in binary:
            route = constant_image(image, request.tag, binding)
            if check_route(route.image, rows, request.accepts):
                options.append(route)
        if preferred is None:
            def preferred(word, substitution=binding):
                operands = (substitution.word, word) if substitution.port == 0 else (
                    word, substitution.word)
                return multiply(*operands)
    options.extend(standalone_scans(request, notation=notation, preferred=preferred))
    options.extend(decision_routes(request))
    options.extend(structured_routes(request, operations, notation=notation))
    options.extend(order_routes(rows, request.accepts, operations, notation=notation))
    rounding = round_route(rows, request.accepts, operations, notation=notation)
    if rounding is not None:
        options.append(rounding)

    shortcuts = discover_shortcuts(rows, request.accepts, notation=notation, width=constants_width)
    if len(shortcuts) > shortcut_bound:
        raise ValueError("printed shortcut search exceeded its declared finite bound")
    if request.tag in public_entries(binary[0]):
        for mask in product((False, True), repeat=len(shortcuts)):
            selected = tuple(shortcut for use, shortcut in zip(mask, shortcuts) if use)
            if selected:
                route = guarded_shortcuts(binary[0], selected, source_tag=request.tag)
                if check_route(route.image, rows, request.accepts):
                    options.append(route)
    return tuple(dict.fromkeys(options))


def _operation_value(operation, left, right):
    """Fast proposal filter. A column only acquires credit after C2 replay."""
    if operation == "Add":
        return left + right
    if operation == "Sub":
        return left - right if left >= right else None
    if operation == "Mul":
        return left * right
    if operation == "GCF":
        return gcd(left, right) if left or right else None
    if not right:
        return None
    quotient, remainder = divmod(left, right)
    return remainder if operation == "Rem" else quotient if operation == "Quot" or remainder == 0 else None


def _word_columns(rows, notation):
    """Extract whole numeral leaves by public field paths, with no task parser."""
    def leaves(raw, node, path, seen):
        if len(path) > 8 or node in seen:
            return
        links = raw.links[node]
        fields = [(slot, child) for slot, child in enumerate(links)
                  if slot != c1.NEXT and child is not None]
        if fields:
            seen.add(node)
            for slot, child in fields:
                yield from leaves(raw, child, (*path, slot), seen)
        elif path:
            chain = c1._chain_nodes(raw, node, c1.NEXT, seen)
            if (number := notation.value(chain)) is not None:
                yield path, number

    grids = tuple(dict(leaves(raw, raw.entries[0], (), set())) for raw in rows)
    return {("field", path): tuple(grid[path] for grid in grids)
            for path in grids[0] if all(path in grid for grid in grids)}


def _column_binary(columns, lefts, rights, operations):
    seen = set(columns.values())
    for operation, left, right in product(operations, lefts, rights):
        if left[0] == right[0] == "lit":
            continue
        values = tuple(_operation_value(operation, l, r)
                       for l, r in zip(columns[left], columns[right], strict=True))
        if None in values or values in seen:
            continue
        seen.add(values)
        yield (operation, left, right), values


def _compiled_arithmetic(code, operations, kernel):
    """Lower the selected routine vocabulary; return the separated C3e source."""
    arithmetic = kernel.arithmetic
    if "Add" in operations:
        c3c._emit_scan(code, "Add", arithmetic.add)
    if "Sub" in operations:
        c3c._emit_scan(code, "Sub", arithmetic.sub)
    if "Mul" in operations:
        c3c._emit_multiplier(code, arithmetic.mul, arithmetic.add)
    code.mark("fail")
    code.emit(Op.FAIL)
    if operations.isdisjoint(("Rem", "Quot", "ExactDiv", "GCF")):
        return None, None
    source = kernel.c123[4]
    offset = code.append(source)
    for operation in ("DivRem", "GCF"):
        dispatch = public_entries(source)[c3e.TAGS[operation]]
        _, entry = _word_loaders(source, dispatch)
        call = source.code[entry]
        if call.op != Op.CALL:
            raise ValueError("the installed operation lacks a callable entry")
        code.labels[operation] = offset + call.args[-1]
    return source, offset


def _emit_word_order(code, notation):
    """Compare canonical printed words by paired length and first differing digit."""
    code.mark("word-order")
    code.emit(Op.COPY, R[4], R[1])
    code.emit(Op.COPY, R[5], R[2])
    code.mark("order/length")
    code.emit(Op.EQ, R[4], NULL, "order/left-end")
    code.emit(Op.EQ, R[5], NULL, "order/greater")
    code.emit(Op.FOLLOW, R[4], R[4], c1.NEXT)
    code.emit(Op.FOLLOW, R[5], R[5], c1.NEXT)
    code.emit(Op.JUMP, "order/length")
    code.mark("order/left-end")
    code.emit(Op.NE, R[5], NULL, "order/less")
    code.mark("order/lex")
    code.emit(Op.EQ, R[1], NULL, "order/equal")
    code.emit(Op.READ, R[4], R[1])
    code.emit(Op.READ, R[5], R[2])
    code.probe({(left, right): ((i > j) - (i < j) + 1, 0)
                for i, left in enumerate(notation.digits)
                for j, right in enumerate(notation.digits)}, R[4], R[5], R[3], R[6])
    code.emit(Op.NE, R[3], Lit(1), "order/return")
    code.emit(Op.FOLLOW, R[1], R[1], c1.NEXT)
    code.emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
    code.emit(Op.JUMP, "order/lex")
    for name, flag in (("less", 0), ("equal", 1), ("greater", 2)):
        code.mark(f"order/{name}")
        code.emit(Op.COPY, R[3], Lit(flag))
        code.emit(Op.RETURN, R[15])
    code.mark("order/return")
    code.emit(Op.RETURN, R[15])


def _emit_order_choice(code, destinations):
    code.emit(Op.CALL, R[15], "word-order")
    for flag, destination in enumerate(destinations[:-1]):
        code.emit(Op.EQ, R[3], Lit(flag), destination)
    code.emit(Op.JUMP, destinations[-1])


def _emit_columns(code, kernel, outputs, *, ordered=(), shape=None, scope="columns"):
    """Allocate shared intermediate columns in a bounded paper frame."""
    computed = {}
    operations = set()
    frame = R[14]

    def subterms(term):
        yield term
        if term[0] not in ("field", "lit"):
            for operand in term[1:]:
                yield from subterms(operand)

    needed = {term for output in outputs for term in subterms(output)}

    def load(term, target):
        kind, *args = term
        if kind == "field":
            c3c._path(code, target, args[0])
        elif kind == "lit":
            _literal_word(code, target, R[15], kernel.notation.word(args[0]))
        else:
            code.emit(Op.FOLLOW, target, frame, computed[term])

    def compute(term):
        operation, *args = term
        if not args or operation in ("field", "lit") or term in computed:
            return
        for operand in args:
            compute(operand)
        if len(computed) >= len(c1.PUBLIC.slots):
            raise ValueError("composition exceeds the bounded paper frame")
        for register, operand in zip(R[1:3], args, strict=True):
            load(operand, register)
        if operation in ("Rem", "Quot", "ExactDiv"):
            code.emit(Op.CALL, R[15], "DivRem")
            if operation == "ExactDiv":
                code.emit(Op.READ, R[3], R[2])
                code.emit(Op.NE, R[3], Lit(kernel.notation.digits[0]), "fail")
            source = R[2 if operation == "Rem" else 1]
        elif operation == "GCF":
            code.emit(Op.CALL, R[12], operation)
            code.emit(Op.FOLLOW, R[12], R[1], c1.FIELD_SLOTS[0])
            c3c._copy_word(code, R[1], R[3], R[5], R[6], f"{scope}/gcf")
            source = R[3]
            computed.clear()
        else:
            code.emit(Op.CALL, R[15], operation)
            source = R[3]
        if not computed:
            code.emit(Op.ALLOC, frame, Lit(kernel.notation.digits[0]))
        slot = computed[term] = len(computed)
        code.emit(Op.LINK, frame, slot, source)
        operations.add(operation)
        if operation in ("Rem", "Quot"):
            complement = ("Quot" if operation == "Rem" else "Rem", *args)
            if complement in needed:
                if len(computed) >= len(c1.PUBLIC.slots):
                    raise ValueError("dual projection exceeds the paper frame")
                slot = computed[complement] = len(computed)
                code.emit(Op.LINK, frame, slot, R[1 if operation == "Rem" else 2])

    gcf = tuple(term for term in needed if term[0] == "GCF")
    if len(gcf) > 1:
        raise ValueError("composition requires multiple GCF frame resets")
    for term in gcf:
        compute(term)
    for term in outputs:
        compute(term)
    if ordered:
        for register, term in zip(R[1:3], outputs, strict=True):
            load(term, register)
        destinations = tuple(f"class/{label}" for label in ordered)
        _emit_order_choice(code, destinations)
        for label in dict.fromkeys(ordered):
            code.mark(f"class/{label}")
            code.emit(Op.ALLOC, R[3], Lit(label))
            code.emit(Op.STOP, R[3])
        _emit_word_order(code, kernel.notation)
    elif shape is not None:
        remaining = iter(enumerate(outputs))
        roots = (R[10], R[11], R[13])

        def construct(form, depth):
            tag, children = form
            root = roots[depth]
            code.emit(Op.ALLOC, root, Lit(tag))
            for slot, child in zip(c3c._FIELDS, children, strict=False):
                if child is None:
                    index, term = next(remaining)
                    load(term, R[1])
                    if term[0] == "field":
                        c3c._copy_word(code, R[1], R[4], R[5], R[6], f"{scope}/copy/{index}")
                        code.emit(Op.COPY, R[1], R[4])
                    value = R[1]
                else:
                    value = construct(child, depth + 1)
                code.emit(Op.LINK, root, slot, value)
            return root

        form = (shape, (None,) * len(outputs)) if type(shape) is int else shape
        code.emit(Op.STOP, construct(form, 0))
    else:
        term, = outputs
        if term[0] == "field":
            load(term, R[1])
            c3c._copy_word(code, R[1], R[3], R[5], R[6], f"{scope}/copy")
        else:
            load(term, R[3])
        code.emit(Op.STOP, R[3])
    return operations


def _compile_columns(tag, kernel, outputs, *, ordered=(), shape=None):
    code = _Code()
    _dispatch_tag(code, tag)
    operations = _emit_columns(code, kernel, outputs, ordered=ordered, shape=shape)
    image, offset = _compiled_arithmetic(code, operations, kernel)
    return CompiledRoute(code.binary(), source_offset=offset, implementation=image)


def _atomic_labels(request, rows, notation):
    labels = tuple(sorted(c1.PUBLIC.labels.difference(notation.alphabet)))
    answers = tuple(tuple(label for label in labels if request.accepts(raw, (label,)))
                    for raw in rows)
    return tuple(answer[0] for answer in answers) if all(len(answer) == 1 for answer in answers) else ()


def _threshold_route(tag, kernel, rows, labels, width):
    inputs = tuple(c1.read_prompt(raw, 1) for raw in rows)
    if any(prompt is None for prompt in inputs):
        return None
    notation = kernel.notation
    numbers = tuple(notation.value(prompt.words[0]) for prompt in inputs)
    if None in numbers:
        return None
    thresholds = tuple(notation.value(word) for word in notation.shortlex(width))

    @cache
    def fit(points):
        classes = set(label for _, label in points)
        if len(classes) == 1:
            return 0, next(iter(classes))
        options = {}
        for threshold in thresholds:
            if not points[0][0] <= threshold <= points[-1][0]:
                continue
            partition = tuple(tuple(point for point in points if (point[0] > threshold)
                                    - (point[0] < threshold) == sign) for sign in (-1, 0, 1))
            if points not in partition:
                options.setdefault(partition, threshold)
        best = None
        for partition, threshold in options.items():
            children = tuple(fit(group) if group else (0, min(classes)) for group in partition)
            if None not in children:
                cost = 1 + sum(item[0] for item in children)
                key = (cost, max(map(len, partition)))
                if best is None or key < best[0]:
                    best = key, (threshold, tuple(child[1] for child in children))
        return None if best is None else (best[0][0], best[1])

    points = tuple(sorted(set(zip(numbers, labels))))
    if len({number for number, _ in points}) != len(points):
        return None
    plan = fit(points)
    if plan is None:
        return None
    code = _Code()
    _dispatch_tag(code, tag)

    def emit(tree, path):
        code.mark(path)
        if type(tree) is int:
            code.emit(Op.ALLOC, R[3], Lit(tree))
            code.emit(Op.STOP, R[3])
            return
        threshold, children = tree
        code.emit(Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[0])
        _literal_word(code, R[2], R[15], notation.word(threshold))
        destinations = tuple(f"{path}/{index}" for index in range(len(children)))
        _emit_order_choice(code, destinations)
        for child, destination in zip(children, destinations):
            emit(child, destination)

    emit(plan[1], "threshold")
    _emit_word_order(code, notation)
    code.mark("fail")
    code.emit(Op.FAIL)
    return CompiledRoute(code.binary())


def _order_fits(columns, pairs, labels):
    for left, right in pairs:
        result = {}
        for x, y, label in zip(columns[left], columns[right], labels, strict=True):
            sign = (x > y) - (x < y)
            if result.setdefault(sign, label) != label:
                break
        else:
            yield (left, right), tuple(result.get(sign, labels[0]) for sign in (-1, 0, 1))


def _record_fits(request, rows, columns, shape, refs):
    tag, arity = shape
    medium = c3c.grade4_c1

    @cache
    def possible(index, values):
        return request.accepts(rows[index], medium.render(medium.Form(tag, values)))

    for terms in refs:
        if len(terms) != arity:
            continue
        if all(possible(index, values) for index, values in enumerate(zip(
                *(columns[term] for term in terms), strict=True))):
            yield terms


def _scale_record_routes(request, rows, kernel, shape, check):
    """Try paired positional records or common-factor normalization."""
    if not isinstance(shape, tuple):
        return ()
    tag, arity = shape
    columns = _word_columns(rows, kernel.notation)
    medium = c3c.grade4_c1

    @cache
    def evaluate(term):
        if term in columns:
            return columns[term]
        operation, left, right = term
        l, r = evaluate(left), evaluate(right)
        return tuple(None if (a is None or b is None) else _operation_value(operation, a, b)
                     for a, b in zip(l, r, strict=True))

    def candidates():
        if arity == 2:
            factors = tuple(("Mul", left, right) for left, right in permutations(columns, 2))
            for numerator, denominator in product((*columns, *factors), columns):
                common = ("GCF", numerator, denominator)
                yield ("ExactDiv", numerator, common), ("ExactDiv", denominator, common)
        elif arity == 3:
            groups = {}
            for term in columns:
                _, path = term
                groups.setdefault(path[:-1], []).append(term)
            records = tuple(tuple(values) for values in groups.values() if len(values) == arity)
            if len(records) != 2:
                return
            for left, right in product(*(tuple(permutations(fields)) for fields in records)):
                l_scale, r_scale = left[-1], right[-1]
                if columns[l_scale] != columns[r_scale]:
                    continue
                a, b = (("Add", ("Mul", coarse, scale), fine) for coarse, fine, scale in (left, right))
                for operation, x, y in (("Add", a, b), ("Sub", a, b), ("Sub", b, a)):
                    value = (operation, x, y)
                    yield from permutations((("Quot", value, l_scale), ("Rem", value, l_scale), l_scale))

    for terms in candidates():
        values = tuple(evaluate(term) for term in terms)
        if not all(None not in parts and request.accepts(raw, medium.render(medium.Form(tag, parts)))
                   for raw, parts in zip(rows, zip(*values, strict=True), strict=True)):
            continue
        try:
            route = _compile_columns(request.tag, kernel, terms, shape=tag)
        except ValueError:
            continue
        if check(route):
            return (route,)
    return ()


def _nested_record_routes(request, rows, kernel, output_kind, check):
    """Fit small independent edits to an observed record or a pair of such records."""
    if output_kind == "number":
        return ()
    medium = c3c.grade4_c1
    forms = tuple(medium._read(raw, (request.tag, 1)) for raw in rows)
    if any(not isinstance(form, medium.Form) or not isinstance(form.fields[0], medium.Form)
           for form in forms):
        return ()

    def schema(value):
        return (value.tag, tuple(map(schema, value.fields))) if isinstance(value, medium.Form) else None

    shape, *other = (schema(form.fields[0]) for form in forms)
    if any(candidate != shape for candidate in other):
        return ()
    columns = _word_columns(rows, kernel.notation)
    fields = tuple(columns)
    if not 2 <= len(fields) <= 3:
        return ()

    def primitives(term):
        radix = len(kernel.notation.digits)
        for operation, value in product(("Add", "Sub", "Mul", "ExactDiv"),
                                        (*range(1, radix), radix, radix ** 2)):
            column = tuple(_operation_value(operation, n, value) for n in columns[term])
            if None not in column:
                changed = (operation, term, ("lit", value))
                columns[changed] = column
                yield changed

    def candidates():
        options = tuple((term, *primitives(term)) for term in fields)
        if any(child is not None for child in shape[1]):
            yield from ((shape, terms) for terms in product(*options)
                        if sum(term not in fields for term in terms) <= 2)
        elif len(fields) == 2:
            for constructor, arity in medium._ARITIES.items():
                if arity != 2:
                    continue
                container = constructor, (shape, shape)
                for changed, stable in permutations(range(len(fields))):
                    for literal in range(1, len(kernel.notation.digits)):
                        unit = ("lit", literal)
                        rest = ("Sub", fields[changed], unit)
                        if rest not in columns:
                            continue
                        columns[unit] = (literal,) * len(rows)
                        outputs = [fields[stable]] * 4
                        outputs[changed] = unit
                        outputs[changed + 2] = rest
                        yield container, tuple(outputs)

    def render(form, values):
        if form is None:
            return next(values)
        tag, children = form
        return medium.Form(tag, tuple(render(child, values) for child in children))

    for form, terms in candidates():
        if not all(request.accepts(raw, medium.render(render(form, iter(values)))) for raw, values
                   in zip(rows, zip(*(columns[term] for term in terms), strict=True), strict=True)):
            continue
        route = _compile_columns(request.tag, kernel, terms, shape=form)
        if check(route):
            return (route,)
    return ()


def _tree_routes(request, rows, kernel, check):
    """Bind binary public constructor labels to frozen arithmetic routines."""
    tags = set()
    notation = kernel.notation

    def parse(raw, node, depth, seen):
        if depth > 8 or node in seen:
            raise ValueError("expression exceeds the declared tree bound")
        links = raw.links[node]
        fields = tuple(slot for slot, child in enumerate(links) if child is not None)
        if fields == c1.FIELD_SLOTS:
            tag = raw.labels[node]
            tags.add(tag)
            seen.add(node)
            return tag, *(parse(raw, links[slot], depth + 1, seen) for slot in fields)
        word = c1._chain_nodes(raw, node, c1.NEXT, seen)
        value = notation.value(word)
        if value is None:
            raise ValueError("expression contains a nonnumerical leaf")
        return value

    trees = []
    for raw in rows:
        links = raw.links[raw.entries[0]]
        if tuple(slot for slot, child in enumerate(links) if child is not None) != c1.FIELD_SLOTS[:1]:
            return ()
        try:
            tree = parse(raw, links[c1.FIELD_SLOTS[0]], 0, set())
        except ValueError:
            return ()
        if not isinstance(tree, tuple):
            return ()
        trees.append(tree)
    if len(tags) > 4:
        return ()

    def evaluate(tree, binding):
        if type(tree) is int:
            return tree
        tag, left, right = tree
        operands = (evaluate(left, binding), evaluate(right, binding))
        return None if None in operands else _operation_value(binding[tag], *operands)

    def layout(tree, binding, path):
        if type(tree) is int:
            return ((path, None),), ("field", path)
        tag, *children = tree
        tests, terms = zip(*(layout(child, binding, (*path, slot))
                             for child, slot in zip(children, c1.FIELD_SLOTS, strict=True)))
        return ((path, tag), *(test for group in tests for test in group)), (binding[tag], *terms)

    for choices in product(("Add", "Sub", "Mul", "ExactDiv"), repeat=len(tags)):
        binding = dict(zip(sorted(tags), choices, strict=True))
        answers = tuple(evaluate(tree, binding) for tree in trees)
        if None in answers or not all(request.accepts(raw, notation.word(answer))
                                      for raw, answer in zip(rows, answers, strict=True)):
            continue
        layouts = tuple(dict.fromkeys(layout(tree, binding, c1.FIELD_SLOTS[:1]) for tree in trees))
        direct = _Code()
        _dispatch_tag(direct, request.tag)
        for index, (tests, term) in enumerate(layouts):
            direct.mark(f"check/{index}")
            miss = f"check/{index + 1}" if index + 1 < len(layouts) else "fail"
            for path, tag in tests:
                c3c._path(direct, R[1], path)
                direct.emit(Op.READ, R[2], R[1])
                if tag is None:
                    for label in sorted(tags):
                        direct.emit(Op.EQ, R[2], Lit(label), miss)
                else:
                    direct.emit(Op.NE, R[2], Lit(tag), miss)
            direct.emit(Op.JUMP, f"evaluate/{index}")
        for index, (_, term) in enumerate(layouts):
            scope = f"evaluate/{index}"
            direct.mark(scope)
            _emit_columns(direct, kernel, (term,), scope=scope)
        source, offset = _compiled_arithmetic(direct, set(choices), kernel)
        lowered = CompiledRoute(direct.binary(), source_offset=offset, implementation=source)
        alternatives = [lowered] if check(lowered) else []

        code = _Code()
        _dispatch_tag(code, request.tag)
        tree_code = _Code()
        c3c._emit_tree(tree_code, "tree", binding)
        labels = {}
        for label, at in tree_code.labels.items():
            labels.setdefault(at, []).append(label)
        for pc in range(len(tree_code.code) + 1):
            for label in labels.get(pc, ()):
                code.mark(label)
            if pc == len(tree_code.code):
                break
            op, args = tree_code.code[pc]
            if op == Op.CALL and args[-1] == "ExactDiv":
                # DivRem preserves R12 but uses the expression frame's R13 internally.
                code.emit(Op.COPY, R[12], R[13])
                code.emit(Op.CALL, args[0], "DivRem")
                code.emit(Op.COPY, R[13], R[12])
                code.emit(Op.FOLLOW, R[12], R[1], c1.FIELD_SLOTS[0])
                code.emit(Op.READ, R[3], R[2])
                code.emit(Op.NE, R[3], Lit(notation.digits[0]), "fail")
                code.emit(Op.COPY, R[3], R[1])
            else:
                code.emit(op, *args)
        code.emit(Op.STOP, R[3])
        source, offset = _compiled_arithmetic(code, set(choices), kernel)
        route = CompiledRoute(code.binary(), source_offset=offset, implementation=source)
        if check(route):
            alternatives.append(route)
        if alternatives:
            return tuple(alternatives)
    return ()


def _estimate_routes(request, rows, kernel, width, check):
    """Fit rounding before a frozen binary operation at a visible radix power."""
    notation = kernel.notation
    radix = len(notation.digits)
    places_by_value = {radix ** places: places for places in range(1, width)}
    columns = _word_columns(rows, notation)
    if len(columns) != len(c3c._FIELDS) or any(len(path) != 1 for _, path in columns):
        return ()
    blank = notation.digits[0]

    for left, right, place in permutations(columns):
        scales = columns[place]
        if any(value not in places_by_value for value in scales):
            continue
        cases = tuple(zip(columns[left], columns[right], scales, strict=True))
        for operation, flags, cutoff in product(("Add", "Sub", "Mul", "ExactDiv"),
                                                  ((True, True), (True, False), (False, True)),
                                                  range(1, radix)):
            for raw, (a, b, scale) in zip(rows, cases, strict=True):
                operands = tuple(((value // scale + (value % scale >= cutoff * (scale // radix)))
                                  * scale if rounded else value)
                                 for value, rounded in zip((a, b), flags, strict=True))
                result = _operation_value(operation, *operands)
                if result is None or not request.accepts(raw, notation.word(result)):
                    break
            else:
                code = _Code()
                _dispatch_tag(code, request.tag)
                c3c._path(code, R[4], place[1])
                active = tuple(sorted({places_by_value[value] for value in scales}))
                e = code.emit
                e(Op.READ, R[5], R[4])
                e(Op.NE, R[5], Lit(notation.digits[1]), "fail")
                for count in range(1, max(active) + 2):
                    e(Op.FOLLOW, R[4], R[4], c1.NEXT)
                    e(Op.EQ, R[4], NULL, f"scale/{count - 1}" if count - 1 in active else "fail")
                    e(Op.READ, R[5], R[4])
                    e(Op.NE, R[5], Lit(blank), "fail")
                e(Op.JUMP, "fail")
                for places in active:
                    code.mark(f"scale/{places}")
                    c3c._path(code, R[1], left[1])
                    if flags[0]:
                        e(Op.CALL, R[15], f"round/{places}")
                    e(Op.COPY, R[14], R[3 if flags[0] else 1])
                    c3c._path(code, R[1 if flags[1] else 2], right[1])
                    if flags[1]:
                        e(Op.CALL, R[15], f"round/{places}")
                        e(Op.COPY, R[2], R[3])
                    e(Op.COPY, R[1], R[14])
                    e(Op.JUMP, "apply")
                code.mark("apply")
                if operation == "ExactDiv":
                    e(Op.CALL, R[15], "DivRem")
                    e(Op.READ, R[3], R[2])
                    e(Op.NE, R[3], Lit(blank), "fail")
                    e(Op.STOP, R[1])
                else:
                    e(Op.CALL, R[15], operation)
                    e(Op.STOP, R[3])
                for places in active:
                    _emit_rounded(code, f"round/{places}", places, cutoff, notation)
                source, offset = _compiled_arithmetic(code, {"Add", operation}, kernel)
                route = CompiledRoute(code.binary(), source_offset=offset, implementation=source)
                if check(route):
                    return (route,)
    return ()


def _join_routes(request, rows, kernel, check):
    """Join bounded tuples of visible numeral blocks in a checked order."""
    notation = kernel.notation
    columns = _word_columns(rows, notation)
    if len(columns) < 2 or len(columns) > 8:
        return ()
    for count in range(2, min(len(columns), 4) + 1):
        for terms in permutations(columns, count):
            if not all(request.accepts(raw, tuple(symbol for value in parts for symbol in notation.word(value)))
                       for raw, parts in zip(rows, zip(*(columns[term] for term in terms), strict=True))):
                continue
            code = _Code()
            _dispatch_tag(code, request.tag)
            code.emit(Op.COPY, R[3], c3c._NULL)
            for index, (_, path) in enumerate(terms):
                c3c._path(code, R[1], path)
                code.mark(f"join/{index}")
                code.emit(Op.READ, R[4], R[1])
                code.emit(Op.ALLOC, R[4], R[4])
                code.emit(Op.NE, R[3], NULL, f"join/{index}/append")
                code.emit(Op.COPY, R[3], R[4])
                code.emit(Op.JUMP, f"join/{index}/advance")
                code.mark(f"join/{index}/append")
                code.emit(Op.LINK, R[5], c1.NEXT, R[4])
                code.mark(f"join/{index}/advance")
                code.emit(Op.COPY, R[5], R[4])
                code.emit(Op.FOLLOW, R[1], R[1], c1.NEXT)
                code.emit(Op.NE, R[1], NULL, f"join/{index}")
            code.emit(Op.STOP, R[3])
            code.mark("fail")
            code.emit(Op.FAIL)
            route = CompiledRoute(code.binary())
            if check(route):
                return (route,)
    return ()


def _fit_columns(request, rows, kernel, *, answer_shape, width, check):
    notation = kernel.notation
    columns = _word_columns(rows, notation)
    if not columns:
        return ()
    fields = tuple(columns)
    columns.update({("lit", digit): (digit,) * len(rows) for digit in range(len(notation.digits))})
    atoms = tuple(columns)
    operations = ("Add", "Sub", "Mul", "ExactDiv", "Rem", "GCF")
    first = dict(_column_binary(columns, atoms, atoms, operations))
    columns.update(first)
    labels = _atomic_labels(request, rows, notation)
    if labels and (threshold := _threshold_route(request.tag, kernel, rows, labels, width)) is not None:
        if check(threshold):
            return (threshold,)

    def compile_matches(candidates, **kwargs):
        for outputs in candidates:
            try:
                route = _compile_columns(request.tag, kernel, outputs, **kwargs)
            except ValueError:
                continue
            if check(route):
                return (route,)
        return ()

    if labels:
        for terms, ordered in _order_fits(columns, product(columns, repeat=2), labels):
            if route := compile_matches((terms,), ordered=ordered):
                return route
        return ()

    numeric = answer_shape in (None, "number")
    shapes = (answer_shape,) if isinstance(answer_shape, tuple) else ()
    if answer_shape is None:
        shapes = tuple(sorted({
            (label, c3c.grade4_c1._ARITIES[label]) for raw in rows for label in raw.labels
            if c3c.grade4_c1._ARITIES.get(label) in (2, 3)
        }))
    if not numeric and not shapes:
        return ()

    @cache
    def accepts_number(index, value):
        return request.accepts(rows[index], notation.word(value))

    def number_matches(terms):
        return ((term,) for term in terms if all(accepts_number(i, value)
                for i, value in enumerate(columns[term])))

    if numeric:
        if route := compile_matches(number_matches((*fields, *first))):
            return route
    for shape in shapes:
        # First try record ports with at most one computed field.
        _, arity = shape
        for compute_at in range(arity):
            refs = product(*(tuple(columns) if slot == compute_at else atoms for slot in range(arity)))
            if route := compile_matches(_record_fits(request, rows, columns, shape, refs), shape=shape[0]):
                return route

    if shapes and isinstance(answer_shape, tuple):
        # Two independent outputs may both require one operation.
        tag, arity = answer_shape
        if arity == 2:
            refs = product(first, repeat=2)
        else:
            refs = (tuple(items) for plain in range(arity)
                    for items in product(*(atoms if i == plain else first for i in range(arity))))
        if route := compile_matches(_record_fits(request, rows, columns, answer_shape,
                                                 islice(refs, 65_536)), shape=tag):
            return route

    for lefts, rights in ((first, atoms), (atoms, first)):
        generated = _column_binary(columns, lefts, rights, operations)
        for term, values in islice(generated, 8192):
            if numeric and all(accepts_number(i, value) for i, value in enumerate(values)):
                if route := compile_matches(((term,),)):
                    return route
            if not isinstance(answer_shape, tuple) or answer_shape[1] > 2:
                continue
            columns[term] = values
            for shape in shapes:
                _, arity = shape
                for compute_at in range(arity):
                    refs = product(*((term,) if slot == compute_at else atoms for slot in range(arity)))
                    if route := compile_matches(_record_fits(request, rows, columns, shape, refs),
                                                shape=shape[0]):
                        return route
            del columns[term]
    return ()


def _positional_digit_routes(request, rows, notation):
    """Select one numeral place using the length of a visible radix power."""
    parsed = tuple(c1.read_prompt(raw, 2) for raw in rows)
    if any(prompt is None for prompt in parsed):
        return ()
    blank, one, *_ = notation.digits
    results = []
    for value_port, scale_port in permutations(range(2)):
        for raw, prompt in zip(rows, parsed, strict=True):
            word = prompt.words[value_port]
            scale = prompt.words[scale_port]
            if (notation.value(word) is None or scale[0] != one or
                    any(symbol != blank for symbol in scale[1:]) or len(scale) > len(word)):
                break
            digit = word[-len(scale)]
            if not request.accepts(raw, _shift((digit,), len(scale) - 1, blank)):
                break
        else:
            code = _Code()
            _dispatch_tag(code, request.tag)
            cursor, lead, scale, width, symbol, tail, cell = R[1:8]
            emit = code.emit
            emit(Op.FOLLOW, cursor, R[0], c1.FIELD_SLOTS[value_port])
            emit(Op.FOLLOW, scale, R[0], c1.FIELD_SLOTS[scale_port])
            emit(Op.READ, symbol, scale)
            emit(Op.NE, symbol, Lit(one), "fail")
            emit(Op.COPY, lead, cursor)
            emit(Op.COPY, width, scale)
            code.mark("align")
            emit(Op.FOLLOW, width, width, c1.NEXT)
            emit(Op.FOLLOW, lead, lead, c1.NEXT)
            emit(Op.EQ, width, NULL, "select")
            emit(Op.EQ, lead, NULL, "fail")
            emit(Op.READ, symbol, width)
            emit(Op.NE, symbol, Lit(blank), "fail")
            emit(Op.JUMP, "align")
            code.mark("seek")
            emit(Op.FOLLOW, cursor, cursor, c1.NEXT)
            emit(Op.FOLLOW, lead, lead, c1.NEXT)
            code.mark("select")
            emit(Op.NE, lead, NULL, "seek")
            emit(Op.READ, symbol, cursor)
            emit(Op.ALLOC, R[8], symbol)
            emit(Op.EQ, symbol, Lit(blank), "done")
            emit(Op.COPY, tail, R[8])
            code.mark("pad")
            emit(Op.FOLLOW, scale, scale, c1.NEXT)
            emit(Op.EQ, scale, NULL, "done")
            emit(Op.ALLOC, cell, Lit(blank))
            emit(Op.LINK, tail, c1.NEXT, cell)
            emit(Op.COPY, tail, cell)
            emit(Op.JUMP, "pad")
            code.mark("done")
            emit(Op.STOP, R[8])
            code.mark("fail")
            emit(Op.FAIL)
            candidate = CompiledRoute(code.binary())
            if check_route(candidate.image, rows, request.accepts):
                results.append(candidate)
    return tuple(results)


def _radix_expansion_routes(request, rows, notation, *, width=3):
    """Test positional partitions and expression associations against C1."""
    medium = c3c.grade4_c1
    radix = len(notation.digits)

    def partitions(word, offset=0):
        for stop in range(offset + 1, min(len(word), offset + 2) + 1):
            block = word[offset:stop]
            significant = next((index for index, symbol in enumerate(block) if symbol != blank),
                               len(block) - 1)
            value = notation.value(block[significant:])
            if value is None:
                continue
            remaining = len(word) - stop
            if remaining:
                place = radix ** remaining
                term = medium.Form(medium.EXPR_MUL, (value, place))
                for suffix in partitions(word, stop):
                    yield (term, *suffix)
            else:
                yield (value,)

    def sums(terms):
        if len(terms) == 1:
            yield terms[0]
        for split in range(1, len(terms)):
            for left, right in product(sums(terms[:split]), sums(terms[split:])):
                yield medium.Form(medium.EXPR_ADD, (left, right))

    if notation != c1.DECIMAL:
        return ()
    recordings = []
    blank = notation.digits[0]
    for raw in rows:
        prompt = c1.read_prompt(raw, 1)
        if prompt is None:
            return ()
        word, = prompt.words
        if not 2 <= len(word) <= width or notation.value(word) is None:
            return ()
        accepted = tuple(dict.fromkeys(
            candidate for pieces in partitions(word) if len(pieces) > 1
            for candidate in sums(pieces) if request.accepts(raw, medium.render(candidate))
        ))
        if not accepted:
            return ()
        recordings.append(((notation.value(word),), accepted))
    try:
        plan = c3c.fit_routing(recordings, blank)
    except ValueError:
        return ()
    if plan is None:
        return ()
    candidate = CompiledRoute(c3c.compile_routing(request.tag, plan))
    return (candidate,) if check_route(candidate.image, rows, request.accepts) else ()


def _separator_parts(word, notation):
    separators = tuple(i for i, symbol in enumerate(word) if symbol not in notation.alphabet)
    if len(separators) != 1:
        return None
    position, = separators
    whole, separator, fraction = word[:position], word[position], word[position + 1:]
    if notation.value(whole) is None or not fraction:
        return None
    return whole, separator, fraction


def _fixed_point_order_routes(request, rows, notation):
    """Fit a separator-aware comparison of whole and fractional digit strings."""
    parsed = tuple(c1.read_prompt(raw, 2) for raw in rows)
    if any(prompt is None for prompt in parsed):
        return ()
    parts = tuple(tuple(_separator_parts(word, notation) for word in prompt.words)
                  for prompt in parsed)
    if any(part is None for pair in parts for part in pair):
        return ()
    separators = {part[1] for pair in parts for part in pair}
    if len(separators) != 1:
        return ()
    separator, = separators
    blank = notation.digits[0]
    digits = {symbol: value for value, symbol in enumerate(notation.digits)}
    flags = {}
    for raw, ((left, _, suffix), (right, _, ending)) in zip(rows, parts, strict=True):
        precision = max(len(suffix), len(ending))
        l, r = ((len(whole), tuple(digits[symbol] for symbol in (
                    *whole, *fraction, *((blank,) * (precision - len(fraction))))))
                for whole, fraction in ((left, suffix), (right, ending)))
        flag = (l > r) - (l < r)
        options = tuple(label for label in sorted(c1.PUBLIC.labels) if request.accepts(raw, (label,)))
        if len(options) != 1 or flags.setdefault(flag, options[0]) != options[0]:
            return ()
    if len(flags) != 3:
        return ()

    code = _Code()
    _dispatch_tag(code, request.tag)
    emit = code.emit
    for register, slot in zip(R[1:3], c1.FIELD_SLOTS, strict=True):
        emit(Op.FOLLOW, register, R[0], slot)
    emit(Op.COPY, R[4], R[1])
    emit(Op.COPY, R[5], R[2])
    code.mark("integer-length")
    emit(Op.READ, R[6], R[4])
    emit(Op.READ, R[7], R[5])
    emit(Op.EQ, R[6], Lit(separator), "integer-left-end")
    emit(Op.EQ, R[7], Lit(separator), "greater")
    emit(Op.FOLLOW, R[4], R[4], c1.NEXT)
    emit(Op.FOLLOW, R[5], R[5], c1.NEXT)
    emit(Op.JUMP, "integer-length")
    code.mark("integer-left-end")
    emit(Op.NE, R[7], Lit(separator), "less")

    def letter_order():
        code.probe({(left, right): ((i > j) - (i < j) + 1, blank)
                    for left, i in digits.items() for right, j in digits.items()},
                   R[6], R[7], R[8], R[9])
        emit(Op.EQ, R[8], Lit(0), "less")
        emit(Op.NE, R[8], Lit(1), "greater")

    code.mark("integer-order")
    emit(Op.READ, R[6], R[1])
    emit(Op.READ, R[7], R[2])
    emit(Op.EQ, R[6], Lit(separator), "suffix-entry")
    letter_order()
    emit(Op.FOLLOW, R[1], R[1], c1.NEXT)
    emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
    emit(Op.JUMP, "integer-order")
    code.mark("suffix-entry")
    emit(Op.FOLLOW, R[1], R[1], c1.NEXT)
    emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
    code.mark("fraction-order")
    for cursor, symbol, side in ((R[1], R[6], "left"), (R[2], R[7], "right")):
        emit(Op.COPY, symbol, Lit(blank))
        emit(Op.EQ, cursor, NULL, f"fraction/{side}-done")
        emit(Op.READ, symbol, cursor)
        emit(Op.FOLLOW, cursor, cursor, c1.NEXT)
        code.mark(f"fraction/{side}-done")
    letter_order()
    emit(Op.NE, R[1], NULL, "fraction-order")
    emit(Op.NE, R[2], NULL, "fraction-order")
    for outcome, name in ((0, "equal"), (-1, "less"), (1, "greater")):
        code.mark(name)
        emit(Op.ALLOC, R[3], Lit(flags[outcome]))
        emit(Op.STOP, R[3])
    code.mark("fail")
    emit(Op.FAIL)
    route = CompiledRoute(code.binary())
    return (route,) if check_route(route.image, rows, request.accepts) else ()


def _fixed_point_pack_routes(request, rows, notation):
    """Fit a printed separator and positional scale to visible numeral fields."""
    columns = {path: tuple(map(notation.word, values))
               for (_, path), values in _word_columns(rows, notation).items()}
    blank, one, *_ = notation.digits
    for whole, numerator, scale in permutations(columns, 3):
        scales = columns[scale]
        if any(len(word) < 2 or word[0] != one or any(symbol != blank for symbol in word[1:])
               for word in scales):
            continue
        data = tuple((a, b, len(c) - 1) for a, b, c in zip(columns[whole], columns[numerator], scales))
        if any(len(numerator_word) > width for _, numerator_word, width in data):
            continue
        for separator in sorted(c1.PUBLIC.labels - set(notation.alphabet)):
            if not all(request.accepts(raw, (*a, separator, *((blank,) * (width - len(b))), *b))
                       for raw, (a, b, width) in zip(rows, data, strict=True)):
                continue
            code = _Code()
            _dispatch_tag(code, request.tag)
            emit = code.emit
            c3c._path(code, R[1], whole)
            c3c._copy_word(code, R[1], R[3], R[5], R[6], "integer")
            emit(Op.ALLOC, R[11], Lit(separator))
            emit(Op.LINK, R[5], c1.NEXT, R[11])
            c3c._path(code, R[1], numerator)
            c3c._path(code, R[2], scale)
            emit(Op.READ, R[6], R[2])
            emit(Op.NE, R[6], Lit(one), "fail")
            emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
            emit(Op.COPY, R[4], R[1])
            code.mark("align")
            emit(Op.EQ, R[4], NULL, "pad")
            emit(Op.EQ, R[2], NULL, "fail")
            emit(Op.READ, R[6], R[2])
            emit(Op.NE, R[6], Lit(blank), "fail")
            emit(Op.FOLLOW, R[4], R[4], c1.NEXT)
            emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
            emit(Op.JUMP, "align")
            code.mark("pad")
            emit(Op.EQ, R[2], NULL, "fraction")
            emit(Op.READ, R[6], R[2])
            emit(Op.NE, R[6], Lit(blank), "fail")
            emit(Op.ALLOC, R[6], Lit(blank))
            emit(Op.LINK, R[11], c1.NEXT, R[6])
            emit(Op.COPY, R[11], R[6])
            emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
            emit(Op.JUMP, "pad")
            code.mark("fraction")
            c3c._copy_word(code, R[1], R[4], R[5], R[6], "fraction-copy")
            emit(Op.LINK, R[11], c1.NEXT, R[4])
            emit(Op.STOP, R[3])
            code.mark("fail")
            emit(Op.FAIL)
            route = CompiledRoute(code.binary())
            if check_route(route.image, rows, request.accepts):
                return (route,)
    return ()


def _fixed_point_unpack_routes(request, rows, notation):
    """Fit a joint record of positional values read from one separated word."""
    medium = c3c.grade4_c1
    prompts = tuple(c1.read_prompt(raw, 1) for raw in rows)
    if any(prompt is None for prompt in prompts):
        return ()
    parts = tuple(_separator_parts(prompt.words[0], notation) for prompt in prompts)
    if any(part is None for part in parts):
        return ()
    separators = {part[1] for part in parts}
    if len(separators) != 1:
        return ()
    separator, = separators
    blank, one, *_ = notation.digits
    digits = {symbol: value for value, symbol in enumerate(notation.digits)}
    radix = len(digits)
    data = tuple((notation.value(integer), sum(digits[symbol] * radix ** exponent
                 for exponent, symbol in enumerate(reversed(fraction))), radix ** len(fraction))
                 for integer, _, fraction in parts)
    tags = tuple(tag for tag, arity in medium._ARITIES.items() if arity == 3)
    for label, order in product(tags, permutations(range(3))):
        if not all(request.accepts(raw, medium.render(medium.Form(label, tuple(nums[i] for i in order))))
                   for raw, nums in zip(rows, data, strict=True)):
            continue
        code = _Code()
        _dispatch_tag(code, request.tag)
        emit = code.emit
        emit(Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[0])
        emit(Op.ALLOC, R[11], Lit(one))
        emit(Op.COPY, R[5], R[11])
        emit(Op.COPY, R[13], c3c._NULL)
        code.mark("integer")
        emit(Op.READ, R[6], R[1])
        emit(Op.EQ, R[6], Lit(separator), "fraction-entry")
        c3c._push(code, R[13], R[6])
        emit(Op.FOLLOW, R[1], R[1], c1.NEXT)
        emit(Op.JUMP, "integer")
        code.mark("fraction-entry")
        emit(Op.COPY, R[14], R[1])
        emit(Op.COPY, R[3], R[13])
        c3c._reverse_output(code, "integer")
        emit(Op.COPY, R[13], R[3])
        emit(Op.FOLLOW, R[1], R[14], c1.NEXT)
        c3c._copy_word(code, R[1], R[3], R[7], R[6], "numerator")
        c3c._trim_output(code, "numerator", blank)
        code.mark("denominator")
        emit(Op.ALLOC, R[6], Lit(blank))
        emit(Op.LINK, R[5], c1.NEXT, R[6])
        emit(Op.COPY, R[5], R[6])
        emit(Op.FOLLOW, R[14], R[14], c1.NEXT)
        emit(Op.FOLLOW, R[7], R[14], c1.NEXT)
        emit(Op.NE, R[7], NULL, "denominator")
        emit(Op.ALLOC, R[4], Lit(label))
        for slot, index in zip(c3c._FIELDS, order, strict=True):
            emit(Op.LINK, R[4], slot, (R[13], R[3], R[11])[index])
        emit(Op.STOP, R[4])
        code.mark("fail")
        emit(Op.FAIL)
        route = CompiledRoute(code.binary())
        if check_route(route.image, rows, request.accepts):
            return (route,)
    return ()


def _aligned_radix_record_routes(request, rows, kernel):
    """Find scalar operations on numerals aligned to one of two printed scales."""
    medium = c3c.grade4_c1
    notation = kernel.notation
    columns = _word_columns(rows, notation)
    fields = tuple(path for (_, path) in columns)
    if len(fields) < 4 or len(fields) > len(c1.PUBLIC.slots):
        return ()
    blank, one, *_ = notation.digits
    words = {path: tuple(map(notation.word, columns["field", path])) for path in fields}
    scales = tuple(path for path in fields if all(
        word[0] == one and len(word) > 1 and all(symbol == blank for symbol in word[1:])
        for word in words[path]))
    record_tags = tuple(tag for tag, arity in medium._ARITIES.items() if arity == 2)

    for left_scale, right_scale in permutations(scales, 2):
        symbols = tuple(path for path in fields if path not in (left_scale, right_scale))
        for left_value, right_value in permutations(symbols, 2):
            columns_by_path = (columns["field", path] for path in (
                left_value, left_scale, right_value, right_scale))
            normalized = tuple(
                (a * (max(u, v) // u), b * (max(u, v) // v), max(u, v))
                for a, u, b, v in zip(*columns_by_path, strict=True)
            )
            for operation, output_tag, order in product(
                    ("Add", "Sub", "Mul"), record_tags, permutations(range(2))):
                values = tuple((_operation_value(operation, a, b), scale)
                               for a, b, scale in normalized)
                if not all(num is not None and request.accepts(raw, medium.render(
                        medium.Form(output_tag, (pair[order[0]], pair[order[1]]))))
                        for raw, pair in zip(rows, values, strict=True)
                        for num in (pair[0],)):
                    continue
                code = _Code()
                _dispatch_tag(code, request.tag)
                emit = code.emit
                c3c._path(code, R[4], left_scale)
                c3c._path(code, R[5], right_scale)
                code.mark("align")
                emit(Op.EQ, R[4], NULL, "right-wide")
                emit(Op.EQ, R[5], NULL, "left-wide")
                emit(Op.FOLLOW, R[4], R[4], c1.NEXT)
                emit(Op.FOLLOW, R[5], R[5], c1.NEXT)
                emit(Op.JUMP, "align")

                for side, other, narrower, wider, selected in (
                        ("right", R[5], left_value, right_value, right_scale),
                        ("left", R[4], right_value, left_value, left_scale)):
                    code.mark(f"{side}-wide")
                    emit(Op.COPY, R[2], other)
                    c3c._path(code, R[1], narrower)
                    emit(Op.CALL, R[15], "extend")
                    c3c._path(code, R[14], selected)
                    if side == "right":
                        emit(Op.COPY, R[1], R[4])
                        c3c._path(code, R[2], wider)
                    else:
                        emit(Op.COPY, R[2], R[4])
                        c3c._path(code, R[1], wider)
                    emit(Op.JUMP, "arithmetic")

                code.mark("arithmetic")
                emit(Op.CALL, R[15], operation)
                c3c._copy_word(code, R[14], R[4], R[5], R[6], "scale")
                emit(Op.ALLOC, R[7], Lit(output_tag))
                for slot, index in zip(c1.FIELD_SLOTS, order, strict=True):
                    emit(Op.LINK, R[7], slot, (R[3], R[4])[index])
                emit(Op.STOP, R[7])

                code.mark("extend")
                c3c._copy_word(code, R[1], R[4], R[5], R[6], "numeral")
                emit(Op.READ, R[6], R[4])
                emit(Op.EQ, R[6], Lit(blank), "extended")
                code.mark("extend/loop")
                emit(Op.EQ, R[2], NULL, "extended")
                emit(Op.ALLOC, R[6], Lit(blank))
                emit(Op.LINK, R[5], c1.NEXT, R[6])
                emit(Op.COPY, R[5], R[6])
                emit(Op.FOLLOW, R[2], R[2], c1.NEXT)
                emit(Op.JUMP, "extend/loop")
                code.mark("extended")
                emit(Op.RETURN, R[15])
                _compiled_arithmetic(code, {operation}, kernel)
                route = CompiledRoute(code.binary())
                if check_route(route.image, rows, request.accepts):
                    return (route,)
    return ()


def _compile_iterated_list(tag, kernel, seed, driver, count, operation, reverse):
    """Build a list by appending the freshly computed word at each countdown step."""
    medium = c3c.grade4_c1
    first, second = c1.FIELD_SLOTS
    code = _Code()
    emit = code.emit
    _dispatch_tag(code, tag)
    frame, tail = R[13:15]
    remaining = R[6]
    cell, current = R[4], R[3]
    empty = Lit(kernel.arithmetic.mul.empty)
    c3c._path(code, R[1], count)
    emit(Op.READ, remaining, R[1])
    emit(Op.FOLLOW, R[1], R[1], c1.NEXT)
    emit(Op.NE, R[1], NULL, "fail")
    emit(Op.COPY, tail, R[1])
    emit(Op.EQ, remaining, empty, "done")
    emit(Op.ALLOC, frame, remaining)
    c3c._path(code, R[1], seed)
    c3c._copy_word(code, R[1], current, R[5], R[6], "copy/seed")

    code.mark("append")
    emit(Op.ALLOC, cell, Lit(medium.CONS))
    emit(Op.LINK, cell, first, current)
    emit(Op.EQ, tail, NULL, "first")
    emit(Op.LINK, tail, second, cell)
    emit(Op.JUMP, "advance")
    code.mark("first")
    emit(Op.LINK, frame, first, cell)
    code.mark("advance")
    emit(Op.COPY, tail, cell)
    emit(Op.READ, remaining, frame)
    code.probe({(symbol,): (predecessor, 0)
                for symbol, predecessor in kernel.arithmetic.mul.suffix.items()},
               remaining, None, remaining, R[5])
    emit(Op.EQ, remaining, empty, "done")
    emit(Op.RELABEL, frame, remaining)
    accumulator, operand = (R[2], R[1]) if reverse else (R[1], R[2])
    emit(Op.COPY, accumulator, current)
    c3c._path(code, operand, driver)
    emit(Op.CALL, R[15], operation)
    emit(Op.JUMP, "append")
    code.mark("done")
    emit(Op.ALLOC, current, Lit(medium.NIL))
    emit(Op.EQ, tail, NULL, "stop")
    emit(Op.LINK, tail, second, current)
    emit(Op.FOLLOW, current, frame, first)
    code.mark("stop")
    emit(Op.STOP, current)
    image, offset = _compiled_arithmetic(code, {operation}, kernel)
    return CompiledRoute(code.binary(), implementation=image, source_offset=offset)


def _iterated_list_routes(request, rows, kernel, check):
    """Fit one public count and a word recurrence against an ordered-list relation."""
    medium = c3c.grade4_c1
    notation = kernel.notation
    columns = _word_columns(rows, notation)

    def propose(index, seed, driver, count, operation, reverse):
        values = []
        for step in range(count):
            values.append(seed)
            if step + 1 == count:
                break
            operands = (driver, seed) if reverse else (seed, driver)
            seed = _operation_value(operation, *operands)
            if seed is None:
                return False
        result = medium.Form(medium.NIL, ())
        for value in reversed(values):
            result = medium.Form(medium.CONS, (value, result))
        return request.accepts(rows[index], medium.render(result))

    for count, counts in columns.items():
        if max(counts) >= len(notation.alphabet) or max(counts) < 2:
            continue
        sources = {column: values for column, values in columns.items() if column != count}
        for seed, driver, (operation, reverse) in product(
                sources, sources, (("Add", False), ("Sub", False), ("Sub", True), ("Mul", False))):
            if all(propose(i, *inputs, operation, reverse) for i, inputs in enumerate(
                    zip(sources[seed], sources[driver], counts, strict=True))):
                route = _compile_iterated_list(request.tag, kernel, seed[1], driver[1],
                                               count[1], operation, reverse)
                if check(route):
                    return (route,)
    return ()


def _trailing_block_routes(request, rows, notation):
    """Fit the largest homogeneous radix suffix and its remaining numeral."""
    medium = c3c.grade4_c1
    prompts = tuple(c1.read_prompt(raw, 1) for raw in rows)
    if any(prompt is None for prompt in prompts):
        return ()
    blank, one, *_ = notation.digits
    radix = len(notation.digits)
    data = []
    for prompt in prompts:
        word, = prompt.words
        if notation.value(word) is None:
            return ()
        places = next((index for index, symbol in enumerate(reversed(word)) if symbol != blank), None)
        if places is None:
            return ()
        prefix = word[:-places] if places else word
        data.append((notation.value(prefix), radix ** places))
    record_tags = tuple(tag for tag, arity in medium._ARITIES.items() if arity == 2)
    for label, order in product(record_tags, permutations(range(2))):
        if not all(request.accepts(raw, medium.render(medium.Form(label, (row[order[0]], row[order[1]]))))
                   for raw, row in zip(rows, data, strict=True)):
            continue
        code = _Code()
        _dispatch_tag(code, request.tag)
        emit = code.emit
        emit(Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[0])
        c3c._reverse_input(code, "numeral", R[1], R[3])
        emit(Op.ALLOC, R[13], Lit(one))
        emit(Op.COPY, R[7], R[13])
        code.mark("suffix")
        emit(Op.EQ, R[3], NULL, "fail")
        emit(Op.READ, R[6], R[3])
        emit(Op.NE, R[6], Lit(blank), "split")
        emit(Op.ALLOC, R[6], Lit(blank))
        emit(Op.LINK, R[7], c1.NEXT, R[6])
        emit(Op.COPY, R[7], R[6])
        emit(Op.FOLLOW, R[3], R[3], c1.NEXT)
        emit(Op.JUMP, "suffix")
        code.mark("split")
        c3c._reverse_output(code, "prefix")
        emit(Op.ALLOC, R[7], Lit(label))
        for slot, index in zip(c1.FIELD_SLOTS, order, strict=True):
            emit(Op.LINK, R[7], slot, (R[3], R[13])[index])
        emit(Op.STOP, R[7])
        code.mark("fail")
        emit(Op.FAIL)
        route = CompiledRoute(code.binary())
        if check_route(route.image, rows, request.accepts):
            return (route,)
    return ()


def discover_extra_routes(request, kernel, *, native_routes=(), answer_shape=None,
                          constants_width=4, limits=c2.Limits(ticks=10000)):
    """Fit printed adaptations, bounded place rules, and typed arithmetic columns."""
    rows = tuple(dict.fromkeys((*request.prompts, *request.synthesis)))
    notation = kernel.notation
    candidates = []

    def check(route):
        return check_route(route.image, rows, request.accepts, limits=limits)

    for native in dict.fromkeys(native_routes):
        if check(native):
            candidates.append(native)
        if any(c1.read_prompt(raw, 2) is None for raw in rows):
            continue
        source = native.implementation or native.image
        for tag, order in product(public_entries(source), permutations(range(2))):
            if tag == request.tag and order == (0, 1):
                continue
            try:
                route = adapt_controller(source, tag, request.tag, order)
            except ValueError:
                continue
            if check(route):
                candidates.append(route)

    if all(c1.read_prompt(raw, 1) is not None for raw in rows):
        candidates.extend(route for route in _place_routes(request, rows, kernel.arithmetic,
                                                            notation, constants_width) if check(route))
        if not candidates:
            for operation, image, source in (("Mul", kernel.product.prepared, None),
                                            ("ExactDiv", kernel.c123[4], c3e.TAGS["ExactDiv"])):
                def evaluate(left, right):
                    left, right = notation.value(left), notation.value(right)
                    if left is None or right is None:
                        return None
                    result = _operation_value(operation, left, right)
                    return None if result is None else notation.word(result)

                for binding in find_constants(rows, request.accepts, evaluate, notation=notation,
                                              width=constants_width):
                    route = constant_image(image, request.tag, binding, source_tag=source)
                    if check(route):
                        candidates.append(route)

    if not candidates:
        candidates.extend(route for route in (*_positional_digit_routes(request, rows, notation),
                                               *_radix_expansion_routes(request, rows, notation),
                                               *_fixed_point_order_routes(request, rows, notation),
                                               *_fixed_point_pack_routes(request, rows, notation),
                                               *_fixed_point_unpack_routes(request, rows, notation))
                          if check(route))
    if not candidates:
        candidates.extend(_join_routes(request, rows, kernel, check))
    if not candidates:
        candidates.extend(_tree_routes(request, rows, kernel, check))
    if not candidates:
        candidates.extend(_estimate_routes(request, rows, kernel, constants_width, check))
    if not candidates:
        candidates.extend(route for route in _aligned_radix_record_routes(request, rows, kernel)
                          if check(route))
    if not candidates and answer_shape == "list":
        candidates.extend(_iterated_list_routes(request, rows, kernel, check))
    if not candidates and isinstance(answer_shape, tuple) and answer_shape[1] == 2:
        candidates.extend(route for route in _trailing_block_routes(request, rows, notation)
                          if check(route))
    if not candidates:
        candidates.extend(_scale_record_routes(request, rows, kernel, answer_shape, check))
    if not candidates:
        candidates.extend(_nested_record_routes(request, rows, kernel, answer_shape, check))
    if not candidates:
        candidates.extend(_fit_columns(request, rows, kernel, answer_shape=answer_shape,
                                       width=constants_width, check=check))
    return tuple(dict.fromkeys(candidates))


def _module_name(image):
    binary = image if isinstance(image, BinaryImage) else BinaryImage(image.code, image.tables)
    return sha256(binary.canonical_bytes).hexdigest()


@dataclass(frozen=True, slots=True)
class LinkedRoute:
    route: CompiledRoute
    sites: tuple[CodeRef, ...]
    source_module: str

    @property
    def entry(self):
        return self.sites[0]

    @property
    def factor_sites(self):
        return tuple((self.sites[entry], self.sites[start]) for entry, start in self.route.factors)


def _module_route(route):
    """Recover the private wrapper and the physical shared implementation."""
    image = route.image
    private = _module_name(image)
    source = route.implementation
    if source is None:
        module = Module.from_image(private, image)
        return (module,), LinkedRoute(route, tuple(CodeRef(private, pc)
                                                  for pc in range(len(image.code))), private)

    source_name = _module_name(source)
    start = route.source_offset
    stop = start + len(source.code)
    if not 0 < start < stop <= len(image.code):
        raise ValueError("invalid compiled implementation span")
    aliases = []
    for old, embedded in zip(source.code, image.code[start:stop], strict=True):
        if old.op == Op.PROBE and embedded.op == Op.PROBE:
            if source.tables[old.args[0]] != image.tables[embedded.args[0]]:
                raise ValueError("embedded source has a different probe table")
            aliases.append((old.args[0], embedded.args[0]))
    tables = dict(aliases)
    for old, embedded in zip(source.code, image.code[start:stop], strict=True):
        if _relocate(old, start, tables) != embedded:
            raise ValueError("embedded source has a different executable binding")

    sites = tuple(
        CodeRef(private, pc) if pc < start else
        CodeRef(source_name, pc - start) if pc < stop else
        CodeRef(private, pc - (stop - start))
        for pc in range(len(image.code))
    )
    code = []
    retained_tables = {}
    for pc, ins in enumerate(image.code):
        if start <= pc < stop:
            continue
        op, args = ins.op, ins.args
        if op in _TARGET:
            target = sites[args[-1]]
            args = (*args[:-1], target.pc if target.module == private else target)
        elif op == Op.PROBE:
            table = image.tables[args[0]]
            args = (retained_tables.setdefault(table, len(retained_tables)), *args[1:])
        code.append(c2.ins(op, *args))
    modules = (Module(private, tuple(code), tuple(retained_tables)),
               Module.from_image(source_name, source))
    return modules, LinkedRoute(route, sites, source_name)


@dataclass(frozen=True, slots=True)
class Installation:
    linked: LinkedImage
    routes: Mapping[int, LinkedRoute]
    extractions: Mapping[c1.Incidence, HeadExtraction]


def _policy(routes, prompts, parameters, limits):
    modules = []
    linked_routes = {}
    for tag, route in routes.items():
        needed, linked_route = _module_route(route)
        modules.extend(needed)
        linked_routes[tag] = linked_route
    router = dispatch_module("$dispatch", ((tag, route.entry) for tag, route in linked_routes.items()))
    linked = link((*modules, router), entry=CodeRef(router.name),
                  local_limit=min(parameters.ell, limits.bits),
                  storage_limit=parameters.storage_limit, router=(router.name,),
                  entries=(route.entry for route in linked_routes.values()))
    extractions = {}
    for raw in prompts:
        tag = raw.labels[raw.entries[0]]
        built = linked_routes[tag]
        extracted = built.route.extraction(raw)
        local = built.route.entry_for(raw)
        relocated = infer_head(linked.image, raw, entry=linked.addresses[built.sites[local]])
        if relocated.head != extracted.head or relocated.binding(raw) != extracted.binding(raw):
            raise ValueError("relocation changes normalized head or public bindings")
        extractions[raw] = relocated
    return Installation(linked, MappingProxyType(linked_routes), MappingProxyType(extractions))


def build_catalogue(requests, schedules=None, *, parameters=None, population=None,
                    limits=c2.Limits(ticks=10000), kernel=None, probe_fuel=None):
    """Build one complete paid dispatch block with checked schedules.

    A supplied schedule maps each distinct visible tag to one CompiledRoute.
    Otherwise, the frozen bounded discovery alternatives are composed into
    complete schedules before optimization. The C123 checker recognizes the
    supported compiler lowerings by their exact relocated instructions and
    checks invocation boundaries on each C2 trace.
    """
    from collections import defaultdict
    from fractions import Fraction

    from .practice import capture, checked_installation_factors, freeze, raw_key
    from .solver import Block, Catalogue, Parameters, Population, Question, Schedule, Stratum

    requests = tuple(requests)
    if not requests:
        raise ValueError("building a catalogue requires a nonempty request population")
    parameters = Parameters() if parameters is None else parameters
    checks, synthesis_checks = defaultdict(list), defaultdict(list)
    clocks = {}
    by_tag = defaultdict(list)
    questions = []
    for request in requests:
        by_tag[request.tag].append(request)
        own = tuple(dict.fromkeys(map(raw_key, request.prompts)))
        questions.append(Question(1, (Stratum(1, tuple((raw, Fraction(1, len(own)))
                                                    for raw in own)),)))
        for raw in own:
            checks[raw].append(request.accepts)
            limit = request.clock if request.clock is not None else limits.ticks
            clocks[raw] = min(clocks.get(raw, limits.ticks), limit)
        for raw in request.synthesis:
            synthesis_checks[raw_key(raw)].append(request.accepts)

    def accepts(raw, answer):
        tests = (*checks.get(raw, ()), *synthesis_checks.get(raw, ()))
        return bool(tests) and all(check(raw, answer) for check in tests)

    tags = tuple(by_tag)
    if kernel is None:
        kernel = discover_kernel(extended=schedules is None)
    if schedules is None:
        alternatives = []
        for tag, group in by_tag.items():
            prompts = tuple(raw for raw in checks if raw.labels[raw.entries[0]] == tag)
            synthesis = tuple(raw for raw in synthesis_checks if raw.labels[raw.entries[0]] == tag)
            answers = tuple(dict.fromkeys(answer for request in group for answer in request.answers))
            request = Request(prompts, accepts, synthesis, answers)
            alternatives.append(discover_routes(request, kernel=kernel))
        schedules = (dict(zip(tags, choices)) for choices in product(*alternatives))

    records = []
    options = []
    installations = {}
    for index, schedule in enumerate(schedules):
        if schedule.keys() != by_tag.keys():
            raise ValueError("a complete schedule needs exactly one route for every public tag")
        routes = {tag: schedule[tag] for tag in tags}
        try:
            installation = _policy(routes, checks, parameters, limits)
            machine = installation.linked.machine(limits)
        except ValueError:
            continue
        factors = checked_installation_factors(kernel, installation)
        rows = []
        for raw in checks:
            extraction = installation.extractions[raw]
            built = installation.routes[raw.labels[raw.entries[0]]]
            try:
                record = capture(machine, raw, head=extraction.head, binding=extraction.binding(raw),
                                 accepts=accepts, sites=installation.linked.sites, factors=factors,
                                 clock=clocks[raw])
            except ValueError:
                break
            route_entry = built.sites[built.route.entry_for(raw)]
            if not any(installation.linked.sites[event.pc] == route_entry for event in record.replay.trace):
                break
            rows.append(record)
        else:
            indices = tuple(range(len(records), len(records) + len(rows)))
            records.extend(rows)
            image = installation.linked
            options.append(Schedule(index, indices, image.atoms, tuple(image.entry_atoms.values())))
            installations[index] = installation.linked

    def verify_link(selected):
        selected, = selected
        installation = installations[selected.key]
        installation.verify_relocation()
        return installation

    practice = freeze(records, probe_fuel=probe_fuel)
    block = Block("public-dispatch", tuple(options), frozenset(checks))
    population = Population(tuple(questions)) if population is None else population
    return Catalogue(practice, (block,), parameters, population, verify_link)
