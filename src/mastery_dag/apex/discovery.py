"""Finite controller discovery and canonical extraction from C2 control graphs."""

from collections import deque
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from functools import cache
from hashlib import sha256
from itertools import permutations, product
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


def _append_blanks(code, start, count, blank, name):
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
    code.emit(Op.STOP, start)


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
