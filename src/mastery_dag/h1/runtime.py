"""Deterministic H1 execution. Python objects carry the paper records."""

from collections import Counter, OrderedDict
from collections.abc import Mapping
from dataclasses import dataclass, field
from math import isfinite
from numbers import Real

from .canonical import _order
from .codec import _check_length, _image
from .syntax import (
    BOOL, LABEL, LIBRARY_BITS, REF, Box, GuardKind, Library, Op, PublicSignature,
    _guard_operands, constructors, enum_size, ordinal, require, validate,
)


@dataclass(frozen=True, slots=True)
class Profile:
    A: int = 8
    P: int = 262144
    T: int = 2**31
    L: int = LIBRARY_BITS

    def __post_init__(self):
        require(all(ordinal(cap, None) for cap in (self.A, self.P, self.T, self.L)),
                "invalid profile cap")


@dataclass(frozen=True, slots=True)
class RawRecord:
    label: int
    links: tuple[int | None, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "links", tuple(self.links))


@dataclass(frozen=True, slots=True, eq=False)
class Term:
    """A ground tree input, written using global constructor ordinals."""

    tag: int
    fields: tuple = ()

    def __post_init__(self):
        object.__setattr__(self, "fields", tuple(self.fields))


@dataclass(frozen=True, slots=True)
class Prompt:
    """Raw occurrences and ordered entry values. None denotes an absent Ref."""

    signature: PublicSignature
    records: tuple[RawRecord, ...]
    entries: tuple

    def __post_init__(self):
        object.__setattr__(self, "records", tuple(self.records))
        object.__setattr__(self, "entries", tuple(self.entries))


@dataclass(frozen=True, slots=True)
class Event:
    owner: int
    site: tuple[int, int, int]
    mask: int
    kind: str
    matched: bool | None = None

    @property
    def event_class(self):
        return self.site, self.mask, self.kind


@dataclass(frozen=True, slots=True)
class Invocation:
    definition: int
    mask: int
    parent: int | None


@dataclass(frozen=True, slots=True)
class RunResult:
    """Metered outcome and optional trace. Output is a preorder typed spelling."""

    status: str
    output: tuple[int | None, ...] | None
    ticks: int
    peak_paper: int
    live_paper: int
    peak_attention: int
    events: tuple[Event, ...]
    invocations: tuple[Invocation, ...]
    traced: bool
    exhausted: str | None = None


class _Exhausted(Exception):
    pass


class _Paper:
    """Each address links either the next block of its record or a vacancy."""

    def __init__(self, cap):
        self.cap = cap
        self.links = {}
        self.free = None
        self.fresh = 0
        self.live = self.peak = 0

    def check(self, payload):
        if self.live + 4 * ((payload + 2) // 3) > self.cap:
            raise _Exhausted("P")

    def allocate(self, payload):
        self.check(payload)
        head = None
        for _ in range((payload + 2) // 3):
            if self.free is None:
                address = self.fresh
                self.fresh += 1
            else:
                address = self.free
                self.free = self.links[address]
            self.links[address] = head
            head = address
            self.live += 4
        self.peak = max(self.peak, self.live)
        return head

    def release(self, head):
        while head is not None:
            successor = self.links[head]
            self.links[head] = self.free
            self.free = head
            head = successor
            self.live -= 4


_BOTTOM, _TOP = object(), object()


@dataclass(slots=True, eq=False)
class _Node:
    address: int
    tag: int
    fields: tuple
    count: int = 1


@dataclass(slots=True, eq=False)
class _Cell:
    address: int
    value: object = _BOTTOM
    incidences: OrderedDict = field(default_factory=OrderedDict)
    pins: int = 0


@dataclass(slots=True, eq=False)
class _Box:
    address: int
    op: Op
    auxiliary: int
    ports: tuple[_Cell, ...]
    port_paper: tuple[int, ...]
    first: tuple[int, ...]
    owner: int
    site: tuple[int, int, int]
    queued: bool = False


@dataclass(slots=True)
class _Frame:
    address: int
    cells: OrderedDict = field(default_factory=OrderedDict)
    boxes: OrderedDict = field(default_factory=OrderedDict)
    queue: OrderedDict = field(default_factory=OrderedDict)
    clash: bool = False


@dataclass(slots=True)
class _Suspension:
    address: int
    frame: _Frame
    box: _Box
    arm: int = 0
    unresolved: bool = False


def _validate_prompt(library, prompt, tags):
    """Validate raw records before entry, including shared host term objects."""
    signature = prompt.signature
    require(len(prompt.entries) == len(signature.entries), "wrong entry count")
    for record in prompt.records:
        require(ordinal(record.label, None) and record.label in signature.labels,
                "invalid raw label code")
        require(len(record.links) <= len(signature.slots) and
                all(link is None or ordinal(link, len(prompt.records)) for link in record.links),
                "invalid raw link address")
    work = [(value, sort, False) for sort, value in zip(signature.entries, prompt.entries)]
    active = set()
    validated = set()
    while work:
        value, sort, leaving = work.pop()
        if leaving:
            active.remove(id(value))
            validated.add((id(value), sort))
        elif sort == REF:
            require(value is None or ordinal(value, len(prompt.records)), "invalid entry reference")
        elif sort == LABEL:
            require(ordinal(value, None) and value in signature.labels, "invalid entry label")
        elif size := enum_size(library, sort):
            require(ordinal(value, size), "invalid entry atom")
        else:
            if (id(value), sort) in validated:
                continue
            require(isinstance(value, Term) and ordinal(value.tag, len(tags))
                    and id(value) not in active, "invalid entry tree record")
            root, fields = tags[value.tag]
            require(root == sort and len(fields) == len(value.fields), "wrong entry tree type")
            active.add(id(value))
            work.append((value, sort, True))
            work.extend((child, child_sort, False)
                        for child, child_sort in zip(value.fields, fields))


class _Machine:
    def __init__(self, library, prompt, profile, trace):
        self.library, self.prompt, self.profile = library, prompt, profile
        self.paper = _Paper(profile.P)
        self.ticks = self.peak_attention = 0
        self.suspensions = []
        self.heap = {}
        self.output = []
        self.output_head = self.output_tail = None
        self.events = []
        self.invocations = []
        self.numbers = _order(library, library.entry)["def"] if trace else None

    def tick(self, cost):
        if self.ticks + cost > self.profile.T:
            raise _Exhausted("T")
        self.ticks += cost

    def attention(self, depth):
        # A fixed six-register worker and one item per suspended scope.
        used = 6 + depth
        if used > self.profile.A:
            raise _Exhausted("A")
        self.peak_attention = max(self.peak_attention, used)

    @staticmethod
    def mask(ports):
        return sum(1 << i for i, cell in enumerate(ports) if cell.value is not _BOTTOM)

    def invocation(self, definition, ports, parent):
        if self.numbers is None:
            return -1
        index = len(self.invocations)
        self.invocations.append(Invocation(self.numbers[definition], self.mask(ports), parent))
        return index

    def event(self, box, kind, *, matched=None):
        if self.numbers is not None:
            self.events.append(Event(box.owner, box.site, self.mask(box.ports), kind, matched))

    def frame(self):
        # Cell and box lists, FIFO endpoints and clash bit.
        return _Frame(self.paper.allocate(7))

    def cell(self, frame, *, pinned=False):
        self.paper.check(6)
        self.tick(16)
        cell = _Cell(self.paper.allocate(6), pins=int(pinned))
        frame.cells[cell] = None
        return cell

    def node(self, tag, fields):
        self.paper.check(2 + len(fields))
        self.tick(12 + 4 * len(fields))
        node = _Node(self.paper.allocate(2 + len(fields)), tag, tuple(fields))
        self.heap[node.address] = node
        for value in fields:
            self.acquire(value)
        return node

    @staticmethod
    def acquire(value):
        if isinstance(value, _Node):
            value.count += 1

    def release(self, value):
        def decrement(node):
            node.count -= 1
            if node.count == 0:
                # (node, cursor) in one block.
                stack.append((self.paper.allocate(2), node, 0))

        if not isinstance(value, _Node):
            return
        stack = []
        decrement(value)
        while stack:
            address, node, index = stack[-1]
            if index == len(node.fields):
                self.tick(12 + 4 * len(node.fields))
                del self.heap[node.address]
                self.paper.release(node.address)
                self.paper.release(address)
                stack.pop()
            else:
                self.tick(24)
                child = node.fields[index]
                stack[-1] = address, node, index + 1
                if isinstance(child, _Node):
                    decrement(child)

    def bind(self, cell, value):
        self.acquire(value)
        old = cell.value
        cell.value = value
        self.release(old)

    def reclaim(self, frame, cell):
        if cell.pins == 0 and not cell.incidences:
            self.tick(16)
            del frame.cells[cell]
            self.paper.release(cell.address)
            self.release(cell.value)

    def enqueue(self, frame, box):
        frame.queue[box] = None
        box.queued = True

    def install(self, frame, syntax, ports, owner, site):
        arity = len(ports)
        self.paper.check(9 + 6 * arity)
        self.tick(20 + 16 * arity)
        address = self.paper.allocate(9)
        port_paper = tuple(self.paper.allocate(6) for _ in ports)
        first = []
        for i, port in enumerate(ports):
            position = i
            for j in range(i):
                self.tick(2)
                if ports[j] is port and position == i:
                    position = j
            first.append(position)
        box = _Box(address, syntax.op, syntax.auxiliary, tuple(ports), port_paper,
                   tuple(first), owner, site)
        frame.boxes[box] = None
        for i, cell in enumerate(ports):
            if first[i] == i:
                cell.incidences[box] = None
        self.enqueue(frame, box)

    def retire(self, frame, box):
        self.tick(16 + 12 * len(box.ports))
        if box.queued:
            del frame.queue[box]
            box.queued = False
        del frame.boxes[box]
        for i, cell in enumerate(box.ports):
            if box.first[i] == i:
                del cell.incidences[box]
            self.paper.release(box.port_paper[i])
        self.paper.release(box.address)
        for i, cell in enumerate(box.ports):
            if box.first[i] == i:
                self.reclaim(frame, cell)

    def hold(self, box):
        # Dispatch continuation, next port, and refinements awaiting wake.
        scratch = self.paper.allocate(3)
        for index, cell in enumerate(box.ports):
            if box.first[index] == index:
                cell.pins += 1
        return scratch

    def unhold(self, frame, box, scratch):
        self.paper.release(scratch)
        for index, cell in enumerate(box.ports):
            if box.first[index] == index:
                cell.pins -= 1
                self.reclaim(frame, cell)

    def dispose(self, frame):
        while frame.boxes:
            self.retire(frame, next(iter(frame.boxes)))
        while frame.cells:
            cell = next(iter(frame.cells))
            cell.pins = 0
            self.reclaim(frame, cell)
        self.paper.release(frame.address)

    def equal(self, left, right):
        if not isinstance(left, _Node):
            return left == right
        stack = []
        while True:
            self.tick(24)
            if isinstance(left, _Node):
                if left.tag != right.tag:
                    break
                if left.fields:
                    stack.append((self.paper.allocate(3), left, right, 0))
            elif left != right:
                break
            while stack and stack[-1][3] == len(stack[-1][1].fields):
                self.paper.release(stack.pop()[0])
            if not stack:
                return True
            address, lnode, rnode, index = stack[-1]
            stack[-1] = address, lnode, rnode, index + 1
            left, right = lnode.fields[index], rnode.fields[index]
        while stack:
            self.paper.release(stack.pop()[0])
        return False

    def merge(self, frame, cell, value):
        if cell.value is _BOTTOM:
            self.bind(cell, value)
            return True
        if not self.equal(cell.value, value):
            self.bind(cell, _TOP)
            frame.clash = True
        return False

    def commit(self, frame, box, changed, retire):
        if frame.clash:
            return
        for index, cell in enumerate(box.ports):
            if changed & (1 << index):
                for neighbor in cell.incidences:
                    if retire and neighbor is box:
                        continue
                    self.tick(12)
                    if not neighbor.queued:
                        self.enqueue(frame, neighbor)
        if retire:
            self.retire(frame, box)

    def call(self, frame, box):
        definition = self.library.definitions[box.auxiliary]
        operands = _guard_operands(definition)
        if any(box.ports[w].value is _BOTTOM for w in operands):
            return
        for arm, clause in enumerate(definition.clauses):
            self.tick(8)
            guard = clause.guard
            kind = guard.kind
            if kind in (GuardKind.TRUE, GuardKind.ELSE):
                break
            left = box.ports[operands[0]].value
            if kind == GuardKind.TAG:
                selected = left.tag == guard.auxiliary
            elif kind == GuardKind.ATOM:
                selected = left == guard.auxiliary
            else:
                right = box.ports[operands[1]].value
                selected = (left == right) == (kind == GuardKind.SAME)
            if selected:
                break

        owner = (box.owner if box.site == (-1, -1, -1) else
                 self.invocation(box.auxiliary, box.ports, box.owner))
        canonical = self.numbers[box.auxiliary] if self.numbers is not None else -1
        locals_ = {}
        substitution = []
        formals = len(box.ports)
        # The firing call keeps all formal cells linked until installation ends.
        for index, syntax in enumerate(clause.boxes):
            ports = []
            for wire in syntax.wires:
                if wire < formals:
                    cell = box.ports[wire]
                else:
                    if wire not in locals_:
                        if len(locals_) % 3 == 0:
                            substitution.append(self.paper.allocate(3))
                        locals_[wire] = self.cell(frame)
                    cell = locals_[wire]
                ports.append(cell)
            self.install(frame, syntax, ports, owner, (canonical, arm, index))
        for address in substitution:
            self.paper.release(address)
        self.retire(frame, box)

    def table(self, frame, box):
        support = None
        disagreement = 0
        scratch = None
        arity = len(box.ports)
        for row in self.library.tables[box.auxiliary].rows:
            self.tick(4 + 16 * arity)
            matches = True
            for i, cell in enumerate(box.ports):
                matches &= ((cell.value is _BOTTOM or cell.value == row[i])
                            & (row[i] == row[box.first[i]]))
            self.event(box, "row", matched=matches)
            if matches:
                if support is None:
                    scratch = self.paper.allocate(arity + 1)
                    support = row
                else:
                    for i, value in enumerate(row):
                        disagreement |= (value != support[i]) << i
        changed = 0
        if support is None:
            frame.clash = True
        else:
            for i, cell in enumerate(box.ports):
                if not disagreement & (1 << i):
                    if self.merge(frame, cell, support[i]):
                        changed |= 1 << i
                    if frame.clash:
                        break
            self.paper.release(scratch)
        self.commit(frame, box, changed, not frame.clash and
                    self.mask(box.ports) == (1 << arity) - 1)

    def push(self, suspension):
        box = suspension.box
        self.attention(len(self.suspensions))
        self.tick(32 + 8 * len(box.ports))
        child = self.frame()
        for index, parent_cell in enumerate(box.ports):
            cell = self.cell(child)
            self.bind(cell, parent_cell.value if index + 1 < len(box.ports) else suspension.arm)
        # Synthetic calls distinguish their site from the split dequeue.
        site = box.site[0], box.site[1], 16 + box.site[2]
        self.install(child, Box(Op.CALL, (), box.auxiliary), tuple(child.cells), box.owner, site)
        return child

    def split_return(self, child):
        suspension = self.suspensions[-1]
        frame, box = suspension.frame, suspension.box
        success = not child.clash and not child.boxes
        unresolved = not child.clash and bool(child.boxes)
        self.dispose(child)
        self.tick(32 + 8 * len(box.ports))
        suspension.unresolved |= unresolved
        suspension.arm += 1
        arm_sort = self.library.definitions[box.auxiliary].sorts[-1]
        if not success and suspension.arm < enum_size(self.library, arm_sort):
            return self.push(suspension)
        self.suspensions.pop()
        self.paper.release(suspension.address)
        if success or not suspension.unresolved:
            scratch = self.hold(box)
            changed = self.merge(frame, box.ports[-1], int(success))
            self.commit(frame, box, int(changed) << (len(box.ports) - 1), not frame.clash)
            self.unhold(frame, box, scratch)
        return frame

    def elementary(self, frame, box):
        ports = box.ports
        op, aux = box.op, box.auxiliary
        source = ports[0].value
        temporary = None
        if op == Op.LITERAL:
            proposals = ((0, aux),)
        elif op == Op.EQUAL:
            right = ports[1].value
            if source is not _BOTTOM:
                proposals = ((1, source),)
            elif right is not _BOTTOM:
                proposals = ((0, right),)
            else:
                return
        elif op == Op.CONSTRUCTOR:
            if source is not _BOTTOM:
                if source.tag != aux:
                    frame.clash = True
                    return
                proposals = enumerate(source.fields, 1)
            elif all(cell.value is not _BOTTOM for cell in ports[1:]):
                temporary = self.node(aux, [cell.value for cell in ports[1:]])
                proposals = ((0, temporary),)
            else:
                return
        elif source is _BOTTOM or (op == Op.IDENTITY and ports[1].value is _BOTTOM):
            return
        else:
            self.tick(4)
            if op == Op.IDENTITY:
                proposals = ((2, int(source == ports[1].value)),)
            elif op == Op.LABEL:
                label = (self.prompt.signature.absence_label if source is None
                         else self.prompt.records[source].label)
                proposals = ((1, label),)
            else:
                links = () if source is None else self.prompt.records[source].links
                proposals = ((1, links[aux] if aux < len(links) else None),)
        changed = 0
        for index, value in proposals:
            if self.merge(frame, ports[index], value):
                changed |= 1 << index
            if frame.clash:
                break
        self.release(temporary)
        self.commit(frame, box, changed, not frame.clash)

    def dispatch(self, frame):
        box = next(iter(frame.queue))
        self.tick(16 + 8 * len(box.ports))
        del frame.queue[box]
        box.queued = False
        self.event(box, "dequeue")
        scratch = self.hold(box)
        if box.op == Op.CALL:
            self.call(frame, box)
        elif box.op == Op.TABLE:
            self.table(frame, box)
        elif box.op == Op.SPLIT:
            if all(cell.value is not _BOTTOM for cell in box.ports[:-1]):
                self.unhold(frame, box, scratch)
                # Owner frame and box, enum cursor, unresolved bit, stack link.
                self.attention(len(self.suspensions) + 1)
                suspension = _Suspension(self.paper.allocate(5), frame, box)
                self.suspensions.append(suspension)
                return self.push(suspension)
        else:
            self.elementary(frame, box)
        self.unhold(frame, box, scratch)
        return frame

    def input_value(self, value):
        if not isinstance(value, Term):
            return value
        # The cursor and partial ground fields survive child construction.
        stack = [(self.paper.allocate(2 + len(value.fields)), value, [])]
        while stack:
            address, term, fields = stack[-1]
            if len(fields) < len(term.fields):
                child = term.fields[len(fields)]
                if isinstance(child, Term):
                    stack.append((self.paper.allocate(2 + len(child.fields)), child, []))
                else:
                    fields.append(child)
                continue
            node = self.node(term.tag, fields)
            for child in fields:
                self.release(child)
            self.paper.release(address)
            stack.pop()
            if stack:
                stack[-1][2].append(node)
        return node

    def emit(self, value):
        stack = []
        while True:
            self.tick(24)
            if len(self.output) % 3 == 0:
                address = self.paper.allocate(3)
                if self.output_tail is None:
                    self.output_head = address
                else:
                    self.paper.links[self.output_tail] = address
                self.output_tail = address
            if isinstance(value, _Node):
                self.output.append(value.tag)
                if value.fields:
                    stack.append((self.paper.allocate(2), value, 0))
            else:
                self.output.append(value)
            while stack and stack[-1][2] == len(stack[-1][1].fields):
                self.paper.release(stack.pop()[0])
            if not stack:
                return tuple(self.output)
            address, node, index = stack[-1]
            stack[-1] = address, node, index + 1
            value = node.fields[index]

    def execute(self):
        self.attention(0)
        # Allocator, frame/suspension handles, clock, phase and output chain.
        self.paper.allocate(9)
        self.paper.allocate(len(self.prompt.entries))
        for _ in self.prompt.records:
            self.paper.allocate(1 + len(self.prompt.signature.slots))
        # Raw tree records occupy paper per occurrence even if the caller
        # reused host objects. Stop allocating as soon as paper runs out.
        raw = list(reversed(self.prompt.entries))
        while raw:
            value = raw.pop()
            if isinstance(value, Term):
                self.paper.allocate(1 + len(value.fields))
                raw.extend(reversed(value.fields))
        root = self.frame()
        ports = tuple(self.cell(root, pinned=True) for _ in range(len(self.prompt.entries) + 1))
        for cell, value in zip(ports, self.prompt.entries):
            ground = self.input_value(value)
            self.bind(cell, ground)
            self.release(ground)
        entry = self.library.entry
        owner = self.invocation(entry, ports, None)
        self.install(root, Box(Op.CALL, (), entry), ports, owner, (-1, -1, -1))
        frame = root
        while True:
            if not frame.clash and frame.queue:
                frame = self.dispatch(frame)
            elif frame is not root:
                frame = self.split_return(frame)
            elif frame.clash:
                return "inconsistent", None
            elif not frame.boxes and ports[-1].value is not _BOTTOM:
                return "success", self.emit(ports[-1].value)
            else:
                return "stuck", None


def run(library: Library, prompt: Prompt, *, profile=Profile(), trace_events=False):
    """Run using only the validated library, raw inscriptions and resource caps."""
    validate(library, prompt.signature)
    _check_length(len(_image(library)), profile.L)
    _validate_prompt(library, prompt, constructors(library))
    machine = _Machine(library, prompt, profile, trace_events)
    exhausted = None
    try:
        status, output = machine.execute()
    except _Exhausted as error:
        status, output, exhausted = "exhausted", None, error.args[0]
    return RunResult(status, output, machine.ticks, machine.paper.peak,
                     machine.paper.live, machine.peak_attention, tuple(machine.events),
                     tuple(machine.invocations), traced=bool(trace_events), exhausted=exhausted)


def cognitive_load(result, *, w_j=1, alpha=0, rho=1, auto_cap=0, prepared=()):
    """Score a trace with weights by event class and automatic uses per mode.

    Modes are (canonical definition index, entry ground mask). A scalar weight
    or cap supplies the same value for every event class or mode respectively.
    Weight mappings must cover observed classes. Unlisted mode caps are zero.
    """
    require(result.traced, "cognitive load requires a traced run")

    def finite_real(value):
        try:
            return isinstance(value, Real) and not isinstance(value, bool) and isfinite(value)
        except OverflowError:
            return False

    require(finite_real(alpha) and finite_real(rho) and 0 <= alpha < 1 and 0 < rho <= 1,
            "invalid cognitive-load parameters")
    weights = w_j.values() if isinstance(w_j, Mapping) else (w_j,)
    require(all(finite_real(weight) and weight >= 0 for weight in weights),
            "invalid cognitive-load weight")
    if isinstance(auto_cap, Mapping):
        require(all(ordinal(cap, None) for cap in auto_cap.values()),
                "invalid automatic-use cap")
    else:
        require(ordinal(auto_cap, None), "invalid automatic-use cap")
    prepared = set(prepared)
    uses = Counter()
    discounted = []
    for invocation in result.invocations:
        mode = invocation.definition, invocation.mask
        automatic = False
        if mode in prepared:
            cap = auto_cap.get(mode, 0) if isinstance(auto_cap, Mapping) else auto_cap
            automatic = uses[mode] < cap
            uses[mode] += 1
        discounted.append(automatic or
                          (invocation.parent is not None and discounted[invocation.parent]))

    occurrences = Counter()
    score = 0.0
    for event in result.events:
        key = event.event_class
        occurrences[key] += 1
        weight = w_j[key] if isinstance(w_j, Mapping) else w_j
        discount = rho if discounted[event.owner] else 1
        score += weight * occurrences[key] ** -alpha * discount
    return score
