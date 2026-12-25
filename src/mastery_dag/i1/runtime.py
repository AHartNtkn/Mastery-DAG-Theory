"""I1 execution on the H1 FIFO and paper allocator."""

from dataclasses import dataclass, replace

from ..h1.runtime import (
    Invocation, Profile, Prompt, RawRecord, Term, _BOTTOM, _Exhausted,
    _Machine as _H1Machine, _Node,
)
from .canonical import _order, canonical_key, table_key
from .codec import _check_length, _image, _radix
from .syntax import (
    LABEL, REF, Box, GuardKind, Op, PublicSignature, WordDecl, _guard_operands,
    constructors, enum_size, label_codes, ordinal, require, validate,
)


@dataclass(frozen=True, slots=True)
class Event:
    owner: int
    site: tuple[int, int, int]
    mask: int
    kind: str
    matched: tuple[int, ...] = ()
    scan_positions: int = 0
    compare_pairs: int = 0
    table_key: tuple | None = None
    table_index: int | None = None

    @property
    def event_class(self):
        return self.site, self.mask, self.kind


@dataclass(frozen=True, slots=True)
class RunResult:
    """The answer spelling uses a length token before each word's symbols."""

    status: str
    output: tuple[int | None, ...] | None
    ticks: int
    peak_paper: int
    live_paper: int
    peak_attention: int
    events: tuple[Event, ...]
    invocations: tuple[Invocation, ...]
    traced: bool
    image_bits: int
    exhausted: str | None = None
    context: tuple | None = None


_CENTER = 2**31
# Ten upper pages, followed by a four-slot leaf page.
_SHIFTS = tuple(range(29, 1, -3)) + (0,)


@dataclass(frozen=True, slots=True)
class _Mark:
    symbol: int


@dataclass(frozen=True, slots=True)
class _RawSpan:
    base: int
    length: int


@dataclass(slots=True)
class _Page:
    children: list


@dataclass(frozen=True, slots=True)
class _Word:
    directory: _Page | _RawSpan | None
    left: int
    right: int

    @property
    def size(self):
        return self.right - self.left


@dataclass(frozen=True, slots=True)
class _Focus:
    word: _Word
    gap: int


def _validate_prompt(library, prompt, tags):
    signature = prompt.signature
    require(len(prompt.entries) == len(signature.entries), "wrong entry count")
    for record in prompt.records:
        require(isinstance(record, RawRecord) and ordinal(record.label, None)
                and record.label in signature.labels, "invalid raw label code")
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
        elif isinstance(decl := library.sorts[sort - 3], WordDecl):
            require(type(value) is tuple, "invalid entry word")
            element = decl.element
            if element == LABEL:
                require(all(ordinal(mark, None) and mark in signature.labels for mark in value),
                        "invalid word label")
            else:
                size = enum_size(library, element)
                require(all(ordinal(mark, size) for mark in value), "invalid word symbol")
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


class _Machine(_H1Machine):
    def __init__(self, library, prompt, profile, trace):
        super().__init__(library, prompt, profile, False)
        self.tables = tuple(_radix(table.rows, len(table.sorts)) for table in library.tables)
        self.codes = (label_codes(prompt.signature)
                      if any(LABEL in table.sorts for table in library.tables) else ())
        self.keys = ()
        if trace:
            order = _order(library, library.entry)
            self.numbers = order["def"]
            self.table_numbers = order["table"]
            self.keys = tuple(table_key(library, i, prompt.signature)
                              for i in range(len(library.tables)))
        self.raw_blocks = []
        self.raw_cursor = 0
        self.matched = []
        self.scan_positions = self.compare_pairs = 0

    def event(self, box, kind):
        if self.numbers is not None:
            table = box.auxiliary if box.op == Op.TABLE else None
            key = self.keys[table] if table is not None else None
            action = "ENTRY" if box.site == (-1, -1, -1) else box.op.name
            self.events.append(Event(box.owner, box.site, self.mask(box.ports), action,
                                     table_key=key, table_index=self.table_numbers[table]
                                     if table is not None else None))

    def dispatch(self, frame):
        index = len(self.events)
        self.matched.clear()
        self.scan_positions = self.compare_pairs = 0
        try:
            return super().dispatch(frame)
        finally:
            if len(self.events) > index:
                self.events[index] = replace(self.events[index], matched=tuple(self.matched),
                                             scan_positions=self.scan_positions,
                                             compare_pairs=self.compare_pairs)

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
            if kind in (GuardKind.EMPTY, GuardKind.NONEMPTY):
                selected = (left.size == 0) == (kind == GuardKind.EMPTY)
            elif kind == GuardKind.TAG:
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
        sorts = self.library.tables[box.auxiliary].sorts
        for ordinal_, ranks in enumerate(self.tables[box.auxiliary]):
            self.tick(4 + 16 * arity)
            matches = True
            for i, cell in enumerate(box.ports):
                rank = ranks[i]
                value = self.codes[rank] if sorts[i] == LABEL else rank
                matches &= ((cell.value is _BOTTOM or cell.value == value)
                            & (rank == ranks[box.first[i]]))
            if matches:
                if self.numbers is not None:
                    self.matched.append(ordinal_)
                if support is None:
                    scratch = self.paper.allocate(arity + 1)
                    support = ranks
                else:
                    for i, rank in enumerate(ranks):
                        disagreement |= (rank != support[i]) << i
        changed = 0
        if support is None:
            frame.clash = True
        else:
            for i, cell in enumerate(box.ports):
                if not disagreement & (1 << i):
                    rank = support[i]
                    value = self.codes[rank] if sorts[i] == LABEL else rank
                    if self.merge(frame, cell, value):
                        changed |= 1 << i
                    if frame.clash:
                        break
            self.paper.release(scratch)
        self.commit(frame, box, changed, not frame.clash and
                    self.mask(box.ports) == (1 << arity) - 1)

    def allocate_paid(self, payload, ticks):
        self.paper.check(payload)
        self.tick(ticks)
        return self.paper.allocate(payload)

    def descriptor(self, value):
        address = self.allocate_paid(3, 16)
        self.heap[address] = value
        return value

    def raw_child(self, directory, coordinate):
        index = coordinate - _CENTER
        if isinstance(directory, _RawSpan) and 0 <= index < directory.length:
            return self.raw_blocks[directory.base + index]
        return None

    def read(self, word, coordinate):
        directory = word.directory
        for shift in _SHIFTS:
            self.tick(4)
            width = 7 if shift else 3
            if isinstance(directory, _Page):
                directory = directory.children[(coordinate >> shift) & width]
            elif not shift:
                directory = self.raw_child(directory, coordinate)
        return directory.symbol

    def extend(self, word, symbol, left):
        self.paper.check(102)  # 34 four-field blocks.
        coordinate = word.left - 1 if left else word.right
        old = word.directory
        pending_root = previous = None
        previous_slot = 0
        for shift in _SHIFTS:
            size = 8 if shift else 4
            slot = (coordinate >> shift) & (size - 1)
            address = self.allocate_paid(9 if shift else 6, 24)
            if isinstance(old, _Page):
                children = list(old.children)
            elif shift:
                children = [old] * size
            else:
                page_base = coordinate - slot
                children = [self.raw_child(old, page_base + i) for i in range(size)]
            page = _Page(children)
            self.heap[address] = page
            if previous is None:
                pending_root = page
            else:
                previous.children[previous_slot] = page
            previous, previous_slot = page, slot
            old = children[slot]
        mark = _Mark(symbol)
        self.heap[self.paper.allocate(3)] = mark
        page.children[slot] = mark
        # Only the unpublished route can be changed while a new word is built.
        return self.descriptor(_Word(pending_root, word.left - left, word.right + (not left)))

    def compare_inscriptions(self, left, right):
        scratch = self.allocate_paid(3, 16)
        try:
            if isinstance(left, _Focus):
                if left.gap != right.gap:
                    return False
                left, right = left.word, right.word
            if left.size != right.size:
                return False
            for i in range(left.size):
                a = self.read(left, left.left + i)
                b = self.read(right, right.left + i)
                self.tick(4)
                self.compare_pairs += 1
                if a != b:
                    return False
            return True
        finally:
            self.paper.release(scratch)

    def equal(self, left, right):
        if isinstance(left, (_Word, _Focus)):
            return self.compare_inscriptions(left, right)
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
            elif not self.equal(left, right):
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

    def crossing(self, focus, step):
        gap = focus.gap + step
        if not 0 <= gap <= focus.word.size:
            self.tick(4)
            return None
        coordinate = focus.word.left + min(focus.gap, gap)
        return self.read(focus.word, coordinate), gap

    def seek_word(self, source, target, step):
        scratch = self.allocate_paid(3, 16)
        gap = source.gap
        word = source.word
        try:
            while True:
                next_gap = gap + step
                if not 0 <= next_gap <= word.size:
                    self.tick(4)
                    self.scan_positions += 1
                    return gap, False
                value = self.read(word, word.left + min(gap, next_gap))
                gap = next_gap
                self.scan_positions += 1
                if value == target:
                    return gap, True
        finally:
            self.paper.release(scratch)

    def seek_link(self, ref, target, slot):
        scratch = self.allocate_paid(3, 16)
        try:
            while True:
                self.tick(4)
                self.scan_positions += 1
                if ref is None:
                    return None, False
                self.tick(4)
                record = self.prompt.records[ref]
                if record.label == target:
                    return ref, True
                self.tick(4)
                ref = record.links[slot] if slot < len(record.links) else None
        finally:
            self.paper.release(scratch)

    def inscription_proposals(self, frame, box):
        op = box.op
        source = box.ports[0].value
        if op == Op.EMPTY:
            if source is _BOTTOM:
                yield 0, self.descriptor(_Word(None, _CENTER, _CENTER))
            else:
                self.tick(4)
                frame.clash = source.size != 0
        elif op in (Op.END_L, Op.END_R):
            left = op == Op.END_L
            symbol, rest = (cell.value for cell in box.ports[1:])
            if source is not _BOTTOM:
                if source.size == 0:
                    self.tick(4)
                    frame.clash = True
                    return
                yield 1, self.read(source, source.left if left else source.right - 1)
                yield 2, self.descriptor(_Word(source.directory, source.left + left,
                                               source.right - (not left)))
            elif symbol is not _BOTTOM and rest is not _BOTTOM:
                yield 0, self.extend(rest, symbol, left)
        elif op in (Op.START_L, Op.START_R):
            focus = box.ports[1].value
            left = op == Op.START_L
            if source is not _BOTTOM:
                yield 1, self.descriptor(_Focus(source, 0 if left else source.size))
            elif focus is not _BOTTOM:
                self.tick(4)
                if focus.gap == (0 if left else focus.word.size):
                    yield 0, focus.word
                else:
                    frame.clash = True
        elif op in (Op.MOVE_L, Op.MOVE_R):
            step = 1 if op == Op.MOVE_L else -1
            destination = box.ports[2].value
            forward = source is not _BOTTOM
            if not forward and destination is _BOTTOM:
                return
            focus = source if forward else destination
            crossed = self.crossing(focus, step if forward else -step)
            if crossed is None:
                frame.clash = True
                return
            symbol, gap = crossed
            if forward:
                yield 1, symbol
                yield 2, self.descriptor(_Focus(focus.word, gap))
            else:
                yield 0, self.descriptor(_Focus(focus.word, gap))
                yield 1, symbol
        else:
            target = box.ports[1].value
            if source is _BOTTOM or target is _BOTTOM:
                return
            if op == Op.SEEK_LINK:
                destination, found = self.seek_link(source, target, box.auxiliary)
                yield 2, destination
            else:
                gap, found = self.seek_word(source, target, 1 if op == Op.SEEK_L else -1)
                yield 2, self.descriptor(_Focus(source.word, gap))
            yield 3, int(found)

    def elementary(self, frame, box):
        if box.op < Op.EMPTY:
            super().elementary(frame, box)
            return
        changed = 0
        for index, value in self.inscription_proposals(frame, box):
            if self.merge(frame, box.ports[index], value):
                changed |= 1 << index
            if frame.clash:
                return
        complete = all(cell.value is not _BOTTOM for cell in box.ports)
        self.commit(frame, box, changed, complete and not frame.clash)

    def reserve_words(self):
        raw = list(reversed(self.prompt.entries))
        tree_payload = 0
        while raw:
            value = raw.pop()
            if isinstance(value, Term):
                # Raw trees are allocated later so word spans keep consecutive addresses.
                tree_payload += 3 * ((len(value.fields) + 3) // 3)
                self.paper.check(tree_payload)
                raw.extend(reversed(value.fields))
            elif type(value) is tuple:
                self.paper.check(tree_payload + 3)
                address = self.allocate_paid(3, 16)
                span = _RawSpan(address + 1, len(value))
                word = _Word(span, _CENTER, _CENTER + span.length)
                self.raw_blocks.append(word)
                for symbol in value:
                    self.paper.check(tree_payload + 3)
                    self.allocate_paid(3, 16)
                    self.raw_blocks.append(_Mark(symbol))

    def next_raw_word(self):
        word = self.raw_blocks[self.raw_cursor]
        self.raw_cursor += 1 + word.size
        return word

    def input_value(self, value):
        if type(value) is tuple:
            return self.next_raw_word()
        if not isinstance(value, Term):
            return value
        stack = [(self.paper.allocate(2 + len(value.fields)), value, [])]
        while stack:
            address, term, fields = stack[-1]
            if len(fields) < len(term.fields):
                child = term.fields[len(fields)]
                if isinstance(child, Term):
                    stack.append((self.paper.allocate(2 + len(child.fields)), child, []))
                else:
                    fields.append(self.next_raw_word() if type(child) is tuple else child)
                continue
            node = self.node(term.tag, fields)
            for child in fields:
                self.release(child)
            self.paper.release(address)
            stack.pop()
            if stack:
                stack[-1][2].append(node)
        return node

    def emit_token(self, token):
        self.tick(24)
        if len(self.output) % 3 == 0:
            address = self.paper.allocate(3)
            if self.output_tail is None:
                self.output_head = address
            else:
                self.paper.links[self.output_tail] = address
            self.output_tail = address
        self.output.append(token)

    def emit(self, value):
        stack = []
        while True:
            if isinstance(value, _Word):
                cursor = self.paper.allocate(3) if stack else None
                self.emit_token(value.size)
                for coordinate in range(value.left, value.right):
                    self.emit_token(self.read(value, coordinate))
                self.paper.release(cursor)
            elif isinstance(value, _Node):
                self.emit_token(value.tag)
                if value.fields:
                    stack.append((self.paper.allocate(2), value, 0))
            else:
                self.emit_token(value)
            while stack and stack[-1][2] == len(stack[-1][1].fields):
                self.paper.release(stack.pop()[0])
            if not stack:
                return tuple(self.output)
            address, node, index = stack[-1]
            stack[-1] = address, node, index + 1
            value = node.fields[index]

    def execute(self):
        self.attention(0)
        self.reserve_words()
        self.paper.allocate(9)
        self.paper.allocate(len(self.prompt.entries))
        for _ in self.prompt.records:
            self.paper.allocate(1 + len(self.prompt.signature.slots))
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


def run(library, prompt, *, profile=Profile(), trace_events=False):
    """Execute with the fixed I1 address width, optionally under smaller caps."""
    standard = Profile()
    require(isinstance(profile, Profile) and
            all(getattr(profile, cap) <= getattr(standard, cap) for cap in "APTL"),
            "I1 caps cannot exceed the fixed machine profile")
    require(isinstance(prompt, Prompt) and isinstance(prompt.signature, PublicSignature),
            "execution requires an I1 public signature")
    validate(library, prompt.signature)
    image_size = len(_image(library))
    _check_length(image_size, profile.L)
    _validate_prompt(library, prompt, constructors(library))
    machine = _Machine(library, prompt, profile, trace_events)
    exhausted = None
    try:
        status, output = machine.execute()
    except _Exhausted as error:
        status, output, exhausted = "exhausted", None, error.args[0]
    return RunResult(status, output, machine.ticks, machine.paper.peak,
                     machine.paper.live, machine.peak_attention, tuple(machine.events),
                     tuple(machine.invocations), traced=bool(trace_events),
                     image_bits=8 * image_size, exhausted=exhausted,
                     context=canonical_key(library, prompt.signature) if trace_events else None)
