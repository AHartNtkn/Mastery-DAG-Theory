"""H3 trace framing and the two ownership reconstructions."""

from collections import defaultdict, OrderedDict
from dataclasses import dataclass
from tempfile import TemporaryFile

from ..h1 import Event, Invocation, Op
from ..h1.canonical import _order
from ..h1.syntax import enum_size, require
from ..h1 import canonical_skill


SENTINEL = (-1, -1, -1)


class Sites:
    def __init__(self, library):
        order = _order(library, library.entry)
        self.tables = tuple(library.tables[i] for i in order["table"])
        self.defs = tuple(library.definitions[i] for i in order["def"])
        self.def_keys = tuple(canonical_skill(library, i) for i in order["def"])
        self.table_keys = tuple((tuple(enum_size(library, s) for s in t.sorts), t.rows)
                                for t in self.tables)
        self.syntax = {SENTINEL: ("ENTRY", None, len(self.defs[0].sorts))}
        for d, definition in enumerate(self.defs):
            for arm, clause in enumerate(definition.clauses):
                for i, box in enumerate(clause.boxes):
                    table = order["table"][box.auxiliary] if box.op == Op.TABLE else None
                    self.syntax[d, arm, i] = box.op.name, table, len(box.wires)
                    if box.op == Op.SPLIT:
                        self.syntax[d, arm, 16 + i] = "CALL", None, len(box.wires)

    def structural_mode(self, mode):
        kind, index, mask = mode
        return kind, (self.def_keys if kind == "def" else self.table_keys)[index], mask


def put(buffer, number):
    while number >= 128:
        buffer.append((number & 127) | 128)
        number >>= 7
    buffer.append(number)


class Reader:
    def __init__(self, blob):
        self.blob = blob
        self.position = 0

    def take(self, size):
        end = self.position + size
        require(end <= len(self.blob), "truncated H3 record")
        value = self.blob[self.position:end]
        self.position = end
        return value

    def integer(self):
        value = shift = 0
        while True:
            byte = self.take(1)[0]
            value |= (byte & 127) << shift
            if byte < 128:
                require(byte or not shift, "nonminimal H3 integer")
                return value
            shift += 7


def pack(result, sites, indices):
    body = bytearray()
    for index, inv in enumerate(result.invocations):
        for value in (0 if inv.parent is None else index - inv.parent, inv.definition, inv.mask):
            put(body, value)
    cursor = count = 0
    while cursor < len(result.events):
        event = result.events[cursor]
        require(event.kind == "dequeue" and event.matched is None, "invalid H1 dequeue")
        site = indices.setdefault(event.site, len(indices))
        for value in (event.owner, site, event.mask):
            put(body, value)
        cursor += 1
        count += 1
        _, table, _ = sites.syntax[event.site]
        if table is not None:
            length = len(sites.tables[table].rows)
            bitmap = bytearray((length + 7) // 8)
            for i in range(length):
                row = result.events[cursor + i]
                require(type(row) is Event and (row.owner, row.site, row.mask, row.kind) ==
                        (event.owner, event.site, event.mask, "row") and type(row.matched) is bool,
                        "invalid H1 row sequence")
                bitmap[i // 8] |= row.matched << (i % 8)
            body.extend(bitmap)
            cursor += length
    header = bytearray()
    for value in (len(result.invocations), count, result.ticks, result.peak_paper):
        put(header, value)
    return bytes(header + body)


@dataclass(frozen=True)
class Trace:
    invocations: tuple
    events: tuple
    ticks: int
    peak_paper: int


def unpack(blob, sites, dictionary):
    _, invocations, scan, ticks, peak = frames(blob, sites, dictionary)
    events = []
    for owner, site, mask, length, bitmap in scan:
        events.append(Event(owner, site, mask, "dequeue"))
        bits = int.from_bytes(bitmap, "little")
        events.extend(Event(owner, site, mask, "row", bool(bits & (1 << row)))
                      for row in range(length))
    return Trace(tuple(invocations), tuple(events), ticks, peak)


def frames(blob, sites, dictionary):
    """Validate packed framing and stream dequeues with their original bitmaps."""
    reader = Reader(blob)
    n, count, ticks, peak = (reader.integer() for _ in range(4))
    require(n and count, "empty H3 trace")
    invocations = []
    for i in range(n):
        distance, definition, mask = (reader.integer() for _ in range(3))
        require((0 < distance <= i if i else distance == definition == 0)
                and definition < len(sites.defs) and mask < 1 << len(sites.defs[definition].sorts),
                "invalid H3 invocation")
        invocations.append(Invocation(definition, mask, i - distance if i else None))
    prefix = blob[:reader.position]

    def scan():
        for i in range(count):
            owner, index, mask = (reader.integer() for _ in range(3))
            require(owner < n and index < len(dictionary), "invalid H3 dequeue index")
            site = dictionary[index]
            require(site in sites.syntax and (site == SENTINEL if i == 0 else
                    site[0] == invocations[owner].definition) and (i or owner == 0),
                    "invalid H3 dequeue site")
            _, table, width = sites.syntax[site]
            require(mask < 1 << width, "invalid H3 dequeue mask")
            length = len(sites.tables[table].rows) if table is not None else 0
            bitmap = reader.take((length + 7) // 8)
            require(not length % 8 or bitmap[-1] >> (length % 8) == 0,
                    "nonzero H3 bitmap padding")
            yield owner, site, mask, length, bitmap
        require(reader.position == len(blob), "trailing H3 trace data")

    return prefix, invocations, scan(), ticks, peak


def remap(record, sites, dictionary, indices):
    prefix, _, scan, _, _ = frames(record, sites, dictionary)
    body = bytearray(prefix)
    for owner, site, mask, _, bitmap in scan:
        for value in (owner, indices[site], mask):
            put(body, value)
        body.extend(bitmap)
    return bytes(body)


def set_bits(bitmap):
    while bitmap:
        bit = bitmap & -bitmap
        yield bit.bit_length() - 1
        bitmap ^= bit


class Ownership:
    """An invocation tree with scans appended as leaf nodes."""

    def __init__(self, trace, sites, *, raw=False, dictionary=None):
        if dictionary is None:
            invocations = trace.invocations
        else:
            _, invocations, scan, _, _ = frames(trace, sites, dictionary)
        self.n = n = len(invocations)
        self.modes = [("def", inv.definition, inv.mask) for inv in invocations]
        self.parents = [inv.parent for inv in invocations]
        self.events = []
        arms = [-1] * n
        if dictionary is None:
            scan = None
            for event in trace.events:
                name, table, _ = sites.syntax[event.site]
                owner, evidence = event.owner, None
                if event.site != SENTINEL and arms[owner] == -1:
                    arms[owner] = event.site[1]
                if table is not None:
                    if event.kind == "dequeue":
                        scan, row = len(self.modes), 0
                        self.modes.append(("table", table, event.mask))
                        self.parents.append(owner)
                    else:
                        name = "ROW"
                        if event.matched:
                            evidence = ("fact", table, row)
                        row += 1
                    owner = scan
                elif event.site != SENTINEL:
                    evidence = ("site", event.site)
                self.events.append((owner, event.event_class, name, evidence))
        else:
            for owner, site, mask, length, bitmap in scan:
                name, table, _ = sites.syntax[site]
                if site != SENTINEL and arms[owner] == -1:
                    arms[owner] = site[1]
                evidence = ("site", site) if table is None and site != SENTINEL else None
                if table is not None:
                    self.parents.append(owner)
                    owner = len(self.modes)
                    self.modes.append(("table", table, mask))
                self.events.append((owner, Event(0, site, mask, "dequeue").event_class,
                                    name, evidence))
                if length:
                    row_class = Event(0, site, mask, "row", False).event_class
                    self.events.append((owner, row_class, "ROW",
                                        (table, length, int.from_bytes(bitmap, "little"))))
        children = self.children = [[] for _ in self.modes]
        for i, parent in enumerate(self.parents[1:], 1):
            children[parent].append(i)
        self.descriptions = list(self.modes)
        profiles = [{} for _ in self.modes]
        reached = [{(self.modes[i], arms[i])} if i < n else set()
                   for i in range(len(self.modes))]
        tables = [set() if i < n else {self.modes[i]} for i in range(len(self.modes))]
        if raw:
            # For each event-owning node, walk original invocation parents.
            for i in range(len(self.modes)):
                counts = defaultdict(int)
                cursor = i
                while cursor is not None:
                    reached[cursor].update(reached[i])
                    tables[cursor].update(tables[i])
                    if cursor < n:
                        d = self.modes[cursor][1]
                        counts[d] += 1
                        for label, depth in counts.items():
                            profiles[cursor][label] = max(profiles[cursor].get(label, 0), depth)
                    cursor = self.parents[cursor]
        else:
            for i in reversed(range(len(self.modes))):
                if i < n:
                    d = self.modes[i][1]
                    profiles[i][d] = profiles[i].get(d, 0) + 1
                parent = self.parents[i]
                if parent is not None:
                    reached[parent].update(reached[i])
                    tables[parent].update(tables[i])
                    for label, depth in profiles[i].items():
                        profiles[parent][label] = max(profiles[parent].get(label, 0), depth)
        self.depths = [max(profile.values(), default=1) - 1 for profile in profiles]
        for i in range(n):
            self.descriptions[i] = (self.modes[i], arms[i], tuple(sorted(profiles[i].items())),
                                    tuple(sorted(reached[i])), tuple(sorted(tables[i])))
        self.events = tuple((owner, event_class, name,
                             (*key, self.depths[owner]) if key and key[0] == "site" else key)
                            for owner, event_class, name, key in self.events)
        self.raw = raw

    def restrict(self, root):
        if self.raw:
            members = []
            for node in range(root, len(self.modes)):
                cursor = node
                while cursor is not None and cursor > root:
                    cursor = self.parents[cursor]
                if cursor == root:
                    members.append(node)
        else:
            members, pending = [], [root]
            while pending:
                node = pending.pop()
                members.append(node)
                pending.extend(self.children[node])
            members.sort()
        members_set = set(members)
        return members, (event for event in self.events if event[0] in members_set)


class Records:
    """Sequential trace blocks with only offsets retained in memory."""

    def __init__(self):
        self.file = None
        self.file = TemporaryFile()
        self.interned = OrderedDict()
        self.interned_bytes = 0
        self.offsets = {}

    def __iter__(self):
        return iter(self.offsets)

    def __getitem__(self, where):
        return self.read(self.offsets[where])

    def read(self, entry):
        offset, length = entry
        self.file.seek(offset)
        return self.file.read(length)

    def __setitem__(self, where, record):
        entry = self.interned.get(record)
        if entry is None:
            offset = self.file.seek(0, 2)
            self.file.write(record)
            entry = offset, len(record)
            size = len(record) + 128
            if size <= 1024**2:
                while self.interned_bytes + size > 1024**2:
                    old, _ = self.interned.popitem(last=False)
                    self.interned_bytes -= len(old) + 128
                self.interned[record] = entry
                self.interned_bytes += size
        else:
            self.interned.move_to_end(record)
        self.offsets[where] = entry

    def finish(self):
        self.interned.clear()
        self.interned_bytes = 0

    def items(self):
        for where in self:
            yield where, self[where]

    def values(self):
        for where in self:
            yield self[where]

    def close(self):
        if self.file is not None:
            self.file.close()
            self.file = None

    def __del__(self):
        self.close()
