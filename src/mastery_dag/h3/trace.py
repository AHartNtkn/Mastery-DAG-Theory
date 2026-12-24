"""H3 trace framing and the two ownership reconstructions."""

from collections import defaultdict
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
                require(row == Event(event.owner, event.site, event.mask, "row", row.matched)
                        and type(row.matched) is bool, "invalid H1 row sequence")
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
    reader = Reader(blob)
    n, count, ticks, peak = (reader.integer() for _ in range(4))
    require(n and count, "empty H3 trace")
    invocations = []
    for i in range(n):
        distance, d, mask = (reader.integer() for _ in range(3))
        require((0 < distance <= i if i else distance == d == 0)
                and d < len(sites.defs) and mask < 1 << len(sites.defs[d].sorts),
                "invalid H3 invocation")
        invocations.append(Invocation(d, mask, i - distance if i else None))
    events = []
    for i in range(count):
        owner, site, mask = (reader.integer() for _ in range(3))
        require(owner < n and site < len(dictionary), "invalid H3 dequeue index")
        site = dictionary[site]
        require(site in sites.syntax and (site == SENTINEL if i == 0 else
                site[0] == invocations[owner].definition) and (i or owner == 0),
                "invalid H3 dequeue site")
        _, table, width = sites.syntax[site]
        require(mask < 1 << width, "invalid H3 dequeue mask")
        events.append(Event(owner, site, mask, "dequeue"))
        if table is not None:
            length = len(sites.tables[table].rows)
            bitmap = int.from_bytes(reader.take((length + 7) // 8), "little")
            require(bitmap >> length == 0, "nonzero H3 bitmap padding")
            events.extend(Event(owner, site, mask, "row", bool(bitmap & (1 << row)))
                          for row in range(length))
    require(reader.position == len(blob), "trailing H3 trace data")
    return Trace(tuple(invocations), tuple(events), ticks, peak)


class Ownership:
    """An invocation tree with scans appended as leaf nodes."""

    def __init__(self, trace, sites, *, raw=False):
        self.n = n = len(trace.invocations)
        self.modes = [("def", inv.definition, inv.mask) for inv in trace.invocations]
        self.parents = [inv.parent for inv in trace.invocations]
        self.events = []
        arms = [-1] * n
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
        self.file = TemporaryFile()
        self.offsets = {}

    def __iter__(self):
        return iter(self.offsets)

    def __getitem__(self, where):
        offset, length = self.offsets[where]
        self.file.seek(offset)
        return self.file.read(length)

    def __setitem__(self, where, record):
        offset = self.file.seek(0, 2)
        self.file.write(record)
        self.offsets[where] = offset, len(record)

    def items(self):
        for where in self:
            yield where, self[where]

    def values(self):
        for where in self:
            yield self[where]

    def close(self):
        self.file.close()

    def __del__(self):
        self.close()
