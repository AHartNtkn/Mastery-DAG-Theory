"""Pricing ownership of a runtime trace."""

from ..h1 import Op, canonical_skill
from ..h1.canonical import _order
from ..h1.syntax import enum_size
from ..i1 import canonical as i1_canonical


SENTINEL = (-1, -1, -1)


class Sites:
    def __init__(self, library, problem):
        self.semantic = problem.dialect == "i1"
        if self.semantic:
            order = i1_canonical._order(library, library.entry)
            self.def_keys = tuple(i1_canonical.canonical_skill(library, i) for i in order["def"])
            self.table_keys = tuple(i1_canonical.table_key(library, i, problem.signature)
                                    for i in order["table"])
        else:
            order = _order(library, library.entry)
            self.def_keys = tuple(canonical_skill(library, i) for i in order["def"])
            self.table_keys = tuple(
                (tuple(enum_size(library, s) for s in library.tables[i].sorts), library.tables[i].rows)
                for i in order["table"])
        self.syntax = {SENTINEL: ("ENTRY", None)}
        for i, d in order["def"].items():
            for arm, clause in enumerate(library.definitions[i].clauses):
                for j, box in enumerate(clause.boxes):
                    table = order["table"][box.auxiliary] if box.op == Op.TABLE else None
                    self.syntax[d, arm, j] = box.op.name, table
                    if box.op == Op.SPLIT:
                        self.syntax[d, arm, 16 + j] = "CALL", None

    def structural_mode(self, mode):
        kind, index, mask = mode
        return kind, (self.def_keys if kind == "def" else self.table_keys)[index], mask


def set_bits(bitmap):
    while bitmap:
        bit = bitmap & -bitmap
        yield bit.bit_length() - 1
        bitmap ^= bit


def i1_kind(action, mask):
    if action == "EMPTY":
        return "EMPTY_INSPECT" if mask else "EMPTY_BUILD"
    if action in ("END_L", "END_R"):
        return "END_BUILD" if mask == 6 else "END_INSPECT"
    if action in ("CALL", "SPLIT", "ENTRY", "SEEK_LINK"):
        return action
    return action.removesuffix("_L").removesuffix("_R")


class Ownership:
    """An invocation tree with table requests appended as leaves."""

    def __init__(self, trace, sites):
        self.n = n = len(trace.invocations)
        self.modes = [("def", inv.definition, inv.mask) for inv in trace.invocations]
        self.parents = [inv.parent for inv in trace.invocations]
        self.events = []
        arms = [-1] * n
        scan = row = None
        for event in trace.events:
            site, mask, owner = event.site, event.mask, event.owner
            name, table = sites.syntax[site]
            if site != SENTINEL and arms[owner] == -1:
                arms[owner] = site[1]
            if table is not None:
                if not sites.semantic and event.kind == "row":
                    key = ("fact", table, row) if event.matched else None
                    self.events.append((scan, event.event_class, "ROW", key, 1))
                    row += 1
                    continue
                scan, row = len(self.modes), 0
                self.modes.append(("table", table, mask))
                self.parents.append(owner)
                owner = scan
            key = ("site", site) if table is None and site != SENTINEL else None
            if sites.semantic:
                name = i1_kind(name, mask)
                self.events.append((owner, (site, mask, name), name, key, 1))
                if table is not None:
                    self.events.extend((owner, (site, mask, "ROW"), "ROW", ("fact", table, row), 1)
                                       for row in event.matched)
                for attached, count in (("SCAN_POSITION", event.scan_positions),
                                        ("COMPARE_PAIR", event.compare_pairs)):
                    if count:
                        self.events.append((owner, (site, mask, attached), attached, key, count))
            else:
                self.events.append((owner, event.event_class, name, key, 1))
        children = self.children = [[] for _ in self.modes]
        for i, parent in enumerate(self.parents[1:], 1):
            children[parent].append(i)
        self.descriptions = list(self.modes)
        profiles = [{} for _ in self.modes]
        reached = [{(self.modes[i], arms[i])} if i < n else set()
                   for i in range(len(self.modes))]
        tables = [set() if i < n else {self.modes[i]} for i in range(len(self.modes))]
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
                             (*key, self.depths[owner]) if key and key[0] == "site" else key, count)
                            for owner, event_class, name, key, count in self.events)

    def restrict(self, root):
        members, pending = [], [root]
        while pending:
            node = pending.pop()
            members.append(node)
            pending.extend(self.children[node])
        members.sort()
        members_set = set(members)
        return members, (event for event in self.events if event[0] in members_set)
