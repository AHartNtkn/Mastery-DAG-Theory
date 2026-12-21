"""Literal terms, class-keyed joins and receipt-producing congruence closure."""

from collections import defaultdict, deque
from heapq import heappop, heappush
from .model import Term, eq, resources
from .primitive import Action, Wire


class Graph:
    def __init__(self, publish, focus_event):
        self.publish = publish
        self.focus_event = focus_event
        self.terms = []
        self.ids = {}
        self.parent = []
        self.members = {}
        self.forest = defaultdict(list)
        self.atoms = defaultdict(list)
        self.relations = defaultdict(list)
        self.apps = {}
        self.app_keys = []
        self.app_users = defaultdict(set)
        self.by_symbol = defaultdict(set)
        self.by_predicate = defaultdict(list)
        self.dirty = False
        self.collisions = []
        self.pending_rekeys = set()
        self.relation_rows = []
        self.work = defaultdict(int)
        self._rep_keys = []

    def root(self, i):
        parent = self.parent
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def intern(self, t):
        if t in self.ids:
            return self.ids[t]
        for child in t.args:
            self.intern(child)
        i = len(self.terms)
        self.ids[t] = i
        self.terms.append(t)
        self.parent.append(i)
        self.members[i] = {i}
        self._rep_keys.append((t.pointers, t.size, t))
        self.focus_event(("term", t), resources(t), empty=True)
        self.app_keys.append(None)
        self._index(i, t)
        return i

    def class_of(self, t):
        return self.root(self.ids[t])

    def _index(self, i, t):
        key = t.kind, t.symbol, t.sort, tuple(self.class_of(a) for a in t.args)
        bucket = self.apps.setdefault(key, set())
        bucket.add(i)
        self.app_keys[i] = key
        self.by_symbol[key[:3]].add(key)
        for c in key[3]:
            self.app_users[c].add(i)
        self._collision(bucket)

    def _collision(self, bucket):
        if len(bucket) > 1:
            m = min(bucket)
            different = (j for j in bucket if self.root(j) != self.root(m))
            n = min(different, default=None)
            if n is not None:
                heappush(self.collisions, (m, n))

    def _reindex(self):
        if not self.dirty:
            return
        self.work["rekeys"] += 1
        pending = sorted(self.pending_rekeys)
        self.pending_rekeys.clear()
        for i in pending:
            old = self.app_keys[i]
            for c in old[3]:
                self.app_users[c].discard(i)
            self.apps[old].remove(i)
            if not self.apps[old]:
                del self.apps[old]
                self.by_symbol[old[:3]].remove(old)
        for i in pending:
            self._index(i, self.terms[i])
        if self.relation_rows:
            self.relations.clear()
            self.by_predicate.clear()
            for atom, w in self.relation_rows:
                self._relation(atom, w)
        self.dirty = False

    def _relation(self, atom, w):
        key = atom.predicate, tuple(self.class_of(t) for t in atom.args)
        self.relations[key].append((atom, w))
        if len(self.relations[key]) == 1:
            self.by_predicate[atom.predicate].append(key[1])

    def insert(self, atom, wire):
        ids = tuple(self.intern(t) for t in atom.args)
        first_literal = atom not in self.atoms
        self.atoms[atom].append(wire)
        if first_literal:
            self.focus_event(("atom", atom), frozenset().union(*(resources(t) for t in atom.args)),
                             empty=True)
        if atom.predicate != "=":
            self.relation_rows.append((atom, wire))
            if not self.dirty:
                self._relation(atom, wire)
            return
        a, b = map(self.root, ids)
        if a != b:
            self.forest[ids[0]].append((ids[1], wire, False))
            self.forest[ids[1]].append((ids[0], wire, True))
            a, b = sorted((a, b))
            self.focus_event(("merge", atom), empty=True)
            self.parent[b] = a
            self.members[a].update(self.members.pop(b))
            self.pending_rekeys.update(self.app_users.pop(b, ()))
            self.dirty = True

    def representative(self, c, support=None):
        members = self.members[self.root(c)]
        if support is not None:
            members = [i for i in members if resources(self.terms[i]) == support]
        if members:
            return self.terms[min(members, key=self._rep_keys.__getitem__)]
        return None

    def action(self, op, operands, expected):
        if expected in self.atoms:
            return self.atoms[expected][0]
        return self.publish(Action(op, operands))

    def explain(self, a, b):
        atom = eq(a, b)
        if atom in self.atoms:
            return self.atoms[atom][0]
        if a == b:
            return self.action("refl", (a,), atom)
        i, j = self.ids[a], self.ids[b]
        if self.root(i) != self.root(j):
            raise ValueError(f"cannot explain distinct classes: {a!r}, {b!r}")
        via = {i: None}
        queue = deque([i])
        while j not in via:
            u = queue.popleft()
            for v, wire, reverse in self.forest[u]:
                if v not in via:
                    via[v] = u, wire, reverse
                    queue.append(v)
        path = []
        while j != i:
            u, wire, reverse = via[j]
            path.append((self.terms[u], self.terms[j], wire, reverse))
            j = u
        last = None
        for left, right, wire, reverse in reversed(path):
            if reverse:
                wire = self.action("sym", (wire,), eq(left, right))
            last = wire if last is None else self.action("trans", (last, wire), eq(a, right))
        return last

    def rebuild(self):
        while True:
            self._reindex()
            if not self.collisions:
                return
            i, j = heappop(self.collisions)
            if self.app_keys[i] != self.app_keys[j]:
                # Some members left this bucket. It can still contain an earlier
                # outstanding collision between the remaining applications.
                for key in (self.app_keys[i], self.app_keys[j]):
                    self._collision(self.apps[key])
                continue
            if self.root(i) == self.root(j):
                self._collision(self.apps[self.app_keys[i]])
                continue
            a, b = self.terms[i], self.terms[j]
            current, last = a, None
            for k, (left, right) in enumerate(zip(a.args, b.args)):
                if left == right:
                    continue
                wire = self.explain(left, right)
                args = current.args[:k] + (right,) + current.args[k + 1:]
                new = Term(a.kind, a.symbol, a.sort, args)
                step = self.action("cong", (current, k, wire), eq(current, new))
                last = step if last is None else self.action("trans", (last, step), eq(a, new))
                current = new

    def cite(self, atom):
        if atom.predicate == "=":
            return self.explain(*atom.args)
        if atom in self.atoms:
            return self.atoms[atom][0]
        key = atom.predicate, tuple(self.class_of(t) for t in atom.args)
        row, wire = self.relations[key][0]
        for i, (left, right) in enumerate(zip(row.args, atom.args)):
            if left != right:
                witness = self.explain(left, right)
                row = type(atom)(atom.predicate, row.args[:i] + (right,) + row.args[i + 1:])
                wire = self.action("subst", (wire, (i,), witness), row)
        return wire

    def lookup(self, term, env=None):
        if term.kind == "var" and env is not None:
            return env.get(term.symbol)
        if term in self.ids and term.kind != "var":
            return self.class_of(term)
        args = tuple(self.lookup(t, env) for t in term.args)
        if None in args:
            return None
        bucket = self.apps.get((term.kind, term.symbol, term.sort, args))
        return self.root(next(iter(bucket))) if bucket else None

    def missing(self, term, env, cap=2):
        missing = set()

        def visit(t):
            if t.kind == "var":
                return env[t.symbol]
            children = tuple(visit(a) for a in t.args)
            key = t.kind, t.symbol, t.sort, children
            bucket = self.apps.get(key)
            if bucket:
                return self.root(next(iter(bucket)))
            missing.add(key)
            if len(missing) > cap:
                raise OverflowError
            return key

        try:
            for child in term.args:
                visit(child)
            return len(missing)
        except OverflowError:
            return cap + 1

    def match(self, pattern, env, target=None):
        """Yield class substitutions and the result column for one pattern."""
        self.work["pattern_scans"] += 1
        if pattern.kind == "var":
            if pattern.symbol in env:
                c = env[pattern.symbol]
                if target is None or c == target:
                    yield env, c
            elif target is not None:
                if self.terms[target].sort == pattern.sort:
                    yield {**env, pattern.symbol: target}, target
            else:
                for c in self.classes(pattern.sort):
                    yield {**env, pattern.symbol: c}, c
            return
        symbol = pattern.kind, pattern.symbol, pattern.sort
        # Bound argument keys can be used as a direct application lookup.
        args = tuple(self.lookup(t, env) for t in pattern.args)
        if None not in args:
            key = (*symbol, args)
            bucket = self.apps.get(key)
            if bucket:
                c = self.root(next(iter(bucket)))
                if target is None or c == target:
                    yield env, c
            return
        keys = (self.by_symbol[symbol] if target is None else
                {self.app_keys[i] for i in self.members[target] if self.app_keys[i][:3] == symbol})
        for key in sorted(set(keys)):
            if any(a is not None and a != b for a, b in zip(args, key[3])):
                continue
            c = self.root(next(iter(self.apps[key])))
            for match in self.match_args(pattern.args, key[3], env):
                yield match, c

    def match_args(self, patterns, targets, env):
        if not patterns:
            yield env
            return
        for row, _ in self.match(patterns[0], env, targets[0]):
            yield from self.match_args(patterns[1:], targets[1:], row)

    def join(self, atoms, env):
        if not atoms:
            yield env
            return
        first, *rest = atoms
        if first.predicate == "=":
            a, b = first.args
            for row, c in self.match(a, env):
                for match, _ in self.match(b, row, c):
                    yield from self.join(rest, match)
        else:
            columns = tuple(self.lookup(a, env) for a in first.args)
            if None not in columns:
                rows = (columns,) if (first.predicate, columns) in self.relations else ()
            else:
                rows = sorted(self.by_predicate[first.predicate])
            for target in rows:
                if all(a is None or a == b for a, b in zip(columns, target)):
                    for row in self.match_args(first.args, target, env):
                        yield from self.join(rest, row)

    def classes(self, sort):
        return (i for i in sorted(self.members) if self.terms[i].sort == sort)

    def present(self, atom, env):
        args = tuple(self.lookup(t, env) for t in atom.args)
        if None in args:
            return False
        if atom.predicate == "=":
            return args[0] == args[1]
        return (atom.predicate, args) in self.relations

    def covers(self, conclusions, witnesses, names):
        """Test the whole head using live name classes in this graph."""
        live = defaultdict(set)
        for name in names:
            live[name.sort].add(self.class_of(name))
        if any(not live[w.sort] for w in witnesses):
            return False
        return any(all(w.symbol not in row or row[w.symbol] in live[w.sort]
                       for w in witnesses)
                   for row in self.join(conclusions, {}))
