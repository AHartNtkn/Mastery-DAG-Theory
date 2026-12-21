"""R1a open literal graphs, private guards and R1b anchored dispatch."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import permutations, product

from .model import Atom, Term, definition, resources, subterms, var
from .primitive import Action, Edge, Handle, InvalidAction, ProbeCache, Read, Wire, require


@dataclass(frozen=True, slots=True)
class Skill:
    ports: tuple[tuple[str, str], ...]
    imports: tuple
    steps: tuple[tuple[Action, tuple], ...]
    probes: tuple[int, ...]
    slots: tuple[tuple[str, tuple], ...] = ()
    # (expanded offset, callee ID, actual ports, import wires, term arguments).
    # Expanded steps are the checked execution order consumed by Wake.
    calls: tuple = ()

    @property
    def prerequisites(self):
        return tuple(sorted({callee for _, callee, _, _, _ in self.calls}))

    @property
    def p(self):
        return len(self.ports) + len(self.slots)

    @property
    def g(self):
        return len(self.imports) + len(self.probes)

    @property
    def bucket(self):
        return tuple(sorted(self.ports))


def port_resource(port, types):
    kind, type_ = types[port]
    return Handle(-1 - port, type_) if kind == "ptr" else Term("name", -1 - port, type_)


class Substitution:
    def __init__(self, ports=(), slots=None):
        self.handles = {i.id: v for i, v in ports if isinstance(i, Handle)}
        self.names = {i.symbol: v for i, v in ports if isinstance(i, Term)}
        self.wires = {}
        self.slots = {} if slots is None else slots.copy()
        self._terms = {}

    def set_slots(self, slots):
        self.slots = slots
        self._terms.clear()

    def map(self, value):
        if isinstance(value, Term):
            if value.kind == "slot":
                return self.slots[value.symbol]
            if value.kind == "name":
                return self.names[value.symbol]
            if value not in self._terms:
                symbol = self.handles[value.symbol].id if value.kind == "ptr" else value.symbol
                self._terms[value] = Term(value.kind, symbol, value.sort, self.map(value.args))
            return self._terms[value]
        if isinstance(value, Handle):
            return self.handles[value.id]
        if isinstance(value, Atom):
            return Atom(value.predicate, self.map(value.args))
        if isinstance(value, Read):
            label = self.names[value.label].symbol if value.kind == "name" else value.label
            return Read(self.map(value.handle), value.kind, label)
        if isinstance(value, Edge):
            return Edge(self.map(value.parent), value.index, self.map(value.child))
        if isinstance(value, Action):
            return Action(value.op, self.map(value.args))
        if isinstance(value, Wire):
            return self.wires[value]
        if isinstance(value, tuple):
            return tuple(self.map(v) for v in value)
        return value

    def bind(self, expected, actual):
        mapping = None
        if isinstance(expected, Handle):
            require(isinstance(actual, Handle) and actual.type == expected.type, "handle type")
            mapping, key = self.handles, expected.id
        elif isinstance(expected, Term) and expected.kind == "name":
            require(isinstance(actual, Term) and actual.kind == "name" and
                    actual.sort == expected.sort, "name type")
            mapping, key = self.names, expected.symbol
        if mapping is not None:
            if key not in mapping:
                require(actual not in mapping.values(), "distinct resources identified")
                mapping[key] = actual
            require(mapping[key] == actual, "same resource split")

    def support(self, support):
        return frozenset((kind, self.handles[id_].id if kind == "ptr" else self.names[id_].symbol,
                          sort) for kind, id_, sort in support)


def apply_step(kernel, mapping, i, step):
    action, expected = step
    vertex = kernel.apply(mapping.map(action))
    require(len(expected) == len(vertex.outputs), "skill result arity")
    for lhs, rhs in zip(expected, vertex.outputs):
        mapping.bind(lhs, rhs)
    require(mapping.map(expected) == vertex.outputs, "skill result differs")
    for j in range(len(expected)):
        mapping.wires[Wire(i, j)] = Wire(len(kernel.vertices) - 1, j)
    return vertex


@dataclass(slots=True)
class Trial:
    ports: tuple
    imports: tuple
    slots: dict
    probe_cache: ProbeCache

    def mapping(self, terms=None):
        result = Substitution(self.ports, self.slots if terms is None else terms)
        result.wires.update((Wire(-1, i), w) for i, w in enumerate(self.imports))
        return result


def writable(kernel, focus):
    """Exact finite (sort, support) closure at the supplied focus."""
    pairs = defaultdict(set)
    pointers = []
    for obj in focus:
        if isinstance(obj, Handle):
            type_ = kernel.representation.types[obj.type]
            r = frozenset({("ptr", obj.id, type_.value)})
            if type_.hole is None:
                pairs[type_.value].add(r)
            else:
                pointers.append((type_, r))
        else:
            pairs[obj.sort].add(resources(obj))
    while True:
        before = sum(map(len, pairs.values()))
        for args, result in kernel.theory.functions.values():
            pairs[result].update(frozenset().union(*combination)
                                 for combination in product(*(tuple(pairs[a]) for a in args)))
        for type_, support in pointers:
            pairs[type_.value].update(r | support for r in tuple(pairs[type_.hole]))
        if before == sum(map(len, pairs.values())):
            return pairs


def kind(obj):
    return ("ptr", obj.type) if isinstance(obj, Handle) else ("name", obj.sort)


def object_key(obj):
    return (*kind(obj), obj.id if isinstance(obj, Handle) else obj.symbol)


def receipts(kernel):
    result = defaultdict(list)

    def add(obj, wire):
        result[type(obj), getattr(obj, "predicate", None)].append((wire, obj))
        result[obj].append((wire, obj))

    for i, obj in enumerate(kernel.sources):
        add(obj, Wire(-1, i))
    for index, vertex in enumerate(kernel.vertices):
        for i, obj in enumerate(vertex.outputs):
            add(obj, Wire(index, i))
    return result


def match_literal(expected, actual, mapping, skill, slots):
    if type(expected) is not type(actual):
        return False
    if isinstance(expected, Term):
        if expected.kind == "slot":
            sort, support = skill.slots[expected.symbol]
            if sort != actual.sort or mapping.support(support) != resources(actual):
                return False
            return slots.setdefault(expected.symbol, actual) == actual
        if expected.kind != actual.kind or expected.sort != actual.sort:
            return False
        if expected.kind == "name":
            return mapping.names[expected.symbol] == actual
        symbol = mapping.handles[expected.symbol].id if expected.kind == "ptr" else expected.symbol
        return symbol == actual.symbol and match_literal(expected.args, actual.args, mapping, skill, slots)
    if isinstance(expected, Atom):
        return expected.predicate == actual.predicate and match_literal(
            expected.args, actual.args, mapping, skill, slots)
    if isinstance(expected, tuple):
        return len(expected) == len(actual) and all(match_literal(a, b, mapping, skill, slots)
                                                    for a, b in zip(expected, actual))
    return mapping.map(expected) == actual


def trials(skill, kernel, focus, prefix, checkpoint=lambda: None, *, record=None):
    if tuple(sorted(map(kind, focus))) != skill.bucket:
        return
    available = None

    def imported(mapping, index, selected, slots):
        if index == len(skill.imports):
            yield selected, slots
            return
        literal = skill.imports[index]
        mapping.set_slots(slots)
        try:
            key = mapping.map(literal)
        except KeyError:
            key = type(literal), getattr(literal, "predicate", None)
        if record is not None:
            record("receipt_lookup")
        for wire, obj in prefix.get(key, ()):
            if record is not None:
                record("receipt_trial")
            if wire in selected:
                continue
            bound = slots.copy()
            if match_literal(literal, obj, mapping, skill, bound):
                yield from imported(mapping, index + 1, selected + (wire,), bound)

    for injection in permutations(focus):
        checkpoint()
        if tuple(map(kind, injection)) != skill.ports:
            continue
        if record is not None:
            record("bijection")
        ports = tuple((port_resource(i, skill.ports), obj) for i, obj in enumerate(injection))
        for imports, slots in imported(Substitution(ports), 0, (), {}):
            trial = Trial(ports, imports, slots, ProbeCache())
            mapping = trial.mapping()
            unbound = [i for i in range(len(skill.slots)) if i not in slots]
            if unbound and available is None:
                available = writable(kernel, focus)
            if any(mapping.support(skill.slots[i][1]) not in available[skill.slots[i][0]]
                   for i in unbound):
                continue
            if not skill.probes:
                yield trial
                continue
            private = kernel.fork(trial.probe_cache)
            try:
                for i in skill.probes:
                    if record is not None:
                        record("probe")
                    apply_step(private, mapping, i, skill.steps[i])
            except (InvalidAction, KeyError):
                continue
            yield trial


def expansion(skill, kernel, trial, terms):
    private = kernel.fork(trial.probe_cache.fork())
    mapping = trial.mapping(terms)
    for i, step in enumerate(skill.steps):
        apply_step(private, mapping, i, step)
    return private, mapping


def anchors(skill):
    def eligible(t):
        nodes = tuple(subterms(t))
        return t.kind != "slot" and any(u.kind == "slot" for u in nodes) and not any(
            u.kind in ("name", "ptr") and u.symbol >= 0 for u in nodes)

    atoms = list(a for a in skill.imports if isinstance(a, Atom))
    for action, outputs in skill.steps:
        atoms.extend(a for a in outputs if isinstance(a, Atom) and a.predicate == "=")
        if action.op == "law":
            for w in action.args[2]:
                if w.event >= 0:
                    literal = skill.steps[w.event][1][w.output]
                    if isinstance(literal, Atom):
                        atoms.append(literal)
    return sorted({t for a in atoms for t in a.args if eligible(t)})


def convert(term, mapping, unbound):
    if term.kind == "slot" and term.symbol in unbound:
        return var(term.symbol, term.sort)
    if term.kind in ("slot", "name"):
        return mapping.map(term)
    symbol = mapping.handles[term.symbol].id if term.kind == "ptr" else term.symbol
    return Term(term.kind, symbol, term.sort, tuple(convert(t, mapping, unbound) for t in term.args))


def dispatch_bindings(skill, graph, trial):
    unbound = set(range(len(skill.slots))) - trial.slots.keys()
    if not unbound:
        yield trial.slots
        return
    mapping = trial.mapping()
    tables = set()
    for t in anchors(skill):
        pattern = convert(t, mapping, unbound)
        if not any(u.kind == "var" for u in subterms(pattern)):
            continue
        for row, _ in graph.match(pattern, {}):
            tables.add(tuple(sorted(row.items())))
    pending = sorted(tables, reverse=True)
    seen = set(tables)
    while pending:
        row = pending.pop()
        assigned = dict(row)
        if assigned.keys() == unbound:
            terms = trial.slots.copy()
            for i, c in row:
                term = graph.representative(c, mapping.support(skill.slots[i][1]))
                if term is None or term.sort != skill.slots[i][0]:
                    break
                terms[i] = term
            else:
                yield terms
            continue
        for other in sorted(tables):
            columns = dict(other)
            common = columns.keys() & assigned.keys()
            if (common and columns.keys() - assigned.keys()
                    and all(columns[i] == assigned[i] for i in common)):
                combined = tuple(sorted((assigned | columns).items()))
                if combined not in seen:
                    seen.add(combined)
                    pending.append(combined)


def score(skill, mapping, graph):
    count = 0
    for _, outputs in skill.steps:
        for obj in outputs:
            if isinstance(obj, Atom) and obj.predicate == "=":
                for term in obj.args:
                    if any(t.kind in ("name", "ptr") and t.symbol >= 0 for t in subterms(term)):
                        continue
                    if graph.lookup(mapping.map(term)) is not None:
                        count += 1
    return count


def novelty(wake, new):
    for vertex in new:
        for obj in vertex.outputs:
            if isinstance(obj, Term) and obj.kind == "name":
                return True
            if isinstance(obj, Read) and obj.handle not in wake.reads:
                return True
            if isinstance(obj, Edge) and (obj.parent, obj.index) not in wake.edges:
                return True
            if isinstance(obj, Atom):
                if vertex.action.op == "define" and obj.args[0] not in wake.definitions:
                    return True
                if not wake.graph.present(obj, {}):
                    return True
    return False


def existential_effect(kernel, vertices):
    """Translate the public conclusions into a comparison pattern at entry."""
    constructions, copies = {}, {}
    names = tuple(obj for vertex in vertices for obj in vertex.outputs
                  if isinstance(obj, Term) and obj.kind == "name")
    variables = {name: var(i, name.sort) for i, name in enumerate(names)}

    def original(handle):
        while handle in copies:
            handle = copies[handle]
        return handle

    for vertex in vertices:
        action = vertex.action
        if action.op in ("form", "emit"):
            constructions[vertex.outputs[0]] = action
        elif action.op == "follow":
            edge = vertex.outputs[0]
            origin = constructions.get(original(edge.parent))
            if origin is not None and origin.op == "form":
                copies[edge.child] = origin.args[1][edge.index]

    @cache
    def comparison(term):
        if term.kind == "name":
            return variables.get(term, term)
        args = tuple(comparison(t) for t in term.args)
        if term.kind != "ptr":
            return Term(term.kind, term.symbol, term.sort, args)
        handle = original(kernel.handles[term.symbol])
        action = constructions.get(handle)
        if action is None:
            return Term("ptr", handle.id, term.sort, args)
        if action.op == "emit":
            return comparison(action.args[0])
        label, children = action.args
        representation = kernel.representation
        body = definition(representation.constructors[label].body,
                          tuple((h.id, representation.types[h.type].value) for h in children),
                          args[0] if args else None)
        return comparison(body)

    conclusions = {}
    for vertex in vertices:
        binder = any(obj in variables for obj in vertex.outputs if isinstance(obj, Term))
        for obj in vertex.outputs:
            if isinstance(obj, Atom):
                args = tuple(comparison(t) for t in obj.args)
                if binder or any(t.kind == "var" for a in args for t in subterms(a)):
                    conclusions[Atom(obj.predicate, args)] = None
    return tuple(conclusions), tuple(variables.values())


@dataclass(slots=True)
class Candidate:
    rank: tuple
    key: tuple
    imports: tuple
    private: object
    attempt: int
    hits: set


class Dispatch:
    def __init__(self, wake):
        self.wake = wake
        self.buckets = defaultdict(list)
        self.tiers = {}
        for i, skill in enumerate(wake.library):
            tier = int(any(action.op == "law" and wake.presentation.theory.laws[action.args[0]].witnesses
                           for action, _ in skill.steps))
            self.buckets[skill.bucket].append((i, skill, tier))
            self.tiers.setdefault(skill.bucket, set()).add(tier)
        self.max_arity = max(map(len, self.buckets), default=0)
        self.handle_arities = tuple(sorted({
            len(bucket) for bucket in self.buckets
            if len(bucket) > 1 and all(kind_ == "ptr" for kind_, _ in bucket)
        }))
        self.pending = ({}, {})
        self.prefix = None
        self.prefix_size = -1

    def enqueue(self, focus, source):
        bucket = tuple(map(kind, focus))
        for tier in self.tiers.get(bucket, ()):
            self.pending[tier].setdefault(focus, source)

    def compatible(self, focus, tier):
        return tier in self.tiers.get(tuple(map(kind, focus)), ())

    def scan(self, tier):
        return sorted(self.pending[tier], key=lambda focus: tuple(map(object_key, focus)))

    def select(self, focus, tier, required_hits=None, source=None):
        wake = self.wake
        wake.checkpoint()
        pending_source = self.pending[tier].pop(focus, None)
        source = (source, pending_source) if source is not None else pending_source
        compatible = self.buckets[tuple(map(kind, focus))]
        wake.ledger.debit("focus", 24 + sum(s.p + s.g for _, s, _ in compatible),
                          (tier, focus, source))
        first = len(wake.kernel.vertices)
        if self.prefix_size != first:
            self.prefix = receipts(wake.kernel)
            self.prefix_size = first
        passed = [(i, skill, skill_tier, tuple(trials(skill, wake.kernel, focus, self.prefix,
                                                     wake.checkpoint)))
                  for i, skill, skill_tier in compatible]
        passing_ids = tuple(i for i, _, _, matches in passed if matches)
        wake.ledger.debit("guards", len(passing_ids), (tier, focus))
        token = len(wake.attempts)
        wake.attempts.append((tier, focus, source, tuple(i for i, _, _ in compatible),
                              passing_ids, None))
        eligible = set()
        candidates = []
        for i, skill, skill_tier, matches in passed:
            if skill_tier != tier:
                continue
            for trial in matches:
                for terms in dispatch_bindings(skill, wake.graph, trial):
                    wake.checkpoint()
                    binding = tuple(v for _, v in trial.ports), tuple(sorted(terms.items()))
                    call_key = i, binding
                    if call_key in wake.executed or call_key in eligible:
                        continue
                    private, _ = expansion(skill, wake.kernel, trial, terms)
                    new = private.vertices[first:]
                    depths = tuple(v.depth for v in new if v.action.op == "law"
                                   and private.theory.laws[v.action.args[0]].witnesses)
                    if any(depth > 2 for depth in depths):
                        wake.depth_skip(tier, call_key, trial.imports, depths)
                        continue
                    hits = set()
                    if tier == 1:
                        conclusions, witnesses = existential_effect(private, new)
                        if wake.graph.covers(conclusions, witnesses, wake.names):
                            continue
                        hits = wake.paid_chart.goal_hits(conclusions, witnesses)
                        if required_hits is not None and not hits.intersection(required_hits):
                            continue
                    elif len(trial.slots) == len(skill.slots) and not novelty(wake, new):
                        continue
                    rank = (not hits, -score(skill, trial.mapping(terms), wake.graph), -len(new), i,
                            tuple(map(object_key, binding[0])), binding[1])
                    eligible.add(call_key)
                    candidates.append(Candidate(rank, call_key, trial.imports, private, token, hits))
        return wake.choose_dispatch(candidates) if candidates else None

    def replay(self, candidate):
        wake = self.wake
        wake.executed.add(candidate.key)
        attempt = wake.attempts[candidate.attempt]
        wake.attempts[candidate.attempt] = (*attempt[:-1], (candidate.key, candidate.imports))
        private = candidate.private
        private.clear_probe_cache()
        indices = tuple(range(len(wake.kernel.vertices), len(private.vertices)))
        wake.kernel = private
        wake.calls.append((candidate.key, indices))
        for idx in indices:
            vertex = private.vertices[idx]
            wake.expanded[vertex.action.op] += 1
            wake.index_vertex(idx, vertex)
        wake.graph.rebuild()
        for idx in indices:
            action = private.vertices[idx].action
            if action.op == "law":
                law, terms, _ = action.args
                declared = wake.presentation.theory.laws[law]
                order, directions = wake.law_orders[law]
                env = {v.symbol: wake.graph.class_of(t) for v, t in zip(declared.universals, terms)}
                for direction in directions or (None,):
                    wake.fire_key(law, direction, tuple(env[v] for v in order))
        wake.refresh_fired()
