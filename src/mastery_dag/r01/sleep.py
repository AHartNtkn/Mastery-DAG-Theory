"""Restricted R1a Sleep: original orders, interval cuts and one flat definition.

A run may use that definition at any number of disjoint sites. We minimize the
exact tick objective over this family, including its all-raw member.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass, fields, is_dataclass, replace
from heapq import heapify, heappop, heappush
from itertools import combinations
from time import monotonic
import tracemalloc

from .model import Atom, Term, resources
from .primitive import Action, Edge, Handle, InvalidAction, ProbeCache, Read, Wire
from .replay import start, verify
from .skills import Skill, Trial, expansion, match_literal, port_resource, receipts, trials


@dataclass(frozen=True, order=True, slots=True)
class Site:
    run: int
    first: int
    end: int


@dataclass(slots=True)
class OpenCut:
    skill: Skill
    ports: tuple
    imports: tuple


@dataclass(slots=True)
class Sleep:
    library: tuple
    raw_j: int
    j: int
    setup: int
    replay: int
    sites: tuple
    counts: dict
    seconds: float
    peak_bytes: int
    exact: bool

    @property
    def edges(self):
        return tuple((child, parent) for parent, s in enumerate(self.library)
                     for child in s.prerequisites)


def serial(obj):
    if isinstance(obj, tuple):
        return "tuple", tuple(map(serial, obj))
    if is_dataclass(obj):
        return type(obj).__name__, tuple(serial(getattr(obj, f.name))
                                          for f in fields(obj) if f.compare)
    return type(obj).__name__, obj


def color(action):
    op, args = action.op, action.args
    if op in ("law", "form"):
        return op, args[0]
    if op in ("follow", "cong", "subst"):
        return op, args[1]
    return (op,)


class CutRefused(ValueError):
    pass


def open_cut(kernel, site):
    lo, hi = site.first, site.end
    ports, handles, names = [], {}, {}
    imports, imported, wire_ids = [], [], {}
    local_skeletons = {}
    external = set()
    probes = []
    steps = []
    old_handles = {h.id: h for h in kernel.producer if isinstance(h, Handle)}

    def resource(obj, bind=False):
        mapping = handles if isinstance(obj, Handle) else names
        key = obj.id if isinstance(obj, Handle) else obj.symbol
        if key not in mapping:
            if bind and lo <= kernel.producer[obj].event < hi:
                i = sum(k >= 0 for k in mapping.values())
            else:
                i = -1 - len(ports)
                ports.append(obj)
                if isinstance(obj, Handle):
                    external.add(i)
            mapping[key] = i
        i = mapping[key]
        return Handle(i, obj.type) if isinstance(obj, Handle) else Term("name", i, obj.sort)

    def normalize(value):
        if isinstance(value, Handle):
            return resource(value)
        if isinstance(value, Wire):
            if lo <= value.event < hi:
                return Wire(value.event - lo, value.output)
            if value not in wire_ids:
                wire_ids[value] = Wire(-1, len(imports))
                imported.append(value)
                imports.append(normalize(kernel.literal(value)))
            return wire_ids[value]
        if isinstance(value, Term):
            if value.kind == "name":
                return resource(value)
            symbol = resource(old_handles[value.symbol]).id if value.kind == "ptr" else value.symbol
            return Term(value.kind, symbol, value.sort, normalize(value.args))
        if isinstance(value, Atom):
            return Atom(value.predicate, normalize(value.args))
        if isinstance(value, Read):
            label = resource(Term("name", value.label, value.handle.type)).symbol if value.kind == "name" else value.label
            return Read(resource(value.handle), value.kind, label)
        if isinstance(value, Edge):
            return Edge(resource(value.parent), value.index, resource(value.child))
        if isinstance(value, Action):
            return Action(value.op, normalize(value.args))
        if isinstance(value, tuple):
            return tuple(map(normalize, value))
        return value

    for index in range(lo, hi):
        v = kernel.vertices[index]
        action = normalize(v.action)
        for obj in v.outputs:
            if isinstance(obj, (Handle, Term)):
                resource(obj, bind=True)
        out = normalize(v.outputs)
        op = action.op
        if op == "form":
            local_skeletons[out[0].id] = tuple(local_skeletons.get(h.id) for h in action.args[1])
        elif op == "emit":
            local_skeletons[out[0].id] = ()
        elif op == "follow":
            edge = out[0]
            parent = edge.parent.id
            if parent in external:
                probes.append(index - lo)
                external.add(edge.child.id)
            elif local_skeletons.get(parent) is not None:
                local_skeletons[edge.child.id] = local_skeletons[parent][edge.index]
            else:
                raise CutRefused
        elif op == "read":
            handle = out[0].handle.id
            if handle in external:
                probes.append(index - lo)
            elif local_skeletons.get(handle) is None:
                raise CutRefused
        steps.append((action, out))
    types = tuple(("ptr", p.type) if isinstance(p, Handle) else ("name", p.sort) for p in ports)
    return OpenCut(Skill(types, tuple(imports), tuple(steps), tuple(probes)),
                   tuple(ports), tuple(imported))


def lift(left, right, outer_first):
    """Two deterministic anti-unifications. Every answer still needs rigid replay."""
    if (left.ports, left.probes) != (right.ports, right.probes):
        raise CutRefused
    slots = []
    ids = {}

    def abstract(a, b):
        sa, sb = resources(a), resources(b)
        if sa != sb or any(i >= 0 for _, i, _ in sa) or a.sort != b.sort:
            raise CutRefused
        key = a, b
        if key not in ids:
            ids[key] = len(slots)
            slots.append((a.sort, tuple(sorted(sa))))
        return Term("slot", ids[key], a.sort)

    def align(a, b, force_root=False):
        if a == b:
            return a
        if type(a) is not type(b):
            raise CutRefused
        if isinstance(a, Term):
            if a.kind == "name" or b.kind == "name":
                raise CutRefused
            same = (a.kind, a.symbol, a.sort, len(a.args)) == (b.kind, b.symbol, b.sort, len(b.args))
            if (a, b) in ids and not force_root:
                return abstract(a, b)
            if same and (force_root or not outer_first or a.kind == "ptr"):
                return Term(a.kind, a.symbol, a.sort, align(a.args, b.args))
            if force_root:
                raise CutRefused
            return abstract(a, b)
        if isinstance(a, Action):
            if a.op != b.op or len(a.args) != len(b.args):
                raise CutRefused
            return Action(a.op, tuple(align(x, y, a.op == "cong" and i == 0)
                                      for i, (x, y) in enumerate(zip(a.args, b.args))))
        if isinstance(a, Atom) and a.predicate == b.predicate:
            return Atom(a.predicate, align(a.args, b.args))
        if isinstance(a, tuple) and len(a) == len(b):
            return tuple(align(x, y) for x, y in zip(a, b))
        raise CutRefused

    imports = align(left.imports, right.imports)
    steps = align(left.steps, right.steps)
    return Skill(left.ports, imports, steps, left.probes, tuple(slots))


def match_cut(pattern, cut):
    if (pattern.ports, pattern.probes) != (cut.ports, cut.probes):
        return None
    # Local references are kept rigid; the canonical interval numbering agrees.
    all_handles, all_names = {}, {}

    def discover(obj):
        if isinstance(obj, Handle):
            all_handles[obj.id] = obj
        elif isinstance(obj, Term):
            if obj.kind == "name":
                all_names[obj.symbol] = obj
            for t in obj.args:
                discover(t)
        elif isinstance(obj, (Read, Edge, Atom, Action)):
            for field in fields(obj):
                discover(getattr(obj, field.name))
        elif isinstance(obj, tuple):
            for item in obj:
                discover(item)

    discover((cut.imports, cut.steps))
    # A handle used just inside a term has a port even without a Handle operand.
    for i in range(len(pattern.ports)):
        obj = port_resource(i, pattern.ports)
        if isinstance(obj, Handle):
            all_handles[obj.id] = obj
        else:
            all_names[obj.symbol] = obj

    class Identity:
        handles, names = all_handles, all_names

        @staticmethod
        def support(support):
            return frozenset(support)

        @staticmethod
        def map(value):
            return value

    def match(a, b):
        if a == b:
            return True
        if type(a) is not type(b):
            return False
        if isinstance(a, Action):
            return a.op == b.op and match(a.args, b.args)
        if isinstance(a, tuple):
            return len(a) == len(b) and all(match(x, y) for x, y in zip(a, b))
        try:
            return match_literal(a, b, Identity, pattern, slots)
        except KeyError:
            return False

    slots = {}
    if match(pattern.imports, cut.imports) and match(pattern.steps, cut.steps):
        return slots if len(slots) == len(pattern.slots) else None
    return None


def prefix_at(sample, index):
    presentation, request, raw, kernel = sample
    prefix = start(presentation, request, raw)
    for vertex in kernel.vertices[:index]:
        prefix.apply(vertex.action)
    return prefix


def validate(pattern, cut, normalized_terms, sample, site):
    """Rigid symbolic replay, followed by a literal guard and expansion check."""
    prefix = prefix_at(sample, site.first)
    ports = tuple((port_resource(i, pattern.ports), obj) for i, obj in enumerate(cut.ports))
    concrete = Trial(ports, cut.imports, {}, ProbeCache())
    mapping = concrete.mapping()
    terms = {i: mapping.map(t) for i, t in normalized_terms.items()}
    concrete.slots.update(terms)
    try:
        # Guard probes and imported receipt multiplicities must match at the actual site.
        actual = next((t for t in trials(pattern, prefix, tuple(cut.ports), receipts(prefix))
                       if t.ports == ports and t.imports == cut.imports
                       and all(terms[i] == t.slots[i] for i in t.slots)), None)
        if actual is None:
            return False
        proof, _ = expansion(pattern, prefix, actual, terms)
        expected = sample[3].vertices[site.first:site.end]
        if proof.vertices[site.first:] != expected:
            return False
        # Treat parameters as opaque fresh constants. A proof that inspects a slot at
        # a congruence/substitution position then fails ordinary literal replay.
        if pattern.slots:
            symbolic = prefix.fork()
            rigid = {i: Term("fun", f"\x00slot{i}", sort)
                     for i, (sort, _) in enumerate(pattern.slots)}
            functions = symbolic.theory.functions | {t.symbol: ((), t.sort) for t in rigid.values()}
            symbolic.theory = replace(symbolic.theory, functions=functions)
            sm = concrete.mapping(rigid)
            for obj, wire in zip(pattern.imports, cut.imports):
                atom = sm.map(obj)
                if wire.event == -1:
                    source = list(symbolic.sources)
                    source[wire.output] = atom
                    symbolic.sources = tuple(source)
                else:
                    old = symbolic.vertices[wire.event]
                    outputs = list(old.outputs)
                    outputs[wire.output] = atom
                    symbolic.vertices[wire.event] = replace(old, outputs=tuple(outputs))
            expansion(pattern, symbolic, concrete, rigid)
    except (InvalidAction, KeyError):
        return False
    return True


def cover(sites, count, gain):
    """Exact weighted interval scheduling, with R1a's reference tie break."""
    selected = []
    for run in range(count):
        ends = {s.end: s for s in sites if s.run == run}
        scores = [(0, 0, ())]
        for i in range(1, max(ends, default=0) + 1):
            best = scores[-1]
            s = ends.get(i)
            if s is not None:
                cost, refs, choices = scores[s.first]
                option = cost - gain, refs + 1, choices + (s,)
                best = min(best, option)
            scores.append(best)
        selected.extend(scores[-1][2])
    return tuple(selected)


def sleep(corpus, seconds=120, memory=False):
    if memory:
        tracemalloc.start()
    begin = monotonic()
    deadline = begin + seconds
    counts = Counter()
    samples = []
    raw = 0

    def checkpoint():
        if monotonic() >= deadline:
            raise TimeoutError

    try:
        groups = defaultdict(list)
        for p, q, data, cert in corpus:
            checkpoint()
            kernel, _ = verify(p, q, data, cert)
            run = len(samples)
            samples.append((p, q, data, kernel))
            n = len(kernel.vertices)
            raw += 16 * n
            counts["variants"] += 1
            counts["interval_cuts"] += n * (n + 1) // 2
            colors = tuple(color(v.action) for v in kernel.vertices)
            for i in range(n):
                for j in range(i + 1, n + 1):
                    groups[colors[i:j]].append(Site(run, i, j))
        best = (raw, 0, (), ())
        winner = None
        catalogue = []
        for group in groups.values():
            checkpoint()
            if len(group) < 2:
                continue
            if not any(a.run != b.run or a.end <= b.first or b.end <= a.first
                       for a, b in combinations(group, 2)):
                continue
            counts["recurrent_skeleton_cuts"] += len(group)
            opened = {}
            for site in group:
                try:
                    opened[site] = open_cut(samples[site.run][3], site)
                except CutRefused:
                    counts["opaque_copy_rejections"] += 1
            patterns = {c.skill for c in opened.values()}
            distinct = sorted(patterns, key=serial)
            for left, right in combinations(distinct, 2):
                for outer in (False, True):
                    counts["lift_attempts"] += 1
                    try:
                        patterns.add(lift(left, right, outer))
                    except CutRefused:
                        pass
            counts["structural_patterns"] += len(patterns)
            counts["open_cuts"] += len(opened)
            for pattern in sorted(patterns, key=serial):
                checkpoint()
                sites = {}
                for site, cut in opened.items():
                    terms = match_cut(pattern, cut.skill)
                    if terms is not None:
                        sites[site] = terms
                m = len(pattern.steps)
                price = 25 + pattern.p + pattern.g
                if price >= 16 * m or len(sites) < 2:
                    continue
                chosen = cover(sites, len(samples), 16 * m - price)
                if len(chosen) < 2:
                    continue
                counts["doubly_used_patterns"] += 1
                setup = 16 * (1 + m)
                score = raw + setup - len(chosen) * (16 * m - price)
                if (score, len(chosen)) <= best[:2]:
                    catalogue.append(((score, len(chosen), serial(pattern), chosen),
                                      len(catalogue), pattern, setup, opened, sites))
        heapify(catalogue)
        while catalogue:
            key, ordinal, skill, setup, cuts, bindings = heappop(catalogue)
            checkpoint()
            if key >= best:
                break
            counts["plans_replay_checked"] += 1
            invalid = {s for s in key[3]
                       if not validate(skill, cuts[s], bindings[s], samples[s.run], s)}
            if not invalid:
                best = key
                winner = skill, setup
                break
            counts["plans_rejected"] += 1
            bindings = {s: terms for s, terms in bindings.items() if s not in invalid}
            gain = 16 * len(skill.steps) - 25 - skill.p - skill.g
            chosen = cover(bindings, len(samples), gain)
            if len(chosen) >= 2:
                score = raw + setup - len(chosen) * gain
                heappush(catalogue, ((score, len(chosen), key[2], chosen),
                                     ordinal, skill, setup, cuts, bindings))
        peak = tracemalloc.get_traced_memory()[1] if memory else 0
        return Sleep((winner[0],) if winner else (), raw, best[0], winner[1] if winner else 0,
                     best[0] - (winner[1] if winner else 0), best[3], dict(counts),
                     monotonic() - begin, peak, True)
    except TimeoutError:
        peak = tracemalloc.get_traced_memory()[1] if memory else 0
        return Sleep((), raw, raw, 0, raw, (), dict(counts), monotonic() - begin, peak, False)
    finally:
        if memory:
            tracemalloc.stop()
