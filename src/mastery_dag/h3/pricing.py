"""Replay, structural catalogue and full-corpus slot-constrained pricing."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pickle import dumps, loads
from fractions import Fraction

from ..h1 import run
from ..h1.syntax import require
from ..h2.model import prompt_key
from .exact import Sums
from .trace import Ownership, Records, Sites, Trace, pack, unpack


FULL = "full"


def vertex_order(vertex):
    skill, threshold = vertex
    return skill, (1, 0) if threshold == FULL else (0, threshold)


def ordered(vertices):
    return tuple(sorted(vertices, key=vertex_order))


@dataclass(frozen=True)
class Lesson:
    required: bool
    exercises: tuple
    descriptions: frozenset
    exposure: frozenset


class Image:
    def __init__(self, problem, blob, check, raw):
        self.blob = blob
        self.p = problem.parameters
        self.check = check
        self.a = Sums(self.p.alpha, check)
        lib = problem.admit(blob)
        self.sites = sites = Sites(lib)
        self.records = Records()
        self.prompts = {}
        self.meters = []
        self.names = set()
        self.modes = set()
        indices = {}
        for t, task in enumerate(problem.tasks):
            for r, row in enumerate(task.rows):
                check()
                outcome = run(lib, row.prompt, profile=problem.profile, trace_events=True)
                require(outcome.status == "success" and row.accepts(outcome.output),
                        f"pool occurrence {(t, r)} failed full replay ({outcome.status})")
                self.prompts[t, r] = prompt_key(row.prompt)
                self.meters.append((outcome.ticks, outcome.peak_paper))
                self.modes.update(("def", inv.definition, inv.mask) for inv in outcome.invocations)
                for event in outcome.events:
                    name, table, _ = sites.syntax[event.site]
                    self.names.add("ROW" if event.kind == "row" else name)
                    if table is not None:
                        self.modes.add(("table", table, event.mask))
                if raw:
                    trace = Trace(outcome.invocations, outcome.events, outcome.ticks, outcome.peak_paper)
                    self.records[t, r] = dumps(trace)
                else:
                    self.records[t, r] = pack(outcome, sites, indices)
        self.dictionary = tuple(sorted(indices))
        if not raw:
            previous = tuple(sorted(indices, key=indices.get))
            indices = {site: i for i, site in enumerate(self.dictionary)}
            canonical = Records()
            for where, record in self.records.items():
                check()
                canonical[where] = pack(unpack(record, sites, previous), sites, indices)
            self.records.close()
            self.records = canonical
        self.meters = tuple(self.meters)
        self.deployment = self.p.c_B * len(blob) + self.p.c_T * sum(t for t, _ in self.meters)
        self.deployment += self.p.c_P * max(p for _, p in self.meters)
        self.raw = raw
        self.ownership = lru_cache(maxsize=8)(self.ownership)
        self.workload = lru_cache(maxsize=256)(self.workload)
        self.evaluate = lru_cache(maxsize=4096)(self.evaluate)
        self.cached_load = lru_cache(maxsize=8192)(self.cached_load)

    def trace(self, where):
        record = self.records[where]
        return loads(record) if self.raw else unpack(record, self.sites, self.dictionary)

    def ownership(self, where):
        return Ownership(self.trace(where), self.sites, raw=self.raw)

    def capkey(self, mode, shape):
        return self.sites.structural_mode(mode) if shape == 3 else (mode[0], mode[-1])

    def catalogue(self, weights, caps, shape):
        self.weights = weights
        self.caps = {mode: caps[self.capkey(mode, shape)] for mode in self.modes}
        groups = defaultdict(list)
        metadata = {}
        for where in self.records:
            self.check()
            own = self.ownership(where)
            entry = own.modes[0]
            exposure = [set() for _ in own.modes]
            positive = [False] * len(own.modes)
            for node, _, name, evidence in own.events:
                if self.raw:
                    # Independent raw event restriction by original parent links.
                    while node is not None:
                        if evidence:
                            exposure[node].add(evidence)
                        positive[node] |= bool(weights[name])
                        node = own.parents[node]
                else:
                    if evidence:
                        exposure[node].add(evidence)
                    positive[node] |= bool(weights[name])
            if not self.raw:
                for node in reversed(range(1, len(own.modes))):
                    parent = own.parents[node]
                    exposure[parent].update(exposure[node])
                    positive[parent] |= positive[node]
            for node, mode in enumerate(own.modes):
                if node and mode == entry:
                    continue
                witness = (*where, "def", node) if node < own.n else (*where, "table", node - own.n)
                skill = mode if node else ("task", where[0])
                groups[skill].append(witness)
                metadata[witness] = (own.depths[node], self.prompts[where], positive[node],
                                     own.descriptions[node], frozenset(exposure[node]))

        def supported(exercises):
            return (any(metadata[x][2] for x in exercises) and
                    len({metadata[x][1] for x in exercises}) >= 2)

        self.lessons = lessons = {}
        for skill, exercises in groups.items():
            required = skill[0] == "task"
            if not required and not any(metadata[x][2] for x in exercises):
                continue

            def add(threshold, members, obligation=False):
                lessons[skill, threshold] = Lesson(
                    obligation, tuple(members), frozenset(metadata[x][3] for x in members),
                    frozenset().union(*(metadata[x][4] for x in members)))

            if skill[0] != "table":
                threshold, kept = 0, set()
                maximum = max(metadata[x][0] for x in exercises)
                while threshold < maximum:
                    prefix = [x for x in exercises if metadata[x][0] <= threshold]
                    outside = [x for x in exercises if metadata[x][0] > threshold]
                    if supported([x for x in prefix if x not in kept]) and supported(outside):
                        add(threshold, prefix)
                        kept = set(prefix)
                    threshold = 2 * threshold + 1
            add(FULL, exercises, required)
        self.vertices = ordered(lessons)

    def root(self, witness):
        task, row, kind, index = witness
        own = self.ownership((task, row))
        return own, index if kind == "def" else own.n + index

    def workload(self, witness):
        own, root = self.root(witness)
        members, events = own.restrict(root)
        ranks = Counter()
        local = defaultdict(list)
        evidence = defaultdict(lambda: defaultdict(list))
        for node, event_class, name, key in events:
            ranks[event_class] += 1
            weight = self.weights[name]
            if weight:
                term = ranks[event_class], weight
                local[node].append(term)
                if key is not None:
                    evidence[node][key].append(term)
        totals = {}
        for node in reversed(members):
            totals[node] = self.a.add(self.a.ranks(local[node]),
                                      *(totals[c] for c in own.children[node]))
        return own, root, members, totals, evidence

    def evaluate(self, witness, descriptions, exposure):
        self.check()
        own, root, members, totals, evidence = self.workload(witness)
        if self.p.rho == 1 or not (descriptions or exposure):
            return totals[root]
        automatic = set()
        offers = {}
        count = Counter()
        for node in members:
            mode = own.modes[node]
            if not self.caps[mode]:
                continue
            if own.descriptions[node] in descriptions and totals[node]:
                automatic.add(node)
                offer = totals[node]
            else:
                offer = self.a.ranks(term for key, terms in evidence[node].items()
                                     if key in exposure for term in terms)
                if mode[0] == "def":
                    offer = self.a.scale(offer, Fraction(1, 2))
            if offer:
                offers[node] = offer
                count[mode] += 1
        binding = sorted(m for m, n in count.items() if n > self.caps[m])
        coordinates = {m: i for i, m in enumerate(binding)}
        limits = tuple(self.caps[m] for m in binding)
        zero = (0,) * len(binding)
        if not binding:
            best = {}
            for node in reversed(members):
                best[node] = (offers[node] if node in automatic else
                              self.a.add(offers.get(node, ()), *(best[c] for c in own.children[node])))
        else:
            states = {}
            subtree_counts = {}
            for node in reversed(members):
                self.check()
                merged = {zero: ()}
                active = Counter()
                for child in own.children[node]:
                    active.update(subtree_counts.pop(child))
                    choices = {}
                    for x, a in merged.items():
                        for y, b in states[child].items():
                            use = tuple(i + j for i, j in zip(x, y))
                            if all(i <= cap for i, cap in zip(use, limits)):
                                self.keep(choices, use, self.a.add(a, b))
                    merged = self.pareto(choices)
                    del states[child]
                if node in offers:
                    mode = own.modes[node]
                    active[mode] += 1
                    index = coordinates.get(mode)
                    for use, saving in ((zero, ()),) if node in automatic else tuple(merged.items()):
                        if index is None or use[index] < limits[index]:
                            spent = use if index is None else (
                                *use[:index], use[index] + 1, *use[index + 1:])
                            self.keep(merged, spent, self.a.add(saving, offers[node]))
                finished = tuple(active[m] == count[m] for m in binding)
                choices = {}
                for use, saving in merged.items():
                    self.keep(choices, tuple(0 if done else i for done, i in zip(finished, use)),
                              saving)
                states[node] = self.pareto(choices)
                subtree_counts[node] = active
            best = {root: states[root][zero]}
        return self.a.sub(totals[root], self.a.scale(best[root], 1 - self.p.rho))

    def keep(self, choices, count, saving):
        if count not in choices or self.a.cmp(saving, choices[count]) > 0:
            choices[count] = saving

    def pareto(self, choices):
        result = {}
        for used, saving in sorted(choices.items()):
            if not any(all(a <= b for a, b in zip(other, used)) and self.a.cmp(value, saving) >= 0
                       for other, value in result.items()):
                result[used] = saving
        return result

    def loads(self, vertex, prepared):
        descriptions = frozenset().union(*(self.lessons[u].descriptions for u in prepared))
        exposure = frozenset().union(*(self.lessons[u].exposure for u in prepared))
        for witness in self.lessons[vertex].exercises:
            yield self.evaluate(witness, descriptions, exposure), witness

    def load(self, vertex, prepared=frozenset()):
        if hasattr(self, "offers"):
            prepared = prepared & (self.offers[vertex] | {vertex})
        return self.cached_load(vertex, prepared)

    def cached_load(self, vertex, prepared):
        value = None
        for load, witness in self.loads(vertex, prepared):
            if value is None or self.a.cmp(load, value[0]) > 0:
                value = load, witness
        return value

    def components(self):
        grantors = defaultdict(set)
        for vertex, lesson in self.lessons.items():
            for key in lesson.descriptions | lesson.exposure:
                grantors[key].add(vertex)
        neighbors = {v: set() for v in self.vertices}
        self.offers = {}
        families = defaultdict(set)
        for v in self.vertices:
            families[v[0]].add(v)
            incoming = set()
            if self.p.rho < 1:
                for witness in self.lessons[v].exercises:
                    own, _, members, totals, evidence = self.workload(witness)
                    for node in members:
                        if self.caps[own.modes[node]] and totals[node]:
                            incoming.update(grantors[own.descriptions[node]])
                            for key in evidence[node]:
                                incoming.update(grantors[key])
            incoming.discard(v)
            self.offers[v] = frozenset(incoming)
            for u in incoming:
                neighbors[v].add(u)
                neighbors[u].add(v)
        seen = set()
        components = []
        for v in self.vertices:
            if v in seen:
                continue
            group, pending = set(), [v]
            while pending:
                u = pending.pop()
                if u not in group:
                    group.add(u)
                    pending.extend(neighbors[u] | families[u[0]])
            seen.update(group)
            if any(self.lessons[u].required for u in group):
                components.append(ordered(group))
        return tuple(components)


def replay(problem, check, *, raw):
    images = []
    for index, blob in enumerate(problem.pool):
        try:
            images.append(Image(problem, blob, check, raw))
        except (ValueError, IndexError, TypeError) as error:
            raise ValueError(f"invalid H3 pool member {index}: {error}") from error
    p = problem.parameters
    names = set().union(*(image.names for image in images))
    weights = dict(p.w_j) if isinstance(p.w_j, tuple) else dict.fromkeys(names, p.w_j)
    require(names <= weights.keys(), "weight policy misses observed event names")
    caps = dict(p.auto_cap) if isinstance(p.auto_cap, tuple) else {}
    shape = len(next(iter(caps))) if caps else 2
    default = 0 if isinstance(p.auto_cap, tuple) else p.auto_cap
    for image in images:
        for mode in image.modes:
            caps.setdefault(image.capkey(mode, shape), default)
    for image in images:
        image.catalogue(weights, caps, shape)
    return images, problem.manifest(weights, caps)
