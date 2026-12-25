"""Replay, structural catalogue and full-corpus slot-constrained pricing."""

from collections import Counter, OrderedDict, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction
from sys import getsizeof

from ..h1 import run as run_h1
from ..i1.runtime import run as run_i1
from ..i1.pricing import DEFAULT_WEIGHTS
from ..h1.syntax import require
from ..h2.model import prompt_key
from .exact import Sums, phase
from .trace import Ownership, Sites, set_bits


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


class PricingCache:
    """Byte-bounded cache shared by the images of a single replay."""

    def __init__(self):
        self.entries = OrderedDict()
        self.remaining = 8 * 1024**2

    @staticmethod
    def size(value):
        size = getsizeof(value)
        if isinstance(value, (tuple, frozenset)):
            size += sum(map(PricingCache.size, value))
        if isinstance(value, Fraction):
            size += getsizeof(value.numerator) + getsizeof(value.denominator)
        return size

    def get(self, key):
        entry = self.entries.get(key)
        if entry is None:
            return None
        self.entries.move_to_end(key)
        return entry[0]

    def put(self, key, value):
        size = self.size(key) + self.size(value) + 160
        if size > 8 * 1024**2:
            return
        while size > self.remaining:
            _, (_, evicted) = self.entries.popitem(last=False)
            self.remaining += evicted
        self.entries[key] = value, size
        self.remaining -= size


class Image:
    def __init__(self, problem, blob, check, prompts, pricing_cache):
        self.blob = blob
        self.p = problem.parameters
        self.check = check
        self.a = Sums(self.p.alpha, check)
        self.stats = getattr(getattr(check, "__self__", None), "stats", Counter())
        self.pricing_cache = pricing_cache
        self.pricing_id = object()
        with phase(check, "admission"):
            lib = problem.admit(blob)
            self.sites = Sites(lib, problem)
        run = run_i1 if self.sites.semantic else run_h1
        self.prompts = prompts
        self.records = {}
        self.record_keys = {}
        self.meters = []
        self.names = set()
        self.modes = set()
        distinct = {}
        self.ownership_record = lru_cache(maxsize=16)(self.ownership_record)
        self.workload_record = lru_cache(maxsize=128)(self.workload_record)
        for t, task in enumerate(problem.tasks):
            for r, row in enumerate(task.rows):
                check()
                with phase(check, f"{problem.dialect.upper()} runs"):
                    outcome = run(lib, row.prompt, profile=problem.profile, trace_events=True)
                with phase(check, "acceptance tests"):
                    require(outcome.status == "success" and row.accepts(outcome.output),
                            f"pool occurrence {(t, r)} failed full replay ({outcome.status})")
                self.stats["invocations"] += len(outcome.invocations)
                self.meters.append((outcome.ticks, outcome.peak_paper))
                where = t, r
                key = distinct.setdefault((outcome.invocations, outcome.events), where)
                self.record_keys[where] = key
                if key == where:
                    self.records[where] = outcome
                    own = self.ownership(where)
                    self.names.update(name for _, _, name, _, _ in own.events)
                    self.modes.update(own.modes)
        self.stats["distinct records"] += len(distinct)
        self.meters = tuple(self.meters)
        self.deployment = self.p.c_B * len(blob) + self.p.c_T * sum(t for t, _ in self.meters)
        self.deployment += self.p.c_P * max(p for _, p in self.meters)
        self.cached_load = lru_cache(maxsize=2048)(self.cached_load)
        self.grants = lru_cache(maxsize=512)(self.grants)

    def ownership(self, where):
        return self.ownership_record(self.record_keys[where])

    def ownership_record(self, where):
        return Ownership(self.records[where], self.sites)

    def capkey(self, mode, shape):
        return self.sites.structural_mode(mode) if shape == 3 else (mode[0], mode[-1])

    def catalogue(self, weights, caps, shape):
        self.weights = weights
        self.caps = {mode: caps[self.capkey(mode, shape)] for mode in self.modes}
        groups = defaultdict(list)
        metadata = {}
        for where in self.record_keys:
            self.check()
            own = self.ownership(where)
            entry = own.modes[0]
            exposure = [set() for _ in own.modes]
            positive = [False] * len(own.modes)
            for node, _, name, evidence, _ in own.events:
                if evidence is not None:
                    exposure[node].add(evidence)
                positive[node] |= bool(weights[name])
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

        self.lessons = lessons = {}
        for skill, exercises in groups.items():
            required = skill[0] == "task"
            if not required and not any(metadata[x][2] for x in exercises):
                continue

            def add(threshold, members, obligation=False):
                members = tuple(members)
                lessons[skill, threshold] = Lesson(
                    obligation, members, frozenset(metadata[x][3] for x in members),
                    frozenset().union(*(metadata[x][4] for x in members)))

            if skill[0] != "table":
                buckets = defaultdict(list)
                suffix = Counter()
                positive_suffix = 0
                for x in exercises:
                    depth, prompt, positive, *_ = metadata[x]
                    buckets[depth].append((prompt, positive))
                    suffix[prompt] += 1
                    positive_suffix += positive
                depths = iter(sorted(buckets))
                depth = next(depths)
                increment, positive_increment = set(), False
                threshold, maximum = 0, max(buckets)
                while threshold < maximum:
                    while depth <= threshold:
                        for prompt, positive in buckets[depth]:
                            increment.add(prompt)
                            positive_increment |= positive
                            suffix[prompt] -= 1
                            if not suffix[prompt]:
                                del suffix[prompt]
                            positive_suffix -= positive
                        depth = next(depths)
                    if positive_increment and len(increment) >= 2 and positive_suffix and len(suffix) >= 2:
                        add(threshold, (x for x in exercises if metadata[x][0] <= threshold))
                        increment, positive_increment = set(), False
                    threshold = 2 * threshold + 1
            add(FULL, exercises, required)
        self.vertices = ordered(lessons)
        self.max_witnesses = {}
        for vertex, lesson in lessons.items():
            first = {}
            for t, r, kind, node in lesson.exercises:
                first.setdefault((self.record_keys[t, r], kind, node), (t, r, kind, node))
            self.max_witnesses[vertex] = tuple(first.values())

    def workload(self, witness):
        task, row, kind, index = witness
        return self.workload_record(self.record_keys[task, row], kind, index)

    def workload_record(self, entry, kind, index):
        own = self.ownership_record(entry)
        root = index if kind == "def" else own.n + index
        members, events = own.restrict(root)
        ranks = Counter()
        local = defaultdict(list)
        spans = defaultdict(list)
        evidence = defaultdict(lambda: defaultdict(list))
        attached = defaultdict(lambda: defaultdict(list))
        for node, event_class, name, key, count in events:
            weight = self.weights[name]
            start = ranks[event_class]
            ranks[event_class] += count
            if weight:
                if count == 1:
                    term = start + 1, weight
                    local[node].append(term)
                else:
                    run = self.a.rank_range(start, count, weight)
                    spans[node].append(run)
                if key is not None:
                    if count == 1:
                        evidence[node][key].append(term)
                    else:
                        attached[node][key].append(run)
        totals = {}
        for node in reversed(members):
            totals[node] = self.a.add(self.a.ranks(local[node]), *spans[node],
                                      *(totals[c] for c in own.children[node]))
        relevant_desc, relevant_ev = set(), set()
        for node in members:
            evidence[node] = {key: self.a.add(self.a.ranks(evidence[node].get(key, ())),
                                               *attached[node].get(key, ()))
                              for key in evidence[node].keys() | attached[node].keys()}
            if self.caps[own.modes[node]] and totals[node]:
                relevant_desc.add(own.descriptions[node])
                relevant_ev.update(evidence[node])
        return own, root, members, totals, evidence, frozenset(relevant_desc), frozenset(relevant_ev)

    def evaluate(self, witness, descriptions, exposure):
        self.check()
        if self.p.rho == 1 or not (descriptions or exposure):
            _, root, _, totals, *_ = self.workload(witness)
            return totals[root]
        key = self.pricing_id, witness
        relevant = self.pricing_cache.get(key)
        if relevant is None:
            relevant = self.workload(witness)[-2:]
            self.pricing_cache.put(key, relevant)
        descriptions = descriptions & relevant[0]
        exposure = exposure & relevant[1]
        key = self.pricing_id, witness, descriptions, exposure
        value = self.pricing_cache.get(key)
        if value is None:
            value = self.savings(witness, descriptions, exposure)
            self.pricing_cache.put(key, value)
        else:
            self.stats["pricing cache hits"] += 1
        return value

    def savings(self, witness, descriptions, exposure):
        own, root, members, totals, evidence, _, _ = self.workload(witness)
        if not (descriptions or exposure):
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
                offer = self.a.add(*(value for key, value in evidence[node].items() if key in exposure))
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
                mode = own.modes[node] if node in offers else None
                for child in own.children[node]:
                    active.update(subtree_counts.pop(child))
                    finished = tuple(m != mode and active[m] == count[m]
                                     for m in binding)
                    choices = {}
                    pairs = 0
                    for x, a in merged.items():
                        for y, b in states[child].items():
                            if pairs % 128 == 0:
                                self.check()
                            pairs += 1
                            use = tuple(i + j for i, j in zip(x, y))
                            if all(i <= cap for i, cap in zip(use, limits)):
                                projected = tuple(0 if done else i for done, i in zip(finished, use))
                                self.keep(choices, projected, self.a.add(a, b))
                    self.stats["peak DP frontier"] = max(self.stats["peak DP frontier"], len(choices))
                    merged = self.pareto(choices)
                    del states[child]
                if mode is not None:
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
                self.stats["peak DP frontier"] = max(self.stats["peak DP frontier"], len(choices))
                states[node] = self.pareto(choices)
                subtree_counts[node] = active
            best = {root: states[root][zero]}
        return self.a.sub(totals[root], self.a.scale(best[root], 1 - self.p.rho))

    def keep(self, choices, count, saving):
        if count not in choices or self.a.cmp(saving, choices[count]) > 0:
            choices[count] = saving

    def pareto(self, choices):
        result = {}
        for i, (used, saving) in enumerate(sorted(choices.items())):
            if i % 128 == 0:
                self.check()
            if not any(all(a <= b for a, b in zip(other, used)) and self.a.cmp(value, saving) >= 0
                       for other, value in result.items()):
                result[used] = saving
        return result

    def grants(self, prepared):
        return (frozenset().union(*(self.lessons[u].descriptions for u in prepared)),
                frozenset().union(*(self.lessons[u].exposure for u in prepared)))

    def loads(self, vertex, prepared):
        descriptions, exposure = self.grants(prepared)
        for witness in self.lessons[vertex].exercises:
            yield self.evaluate(witness, descriptions, exposure), witness

    def load(self, vertex, prepared=frozenset()):
        if hasattr(self, "offers"):
            prepared = prepared & (self.offers[vertex] | {vertex})
        with phase(self.check, "prepared loads" if prepared else "cold loads"):
            return self.cached_load(vertex, *self.grants(prepared))

    def cached_load(self, vertex, descriptions, exposure):
        value = None
        for witness in self.max_witnesses[vertex]:
            load = self.evaluate(witness, descriptions, exposure)
            if value is None or self.a.cmp(load, value[0]) > 0:
                value = load, witness
        return value

    def components(self):
        with phase(self.check, "components"):
            return self.join_components()

    def join_components(self):
        self.offers = {}
        neighbors = {v: set() for v in self.vertices}
        families = defaultdict(set)
        if self.p.rho == 1:
            self.offers.update((v, frozenset()) for v in self.vertices)
        else:
            grantors = defaultdict(int)
            for i, v in enumerate(self.vertices):
                lesson = self.lessons[v]
                for key in lesson.descriptions | lesson.exposure:
                    grantors[key] |= 1 << i
            targets = defaultdict(list)
            for i, v in enumerate(self.vertices):
                for t, r, kind, index in self.lessons[v].exercises:
                    targets[t, r].append((i, kind, index))
            incoming = [0] * len(self.vertices)
            for where, requests in targets.items():
                self.check()
                own = self.ownership(where)
                local = [0] * len(own.modes)
                positive = [False] * len(own.modes)
                for node, _, name, key, _ in own.events:
                    if self.weights[name]:
                        positive[node] = True
                        if self.caps[own.modes[node]]:
                            local[node] |= grantors[key]
                for node in reversed(range(len(own.modes))):
                    if positive[node] and self.caps[own.modes[node]]:
                        local[node] |= grantors[own.descriptions[node]]
                    parent = own.parents[node]
                    if parent is not None:
                        local[parent] |= local[node]
                        positive[parent] |= positive[node]
                for target, kind, index in requests:
                    incoming[target] |= local[index if kind == "def" else own.n + index]
            for i, v in enumerate(self.vertices):
                self.offers[v] = frozenset(self.vertices[j] for j in set_bits(incoming[i] & ~(1 << i)))
        for v in self.vertices:
            families[v[0]].add(v)
            for u in self.offers[v]:
                neighbors[v].add(u)
                neighbors[u].add(v)
        seen = set()
        components = []
        joined_families = set()
        for v in self.vertices:
            if v in seen:
                continue
            group, pending = set(), [v]
            while pending:
                u = pending.pop()
                if u not in group:
                    group.add(u)
                    pending.extend(neighbors[u] - group)
                    if u[0] not in joined_families:
                        joined_families.add(u[0])
                        pending.extend(families[u[0]] - group)
            seen.update(group)
            if any(self.lessons[u].required for u in group):
                components.append(ordered(group))
        return tuple(components)


def prompt_keys(problem, check):
    prompts = {}
    for t, task in enumerate(problem.tasks):
        for r, row in enumerate(task.rows):
            check()
            prompts[t, r] = prompt_key(row.prompt)
    return prompts


def replay(problem, check):
    images = []
    cache = PricingCache()
    prompts = prompt_keys(problem, check)
    for index, blob in enumerate(problem.pool):
        try:
            images.append(Image(problem, blob, check, prompts, cache))
        except (ValueError, IndexError, TypeError) as error:
            raise ValueError(f"invalid H3 pool member {index}: {error}") from error
    p = problem.parameters
    names = set().union(*(image.names for image in images))
    if isinstance(p.w_j, tuple):
        weights = dict(p.w_j)
    elif problem.dialect == "i1":
        weights = DEFAULT_WEIGHTS
    else:
        weights = dict.fromkeys(names, 1 if p.w_j is None else p.w_j)
    require(names <= weights.keys(), "weight policy misses observed event names")
    caps = dict(p.auto_cap) if isinstance(p.auto_cap, tuple) else {}
    shape = len(next(iter(caps))) if caps else 2
    default = 0 if isinstance(p.auto_cap, tuple) else p.auto_cap
    for image in images:
        for mode in image.modes:
            caps.setdefault(image.capkey(mode, shape), default)
    for image in images:
        with phase(check, "catalogue"):
            image.catalogue(weights, caps, shape)
    return images
