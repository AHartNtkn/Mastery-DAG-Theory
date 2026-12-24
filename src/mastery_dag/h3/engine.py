"""Pool optimization and version-3 certificate production and checking."""

from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from functools import cmp_to_key, lru_cache
import signal
import sys
from resource import RUSAGE_SELF, getrusage
from threading import current_thread, main_thread
from time import monotonic_ns

from ..h1.syntax import require
from .bounds import Relaxation
from .exact import encode_sum, type_exact_equal
from .graph import better, edge_order, inspect, small_batches
from .incumbent import Incumbents
from .pricing import ordered, replay


class ResourceLimit(Exception):
    """The current check or search did not finish within its resource budget."""


class Budget:
    def __init__(self, seconds):
        self.ends = monotonic_ns() + int(seconds * 10**9)
        self.checks = 0
        self.memory_limit = self.memory() + 512 * 1024**2

    @staticmethod
    def memory():
        rss = getrusage(RUSAGE_SELF).ru_maxrss
        return rss if sys.platform == "darwin" else rss * 1024

    def check(self):
        self.checks += 1
        if monotonic_ns() >= self.ends:
            raise ResourceLimit("H3 wall-clock budget exhausted")
        if self.checks >= 10_000_000:
            raise ResourceLimit("H3 evaluation budget exhausted")
        if self.checks % 256 == 0 and self.memory() > self.memory_limit:
            raise ResourceLimit("H3 memory budget exhausted")

    def remaining(self):
        return Fraction(max(0, self.ends - monotonic_ns()), 10**9)

    @contextmanager
    def supervise(self):
        self.check()
        can_alarm = (current_thread() is main_thread() and hasattr(signal, "setitimer")
                     and signal.getitimer(signal.ITIMER_REAL) == (0, 0))
        if not can_alarm:
            yield
            return

        def alarm(*_):
            self.check()
            if self.memory() > self.memory_limit:
                raise ResourceLimit("H3 memory budget exhausted")

        old = signal.signal(signal.SIGALRM, alarm)
        try:
            signal.setitimer(signal.ITIMER_REAL, min(0.05, float(self.remaining())) or 1e-6, 0.05)
            yield
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old)


@dataclass(frozen=True)
class Result:
    status: str
    certificate: tuple | None
    total: tuple | None
    lower: tuple | None
    gap: tuple | None
    meets_target: bool


def proof_record(component, proof):
    kind, data, value = proof
    return component, kind, data, "infinity" if kind.startswith("exclude-") else encode_sum(value)


def catalogue(image):
    return tuple((v, image.lessons[v].required, image.lessons[v].exercises,
                  tuple(sorted(image.lessons[v].descriptions))) for v in image.vertices)


def lesson_rows(graph):
    return tuple((v, before, encode_sum(load), witness,
                  tuple((u, encode_sum(omitted), example) for u, omitted, example in omissions))
                 for v, before, load, witness, omissions in graph.lessons)


def enforce_components(graph, components):
    component_of = {v: i for i, component in enumerate(components) for v in component}
    require(set(graph.vertices) <= component_of.keys() and all(
        component_of[u] == component_of[v] for u, v in graph.covers), "graph crosses components")


def check_proof(image, group, kind, data, value):
    return Relaxation(image, group).verify(kind, data, value)


def bound_value(images, components, proofs, check=check_proof):
    require(type(proofs) is tuple and len(proofs) == len(images), "missing image bounds")
    lower = None
    for image, groups, records in zip(images, components, proofs):
        require(type(records) is tuple and all(type(record) is tuple and len(record) == 4 and
                type(record[1]) is str for record in records), "invalid component records")
        if len(records) == 1 and records[0][1] in ("exclude-dual", "exclude-small"):
            group, kind, data, value = records[0]
            require(any(type_exact_equal(group, g) for g in groups),
                    "exclusion refers to an unknown component")
            check(image, group, kind, data, value)
            continue
        require(type_exact_equal(tuple(record[0] for record in records), groups), "missing or reordered component proof")
        values = []
        for group, kind, data, value in records:
            require(type(kind) is str and not kind.startswith("exclude-"), "mixed component exclusion")
            values.append(check(image, group, kind, data, value))
        candidate = image.a.add(image.a(image.deployment), *values)
        if lower is None or image.a.cmp(candidate, lower) < 0:
            lower = candidate
    return lower


def comparison(image, upper, lower):
    require(lower is not None and image.a.cmp(upper, lower) >= 0, "invalid pool lower bound")
    delta = image.a.sub(upper, lower)
    target = image.p.relative_gap
    passes = image.a.cmp(image.a.scale(delta, target.denominator),
                         image.a.scale(upper, target.numerator)) <= 0
    return (encode_sum(delta), encode_sum(upper or image.a(1))), passes


def recital(image, manifest, graph, components, bound):
    enforce_components(graph, components)
    a = image.a
    total = a.add(a(image.deployment), graph.cost)
    prices = tuple(map(encode_sum, (a(image.deployment), a(graph.stage), a(graph.edge),
                                    graph.hinge, total)))
    return (3, manifest, image.blob, catalogue(image), graph.vertices, graph.covers,
            image.meters, lesson_rows(graph), prices, bound)


def check_certificate(images, manifest, components, certificate, check=check_proof):
    require(type(certificate) is tuple and len(certificate) in (3, 10) and
            type_exact_equal(certificate[:2], (3, manifest)), "invalid H3 manifest")
    if len(certificate) == 3:
        require(bound_value(images, components, certificate[2], check) is None,
                "not all images excluded")
        return Result("infeasible", certificate, None, None, None, False)
    image = next((image for image in images if image.blob == certificate[2]), None)
    require(image is not None, "certificate image outside the pool")
    groups = components[images.index(image)]
    graph = inspect(image, image.vertices, certificate[4], certificate[5])
    a = image.a
    total = a.add(a(image.deployment), graph.cost)
    bound = certificate[9]
    expected = recital(image, manifest, graph, groups, bound)
    require(type_exact_equal(certificate, expected), "certificate replay mismatch")
    if bound is None:
        return Result("feasible", certificate, encode_sum(total), None, None, False)
    require(type(bound) is tuple and len(bound) == 3, "invalid bound record")
    proofs, encoded_lower, gap = bound
    require(not any(record[1] in ("exclude-dual", "exclude-small")
                    for record in proofs[images.index(image)]), "chosen image excluded")
    lower = bound_value(images, components, proofs, check)
    require(lower is not None and type_exact_equal(encoded_lower, encode_sum(lower)),
            "incorrect pool lower bound")
    actual_gap, passes = comparison(image, total, lower)
    require(type_exact_equal(gap, actual_gap), "incorrect pool gap")
    return Result("optimal" if total == lower else "feasible", certificate, encode_sum(total),
                  encode_sum(lower), gap, passes)


def _verified(problem, budget):
    images, manifest = replay(problem, budget.check, raw=True)
    return images, manifest, tuple(image.components() for image in images)


def verify(problem, certificate):
    """Replay against the trusted Problem, returning False for invalid evidence.

    ResourceLimit is distinct from invalid evidence.
    """
    budget = Budget(problem.parameters.wall_clock)
    try:
        with budget.supervise():
            check_certificate(*_verified(problem, budget), certificate)
    except (ValueError, TypeError, IndexError, KeyError, OverflowError):
        return False
    return True


def certify(problem, result_or_image, vertices=None, covers=None, *, proofs=None):
    """Produce a certificate by raw replay of a result or explicit witness."""
    budget = Budget(problem.parameters.wall_clock)
    with budget.supervise():
        images, manifest, groups = _verified(problem, budget)
        if isinstance(result_or_image, Result):
            require(result_or_image.certificate is not None, "search has no completed certificate")
            return check_certificate(images, manifest, groups, result_or_image.certificate).certificate
        blob = result_or_image
        image = next((image for image in images if image.blob == blob), None)
        require(image is not None, "unknown pool image")
        graph = inspect(image, image.vertices, ordered(vertices), tuple(sorted(covers, key=edge_order)))
        bound = None
        if proofs is not None:
            lower = bound_value(images, groups, proofs)
            gap, _ = comparison(image, image.a.add(image.a(image.deployment), graph.cost), lower)
            bound = proofs, encode_sum(lower), gap
        return recital(image, manifest, graph, groups[images.index(image)], bound)


class Search:
    def __init__(self, image, component):
        self.image, self.component = image, component
        self.graph = None
        self.proof = "zero", (), ()
        self.done = False

    def batches(self, budget):
        image = self.image
        incumbent = Incumbents(image, self.component)
        self.graph = incumbent.repair()
        if len(self.component) <= 12:
            batches = small_batches(image, self.component, self.graph)
            while True:
                try:
                    self.graph = next(batches)
                except StopIteration as completed:
                    self.graph = completed.value
                    break
                yield
            self.proof = (("small", (), self.graph.cost) if self.graph is not None else
                          ("exclude-small", (), ()))
            self.done = True
            yield
            return
        yield
        relaxation = Relaxation(image, self.component)
        rules, evidence = relaxation.seed()
        self.proof = "floor", evidence, relaxation.forced_floor(evidence)
        yield
        moves, previous = iter(()), None
        for attempt in range(8):
            image.check()
            try:
                proof, primal = relaxation.lp(rules, budget.remaining() / 2)
            except OverflowError:
                proof = primal = None
            if proof is not None:
                if proof[0].startswith("exclude-"):
                    self.proof = proof
                    self.done = True
                    yield
                    return
                if image.a.cmp(proof[2], self.proof[2]) >= 0:
                    self.proof = proof
            yield
            if self.graph is not None and image.a.cmp(self.graph.cost, self.proof[2]) == 0:
                break
            if primal is not None:
                relaxation.additions(rules, primal)
            if self.graph is None or attempt:
                preferred = frozenset(v for v in self.component
                                      if primal is not None and primal["y", v] > Fraction(1, 2))
                alternative = incumbent.repair(start=attempt + 1, preferred=preferred)
                if alternative is not None and better(image, alternative, self.graph):
                    self.graph = alternative
                    yield
            if self.graph is not None:
                if self.graph is not previous:
                    moves = incumbent.polish(self.graph)
                for _ in range(4):
                    proposal = next(moves, None)
                    if proposal is None:
                        break
                    self.graph = proposal
                    yield
                previous = self.graph
        if self.graph is not None and image.a.cmp(self.graph.cost, self.proof[2]) > 0:
            for self.graph in moves:
                yield
        self.done = True


def solve(problem):
    """Search the full verified pool, returning the last independently verified pair."""
    budget = Budget(problem.parameters.wall_clock)
    last = Result("unknown", None, None, None, None, False)
    try:
        with budget.supervise():
            images, manifest = replay(problem, budget.check, raw=False)
            components = tuple(image.components() for image in images)
            raw, raw_manifest, raw_components = _verified(problem, budget)
            require(manifest == raw_manifest and components == raw_components,
                    "packed and raw components disagree")
            for packed, independent in zip(images, raw):
                require(catalogue(packed) == catalogue(independent),
                        "packed and raw catalogues disagree")
                for where in packed.records:
                    budget.check()
                    require(packed.trace(where) == independent.trace(where),
                            "packed and raw traces disagree")
            a = images[0].a
            searches = [[Search(image, group) for group in groups]
                        for image, groups in zip(images, components)]
            batches = {s: s.batches(budget) for group in searches for s in group}
            verified = {}
            check = lru_cache(maxsize=512)(check_proof)
            last_upper = None

            def snapshot():
                nonlocal last, last_upper
                records, choices, lows = [], [], []
                for i, (image, group) in enumerate(zip(images, searches)):
                    exclusion = next((s for s in group if s.proof[0].startswith("exclude-")), None)
                    if exclusion:
                        records.append((proof_record(exclusion.component, exclusion.proof),))
                        lows.append(None)
                        continue
                    records.append(tuple(proof_record(s.component, s.proof) for s in group))
                    lows.append(a.add(a(image.deployment), *(s.proof[2] for s in group)))
                    if all(s.graph is not None for s in group):
                        vertices = ordered(v for s in group for v in s.graph.vertices)
                        covers = tuple(sorted((e for s in group for e in s.graph.covers), key=edge_order))
                        upper = a.add(a(image.deployment), *(s.graph.cost for s in group))
                        tie = (len(vertices), len(covers), image.blob)
                        choices.append((upper, tie, i, vertices, covers))
                if all(value is None for value in lows):
                    certificate = 3, manifest, tuple(records)
                    last = check_certificate(raw, manifest, raw_components, certificate, check)
                elif choices:
                    choice = min(choices, key=cmp_to_key(
                        lambda x, y: a.cmp(x[0], y[0]) or (x[1] > y[1]) - (x[1] < y[1])))
                    upper, _, i, vertices, covers = choice
                    key = i, vertices, covers, tuple(records)
                    if key not in verified:
                        image = raw[i]
                        graph = inspect(image, image.vertices, vertices, covers)
                        total = a.add(a(image.deployment), graph.cost)
                        if last_upper is None or a.cmp(total, last_upper) < 0:
                            feasible = recital(image, manifest, graph, raw_components[i], None)
                            last = Result("feasible", feasible, encode_sum(total), None, None, False)
                            last_upper = total
                        lower = min((value for value in lows if value is not None), key=cmp_to_key(a.cmp))
                        gap, _ = comparison(image, upper, lower)
                        certificate = recital(image, manifest, graph, raw_components[i],
                                              (tuple(records), encode_sum(lower), gap))
                        last = check_certificate(raw, manifest, raw_components, certificate, check)
                        last_upper = total
                        verified.clear()
                        verified[key] = last
                    else:
                        last = verified[key]
                return lows

            while True:
                lows = snapshot()
                if last.meets_target or last.status == "infeasible":
                    return last
                unfinished = [i for i, low in enumerate(lows) if low is not None and
                              any(not s.done for s in searches[i])]
                if not unfinished:
                    return last
                unfinished.sort(key=cmp_to_key(lambda i, j: a.cmp(lows[i], lows[j]) or
                                               (images[i].blob > images[j].blob) -
                                               (images[i].blob < images[j].blob)))
                for i in unfinished:
                    def compare(s, t):
                        if (s.graph is None) != (t.graph is None):
                            return -1 if s.graph is None else 1
                        if s.graph is None:
                            return 0
                        return a.cmp(a.sub(t.graph.cost, t.proof[2]), a.sub(s.graph.cost, s.proof[2]))

                    pending = sorted((s for s in searches[i] if not s.done), key=cmp_to_key(compare))
                    for search in pending:
                        budget.check()
                        if next(batches[search], False) is False:
                            search.done = True
                        lows = snapshot()
                        if last.meets_target or last.status == "infeasible":
                            return last
                        if lows[i] is None:
                            break
    except ResourceLimit:
        return last
