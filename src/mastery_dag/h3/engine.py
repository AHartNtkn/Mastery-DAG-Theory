"""Pool optimization and independent verification."""

from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import cmp_to_key, lru_cache
import os
from math import ceil
from pickle import UnpicklingError, dumps, loads
from select import POLLIN, POLLOUT, poll
import signal
from socket import socketpair
from struct import pack as frame_length, unpack as read_length
from subprocess import Popen
import sys
from resource import RLIMIT_AS, RUSAGE_SELF, getrlimit, getrusage, setrlimit
from threading import current_thread, main_thread
from time import monotonic, monotonic_ns

from ..h1.syntax import require
from .bounds import Relaxation, dual_order
from .graph import Graph, better, edge_order, inspect, small_batches
from .incumbent import Incumbents
from .pricing import FULL, ordered, replay


class ResourceLimit(Exception):
    """The current check or search did not finish within its resource budget."""


def process_bytes(pid, *, private=False):
    if sys.platform == "linux":
        if private:
            with open(f"/proc/{pid}/smaps_rollup") as stats:
                return 1024 * sum(int(line.split()[1]) for line in stats
                                  if line.startswith(("Private_Clean:", "Private_Dirty:")))
        with open(f"/proc/{pid}/statm") as stats:
            return int(stats.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    return rss if sys.platform == "darwin" else rss * 1024


def lp_worker(connection, allowance):
    """Run only floating-point proposals in a killable process."""
    from warnings import catch_warnings, filterwarnings

    if sys.platform == "linux":
        with open("/proc/self/statm") as stats:
            virtual = int(stats.read().split()[0]) * os.sysconf("SC_PAGE_SIZE")
        soft, hard = getrlimit(RLIMIT_AS)
        limits = [value for value in (soft, hard, virtual + allowance) if value >= 0]
        setrlimit(RLIMIT_AS, (min(limits), hard))
    from scipy.optimize import OptimizeWarning, linprog

    try:
        connection.send(None)
        while True:
            args, kwargs = connection.recv()
            kwargs["options"]["threads"] = 1
            with catch_warnings():
                # SciPy forwards this option to HiGHS.
                filterwarnings("ignore", message="Unrecognized options detected:.*threads",
                               category=OptimizeWarning)
                try:
                    outcome = linprog(*args, **kwargs)
                except MemoryError:
                    connection.send((False, None))
                    return
            connection.send((True, outcome))
    except (BrokenPipeError, EOFError):
        pass
    finally:
        connection.close()


class Budget:
    def __init__(self, seconds):
        self.ends = monotonic_ns() + int(seconds * 10**9)
        self.checks = 0
        self.reserve = lambda: 0.0
        self.stats = Counter()
        self.times = Counter()
        self.native = None
        self.worker = self.connection = None
        self.worker_ready = False
        self.memory_limit = self.sample_memory() + 512 * 1024**2

    @staticmethod
    def memory():
        return process_bytes(os.getpid())

    def sample_memory(self):
        memory = self.memory()
        if self.worker is not None and self.worker.pid is not None and sys.platform == "linux":
            try:
                memory += process_bytes(self.worker.pid, private=True)
            except OSError:
                pass
        self.stats["peak_bytes"] = max(self.stats["peak_bytes"], memory)
        return memory

    def check_memory(self):
        if self.sample_memory() > self.memory_limit:
            raise ResourceLimit("H3 memory budget exhausted")

    def check(self):
        self.checks += 1
        if monotonic_ns() >= self.ends:
            raise ResourceLimit("H3 wall-clock budget exhausted")
        if self.checks >= 10_000_000:
            raise ResourceLimit("H3 evaluation budget exhausted")
        if self.checks % 256 == 0:
            self.check_memory()

    def remaining(self):
        return Fraction(max(0, self.ends - monotonic_ns()), 10**9)

    def spendable(self):
        return max(0.0, float(self.remaining()) - self.reserve())

    @contextmanager
    def phase(self, name):
        self.stats[name] += 1
        start = monotonic()
        try:
            yield
        finally:
            self.times[name] += monotonic() - start

    def close_worker(self):
        self.worker_ready = False
        if self.connection is not None:
            self.connection.close()
            self.connection = None
        if self.worker is not None:
            self.worker.kill()
            self.worker.wait()
            self.worker = None

    def wait_io(self, deadline, *, writing=False):
        ready = poll()
        ready.register(self.connection, POLLOUT if writing else POLLIN)
        while (remaining := deadline - monotonic()) > 0:
            self.check()
            self.check_memory()
            if ready.poll(ceil(1000 * min(0.025, remaining))) and monotonic() < deadline:
                return
        raise TimeoutError

    def send_worker(self, message, deadline):
        body = dumps(message)
        self.check_memory()
        for chunk in (frame_length("!i", len(body)), body):
            pending = memoryview(chunk)
            while pending:
                self.wait_io(deadline, writing=True)
                pending = pending[os.write(self.connection.fileno(), pending):]

    def await_worker(self, deadline):
        def receive(size):
            buffer = bytearray(size)
            pending = memoryview(buffer)
            while pending:
                self.wait_io(deadline)
                size = os.readv(self.connection.fileno(), [pending])
                if size == 0:
                    raise EOFError
                pending = pending[size:]
            return buffer

        size, = read_length("!i", receive(4))
        if not 0 < size <= self.memory_limit - self.memory():
            raise EOFError("invalid LP response frame size")
        try:
            return loads(receive(size))
        except (UnpicklingError, ValueError) as error:
            raise EOFError("invalid LP response body") from error

    def start_worker(self):
        self.connection, child = socketpair()
        self.connection.setblocking(False)
        try:
            allowance = max(0, self.memory_limit - self.memory())
            code = ("import sys; from multiprocessing.connection import Connection; "
                    "from mastery_dag.h3.engine import lp_worker; "
                    "lp_worker(Connection(int(sys.argv[1])), int(sys.argv[2]))")
            env = os.environ | {"PYTHONPATH": os.pathsep.join(sys.path),
                                "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
            self.worker = Popen([sys.executable, "-B", "-W", "error", "-c", code,
                                 str(child.fileno()), str(allowance)],
                                pass_fds=(child.fileno(),), env=env)
        finally:
            child.close()

    def native_lp(self, *args, deadline, share, **kwargs):
        try:
            if self.worker is None:
                self.start_worker()
            if not self.worker_ready:
                self.await_worker(min(deadline, monotonic() + self.spendable()))
                self.worker_ready = True
            now = monotonic()
            seconds = min((deadline - now) * share, self.spendable())
            if seconds <= 0:
                return None
            kwargs["options"] = {"time_limit": seconds}
            deadline = now + seconds
            self.send_worker((args, kwargs), deadline)
            completed, result = self.await_worker(deadline)
            if not completed:
                raise ResourceLimit("H3 LP worker memory budget exhausted")
            return result
        except TimeoutError:
            self.stats["lp_timeouts"] += 1
        except (EOFError, OSError):
            self.stats["lp_worker_failures"] += 1
        except BaseException:
            self.close_worker()
            raise
        self.close_worker()
        return None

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
            self.check_memory()

        old = signal.signal(signal.SIGALRM, alarm)
        try:
            signal.setitimer(signal.ITIMER_REAL, min(0.05, float(self.remaining())) or 1e-6, 0.05)
            yield
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old)


@dataclass(frozen=True)
class ComponentBound:
    component: tuple
    kind: str
    data: tuple


@dataclass(frozen=True)
class Result:
    """Exact sums use (rank, Fraction) terms. Irrational relative gaps use None."""

    status: str
    image: bytes | None = None
    graph: Graph | None = None
    total: tuple | None = None
    lower: tuple | None = None
    gap: Fraction | None = None
    meets_target: bool = False
    proof: tuple[tuple[ComponentBound, ...], ...] | None = None


def check_proof(image, bound):
    return Relaxation(image, bound.component).verify(bound.kind, bound.data)


def bound_value(images, components, proofs, check):
    require(len(proofs) == len(images), "missing image bounds")
    lower = None
    for image, groups, bounds in zip(images, components, proofs):
        if len(bounds) == 1 and bounds[0].kind.startswith("exclude-"):
            require(bounds[0].component in groups, "unknown excluded component")
            require(check(image, bounds[0]) is None, "invalid exclusion")
            continue
        require(tuple(bound.component for bound in bounds) == groups, "missing component bound")
        values = [check(image, bound) for bound in bounds]
        require(all(value is not None for value in values), "mixed component exclusion")
        candidate = image.a.add(image.a(image.deployment), *values)
        if lower is None or image.a.cmp(candidate, lower) < 0:
            lower = candidate
    return lower


def comparison(image, upper, lower):
    a = image.a
    require(lower is not None and a.cmp(upper, lower) >= 0, "invalid pool lower bound")
    delta = a.sub(upper, lower)
    passes = a.cmp(delta, a.scale(upper, image.p.relative_gap)) <= 0
    if not delta:
        return Fraction(), passes
    # A ratio of radical sums can be irrational. Report its fraction when proportional.
    coefficients = dict(delta)
    gap = coefficients.get(upper[0][0], Fraction()) / upper[0][1]
    return (gap if a.scale(upper, gap) == delta else None), passes


def verify(problem, result, *, _prepare=None, _check=None):
    """Independently replay a result and check its graph and exact bounds."""
    if result.status == "unknown":
        return result == Result("unknown")

    def validate(images, components):
        if result.status == "infeasible":
            return (result == Result("infeasible", proof=result.proof) and result.proof is not None
                    and bound_value(images, components, result.proof, check) is None)
        i = problem.pool.index(result.image)
        image, groups = images[i], components[i]
        require(result.graph is not None, "missing graph")
        graph = inspect(image, image.vertices, result.graph.vertices, result.graph.covers)
        component_of = {v: g for g, group in enumerate(groups) for v in group}
        require(all(v in component_of for v in graph.vertices) and
                all(component_of[u] == component_of[v] for u, v in graph.covers),
                "graph crosses components")
        total = image.a.add(image.a(image.deployment), graph.cost)
        require(result.total == total and result.graph == graph, "incorrect graph loads or cost")
        if result.proof is None:
            return result == Result("feasible", result.image, graph, total)
        require(not any(bound.kind.startswith("exclude-") for bound in result.proof[i]),
                "chosen image excluded")
        lower = bound_value(images, components, result.proof, check)
        gap, passes = comparison(image, total, lower)
        status = "optimal" if not image.a.cmp(total, lower) else "within_gap" if passes else "feasible"
        return (result.status, result.lower, result.gap, result.meets_target) == (status, lower, gap, passes)

    check = _check or check_proof
    try:
        if _prepare is not None:
            return validate(*_prepare())
        budget = Budget(problem.parameters.wall_clock)
        with budget.supervise():
            images = replay(problem, budget.check)
            return validate(images, tuple(image.components() for image in images))
    except (ValueError, TypeError, IndexError, KeyError, OverflowError):
        return False


ZERO = "zero", (), ()
TRIALS = 128


class Search:
    def __init__(self, image, component):
        self.image, self.component = image, component
        self.graph = None
        self.proof = ZERO
        self.compact = {"zero": ZERO}
        self.relaxation = None
        self.seeds = self.priced = self.primal = self.separation = None
        self.seeded = self.needs_price = self.separated = False
        self.initial_separated = False
        self.attempts = self.residual_attempts = 0
        self.repair_start = 0
        self.repair = self.polish = self.exact = None
        self.polished = None

    @property
    def settled(self):
        return self.proof[0].startswith("exclude-") or (
            self.graph is not None and self.image.a.cmp(self.graph.cost, self.proof[2]) == 0)

    @property
    def initial_bound_ready(self):
        return self.seeded and self.attempts > 0 and (self.primal is None or self.initial_separated)

    def offer(self, proposal):
        if proposal is not None and better(self.image, proposal, self.graph):
            self.graph = proposal

    def record(self, proof):
        kind, _, value = proof
        a = self.image.a
        if kind not in ("small", "exclude-small"):
            previous = self.compact.get(kind)
            if previous is None or a.cmp(value, previous[2]) > 0:
                self.compact[kind] = proof
        if kind.startswith("exclude-") or a.cmp(value, self.proof[2]) > 0:
            self.proof = proof

    def prepare(self):
        if self.relaxation is not None:
            return
        image, component = self.image, self.component
        relaxation = self.relaxation = Relaxation(image, component)
        if len(component) == 1:
            v, = component
            require(v[1] == FULL and image.lessons[v].required, "invalid singleton component")
            if relaxation.overload(image.load(v)[0]):
                rows = tuple(sorted((("infeasible", v, (), Fraction(1)),
                                     ("obligation", v, (), Fraction(1))), key=dual_order))
                self.record(("exclude-dual", rows, relaxation.check_dual(rows, exclude=True)))
            else:
                self.offer(inspect(image, component, component, ()))
        if not self.proof[0].startswith("exclude-"):
            self.record(("floor", (), relaxation.forced_floor(())))

    def price(self, rules, budget, pending):
        seconds = budget.spendable() / max(1, pending)
        if self.priced == rules or not seconds:
            return
        budget.check()
        self.attempts += 1
        try:
            with budget.phase("LP proposals"):
                proof, primal = self.relaxation.lp(rules, seconds)
        except (OverflowError, FloatingPointError):
            proof = primal = None
        if proof is not None:
            self.record(proof)
            self.priced = rules.copy()
        if primal is not None:
            self.primal = primal
            self.separated = False

    def first_bound(self, budget, pending):
        if self.relaxation is None:
            self.prepare()
            return True
        if self.needs_price:
            self.price(self.rules, budget, pending)
            self.needs_price = False
            return True
        if self.seeds is None:
            self.seeds = self.relaxation.seed_batches()
        seed = next(self.seeds, None)
        if seed is not None:
            self.rules, evidence = seed
            if evidence != self.compact["floor"][1]:
                self.record(("floor", evidence, self.relaxation.forced_floor(evidence)))
            self.needs_price = True
            return True
        self.seeded = True
        worked = self.separate(budget, pending, first=True)
        return worked or self.initial_bound_ready

    def separate(self, budget, pending, *, first=False):
        completed = False
        if self.primal is not None and not self.separated:
            if self.separation is None:
                self.separation = self.relaxation.additions(self.rules, self.primal)
            if next(self.separation, False):
                return True
            self.separation = None
            self.separated = True
            self.initial_separated = True
            completed = True
        if not first and self.residual_attempts >= 8:
            return completed
        attempts = self.attempts
        self.price(self.rules, budget, pending)
        worked = self.attempts > attempts
        if not first:
            self.residual_attempts += worked
        return worked or completed

    def repair_turn(self, *, first=False):
        self.prepare()
        if self.settled:
            return False
        if first and self.repair_start or self.repair_start >= 8 and self.repair is None:
            return False
        if self.repair is None:
            preferred = frozenset(v for v in self.component if self.primal is not None
                                  and self.primal["y", v] > Fraction(1, 2))
            self.repair = Incumbents(self.image, self.component).repair_trials(
                start=self.repair_start, preferred=preferred)
        for _ in range(TRIALS):
            try:
                next(self.repair)
            except StopIteration as completed:
                self.offer(completed.value)
                self.repair_start += 1
                self.repair = None
                break
        return True

    def polish_turn(self):
        if self.graph is None or self.settled:
            return False
        if self.graph is not self.polished:
            self.polished = self.graph
            self.polish = Incumbents(self.image, self.component).polish_trials(self.graph)
        if self.polish is None:
            return False
        for _ in range(TRIALS):
            try:
                proposal = next(self.polish)
            except StopIteration:
                self.polish = None
                break
            if proposal is not None:
                self.offer(proposal)
                self.polished = self.graph
                break
        return True

    def exact_turn(self):
        if self.settled or not 2 <= len(self.component) <= 12:
            return False
        if self.exact is None:
            self.exact = small_batches(self.image, self.component, self.graph)
        try:
            self.offer(next(self.exact))
        except StopIteration as completed:
            self.offer(completed.value)
            self.record(("exclude-small", (), ()) if self.graph is None else
                        ("small", (), self.graph.cost))
            self.exact = None
        return True


class ImageSearch:
    def __init__(self, image, groups):
        self.image = image
        self.searches = tuple(Search(image, group) for group in groups)
        self.deployment = image.a(image.deployment)
        self.refresh()

    def refresh(self):
        a = self.image.a
        self.excluded = any(s.proof[0].startswith("exclude-") for s in self.searches)
        self.lower = a.add(self.deployment, *(s.proof[2] for s in self.searches))
        self.missing = sum(s.graph is None for s in self.searches)
        self.upper = self.tie = None
        if not self.excluded and not self.missing:
            self.upper = a.add(self.deployment, *(s.graph.cost for s in self.searches))
            self.tie = (sum(len(s.graph.vertices) for s in self.searches),
                        sum(len(s.graph.covers) for s in self.searches), self.image.blob)

    def graph(self):
        graphs = tuple(s.graph for s in self.searches)
        rows = {row[0]: row for graph in graphs for row in graph.lessons}
        vertices = ordered(rows)
        image = self.image
        return Graph(vertices, tuple(sorted((e for g in graphs for e in g.covers), key=edge_order)),
                     tuple(rows[v] for v in vertices), image.p.w_stage * len(vertices),
                     sum(g.edge for g in graphs), image.a.add(*(g.hinge for g in graphs)),
                     image.a.add(*(g.cost for g in graphs)))


class PoolSearch:
    def __init__(self, images, groups, budget):
        self.budget = budget
        self.a = images[0].a
        self.target = images[0].p.relative_gap
        self.states = tuple(ImageSearch(image, gs) for image, gs in zip(images, groups))
        self.order = sorted(self.states, key=cmp_to_key(
            lambda x, y: self.compare(x.deployment, x.image.blob, y.deployment, y.image.blob)))
        self.minimum = cmp_to_key(self.a.cmp)
        self.update()
        self.swept = False
        self.round = 0
        self.parked_round = {}
        self.parked_actions = {}

    def compare(self, left, tie, right, other):
        return self.a.cmp(left, right) or (tie > other) - (tie < other)

    def update(self, state=None):
        if state is not None:
            state.refresh()
        live = [s for s in self.states if not s.excluded]
        self.lower = min((s.lower for s in live), key=self.minimum, default=None)
        self.winner = min((s for s in live if s.upper is not None), key=cmp_to_key(
            lambda x, y: self.compare(x.upper, x.tie, y.upper, y.tie)), default=None)
        self.upper = None if self.winner is None else self.winner.upper

    def sufficient(self, lower, upper):
        g = self.target
        return self.a.cmp(self.a.scale(lower, g.denominator),
                          self.a.scale(upper, g.denominator - g.numerator)) >= 0

    def status(self, state):
        if state.excluded or self.upper is not None and self.a.cmp(state.lower, self.upper) >= 0:
            return "retired"
        if self.upper is not None and self.sufficient(state.lower, self.upper):
            return "parked"
        return "open"

    def closed(self):
        return self.lower is None or self.upper is not None and self.sufficient(self.lower, self.upper)

    def turn(self, state, search, action):
        self.budget.check()
        before = search.graph, search.proof
        worked = action()
        if search.graph is not before[0] or search.proof is not before[1]:
            self.update(state)
        return worked

    def pending(self, states):
        return [(state, s) for state in states for s in state.searches if not s.settled]

    def sweep(self, parked=False):
        """Give eligible components an LP and a separation opportunity."""
        while True:
            work = False
            status = "parked" if parked else "open"
            candidates = [state for state in self.order if self.status(state) == status]
            pending = sum(not s.initial_bound_ready for _, s in self.pending(candidates))
            for state in candidates:
                if not parked and self.upper is None and self.status(state) == status:
                    first = next((s for s in state.searches if s.graph is None and
                                  not s.settled and s.repair_start == 0), None)
                    if first is not None:
                        with self.budget.phase("first repair"):
                            work |= self.turn(state, first, lambda: first.repair_turn(first=True))
                        yield
                for search in state.searches:
                    if self.status(state) != status:
                        break
                    if not search.initial_bound_ready and not search.settled:
                        with self.budget.phase("parked LP sweep" if parked else "first bound sweep"):
                            advanced = self.turn(state, search, lambda: search.first_bound(self.budget, pending))
                        if advanced:
                            work = True
                            yield
            if not work:
                return

    def ranked(self, status, *, improve=False, exact=False):
        def compare_images(x, y):
            if improve and (x is self.winner) != (y is self.winner):
                return -1 if x is self.winner else 1
            if exact:
                x_can = self.sufficient(self.lower, x.lower)
                y_can = self.sufficient(self.lower, y.lower)
                if x_can != y_can:
                    return -1 if x_can else 1
            return self.compare(x.lower, x.image.blob, y.lower, y.image.blob)

        def compare_components(s, t):
            if s.graph is None or t.graph is None:
                return int(s.graph is not None) - int(t.graph is not None)
            return self.a.cmp(self.a.sub(t.graph.cost, t.proof[2]),
                              self.a.sub(s.graph.cost, s.proof[2]))

        states = sorted((s for s in self.states if self.status(s) == status),
                        key=cmp_to_key(compare_images))
        pending = []
        for state in states:
            searches = state.searches
            if not searches:
                continue
            offset = self.round % len(searches)
            pending.extend((state, search) for search in sorted(
                (s for s in searches[offset:] + searches[:offset] if not s.settled),
                key=cmp_to_key(compare_components)))
        return pending

    def barrier_clear(self):
        return all(s.initial_bound_ready or s.settled for state in self.states
                   if self.status(state) != "retired" for s in state.searches)

    def enumerate_turn(self, search):
        if not self.barrier_clear():
            return False
        worked = search.exact_turn()
        self.budget.stats["small batches"] += worked
        return worked

    def turns(self):
        yield from self.sweep()
        self.swept = True
        yield
        unpark = False
        while True:
            self.round += 1
            worked = stronger = False
            pending = self.ranked("open")
            for state, search in pending:
                old = search.proof
                for action in (lambda: search.separate(self.budget, len(pending)),
                               search.repair_turn, search.polish_turn, lambda: self.enumerate_turn(search)):
                    if search.settled or self.status(state) != "open":
                        break
                    if self.turn(state, search, action):
                        worked = True
                        yield
                stronger |= old is not search.proof
            unpark |= not stronger
            if unpark:
                worked |= (yield from self.parked_turns())
            if not worked:
                return

    def parked_turns(self):
        worked = False
        # Open exact searches also depend on the parked components clearing the barrier.
        for _ in self.sweep(parked=True):
            worked = True
            yield

        def last_served(pair):
            state, search = pair
            return self.parked_round.get(state, 0), self.parked_actions.get(search, (0, False))[0]

        contenders = sorted(self.ranked("parked", improve=True), key=last_served)
        for state, search in contenders:
            _, repaired = self.parked_actions.get(search, (0, False))
            actions = ((True, search.repair_turn), (False, search.polish_turn))
            for repair, action in reversed(actions) if repaired else actions:
                if self.turn(state, search, action):
                    self.parked_round[state] = self.round
                    self.parked_actions[search] = self.round, repair
                    yield
                    return True
        for state, search in self.ranked("parked", exact=True):
            if self.status(state) == "parked" and self.turn(state, search, lambda: self.enumerate_turn(search)):
                worked = True
                yield
        return worked

    def bundles(self, *, compact):
        """Choose cheap records that preserve the target or the best pool lower."""
        plans = []
        for state in self.states:
            exclusion = next(((s, s.compact["exclude-dual"]) for s in state.searches
                              if "exclude-dual" in s.compact), None)
            if exclusion is None and not compact:
                exclusion = next(((s, s.proof) for s in state.searches
                                  if s.proof[0].startswith("exclude-")), None)
            choices = []
            for s in state.searches:
                proofs = [p for kind, p in s.compact.items() if not kind.startswith("exclude-")]
                if not compact and s.proof[0] == "small":
                    proofs.append(s.proof)
                choices.append(sorted(proofs, key=lambda p: self.proof_cost(s, p)))
            best = [max(proofs, key=lambda p: self.minimum(p[2])) for proofs in choices]
            total = self.a.add(state.deployment, *(proof[2] for proof in best))
            plans.append((state, choices, best, total, exclusion))

        lower = min((total for _, _, _, total, excluded in plans if excluded is None),
                    key=self.minimum, default=None)
        target = lower is not None and self.upper is not None and self.sufficient(lower, self.upper)
        records = []
        for state, choices, best, total, excluded in plans:
            def enough(value):
                return (self.sufficient(value, self.upper) if target else
                        lower is not None and self.a.cmp(value, lower) >= 0)

            if excluded is not None and not enough(total):
                search, proof = excluded
                records.append((ComponentBound(search.component, *proof[:2]),))
                continue
            for i, proofs in enumerate(choices):
                for proof in proofs:
                    candidate = self.a.add(self.a.sub(total, best[i][2]), proof[2])
                    if enough(candidate):
                        total, best[i] = candidate, proof
                        break
            records.append(tuple(ComponentBound(s.component, *p[:2]) for s, p in zip(state.searches, best)))
        actual = min((self.a.add(state.deployment, *(p[2] for p in best))
                      for (state, _, best, _, _), rs in zip(plans, records)
                      if not rs or not rs[0].kind.startswith("exclude-")), key=self.minimum, default=None)
        return tuple(records), actual

    @staticmethod
    def proof_cost(search, proof):
        kind, data, _ = proof
        if kind == "zero":
            return 0, 0, 0
        if kind == "small":
            return 2, 0, 0
        if kind == "floor":
            forced = {v for v in search.component if search.image.lessons[v].required}
            forced.update(u for _, u in data)
            return 1, 2 * len(forced) + len(data), len(data)
        queries = {(v, removed) for tag, v, args, _ in data
                   for removed in (None, ()) + ((args[0],) if tag.endswith("-exclusion") else ())}
        return 1, len(queries), len(data)


def solve(problem):
    """Search the pool and retain the last independently verified result."""
    budget = Budget(problem.parameters.wall_clock)
    budget.native = budget.native_lp
    last = Result("unknown")
    try:
        with budget.supervise():
            started = monotonic()
            with budget.phase("preparation"):
                images = replay(problem, budget.check)
                components = tuple(image.components() for image in images)
            estimated_replay = monotonic() - started
            pool = PoolSearch(images, components, budget)
            a = pool.a
            checked_images = None
            check_time = 0.0
            published = None

            def prepare():
                nonlocal checked_images
                if checked_images is None:
                    replayed = replay(problem, budget.check)
                    checked_images = replayed, tuple(image.components() for image in replayed)
                return checked_images

            @lru_cache(maxsize=512)
            def check(image, bound):
                return check_proof(image, bound)

            def witness():
                if pool.winner is not None:
                    return pool.winner.image.blob, tuple(s.graph for s in pool.winner.searches)
                return None

            def pending():
                return pool.lower is None or (pool.winner is not None and (
                    witness() != published or last.lower is None or a.cmp(pool.lower, last.lower) > 0))

            def reserve():
                replay_time = estimated_replay if checked_images is None else 0
                return 1.25 * (replay_time + max(check_time, estimated_replay / 4, 0.01)) + 0.01

            def publish(candidate):
                nonlocal last, check_time
                started = monotonic()
                require(verify(problem, candidate, _prepare=prepare, _check=check),
                        "H3 search result failed verification")
                last = candidate
                check_time = monotonic() - started

            def checkpoint(strong):
                nonlocal published
                if pool.winner is not None and witness() != published:
                    publish(Result("feasible", pool.winner.image.blob, pool.winner.graph(), pool.upper))
                    published = witness()
                for compact in (True, False) if strong else (True,):
                    proofs, lower = pool.bundles(compact=compact)
                    if pool.winner is None:
                        if lower is None:
                            publish(Result("infeasible", proof=proofs))
                            return
                        continue
                    if last.lower is not None and a.cmp(lower, last.lower) <= 0:
                        continue
                    gap, passes = comparison(pool.winner.image, pool.upper, lower)
                    status = "optimal" if not a.cmp(pool.upper, lower) else (
                        "within_gap" if passes else "feasible")
                    publish(replace(last, status=status, proof=proofs, lower=lower,
                                    gap=gap, meets_target=passes))
                    if passes:
                        return

            def halved():
                if last.lower is None or not last.total or pool.upper is None:
                    return False

                def multiply(left, right):
                    return a.ranks((i * j, x * y) for i, x in left for j, y in right)

                old_gap = a.sub(last.total, last.lower)
                gap = a.sub(pool.upper, pool.lower)
                return bool(old_gap) and a.cmp(a.scale(multiply(gap, last.total), 2),
                                               multiply(old_gap, pool.upper)) <= 0

            budget.reserve = lambda: reserve() if pending() else 0.0
            turns = pool.turns()
            while True:
                if pool.closed():
                    checkpoint(strong=True)
                    return last
                if pending() and (float(budget.remaining()) <= reserve() or
                                  pool.swept and (published is None or halved())):
                    checkpoint(strong=pool.swept)
                    if last.meets_target:
                        return last
                if next(turns, False) is False:
                    if pending():
                        checkpoint(strong=True)
                    return last
    except ResourceLimit:
        return last
    finally:
        try:
            budget.sample_memory()
        finally:
            budget.close_worker()
