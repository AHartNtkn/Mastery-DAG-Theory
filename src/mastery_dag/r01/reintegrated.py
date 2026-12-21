"""R3 compiler from bare R0 prompts and a separate checked-plan entry point."""

from collections import defaultdict
from dataclasses import dataclass, field, replace
from fractions import Fraction

from .graph_id import graph_key
from .primitive import require
from .replay import verify
from .sleep import Plan, Prices, bits, fresh_order, raw_body_size, reprice, sleep
from .task_search import Prompt, evaluate_wake
from .wake import CAP, wake


TICKS = Prices(16, 16, 16, 24, 1, 1, 1)


@dataclass(frozen=True, slots=True)
class Preparation:
    cost: int | Fraction
    kept: tuple[tuple[int, ...], ...]
    decisions: tuple


@dataclass(frozen=True, slots=True)
class Entry:
    run: int
    position: int
    path: tuple[tuple[int, int], ...]
    callee: int
    bucket: int
    passing: int


@dataclass(frozen=True, slots=True)
class Dictionary:
    plan: Plan
    library: tuple
    ids: tuple
    order: tuple[int, ...]
    sites: dict
    samples: tuple
    certificates: tuple
    source: str
    prices: Prices
    training: tuple = ()
    learned: object = None

    @property
    def full(self):
        return (1 << len(self.ids)) - 1

    def index(self, skill):
        return self.library.index(skill)

    def reference(self, s):
        def tariff(owner):
            skill = self.plan.library[owner]
            p = self.prices
            return p.retrieval + p.parameter * skill.p + p.guard * skill.g + p.success

        def body(owner):
            skill = self.plan.library[owner]
            return self.prices.preparation * raw_body_size(skill, self.plan.library) + sum(
                min(tariff(child), body(child)) for _, child, *_ in skill.calls)

        owner = self.order[s]
        return min(tariff(owner), self.prices.header + body(owner))

    def preparation(self, V, s, M):
        if not 0 <= s < len(self.ids) or not 0 <= M <= V <= self.full or M & ~V or not (
                V & (1 << s)) or M & (1 << s):
            raise ValueError("preparation requires a selected, unmastered head and M subset V")
        canonical = {old: i for i, old in enumerate(self.order)}
        owner = self.order[s]
        p = self.prices

        def body(current, path):
            skill = self.plan.library[current]
            exposed = p.preparation * raw_body_size(skill, self.plan.library)
            decisions, kept = [], []
            for offset, child, *_ in skill.calls:
                site = (*path, offset)
                inline_cost, inline_decisions, inline_kept = body(child, site)
                choice = inline_cost, ("inline", inline_decisions), inline_kept
                if M & (1 << canonical[child]):
                    reserve = max(p.retrieval + sum(p.parameter * self.library[i].p
                                                   + p.guard * self.library[i].g
                                                   for i in bits(entry.bucket & V))
                                  + p.success * (entry.passing & V).bit_count()
                                  for entry in self.sites[owner, site])
                    choice = min(choice, (reserve, ("keep", ()), (site,)))
                exposed += choice[0]
                decisions.append((offset, choice[1]))
                kept.extend(choice[2])
            return exposed, tuple(decisions), tuple(kept)

        cost, decisions, kept = body(owner, ())
        return Preparation(p.header + cost, kept, decisions)


def checked_plan(samples, plan, *, prices=TICKS):
    """Check written calls at their primitive prefixes and index path reserves."""
    samples = tuple(samples)
    theory = samples[0].presentation.theory if samples else None
    for sample in samples:
        require(sample.presentation.theory == theory
                and sample.presentation.representation == samples[0].presentation.representation,
                "a plan must share one theory and representation")
        verify(sample.presentation, sample.request, sample.raw, sample.certificate)
    require(samples or not plan.library, "each definition needs a concrete witness")
    for skill in plan.library:
        end = 0
        require(bool(skill.steps), "an empty open graph cannot be a definition")
        for offset, child, *_ in skill.calls:
            require(0 <= child < len(plan.library), "undefined child")
            size = len(plan.library[child].steps)
            require(end <= offset and 0 < size < len(skill.steps)
                    and offset + size <= len(skill.steps), "overlapping or non-descending call")
            end = offset + size

    keys = tuple(graph_key(skill, theory) for skill in plan.library)
    require(len(set(keys)) == len(keys), "duplicate open graph")
    order = tuple(sorted(range(len(keys)), key=keys.__getitem__))
    canonical = {old: i for i, old in enumerate(order)}
    sites = defaultdict(list)
    seen = set()
    certificates = []
    for sample, nodes in zip(samples, plan.runs, strict=True):
        replay_order = tuple(i for node in nodes for i in node.vertices)
        require(tuple(sorted(replay_order)) == tuple(range(len(sample.kernel.vertices))),
                "written run must partition its primitive vertices")
        for node in nodes:
            require((len(node.vertices) == 1 and not node.binding) if node.callee is None
                    else (0 <= node.callee < len(plan.library)
                          and len(node.vertices) == len(plan.library[node.callee].steps)),
                    "invalid written run instruction")
        _, cert, _, _ = fresh_order(sample, replay_order)
        verify(sample.presentation, sample.request, sample.raw, cert)
        certificates.append(cert)

    def observe(run, position, path, callee, bucket, passing):
        seen.add(callee)
        entry = Entry(run, position, path, canonical[callee],
                      sum(1 << canonical[i] for i in bucket),
                      sum(1 << canonical[i] for i in passing))
        for depth, (owner, _) in enumerate(path[1:], 1):
            sites[owner, tuple(offset for _, offset in path[depth:])].append(entry)

    reprice(samples, plan, prices, observe=observe)
    require(seen == set(range(len(keys))), "a definition has no checked unfolding")
    return Dictionary(plan, tuple(plan.library[i] for i in order), tuple(keys[i] for i in order),
                      order, {key: tuple(rows) for key, rows in sites.items()}, samples,
                      tuple(certificates), "conditional", prices)


def conditional_plan(corpus, *, learned=None, sleep_seconds=None):
    """Evaluate a witnessed R2 plan conditionally."""
    corpus = tuple(corpus)
    if learned is None:
        learned = sleep(corpus, seconds=sleep_seconds, canonical_ties=True)
    else:
        require(tuple(row[:3] for row in corpus)
                == tuple((s.presentation, s.request, s.raw) for s in learned.aligned),
                "frozen plan belongs to a different corpus")
        for row in corpus:
            verify(*row[:4])
    require(learned.completed, "Sleep did not finish")
    return replace(checked_plan(learned.aligned, learned.plan), learned=learned)


def discover(presentation, training, *, cap=CAP, sleep_seconds=None):
    """Run empty-library Wake on ordered (request, raw trees, multiplicity) rows."""
    if type(cap) is not int or cap < 0:
        raise ValueError("discovery requires a nonnegative tick cap")
    corpus, runs = [], []
    for request, raw, multiplicity in training:
        if request not in presentation.requests or type(multiplicity) is not int or multiplicity < 1:
            raise ValueError("training needs declared prompts and positive integer multiplicities")
        for _ in range(multiplicity):
            run = wake(presentation, request, raw, cap=cap)
            runs.append(run)
            if run.certificate is not None:
                corpus.append((presentation, request, raw, run.certificate))
    learned = sleep(corpus, seconds=sleep_seconds, canonical_ties=True)
    require(learned.completed, "Sleep did not finish")
    return replace(checked_plan(learned.aligned, learned.plan), source="cold",
                   training=tuple(runs), learned=learned)


@dataclass(frozen=True, slots=True)
class Case:
    prompt: Prompt
    cap: int
    mass: Fraction = Fraction(1)
    mode: str = "committed"
    projection: tuple[int, ...] = ()
    depth: int | None = None

    def evaluate(self, library):
        if self.mode == "peer":
            from .peer import PeerSearch

            if self.projection or self.depth is None:
                raise ValueError("peer case needs a depth and no practice projection")
            return PeerSearch(self.prompt.presentation, self.prompt.request, self.prompt.raw, library,
                              depth=self.depth, cap=self.cap).run()
        if self.depth is not None:
            raise ValueError("Wake case cannot use peer settings")
        return evaluate_wake(self.prompt, library, cap=self.cap, mode=self.mode,
                             projection=self.projection)


@dataclass(frozen=True, slots=True)
class Task:
    cases: tuple[Case, ...]
    bound: Fraction
    weight: Fraction = Fraction(1)


@dataclass(frozen=True, slots=True)
class Settings:
    threshold: Fraction
    weights: tuple = (1, 1, 1, 1)
    beta: Fraction = Fraction(1)
    c0: Fraction = Fraction(1)
    gamma: Fraction = Fraction(0)

    def overload(self, L, R):
        return self.beta * R + (L - R) + self.gamma * max(0, L - max(self.c0, R))


@dataclass(frozen=True, slots=True)
class Compilation:
    dictionary: Dictionary
    tasks: tuple[Task, ...]
    settings: Settings
    rows: object
    evaluations: dict = field(repr=False)
    cuts: dict = field(repr=False)
    manifest: object = field(default=None, repr=False)


def rational(x):
    if type(x) not in (int, Fraction):
        raise ValueError("R3 numerical parameters must be exact rationals")
    return Fraction(x)


def compile_rows(dictionary, tasks, settings):
    """Compile every terminal and nested preparation row, including failures."""
    from .r3_solvers import Rows

    tasks = tuple(tasks)
    t, beta, c0, gamma = map(rational, (settings.threshold, settings.beta, settings.c0, settings.gamma))
    weights = tuple(map(rational, settings.weights))
    if (not tasks or t <= 0 or not 0 <= beta <= 1 or c0 <= 0 or gamma < 0
            or len(weights) != 4 or min(weights) < 0 or not any(weights)):
        raise ValueError("invalid R3 settings or empty task family")
    task_weights = tuple(rational(task.weight) for task in tasks)
    presentation = next((s.presentation for s in dictionary.samples),
                        tasks[0].cases[0].prompt.presentation if tasks[0].cases else None)
    for task in tasks:
        if (not task.cases or rational(task.bound) <= 0 or rational(task.weight) <= 0
                or any(rational(case.mass) <= 0 for case in task.cases)
                or sum(case.mass for case in task.cases) != 1):
            raise ValueError("each task needs positive rational bound, weight and probability law")
        first = task.cases[0]
        for case in task.cases:
            p = case.prompt.presentation
            require((p.theory, p.representation) == (presentation.theory, presentation.representation)
                    and case.prompt.request in p.requests, "expected a declared task in the common theory")
            require((case.prompt.request, case.mode, case.projection, case.depth)
                    == (first.prompt.request, first.mode, first.projection, first.depth),
                    "a task profile must fix the request, evaluation mode, projection and peer depth")

    size = len(dictionary.ids)
    references = tuple(dictionary.reference(s) for s in range(size))
    evaluations, cuts, load, charge, demands = {}, {}, {}, {}, {}
    for V in range(1 << size):
        library = tuple(dictionary.library[i] for i in bits(V))
        means = []
        for q, task in enumerate(tasks):
            costs = []
            for x, case in enumerate(task.cases):
                result = case.evaluate(library)
                evaluations[V, q, x] = result
                costs.append(result.cost)
            if all(cost is not None and cost <= task.bound for cost in costs):
                means.append(sum(case.mass * cost for case, cost in zip(task.cases, costs)))
        if len(means) == len(tasks):
            demands[V] = tuple(means)
        for s in bits(V):
            available = V ^ (1 << s)
            M = available
            while True:
                key = V, s, M
                cut = dictionary.preparation(V, s, M)
                require(cut.cost >= references[s], "fan-free reference exceeds actual cost")
                cuts[key] = cut
                load[key] = cut.cost
                charge[key] = settings.overload(cut.cost, references[s])
                if M == 0:
                    break
                M = (M - 1) & available
    return Compilation(dictionary, tasks, settings,
                       Rows(size, t, weights, load, charge, demands, task_weights), evaluations, cuts)


@dataclass(frozen=True, slots=True)
class Manifest:
    presentation: object
    training: tuple
    tasks: tuple[Task, ...]
    settings: Settings
    discovery_cap: int = CAP
    sleep_seconds: float | None = None

    def compile(self):
        require(all(case.prompt.presentation == self.presentation
                    for task in self.tasks for case in task.cases),
                "evaluation must use the manifest's R0 declaration")
        dictionary = discover(self.presentation, self.training, cap=self.discovery_cap,
                              sleep_seconds=self.sleep_seconds)
        return replace(compile_rows(dictionary, self.tasks, self.settings), manifest=self)


@dataclass(frozen=True, slots=True)
class Construction:
    compilation: Compilation
    certificate: object

    @property
    def winner(self):
        return self.certificate.winner


def compile_r0(presentation, training, tasks, settings, *, discovery_cap=CAP, sleep_seconds=None):
    return Manifest(presentation, tuple(training), tuple(tasks), settings,
                    discovery_cap, sleep_seconds).compile()


def construct_r0(manifest):
    from .r3_solvers import branch_and_bound

    compilation = manifest.compile()
    return Construction(compilation, branch_and_bound(compilation.rows))


def verify_construction(result):
    from .r3_solvers import verify_certificate

    original = result.compilation

    def regenerate():
        fresh = original.manifest.compile()
        require(fresh.dictionary.ids == original.dictionary.ids
                and fresh.dictionary.plan == original.dictionary.plan
                and fresh.dictionary.certificates == original.dictionary.certificates
                and fresh.dictionary.sites == original.dictionary.sites
                and fresh.cuts == original.cuts and fresh.rows == original.rows,
                "fresh replay did not regenerate the compiled dictionary, cuts and rows")
        return fresh.rows

    return verify_certificate(result.certificate, regenerate)
