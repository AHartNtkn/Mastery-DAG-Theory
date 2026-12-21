"""R2b practice and search over the eligible choices in the R1b scanner."""

from dataclasses import dataclass, replace

from .model import subterms
from .primitive import require
from .replay import verify
from .wake import StopWake, Wake


@dataclass(frozen=True, slots=True)
class Prompt:
    presentation: object
    request: object
    raw: tuple


@dataclass(frozen=True, slots=True)
class Checkpoint:
    request: object
    ticks: int
    certificate: object


@dataclass(frozen=True, slots=True)
class Route:
    choices: tuple
    run: object
    checkpoints: tuple[Checkpoint, ...]


@dataclass(frozen=True, slots=True)
class Evaluation:
    cost: int | None
    runs: tuple[Route, ...]
    winner: Route | None

    @property
    def checkpoint_cost(self):
        return min((check.ticks for route in self.runs for check in route.checkpoints),
                   default=None)


def projected_request(request, indices):
    if (not 0 < len(indices) < len(request.goals)
            or indices != tuple(sorted(set(indices)))
            or any(not 0 <= i < len(request.goals) for i in indices)):
        raise ValueError("practice requires an ordered proper subset of goal conjuncts")
    goals = tuple(request.goals[i] for i in indices)
    symbols = {t.symbol for atom in goals for arg in atom.args
               for t in subterms(arg) if t.kind == "var"}
    outputs = tuple(item for item in request.outputs if item[0] in symbols)
    return replace(request, goals=goals, outputs=outputs)


class TaskWake(Wake):
    def __init__(self, prompt, library, cap, projection, choices, fork):
        super().__init__(prompt.presentation, prompt.request, prompt.raw, library, cap)
        self.full_request = prompt.request
        self.projection = projected_request(prompt.request, projection) if projection else None
        self.checkpoints = []
        self.choices = choices
        self.fork = fork
        self.choice_index = 0
        self.fork_width = 0

    def initialize(self):
        super().initialize()
        if self.projection is not None:
            self.request = self.projection

    def choose_dispatch(self, candidates):
        candidates.sort(key=lambda candidate: candidate.rank)
        if not self.fork or len(candidates) == 1:
            return candidates[0]
        if self.choice_index == len(self.choices):
            self.fork_width = len(candidates)
            raise StopWake("fork")
        index = self.choices[self.choice_index]
        self.choice_index += 1
        return candidates[index]

    def finish_phase(self, recipes):
        certificate = self.finish(recipes)
        if self.request is self.projection:
            verify(self.presentation, self.request, self.raw_prompt, certificate)
            self.checkpoints.append(Checkpoint(self.request, self.ledger.ticks, certificate))
            self.request = self.full_request
            return None
        if self.checkpoints:
            checkpoint, = self.checkpoints
            roots = dict(zip(self.full_request.outputs, certificate.answers, strict=True))
            if tuple(roots[output] for output in checkpoint.request.outputs) != checkpoint.certificate.answers:
                verify(self.presentation, self.full_request, self.raw_prompt, certificate)
                raise StopWake("checkpoint roots changed")
        return certificate


def evaluate_wake(prompt, library, *, cap, mode="committed", projection=()):
    """Exhaust paid prefixes by replaying deterministic choice transcripts."""
    if type(cap) is not int or cap < 0 or mode not in {"committed", "best"}:
        raise ValueError("Wake requires a nonnegative tick cap and a fixed choice mode")
    pending = [()]
    routes = []
    while pending:
        choices = pending.pop()
        search = TaskWake(prompt, library, cap, projection, choices, mode == "best")
        run = search.run()
        require(search.choice_index == len(choices), "choice transcript diverged")
        routes.append(Route(choices, run, tuple(search.checkpoints)))
        if search.fork_width:
            pending.extend(choices + (i,) for i in reversed(range(search.fork_width)))
    winner = min((route for route in routes if route.run.stop == "checked"),
                 key=lambda route: (route.run.ledger.ticks, route.choices), default=None)
    return Evaluation(winner.run.ledger.ticks if winner else None, tuple(routes), winner)
