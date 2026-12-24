"""Wake, verify and compress one H1 library using training tasks alone."""

from dataclasses import replace

from ..h1 import Clause, Def, Guard, Library, Op, Profile, validate
from ..h1.syntax import ordinal, require
from .model import (
    Budget, FrozenLibrary, LearnResult, LedgerRecord, Pricing, Work, WorkLimit,
    checked_image, row_key, score_image, validate_prefix, validate_rows,
)
from .reuse import ReuseIndex, observed_modes, reuse


def _skeleton(library, signature, public_sorts, route):
    head = (*signature.entries, signature.answer)
    entry = Def(head, tuple(Clause(guard, ()) for guard in route or (Guard(),)))
    if library is None:
        return Library(public_sorts, (), (entry,), 0)
    if route is not None:
        return library

    def relocate(box):
        return (replace(box, auxiliary=box.auxiliary + 1)
                if box.op in (Op.CALL, Op.SPLIT) else box)

    old = tuple(Def(definition.sorts, tuple(
        Clause(clause.guard, tuple(map(relocate, clause.boxes))) for clause in definition.clauses
    )) for definition in library.definitions)
    return replace(library, definitions=(entry, *old))


def learn(tasks, signature, public_sorts, *, schedule=(Budget(),), sleep_budget=100_000,
          profile=Profile(), pricing=Pricing()):
    """Learn from admitted training rows and freeze the best verified full image.

    The caller supplies provenance admission and whole-response predicates.
    Each candidate's score is computed on the full proposed training multiset.
    """
    from .search import cegis, public_case
    from .sleep import proposals

    tasks, public_sorts, schedule = tuple(tasks), tuple(public_sorts), tuple(schedule)
    task_ids = tuple(task.task_id for task in tasks)
    require(tasks and len(set(task_ids)) == len(tasks), "task IDs must be unique and nonempty")
    require(schedule and all(isinstance(b, Budget) for b in schedule), "invalid Wake schedule")
    require(ordinal(sleep_budget, None), "invalid Sleep budget")
    require(isinstance(profile, Profile) and isinstance(pricing, Pricing), "invalid learner settings")

    empty = _skeleton(None, signature, public_sorts, None)
    validate_prefix(empty, signature, public_sorts)
    validate(empty, signature)
    for task in tasks:
        validate_rows(empty, signature, task.rows)
    ordered = tuple(tuple(sorted(task.rows, key=row_key)) for task in tasks)
    route, arms, route_truncated = public_case(tasks, empty, signature, Work(schedule[0].b))
    truncations = [("public_case",)] if route_truncated else []
    counterexamples = []
    ledger = []
    mode_history = {}
    cache = {}
    covered = ()
    incumbent = None

    def rows_for(indices):
        return tuple(row for i in indices for row in ordered[i])

    def check(candidate, target, phase):
        if candidate is None:
            return None, None, None
        try:
            image, library = checked_image(candidate, signature, public_sorts, profile)
        except ValueError:
            return None, None, None
        key = image, target
        if key in cache:
            report = cache[key]
        else:
            rows = rows_for(target)
            report = score_image(image, library, signature, profile, pricing, rows)
            cache[key] = report
            if not report.failures:
                for mode in observed_modes(library, image, rows, report.runs):
                    mode_history[(mode.kind, mode.record, mode.mask, image, target)] = mode
                ledger.append(LedgerRecord(tuple(task_ids[i] for i in target), phase, image, report))
        return image, library, report

    def sleep(image, library, report, target):
        while True:
            best = (report.J, report.B, image)
            chosen = None
            try:
                for candidate in proposals(library, signature, Work(sleep_budget)):
                    blob, new, trial = check(candidate, target, "sleep")
                    if trial is None or trial.failures:
                        continue
                    if any(before.output != after.output
                           for before, after in zip(report.runs, trial.runs)):
                        raise AssertionError("Sleep changed a certified training spelling")
                    key = trial.J, trial.B, blob
                    if trial.J < report.J and key < best:
                        best, chosen = key, (blob, new, trial)
            except WorkLimit:
                truncations.append(("sleep", tuple(task_ids[i] for i in target)))
            if chosen is None:
                return library
            image, library, report = chosen

    def grow(budget, task, target):
        work = Work(budget.b)
        image, library, report = check(incumbent, target, "unchanged")
        if report is not None and not report.failures:
            return sleep(image, library, report, target)

        arm = None if route is None else arms[task]
        requested = target if arm is None else (task,)
        base = _skeleton(incumbent, signature, public_sorts, route)
        modes = ReuseIndex(base, tuple(mode_history.values()), exclude=(0,))

        try:
            if incumbent is not None:
                for candidate in reuse(base, signature, profile, budget, work,
                                        rows_for(requested), arm, modes):
                    image, library, report = check(candidate, target, "reuse")
                    if report is not None and not report.failures:
                        return sleep(image, library, report, target)

            training = tuple((i, j, row) for i in target for j, row in enumerate(ordered[i]))
            memo_rows = ()
            if arm is not None and incumbent is not None:
                _, _, previous = check(incumbent, covered, "unchanged")
                memo_rows = tuple(replace(row, solved=result.output) for row, result in
                                  zip(rows_for(covered), previous.runs))
            verified = cegis(
                base, signature, profile, budget, work, training, requested,
                lambda candidate: check(candidate, target, "synthesis"),
                lambda new: counterexamples.append(tuple((task_ids[i], j) for i, j in new)),
                route=route, arm=arm, modes=modes, memo_rows=memo_rows,
            )
            return None if verified is None else sleep(*verified, target)
        except WorkLimit:
            truncations.append(("wake", task_ids[task], budget))
            return None

    for budget in schedule:
        grew = True
        while grew and len(covered) < len(tasks):
            grew = False
            for task in range(len(tasks)):
                if task in covered:
                    continue
                target = tuple(sorted((*covered, task)))
                installed = grow(budget, task, target)
                if installed is not None:
                    incumbent, covered, grew = installed, target, True
        if len(covered) == len(tasks):
            break

    uncovered = tuple(task_ids[i] for i in range(len(tasks)) if i not in covered)
    frozen = None
    if not uncovered:
        winner = min((record for record in ledger if record.coverage == task_ids),
                     key=lambda record: record.order)
        frozen = FrozenLibrary(winner.image, signature, public_sorts, profile,
                               winner.report.pricing, winner.report)
    return LearnResult(frozen, tuple(ledger), tuple(mode_history.values()), uncovered,
                       bool(truncations), tuple(truncations), tuple(counterexamples))
