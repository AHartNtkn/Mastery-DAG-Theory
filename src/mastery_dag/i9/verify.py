"""I9 execution, demonstrated transfer, and verification of teaching orders."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from itertools import accumulate
from typing import NamedTuple

from .paper import BLANK, ZERO, Invalid, add, idle, require, validate_library, validate_problem


class Run(NamedTuple):
    paper: dict
    footprint: tuple
    ticks: int
    area: int
    trace: list
    visits: list
    calls: list


@lru_cache(maxsize=1024)
def _row_index(table, destination):
    matches = {}
    for row in table:
        key = row[:destination] + row[destination + 1:]
        matches[key] = None if key in matches else row
    return matches


def run(problem, definitions, root, question, poll=idle, *,
        ids=None, off=None, change=None, start=None, judge=True):
    """Execute a statically validated library on northwest-normalized paper.

    Pass the structural identifiers from validate_library to record evidence.
    """
    if start is None:
        start = question.ink, ZERO, (0, 0, question.width - 1, question.height - 1)
    ink, origin, footprint = start
    paper = dict(ink)
    max_ink = problem.max_ink
    if change is not None and change[0] == "cell":
        _, location, value = change
        if value is BLANK:
            paper.pop(location, None)
        else:
            max_ink += location not in paper
            paper[location] = value

    ticks = 1
    trace, visits, calls = [], [], []
    committed = set()
    recording = ids is not None

    def area():
        left, top, right, bottom = footprint
        return (right - left + 1) * (bottom - top + 1)

    def touch(location):
        nonlocal footprint
        left, top, right, bottom = footprint
        x, y = location
        if not (left <= x <= right and top <= y <= bottom):
            footprint = min(left, x), min(top, y), max(right, x), max(bottom, y)
            require(area() <= problem.max_footprint)

    def pay(amount):
        nonlocal ticks
        ticks += amount
        require(ticks <= problem.max_ticks)

    def execute(body, entry, path, enclosing, frames):
        for index, statement in enumerate(body):
            site = path + (index,)
            operation = statement[0]
            focus = entry
            parent = enclosing
            incoming = False
            advances = []
            while True:
                poll()
                phase = site, focus, frames, incoming
                if off is not None and phase == off[:-1] and frozenset(paper.items()) == off[-1]:
                    break
                owner = len(visits)
                observations = []
                if recording:
                    visits.append((phase + (frozenset(paper.items()),), parent, observations))

                def emit(token, weight, detail=None, fact=None):
                    if recording:
                        trace.append((token, weight, fact, owner, detail))

                def sample(offset, source=True):
                    location = add(focus, offset)
                    touch(location)
                    value = paper.get(location, BLANK)
                    if recording and source and location not in committed:
                        observations.append(("cell", location, value))
                    return value

                def test(guard):
                    kind, polarity, offset, *operand = guard
                    if kind == "F":
                        location = add(focus, offset)
                        touch(location)
                        x, y = location
                        value = 0 <= x < question.width and 0 <= y < question.height
                        if change is not None and change[:2] == ("frame", location):
                            value = change[2]
                        if recording:
                            observations.append(("frame", location, value))
                        detail = (value,)
                    else:
                        left = sample(offset)
                        right = sample(operand[0]) if kind == "E" else (
                            BLANK if kind == "B" else operand[0]
                        )
                        value = left == right
                        detail = left, right
                    pay(2 + (kind == "E"))
                    return value == polarity, 9 + (kind == "E"), detail

                if operation in ("C", "P", "R"):
                    fact = None
                    if operation == "R":
                        _, table, offsets, output = statement
                        values = tuple(sample(offset, port != output)
                                       for port, offset in enumerate(offsets))
                        pay(len(offsets) + len(table) + 2)
                        key = values[:output] + values[output + 1:]
                        row = _row_index(table, output).get(key)
                        require(values[output] is BLANK and row is not None)
                        destination, value = offsets[output], row[output]
                        weight, fact = len(offsets) + 16, (table, row)
                    else:
                        _, operand, destination = statement
                        value = sample(operand) if operation == "C" else operand
                        require(sample(destination, False) is BLANK)
                        pay(2 + (operation == "C"))
                        weight = 9 + (operation == "C")
                    location = add(focus, destination)
                    if recording:
                        committed.add(location)
                    if value is not BLANK:
                        paper[location] = value
                        require(len(paper) <= max_ink)
                    emit(statement, weight, value, fact)
                elif operation == "I":
                    _, guard, true_body, false_body = statement
                    outcome, weight, detail = test(guard)
                    emit(("I", guard, outcome), weight, detail)
                    yield true_body if outcome else false_body, focus, site + (outcome,), owner, frames
                elif operation == "A":
                    _, direction, inner = statement
                    neighbor = add(focus, direction)
                    pay(1)
                    touch(neighbor)
                    emit(("out", direction), 1, neighbor)
                    yield inner, neighbor, site, owner, frames
                    pay(1)
                    emit(("back", direction), 1, focus)
                elif operation == "K":
                    callee = statement[1]
                    pay(1)
                    if recording:
                        emit(("K", ids[callee]), 1)
                        before = paper.copy(), focus, footprint
                        left = len(trace)
                    yield definitions[callee], focus, site, owner, frames
                    if recording:
                        calls.append((callee, before, left, len(trace),
                                      paper.copy(), footprint, len(site)))
                elif operation == "W":
                    _, direction, guard, iteration, final = statement
                    if incoming:
                        pay(1)
                        advances.append((owner, focus))
                        focus = add(focus, direction)
                        touch(focus)
                        emit((">", direction), 1, focus)
                    pay(1)
                    emit(("iter", direction, guard), 1, focus)
                    context = frames + ((entry, focus),)
                    yield iteration, focus, site + (0,), owner, context
                    outcome, weight, detail = test(guard)
                    emit(("stop", direction, guard, outcome), weight, detail)
                    if outcome:
                        yield final, focus, site + (1,), owner, context
                    else:
                        incoming = direction != ZERO
                        parent = owner
                        continue
                else:
                    raise Invalid("unknown statement")
                break
            for owner, location in reversed(advances):
                pay(1)
                emit(("<", direction), 1, location)

    require(ticks <= problem.max_ticks and area() <= problem.max_footprint
            and len(paper) <= max_ink)
    # Resume the caller's scope after its child has restored focus.
    scopes = [execute(definitions[root], origin, (), None, ())]
    while scopes:
        child = next(scopes[-1], None)
        if child is None:
            scopes.pop()
        elif child[0]:
            scopes.append(execute(*child))
    if judge:
        if question.answer is not None:
            require(all(paper.get(location, BLANK) == value
                        for location, value in question.answer.items()))
        if question.predicate is not None:
            region = question.inside if question.answer is None else question.answer.__contains__
            require(question.predicate(question, {
                cell: value for cell, value in paper.items() if region(cell)
            }))
    return Run(paper, footprint, ticks, area(), trace, visits, calls)


def evidence(problem, definitions, poll=idle):
    """Collect original exercises and group their work by common supplier sets."""
    validate_problem(problem)
    ids, length, unused_facts = validate_library(problem, definitions, poll=poll)
    exercises, observations, originals = defaultdict(list), [], []
    total_ticks = peak_area = 0

    def trace_values(trace):
        return [(token, weight, fact, detail) for token, weight, fact, _, detail in trace]

    for root, questions in problem.requests.items():
        for question in questions:
            poll()
            occurrence = len(originals)
            originals.append((root, question))
            original = run(problem, definitions, root, question, poll, ids=ids)
            total_ticks += original.ticks
            peak_area = max(peak_area, original.area)
            spans = [(root, 0, len(original.trace), 0)]
            for callee, before, left, right, paper, footprint, depth in original.calls:
                if callee in problem.requests:
                    continue
                replay = run(problem, definitions, callee, question, poll,
                             ids=ids, start=before, judge=False)
                require(replay.paper == paper and replay.footprint == footprint
                        and trace_values(replay.trace) == trace_values(original.trace[left:right]))
                spans.append((callee, left, right, depth))

            marks = []
            observed = {}
            for key, parent, samples in original.visits:
                try:
                    run(problem, definitions, root, question, poll, off=key)
                except Invalid:
                    marked = parent is None or marks[parent]
                else:
                    marked = False
                marks.append(marked)
                if marked:
                    observed.update(((kind, location), value) for kind, location, value in samples)
            observations.append(observed)

            for vertex, left, right, depth in spans:
                positions = []
                for token, weight, fact, owner, _ in original.trace[left:right]:
                    site = original.visits[owner][0][0][depth:] if marks[owner] else None
                    positions.append((token, weight, fact, site))
                exercises[vertex].append((occurrence, positions))
            unused_facts.difference_update(fact for _, _, fact, _, _ in original.trace)
    require(not unused_facts)

    @cache
    def substitution_fails(occurrence, key, value):
        root, question = originals[occurrence]
        try:
            run(problem, definitions, root, question, poll, change=key + (value,))
        except Invalid:
            return True
        return False

    def has_contrast(occurrences):
        seen = defaultdict(lambda: defaultdict(list))
        for occurrence in sorted(occurrences):
            poll()
            for key, value in observations[occurrence].items():
                for earlier_value, earlier_occurrences in seen[key].items():
                    if earlier_value != value and (
                        substitution_fails(occurrence, key, earlier_value)
                        or any(substitution_fails(earlier, key, value)
                               for earlier in earlier_occurrences)
                    ):
                        return True
                seen[key][value].append(occurrence)
        return False

    breadth, patterns, facts = {}, defaultdict(set), defaultdict(set)
    for vertex, samples in exercises.items():
        sites = defaultdict(set)
        for occurrence, positions in samples:
            for _, _, _, site in positions:
                if site is not None:
                    sites[site].add(occurrence)
        recurring = {site for site, occurrences in sites.items()
                     if len(occurrences) > 1 and has_contrast(occurrences)}
        strings, repertoire = set(), set()
        for _, positions in samples:
            word = tuple(token for token, _, _, _ in positions)
            strings.add(word)
            if word and all(site in recurring for _, _, _, site in positions):
                patterns[word].add(vertex)
            for _, _, fact, site in positions:
                if fact is not None:
                    repertoire.add(fact)
                    if site in recurring:
                        facts[fact].add(vertex)
        breadth[vertex] = len(strings) + len(repertoire)

    by_first = defaultdict(list)
    for pattern, suppliers in patterns.items():
        by_first[pattern[0]].append((pattern, suppliers))
    work = {}
    for vertex, samples in exercises.items():
        rows = set()
        for _, positions in samples:
            poll()
            word = tuple(token for token, _, _, _ in positions)
            unmarked = list(accumulate((site is None for _, _, _, site in positions), initial=0))
            procedural = [set() for _ in positions]
            for left, token in enumerate(word):
                for pattern, suppliers in by_first[token]:
                    right = left + len(pattern)
                    if (right <= len(word) and unmarked[left] == unmarked[right]
                            and word[left:right] == pattern):
                        for covered in procedural[left:right]:
                            covered.update(suppliers)
            costs = Counter()
            for suppliers, (_, weight, fact, site) in zip(procedural, positions):
                costs[frozenset(suppliers - {vertex})] += weight
                if fact is not None:
                    supporting = facts[fact] - {vertex} if site is not None else ()
                    costs[frozenset(supporting)] += 8
            rows.add(frozenset(costs.items()))
        work[vertex] = rows
    return (length, total_ticks, peak_area), breadth, work


def load(rows, ancestors, rho):
    """Peak exercise load, with cold-work weights stored in eighths."""
    numerator, denominator = rho.numerator, rho.denominator
    peak = max(sum(weight * (numerator if suppliers & ancestors else denominator)
                   for suppliers, weight in row) for row in rows)
    return 1 + Fraction(peak, 8 * denominator)


def closure(vertices, covers):
    ancestors = {vertex: set() for vertex in vertices}
    for source, target in covers:
        ancestors[target].add(source)
    for source in ancestors:
        for prior in ancestors.values():
            if source in prior:
                prior.update(ancestors[source])
    require(all(vertex not in prior for vertex, prior in ancestors.items()))
    return ancestors


def priced_base(problem, base):
    length, ticks, area = base
    prices = problem.prices
    return prices.b * length + prices.t * ticks + prices.p * area


def verify(problem, definitions, vertices, covers, poll=idle):
    """Recompute feasibility and the objective from the public inputs."""
    base, breadth, work = evidence(problem, definitions, poll)
    vertices, covers = set(vertices), set(covers)
    roots = problem.requests.keys()
    require(roots <= vertices <= work.keys())
    require(all(source in vertices and target in vertices for source, target in covers))
    ancestors = closure(vertices, covers)
    require(all(any(vertex in ancestors[root] for root in roots) for vertex in vertices - roots))
    prices = problem.prices
    peaks = {vertex: load(work[vertex], ancestors[vertex], prices.rho)
             for vertex in sorted(vertices)}
    require(max(peaks.values()) <= prices.H)
    for source, target in covers:
        poll()
        prior = ancestors[target]
        require(not any(source in ancestors[other] for other in prior))
        require(load(work[target], prior - {source}, prices.rho) > peaks[target])
    total_breadth = sum(breadth[vertex] for vertex in vertices)
    penalty = sum(max(0, peak - prices.c) for peak in peaks.values())
    objective = (priced_base(problem, base) + prices.s * len(vertices) + prices.e * len(covers)
                 + prices.alpha * total_breadth + prices.gamma * penalty)
    return objective, base, total_breadth, peaks
