"""Exact transfer, prerequisite orders, and direct verification for I5."""

from collections import defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import chain

from .board import CORNERS, Block, Write, _footprint, description_units, validate_schedule
from .machine import Position, _execute


@dataclass(frozen=True)
class Vertex:
    exercises: tuple[tuple[Position, ...], ...]
    patterns: frozenset
    facts: frozenset
    single_action: bool = False

    @property
    def breadth(self):
        return len(self.patterns) + len(self.facts)


@dataclass(frozen=True)
class Execution:
    tasks: dict
    practices: dict
    description: int
    ticks: int
    area: int


@dataclass(frozen=True)
class Solution:
    schedules: Mapping[str, Block]
    practices: frozenset
    edges: frozenset
    J: Fraction
    exact: bool = False


def _vertex(exercises, single_action, check):
    patterns = set()
    facts = set()
    for i, exercise in enumerate(exercises, 1):
        if check is not None and i % 128 == 0:
            check()
        pattern = []
        for j, pos in enumerate(exercise, 1):
            if check is not None and j % 128 == 0:
                check()
            pattern.append(pos.pattern)
            if pos.action is not None:
                facts.add((pos.action[0], pos.action[2]))
        patterns.add(exercise[0].action if single_action else tuple(pattern))
    return Vertex(tuple(exercises), frozenset(patterns), frozenset(facts), single_action)


def _practice_windows(shapes, actions, lengths, *, _check_budget=None):
    action_practice = 1 in lengths
    spatial = sorted({length for length in lengths if length > 1})
    units = 0
    for start, action in enumerate(actions):
        if _check_budget is not None and start % 128 == 127:
            _check_budget()
        if action is not None and action_practice:
            yield ("action", *action), start, start + 1
        for length in spatial:
            end = start + length
            if end > len(shapes):
                break
            units += length
            if _check_budget is not None and units >= 128:
                _check_budget()
                units = 0
            yield ("spatial", shapes[start:end]), start, end


def joint_execution(tasks, schedules, caps, practice_lengths=(1,), *, _check_budget=None,
                    _include_single_prompt=False):
    """Replay and collect exercises indexed by signature or practice shape.

    Local proposal ranking can include one-prompt rehearsals. DAG construction
    always applies the witness requirement to the joint workload.
    """
    lengths = tuple(sorted(set(practice_lengths)))
    if any(length < 1 for length in lengths):
        raise ValueError("practice lengths must be positive")
    signatures = {task.signature for task in tasks}
    if not signatures or set(schedules) != signatures:
        raise ValueError("provide exactly one schedule per public signature")

    tables = set().union(*(_footprint(block)[2] for block in schedules.values()))
    description = description_units(schedules)
    if description > caps.max_description:
        raise ValueError("description exceeds cap")
    ticks = area = 0
    corners = {}
    required = defaultdict(list)
    rehearsal = defaultdict(list)
    witnesses = defaultdict(set)
    prompts = {}
    used_rows = defaultdict(set)
    fixed_ports = {}
    for block in set(schedules.values()):
        validate_schedule(block, caps)
        if all(isinstance(op, Write) for op in block):
            fixed_ports[block] = frozenset(port for op in block for port in op.ports)

    @lru_cache(maxsize=1024)
    def replay(block, board, corner):
        return _execute(block, board, corner, caps, _check_budget=_check_budget)

    @lru_cache(maxsize=1024)
    def board_ink(board):
        ink, valid = board._ink_and_alphabet(caps.alphabet, _check_budget)
        if not valid:
            raise ValueError("board glyph outside alphabet")
        return ink

    @lru_cache(maxsize=None)
    def fixed_sites(block, shape, corner):
        r, c = ((n-1)*end for n, end in zip(shape, CORNERS[corner]))
        return frozenset((r+dr, c+dc) for dr, dc in fixed_ports[block]
                         if 0 <= r+dr < shape[0] and 0 <= c+dc < shape[1])

    projected = {}
    for task in tasks:
        signature = task.signature
        if corners.setdefault(signature, task.start_corner) != task.start_corner:
            raise ValueError("a signature must have one starting corner")
        block = schedules[signature]
        for case in task.cases:
            if _check_budget is not None:
                _check_budget()
            board = case.board
            sites = None
            if block in fixed_ports:
                # At a fixed focus only sampled cells and total ink can affect execution.
                sites = fixed_sites(block, board.shape, task.start_corner)
                key = (block, board.shape, task.start_corner, board_ink(board),
                       tuple(board.rows[r][c] for r, c in sites))
                trace = projected.get(key)
                if trace is None:
                    trace = _execute(block, board, task.start_corner, caps,
                                     _check_budget=_check_budget)
                    if len(projected) == 1024:
                        projected.pop(next(iter(projected)))
                    projected[key] = trace
            else:
                trace = replay(block, board, task.start_corner)
            if trace.error is not None:
                raise ValueError(trace.error)
            for i, ((r, c), value) in enumerate(zip(case.answer_region, case.expected), 1):
                if _check_budget is not None and i % 128 == 0:
                    _check_budget()
                result = trace.board if sites is None or (r, c) in sites else board
                if result.rows[r][c] != value:
                    raise ValueError("answer mismatch")
            ticks += trace.ticks
            height, width = case.board.shape
            area = max(area, height * width)
            script = trace.positions
            required[signature].append(script)
            prompt = prompts.setdefault((signature, board), len(prompts))
            shapes, actions = [], []
            for i, pos in enumerate(script, 1):
                if _check_budget is not None and i % 128 == 0:
                    _check_budget()
                shapes.append(pos.shape)
                actions.append(pos.action[:2] if pos.action is not None else None)
                if pos.action is not None:
                    relation, _, row = pos.action
                    used_rows[relation].add(row)
            for key, start, end in _practice_windows(tuple(shapes), actions, lengths,
                                                      _check_budget=_check_budget):
                rehearsal[key].append(script[start:end])
                witnesses[key].add(prompt)

    if set(required) != signatures:
        raise ValueError("each signature requires cases")
    if any(relation.rows != used_rows[relation] for relation in tables):
        raise ValueError("a stored row is unused")
    practices = {}
    for i, (key, exercises) in enumerate(rehearsal.items(), 1):
        if _check_budget is not None and i % 128 == 0:
            _check_budget()
        if _include_single_prompt or len(witnesses[key]) >= 2:
            practices[key] = _vertex(exercises, key[0] == "action", _check_budget)
    return Execution({key: _vertex(exercises, False, _check_budget)
                      for key, exercises in required.items()}, practices, description, ticks, area)


def _coverage(script, actions, grant, check):
    """Return masks for whole positions and individual support units."""
    whole = facts = 0
    if not grant.single_action:
        for length in {len(pattern) for pattern in grant.patterns} - {0}:
            for i in range(len(script) - length + 1):
                if check is not None and i % 128 == 127:
                    check()
                if script[i:i + length] in grant.patterns:
                    whole |= ((1 << length) - 1) << i
    for i, action in enumerate(actions):
        if check is not None and i % 128 == 127:
            check()
        if grant.single_action and action in grant.patterns:
            whole |= 1 << i
        if action is not None and (action[0], action[2]) in grant.facts:
            facts |= 1 << i
    return whole, facts


def _cost(weights, cold, coverage, rho, check):
    whole, facts = coverage
    saved = 0
    for i, j in enumerate(_bits(whole), 1):
        if check is not None and i % 128 == 0:
            check()
        saved += weights[j]
    return cold - (1 - rho) * (saved + facts.bit_count())


def exercise_cost(exercise, mastered, rho, *, _check_budget=None):
    """Price one exercise body, including the deliberate entry."""
    patterns, actions, weights = [], [], []
    for i, pos in enumerate(exercise, 1):
        if _check_budget is not None and i % 128 == 0:
            _check_budget()
        patterns.append(pos.pattern)
        actions.append(pos.action)
        weights.append(pos.cold)
    script = tuple(patterns)
    whole = facts = 0
    for grant in mastered:
        positions, support = _coverage(script, actions, grant, _check_budget)
        whole |= positions
        facts |= support
    return _cost(weights, 1 + sum(weights), (whole, facts & ~whole), rho, _check_budget)


def peak_load(vertex, mastered, rho, *, _check_budget=None):
    grants = tuple(mastered)

    def costs():
        for i, exercise in enumerate(vertex.exercises, 1):
            if _check_budget is not None and i % 128 == 0:
                _check_budget()
            yield exercise_cost(exercise, grants, rho, _check_budget=_check_budget)

    return max(costs())


def lower_bound(prices, *, description=0, ticks=0, area=0, stages=0, covers=0,
                breadth=0, peaks=()):
    """Price forced quantities and optimistic prepared peak loads."""
    return Fraction(
        prices.b * description + prices.t * ticks + prices.p * area
        + prices.s * stages + prices.e * covers + prices.alpha * breadth
        + prices.gamma * sum(max(0, peak - prices.c) for peak in peaks)
    )


def evaluate(tasks, solution, caps, prices, practice_lengths=(1,), *, _check_budget=None):
    """Check a proposed order by replay and return its exact score."""
    execution = joint_execution(tasks, solution.schedules, caps, practice_lengths,
                                _check_budget=_check_budget)
    vertices = dict(execution.tasks)
    for key in solution.practices:
        if key not in execution.practices:
            raise ValueError("practice is ineligible")
        vertices[key] = execution.practices[key]

    parents = {key: set() for key in vertices}
    for a, b in solution.edges:
        if a not in vertices or b not in vertices:
            raise ValueError("edge endpoint is absent")
        parents[b].add(a)

    ancestors = {}
    peaks = []
    while len(ancestors) < len(vertices):
        ready = [key for key in vertices if key not in ancestors and parents[key] <= ancestors.keys()]
        if not ready:
            raise ValueError("prerequisites must be acyclic")
        for key in ready:
            direct = parents[key]
            indirect = set().union(*(ancestors[parent] for parent in direct))
            if direct & indirect:
                raise ValueError("a prerequisite edge is not a cover")
            earlier = direct | indirect
            ancestors[key] = earlier
            vertex = vertices[key]
            peak = peak_load(vertex, (vertices[a] for a in earlier), prices.rho,
                             _check_budget=_check_budget)
            if peak > prices.H:
                raise ValueError("peak load exceeds ceiling")
            for parent in direct:
                withdrawn = peak_load(vertex, (vertices[a] for a in earlier - {parent}), prices.rho,
                                      _check_budget=_check_budget)
                if withdrawn <= peak:
                    raise ValueError("cover does not strictly improve peak load")
            peaks.append(peak)

    if not solution.practices <= set().union(*(ancestors[key] for key in execution.tasks)):
        raise ValueError("a practice is not an ancestor of any task")
    return lower_bound(
        prices, description=execution.description, ticks=execution.ticks, area=execution.area,
        stages=len(vertices), covers=len(solution.edges), peaks=peaks,
        breadth=sum(vertex.breadth for vertex in vertices.values()),
    )


def verify(tasks, solution, caps, prices, practice_lengths=(1,), *, _check_budget=None):
    """Replay the proposed solution and check its claimed exact score."""
    if solution is None or not isinstance(solution.J, Fraction):
        return False
    try:
        return evaluate(tasks, solution, caps, prices, practice_lengths,
                        _check_budget=_check_budget) == solution.J
    except ValueError:
        return False


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _components(possible):
    neighbors = possible.copy()
    for i, parents in enumerate(possible):
        for j in _bits(parents):
            neighbors[j] |= 1 << i
    remaining = (1 << len(neighbors)) - 1
    while remaining:
        todo = remaining & -remaining
        component = 0
        while todo:
            i = (todo & -todo).bit_length() - 1
            component |= 1 << i
            todo = (todo | neighbors[i]) & ~component
        remaining &= ~component
        yield component


def _component_dag(component, required, possible, peak, base, prices, mode, check, seed=None):
    indices = tuple(_bits(component))
    required_indices = tuple(_bits(required))
    cold = {i: peak(i, 0) for i in indices}
    optimistic = {i: peak(i, possible[i]) for i in indices}
    if any(optimistic[i] > prices.H for i in required_indices):
        return None
    hinge = {i: prices.gamma * max(0, optimistic[i] - prices.c) for i in required_indices}
    floor = {i: base[i] + hinge[i] + prices.e * (cold[i] > prices.H) for i in required_indices}

    @lru_cache(maxsize=None)
    def charge(i, count, load):
        return base[i] + prices.e * count + prices.gamma * max(0, load - prices.c)

    def close(direct, ancestors):
        return direct | _union(ancestors[j] for j in _bits(direct))

    def covers(i, pool, ancestors, prefer=0, *, trim=False):
        if not pool:
            return (0, 0, cold[i]) if cold[i] <= prices.H else None

        def maximal(earlier):
            return earlier & ~_union(ancestors[j] for j in _bits(earlier))

        earlier = close(pool, ancestors)
        load = peak(i, earlier)
        if load > prices.H:
            return None
        direct = maximal(earlier)
        pending = direct
        while pending:
            j = next(_bits(pending & ~prefer or pending))
            pending ^= 1 << j
            withdrawn = earlier ^ (1 << j)
            new_load = peak(i, withdrawn)
            if new_load == load:
                # Withdrawing a maximal vertex can expose its ancestors as covers.
                earlier = withdrawn
                direct = maximal(earlier)
                pending = direct
        if not trim:
            return direct, earlier, load
        for j in chain(_bits(direct & ~prefer), _bits(direct & prefer)):
            reduced = direct ^ (1 << j)
            alternate = close(reduced, ancestors)
            new_load = peak(i, alternate)
            if (new_load <= prices.H and charge(i, reduced.bit_count(), new_load) <= charge(i, direct.bit_count(), load)
                    and all(peak(i, alternate ^ (1 << k)) > new_load for k in _bits(reduced))):
                direct, earlier, load = reduced, alternate, new_load
        return direct, earlier, load

    # Make selected practice ancestry and its cost explicit at every complete repair.
    def repair(allowed, prefer=0):
        ancestors = {}
        incoming = {}
        costs = {}
        placed = 0
        while required & ~placed:
            check()
            practice = None
            pending = allowed & ~placed
            for i in chain(_bits(pending & prefer), _bits(pending & ~prefer)):
                if optimistic[i] > prices.H:
                    continue
                pool = placed & possible[i]
                focused = pool & ~required
                option = covers(i, focused, ancestors, prefer, trim=True)
                if focused != pool and option is None:
                    option = covers(i, pool, ancestors, prefer, trim=True)
                if option is None:
                    continue
                direct, earlier, load = option
                candidate = i, direct, earlier, charge(i, direct.bit_count(), load)
                if (required | prefer) & (1 << i):
                    break
                rank = candidate[3], i
                if practice is None or rank < practice[0]:
                    practice = rank, candidate
            else:
                if practice is None:
                    return None
                candidate = practice[1]
            i, direct, earlier, cost = candidate
            placed |= 1 << i
            incoming[i], ancestors[i], costs[i] = direct, earlier, cost
        used = required | _union(ancestors[i] for i in required_indices)
        return sum(costs[i] for i in _bits(used)), used, {i: incoming[i] for i in _bits(used)}

    best = seed
    if mode == "seed":
        forced_by = {}
        for i in indices:
            if not (optimistic[i] <= prices.H < cold[i]):
                continue
            pool = possible[i]
            practices = pool & ~required
            # A feasible practice-only grant set proves that no task is forced.
            candidates = practices if peak(i, practices) <= prices.H else pool
            forced_by[i] = _union(1 << j for j in _bits(candidates)
                                  if peak(i, pool ^ (1 << j)) > prices.H)
        forced = _union(forced_by.get(i, 0) for i in required_indices)
        while True:
            expanded = forced | _union(forced_by.get(i, 0) for i in _bits(forced))
            if expanded == forced:
                break
            forced = expanded
        return repair(required | forced, forced) or repair(component, forced)

    if mode == "repair":
        def reprice(incoming, available, ready, useful, ancestors, costs, total):
            pending = available & ~ready
            while pending:
                before = pending
                for i in _bits(pending):
                    if incoming[i] & ~ready:
                        continue
                    option = covers(i, incoming[i], ancestors)
                    if option is None:
                        return None
                    direct, earlier, load = option
                    ancestors[i] = earlier
                    cost = charge(i, direct.bit_count(), load)
                    old = costs.get(i, 0)
                    if cost != old:
                        total += cost - old
                    costs[i] = cost
                    incoming[i] = direct
                    if required & (1 << i):
                        useful |= earlier
                    ready |= 1 << i
                    pending ^= 1 << i
                if before == pending:
                    return None
            for i in _bits(available & ~useful):
                total -= costs[i]
            if best is None or total < best[0]:
                return total, useful, {i: incoming[i] for i in _bits(useful)}
            return None

        def stars():
            for root in indices:
                if cold[root] <= prices.H:
                    check()
                    star = {i: possible[i] & (1 << root) for i in required_indices}
                    star[root] = 0
                    yield reprice(star, required | (1 << root), 0, required, {}, {}, 0)

        def moves(total, used, incoming):
            yield from stars()

            @lru_cache(maxsize=None)
            def ancestry(i):
                return incoming[i] | _union(ancestry(j) for j in _bits(incoming[i]))

            ancestors = {i: ancestry(i) for i in _bits(used)}
            costs = {i: charge(i, incoming[i].bit_count(), peak(i, ancestors[i]))
                     for i in ancestors}
            for i in ancestors:
                affected = (1 << i) | _union(1 << j for j in ancestors if ancestors[j] & (1 << i))
                ready = used & ~affected
                pool = ready & possible[i]
                useful = required | _union(ancestors[j] for j in _bits(required & ready))
                direct = incoming[i]
                parents = {0, pool}
                for j in _bits(pool):
                    parents.update((1 << j, direct ^ (1 << j)))
                for candidate in sorted(parents - {direct}):
                    check()
                    earlier = close(candidate, ancestors)
                    if earlier == ancestors[i]:
                        continue
                    load = peak(i, earlier)
                    if load > prices.H:
                        continue
                    if (affected == 1 << i and useful == used
                            and charge(i, load < cold[i], load) >= costs[i]):
                        continue
                    yield reprice({**incoming, i: candidate}, used, ready, useful,
                                  ancestors.copy(), costs.copy(), total)
            for j in _bits(component & ~required):
                check()
                bit = 1 << j
                yield repair(used ^ bit, bit & ~used)

        while True:
            improved = best
            for step, candidate in enumerate(stars() if best is None else moves(*best), 1):
                if step % 64 == 0:
                    yield None
                if candidate is not None and (improved is None or candidate[0] < improved[0]):
                    improved = candidate
                    yield (*improved, False)
            if improved is best:
                return None if best is None else (*best, False)
            best = improved

    earlier = [-1] * len(possible)
    incoming = {}
    visited = set()

    def antichains(pool):
        if not pool:
            yield 0, 0
            return
        i = (pool & -pool).bit_length() - 1
        rest = pool ^ (1 << i)
        incomparable = rest & ~earlier[i]
        for j in _bits(incomparable):
            if earlier[j] & (1 << i):
                incomparable ^= 1 << j
        for direct, ancestors in antichains(incomparable):
            yield direct | (1 << i), ancestors | earlier[i] | (1 << i)
        yield from antichains(rest)

    expansions = 0

    def search(placed, cost):
        nonlocal best, expansions
        remaining = required & ~placed
        if best is not None and cost + sum(floor[i] for i in _bits(remaining)) >= best[0]:
            return
        if not remaining:
            useful = _union(earlier[i] for i in required_indices)
            if placed & ~(required | useful) == 0:
                best = cost, placed, {i: incoming[i] for i in _bits(placed)}
                yield (*best, False)
            return

        state = tuple(earlier[i] for i in indices)
        if state in visited:
            return
        visited.add(state)
        for i in _bits(component & ~placed):
            pool = placed & possible[i]
            if optimistic[i] > prices.H or peak(i, pool) > prices.H:
                continue
            for direct, ancestors in antichains(pool):
                check()
                expansions += 1
                if expansions % 64 == 0:
                    yield None
                load = peak(i, ancestors)
                if load > prices.H or any(peak(i, ancestors ^ (1 << j)) <= load for j in _bits(direct)):
                    continue
                earlier[i] = ancestors
                incoming[i] = direct
                yield from search(placed | (1 << i), cost + charge(i, direct.bit_count(), load))
                earlier[i] = -1

    yield from search(0, Fraction(0))
    return None if best is None else (*best, True)


def _union(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def optimal_dag(tasks, schedules, caps, prices, practice_lengths=(1,), *, upper_bound=None,
                _check_budget=None, _check_work_budget=None, _on_solution=None):
    """Solve independent components on one execution; large components use repair."""
    search = _dag_search(tasks, schedules, caps, prices, practice_lengths,
                         upper_bound=upper_bound, _check_budget=_check_budget,
                         _check_work_budget=_check_work_budget, _on_solution=_on_solution)
    while True:
        try:
            next(search)
        except StopIteration as done:
            return done.value


def _dag_search(tasks, schedules, caps, prices, practice_lengths, *,
                upper_bound=None, _check_budget=None, _check_work_budget=None,
                _on_solution=None, _exhaustive=False):
    check = _check_budget or (lambda: None)
    check_work = _check_work_budget or check
    check_work()
    try:
        execution = joint_execution(tasks, schedules, caps, practice_lengths,
                                    _check_budget=check_work)
    except ValueError:
        return None
    names = tuple(chain(execution.tasks, execution.practices))
    vertices = tuple(chain(execution.tasks.values(), execution.practices.values()))
    tasks_mask = (1 << len(execution.tasks)) - 1
    physical = lower_bound(
        prices, description=execution.description, ticks=execution.ticks, area=execution.area,
    )
    base = tuple(prices.s + prices.alpha * v.breadth for v in vertices)
    if upper_bound is not None and physical + sum(base[:len(execution.tasks)]) >= upper_bound:
        return None

    weights_by_shape = {}
    rho_num, rho_den = prices.rho.numerator, prices.rho.denominator

    patterns, actions_by_row, facts_by_row = (defaultdict(int) for _ in range(3))
    for j, grant in enumerate(vertices):
        index = actions_by_row if grant.single_action else patterns
        if j % 128 == 127:
            check_work()
        for n, pattern in enumerate(grant.patterns, 1):
            if n % 128 == 0:
                check_work()
            index[pattern] |= 1 << j
        for n, fact in enumerate(grant.facts, 1):
            if n % 128 == 0:
                check_work()
            facts_by_row[fact] |= 1 << j
    lengths = sorted({len(pattern) for pattern in patterns} - {0})

    @lru_cache(maxsize=None)
    def exercise_data(script, actions):
        weights = tuple(weights_by_shape[shape] for shape, _ in script)
        whole = [0] * len(vertices)
        facts = [0] * len(vertices)
        for i, action in enumerate(actions):
            if i % 128 == 127:
                check_work()
            for j in _bits(actions_by_row.get(action, 0)):
                whole[j] |= 1 << i
            if action is not None:
                for j in _bits(facts_by_row.get((action[0], action[2]), 0)):
                    facts[j] |= 1 << i
            for n, length in enumerate(lengths, 1):
                end = i + length
                if end > len(script):
                    break
                if n % 128 == 0:
                    check_work()
                for j in _bits(patterns.get(script[i:end], 0)):
                    whole[j] |= ((1 << length) - 1) << i
        return weights, 8 + sum(weights), tuple(zip(whole, facts))

    data = []
    possible = []
    for i, vertex in enumerate(vertices):
        check()
        exercises = set()
        for j, exercise in enumerate(vertex.exercises, 1):
            if j % 128 == 0:
                check_work()
            for n, pos in enumerate(exercise, 1):
                if n % 128 == 0:
                    check_work()
                if pos.shape not in weights_by_shape:
                    weights_by_shape[pos.shape] = int(8 * pos.cold)
            exercises.add((tuple(pos.pattern for pos in exercise), tuple(pos.action for pos in exercise)))
        prepared = set()
        parents = 0
        for j, (script, actions) in enumerate(exercises, 1):
            if j % 128 == 0:
                check_work()
            weights, cold, covers = exercise_data(script, actions)
            positive = sum(1 << j for j, cost in enumerate(weights) if cost)
            parents |= sum(1 << j for j, (whole, facts) in enumerate(covers)
                           if whole & positive or facts)
            prepared.add((weights, cold, covers))
        data.append(tuple(prepared))
        possible.append(parents & ~(1 << i))

    @lru_cache(maxsize=None)
    def peak(i, ancestors):
        grants = tuple(_bits(ancestors & possible[i]))
        maximum = 0
        for n, (weights, cold, covers) in enumerate(data[i], 1):
            if n % 128 == 0:
                check_work()
            whole = facts = 0
            for j in grants:
                positions, support = covers[j]
                whole |= positions
                facts |= support
            # Successful I5 events are priced in eighths, including support units.
            saved = sum(weights[j] for j in _bits(whole)) + 8 * (facts & ~whole).bit_count()
            maximum = max(maximum, cold*rho_den - saved*(rho_den-rho_num))
        return Fraction(maximum, 8*rho_den)

    components = [(component, component & tasks_mask) for component in _components(possible)
                  if component & tasks_mask]

    published = None

    def collect(parts):
        nonlocal published
        selected = tasks_mask
        edges = set()
        cost = physical
        exact = True
        for charge, placed, incoming, proven in parts:
            selected |= placed
            cost += charge
            exact &= proven
            edges.update((names[j], names[i]) for i, parents in incoming.items() for j in _bits(parents))
        if upper_bound is not None and cost >= upper_bound:
            return None
        solution = Solution(dict(schedules), frozenset(names[i] for i in _bits(selected & ~tasks_mask)),
                            frozenset(edges), Fraction(cost), exact)
        if _on_solution is not None and solution != published:
            if _on_solution(solution) is False:
                return None
            published = solution
        return solution

    parts = [None] * len(components)
    for index, (component, required) in enumerate(components):
        seed = yield from _component_dag(component, required, possible, peak, base, prices,
                                         "seed", check)
        if seed is not None:
            parts[index] = (*seed, False)
    if all(part is not None for part in parts):
        if _on_solution is not None:
            collect(parts)
        yield None

    for index, (component, required) in enumerate(components):
        part = parts[index]
        mode = "exact" if _exhaustive or component.bit_count() <= 9 else "repair"
        search = _component_dag(component, required, possible, peak, base, prices,
                                mode, check, None if part is None else part[:3])
        while True:
            try:
                candidate = next(search)
            except StopIteration as done:
                parts[index] = done.value
                break
            if candidate is not None:
                parts[index] = candidate
                if _on_solution is not None and all(part is not None for part in parts):
                    collect(parts)
            yield None
        if parts[index] is None:
            return None
    return collect(parts)
