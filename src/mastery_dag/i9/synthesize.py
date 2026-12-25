"""Sparse proposals and exact finite search for paper skills."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from time import perf_counter
from typing import NamedTuple

from .paper import (
    BLANK, EAST, WEST, ZERO, BudgetExceeded, Invalid, add, body_length,
    canonical_bindings, canonical_table, guard_cost, idle, require, square,
    sub, validate_library,
)
from .verify import closure, evidence, load, run, verify


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def optimize_order(problem, data, poll=idle):
    """Minimize the exact objective for a library's exercise evidence."""
    (length, ticks, footprint), breadth, work = data
    prices = problem.prices
    score = prices.b * length + prices.t * ticks + prices.p * footprint
    suppliers = {
        vertex: set().union(*(group for row in rows for group, _ in row))
        for vertex, rows in work.items()
    }
    neighbors = {vertex: set(sources) for vertex, sources in suppliers.items()}
    for vertex, sources in suppliers.items():
        for source in sources:
            neighbors[source].add(vertex)

    @cache
    def peak(vertex, ancestors):
        return load(work[vertex], ancestors, prices.rho)

    @cache
    def penalty(vertex, ancestors):
        height = peak(vertex, ancestors)
        if height > prices.H:
            return float("inf")
        return prices.gamma * max(0, height - prices.c)

    remaining = set(work)
    vertices, covers = set(), set()
    while remaining:
        poll()
        component = {min(remaining)}
        frontier = list(component)
        for vertex in frontier:
            new = neighbors[vertex] - component
            component.update(new)
            frontier.extend(new)
        remaining -= component
        roots = component & problem.requests.keys()
        if not roots:
            continue
        best, winner = float("inf"), None
        for optional in subsets(sorted(component - roots)):
            poll()
            selected = roots | set(optional)
            incoming = {vertex: suppliers[vertex] & selected for vertex in selected}
            order = sorted(selected, key=lambda vertex: (len(incoming[vertex]), vertex))
            fixed = sum(prices.s + prices.alpha * breadth[vertex] for vertex in selected)
            floor = {vertex: penalty(vertex, frozenset(incoming[vertex])) for vertex in selected}
            floor_total = sum(floor.values())

            def search(depth, edges):
                nonlocal best, winner
                poll()
                edge_cost = fixed + prices.e * len(edges)
                if edge_cost + floor_total >= best:
                    return
                try:
                    ancestors = closure(order, edges)
                except Invalid:
                    return
                if any(source in ancestors[other] for source, target in edges
                       for other in ancestors[target]):
                    return
                settled = set(order[:depth])
                # Future incoming covers cannot change any of these down-sets.
                exact = {vertex for vertex in settled if ancestors[vertex] <= settled}
                bound = edge_cost + sum(
                    penalty(vertex, frozenset(ancestors[vertex])) if vertex in exact
                    else floor[vertex] for vertex in order
                )
                if bound >= best:
                    return
                for source, target in edges:
                    if target in exact and peak(target, frozenset(ancestors[target] - {source})) == peak(
                        target, frozenset(ancestors[target])
                    ):
                        return
                if depth == len(order):
                    root_ancestors = set().union(*(ancestors[root] for root in roots))
                    if root_ancestors.issuperset(optional):
                        best, winner = bound, (selected, edges)
                    return
                target = order[depth]
                for parents in subsets(sorted(incoming[target])):
                    search(depth + 1, edges | {(source, target) for source in parents})

            search(0, set())
        require(winner is not None)
        component_vertices, component_covers = winner
        vertices.update(component_vertices)
        covers.update(component_covers)
        score += best
    return vertices, covers, score


def functional(rows):
    mapping = {}
    for inputs, output in rows:
        if mapping.setdefault(inputs, output) != output:
            return None
    return mapping


def fit(problem, rows, ports, destination, split=True, *, poll=idle):
    """Fit one local write from observed (input tuple, output glyph) rows."""
    order = sorted(range(len(ports)), key=ports.__getitem__)
    ports = tuple(ports[index] for index in order)
    rows = list(dict.fromkeys((tuple(inputs[index] for index in order), output)
                              for inputs, output in rows))
    if not rows or functional(rows) is None:
        return None
    rank = {glyph: index for index, glyph in enumerate((BLANK,) + problem.glyphs)}

    def leaf(samples):
        if not samples:
            return None
        outputs = {output for _, output in samples}
        if outputs == {BLANK}:
            return ()
        for index, port in enumerate(ports):
            if all(inputs[index] == output for inputs, output in samples):
                return (("C", port, destination),)
        if len(outputs) == 1:
            return (("P", next(iter(outputs)), destination),)
        return None

    def projection(samples):
        simple = leaf(samples)
        if simple is not None:
            return simple
        for arity in range(1, min(len(ports) + 1, problem.max_arity)):
            choices = []
            for indices in combinations(range(len(ports)), arity):
                poll()
                mapping = functional((tuple(inputs[index] for index in indices), output)
                                     for inputs, output in samples)
                if mapping and len(mapping) <= problem.max_rows:
                    choices.append((len(mapping), indices, mapping))
            if choices:
                _, indices, mapping = min(choices)
                table = [inputs + (output,) for inputs, output in mapping.items()]
                binding = tuple(ports[index] for index in indices) + (destination,)
                return (canonical_bindings(table, binding, arity, problem.glyphs, poll=poll)[0],)
        return None

    def cost(body):
        return 2 * body_length(body) + sum(
            len(action[1]) * len(action[2]) for action in body if action[0] == "R"
        )

    simple = leaf(rows)
    if simple is not None:
        return simple
    choices = []
    direct = projection(rows)
    if direct is not None:
        choices.append((cost(direct), direct))
    if split:
        for index, port in enumerate(ports):
            for other in range(index + 1, len(ports)):
                yes = leaf([(inputs, output) for inputs, output in rows
                            if inputs[index] == inputs[other]])
                no = leaf([(inputs, output) for inputs, output in rows
                           if inputs[index] != inputs[other]])
                if yes is not None and no is not None and yes != no:
                    code = (("I", ("E", 1, port, ports[other]), yes, no),)
                    if yes == () or no == ():
                        return code
                    choices.append((cost(code), code))
            for glyph in sorted({inputs[index] for inputs, _ in rows}, key=rank.__getitem__):
                matching = [row for row in rows if row[0][index] == glyph]
                differing = [row for row in rows if row[0][index] != glyph]
                if not differing:
                    continue
                yes, no = projection(matching), projection(differing)
                if yes is not None and no is not None:
                    guard = ("B", 1, port) if glyph is BLANK else ("L", 1, port, glyph)
                    code = (("I", guard, yes, no),)
                    choices.append((2 * (1 + guard_cost(guard)) + cost(yes) + cost(no), code))
    if choices:
        return min(choices, key=lambda choice: choice[0])[1]
    return None


def solve_labels(domains, gates, poll=idle, *, key=None):
    """Yield assignments to gates sharing a function by family identifier."""
    groups = defaultdict(list)
    for family, inputs, output in gates:
        groups[family].append((inputs, output))
    if any(not domain for domain in domains):
        return

    def reduce(domains):
        def fixed(indices):
            return all(len(domains[index]) == 1 for index in indices)

        def values(indices):
            return tuple(next(iter(domains[index])) for index in indices)

        while True:
            poll()
            previous_size = sum(map(len, domains))
            for group in groups.values():
                equal, partial = defaultdict(list), defaultdict(list)
                for inputs, output in group:
                    if fixed(inputs):
                        equal[values(inputs)].append(output)
                    for position, node in enumerate(inputs):
                        rest = inputs[:position] + inputs[position + 1:]
                        if fixed(rest):
                            partial[position, values(rest)].append((node, output))
                for outputs in equal.values():
                    common = frozenset.intersection(*(domains[index] for index in outputs))
                    if not common:
                        return False
                    for index in outputs:
                        domains[index] = common
                for pairs in partial.values():
                    known = {}
                    for node, output in pairs:
                        if len(domains[node]) == 1:
                            glyph = next(iter(domains[node]))
                            known[glyph] = known.get(glyph, domains[output]) & domains[output]
                    for node, output in pairs:
                        domains[node] = frozenset(
                            glyph for glyph in domains[node]
                            if glyph not in known or domains[output] & known[glyph]
                        )
                        if not domains[node]:
                            return False
                    outputs = {next(iter(domains[output])) for _, output in pairs
                               if len(domains[output]) == 1}
                    inputs = set().union(*(domains[node] for node, _ in pairs))
                    if len(outputs) > len(inputs):
                        return False
                    if len(outputs) == len(inputs):
                        pools = dict.fromkeys(outputs, inputs)
                        for node, output in pairs:
                            if len(domains[output]) == 1:
                                glyph = next(iter(domains[output]))
                                pools[glyph] = pools[glyph] & domains[node]
                        for node, output in pairs:
                            domains[node] &= set().union(
                                *(pools[glyph] for glyph in domains[output] if glyph in pools)
                            )
                            if not domains[node]:
                                return False
            if sum(map(len, domains)) == previous_size:
                return True

    def search(domains):
        if not reduce(domains):
            return
        node = min((index for index, domain in enumerate(domains) if len(domain) > 1),
                   key=lambda index: len(domains[index]), default=None)
        if node is None:
            yield [next(iter(domain)) for domain in domains]
            return
        choices = domains[node] if key is None else sorted(domains[node], key=key)
        for glyph in choices:
            branch = domains.copy()
            branch[node] = frozenset((glyph,))
            yield from search(branch)

    yield from search([frozenset(domain) for domain in domains])


def node(domains, glyphs):
    domains.append(frozenset(glyphs))
    return len(domains) - 1


def scan(direction, body, final=()):
    return (("W", direction, ("F", 0, direction), body, final),)


def at(offset, body, window):
    while offset != ZERO:
        direction = tuple((part > 0) - (part < 0) for part in offset)
        if direction not in window:
            horizontal, vertical = (direction[0], 0), (0, direction[1])
            if horizontal != ZERO and horizontal in window:
                direction = horizontal
            elif vertical != ZERO and vertical in window:
                direction = vertical
            else:
                return None
        body = (("A", direction, body),)
        offset = sub(offset, direction)
    return body


_ABSENT = object()


def terminal(problem, words, ports, base_port, state_port, predecessor, rank, poll):
    seeds = functional((word[0][0], word[0][1]) for word in words if len(word) == 1)
    keys = {inputs for word in words for inputs, _ in word}
    raw = {inputs: inputs for inputs in keys}
    features = [{inputs: inputs[i] == inputs[j] for inputs in keys}
                for i, j in combinations(range(len(ports)), 2)]
    proposals = [(feature, seeds) for feature in features + [raw] if seeds]
    for feature in features:
        for neutral in (False, True):
            reduced = [([inputs for inputs, _ in word if feature[inputs] != neutral], word[-1][1])
                       for word in words]
            neutral_outputs = {output for inputs, output in reduced if not inputs}
            if len(neutral_outputs) != 1:
                continue
            neutral_output = next(iter(neutral_outputs))
            local = functional([(inputs, neutral_output) for inputs in keys if feature[inputs] == neutral]
                               + [(inputs[0], output) for inputs, output in reduced if len(inputs) == 1])
            if local:
                proposals.append((raw, local))
    for feature, local in proposals:
        poll()
        outputs = functional((feature[inputs], output) for inputs, output in local.items())
        if not outputs or not set(feature.values()) <= outputs.keys():
            continue
        base = {inputs: outputs[feature[inputs]] for inputs in keys}
        classify = fit(problem, base.items(), ports, base_port, poll=poll)
        if classify is None:
            continue
        colors = sorted(set(base.values()), key=rank.__getitem__)
        for neutral in colors:
            domains, gates, trace = [], [], []
            for word in words:
                state = node(domains, [neutral])
                for position, (inputs, output) in enumerate(word):
                    next_state = node(domains, colors if output is _ABSENT else [output])
                    gates.append((base[inputs], (state,), next_state))
                    trace.append((state, base[inputs], next_state, position == 0))
                    state = next_state
            labels = next(solve_labels(domains, gates, poll, key=rank.__getitem__), None)
            if labels is None:
                continue
            rows = [((BLANK if first else labels[state], base), labels[next_state])
                    for state, base, next_state, first in trace]
            transition = fit(problem, rows, (predecessor, base_port), state_port, poll=poll)
            if transition is not None:
                yield classify + transition


def full_track(problem, words, ports, target, base_port, state_port, predecessor, direction, rank, poll):
    for states in range(2, min(3, len(problem.glyphs) + 1) + 1):
        domains, gates, trace = [], [], []
        for word in words:
            state = node(domains, [BLANK])
            for position, (inputs, output) in enumerate(word):
                gates.append((("emit", inputs), (state,), node(domains, [output])))
                successor = None
                if position + 1 < len(word):
                    successor = node(domains, (BLANK,) + problem.glyphs[:states - 1])
                    gates.append((("advance", inputs), (state,), successor))
                trace.append((state, inputs, output, successor))
                state = successor
        labels = next(solve_labels(domains, gates, poll, key=rank.__getitem__), None)
        if labels is None:
            continue
        base = functional((inputs, output) for state, inputs, output, _ in trace
                          if labels[state] is BLANK)
        if not base:
            continue
        # Complete missing base labels from observed blank-slice copies or unique inverses.
        for _, inputs, _, _ in trace:
            if inputs in base:
                continue
            for index, glyph in enumerate(inputs):
                if glyph is not BLANK:
                    continue
                examples = [(key, output) for key, output in base.items() if key[index] is BLANK]
                copies = [port for port in range(len(inputs)) if examples and
                          all(key[port] == output for key, output in examples)]
                if copies:
                    base[inputs] = inputs[copies[0]]
        inverses = defaultdict(set)
        for state, inputs, output, _ in trace:
            if inputs in base:
                inverses[labels[state], output].add(base[inputs])
        for state, inputs, output, _ in trace:
            inverse = inverses[labels[state], output]
            if inputs not in base and len(inverse) == 1:
                base[inputs] = next(iter(inverse))
        if any(inputs not in base for _, inputs, _, _ in trace):
            continue
        classify = fit(problem, base.items(), ports, base_port, poll=poll)
        emit = fit(problem, [((base[inputs], labels[state]), output)
                             for state, inputs, output, _ in trace],
                   (base_port, predecessor), target, poll=poll)
        advance = fit(problem, [(inputs + (base[inputs], labels[state]), labels[successor])
                                for state, inputs, _, successor in trace if successor is not None],
                      ports + (base_port, predecessor), state_port, poll=poll)
        if classify is not None and emit is not None and advance is not None:
            yield classify + emit + (("I", ("F", 1, direction), advance, ()),)


def sequential(problem, items, poll=idle):
    """Propose horizontal state tracks in both directions."""
    if any(question.answer is None for question in items):
        return
    rank = {glyph: index for index, glyph in enumerate((BLANK,) + problem.glyphs)}
    occupied_rows = {y for ink, _, _, answer in items for _, y in ink.keys() | answer.keys()}
    printed_rows = {y for ink, _, _, _ in items for _, y in ink}
    ports = tuple(port for port in problem.window if port[0] == 0 and port[1] in printed_rows)
    for direction in (EAST, WEST):
        if direction not in problem.window or EAST not in problem.window:
            continue
        available = [port for port in problem.window if port[0] == 0 and
                     port[1] not in occupied_rows and sub(port, direction) in problem.window]
        if len(available) < 2:
            continue
        base_port, state_port = available[:2]
        predecessor = sub(state_port, direction)

        def wrap(code, final=()):
            sweep = scan(direction, code, final)
            return sweep if direction == EAST else scan(EAST, (), sweep)

        for target in problem.window:
            poll()
            if target[0]:
                continue
            words = [[(tuple(ink.get(add((column, 0), port), BLANK) for port in ports),
                       answer.get((column, target[1]), _ABSENT))
                      for column in (range(width) if direction == EAST else reversed(range(width)))]
                     for ink, width, _, answer in items]
            if any(word[-1][1] is _ABSENT for word in words):
                continue
            if all(len(answer) == 1 for _, _, _, answer in items):
                for code in terminal(problem, words, ports, base_port, state_port, predecessor, rank, poll):
                    yield wrap(code, (("C", state_port, target),))
            if all(len(answer) == width for _, width, _, answer in items) and all(
                output is not _ABSENT for word in words for _, output in word
            ):
                for code in full_track(problem, words, ports, target, base_port, state_port,
                                       predecessor, direction, rank, poll):
                    yield wrap(code)


def aligned(problem, items, poll=idle):
    """Fit a local rule for each public output row."""
    if any(question.answer is None for question in items):
        return None
    rows = sorted({y for _, _, _, answer in items for _, y in answer})
    code = ()
    for row in rows:
        poll()
        spans = [sorted(x for x, y in answer if y == row) for _, _, _, answer in items]
        if not all(span and span == list(range(span[0], span[-1] + 1)) for span in spans):
            return None
        if len({span[0] for span in spans}) != 1:
            return None
        first_column = spans[0][0]
        single = all(len(span) == 1 for span in spans)
        if not single and not all(span[-1] == item.width - 1 for span, item in zip(spans, items)):
            return None
        shift = (max(0, first_column - max(x for x, _ in problem.window)),
                 max(0, row - max(y for _, y in problem.window)))
        destination = sub((first_column, row), shift)
        if destination not in problem.window or (not single and EAST not in problem.window):
            return None
        samples = [(ink, add(shift, (index, 0)), answer[column, row])
                   for (ink, _, _, answer), span in zip(items, spans)
                   for index, column in enumerate(span)]
        ports = tuple(port for port in problem.window if port != destination and
                      all(add(focus, port) in ink for ink, focus, _ in samples))
        local = fit(problem, [(tuple(ink[add(focus, port)] for port in ports), output)
                              for ink, focus, output in samples], ports, destination, poll=poll)
        if local is None:
            return None
        if single or local == ():
            segment = local
        elif first_column == 0:
            segment = scan(EAST, local)
        else:
            stop = (first_column + 1, 0)
            if stop not in problem.window:
                return None
            segment = (("W", EAST, ("B", 1, stop), local, ()),)
        if segment:
            shifted = at(shift, segment, problem.window)
            if shifted is None:
                return None
            code += shifted
    return code


def destinations(body):
    """Return local sweep write offsets, or None for nonlocal statements."""
    result = set()
    for action in body:
        opcode = action[0]
        if opcode in ("C", "P"):
            result.add(action[2])
        elif opcode == "R":
            result.add(action[2][action[3]])
        elif opcode == "I":
            for arm in action[2:]:
                offsets = destinations(arm)
                if offsets is None:
                    return None
                result.update(offsets)
        else:
            return None
    return result


def rays(problem, items, pool, poll=idle, *, max_sweeps=None):
    """Compose known horizontal sweeps and infer a shared repeated stencil."""
    require(max_sweeps is None or type(max_sweeps) is int and max_sweeps >= 0,
            "invalid guidance sweep cap")
    window = problem.window
    if EAST not in window or not all(
        answer and ink and all(glyph is not BLANK for glyph in answer.values()) and
        ink.keys() == {(i, 0) for i in range(len(ink))}
        for ink, _, _, answer in items
    ):
        return
    shapes = {(len(ink), tuple(sorted(answer))) for ink, _, _, answer in items}

    def ray_at(origin, cells):
        return all(cell == add(origin, (i, 0)) for i, cell in enumerate(cells))

    advances = [offset for offset in window if offset[1] > 0 and offset[0] >= 0]
    sources = [(offset, 0, scan(EAST, (("C", ZERO, offset),))) for offset in advances]
    for name, body in pool.items():
        if len(body) != 1 or body[0][:2] != ("W", EAST):
            continue
        _, _, guard, steps, final = body[0]
        outputs = destinations(steps)
        if final or outputs is None or len(outputs) != 1:
            continue
        offset, = outputs
        if offset not in advances:
            continue
        if guard == ("F", 0, EAST):
            loss = 0
        elif guard[:2] == ("B", 1) and guard[2][1] == 0:
            loss = guard[2][0] - 1
        else:
            continue
        if loss >= 0:
            sources.append((offset, loss, (("K", name),)))

    last_row = min(cells[0][1] for _, cells in shapes)
    queue = [(ZERO, 0, (), 0)]
    for origin, loss, prefix, depth in queue:
        poll()
        if all(len(cells) == width - loss and ray_at(origin, cells) for width, cells in shapes):
            yield prefix, {}
        if max_sweeps is not None and depth >= max_sweeps:
            continue
        for advance, shrinkage, steps in sources:
            next_origin = add(origin, advance)
            next_loss = loss + shrinkage
            if next_origin[1] <= last_row and all(
                next_origin[0] <= cells[0][0] and next_loss <= width - len(cells)
                for width, cells in shapes
            ):
                shifted = at(origin, steps, window)
                if shifted is not None:
                    queue.append((next_origin, next_loss, prefix + shifted, depth + 1))

    rank = {glyph: index for index, glyph in enumerate((BLANK,) + problem.glyphs)}
    colors = {glyph for ink, _, _, answer in items for glyph in (*ink.values(), *answer.values())}
    name = next(f"@{i}" for i in range(len(pool) + 1) if f"@{i}" not in pool)
    for origin, loss, prefix, depth in queue:
        for span in range(2, problem.max_arity):
            if (span, 0) not in window or any((i, 0) not in window for i in range(span)):
                continue
            for advance in advances:
                poll()
                if advance not in square(1):
                    continue
                lengths = []
                for width, cells in shapes:
                    sweeps, remainder = divmod(width - loss - len(cells), span - 1)
                    end = add(origin, (sweeps * advance[0], sweeps * advance[1]))
                    if sweeps < 1 or remainder or not ray_at(end, cells):
                        break
                    if max_sweeps is not None and depth + sweeps > max_sweeps:
                        break
                    lengths.append((sweeps, len(cells)))
                else:
                    if max(sweeps for sweeps, _ in lengths) < 2:
                        continue
                    stop = max(length for _, length in lengths)
                    probe = add(advance, (stop, 0))
                    if probe not in window or any(
                        sweeps > 1 and length + span - 1 <= stop for sweeps, length in lengths
                    ):
                        continue
                    domains, gates = [], []
                    for question in items:
                        ink, _, _, answer = question
                        try:
                            paper = run(problem, pool | {name: prefix}, name, question, poll, judge=False)[0]
                        except Invalid:
                            break
                        row = [node(domains, [paper.get(add(origin, (i, 0)), BLANK)])
                               for i in range(len(ink) - loss)]
                        required = [answer[cell] for cell in sorted(answer)]
                        while len(row) > len(required):
                            next_row = []
                            size = len(row) - span + 1
                            for i in range(size):
                                output = node(domains, colors if size > len(required) else [required[i]])
                                gates.append((0, tuple(row[i:i + span]), output))
                                next_row.append(output)
                            row = next_row
                    else:
                        labels = next(solve_labels(domains, gates, poll, key=rank.__getitem__), None)
                        if labels is None:
                            continue
                        samples = [(tuple(labels[i] for i in inputs), labels[output])
                                   for _, inputs, output in gates]
                        action = fit(problem, samples, tuple((i, 0) for i in range(span)),
                                     advance, poll=poll)
                        if action is not None:
                            inner = (("W", EAST, ("B", 1, (span, 0)), action, ()),)
                            loop = (("W", advance, ("B", 1, probe), (("K", name),), ()),)
                            shifted = at(origin, loop, window)
                            if shifted is not None:
                                yield prefix + shifted, {name: inner}


def guided(problem, poll=idle, *, max_sweeps=None):
    definitions = {}
    pending = dict(problem.requests)
    while pending:
        for root, items in pending.items():
            poll()

            def candidates():
                yield from rays(problem, items, definitions, poll, max_sweeps=max_sweeps)
                local = aligned(problem, items, poll)
                if local is not None:
                    yield local, {}
                for body in sequential(problem, items, poll):
                    yield body, {}

            for body, auxiliary in candidates():
                trial = definitions | auxiliary | {root: body}
                try:
                    validate_library(problem, {name: () for name in pending} | trial, poll=poll)
                    for question in items:
                        run(problem, trial, root, question, poll)
                except Invalid:
                    continue
                definitions = trial
                break
            else:
                continue
            del pending[root]
            break
        else:
            return
    yield definitions


def residual(problem, poll=idle):
    """Enumerate every normalized library within the description bound."""
    poll()
    glyphs = (BLANK,) + problem.glyphs
    window = problem.window
    moves = tuple(direction for direction in window if direction in square(1))
    guards = [(kind, sign, port) for kind, sign, port in product("BF", range(2), window)]
    guards += [("L", sign, port, glyph) for sign, port, glyph in product(range(2), window, problem.glyphs)]
    guards += [("E", sign, left, right) for sign, left, right in product(range(2), window, window)
               if left != right]

    def table_keys(arity, remaining, start=0):
        if remaining == 0:
            yield ()
            return
        for index in range(start, len(glyphs) ** arity - remaining + 1):
            poll()
            row = []
            number = index
            for _ in range(arity):
                number, digit = divmod(number, len(glyphs))
                row.append(digit)
            for rest in table_keys(arity, remaining - 1, index + 1):
                yield (tuple(reversed(row)),) + rest

    def tables(budget, previous=()):
        if budget == 0:
            yield ()
            return
        for arity in range(1, min(budget, problem.max_arity) + 1):
            for rows in range(1, min(budget // arity, problem.max_rows) + 1):
                for key in table_keys(arity, rows):
                    if key <= previous:
                        continue
                    table = tuple(tuple(glyphs[index] for index in row) for row in key)
                    if canonical_table(table, problem.glyphs, poll=poll) == table:
                        for rest in tables(budget - arity * rows, key):
                            yield (table,) + rest

    def body(budget):
        poll()
        if budget == 0:
            yield ()
            return
        for size in range(1, budget + 1):
            for first in statement(size):
                for rest in body(budget - size):
                    yield (first,) + rest

    def statement(size):
        if size == 1:
            for name in names:
                yield ("K", name)
        if size == 3:
            for source, destination in permutations(window, 2):
                yield ("C", source, destination)
            for glyph, destination in product(problem.glyphs, window):
                yield ("P", glyph, destination)
        for table in relations:
            if size == len(table[0]) + 1:
                for ports in permutations(window, size - 1):
                    for destination in range(size - 1):
                        yield ("R", table, ports, destination)
        if size >= 2:
            for direction in moves:
                if direction != ZERO:
                    for inside in body(size - 2):
                        yield ("A", direction, inside)
            for guard in guards:
                poll()
                headers = [("I", guard)] + [("W", direction, guard) for direction in moves]
                for header in headers:
                    remainder = size - guard_cost(guard) - (len(header) - 1)
                    for first in range(remainder + 1):
                        for yes in body(first):
                            for no in body(remainder - first):
                                yield header + (yes, no)

    def assign(index, budget):
        if index == len(names):
            if budget == 0:
                yield {}
            return
        for size in range(budget + 1):
            for code in body(size):
                for rest in assign(index + 1, budget - size):
                    yield {names[index]: code, **rest}

    for length in range(problem.max_length + 1):
        for auxiliary_count in range(length + 1):
            names = list(problem.requests) + [f"@{i}" for i in range(auxiliary_count)]
            for storage in range(length - auxiliary_count + 1):
                for relations in tables(storage):
                    for definitions in assign(0, length - auxiliary_count - storage):
                        try:
                            actual_length = validate_library(problem, definitions, poll=poll)[1]
                        except Invalid:
                            continue
                        if actual_length == length:
                            yield definitions


class Incumbent(NamedTuple):
    objective: Fraction
    definitions: dict
    vertices: set
    covers: set
    verification: tuple


@dataclass(frozen=True)
class SolveResult:
    incumbent: Incumbent | None
    exhausted: bool
    evaluated: int
    elapsed: float
    lower_bound: Fraction | float


def solve(problem, *, seconds=60, residual_seconds=2, nodes=None, max_sweeps=None):
    start = perf_counter()
    deadline = start + seconds
    incumbent = first = None
    evaluated = visited = 0
    prices = problem.prices
    questions = [question for items in problem.requests.values() for question in items]
    lower_bound = (
        prices.t * len(questions) + prices.p * max(q.width * q.height for q in questions)
        + len(problem.requests) * (prices.s + prices.alpha + prices.gamma * max(0, 1 - prices.c))
    )

    def poll():
        nonlocal visited
        if perf_counter() >= deadline or (nodes is not None and visited >= nodes):
            raise BudgetExceeded
        visited += 1

    try:
        for stream in (guided, residual):
            if stream is residual:
                deadline = min(deadline, perf_counter() + residual_seconds)
                candidates = residual(problem, poll)
            else:
                candidates = guided(problem, poll, max_sweeps=max_sweeps)
            for definitions in candidates:
                poll()
                if stream is guided:
                    first = definitions
                elif definitions == first:
                    continue
                evaluated += 1
                try:
                    data = evidence(problem, definitions, poll)
                    vertices, covers, objective = optimize_order(problem, data, poll)
                except Invalid:
                    continue
                if incumbent is None or objective < incumbent.objective:
                    checked = verify(problem, definitions, vertices, covers, poll)
                    assert checked[0] == objective
                    poll()
                    incumbent = Incumbent(objective, definitions, vertices, covers, checked)
    except BudgetExceeded:
        return SolveResult(incumbent, False, evaluated, perf_counter() - start, lower_bound)
    optimum = float("inf") if incumbent is None else incumbent.objective
    return SolveResult(incumbent, True, evaluated, perf_counter() - start, optimum)
