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


def local_tests(problem, ports, frame_probes=(), *, equality_first=False):
    """Pair each available guard with its test on a local observation."""
    equalities = [
        (("E", 1, ports[i], ports[j]), lambda x, i=i, j=j: x[i] == x[j])
        for i, j in combinations(range(len(ports)), 2)
    ]
    if equality_first:
        yield from equalities
    for i, port in enumerate(ports):
        yield ("B", 1, port), lambda x, i=i: x[i] is BLANK
    for i, port in enumerate(frame_probes, len(ports)):
        yield ("F", 1, port), lambda x, i=i: x[i]
    if not equality_first:
        yield from equalities
    for i, port in enumerate(ports):
        for glyph in problem.glyphs:
            yield ("L", 1, port, glyph), lambda x, i=i, glyph=glyph: x[i] == glyph


def fit_local(problem, samples, ports, target, pool, poll, *,
              max_depth=3, structural_only=False, frame_probes=()):
    """Fit a minimum-depth structural tree, then try sparse relational leaves."""
    poll()
    mapping = functional(samples)
    if not mapping:
        return None
    observations = tuple(mapping.items())
    all_samples = (1 << len(observations)) - 1

    def mask(matches):
        return sum(1 << i for i, (inputs, output) in enumerate(observations)
                   if matches(inputs, output))

    port_bits = {port: 1 << i for i, port in enumerate(dict.fromkeys((*ports, *frame_probes)))}
    leaves = [(mask(lambda x, y: y is BLANK), 0, ())]
    leaves.extend((mask(lambda x, y: x[i] == y), port_bits[port], (("C", port, target),))
                  for i, port in enumerate(ports) if port != target)
    leaves.extend((mask(lambda x, y: y == glyph), 0, (("P", glyph, target),))
                  for glyph in problem.glyphs)
    guards = []
    for guard, test in local_tests(problem, ports, frame_probes):
        truth = mask(lambda x, y: test(x))
        if truth and truth != all_samples:
            used = port_bits[guard[2]]
            if guard[0] == "E":
                used |= port_bits[guard[3]]
            guards.append((guard, truth, used))

    @cache
    def matching_leaves(active):
        return tuple((used, body) for coverage, used, body in leaves if active & coverage == active)

    @cache
    def plain_options(active, depth):
        poll()
        # Sibling arms can share ports, so keep the shortest body for each port set.
        choices = {}
        for used, body in matching_leaves(active):
            choices.setdefault(used, (body_length(body), body))
        if depth and 0 not in choices:
            for guard, truth, used in guards:
                poll()
                yes = active & truth
                if not yes or yes == active or any(bits & used == bits for bits, _ in matching_leaves(active)):
                    continue
                left = plain_options(yes, depth - 1)
                if not left:
                    continue
                right = plain_options(active ^ yes, depth - 1)
                for lmask, (lc, lbody) in left.items():
                    for rmask, (rc, rbody) in right.items():
                        ports_used = used | lmask | rmask
                        cost = 1 + guard_cost(guard) + lc + rc
                        if ports_used not in choices or cost < choices[ports_used][0]:
                            choices[ports_used] = cost, (("I", guard, lbody, rbody),)
        return {used: choice for used, choice in choices.items()
                if not any(other != used and other & used == other and cost <= choice[0]
                           for other, (cost, _) in choices.items())}

    def plain(active, depth):
        options = plain_options(active, depth)
        best = min(options, key=lambda used: (used.bit_count(), options[used][0]), default=None)
        return None if best is None else options[best][1]

    projections = tuple(i for i, port in enumerate(ports) if port != target)

    @cache
    def mixed(active, depth):
        poll()
        if matches := matching_leaves(active):
            return matches[0][1]
        rows = [row for i, row in enumerate(observations) if active & (1 << i)]
        for table in pool:
            arity = len(table[0])
            if arity > problem.max_arity or len(table) > problem.max_rows:
                continue
            for destination in range(arity):
                fibers = defaultdict(list)
                for row in table:
                    fibers[row[:destination] + row[destination + 1:]].append(row[destination])
                for indices in permutations(projections, arity - 1):
                    poll()
                    if all(fibers.get(tuple(inputs[i] for i in indices)) == [output]
                           for inputs, output in rows):
                        binding = tuple(ports[i] for i in indices)
                        binding = binding[:destination] + (target,) + binding[destination:]
                        return (("R", table, binding, destination),)

        best = None
        for arity in range(1, min(len(projections) + 1, problem.max_arity)):
            for indices in combinations(projections, arity):
                poll()
                projection = functional((tuple(inputs[i] for i in indices), output)
                                        for inputs, output in rows)
                if projection and len(projection) <= problem.max_rows:
                    choice = len(projection), indices, projection
                    if best is None or choice[:2] < best[:2]:
                        best = choice
            if best is not None:
                break

        if depth:
            splits = []
            seen_splits = set()
            for guard, truth, _ in guards:
                yes = active & truth
                if not yes or yes == active:
                    continue
                no = active ^ yes
                blank = guard[0] == "B"
                for polarity, arm, rest in ((1, yes, no), (0, no, yes)):
                    # A depth-one blank arm consumes a second level of the tree.
                    blank_slice = blank and polarity == 1
                    if not blank_slice and arm.bit_count() < 2:
                        continue
                    left = plain(arm, 0)
                    nested = left is None
                    if nested and blank_slice and depth > 1:
                        left = plain(arm, 1)
                    if left is not None:
                        key = arm, blank_slice
                        if key in seen_splits:
                            continue
                        seen_splits.add(key)
                        signed = (guard[0], polarity, *guard[2:])
                        splits.append((nested, -arm.bit_count(), signed, left, rest, blank_slice))
            splits.sort(key=lambda split: split[:2])
            direct_cost = (1 + (arity := len(best[1]) + 1) * (best[0] + 1)
                           if best is not None else None)
            fresh = None
            for _, _, guard, left, no, blank_slice in splits:
                right = mixed(no, depth - 1)
                if right is None:
                    continue
                tables = set(facts(right))
                reuse = any(table in pool for table in tables)
                if not blank_slice and direct_cost is not None:
                    drops_arity = all(len(table[0]) < arity for table in tables)
                    cost = (1 + guard_cost(guard) + body_length(left) + body_length(right)
                            + sum(len(table) * len(table[0]) for table in tables if table not in pool))
                    if not drops_arity and (cost >= direct_cost or (arity < 4 and not reuse)):
                        continue
                body = (("I", guard, left, right),)
                if not pool or reuse:
                    return body
                if fresh is None:
                    fresh = body
            if fresh is not None:
                return fresh

        if best is not None:
            _, indices, projection = best
            table = [inputs + (output,) for inputs, output in projection.items()]
            binding = tuple(ports[i] for i in indices) + (target,)
            return canonical_bindings(table, binding, len(indices), problem.glyphs, poll=poll)[:1]
        return None

    for depth in range(max_depth + 1):
        body = plain(all_samples, depth)
        if body is not None:
            return body
    if structural_only:
        return None
    return mixed(all_samples, max_depth)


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


def terminal(problem, words, ports, base_port, state_port, predecessor, rank, pool, poll):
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
        classify = fit_local(problem, base.items(), ports, base_port, pool, poll)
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
            transition = fit_local(problem, rows, (predecessor, base_port), state_port, pool, poll)
            if transition is not None:
                yield classify + transition


def opposite(direction):
    return sub(ZERO, direction)


def columns(question, direction):
    indices = range(question.width)
    return indices if direction == EAST else reversed(indices)


def read_ports(question, column, ports, frame_probes=()):
    focus = (column, 0)
    return (tuple(question.ink.get(add(focus, port), BLANK) for port in ports)
            + tuple(question.inside(add(focus, probe)) for probe in frame_probes))


def horizontal_sweep(direction, body, final=()):
    sweep = scan(direction, body, final)
    return sweep if direction == EAST else scan(EAST, (), sweep)


def state_bases(observations, states):
    """Complete observed state slices using blank-slice copies and unique inverses."""
    for chosen in states:
        base = {inputs: output for inputs, output, state in observations if state == chosen}
        witnesses = tuple(base.items())
        for inputs, _, _ in observations:
            if inputs in base:
                continue
            inferred = set()
            for index, glyph in enumerate(inputs):
                if glyph is not BLANK:
                    continue
                examples = [(key, output) for key, output in witnesses if key[index] is BLANK]
                if examples:
                    inferred.update(inputs[port] for port in range(len(inputs))
                                    if all(key[port] == output for key, output in examples))
            if len(inferred) == 1:
                base[inputs] = next(iter(inferred))
        inverses = defaultdict(set)
        for inputs, output, state in observations:
            if inputs in base:
                inverses[state, output].add(base[inputs])
        for inputs, output, state in observations:
            inverse = inverses[state, output]
            if inputs not in base and len(inverse) == 1:
                base[inputs] = next(iter(inverse))
        if all(inputs in base for inputs, _, _ in observations) and not any(
            all(inputs[index] == output for inputs, output in base.items())
            for index in range(len(observations[0][0]))
        ):
            yield base
    yield None


def suppression_filter(problem, items, ports, target, raw, fill, direction, poll):
    """Fit an inline filter or a reverse sweep using the preceding public glyph."""
    poll()
    probes = tuple(probe for probe in (WEST, EAST) if probe in problem.window)
    neighbors = tuple(port for port in problem.window
                      if abs(port[0]) == 1 and (0, port[1]) in ports)
    cells = [(question, column, question.answer[column, target[1]])
             for question in items for column in range(question.width)]

    inline = fit_local(
        problem,
        [(((fill if output is BLANK else output),)
          + read_ports(question, column, neighbors, probes), output)
         for question, column, output in cells],
        (raw,) + neighbors, target, (), poll, structural_only=True, frame_probes=probes,
    )
    if inline is not None:
        return inline, ()

    reverse = opposite(direction)
    previous = sub(target, reverse)
    if reverse not in problem.window or previous not in problem.window or previous in (raw, target):
        return None
    step = fit_local(
        problem,
        [(((fill if output is BLANK else output),
           question.answer.get(add((column, 0), previous), BLANK))
          + read_ports(question, column, (), probes), output)
         for question, column, output in cells],
        (raw, previous), target, (), poll, structural_only=True, frame_probes=probes,
    )
    if step is not None:
        return (), horizontal_sweep(reverse, step) if step else ()
    return None


def fit_stateful_track(problem, items, ports, target, direction, free, pool, poll, *, max_states=3):
    """Infer initial-blank state tracks and optionally filter a latent output row."""
    tracks = tuple(port for port in free if sub(port, direction) in problem.window)
    if not tracks:
        return
    alphabet = (BLANK,) + problem.glyphs
    rank = {glyph: i for i, glyph in enumerate(alphabet)}
    words = [[(read_ports(question, column, ports), question.answer[column, target[1]])
              for column in columns(question, direction)] for question in items]
    observed_outputs = {output for word in words for _, output in word}
    has_blanks = BLANK in observed_outputs

    class AttemptLimit(Exception):
        pass

    max_csp_nodes = 4000

    def attempt_poll():
        nonlocal remaining_nodes
        poll()
        if remaining_nodes == 0:
            raise AttemptLimit
        remaining_nodes -= 1

    def realize(trace, states, labels, outputs, state_ports):
        observed = [(inputs, latent, labels[state]) for inputs, latent, state, _ in trace]
        for state_port in state_ports:
            predecessor = sub(state_port, direction)
            for raw, post, followup in outputs:
                if raw == state_port:
                    continue
                base_ports = tuple(port for port in free if port not in (raw, state_port))
                for base in state_bases(observed, states if base_ports else ()):
                    emissions = [((inputs if base is None else (base[inputs],)) + (state,), latent)
                                 for inputs, latent, state in observed]
                    transitions = [
                        (inputs + (() if base is None else (base[inputs],)) + (labels[state],),
                         labels[successor])
                        for inputs, _, state, successor in trace if successor is not None
                    ]
                    placements = (None,) if base is None else base_ports
                    for base_port in placements:
                        if base_port is None:
                            classify, extra_ports, emit_ports = (), (), ports
                        else:
                            extra_ports = emit_ports = (base_port,)
                            classify = fit_local(problem, base.items(), ports, base_port, pool, poll)
                            if classify is None:
                                continue
                        emit = fit_local(problem, emissions, emit_ports + (predecessor,), raw, pool, poll)
                        if emit is None:
                            continue
                        advance = fit_local(problem, transitions, ports + extra_ports + (predecessor,),
                                            state_port, pool, poll) if transitions else ()
                        if advance is not None:
                            update = (("I", ("F", 1, direction), advance, ()),) if advance else ()
                            yield horizontal_sweep(direction, classify + emit + post + update) + followup

    deferred = []
    fills = sorted(rank, key=lambda glyph: (glyph is not BLANK, glyph not in observed_outputs))
    for fill in fills:
        if fill is BLANK:
            outputs = [(target, (), ())]
        elif has_blanks and len(free) > 1:
            outputs = []
            for raw in free:
                if not any(state != raw for state in tracks):
                    continue
                filters = suppression_filter(problem, items, ports, target, raw, fill, direction, poll)
                if filters is not None:
                    outputs.append((raw, *filters))
        else:
            continue
        if not outputs:
            continue
        for count in range(2, min(len(alphabet), max_states) + 1):
            poll()
            states = alphabet[:count]
            domains, gates, trace = [], [], []
            for word in words:
                state = node(domains, [BLANK])
                for index, (inputs, output) in enumerate(word):
                    latent = fill if output is BLANK else output
                    gates.append((("emit", inputs), (state,), node(domains, [latent])))
                    successor = None
                    if index + 1 < len(word):
                        successor = node(domains, states)
                        gates.append((("advance", inputs), (state,), successor))
                    trace.append((inputs, latent, state, successor))
                    state = successor
            remaining_nodes = min(max_csp_nodes, max(64, 250_000 // len(gates)))
            try:
                labels = next(solve_labels(domains, gates, attempt_poll, key=rank.__getitem__), None)
            except AttemptLimit:
                continue
            if labels is None:
                continue
            yield from realize(trace, states, labels, outputs, tracks[:1])
            if len(tracks) > 1:
                deferred.append(realize(trace, states, labels, outputs, tracks[1:]))
    for layouts in deferred:
        yield from layouts


def endpoint_verdicts(problem, words, ports, target, direction, endpoint, state, free,
                      pool, poll, *, structural_only):
    """Latch the first non-neutral classification, then write at the endpoint."""
    previous = sub(state, direction)
    for guard, test in local_tests(problem, ports, equality_first=True):
        for polarity in (1, 0):
            poll()
            decisive, defaults = [], set()
            for word, output in words:
                for inputs in word:
                    if test(inputs) != polarity:
                        decisive.append((inputs, output))
                        break
                else:
                    defaults.add(output)
            if len(defaults) != 1 or any(output is BLANK for _, output in decisive):
                continue
            classify = fit_local(problem, decisive, ports, state, pool, poll,
                                 structural_only=structural_only)
            if classify is None:
                continue
            skip = (guard[0], polarity, *guard[2:])
            first = (("I", skip, (), classify),)
            step = (("I", ("B", 1, previous), first, (("C", previous, state),)),)
            default = next(iter(defaults))
            otherwise = () if default is BLANK else (("P", default, target),)

            if endpoint == direction:
                finish = (("I", ("B", 1, state), otherwise, (("C", state, target),)),)
                yield horizontal_sweep(direction, step, finish)
            elif endpoint in problem.window:
                for return_port in free:
                    next_port = add(return_port, endpoint)
                    if next_port not in problem.window:
                        continue
                    carry = (("C", return_port, next_port),)
                    deliver = (("I", ("B", 1, return_port), otherwise, (("C", return_port, target),)),)
                    finish = (("C", state, return_port),) + scan(
                        endpoint, (("I", ("F", 1, endpoint), carry, ()),), deliver,
                    )
                    yield horizontal_sweep(direction, step, finish)


def row_plan(problem, items, pool, poll, *, structural_only=False, directions=(EAST, WEST)):
    """Backtrack over complete row programs with disjoint scratch tracks."""
    if EAST not in problem.window or any(question.answer is None for question in items):
        return
    rows = sorted({y for question in items for _, y in question.answer})
    printed_rows = {y for question in items for _, y in question.ink}
    ports = tuple(port for port in problem.window if port[0] == 0 and port[1] in printed_rows)
    extended = ports + tuple(port for port in problem.window
                             if abs(port[0]) == 1 and (0, port[1]) in ports)
    probes = tuple(probe for probe in (WEST, EAST) if probe in problem.window)
    free = tuple(port for port in problem.window
                 if port[0] == 0 and all(not question.inside(port) for question in items))
    rank = {glyph: i for i, glyph in enumerate((BLANK,) + problem.glyphs)}

    def candidates(target, free):
        _, row = target
        full = all(all((column, row) in q.answer for column in range(q.width)) for q in items)
        if full:
            for local_ports in dict.fromkeys((ports, extended)):
                samples = [(read_ports(q, column, local_ports, probes), q.answer[column, row])
                           for q in items for column in range(q.width)]
                local = fit_local(problem, samples, local_ports, target, pool, poll,
                                  structural_only=True, frame_probes=probes)
                if local is not None:
                    yield scan(EAST, local) if local else ()
            if not structural_only:
                samples = [(read_ports(q, column, ports), q.answer[column, row])
                           for q in items for column in range(q.width)]
                local = fit_local(problem, samples, ports, target, pool, poll)
                if local is not None:
                    yield scan(EAST, local) if local else ()

                for direction in directions:
                    if direction in problem.window:
                        yield from fit_stateful_track(problem, items, ports, target, direction,
                                                      free, pool, poll)
            return

        terminal_tracks = []
        for state, direction in product(free, directions):
            if direction not in problem.window or sub(state, direction) not in problem.window:
                continue
            remaining = tuple(port for port in free if port != state)
            if not all(sum(y == row for _, y in q.answer) == 1 for q in items):
                continue
            for endpoint in (direction, opposite(direction)):
                ends = [(q.width - 1 if endpoint == EAST else 0, row) for q in items]
                if not all(cell in q.answer for q, cell in zip(items, ends)):
                    continue
                inputs = [[read_ports(q, column, ports) for column in columns(q, direction)]
                          for q in items]
                verdicts = [(word, q.answer[cell]) for word, q, cell in zip(inputs, items, ends)]
                yield from endpoint_verdicts(problem, verdicts, ports, target, direction,
                                             endpoint, state, remaining, pool, poll,
                                             structural_only=structural_only)
                if not structural_only and endpoint == direction:
                    words = [list(zip(word, [_ABSENT] * (len(word) - 1) + [output]))
                             for word, output in verdicts]
                    terminal_tracks.extend((direction, state, base, words) for base in remaining)
        for direction, state, base, words in terminal_tracks:
            for step in terminal(problem, words, ports, base, state, sub(state, direction),
                                 rank, pool, poll):
                yield horizontal_sweep(direction, step, (("C", state, target),))

    def assemble(index, available):
        poll()
        if index == len(rows):
            yield ()
            return
        target = (0, rows[index])
        if target not in problem.window or target in ports:
            return
        seen = set()
        for body in candidates(target, available):
            if body in seen:
                continue
            seen.add(body)
            written_rows = {y for _, y in used_offsets(body)}
            remaining = tuple(port for port in available if port[1] not in written_rows)
            for tail in assemble(index + 1, remaining):
                yield body + tail

    yield from assemble(0, free)


def aligned(problem, items, poll=idle, *, structural_only=False, pool=()):
    """Try shallow local rules on aligned, fully printed input spans."""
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
        inputs = [(tuple(ink[add(focus, port)] for port in ports), output)
                  for ink, focus, output in samples]
        local = fit_local(problem, inputs, ports, destination, pool, poll,
                          max_depth=1, structural_only=structural_only)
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
                        action = fit_local(problem, samples, tuple((i, 0) for i in range(span)),
                                           advance, (), poll)
                        if action is not None:
                            inner = (("W", EAST, ("B", 1, (span, 0)), action, ()),)
                            loop = (("W", advance, ("B", 1, probe), (("K", name),), ()),)
                            shifted = at(origin, loop, window)
                            if shifted is not None:
                                yield prefix + shifted, {name: inner}


def scoped_statements(body, origin=ZERO):
    """Traverse statements with their lexical offsets relative to the walk focus."""
    for action in body:
        yield action, origin
        if action[0] in ("I", "W"):
            yield from scoped_statements(action[-2], origin)
            yield from scoped_statements(action[-1], origin)
        elif action[0] == "A":
            yield from scoped_statements(action[2], add(origin, action[1]))


def used_offsets(body):
    writes = set()
    for action, origin in scoped_statements(body):
        if action[0] in ("P", "C"):
            writes.add(add(origin, action[2]))
        elif action[0] == "R":
            writes.add(add(origin, action[2][action[3]]))
    return writes


def facts(body):
    return (action[1] for action, _ in scoped_statements(body) if action[0] == "R")


def reachable_library(problem, definitions):
    reachable = set(problem.requests)
    pending = list(problem.requests)
    while pending:
        name = pending.pop()
        for action, _ in scoped_statements(definitions[name]):
            if action[0] == "K" and action[1] not in reachable:
                reachable.add(action[1])
                pending.append(action[1])
    return {name: body for name, body in definitions.items() if name in reachable}


def translated_calls(problem, root, question, definitions, pending, poll, limit, *, below=None):
    if not definitions or not limit:
        return
    calls = []
    for name in definitions:
        for origin in problem.window:
            poll()
            body = at(origin, (("K", name),), problem.window)
            if body is not None:
                calls.append((body, body_length(body)))

    calls.sort(key=lambda call: call[1])
    library = pending | definitions
    if below is not None:
        library = reachable_library(problem, library)
    length = validate_library(problem, library, poll=poll)[1]
    ceiling = problem.max_length if below is None else min(problem.max_length, below - 1)
    remaining = ceiling - length
    attempts_left = 2048 if below is not None else None
    answer = question.answer or {}
    queue = [((), 0, 0)]
    for prefix, depth, prefix_length in queue:
        for call, call_length in calls:
            poll()
            length = prefix_length + call_length
            if length > remaining:
                continue
            if attempts_left is not None:
                if attempts_left == 0:
                    return
                attempts_left -= 1
            body = prefix + call
            try:
                paper = run(problem, definitions | {root: body}, root, question, poll,
                            judge=False).paper
            except Invalid:
                continue
            # Later calls cannot replace ink that has already reached an answer cell.
            if any(cell in paper and paper[cell] != glyph for cell, glyph in answer.items()):
                continue
            if depth + 1 < limit:
                queue.append((body, depth + 1, length))
            if all(paper.get(cell, BLANK) == glyph for cell, glyph in answer.items()):
                yield body


def guided(problem, poll=idle, *, max_sweeps=None):
    require(max_sweeps is None or type(max_sweeps) is int and max_sweeps >= 0,
            "invalid guidance sweep cap")
    max_calls = 2
    call_limit = max_calls if max_sweeps is None else min(max_calls, max_sweeps)
    definitions = {}
    pending = dict(problem.requests)

    def tables(library):
        return tuple(dict.fromkeys(table for body in library.values() for table in facts(body)))

    def check(root, items, trial, stubs):
        try:
            length = validate_library(problem, stubs | trial, poll=poll)[1]
            ticks = run(problem, trial, root, items[0], poll).ticks
            for question in items[1:]:
                run(problem, trial, root, question, poll)
        except Invalid:
            return None
        return length, ticks

    def check_refinement(root, trial, below):
        def replay(library):
            ids, length, unused = validate_library(problem, library, poll=poll)
            ticks = None
            for name, items in problem.requests.items():
                for index, question in enumerate(items):
                    result = run(problem, library, name, question, poll, ids=ids)
                    unused.difference_update(fact for _, _, fact, _, _ in result.trace)
                    if name == root and index == 0:
                        ticks = result.ticks
            return length, ticks, unused

        def trim(body):
            for action in body:
                if action[0] == "R" and action[1] in replacements:
                    _, table, ports, destination = action
                    yield canonical_bindings(replacements[table], ports, destination,
                                             problem.glyphs, poll=poll)[0]
                elif action[0] in ("I", "W"):
                    yield (*action[:-2], tuple(trim(action[-2])), tuple(trim(action[-1])))
                elif action[0] == "A":
                    yield (*action[:2], tuple(trim(action[2])))
                else:
                    yield action

        try:
            length, ticks, unused = replay(trial)
            if unused:
                # Removing rows can change the canonical column order.
                replacements = {table: tuple(row for row in table if (table, row) not in unused)
                                for table in {table for table, _ in unused}}
                if not all(replacements.values()):
                    return None
                trial = {name: tuple(trim(body)) for name, body in trial.items()}
                length, ticks, unused = replay(trial)
        except Invalid:
            return None
        return (length, ticks, trial) if not unused and length < below else None

    def best_rows(root, items, others, stubs, pool, *, below=None):
        class BatchLimit(Exception):
            pass

        batch_nodes = 240_000

        def batch_poll():
            nonlocal remaining
            poll()
            if remaining is not None:
                if remaining == 0:
                    raise BatchLimit
                remaining -= 1

        seen = set()
        best = None
        best_score = None
        fixed = stubs | others | {root: ()}
        if below is not None:
            fixed = reachable_library(problem, fixed)
        fixed_length = validate_library(problem, fixed, poll=poll)[1]
        # Refinement gives each sweep direction its own search budget.
        batches = ((EAST, WEST),) if below is None else ((EAST,), (WEST,))
        for directions in batches:
            remaining = None if below is None else batch_nodes // 20
            valid = 0
            try:
                for body in row_plan(problem, items, pool, batch_poll, directions=directions):
                    if body in seen:
                        continue
                    seen.add(body)
                    new_tables = set(facts(body)).difference(pool)
                    delta = body_length(body) + sum(len(t) * len(t[0]) for t in new_tables)
                    if below is not None and fixed_length + delta >= below:
                        continue
                    trial = others | {root: body}
                    if below is not None:
                        trial = reachable_library(problem, trial)
                        checked = check_refinement(root, trial, below)
                    else:
                        checked = check(root, items, trial, stubs)
                        if checked is not None:
                            checked = (*checked, trial)
                    if checked is None:
                        continue
                    length, ticks, trial = checked
                    score = length, len(new_tables), ticks
                    if best_score is None or score < best_score:
                        best, best_score = (length, trial), score
                    if valid == 0 and remaining is None:
                        remaining = batch_nodes
                    valid += 1
                    if valid == 8:
                        break
            except BatchLimit:
                pass
        return best

    while pending:
        stubs = dict.fromkeys(pending, ())
        pool = tables(definitions)
        for root, items in pending.items():
            poll()

            def candidates():
                yield from rays(problem, items, definitions, poll, max_sweeps=max_sweeps)
                local = aligned(problem, items, poll, structural_only=True)
                if local is not None:
                    yield local, {}
                for body in row_plan(problem, items, pool, poll, structural_only=True):
                    yield body, {}
                for body in translated_calls(problem, root, items[0], definitions, stubs, poll,
                                             call_limit):
                    yield body, {}

            for body, auxiliary in candidates():
                trial = definitions | auxiliary | {root: body}
                if check(root, items, trial, stubs) is not None:
                    break
            else:
                row = best_rows(root, items, definitions, stubs, pool)
                if row is not None:
                    _, trial = row
                else:
                    local = aligned(problem, items, poll, pool=pool)
                    if local is None or not any(facts(local)):
                        continue
                    trial = definitions | {root: local}
                    if check(root, items, trial, stubs) is None:
                        continue
            definitions = trial
            del pending[root]
            break
        else:
            return
    yield definitions

    if len(definitions) <= 1:
        return
    initial = definitions
    length = validate_library(problem, definitions, poll=poll)[1]
    for root, items in problem.requests.items():
        others = {name: body for name, body in definitions.items() if name != root}
        pool = tables(others)
        # A call to a transitive caller of root would close a cycle.
        callers = {root}
        while True:
            added = {name for name, body in others.items() if name not in callers
                     and any(a[0] == "K" and a[1] in callers for a, _ in scoped_statements(body))}
            if not added:
                break
            callers.update(added)
        callees = {name: body for name, body in others.items() if name not in callers}
        stubs = {name: body for name, body in others.items() if name in callers} | {root: ()}

        candidates = []
        for body in translated_calls(problem, root, items[0], callees, stubs, poll, call_limit,
                                     below=length):
            trial = reachable_library(problem, others | {root: body})
            checked = check_refinement(root, trial, length)
            if checked is not None:
                candidates.append((checked[0], checked[2]))
                break
        row = best_rows(root, items, others, {}, pool, below=length)
        if row is not None:
            candidates.append(row)

        if candidates:
            length, definitions = min(candidates, key=lambda candidate: candidate[0])

    if definitions != initial:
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
    incumbent = None
    proposals = []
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
                    proposals.append(definitions)
                elif definitions in proposals:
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
