"""Coupled guided proposals and complete, budgeted I7 synthesis."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
from time import perf_counter

from .dag import Solution, analyze, peak_load, teaching_order, verify
from .machine import (
    BLANK, DIRECTIONS, BlankTest, Budget, Call, EqualTest, Exit, FrameTest, Guard, Interrupted,
    InvalidProgram, LiteralTest, RunFailure, SearchSpace, Step, Sweep,
    Tasks, _budget, _run, add, bind, description, metered, poll, validate,
)


@dataclass(frozen=True)
class SearchResult:
    """Incumbent and global lower bound. Exhaustion without an incumbent proves infeasibility."""

    incumbent: Solution | None
    exhausted: bool
    bound: Fraction | None


def read(sheet, site):
    i, j = site
    return sheet[i][j] if 0 <= i < len(sheet) and 0 <= j < len(sheet[0]) else BLANK


def local_fit(records, space):
    """Fit the same static writes across all visits to a proposed body."""
    if not records:
        return None

    def write(dest, prior):
        if any(observed[dest] != BLANK for observed, _, _ in metered(records)):
            return None
        columns = sorted((o for o in metered(space.window) if o != dest),
                         key=lambda o: (o not in prior, abs(o[0]) + abs(o[1])))
        for arity in sorted(space.write_arities):
            if arity > len(space.window):
                break
            for sources in metered(combinations(columns, arity - 1)):
                rows = {}
                for observed, targets, _ in metered(records):
                    key = "".join((targets if o in prior else observed)[o] for o in sources)
                    if rows.setdefault(key, targets[dest]) != targets[dest] or len(rows) > space.rows:
                        break
                else:
                    return bind(sources + (dest,), (key + glyph for key, glyph in rows.items()))
        return None

    remaining = [dest for dest in records[0][1] if any(
        values[dest] != observed[dest] for observed, values, _ in metered(records)
    )]
    body, prior = [], set()
    while remaining:
        for dest in metered(remaining):
            op = write(dest, prior)
            if op is not None:
                body.append(op)
                remaining.remove(dest)
                prior.add(dest)
                break
        else:
            return None
    return tuple(body)


def candidate_tests(space):
    for direction in DIRECTIONS:
        yield FrameTest(direction), lambda observed, frame, d=direction: frame[d]
    for offset in metered(space.window):
        yield BlankTest(offset), lambda observed, frame, o=offset: observed[o] == BLANK
        for glyph in reversed(space.G):
            yield LiteralTest(offset, glyph), lambda observed, frame, o=offset, g=glyph: observed[o] == g
    for a, b in metered(combinations(space.window, 2)):
        yield EqualTest(a, b), lambda observed, frame, a=a, b=b: observed[a] == observed[b]


def dispatch(records, space):
    if not space.max_guards:
        return None
    masks = {}
    for observed, targets, frame in metered(records):
        mask = tuple(o for o in metered(targets) if targets[o] != observed[o])
        masks.setdefault(mask, []).append((observed, targets, frame))
        if len(masks) > 2:
            return None
    if len(masks) != 2:
        return None
    left, right = masks.values()
    for test, predicate in metered(candidate_tests(space)):
        side = predicate(left[0][0], left[0][2])
        if all(predicate(observed, frame) == expected
               for group, expected in ((left, side), (right, not side))
               for observed, _, frame in metered(group)):
            yes, no = (local_fit(group, space) for group in ((left, right) if side else (right, left)))
            if yes is not None and no is not None:
                return (Guard(test, yes, no),)
    return None


def stopping(records, paths, space):
    """Fit observable tests up to the sole productive visit of each sweep."""
    def productive(record):
        observed, targets, _ = record
        return any(glyph != observed[o] for o, glyph in metered(targets.items()))

    visits = []
    stream = iter(records)
    for path in metered(paths):
        group = [next(stream) for _ in metered(path)]
        stops = [i for i, rec in enumerate(group) if productive(rec)]
        if len(stops) > 1:
            return None
        visits.extend(group[:stops[0] + 1] if stops else group)
    if len(visits) == len(records):
        return None

    def tree(group, guards):
        active = [productive(record) for record in metered(group)]
        if not any(active):
            return ()
        if all(active):
            body = local_fit(group, space)
            return body + (Exit(),) if body else None
        if not guards:
            return None

        best = None
        for test, predicate in metered(candidate_tests(space)):
            arms = [[], []]
            for record, need_write in metered(zip(group, active)):
                arms[predicate(record[0], record[2])].append((record, need_write))
            if not all(arms):
                continue
            score = max((len(arm) for arm in arms if all(
                need_write == arm[0][1] for _, need_write in metered(arm)
            )), default=0)
            if score and (best is None or score > best[0]):
                best = score, test, arms
        if best is not None:
            _, test, (no, yes) = best
            a = tree([record for record, _ in metered(yes)], guards - 1)
            b = tree([record for record, _ in metered(no)], guards - 1)
            if a is not None and b is not None:
                return (Guard(test, a, b),)
        return None

    return tree(visits, space.max_guards)


def observations(paths, cases, offsets, space, extra=None, fused=None):
    records = []
    for i, ((sheet, answer), path) in enumerate(metered(zip(cases, paths))):
        board = {} if extra is None or fused is not None else dict(metered(extra[i].items()))
        for focus in metered(path):
            if fused is not None:
                site = add(focus, fused)
                board[site] = extra[i][site]
            observed = {}
            for offset in metered(space.window):
                site = add(focus, offset)
                observed[offset] = board[site] if site in board else read(sheet, site)
            targets = {o: answer[add(focus, o)] for o in metered(offsets)}
            if any(observed[o] != BLANK and observed[o] != glyph for o, glyph in metered(targets.items())):
                return []
            frame = {d: not inside(sheet, add(focus, d)) for d in DIRECTIONS}
            records.append((observed, targets, frame))
            board.update((add(focus, o), glyph) for o, glyph in metered(targets.items()))
    return records


def continuation_states(paths, cases, target, space):
    """Partition observed prefixes by their joint continuation responses."""
    columns = sorted(metered(space.window), key=lambda o: abs(o[0]) + abs(o[1]))
    for size in range(1, min(len(columns), max(space.write_arities, default=0)) - 1):
        for sources in metered(combinations(columns, size)):
            final, words, alphabet = {}, [], set()
            for (sheet, answer), path in metered(zip(cases, paths)):
                word = tuple(tuple(read(sheet, add(focus, o)) for o in sources) for focus in metered(path))
                words.append(word)
                alphabet.update(metered(word))
                result = answer[add(path[-1], target)]
                if final.setdefault(word, result) != result:
                    break
            else:
                future = tuple((symbol,) for symbol in sorted(alphabet))
                prefixes = sorted(final, key=lambda word: (len(word), word))
                for probes in (((),), future, ((),) + future):
                    labels, transitions, state = {}, {}, {(): BLANK}
                    for word in metered(prefixes):
                        if not all(word + suffix in final for suffix in metered(probes)):
                            continue
                        signature = tuple(final[word + suffix] for suffix in metered(probes))
                        label = labels.setdefault(signature, len(labels))
                        if label >= len(space.G) or word[:-1] not in state:
                            break
                        glyph = space.G[label]
                        key = state[word[:-1]], word[-1]
                        if transitions.setdefault(key, glyph) != glyph:
                            break
                        state[word] = glyph
                    else:
                        sequences = []
                        for word in metered(words):
                            glyph, seq = BLANK, []
                            for symbol in metered(word):
                                glyph = transitions.get((glyph, symbol))
                                if glyph is None:
                                    break
                                seq.append(glyph)
                            if len(seq) != len(word):
                                break
                            sequences.append(seq)
                        else:
                            yield sequences


def hidden(paths, cases, targets, direction, space):
    for target in metered(targets):
        for states in continuation_states(paths, cases, target, space):
            for offset in metered(space.window):
                scratch = []
                for (sheet, answer), path, seq in metered(zip(cases, paths, states)):
                    cells = {add(focus, offset): glyph for focus, glyph in metered(zip(path, seq))}
                    if any(q in answer or read(sheet, q) != BLANK for q in metered(cells)):
                        break
                    scratch.append(cells)
                else:
                    scratch_cases = [(sheet, cells) for (sheet, _), cells in metered(zip(cases, scratch))]
                    produce = local_fit(observations(paths, scratch_cases, (offset,), space), space)
                    if not produce:
                        continue
                    use = local_fit(observations(paths, cases, targets, space, scratch, offset), space)
                    if use:
                        yield (Sweep(direction, body=produce + use),)
                    reverse = [path[::-1] for path in metered(paths)]
                    use = local_fit(observations(reverse, cases, targets, space, scratch), space)
                    if use:
                        yield Sweep(direction, body=produce), Sweep(opposite(direction), body=use)


def inside(sheet, site):
    return 0 <= site[0] < len(sheet) and 0 <= site[1] < len(sheet[0])


def opposite(direction):
    return -direction[0], -direction[1]


def path_for(sheet, start, outer, inner):
    def advance(focus, direction):
        if direction is not None:
            site = add(focus, direction)
            if inside(sheet, site):
                return site
        return None

    path, focus = [], start
    while focus is not None:
        poll()
        path.append(focus)
        if inner:
            while (site := advance(focus, inner)) is not None:
                poll()
                path.append(site)
                focus = site
            while (site := advance(focus, opposite(inner))) is not None:
                poll()
                focus = site
        focus = advance(focus, outer)
    return path


def wrap(body, outer, inner):
    if inner:
        body = Sweep(inner, body=body), Sweep(opposite(inner))
    return (Sweep(outer, body=body),) if outer else body


def propose(cases, space):
    """Propose walks and fit deposits against translated answer regions."""
    if all(read(sheet, site) == glyph for sheet, answer in metered(cases)
           for site, glyph in metered(answer.items())):
        yield ()
        return
    single = [(None, None)] + [(d, None) for d in DIRECTIONS if space.max_sweeps]
    nested = [(d, e) for d, e in product(DIRECTIONS, repeat=2)
              if space.max_sweeps >= 3 and bool(d[0]) != bool(e[0])]
    for distance in range(space.max_steps + 1):
        for walks in (single, nested):
            latent = []
            routes = [(d, e, False) for d, e in walks]
            if space.max_sweeps >= 2:
                routes.extend((d, e, True) for d, e in walks if d and not e)
            for move in DIRECTIONS if distance else ((0, 0),):
                start = distance * move[0], distance * move[1]
                prefix = (Step(move),) * distance
                straight = None
                for direction, inner, back in routes:
                    paths = [path_for(sheet, start, direction, inner) for sheet, _ in metered(cases)]
                    approach = prefix
                    if back:
                        if all(len(path) == 1 for path in metered(paths)):
                            continue
                        approach += wrap((), direction, None)
                        direction = opposite(direction)
                        paths = [path_for(sheet, path[-1], direction, None)
                                 for (sheet, _), path in metered(zip(cases, paths))]
                    if direction and all(len(path) == 1 for path in metered(paths)):
                        continue
                    targets = [offset for offset in metered(space.window) if all(
                        add(focus, offset) in answer for (_, answer), path in metered(zip(cases, paths))
                        for focus in metered(path)
                    )]
                    if not targets or any(
                        len(answer) != len(path) * len(targets) or
                        {add(focus, o) for focus in metered(path) for o in metered(targets)} != answer.keys()
                        for (_, answer), path in metered(zip(cases, paths))
                    ):
                        continue
                    records = observations(paths, cases, targets, space)
                    if not records:
                        continue
                    if direction and not inner and space.max_guards:
                        stop = stopping(records, paths, space)
                        if stop:
                            yield approach + wrap(stop, direction, inner)
                    choice = dispatch(records, space)
                    if choice:
                        yield approach + wrap(choice, direction, inner)
                    body = local_fit(records, space)
                    if body is not None:
                        if direction:
                            yield approach + wrap(body, direction, inner)
                        else:
                            straight = prefix + body
                    elif direction and not inner:
                        latent.append((approach, paths, targets, direction))
                if straight is not None:
                    yield straight
            for prefix, paths, targets, direction in metered(latent):
                for body in hidden(paths, cases, targets, direction, space):
                    yield prefix + body


def parts(block):
    for i, op in enumerate(block):
        for j in range(i + 1, len(block) + 1):
            poll()
            yield block[i:j]
        for sub in children(op):
            yield from parts(sub)


def children(op):
    if op[0] == "g":
        return op[2:]
    return op[3:] if op[0] == "s" else ()


def rewrite(block, part, change):
    out = []
    while block:
        poll()
        if block[:len(part)] == part:
            out.extend(change)
            block = block[len(part):]
        else:
            op, block = block[0], block[1:]
            subs = children(op)
            if subs:
                op = op[:-len(subs)] + tuple(rewrite(b, part, change) for b in subs)
            out.append(op)
    return tuple(out)


def instructions(space, names, remaining, loop, tables):
    """Generate a header and its marginal description including the first row."""
    if loop:
        yield Exit(), 1, tables
    if remaining['m']:
        for d in DIRECTIONS:
            yield Step(d), 1, tables
    if remaining['c']:
        for v in names:
            yield Call(v), 1, tables
    if remaining['s']:
        for d in DIRECTIONS:
            for checked in (True, False):
                yield ("s", d, checked), 1, tables
    if remaining['g']:
        for d in DIRECTIONS:
            yield ("g", FrameTest(d)), 2, tables
        for o in metered(space.window):
            yield ("g", BlankTest(o)), 2, tables
            for glyph in space.G:
                yield ("g", LiteralTest(o, glyph)), 3, tables
            for p in space.window:
                yield ("g", EqualTest(o, p)), 3, tables
    if remaining["w"] and space.rows:
        for arity in metered(space.write_arities):
            if arity > len(space.window):
                continue
            for ports in combinations(space.window, arity):
                for dest in range(arity):
                    yield ("w", ports, dest, len(tables)), 1 + 2 * arity, tables + (arity,)
            for i, existing_arity in enumerate(tables):
                if existing_arity == arity:
                    for ports in permutations(space.window, arity):
                        for dest in range(arity):
                            yield ("w", ports, dest, i), 1 + arity, tables


def joins(code):
    """Try relative alignments of overlapping tables, transporting all bindings."""
    writes = dict.fromkeys(part[0] for body in code.values() for part in parts(body)
                           if len(part) == 1 and part[0][0] == "w")

    def rename(block, bindings):
        out = []
        for op in metered(block):
            subs = children(op)
            out.append(bindings.get(op, op) if not subs else
                       op[:-len(subs)] + tuple(rename(body, bindings) for body in subs))
        return tuple(out)

    for a, b in metered(combinations(writes, 2)):
        left, right = a[3], b[3]
        arity = len(a[1])
        if arity != len(b[1]):
            continue
        for perm in metered(permutations(range(arity))):
            aligned = {"".join(row[i] for i in perm) for row in metered(right)}
            if set(left).isdisjoint(aligned) or (left == right and set(left) != aligned):
                continue
            _, order, _, table = bind(tuple(range(arity)), set(left) | aligned)
            align_right = tuple(perm[i] for i in order)
            bindings = {}
            for write in metered(writes):
                if left == right:
                    if write != b:
                        continue
                elif write[3] not in (left, right):
                    continue
                cols = order if left != right and write[3] == left else align_right
                _, ports, dest, _ = write
                bindings[write] = ("w", tuple(ports[i] for i in cols), cols.index(dest), table)
            if any(op != new for op, new in bindings.items()):
                yield {v: rename(body, bindings) for v, body in code.items()}


class _NeedRow(Exception):
    """An external run encountered a previously unsupported projection."""


def residual(tasks, space, floor, competitive, offer):
    """One resumable depth-first stack per auxiliary-count stratum."""
    price = space.prices.b

    def fit(code, rows, length):
        if length > space.L or not competitive(floor + price * length):
            return

        def lookup(table, dest, observed):
            key = observed[:dest] + observed[dest + 1:]
            for row in metered(rows[table]):
                if row[:dest] + row[dest + 1:] == key:
                    return rows[table]
            raise _NeedRow(table, dest, observed)

        try:
            for name, cases in tasks.items():
                for sheet, answer in metered(cases):
                    _run(name, sheet, answer, code, space, grow=lookup)
        except _NeedRow as missing:
            table, dest, observed = missing.args
            if len(rows[table]) < space.rows:
                for glyph in metered(BLANK + space.G):
                    relation = rows[table] + (observed[:dest] + glyph + observed[dest + 1:],)
                    extra = len(observed) if rows[table] else 0  # The first row was charged in syntax.
                    yield fit(code, rows[:table] + (relation,) + rows[table + 1:], length + extra)
            return
        except RunFailure:
            return
        if not all(rows):
            return
        bindings = [bind(tuple(range(len(R[0]))), R) for R in metered(rows)]
        if len({write[3] for write in bindings}) != len(rows):
            return

        def freeze(seq):
            for op in metered(seq):
                if op[0] == "w":
                    _, ports, dest, table = op
                    _, order, _, relation = bindings[table]
                    yield "w", tuple(ports[k] for k in order), order.index(dest), relation
                else:
                    subs = children(op)
                    yield op[:-len(subs)] + tuple(tuple(freeze(body)) for body in subs) if subs else op

        offer({v: tuple(freeze(body)) for v, body in code.items()}, complete=True)

    def extend(opened, code, remaining, tables, length):
        if length > space.L or not competitive(floor + price * length):
            return
        if not opened:
            try:
                description(tasks, code, space, symbolic=True)
            except InvalidProgram:
                return
            yield fit(code, ((),) * len(tables), length)
            return
        owner, seq, in_sweep = opened[-1]
        stack = opened[:-1]
        if isinstance(owner, str):
            yield extend(stack, {**code, owner: seq}, remaining, tables, length)
        elif owner[0] == "g" and len(owner) == 2:
            yield extend(stack + ((owner + (seq,), (), in_sweep),), code, remaining, tables, length)
        else:
            parent, body, inside = stack[-1]
            frames = stack[:-1] + ((parent, body + (owner + (seq,),), inside),)
            yield extend(frames, code, remaining, tables, length)
        if length == space.L:
            return
        for op, cost, new in metered(instructions(space, names, remaining, in_sweep, tables)):
            kind = op[0]
            if kind in ("s", "g"):
                frames = opened + ((op, (), in_sweep or kind == "s"),)
            else:
                frames = stack + ((owner, seq + (op,), in_sweep),)
            counts = remaining.copy()
            counts[kind] -= 1
            yield extend(frames, code, counts, new, length + cost)

    counts = Counter(w=space.max_writes, s=space.max_sweeps, g=space.max_guards,
                     m=space.max_steps, c=space.max_calls)
    names = list(tasks)
    name = "@"
    for n in range(min(space.max_defs, space.L) + 1):
        lower = floor + price * n
        if not competitive(lower):
            return
        frames = tuple((v, (), False) for v in reversed(names))
        stack = [extend(frames, {}, counts, (), n)]
        while stack:
            poll()
            child = next(stack[-1], None)
            if child is None:
                stack.pop()
            else:
                stack.append(child)
            yield lower
        while name in names:
            poll()
            name += "@"
        names.append(name)


def solve(tasks: Tasks, space: SearchSpace, *, seconds=60, nodes=10**8, rounds=None) -> SearchResult:
    """Interleave guided edits with exhaustive search and retain a global floor."""
    token = _budget.set(Budget(nodes, perf_counter() + seconds))
    prices = space.prices
    incumbent = None
    lower = Fraction(0)

    def competitive(bound):
        return incumbent is None or bound < incumbent.J

    def offer(code, complete=False):
        nonlocal incumbent
        try:
            data = analyze(tasks, code, space)
        except (InvalidProgram, RunFailure):
            return None
        physical = prices.b * data.length + prices.t * data.ticks + prices.p * data.area
        if complete:
            bound = physical
            for name in metered(tasks):
                exercises = data.loads[name]
                ideal = peak_load(exercises, data.breadth.keys() - {name}, prices.rho)
                if ideal > prices.H:
                    return None
                cold = peak_load(exercises, (), prices.rho)
                bound += (prices.s + prices.alpha * data.breadth[name]
                          + prices.gamma * max(0, ideal - prices.c) + prices.e * (cold > prices.H))
            if not competitive(bound):
                return None
        result = teaching_order(tasks, space, data, complete=complete)
        if result is not None:
            order, exact, sizes, tuition = result
            predicted = physical + tuition
            if competitive(predicted) or (incumbent is not None and predicted == incumbent.J
                                          and exact and not incumbent.exact):
                score = verify(tasks, code, space, order)
                if score != predicted:
                    raise AssertionError("teaching search and independent replay disagree")
                incumbent = Solution(score, code, order, exact, sizes, data.physical)
        return data

    edits = set()

    def repair(code, focus=None):
        data = offer(code)
        yield
        if len(code) - len(tasks) >= space.max_defs or not space.max_calls:
            return data
        counts = Counter(part for v, body in code.items() if focus is None or v == focus
                         for part in parts(body))
        name = "@"
        while name in code:
            name += "@"
        for part, count in metered(counts.most_common()):
            if count == 1 and data and all(
                    peak_load(data.loads[v], (), prices.rho) <= min(prices.c, prices.H)
                    for v, body in code.items() if v in data.loads and part in parts(body)):
                continue
            trial = {v: rewrite(body, part, (Call(name),)) for v, body in code.items()}
            trial[name] = part
            key = tuple(trial.items())
            if key not in edits:
                edits.add(key)
                offer(trial)
                yield
        return data

    def guided():
        streams = {name: propose(cases, space) for name, cases in tasks.items()}
        code = {name: next(stream, None) for name, stream in streams.items()}
        if None in code.values():
            return
        data = yield from repair(code)
        for name in metered(tasks):
            if data and peak_load(data.loads[name], (), prices.rho) <= prices.H:
                continue
            alt = next(streams[name], None)
            if alt is not None:
                yield from repair({**code, name: alt})
        seen = set()
        while True:
            current = incumbent
            selected = current.code if current else code
            if current:
                data = analyze(tasks, selected, space, lessons=current.ancestors.keys() - tasks.keys())
                worst = max(tasks, key=lambda v: peak_load(data.loads[v], current.ancestors[v], prices.rho))
                if peak_load(data.loads[worst], current.ancestors[worst], prices.rho) > prices.c:
                    yield from repair(selected, worst)
            for trial in joins(selected):
                key = tuple(trial.values())
                if key not in seen:
                    seen.add(key)
                    offer(trial)
                    yield
            if incumbent is current:
                break

    try:
        validate(tasks, space)
        area = ticks = 0
        floor = Fraction(0)
        for cases in tasks.values():
            peak = 1
            for sheet, answer in metered(cases):
                missing = sum(read(sheet, cell) != glyph for cell, glyph in metered(answer.items()))
                ticks += 1 + 4 * missing
                area = max(area, len(sheet) * len(sheet[0]))
                peak = max(peak, 1 + prices.rho * Fraction(25 * missing, 8))
            floor += prices.s + prices.alpha + prices.gamma * max(0, peak - prices.c)
        lower = floor + prices.t * ticks + prices.p * area
        search = residual(tasks, space, lower, competitive, offer)
        guide = guided()
        while rounds is None or rounds > 0:
            if rounds is not None:
                rounds -= 1
            bound = next(search, None)
            if bound is None:
                return SearchResult(incumbent, True, incumbent.J if incumbent else None)
            lower = bound
            next(guide, None)
    except Interrupted:
        pass
    finally:
        _budget.reset(token)
    return SearchResult(incumbent, False, min(lower, incumbent.J) if incumbent else lower)
