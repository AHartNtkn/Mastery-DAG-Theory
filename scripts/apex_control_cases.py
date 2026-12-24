"""Non-arithmetic controls for Apex acquisition, staging, and synthesis."""

from dataclasses import replace
from fractions import Fraction
from itertools import product
from resource import RUSAGE_SELF, getrusage

from mastery_dag.apex import discovery, practice, solver
from mastery_dag.apex.synthesis.words import split_columns
from mastery_dag.c123 import c1, c2


CONTROL_LIMITS = c2.Limits(paper=98_304, ticks=120_000)
PALETTE = (40, 41, 42)
CONS, NIL = 38, 39


def word(symbols):
    return c1.Incidence(symbols, tuple(
        (*c1.EMPTY_SLOTS[:c1.NEXT], i + 1 if i + 1 < len(symbols) else None,
         *c1.EMPTY_SLOTS[c1.NEXT + 1:])
        for i in range(len(symbols))
    ), (0,))


def form(tag, *children):
    """Construct a graph with independently written fields."""
    labels, links = [tag], [None]
    fields = list(c1.EMPTY_SLOTS)
    assert len(children) <= 4
    for slot, child in zip((*c1.FIELD_SLOTS, 3, 4), children):
        offset = len(labels)
        fields[slot] = offset + child.entries[0]
        labels.extend(child.labels)
        links.extend(tuple(None if n is None else n + offset for n in row) for row in child.links)
    links[0] = tuple(fields)
    return practice.raw_key(c1.Incidence(tuple(labels), tuple(links), (0,)))


def sequence(values):
    tail = form(NIL)
    for value in reversed(values):
        tail = form(CONS, word(value), tail)
    return tail


def transductions(*, long_loop):
    colors = (30, 31, 32, 33)
    maps = {71: (32, 30, 33, 31), 72: (31, 31, 30, 32), 73: (30, 31, 32, 31),
            76: (33, 32, 31, 30)}

    def transform(tag, symbols):
        return word(tuple(maps[tag][colors.index(symbol)] for symbol in symbols))

    def answer(tag, symbols):
        if tag == 70:
            return word((30 if symbols[0] in colors[:2] else 31,))
        if tag == 74:
            return form(75, transform(71, symbols), transform(73, symbols))
        return transform(tag, symbols)

    def request(tag):
        def accepts(raw, output):
            prompt = c1.read_prompt(raw, 1)
            return bool(prompt and prompt.tag == tag and prompt.words[0]
                        and set(prompt.words[0]) <= set(colors)
                        and output == answer(tag, prompt.words[0]))

        fit = tuple((c1.render_words(tag, (symbols,)), (answer(tag, symbols),))
                    for size in (1, 2) for symbols in product(colors, repeat=size))
        if tag == 76:
            sizes = (1, 2, 4, 8, 16, 128, 512, 3072)
        else:
            sizes = (1, 2, 3, 4, 5) if long_loop else (3, 4, 5)
        prompts = tuple(c1.render_words(tag, ((colors * (2 + size // 4))[start:start + size],))
                        for size in sizes for start in range(1 if size > 16 else 4))
        return discovery.Request(prompts, accepts, solved=fit, clock=CONTROL_LIMITS.ticks)

    tags = (70, 71, 72, 73, 74, 76) if long_loop else (71, 72, 73, 74)
    requests = tuple(map(request, tags))
    choices = discovery.discover_routes(requests, limits=CONTROL_LIMITS)
    routes = dict(zip(tags, choices, strict=True))
    assert all(choices) and len(routes[71]) > 1
    assert {len(route.contracts) for route in routes[73]} >= {1, 3}
    assert any(len(route.contracts) == 3 for route in routes[74])
    partitions = {tag: tuple({tag: route} for route in routes[tag]) for tag in tags}
    population = solver.Population(tuple(
        solver.Question(1, (solver.Stratum(1, ((raw, 1),)),))
        for request in requests for raw in request.prompts
    ))
    return discovery.build_catalogue(
        requests, partitions=partitions, limits=CONTROL_LIMITS, population=population,
        probe_fuel=1, parameters=solver.Parameters(H=60 if long_loop else 450,
                                                   assessment_weight=150, c=50, gamma=8),
    )


def stage_tag(design, stage):
    tags = {design.practice.records[r].raw.labels[0] for r in design.assessments[stage]}
    tag, = tags
    return tag


def symbolic_request(tag, fit, held, answer):
    def examples(grid):
        return {form(tag, *(word(value) if isinstance(value, tuple) else value for value in args)):
                (answer(*args),) for args in grid}

    fit, held = examples(fit), examples(held)
    assert fit.keys().isdisjoint(held)
    expected = fit | held

    def accepts(raw, output):
        return output in expected.get(raw, ())

    return discovery.Request(tuple(held), accepts, solved=tuple(fit.items()))


def repaint(left, right, colors=PALETTE):
    table = ((1, 1, 2), (2, 0, 2), (0, 2, 0))
    return tuple(colors[table[colors.index(a)][colors.index(b)]]
                 for a, b in zip(left, right, strict=True))


def verify_symbolic_staging():
    letters = transductions(long_loop=False)
    search = solver._OrderSearch(letters, False)
    alternatives = tuple(block.schedules for block in letters.blocks)
    switches = tuple(tuple((row, None) for row in block) for block in alternatives)

    def call_support(selected):
        active = frozenset(r for row in selected for r in row.records)
        public = {search.full[letters.practice.records[r].head] for r in active}
        called = set().union(*(search.record_calls[r] for r in active))
        return called, called - public

    fallback = next(selected for selected in product(*alternatives) if call_support(selected)[1])
    warm = next(solver._structural_installations(switches, fallback, search, lambda: None))
    called, unmatched = call_support(warm)
    assert called and not unmatched

    result = solver.solve(letters)
    design = result.design
    assert result.status == "OPTIMAL" and design is not None
    solver.verify(letters, design)
    intro = {s for s in design.stages if not design.practice.stages[s].full}
    assert {stage_tag(design, s) for s in intro} == {71, 72, 73, 74}
    cross = {(stage_tag(design, u), stage_tag(design, v)) for u, v in design.covers
             if stage_tag(design, u) != stage_tag(design, v)}
    assert cross == {(71, 74), (73, 74)}
    assert any(len(design.practice.stages[s].predicates) > 1 for s in intro)
    for s in intro:
        (measure, bound), = design.practice.minimal_predicates(s, design.active_records)
        head = design.practice.stages[s].head
        assert {r for r in design.active_records if design.practice.records[r].head == head
                and design.practice.records[r].measures.get(measure, 0) <= bound} == design.assessments[s]

    print("G4 Recolor, Stencil, Print and Proof sheet passed with staged whole-skill help",
          flush=True)

    stripe = transductions(long_loop=True)
    assert solver.solve(stripe).status == "INFEASIBLE"
    result = solver.solve(stripe, load_law="L2", relative_gap=Fraction(1, 100))
    design = result.design
    assert design is not None
    solver.verify(stripe, design, load_law="L2")
    levels = {s for s in design.stages if stage_tag(design, s) == 76}
    full, = (s for s in levels if design.practice.stages[s].full)
    assert len(levels) > 1
    assert any((s, full) in design.order for s in levels - {full})
    assert max(design.loads.values()) <= 60
    stripe_rows = [design.practice.records[r] for r in design.assessments[full]]
    assert {len(c1.read_prompt(row.raw, 1).words[0]) for row in stripe_rows} == {
        1, 2, 4, 8, 16, 128, 512, 3072
    }
    assert max(row.ticks for row in stripe_rows) >= 55_330
    assert design.deployment == sum(design.practice.records[r].ticks for r in design.active_records)
    assert getrusage(RUSAGE_SELF).ru_maxrss < 2_500_000
    print(f"G5 Stripe passed at H=60 with L2 load {design.loads[full]} and "
          f"{len(levels) - 1} introductory stages. L0 was infeasible.", flush=True)


def symbolic_requests(renaming=None):
    renaming = {} if renaming is None else renaming
    colors = tuple(renaming.get(symbol, symbol) for symbol in PALETTE)
    counts = tuple(renaming.get(symbol, symbol) for symbol in range(1, 7))
    short = tuple(product(colors, repeat=1)) + tuple(product(colors, repeat=2))
    long = tuple(product(colors, repeat=3))
    separator = (61,)
    requests = {}

    def add(name, grid, answer):
        requests[name] = symbolic_request(70 + len(requests), grid(False), grid(True), answer)

    def pairs(held):
        for width in ((3,) if held else (1, 2)):
            yield from product(tuple(product(colors, repeat=width)), repeat=2)

    def series(seed, palette, count):
        values = []
        for _ in range(count):
            values.append(seed)
            seed = repaint(seed, palette, colors)
        return values

    def ribbons(held):
        if held:
            return ((a, b, (n,)) for a, b, n in product(long[:6], long[::4], counts[4:]))
        return ((a, b, (n,)) for a, b, n in product(short[:3], short[:3], counts[1:4]))

    def counters(held):
        size = 2 if held else 1
        for count, operator in product(counts, repeat=2):
            yield (count,) * size, (operator,) * size

    def countdown(count, operator):
        indices = (counts.index(symbol) + (-1 if op == counts[0] else 1)
                   for symbol, op in zip(count, operator, strict=True))
        return word(tuple(counts[max(0, min(len(counts) - 1, i))] for i in indices))

    def next_inputs(held):
        return ((sequence(series(a, b, 3)), b)
                for a, b in product(long[::3] if held else short[:3], repeat=2))

    def next_term(prefix, palette):
        node = prefix.entries[0]
        while prefix.labels[prefix.links[node][1]] == CONS:
            node = prefix.links[node][1]
        value = []
        node = prefix.links[node][0]
        while node is not None:
            value.append(prefix.labels[node])
            node = prefix.links[node][c1.NEXT]
        return word(repaint(tuple(value), palette, colors))

    def records(held):
        return product(long[::5] if held else short, repeat=2)

    def joined(held):
        return ((a + separator + b,) for a, b in records(held))

    def split(symbols):
        i = symbols.index(separator[0])
        return symbols[:i], symbols[i + 1:]

    def color(symbols):
        return int(symbols[0] == colors[1])

    add("Repaint", pairs, lambda a, b: word(repaint(a, b, colors)))
    add("Ribbon", ribbons, lambda a, b, n: sequence(series(a, b, counts.index(n[0]) + 1)))
    add("Countdown", counters, countdown)
    add("Next", next_inputs, next_term)
    add("Fields", joined, lambda s: form(52, *map(word, split(s))))
    add("Swap", joined, lambda s: word(split(s)[1] + separator + split(s)[0]))
    add("Join", records, lambda a, b: word(a + separator + b))
    add("End", joined, lambda s: word(s[-1:]))
    add("Color", lambda held: product(long if held else short), lambda s: word((48 + color(s),)))
    return requests


def verify_symbolic_synthesis():
    requests = symbolic_requests()
    options = discovery.discover_routes(tuple(requests.values()))
    routes = dict(zip(requests, options, strict=True))
    assert all(routes.values()), [name for name, choices in routes.items() if not choices]
    for caller, donor in (("Ribbon", "Repaint"), ("Ribbon", "Countdown"), ("Next", "Repaint")):
        assert calls(routes[caller], requests[donor]), (caller, [r.description for r in routes[caller]])

    renaming = dict(zip((*PALETTE, 1, 2, 3, 4, 5, 6),
                        (42, 40, 41, 4, 6, 2, 1, 5, 3), strict=True))

    def rename(graph):
        return replace(graph, labels=tuple(renaming.get(symbol, symbol) for symbol in graph.labels))

    def ribbon_checker(options, library):
        route = next((route for route in options if all(
            calls((route,), library[name]) for name in ("Repaint", "Countdown"))), None)
        assert route is not None, [route.description for route in options]
        return practice.checked_factors(
            route.linked, {contract.module.name: contract for contract in route.contracts},
            public_entries=(route.linked.entry,),
        )

    selected = ("Repaint", "Countdown", "Ribbon")
    renamed = symbolic_requests(renaming)
    _, _, variants = discovery.discover_routes(tuple(renamed[name] for name in selected))
    original = ribbon_checker(routes["Ribbon"], requests)
    permuted = ribbon_checker(variants, renamed)
    known = [raw for raw, _ in requests["Ribbon"].solved]
    for raw in (*known, *requests["Ribbon"].prompts):
        replay, _ = original.verify(raw, discovery.LIMITS)
        renamed_replay, _ = permuted.verify(rename(raw), discovery.LIMITS)
        assert renamed_replay.submission == rename(replay.submission)
        assert renamed["Ribbon"].accepts(rename(raw), renamed_replay.submission)
    assert getrusage(RUSAGE_SELF).ru_maxrss < 500 * 1024
    print(f"G6 symbolic synthesis passed {len(routes)} requests on "
          f"{sum(len(request.prompts) for request in requests.values()):,} unseen prompts "
          "and Ribbon is invariant under symbol renaming",
          flush=True)


def calls(routes, donor):
    return any(contract.accepts is donor.accepts for route in routes for contract in route.contracts)


def verify_composed_synthesis():
    short = tuple(product(PALETTE, repeat=2))
    long = tuple(product(PALETTE, repeat=3))[::4]
    separator = 61

    def delimited(words):
        return ((a + (separator,) + b,) for a, b in product(words, repeat=2))

    def separated(symbols):
        cut = symbols.index(separator)
        return word(repaint(symbols[:cut], symbols[cut + 1:]))

    def switched(a, b, c):
        return word(repaint(a, c) if a == b else repaint(c, b))

    def decorated(words):
        return ((serial, badge) for (serial,), badge in product(delimited(words), ((7,), (8,))))

    split_request = symbolic_request(90, delimited(short), delimited(long), separated)
    donor = symbolic_requests()["Repaint"]
    requests = (donor, split_request,
                symbolic_request(91, product(short[:4], repeat=3),
                                 product(long[:5], repeat=3), switched),
                symbolic_request(93, decorated(short), decorated(long),
                                 lambda serial, badge: form(69, separated(serial), word(badge),
                                                            word(serial), word((64,)))))
    _, spans, branches, composed = discovery.discover_routes(requests)
    assert calls(spans, donor), [route.description for route in spans]
    assert calls(branches, donor), [route.description for route in branches]
    assert calls(composed, split_request), [route.description for route in composed]


def verify_word_spans():
    path = "x", (0,)
    left = ((6, 8), (8, 6))
    right = ((60, 73), (73, 60))
    for prefixes, suffixes in ((left[:1], right), (left, right[:1]), (left, right)):
        column = tuple(a + (61,) + b for a, b in product(prefixes, suffixes))
        extracted = split_columns({path: column})
        assert bool(extracted) == (len(prefixes) == len(suffixes) == 2)

    def swap(separator):
        def examples(colors, sizes):
            words = tuple(w for size in sizes for w in product(colors, repeat=size))
            return ((a + (separator,) + b,) for a, b in product(words, repeat=2))

        def answer(symbols):
            cut = symbols.index(separator)
            return word(symbols[cut + 1:] + (separator,) + symbols[:cut])

        request = symbolic_request(92, examples((6, 8), (1, 2)), examples((60, 73), (3, 4)),
                                   answer)
        routes = discovery.discover_routes(request)
        assert routes
        held_answers = [answer(c1.read_prompt(raw, 1).words[0]) for raw in request.prompts]
        rotated = dict(zip(request.prompts, held_answers[1:] + held_answers[:1], strict=True))

        def wrong(raw, output):
            return output == rotated[raw] if raw in rotated else request.accepts(raw, output)

        assert not discovery.discover_routes(replace(request, accepts=wrong))

    for separator in (21, 94):
        swap(separator)
    assert getrusage(RUSAGE_SELF).ru_maxrss < 500 * 1024


def verify_sequence_recognition():
    def rotate(state, offsets, direction):
        return tuple(PALETTE[(PALETTE.index(s) + direction * PALETTE.index(o)) % len(PALETTE)]
                     for s, o in zip(state, offsets, strict=True))

    def pairs(sizes):
        for size in sizes:
            yield from product(tuple(product(PALETTE, repeat=size)), repeat=2)

    def operation(tag, direction):
        return symbolic_request(tag, pairs((1, 2)), pairs((3,)),
                                lambda s, o: word(rotate(s, o, direction)))

    def progressions(sizes):
        samples = {}
        for seed, offsets in pairs(sizes):
            if set(offsets) == {PALETTE[0]}:
                continue
            for direction in (1, -1):
                if direction == 1:
                    second = rotate(seed, offsets, direction)
                    third = rotate(second, offsets, direction)
                else:
                    second = rotate(offsets, seed, direction)
                    third = rotate(offsets, second, direction)
                    if second == seed:
                        continue
                raw = sequence((seed, second, third))
                assert raw not in samples
                samples[raw] = form(57, word((58 if direction == 1 else 59,)), word(offsets))
        return samples

    forward, backward = operation(98, 1), operation(99, -1)
    fit, held = progressions((1, 2)), progressions((3,))
    labels = fit | held
    recognition = symbolic_request(100, ((s,) for s in fit), ((s,) for s in held), labels.__getitem__)
    _, _, routes = discovery.discover_routes((forward, backward, recognition))
    assert calls(routes, forward) and calls(routes, backward), [route.description for route in routes]
