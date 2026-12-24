"""Finite synthesis certification, dispatch, and canonical C2 heads."""

from collections import defaultdict, deque
from collections.abc import Callable, Mapping
from typing import TYPE_CHECKING
from dataclasses import dataclass, field, replace
from functools import lru_cache
from itertools import permutations, product
from types import MappingProxyType

from ..c123 import c1, c2
from .linkage import CodeRef, LinkedImage, Module, link, module_atoms

if TYPE_CHECKING:
    from .practice import CallContract

Op, Reg, Lit = c2.Op, c2.Reg, c2.Lit
R = tuple(map(Reg, range(c2.DATA_WORDS)))
NULL = Lit(None)
_TARGET = (Op.EQ, Op.NE, Op.JUMP, Op.CALL)


@dataclass(frozen=True, slots=True)
class Head:
    """The controller's rooted graph on numbered formal value ports."""

    graph: tuple
    _hash: int = field(init=False, compare=False, repr=False)

    def __post_init__(self):
        object.__setattr__(self, "_hash", hash(self.graph))

    def __hash__(self):
        return self._hash


@lru_cache(maxsize=4096)
def _intern_head(graph):
    return Head(graph)


def _occurrences(graph, roots):
    """Least occurrence-renaming serialization for ordered named edges."""
    order = list(dict.fromkeys(node for node in roots if node is not None))
    indices = {node: index for index, node in enumerate(order)}
    result = []
    for node in order:
        row = []
        for child in graph.links[node]:
            if child is not None and child not in indices:
                indices[child] = len(order)
                order.append(child)
            row.append(None if child is None else indices[child])
        result.append((graph.labels[node], tuple(row)))
    return tuple(indices.get(node) for node in roots), tuple(result)


def _at(raw, path):
    node, = raw.entries
    for slot in path:
        if node is None:
            raise ValueError("formal input follows an absent occurrence")
        node = raw.links[node][slot]
    return node


@dataclass(frozen=True, slots=True)
class HeadExtraction:
    head: Head
    paths: tuple[tuple[int, ...], ...]
    tag: int
    entry: int

    def binding(self, raw):
        if raw.labels[raw.entries[0]] != self.tag:
            raise ValueError("raw tag differs from its specialized entry")
        return _occurrences(raw, tuple(_at(raw, path) for path in self.paths))


@dataclass(frozen=True, slots=True)
class _Port:
    path: tuple


@dataclass(frozen=True, slots=True)
class _Tag:
    label: int


@dataclass(frozen=True, slots=True)
class _Resume:
    pc: int


_ROOT = _Port(())
_UNKNOWN = object()


def _argument(state, operand):
    return state[operand.index] if isinstance(operand, Reg) else operand


def _replace(state, register, value):
    return state[:register.index] + (value,) + state[register.index + 1:]


def _routing_step(code, tag, pc, state, raw=None):
    """Specialize tests on dispatch labels and expose immutable field wiring."""
    op, args = code[pc].op, code[pc].args
    if op == Op.READ and _argument(state, args[1]) == _ROOT:
        return pc + 1, _replace(state, args[0], _Tag(tag))
    if op in (Op.EQ, Op.NE):
        left, right = (_argument(state, operand) for operand in args[:2])
        if isinstance(left, _Tag) and isinstance(right, (Lit, _Tag)):
            same = left.label == (right.label if isinstance(right, _Tag) else right.value)
            return (args[-1] if same == (op == Op.EQ) else pc + 1), state
    if op == Op.COPY:
        value = _argument(state, args[1])
        if value == _ROOT or isinstance(value, _Tag) or raw is not None and isinstance(value, _Port):
            return pc + 1, _replace(state, args[0], value)
    if op == Op.JUMP and raw is not None:
        return args[0], state
    if op == Op.FOLLOW and raw is not None:
        base = _argument(state, args[1])
        slot = args[2]
        if isinstance(base, _Port) and slot != c1.NEXT:
            node = _at(raw, base.path)
            # Only descend through present constructor fields. A timing- or
            # digit-dependent cursor move belongs to the executable body.
            if raw.links[node][slot] is not None and raw.links[node][c1.NEXT] is None:
                return pc + 1, _replace(state, args[0], _Port((*base.path, slot)))
    return None


@lru_cache(maxsize=128)
def _live_registers(image, entry):
    """Forget routing bindings after their last possible read."""
    code = image.code
    reachable = {entry}
    pending = [entry]
    while pending:
        pc = pending.pop()
        op, args = code[pc].op, code[pc].args
        targets = args[-1:] if op in _TARGET else ()
        if op not in (Op.JUMP, Op.RETURN, Op.FAIL, Op.STOP):
            targets = (*targets, pc + 1)
        for address in targets:
            if address < len(code) and address not in reachable:
                reachable.add(address)
                pending.append(address)
    order = sorted(reachable, reverse=True)
    resumes = [set() for _ in range(c2.DATA_WORDS)]
    copies = set()
    for pc in order:
        instruction = code[pc]
        if instruction.op == Op.CALL:
            resumes[instruction.args[0].index].add(pc + 1)
        if instruction.op == Op.COPY and isinstance(instruction.args[1], Reg):
            copies.add(tuple(reg.index for reg in instruction.args))
    while any(resumes[source] - resumes[dest] for dest, source in copies):
        for dest, source in copies:
            resumes[dest].update(resumes[source])
    data = {}
    for pc in order:
        instruction = code[pc]
        op, args = instruction.op, instruction.args
        written = ()
        if op in (Op.COPY, Op.READ, Op.FOLLOW, Op.ALLOC):
            written, read = args[:1], args[1:]
        elif op == Op.PROBE:
            written, read = args[-2:], args[1:3]
        elif op == Op.CALL:
            written, read = args[:1], ()
        else:
            read = args
        if op in (Op.FAIL, Op.STOP):
            successors = ()
        elif op in (Op.CALL, Op.JUMP):
            successors = args[-1:]
        elif op in (Op.EQ, Op.NE):
            successors = (pc + 1, args[-1])
        elif op == Op.RETURN:
            successors = resumes[args[0].index]
        else:
            successors = (pc + 1,)
        data[pc] = (sum({1 << reg.index for reg in read if isinstance(reg, Reg)}),
                    sum({1 << reg.index for reg in written}),
                    tuple(addr for addr in successors if addr < len(code)))
    live = [0] * len(code)
    changed = True
    while changed:
        changed = False
        for pc in order:
            read, written, successors = data[pc]
            after = 0
            for addr in successors:
                after |= live[addr]
            values = read | (after & ~written)
            if values != live[pc]:
                live[pc] = values
                changed = True
    return tuple(live)


def _target_graph(image, raw, entry, initial, callable_entry):
    code = image.code
    live = _live_registers(image, entry)
    tag = raw.labels[raw.entries[0]]
    state = (_ROOT,) + (_UNKNOWN,) * (c2.DATA_WORDS - 1)
    for register, value in (initial or {}).items():
        state = _replace(state, Reg(register), _Tag(value) if value is not None else _UNKNOWN)
    if callable_entry:
        state = _replace(state, R[-1], _Resume(-1))
    seen = set()
    while (change := _routing_step(code, tag, entry, state, raw)) is not None:
        if (entry, state) in seen:
            raise ValueError("nonterminating public routing prefix")
        seen.add((entry, state))
        entry, state = change
    inputs = tuple((index, value.path) for index, value in enumerate(state)
                   if live[entry] & (1 << index) and isinstance(value, _Port) and value != _ROOT)
    state = tuple(_UNKNOWN if isinstance(value, _Port) and value != _ROOT else value
                  for value in state)

    return entry, inputs, _executable_graph(image, tag, entry, state)


@lru_cache(maxsize=256)
def _executable_graph(image, tag, entry, state):
    code = image.code
    live = _live_registers(image, entry)

    def strip(pc, regs):
        seen = set()
        while (change := _routing_step(code, tag, pc, regs)) is not None:
            if (pc, regs) in seen:
                raise ValueError("nonterminating public routing tests")
            seen.add((pc, regs))
            pc, regs = change
        bound = live[pc]
        return pc, tuple(value if bound & (1 << index) else _UNKNOWN
                         for index, value in enumerate(regs))

    first = strip(entry, state)
    pending = deque([first])
    indices = {first: 0}
    reached = []
    while pending:
        pc, regs = pending.popleft()
        if len(indices) > 4 * len(code) ** 2:
            raise ValueError("normalized controller exceeds graph bound")
        op, operands = code[pc].op, code[pc].args
        args = operands[:-1] if op in _TARGET else operands
        if op == Op.FOLLOW and _argument(regs, args[1]) == _ROOT:
            path = (args[2],)
            args = (args[0], _Port(path))
            label = "input"
        elif op == Op.PROBE:
            table = image.tables[args[0]]
            args = ((table.row_origin, table.col_origin, table.rows), *args[1:])
            label = op.name
        else:
            label = op.name

        # Router values may only reach the dispatch operations stripped above.
        if op in (Op.COPY, Op.READ, Op.FOLLOW, Op.ALLOC, Op.RELABEL):
            read = args[1:2] if op not in (Op.RELABEL,) else args[:2]
        elif op == Op.PROBE:
            read = args[1:3]
        elif op in (Op.EQ, Op.NE, Op.STOP, Op.RETURN, Op.LINK):
            read = args
        else:
            read = ()
        for operand in read:
            if isinstance(operand, Reg):
                value = _argument(regs, operand)
                if value == _ROOT or isinstance(value, _Tag):
                    raise ValueError("routing data escapes to an executable operation")

        if op == Op.COPY:
            value = _argument(regs, args[1])
            regs = _replace(regs, args[0], value if isinstance(value, _Resume) else _UNKNOWN)
        elif op in (Op.READ, Op.FOLLOW, Op.ALLOC):
            regs = _replace(regs, args[0], _UNKNOWN)
        elif op == Op.CALL:
            regs = _replace(regs, args[0], _Resume(pc + 1))
        elif op == Op.PROBE:
            for dest in args[-2:]:
                regs = _replace(regs, dest, _UNKNOWN)
        if op in (Op.STOP, Op.FAIL):
            successors = ()
        elif op in (Op.EQ, Op.NE):
            successors = (pc + 1, operands[-1])
        elif op == Op.JUMP:
            successors = (operands[-1],)
        elif op == Op.CALL:
            successors = (operands[-1],)
        elif op == Op.RETURN:
            continuation = _argument(regs, args[0])
            if not isinstance(continuation, _Resume):
                raise ValueError("return has no matching sealed continuation")
            if continuation.pc < 0:
                label, args, successors = Op.STOP.name, (R[0],), ()
            else:
                successors = (continuation.pc,)
        else:
            successors = (pc + 1,)

        edges = []
        for address in successors:
            if not 0 <= address < len(code):
                raise ValueError("controller falls outside code")
            node = strip(address, regs)
            if node not in indices:
                indices[node] = len(indices)
                pending.append(node)
            edges.append(indices[node])
        reached.append((label, args, tuple(edges)))
    return tuple(reached)


def infer_head(image, raw, *, entry=0, initial=None, callable_entry=False):
    """Extract a structural identity and its transported public port wiring.

    The caller certifies the finite claimed replay domain independently. This
    split eliminates observations of the request label only when their use is
    routing, and fails closed if an executable operation needs routing data.
    """
    start, inputs, graph = _target_graph(image, raw, entry, initial, callable_entry)
    paths = sorted({path for _, path in inputs} | {
        arg.path for _, args, _ in graph for arg in args if isinstance(arg, _Port)
    })
    for path in paths:
        _at(raw, path)
    if len(paths) > len(c1.PUBLIC.slots):
        raise ValueError("formal port permutation exceeds the public bound")

    head, wiring = _head_wiring(graph, inputs, tuple(paths))
    return HeadExtraction(head, wiring, raw.labels[raw.entries[0]], start)


@lru_cache(maxsize=256)
def _head_wiring(graph, inputs, paths):
    def serialize(order):
        ports = dict(zip(order, range(len(order))))
        registers = {}
        tables = {}

        def operand(value):
            if isinstance(value, Reg):
                return ("register", registers.setdefault(value.index, len(registers)))
            if isinstance(value, Lit):
                return ("symbol", -1 if value.value is None else value.value)
            if isinstance(value, _Port):
                return ("input", ports[value.path])
            if isinstance(value, tuple):
                # Number descriptors by first use, preserving whole ordered
                # cells including misses, and avoid comparing None with pairs.
                return ("table", tables.setdefault(value, len(tables)))
            return ("literal", value)

        body = tuple((label, tuple(map(operand, args)), edges) for label, args, edges in graph)
        wires = tuple(sorted((registers[reg], ports[path]) for reg, path in inputs
                             if reg in registers))
        contents = tuple((row, col, tuple(tuple((-1, -1) if pair is None else pair
                                              for pair in line) for line in cells))
                         for row, col, cells in tables)
        return body, wires, contents

    key, wiring = min((serialize(order), order) for order in permutations(paths))
    return _intern_head(key), wiring


BOOT = "$entry"
LIMITS = c2.Limits(ticks=20_000)


def dispatch_module(name, routes):
    """Compile a paid router over distinct visible request symbols."""
    routes = tuple(routes)
    if not routes or len({tag for tag, _ in routes}) != len(routes):
        raise ValueError("dispatcher needs distinct public route tests")
    code = [c2.ins(Op.READ, R[-1], R[0])]
    for index, (tag, _) in enumerate(routes):
        code.append(c2.ins(Op.EQ, R[-1], Lit(tag), len(routes) + 2 + index))
    code.append(c2.ins(Op.FAIL))
    code.extend(c2.ins(Op.JUMP, target) for _, target in routes)
    return Module(name, tuple(code))


@dataclass(frozen=True, slots=True)
class Request:
    """Public prompts, an offline acceptance test, and bounded fitting evidence.

    Solved rows are independently checked. With an answer universe, fitting
    enumerates that universe in canonical order. Explicit synthesis prompts
    and solved rows keep deployment prompts out of the learner. The default
    answer universe is the public single-symbol graphs. Supply call_accepts
    if callers may produce envelopes beyond the public acceptance domain.
    """

    prompts: tuple[c1.Incidence, ...]
    accepts: Callable[[c1.Incidence, c1.Incidence], bool]
    synthesis: tuple[c1.Incidence, ...] = ()
    answers: tuple[c1.Incidence | c1.Word, ...] = ()
    clock: int | None = None
    solved: tuple[tuple[c1.Incidence, tuple[c1.Incidence, ...]], ...] = ()
    call_accepts: Callable[[c1.Incidence, c1.Incidence], bool] | None = None
    closed_domain: bool = False

    def __post_init__(self):
        if not self.prompts or not callable(self.accepts):
            raise ValueError("a request needs a nonempty population and answer test")
        if any(_tag(raw) != self.tag for raw in (*self.prompts, *self.synthesis,
                                                 *(raw for raw, _ in self.solved))):
            raise ValueError("a request must use one public root tag")
        if self.clock is not None and (type(self.clock) is not int or self.clock < 1):
            raise ValueError("task clock must be a positive integer")

    @property
    def tag(self):
        return _tag(self.prompts[0])


def _tag(raw):
    return raw.labels[raw.entries[0]]


def _answer_graph(answer):
    from .practice import raw_key

    if isinstance(answer, c1.Incidence):
        return raw_key(answer)
    if not answer:
        raise ValueError("the answer word must be nonempty")
    return c1.Incidence(tuple(answer), tuple(
        tuple(index + 1 if slot == c1.NEXT and index + 1 < len(answer) else None
              for slot in range(len(c1.PUBLIC.slots))) for index in range(len(answer))
    ), (0,))


def _fit_rows(request):
    from .practice import raw_key

    given = defaultdict(dict)
    for raw, answers in request.solved:
        raw = raw_key(raw)
        if not answers:
            raise ValueError("solved rows require an accepted answer graph")
        for answer in map(_answer_graph, answers):
            if request.accepts(raw, answer) is not True:
                raise ValueError("solved row failed offline acceptance")
            given[raw][answer] = None
    pool = {_answer_graph(answer) for answer in request.answers}
    if not pool:
        pool = {_answer_graph((symbol,)) for symbol in c1.PUBLIC.labels}
    prompts = tuple(dict.fromkeys(map(raw_key, request.synthesis))) or tuple(given) or tuple(
        dict.fromkeys(map(raw_key, request.prompts)))

    def key(graph):
        return len(graph.labels), graph.labels, tuple(tuple(-1 if v is None else v for v in row)
                                                      for row in graph.links)
    ordered = sorted(pool, key=key)
    rows = []
    for raw in prompts:
        answers = tuple(given[raw]) if raw in given else tuple(
            answer for answer in ordered if request.accepts(raw, answer) is True)
        if not answers:
            raise ValueError("fitting prompt has no independently accepted answer")
        rows.append((raw, answers))
    return tuple(rows)


@dataclass(frozen=True, slots=True)
class CompiledRoute:
    """A checked callable entry and its exact shared implementation closure."""

    entry: CodeRef
    contracts: tuple["CallContract", ...]
    linked: LinkedImage
    description: str
    ticks: int
    paper: int

    @property
    def image(self):
        return self.linked.image

    def extraction(self, raw):
        return infer_head(self.image, raw, entry=self.linked.addresses[self.entry],
                          callable_entry=True)


def _driver(name, entry):
    return Module(name, (c2.ins(Op.CALL, R[-1], entry), c2.ins(Op.STOP, R[0])))


def _compile_route(candidate, requests, limits):
    from .practice import CallContract, checked_factors

    contracts = {}

    def visit(node):
        module = node.module
        if module.name in contracts:
            if contracts[module.name].module != module:
                raise ValueError("unresolved synthesized module identity")
            return
        law = requests[node.key]
        contracts[module.name] = CallContract(module, law.call_accepts or law.accepts)
        for child in node.dependencies:
            visit(child)

    visit(candidate)
    entry = CodeRef(candidate.module.name)
    driver = _driver(BOOT, entry)
    image = link((driver, *(contract.module for contract in contracts.values())),
                 entry=CodeRef(driver.name), local_limit=limits.bits)
    checker = checked_factors(image, contracts, public_entries=(CodeRef(driver.name),))
    return entry, tuple(contracts.values()), checker


def _route_meters(checker, request, limits, rows):
    ticks = paper = 0
    clock = min(limits.ticks, request.clock) if request.clock is not None else limits.ticks
    limited = replace(limits, ticks=clock)
    for raw in rows:
        replay, _ = checker.verify(raw, limited, collect=False)
        if request.accepts(raw, replay.submission) is not True:
            raise ValueError("root replay fails request acceptance")
        ticks = max(ticks, replay.ticks)
        paper = max(paper, replay.paper)
    return ticks, paper


def discover_routes(request, *, limits=LIMITS):
    """Discover and independently certify alternatives for a shared library."""
    from .practice import raw_key
    from .synthesis import Problem, synthesize

    single = isinstance(request, Request)
    requests = (request,) if single else tuple(request)
    if not requests:
        raise ValueError("discovery requires a nonempty request library")
    problems = tuple(Problem(index, _fit_rows(item), closed_domain=item.closed_domain)
                     for index, item in enumerate(requests))
    fitted = defaultdict(dict)
    routes = defaultdict(list)
    unseen = {}
    for problem, item in zip(problems, requests, strict=True):
        observed = {raw for raw, _ in problem.rows}
        transfer = dict.fromkeys(map(raw_key, (*item.prompts, *item.synthesis,
                                              *(raw for raw, _ in item.solved))))
        unseen[problem.key] = tuple(raw for raw in transfer if raw not in observed)

    def certify(problem, candidate):
        try:
            entry, contracts, checker = _compile_route(candidate, requests, limits)
        except ValueError:
            return None
        try:
            identities = tuple((item.module, id(item.accepts)) for item in contracts)
            identity = entry, identities, checker.linked.image.canonical_bytes
            alternatives = fitted[problem.key]
            if identity in alternatives:
                return alternatives[identity]
            ticks, paper = _route_meters(checker, requests[problem.key], limits,
                                         (raw for raw, _ in problem.rows))
            meters = checker.linked.image.bits, ticks, paper
            alternatives[identity] = meters
            try:
                extra_ticks, extra_paper = _route_meters(
                    checker, requests[problem.key], limits, unseen[problem.key])
            except ValueError:
                # Fitting still qualifies the body for checked use as a callee.
                return meters
            routes[problem.key].append(CompiledRoute(
                entry, contracts, checker.linked, candidate.description,
                max(ticks, extra_ticks), max(paper, extra_paper)))
            return meters
        except ValueError:
            return None
        finally:
            checker.clear_caches()

    synthesize(problems, certify)
    routes = tuple(tuple(routes[problem.key]) for problem in problems)
    return routes[0] if single else tuple(routes)


@dataclass(frozen=True, slots=True)
class Installation:
    linked: LinkedImage
    routes: Mapping[int, CompiledRoute]
    public_entries: tuple[CodeRef, ...]
    contracts: Mapping[str, "CallContract"]

    def extraction(self, raw):
        route = self.routes[_tag(raw)]
        relocated = infer_head(self.linked.image, raw, entry=self.linked.addresses[route.entry],
                               callable_entry=True)
        original = route.extraction(raw)
        if (relocated.head, relocated.binding(raw)) != (original.head, original.binding(raw)):
            raise ValueError("relocation changes normalized head or public bindings")
        return relocated


def _route_modules(tag, route):
    driver = _driver(f"$route-{tag}", route.entry)
    return driver, tuple(contract.module for contract in route.contracts)


def install(routes, *, local_limit, storage_limit=None, tags=None):
    """Link an entire paid routing policy with one copy of each shared body."""
    entries, modules, contracts = [], [], {}
    tags = sorted(routes if tags is None else tags)
    public_entries = []
    for tag in tags:
        if tag in routes:
            route = routes[tag]
            driver, dependencies = _route_modules(tag, route)
            public_entries.append(CodeRef(driver.name))
            modules.extend(dependencies)
            for contract in route.contracts:
                module = contract.module.name
                if contracts.setdefault(module, contract) != contract:
                    raise ValueError("incompatible invocation contracts")
        else:
            driver = Module(f"$route-{tag}", (c2.ins(Op.FAIL),))
        entries.append((tag, CodeRef(driver.name)))
        modules.append(driver)
    router = dispatch_module("$dispatch", entries)
    linked = link((router, *modules), entry=CodeRef(router.name), entries=(ref for _, ref in entries),
                  router=(router.name,), local_limit=local_limit, storage_limit=storage_limit)
    return Installation(linked, MappingProxyType(dict(routes)), tuple(public_entries),
                        MappingProxyType(contracts))


def _joint_request(group):
    from .practice import raw_key

    if len(group) == 1:
        return group[0]
    prompts, fitting, pool = {}, {}, {}
    checks, witnesses = defaultdict(list), defaultdict(dict)
    for request in group:
        fitted = request.synthesis or tuple(raw for raw, _ in request.solved) or request.prompts
        prompts.update(dict.fromkeys(map(raw_key, request.prompts)))
        fitting.update(dict.fromkeys(map(raw_key, fitted)))
        pool.update(dict.fromkeys(request.answers))
        rows = (*request.prompts, *request.synthesis, *(raw for raw, _ in request.solved))
        for raw in dict.fromkeys(map(raw_key, rows)):
            checks[raw].append(request.accepts)
        for raw, answers in request.solved:
            witnesses[raw_key(raw)].update(dict.fromkeys(map(_answer_graph, answers)))

    def accepts(raw, answer):
        return raw in checks and all(test(raw, answer) is True for test in checks[raw])

    def call_accepts(raw, answer):
        if raw in checks:
            return accepts(raw, answer)
        return all((item.call_accepts or item.accepts)(raw, answer) is True for item in group)

    solved = []
    for raw, candidates in witnesses.items():
        if kept := tuple(answer for answer in candidates if accepts(raw, answer)):
            solved.append((raw, kept))
    return Request(tuple(prompts), accepts, tuple(fitting), tuple(pool), solved=tuple(solved),
                   call_accepts=call_accepts, closed_domain=all(item.closed_domain for item in group))


def build_catalogue(requests, schedules=None, *, parameters=None, population=None,
                    limits=LIMITS, probe_fuel=None, partitions=None):
    """Freeze checked schedules over an explicit partition of the paid dispatcher.

    By default each visible tag has an independent block. Supply complete
    route maps in schedules for a joint block, or partitions for multiple
    blocks with coordinated alternatives.
    """
    from fractions import Fraction

    from .practice import capture, checked_factors, freeze, raw_key
    from .solver import Block, Catalogue, Parameters, Population, Question, Schedule, Stratum

    requests = tuple(requests)
    if not requests:
        raise ValueError("building a catalogue requires a nonempty request population")
    parameters = Parameters() if parameters is None else parameters
    checks = defaultdict(list)
    grouped = defaultdict(list)
    questions = []
    clocks = {}
    for request in requests:
        grouped[request.tag].append(request)
        own = tuple(dict.fromkeys(map(raw_key, request.prompts)))
        questions.append(Question(1, (Stratum(1, tuple((raw, Fraction(1, len(own)))
                                                    for raw in own)),)))
        for raw in own:
            checks[raw].append(request.accepts)
            limit = request.clock if request.clock is not None else limits.ticks
            clocks[raw] = min(clocks.get(raw, limits.ticks), limit)

    if schedules is not None and partitions is not None:
        raise ValueError("supply either complete schedules or partitioned schedules")
    tags = {_tag(raw) for raw in checks}
    if partitions is None:
        if schedules is not None:
            partitions = {"public-dispatch": tuple(schedules)}
        else:
            joint = tuple(map(_joint_request, grouped.values()))
            discovered = discover_routes(joint, limits=limits)
            partitions = {request.tag: tuple({request.tag: route} for route in alternatives)
                          for request, alternatives in zip(joint, discovered, strict=True)}
    partitions = {block: tuple(choices) for block, choices in partitions.items()}
    if any(not choices for choices in partitions.values()):
        raise ValueError(f"no certified route for blocks {[key for key, choices in partitions.items() if not choices]}")
    default = {}
    for choices in partitions.values():
        first = choices[0].keys()
        if default.keys() & first or any(choice.keys() != first for choice in choices):
            raise ValueError("each schedule must cover its own fixed, disjoint dispatch block")
        default.update(choices[0])
    if default.keys() != tags:
        raise ValueError("dispatch blocks must cover every request tag")

    def accepts(raw, answer):
        return all(test(raw, answer) is True for test in checks[raw])

    local_limit = min(parameters.ell, limits.bits)
    records, blocks, plans = [], [], {}
    for block, choices in partitions.items():
        options = []
        obligations = frozenset(raw for raw in checks if _tag(raw) in choices[0])
        for index, routes in enumerate(choices):
            factors = None
            try:
                installation = install(routes, local_limit=local_limit, tags=tags)
                image = installation.linked
                factors = checked_factors(image, installation.contracts,
                                          public_entries=installation.public_entries)
                machine = factors.machine(limits)
                rows = []
                for raw in checks:
                    if raw not in obligations:
                        continue
                    extraction = installation.extraction(raw)
                    rows.append(capture(machine, raw, head=extraction.head,
                                        binding=extraction.binding(raw), accepts=accepts,
                                        sites=image.sites, factors=factors, clock=clocks[raw],
                                        keep_trace=False))
            except ValueError:
                continue
            finally:
                if factors is not None:
                    factors.clear_caches()
            key = block, index
            plans[key] = routes
            roots = tuple(CodeRef(_route_modules(tag, route)[0].name) for tag, route in routes.items())
            shared = image.modules[image.entry.module]
            modules = {shared}
            for tag, route in routes.items():
                driver, dependencies = _route_modules(tag, route)
                modules.update((driver, *dependencies))
            options.append(Schedule(key, tuple(range(len(records), len(records) + len(rows))),
                                    module_atoms(modules), tuple(image.footprint_atoms(ref) for ref in roots)))
            records.extend(rows)
        blocks.append(Block(block, tuple(options), obligations))

    def verify_link(selected):
        routes = {tag: route for schedule in selected for tag, route in plans[schedule.key].items()}
        return install(routes, local_limit=local_limit, storage_limit=parameters.storage_limit).linked

    frozen = freeze(records, probe_fuel=probe_fuel)
    population = Population(tuple(questions)) if population is None else population
    return Catalogue(frozen, tuple(blocks), parameters, population, verify_link)
