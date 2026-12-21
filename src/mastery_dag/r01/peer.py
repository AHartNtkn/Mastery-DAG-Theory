"""R2a literal peer rewriting and R3 bounded endpoint evaluation."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

from .graph_id import graph_key
from .model import Atom, Term, Tree, eq, instantiate, subterms
from .primitive import Action, Handle, Wire, require
from .replay import Certificate, start, verify
from .skills import expansion, kind, match_literal, object_key, receipts, trials, writable
from .sleep import Prices


PEER_PRICES = Prices(execution=16, retrieval=16, parameter=1, guard=1, success=1)
Ticks = int | Fraction


@dataclass(frozen=True, slots=True)
class Use:
    key: tuple
    port: Wire
    reverse: bool
    source: Term


@dataclass(frozen=True, slots=True)
class Move:
    key: tuple
    path: tuple[int, ...]
    focus: tuple
    imports: tuple[Wire, ...]
    terms: tuple
    actions: tuple[Action, ...]
    raw_ticks: Ticks


@dataclass(frozen=True, slots=True)
class Scan:
    events: tuple
    retrievals: tuple

    @property
    def cost(self):
        return sum(count for _, count in self.events) + sum(price for _, price in self.retrievals)


@dataclass(frozen=True, slots=True)
class Node:
    equation: Atom
    prefix_cost: Ticks
    scan: Scan | None
    children: tuple
    endpoint_cost: Ticks | None


@dataclass(frozen=True, slots=True)
class PeerResult:
    cost: Ticks | None
    certificate: object
    tree: Node | None
    route: tuple
    prefix_counts: tuple
    scan_events: tuple
    retrieval_ticks: Ticks
    raw_ticks: Ticks
    stop: str


def act(kernel, op, *args):
    kernel.apply(Action(op, args))
    return Wire(len(kernel.vertices) - 1)


def literal_symbol(declaration, representation):
    sort = representation.types[declaration.result]
    children = tuple(representation.types[t] for t in declaration.children)
    expected = tuple(Term("child", i, t.value) for i, t in enumerate(children))
    body = declaration.body
    if (sort.hole is None and not any(t.hole is not None for t in children)
            and body.kind == "fun" and body.args == expected and body.sort == sort.value):
        return body.symbol
    return None


def decode(kernel, handle, observations):
    """Read and cite every immediate constructor, then its children in order."""
    read = act(kernel, "read", handle)
    observed = kernel.literal(read)
    children = ()
    if observed.kind == "node":
        declaration = kernel.representation.constructors[observed.label]
        require(literal_symbol(declaration, kernel.representation) is not None,
                "peer field needs literal constructor meanings")
        children = declaration.children
    edges = tuple(act(kernel, "follow", read, i) for i in range(len(children)))
    observations.extend((read, *edges))
    current = act(kernel, "define", read, edges, None)
    trees = []
    for i, edge in enumerate(edges):
        child, tree = decode(kernel, kernel.literal(edge).child, observations)
        current = act(kernel, "subst", current, (1, i), child)
        trees.append(tree)
    return current, Tree(observed.kind, observed.label, tuple(trees))


def literal_constructors(representation):
    result = defaultdict(list)
    for label, declaration in sorted(representation.constructors.items()):
        symbol = literal_symbol(declaration, representation)
        if symbol is not None:
            result[declaration.result, symbol].append((label, declaration.children))
    return result


def spell(term, type_, constructors, representation):
    if term.kind == "name" and type_ == term.sort:
        yield Tree("name", term.symbol)
    elif term.kind == "fun" and representation.types[type_].value == term.sort:
        for label, child_types in constructors[type_, term.symbol]:
            if len(term.args) == len(child_types):
                for children in product(*(spell(t, c, constructors, representation)
                                          for t, c in zip(term.args, child_types))):
                    yield Tree("node", label, children)


def form_spelling(kernel, tree, term):
    if tree.kind == "name":
        return kernel.literal(act(kernel, "emit", term))
    children = tuple(form_spelling(kernel, t, u) for t, u in zip(tree.children, term.args))
    return kernel.literal(act(kernel, "form", tree.label, children))


def accepts(tree, fmt, root=True):
    return fmt.permits(tree, root) and all(accepts(t, fmt, False) for t in tree.children)


def positions(term, path):
    yield path, term
    for index, child in enumerate(term.args):
        yield from positions(child, path + (index,))


def literal_match(pattern, actual, binding):
    if isinstance(pattern, Term):
        if not isinstance(actual, Term) or pattern.sort != actual.sort:
            return False
        if pattern.kind == "var":
            return binding.setdefault(pattern.symbol, actual) == actual
        if (pattern.kind, pattern.symbol) != (actual.kind, actual.symbol):
            return False
        return literal_match(pattern.args, actual.args, binding)
    if isinstance(pattern, Atom):
        return (isinstance(actual, Atom) and pattern.predicate == actual.predicate
                and literal_match(pattern.args, actual.args, binding))
    return len(pattern) == len(actual) and all(literal_match(p, t, binding)
                                              for p, t in zip(pattern, actual))


def term_options(kernel, available, sort, support):
    """Enumerate the finite literal language of a residual sort and support.

    A productive cycle in the grammar gives infinitely many distinct trees.
    Such inputs are outside the peer class because depth cannot bound one step.
    """
    domain = writable(kernel, available)
    atoms = defaultdict(list)
    schemes = defaultdict(list)
    for value in available:
        if isinstance(value, Handle):
            type_ = kernel.representation.types[value.type]
            if type_.hole is None:
                atoms[type_.value].append(kernel.ptr(value))
            else:
                schemes[type_.value].append(("ptr", value.id, (type_.hole,),
                                             frozenset({("ptr", value.id, type_.value)})))
        else:
            atoms[value.sort].append(value)
    for symbol, (args, result) in sorted(kernel.theory.functions.items()):
        schemes[result].append(("fun", symbol, args, frozenset()))
    memo = {}
    pending = set()

    def enumerate_state(result, wanted):
        state = result, wanted
        if state in memo:
            return memo[state]
        require(state not in pending, "peer residual has infinitely many writable terms")
        pending.add(state)
        found = [a for a in atoms[result] if a.support == wanted]
        for kind_, symbol, args, own in schemes[result]:
            for supports in product(*(sorted(domain[a], key=lambda r: sorted(r)) for a in args)):
                if own.union(*supports) == wanted:
                    terms = tuple(enumerate_state(a, r) for a, r in zip(args, supports))
                    found.extend(Term(kind_, symbol, result, children) for children in product(*terms))
        pending.remove(state)
        memo[state] = tuple(sorted(set(found)))
        return memo[state]

    supports = sorted(domain[sort], key=lambda r: sorted(r)) if support is None else (support,)
    return tuple(term for wanted in supports if wanted in domain[sort]
                 for term in enumerate_state(sort, wanted))


def directed(exports, key):
    """Use a printed reverse port when present, otherwise require symmetry."""
    orientations = {atom for _, atom in exports}
    for port, atom in exports:
        left, right = atom.args
        yield Use(key(port, False), port, False, left)
        if eq(right, left) not in orientations:
            yield Use(key(port, True), port, True, right)


def graph_directions(skill, theory):
    exports = tuple((Wire(i, j), obj) for i, (_, outputs) in enumerate(skill.steps)
                    for j, obj in enumerate(outputs) if isinstance(obj, Atom) and obj.predicate == "=")
    require(all(t.kind not in ("name", "ptr") or t.symbol < 0
                for _, atom in exports for term in atom.args for t in subterms(term)),
            "peer equality export has local resources")
    keys = {wire: graph_key(skill, theory, mark=wire) for wire, _ in exports}
    return tuple(directed(exports, lambda w, r: ("graph", keys[w], r)))


def law_directions(index, law):
    if law.witnesses:
        return ()
    exports = tuple((Wire(-1, j), obj) for j, obj in enumerate(law.head) if obj.predicate == "=")
    key = law.canonical()[0]
    return tuple(directed(exports, lambda w, r: ("law", index, key, w.output, r)))


def focus_subsets(kernel, buckets):
    available = defaultdict(list)
    for value in sorted(kernel.producer, key=object_key):
        available[kind(value)].append(value)
    for bucket in sorted(buckets):
        groups = tuple(sorted(Counter(bucket).items()))
        for subsets in product(*(combinations(available[k], size) for k, size in groups)):
            yield tuple(v for group in subsets for v in group), buckets[bucket]


def raw_imports(premises, prefix, record, chosen=(), binding=None):
    if binding is None:
        binding = {}
    if not premises:
        yield chosen, binding
        return
    atom = premises[0]
    pattern = instantiate(atom, binding)
    key = ((Atom, atom.predicate) if any(t.kind == "var" for a in pattern.args for t in subterms(a))
           else pattern)
    record("receipt_lookup")
    for wire, value in prefix.get(key, ()):
        record("receipt_trial")
        bound = binding.copy()
        if literal_match(pattern, value, bound):
            yield from raw_imports(premises[1:], prefix, record, chosen + (wire,), bound)


class PeerSearch:
    """Enumerate all uses at all positions without dependence on fuel or cap."""

    def __init__(self, presentation, request, raw, library=(), *, depth, cap=None,
                 prices=PEER_PRICES):
        if type(depth) is not int or depth < 0:
            raise ValueError("peer depth must be a nonnegative integer")
        if cap is not None and (type(cap) not in (int, Fraction) or cap < 0):
            raise ValueError("peer tick cap must be a nonnegative rational")
        self.presentation = presentation
        self.request = request
        self.raw = raw
        self.depth = depth
        self.cap = cap
        self.prices = prices
        self.buckets = defaultdict(list)
        for skill in library:
            self.buckets[skill.bucket].append((skill, graph_directions(skill, presentation.theory)))
        self.laws = tuple((i, law, uses) for i, law in enumerate(presentation.theory.laws)
                          if (uses := law_directions(i, law)))

    def successors(self, kernel, current):
        equation = kernel.literal(current)
        require(equation.predicate == "=", "peer rewriting requires equality")
        prefix = receipts(kernel)
        locations = tuple(item for i, term in enumerate(equation.args) for item in positions(term, (i,)))
        events = Counter(position=len(locations))

        def record(category):
            events[category] += 1

        retrievals, children = [], []
        residuals = {}
        prices = self.prices

        def options(resources, sort, support):
            key = resources, sort, support
            if key not in residuals:
                residuals[key] = term_options(kernel, resources, sort, support)
            return residuals[key]

        def emit(private, use, path, proof, focus, imports, binding, raw_actions):
            if use.reverse:
                proof = act(private, "sym", proof)
            output = act(private, "subst", current, path, proof)
            first = len(kernel.vertices)
            raw_ticks = prices.execution * (raw_actions + int(use.reverse) + 1)
            move = Move(use.key, path, focus, imports, binding,
                        tuple(vertex.action for vertex in private.vertices[first:]), raw_ticks)
            children.append((move, private, output))
            record("successor")

        for focus, bucket in focus_subsets(kernel, self.buckets):
            record("focus")
            price = prices.retrieval + sum(prices.parameter * s.p + prices.guard * s.g
                                            for s, _ in bucket)
            for skill, uses in bucket:
                matches = tuple(trials(skill, kernel, focus, prefix, record=record))
                if matches:
                    price += prices.success
                for trial in matches:
                    mapping = trial.mapping()
                    expansions = {}
                    for path, term in locations:
                        for use in uses:
                            if use.source.sort != term.sort:
                                continue
                            record("source_test")
                            binding = trial.slots.copy()
                            if not match_literal(use.source, term, mapping, skill, binding):
                                continue
                            unbound = tuple(i for i in range(len(skill.slots)) if i not in binding)
                            choices = (options(focus, skill.slots[i][0],
                                               mapping.support(skill.slots[i][1])) for i in unbound)
                            for values in product(*choices):
                                if unbound:
                                    record("residual")
                                terms = binding | dict(zip(unbound, values))
                                binding_key = tuple(sorted(terms.items()))
                                if binding_key not in expansions:
                                    expanded, replayed = expansion(skill, kernel, trial, terms)
                                    expanded.clear_probe_cache()
                                    expansions[binding_key] = expanded, replayed.wires
                                expanded, wires = expansions[binding_key]
                                emit(expanded.fork(), use, path, wires[use.port], focus,
                                     trial.imports, binding_key, 0)
            retrievals.append((focus, price))

        available = tuple(sorted(kernel.producer, key=object_key))
        for index, law, uses in self.laws:
            for imports, assigned in raw_imports(law.premises, prefix, record):
                instances = {}
                for path, term in locations:
                    for use in uses:
                        if use.source.sort != term.sort:
                            continue
                        record("source_test")
                        binding = assigned.copy()
                        if not literal_match(use.source, term, binding):
                            continue
                        unbound = tuple(v for v in law.universals if v.symbol not in binding)
                        for values in product(*(options(available, v.sort, None) for v in unbound)):
                            if unbound:
                                record("residual")
                            terms = binding | {v.symbol: t for v, t in zip(unbound, values)}
                            args = tuple(terms[v.symbol] for v in law.universals)
                            if args not in instances:
                                instance = kernel.fork()
                                act(instance, "law", index, args, imports)
                                instances[args] = instance
                            emit(instances[args].fork(), use, path, Wire(len(kernel.vertices), use.port.output),
                                 (), imports, args, 1)
        return Scan(tuple(sorted(events.items())), tuple(retrievals)), children

    def explore(self, kernel, current, endpoint=None):
        """Build a tree from any checked equality; endpoint may price an R0 task."""
        counts, events = Counter(), Counter()
        retrieval_ticks = 0
        raw_ticks = self.prices.execution * len(kernel.vertices)
        best_cost, best_certificate, best_route = None, None, ()
        reached_endpoint = False

        def visit(prefix, wire, depth, price, route):
            nonlocal retrieval_ticks, raw_ticks, best_cost, best_certificate, best_route, reached_endpoint
            counts[depth] += 1
            equality = prefix.literal(wire)
            endpoint_cost = None
            if endpoint is not None and (candidate := endpoint(equality)) is not None:
                reached_endpoint = True
                cost, certify = candidate
                endpoint_cost = price + cost
                if ((self.cap is None or endpoint_cost <= self.cap)
                        and (best_cost is None or endpoint_cost < best_cost)):
                    best_certificate = certify(prefix, wire)
                    best_cost, best_route = endpoint_cost, route
            if depth == self.depth:
                return Node(equality, price, None, (), endpoint_cost)
            scan, edges = self.successors(prefix, wire)
            events.update(dict(scan.events))
            retrieval_ticks += sum(cost for _, cost in scan.retrievals)
            scan_cost = scan.cost
            children = []
            for move, child, proof in edges:
                raw_ticks += move.raw_ticks
                child_price = price + scan_cost + move.raw_ticks
                children.append((move, visit(child, proof, depth + 1, child_price, route + (move,))))
            return Node(equality, price, scan, tuple(children), endpoint_cost)

        tree = visit(kernel, current, 0, raw_ticks, ())
        stop = "tick_cap" if reached_endpoint else "depth_exhausted"
        if best_certificate is not None:
            stop = "solved"
        return PeerResult(best_cost, best_certificate, tree, best_route,
                          tuple(counts[i] for i in range(self.depth + 1)), tuple(sorted(events.items())),
                          retrieval_ticks, raw_ticks, stop)

    def run(self):
        request = self.request
        require(len(request.inputs) == 2 and len(request.outputs) == len(request.goals) == 1,
                "peer task needs two inputs, one output and one goal")
        require(not request.requirements and not request.goal_witnesses
                and not any(fmt.consequences for _, fmt in request.inputs + request.outputs),
                "peer task requires R0 structural formats and an unquantified goal")
        kernel = start(self.presentation, request, self.raw)
        observations = []
        initial = tuple(decode(kernel, h, observations) for h in kernel.roots)
        if not all(accepts(t, f) for (_, t), (_, f) in zip(initial, request.inputs)):
            return PeerResult(None, None, None, (), (), (), 0,
                              self.prices.execution * len(kernel.vertices), "recognition_miss")
        ((left_input, _), (right_input, _)) = initial
        [(output_symbol, output_format)] = request.outputs
        [goal] = request.goals
        inputs = {symbol: kernel.ptr(h) for (symbol, _), h in zip(request.inputs, kernel.roots)}
        left, right = instantiate(goal, inputs).args
        require(goal.predicate == "=" and right.kind == "var" and right.symbol == output_symbol
                and left.kind == "fun" and left.args == tuple(inputs.values()), "peer task goal shape")
        current = act(kernel, "cong", left, ((0, left_input), (1, right_input)))
        constructors = literal_constructors(self.presentation.representation)
        endpoint_cache = {}

        def endpoint(equality):
            subject, term = equality.args
            if subject != left:
                return None
            if term not in endpoint_cache:
                endpoint_cache[term] = next((t for t in spell(term, output_format.type, constructors,
                                                            self.presentation.representation)
                                             if accepts(t, output_format)), None)
            tree = endpoint_cache[term]
            if tree is None:
                return None
            endpoint_actions = 5 * term.size

            def certify(prefix, wire):
                finished = prefix.fork()
                evidence = observations.copy()
                answer = form_spelling(finished, tree, term)
                decoded, checked = decode(finished, answer, evidence)
                require(checked == tree, "peer output spelling changed")
                reversed_decode = act(finished, "sym", decoded)
                conclusion = act(finished, "trans", wire, reversed_decode)
                require(len(finished.vertices) - len(prefix.vertices) == endpoint_actions,
                        "incorrect peer endpoint price")
                certificate = Certificate(tuple(enumerate(finished.vertices)), finished.sources,
                                          (answer,), (conclusion,), tuple(evidence))
                verify(self.presentation, request, self.raw, certificate)
                return certificate

            return self.prices.execution * endpoint_actions, certify

        return self.explore(kernel, current, endpoint)


def same_prefix(first, second, depth):
    """Compare ordered branch labels, literal equations, and shared scan ledgers."""
    if (first.equation != second.equation or first.prefix_cost != second.prefix_cost
            or first.endpoint_cost != second.endpoint_cost):
        return False
    if depth == 0:
        return True
    return (first.scan == second.scan and len(first.children) == len(second.children)
            and all(a == b and same_prefix(x, y, depth - 1)
                    for (a, x), (b, y) in zip(first.children, second.children)))
