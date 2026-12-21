"""R1b Wake. All chart, join and library effects go through the literal kernel."""

from collections import Counter, deque
from dataclasses import dataclass, field
from itertools import product
from time import monotonic

from .chart import answer
from .egraph import Graph
from .model import Term, Tree, instantiate, replace, resources, subterms, var
from .primitive import Action, Edge, Handle, Read, Wire
from .replay import slice_run, start, verify


CAP = 2**20


class StopWake(Exception):
    pass


@dataclass(slots=True)
class Ledger:
    cap: int
    ticks: int = 0
    log: list = field(default_factory=list)

    def debit(self, event, ticks, data=None):
        if self.ticks + ticks > self.cap:
            raise StopWake("exhausted")
        self.ticks += ticks
        self.log.append((self.ticks, event, ticks, data))


@dataclass(slots=True)
class Run:
    stop: str
    ledger: Ledger
    raw: Counter
    expanded: Counter
    work: dict
    attempts: tuple
    calls: tuple
    checked_calls: tuple
    certificate: object
    kernel: object
    seconds: float
    verification_seconds: float
    answers: tuple
    depths: Counter


class Wake:
    def __init__(self, presentation, request, raw, library=(), cap=CAP, seconds=None):
        self.started = monotonic()
        self.deadline = self.started + seconds if seconds is not None else None
        self.presentation = presentation
        self.request = request
        if (request.requirements or request.goal_witnesses
                or any(fmt.consequences for _, fmt in request.inputs + request.outputs)):
            raise ValueError("Revision 4 requires structural formats and unquantified goals")
        self.raw_prompt = raw
        self.library = library
        self.ledger = Ledger(cap)
        self.kernel = start(presentation, request, raw)
        self.graph = Graph(self.act)
        self.raw = Counter()
        self.expanded = Counter()
        self.reads, self.edges, self.definitions = {}, {}, {}
        self.formations = {}
        self.formed_trees = {}
        self.obtained = {h.id: h for h in self.kernel.roots}
        self.names = list(self.kernel.names)
        self.inputs = {v.symbol: n for v, n in zip(request.names, self.names)}
        self.inputs.update((symbol, self.kernel.ptr(h))
                           for (symbol, _), h in zip(request.inputs, self.kernel.roots))
        self.fired = set()
        self.keyed_fired = set()
        self.fired_version = -1
        self.laws = []
        self.r_terms = set()
        self.format_sinks = []
        self.foci = {}
        self.attempts = []
        self.calls = []
        self.executed = set()

    def checkpoint(self):
        if self.deadline is not None and monotonic() >= self.deadline:
            raise StopWake("wall limit")

    def initialize(self):
        g, p = self.graph, self.presentation
        for obj in self.kernel.sources:
            if isinstance(obj, Term):
                g.intern(obj)
            elif isinstance(obj, Handle):
                g.intern(self.kernel.ptr(obj))
        for i, obj in enumerate(self.kernel.sources):
            if not isinstance(obj, (Term, Handle)):
                g.insert(obj, Wire(-1, i))

        def closed(terms):
            return {t for term in terms for t in subterms(term)
                    if all(u.kind == "fun" for u in subterms(t))}

        self.r_terms = closed(c.body for c in p.representation.constructors.values())
        terms = self.r_terms | closed(
            t for law in p.theory.laws for atom in law.premises + law.head for t in atom.args)
        terms |= closed(t for req in p.requests for atom in req.givens + req.goals for t in atom.args)
        for t in sorted(terms):
            g.intern(t)
        # Preserve goal syntax with no dependence on answer positions.
        for atom in self.request.goals:
            for term in atom.args:
                for t in subterms(replace(term, self.inputs)):
                    if all(u.kind != "var" for u in subterms(t)):
                        g.intern(t)
        for index, law in enumerate(p.theory.laws):
            key, order, premise_keys, _ = law.canonical()
            premises = tuple(a for _, a in sorted(zip(premise_keys, law.premises)))
            directions = ()
            if not law.premises and not law.witnesses and law.head[0].predicate == "=":
                sides = law.head[0].args
                canonical = {s: var(i, next(v.sort for v in law.universals if v.symbol == s))
                             for i, s in enumerate(order)}
                directions = tuple(sorted(range(2), key=lambda i: replace(sides[i], canonical)))
            self.laws.append((key, index, order, premises, directions))
        self.laws.sort()
        self.law_orders = {i: (order, directions) for _, i, order, _, directions in self.laws}
        g.rebuild()

    def index_vertex(self, index, vertex):
        g = self.graph
        action = vertex.action
        if action.op == "form":
            label, children = action.args
            if all(h in self.formed_trees for h in children):
                tree = Tree("node", label, tuple(self.formed_trees[h] for h in children))
                self.formed_trees[vertex.outputs[0]] = tree
                self.formations.setdefault(tree, vertex.outputs[0])
        elif action.op == "emit":
            tree = Tree("name", action.args[0].symbol)
            self.formed_trees[vertex.outputs[0]] = tree
            self.formations.setdefault(tree, vertex.outputs[0])
        for i, obj in enumerate(vertex.outputs):
            wire = Wire(index, i)
            if isinstance(obj, Read):
                if obj.handle not in self.reads:
                    support = [("ptr", obj.handle.id,
                                self.presentation.representation.types[obj.handle.type].value)]
                    if obj.kind == "name":
                        support.append(("name", obj.label, obj.handle.type))
                    g.stamp(support)
                self.reads.setdefault(obj.handle, wire)
            elif isinstance(obj, Edge):
                key = obj.parent, obj.index
                if key not in self.edges:
                    g.stamp(tuple(("ptr", h.id, self.presentation.representation.types[h.type].value)
                                  for h in (obj.parent, obj.child)))
                self.edges.setdefault(key, wire)
            elif isinstance(obj, Handle):
                if obj.id not in self.obtained:
                    g.stamp((("ptr", obj.id, self.presentation.representation.types[obj.type].value),))
                self.obtained[obj.id] = obj
            elif isinstance(obj, Term):
                self.names.append(obj)
                g.intern(obj)
            else:
                g.insert(obj, wire)
                if action.op == "define":
                    self.definitions.setdefault(obj.args[0], wire)

    def act(self, action):
        self.checkpoint()
        self.ledger.debit("raw", 16, action)
        self.raw[action.op] += 1
        vertex = self.kernel.apply(action)
        index = len(self.kernel.vertices) - 1
        self.index_vertex(index, vertex)
        return Wire(index)

    def _read(self, h, interleave):
        if h not in self.reads and interleave:
            self.offer(False)
        if h not in self.reads:
            self.act(Action("read", (h,)))
            self.graph.rebuild()
        w = self.reads[h]
        return w, self.kernel.literal(w)

    def _follow(self, h, read, index, interleave):
        key = h, index
        if key not in self.edges and interleave:
            self.offer(False)
        if key not in self.edges:
            self.act(Action("follow", (read, index)))
            self.graph.rebuild()
        w = self.edges[key]
        return w, self.kernel.literal(w).child

    def inspect_format(self, root, fmt, interleave):
        if not fmt.forbidden:
            return
        queue = deque([root])
        observed = []

        def inspect(h, path):
            for position, i in enumerate(path):
                if h not in self.reads:
                    return None, None, None
                rd = self.kernel.literal(self.reads[h])
                if (rd.kind == "name" or
                        i >= len(self.presentation.representation.constructors[rd.label].children)):
                    return None, None, False
                if (h, i) not in self.edges:
                    return None, None, True if position + 1 == len(path) else None
                h = self.kernel.literal(self.edges[h, i]).child
            if h not in self.reads:
                return None, None, True
            rd = self.kernel.literal(self.reads[h])
            return rd.kind, rd.label, True

        def check_ready():
            for h in observed:
                if any(test.evaluate(lambda path: inspect(h, path), h == root) is True
                       for test in fmt.forbidden):
                    if interleave:
                        raise StopWake("structural rejection")
                    raise AssertionError("chart selected a prohibited output")

        while queue:
            h = queue.popleft()
            w, rd = self._read(h, interleave)
            self.format_sinks.append(w)
            observed.append(h)
            check_ready()
            if rd.kind == "node":
                ctor = self.presentation.representation.constructors[rd.label]
                for i in range(len(ctor.children)):
                    edge, child = self._follow(h, w, i, interleave)
                    self.format_sinks.append(edge)
                    queue.append(child)
                    check_ready()

    def demand(self, literal, interleave):
        if literal in self.demanded:
            return
        self.demanded.add(literal)
        h = self.obtained[literal.symbol]
        arg = literal.args[0] if literal.args else None
        if literal not in self.definitions:
            w, rd = self._read(h, interleave)
            edges = ()
            if rd.kind == "node":
                ctor = self.presentation.representation.constructors[rd.label]
                edges = tuple(self._follow(h, w, i, interleave)[0] for i in range(len(ctor.children)))
            if literal not in self.definitions and interleave:
                self.offer(False)
            if literal not in self.definitions:
                self.act(Action("define", (w, edges, arg)))
                self.graph.rebuild()
        _, body = self.kernel.literal(self.definitions[literal]).args
        for t in subterms(body):
            if t.kind == "ptr":
                self.demand(t, interleave)

    def offer(self, after_inputs):
        if not self.library:
            return False
        from .skills import offer
        return offer(self, after_inputs)

    def _trigger_key(self, index, direction, columns):
        return index, direction, tuple(self.graph.root(c) for c in columns)

    def fire_key(self, index, direction, columns):
        key = self._trigger_key(index, direction, columns)
        self.fired.add(key)
        self.keyed_fired.add(key)

    def refresh_fired(self):
        version = self.graph.work["rekeys"]
        if version != self.fired_version:
            self.keyed_fired = {self._trigger_key(*key) for key in self.fired}
            self.fired_version = version

    def pool(self, premises, env):
        g = self.graph
        result = {g.class_of(n) for n in self.names}
        result.update(g.class_of(t) for t in self.r_terms)
        for atom in premises:
            for t in atom.args:
                c = g.lookup(t, env)
                if c is not None and any(g.terms[i].args for i in g.members[c]):
                    result.add(c)
        return sorted(result)

    def rows(self):
        g = self.graph
        self.refresh_fired()
        batches = [set(), set(), set()]
        for law_key, index, order, premises, directions in self.laws:
            self.checkpoint()
            law = self.presentation.theory.laws[index]
            for rank, direction in enumerate(directions or (None,)):
                matched, proposed = law.head[0].args if directions else (None, None)
                if direction == 1:
                    matched, proposed = proposed, matched
                if directions:
                    left_count = Counter(t.symbol for t in subterms(matched) if t.kind == "var")
                    right_count = Counter(t.symbol for t in subterms(proposed) if t.kind == "var")
                    grows = any(right_count[k] > count for k, count in left_count.items())
                    rows = (env for env, _ in g.match(matched, {}))
                else:
                    grows = False
                    rows = g.join(premises, {})
                for partial in rows:
                    g.work["partial_triggers"] += 1
                    if not g.work["partial_triggers"] % 256:
                        self.checkpoint()
                    variables = [v for v in law.universals if v.symbol not in partial]
                    pool = self.pool(premises, partial) if variables else ()
                    for binding in product(*(tuple(c for c in pool if g.terms[c].sort == v.sort)
                                             for v in variables)):
                        env = {**partial, **{v.symbol: c for v, c in zip(variables, binding)}}
                        columns = tuple(env[v] for v in order)
                        if (index, direction, columns) in self.keyed_fired:
                            continue
                        if not law.witnesses and all(g.present(a, env) for a in law.head):
                            continue
                        if directions:
                            if grows and g.lookup(proposed, env) is None:
                                continue
                            missing = g.missing(proposed, env, 1)
                            if missing > 1:
                                continue
                            priority = 2 if missing else 0
                        else:
                            priority = 1 if law.witnesses else 0
                        batches[priority].add((law_key, rank, columns, index, direction))
        for batch in batches:
            if batch:
                return sorted(batch)
        return ()

    def fire(self, row):
        _, _, columns, index, direction = row
        self.ledger.debit("proposal", 1, (index, direction, columns))
        self.refresh_fired()
        g = self.graph
        law = self.presentation.theory.laws[index]
        key = self._trigger_key(index, direction, columns)
        order, _ = self.law_orders[index]
        env = dict(zip(order, key[2]))
        if key in self.keyed_fired or (not law.witnesses and all(g.present(a, env) for a in law.head)):
            return
        self.fire_key(index, direction, key[2])
        literals = {k: g.representative(c) for k, c in env.items()}
        premises = tuple(instantiate(a, literals) for a in law.premises)
        for atom in premises:
            for t in atom.args:
                g.intern(t)
        g.rebuild()
        wires = tuple(g.cite(a) for a in premises)
        terms = tuple(literals[v.symbol] for v in law.universals)
        if law.witnesses:
            deps = list(wires)
            for t in terms:
                for kind, id_, sort in resources(t):
                    obj = self.obtained[id_] if kind == "ptr" else Term("name", id_, sort)
                    deps.append(self.kernel.producer[obj])
            if max((self.kernel.depth(w) for w in deps), default=0) >= 2:
                self.graph.work["depth_skips"] += 1
                return
        self.act(Action("law", (index, terms, wires)))
        g.rebuild()

    def find_answer(self):
        env = {k: self.graph.class_of(t) for k, t in self.inputs.items() if t in self.graph.ids}
        return answer(self.graph, self.presentation.representation, self.request,
                      self.names, env, self.ledger.debit, self.checkpoint)

    def finish(self, recipes):
        def form(tree):
            if tree not in self.formations:
                if tree.kind == "name":
                    name = next(t for t in self.names if t.symbol == tree.label)
                    action = Action("emit", (name,))
                else:
                    action = Action("form", (tree.label, tuple(form(c) for c in tree.children)))
                wire = self.act(action)
                self.formations[tree] = self.kernel.literal(wire)
            return self.formations[tree]

        roots = tuple(form(r.tree) for r in recipes)
        env = {**self.inputs, **{k: self.kernel.ptr(h)
                                for (k, _), h in zip(self.request.outputs, roots)}}
        for (_, fmt), h in zip(self.request.outputs, roots):
            self.demand(self.kernel.ptr(h), False)
            self.inspect_format(h, fmt, False)
        goals = tuple(instantiate(a, env) for a in self.request.goals)
        for atom in goals:
            for t in atom.args:
                self.graph.intern(t)
        self.graph.rebuild()
        receipts = tuple(self.graph.cite(a) for a in goals)
        return slice_run(self.kernel, roots, receipts, self.format_sinks)

    def run(self):
        certificate, trees, checked, verify_seconds = None, (), (), 0.0
        try:
            self.initialize()
            self.demanded = set()
            for (_, fmt), h in zip(self.request.inputs, self.kernel.roots):
                self.inspect_format(h, fmt, True)
            for h in self.kernel.roots:
                self.demand(self.kernel.ptr(h), True)
            while True:
                self.checkpoint()
                recipes = self.find_answer()
                if recipes is None:
                    changed = self.offer(True)
                    if changed:
                        recipes = self.find_answer()
                if recipes is not None:
                    certificate = self.finish(recipes)
                    verify_start = monotonic()
                    verify(self.presentation, self.request, self.raw_prompt, certificate)
                    verify_seconds = monotonic() - verify_start
                    ids = {i for i, _ in certificate.vertices}
                    checked = tuple((skill, tuple(i for i in indices if i in ids))
                                    for skill, indices in self.calls if ids.intersection(indices))
                    trees = tuple(recipe.tree for recipe in recipes)
                    stop = "checked"
                    break
                rows = self.rows()
                if not rows and not changed:
                    stop = "stalled"
                    break
                for row in rows:
                    self.checkpoint()
                    self.fire(row)
        except StopWake as exc:
            stop = str(exc)
        depths = Counter(v.depth for v in self.kernel.vertices if v.action.op == "law")
        return Run(stop, self.ledger, self.raw, self.expanded, dict(self.graph.work),
                   tuple(self.attempts), tuple(self.calls), checked, certificate, self.kernel,
                   monotonic() - self.started, verify_seconds, trees, depths)


def wake(presentation, request, raw, library=(), cap=CAP, seconds=None):
    return Wake(presentation, request, raw, library, cap, seconds).run()
