#!/usr/bin/env python3
"""Verify finite native-schema covers without free coordination.

Run with Python 3; no packages or network access are required.

A target is a finite typed method tree. Its application, selection, binding,
and continuation nodes are mathematical work positions. A preparation is an
exact inventory of already-routine native schemas. A schema can have linear
typed callback holes. Its own nodes are routine; the callbacks remain holes.
Actual callback handles and native input references must already be supplied
at the invocation boundary. Matching is a proof of native instantiation, not
a runtime algorithm credited to the user.

The dynamic program computes EVERY set of covered work positions and returns
a concrete tiling certificate for each. An independent exhaustive disjoint-
tile enumeration checks the result on all binary trees through five nodes,
for every preparation subset in the test signature. Other checks exercise
source-derived Horn scans, common methods, missing bindings, and the different
initial boundaries of finding-then-applying and ticket-supplied execution.

The preparation says which schemas are routine. This program neither infers
mental automaticity from determinism nor claims that call counts measure
effort. Its observable is the external mathematical work left after invoking
the target with the stated inputs and actual native routine applications.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from typing import Union


Path = tuple[int, ...]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


@dataclass(frozen=True, order=True)
class Datum:
    name: str
    sort: str
    literal: bool = False


@dataclass(frozen=True)
class Ready:
    data: frozenset[Datum] = frozenset()
    callbacks: frozenset[str] = frozenset()

    def add(self, other: Ready) -> Ready:
        return Ready(self.data | other.data, self.callbacks | other.callbacks)

    def has(self, datum: Datum) -> bool:
        return datum.literal or datum in self.data


@dataclass(frozen=True)
class Return:
    value: str
    sort: str = "Use"
    needs: tuple[Datum, ...] = ()
    handle: str = ""


@dataclass(frozen=True)
class Node:
    op: str
    sort: str
    inputs: tuple[Datum, ...] = ()
    children: tuple[Tree, ...] = ()
    grants: tuple[Ready, ...] = ()
    handle: str = ""
    guard: frozenset[int] | None = None

    def child_ready(self, index: int, ready: Ready) -> Ready:
        return ready.add(self.grants[index] if self.grants else Ready())


Tree = Union[Node, Return]


@dataclass(frozen=True)
class Var:
    name: str
    sort: str


@dataclass(frozen=True)
class Exact:
    datum: Datum


@dataclass(frozen=True)
class Hole:
    name: str
    sort: str


@dataclass(frozen=True)
class PReturn:
    value: str
    sort: str = "Use"


@dataclass(frozen=True)
class PNode:
    op: str
    sort: str
    inputs: tuple[Var | Exact, ...] = ()
    children: tuple[Pattern, ...] = ()


Pattern = Union[Hole, PReturn, PNode]


@dataclass(frozen=True)
class Schema:
    name: str
    pattern: PNode
    input_variables: frozenset[str] = frozenset()
    exact_inputs: frozenset[Datum] = frozenset()

    def __post_init__(self) -> None:
        holes: list[str] = []
        variables: dict[str, str] = {}

        def visit(pattern: Pattern) -> None:
            if isinstance(pattern, Hole):
                holes.append(pattern.name)
            elif isinstance(pattern, PNode):
                for argument in pattern.inputs:
                    if isinstance(argument, Var):
                        if argument.name in variables:
                            require(variables[argument.name] == argument.sort, "A variable changed sort.")
                        variables[argument.name] = argument.sort
                for child in pattern.children:
                    visit(child)

        require(isinstance(self.pattern, PNode), "A native schema must cover an application node.")
        visit(self.pattern)
        require(len(holes) == len(set(holes)), "Callback holes must be linear.")
        require(self.input_variables <= variables.keys(), "Undeclared input variable.")


@dataclass(frozen=True)
class Tile:
    schema: str
    root: Path
    covered: frozenset[Path]
    callbacks: tuple[Path, ...]
    bindings: tuple[tuple[str, Datum], ...]


@dataclass(frozen=True)
class EncodedGraph:
    """All schema descriptions are static; only the status tuple varies."""
    schemas: tuple[Schema, ...]


def paths(tree: Tree, root: Path = ()) -> dict[Path, Tree]:
    result = {root: tree}
    if isinstance(tree, Node):
        for index, child in enumerate(tree.children):
            result.update(paths(child, root + (index,)))
    return result


def handles(tree: Tree) -> frozenset[str]:
    return frozenset(item.handle for item in paths(tree).values() if item.handle)


def environments(tree: Tree, initial: Ready) -> dict[Path, Ready]:
    result: dict[Path, Ready] = {}

    def visit(item: Tree, here: Path, ready: Ready) -> None:
        result[here] = ready
        if isinstance(item, Return):
            require(all(ready.has(datum) for datum in item.needs), "Return uses an unprovided reference.")
            return
        require(not item.grants or len(item.grants) == len(item.children), "Grant arity mismatch.")
        require(all(ready.has(datum) for datum in item.inputs), "Target omits an explicit data-binding step.")
        for index, child in enumerate(item.children):
            visit(child, here + (index,), item.child_ready(index, ready))

    visit(tree, (), initial)
    return result


def match(schema: Schema, tree: Tree, root: Path, ready: Ready) -> Tile | None:
    """Match one native schema, checking typed parameters and supplied callbacks."""
    bindings: dict[str, Datum] = {}
    callbacks: list[Path] = []
    callback_handles: list[str] = []
    covered: set[Path] = set()

    def structural(pattern: Pattern, item: Tree, here: Path) -> bool:
        if pattern.sort != item.sort:
            return False
        if isinstance(pattern, Hole):
            callbacks.append(here)
            callback_handles.append(item.handle)
            return True
        if isinstance(pattern, PReturn):
            return isinstance(item, Return) and pattern.value == item.value
        if not isinstance(item, Node):
            return False
        if pattern.op != item.op or len(pattern.inputs) != len(item.inputs):
            return False
        if len(pattern.children) != len(item.children):
            return False
        for formal, actual in zip(pattern.inputs, item.inputs):
            if isinstance(formal, Exact):
                if formal.datum != actual:
                    return False
            else:
                if formal.sort != actual.sort:
                    return False
                if formal.name in bindings and bindings[formal.name] != actual:
                    return False
                bindings[formal.name] = actual
        covered.add(here)
        return all(
            structural(child_pattern, child, here + (index,))
            for index, (child_pattern, child) in enumerate(zip(pattern.children, item.children))
        )

    if not structural(schema.pattern, tree, root):
        return None
    if any(not handle or handle not in ready.callbacks for handle in callback_handles):
        return None
    native_inputs = schema.exact_inputs | frozenset(bindings[name] for name in schema.input_variables)
    if any(not ready.has(datum) for datum in native_inputs):
        return None

    # A local variable must be produced by the prepared context or a callback
    # before its use. The schema cannot silently capture unrelated input data.
    def locally_ready(pattern: Pattern, item: Tree, local: Ready) -> bool:
        if isinstance(pattern, Hole):
            return True  # Its closed callback binding is independently supplied.
        if isinstance(pattern, PReturn):
            return isinstance(item, Return) and all(local.has(datum) for datum in item.needs)
        if not isinstance(item, Node) or not all(local.has(datum) for datum in item.inputs):
            return False
        return all(
            locally_ready(child_pattern, child, item.child_ready(index, local))
            for index, (child_pattern, child) in enumerate(zip(pattern.children, item.children))
        )

    if not locally_ready(schema.pattern, tree, Ready(native_inputs, ready.callbacks)):
        return None
    return Tile(schema.name, root, frozenset(covered), tuple(callbacks), tuple(sorted(bindings.items())))


def cover_table(
    tree: Tree, preparation: tuple[Schema, ...], initial: Ready
) -> dict[frozenset[Path], tuple[Tile, ...]]:
    """Every covered-position set, with one complete native tiling certificate."""
    indexed = paths(tree)
    env = environments(tree, initial)

    def combine(
        tables: tuple[dict[frozenset[Path], tuple[Tile, ...]], ...]
    ) -> dict[frozenset[Path], tuple[Tile, ...]]:
        result: dict[frozenset[Path], tuple[Tile, ...]] = {frozenset(): ()}
        for table in tables:
            enlarged: dict[frozenset[Path], tuple[Tile, ...]] = {}
            for (left, left_certificate), (right, right_certificate) in product(result.items(), table.items()):
                require(not (left & right), "Independent callback covers overlap.")
                enlarged.setdefault(left | right, left_certificate + right_certificate)
            result = enlarged
        return result

    @lru_cache(maxsize=None)
    def solve(here: Path) -> dict[frozenset[Path], tuple[Tile, ...]]:
        item = indexed[here]
        if isinstance(item, Return):
            return {frozenset(): ()}
        # Leaving this node exposed still permits routine applications below it.
        result = combine(tuple(solve(here + (index,)) for index in range(len(item.children))))
        for schema in preparation:
            tile = match(schema, item, here, env[here])
            if tile is None:
                continue
            for remainder, certificate in combine(tuple(solve(hole) for hole in tile.callbacks)).items():
                require(not (tile.covered & remainder), "Native tile overlaps its callback cover.")
                result.setdefault(tile.covered | remainder, (tile,) + certificate)
        return result

    return solve(())


def check_certificate(
    tree: Tree, preparation: tuple[Schema, ...], initial: Ready,
    covered: frozenset[Path], certificate: tuple[Tile, ...],
) -> None:
    indexed = paths(tree)
    env = environments(tree, initial)
    by_name = {schema.name: schema for schema in preparation}
    require(len(by_name) == len(preparation), "Preparation schema names are not unique.")
    occupied: set[Path] = set()
    for tile in certificate:
        require(tile.schema in by_name, "Certificate uses an unprepared schema.")
        actual = match(by_name[tile.schema], indexed[tile.root], tile.root, env[tile.root])
        require(actual == tile, "Certificate is not the stated native instantiation.")
        require(not (occupied & tile.covered), "Certificate tiles overlap.")
        occupied.update(tile.covered)
    require(frozenset(occupied) == covered, "Certificate does not cover its advertised positions.")


def brute_covers(tree: Tree, preparation: tuple[Schema, ...], initial: Ready) -> set[frozenset[Path]]:
    """Independent enumeration of every disjoint subset of all valid tiles."""
    env = environments(tree, initial)
    tiles = tuple(
        tile
        for here, item in paths(tree).items()
        for schema in preparation
        if (tile := match(schema, item, here, env[here])) is not None
    )
    result: set[frozenset[Path]] = set()

    def visit(index: int, occupied: frozenset[Path]) -> None:
        if index == len(tiles):
            result.add(occupied)
            return
        visit(index + 1, occupied)
        tile = tiles[index]
        if not (occupied & tile.covered):
            visit(index + 1, occupied | tile.covered)

    visit(0, frozenset())
    return result


def work_positions(tree: Tree) -> frozenset[Path]:
    return frozenset(here for here, item in paths(tree).items() if isinstance(item, Node))


def encode(graph: EncodedGraph, preparation: tuple[Schema, ...]) -> tuple[bool, ...]:
    names = frozenset(schema.name for schema in preparation)
    return tuple(schema.name in names for schema in graph.schemas)


def decode_covers(
    graph: EncodedGraph, state: tuple[bool, ...], tree: Tree, initial: Ready
) -> dict[frozenset[Path], tuple[Tile, ...]]:
    """The decoder receives the graph and statuses, never the original preparation."""
    require(len(state) == len(graph.schemas), "Mastery state has the wrong arity.")
    prepared = tuple(schema for schema, mastered in zip(graph.schemas, state) if mastered)
    return cover_table(tree, prepared, initial)


def all_subsets(items: tuple) -> tuple[tuple, ...]:
    return tuple(tuple(item for index, item in enumerate(items) if mask & (1 << index))
                 for mask in range(1 << len(items)))


def maximal_covers(table: dict[frozenset[Path], tuple[Tile, ...]]) -> frozenset[frozenset[Path]]:
    return frozenset(covered for covered in table if not any(covered < other for other in table))


def dominates(left: frozenset[frozenset[Path]], right: frozenset[frozenset[Path]]) -> bool:
    """Every licensed amount on the left is contained in one on the right."""
    return all(any(covered <= stronger for stronger in right) for covered in left)


def minimal_preparations(
    palette: tuple[Schema, ...], tree: Tree, ready: Ready, required: frozenset[Path]
) -> frozenset[frozenset[str]]:
    # Enumerate preparations, not just one certificate for each full-palette
    # covered set. Different native tilings can have different exporter sets.
    sufficient = frozenset(
        frozenset(schema.name for schema in preparation)
        for preparation in all_subsets(palette)
        if any(required <= covered for covered in cover_table(tree, preparation, ready))
    )
    return frozenset(candidate for candidate in sufficient
                     if not any(smaller < candidate for smaller in sufficient))


def antichains(size: int) -> tuple[tuple[frozenset[int], ...], ...]:
    candidates = tuple(frozenset(index for index in range(size) if mask & (1 << index))
                       for mask in range(1 << size))
    result: list[tuple[frozenset[int], ...]] = []

    def visit(index: int, chosen: tuple[frozenset[int], ...]) -> None:
        if index == len(candidates):
            result.append(chosen)
            return
        visit(index + 1, chosen)
        current = candidates[index]
        if all(not (current <= prior or prior <= current) for prior in chosen):
            visit(index + 1, chosen + (current,))

    visit(0, ())
    return tuple(result)


STORE = Datum("input-store", "Store")
PLAN = Datum("supplied-scan-plan", "Plan")


def cursor_datum(index: int) -> Datum:
    return Datum(f"cursor:{index}", "Cursor")


def selected_call_datum(index: int) -> Datum:
    return Datum(f"selected-call:{index}", "Callable")


def support_datum(support: frozenset[int]) -> Datum:
    return Datum("support:" + ",".join(map(str, sorted(support))), "Support", True)


def report_datum(support: frozenset[int]) -> Datum:
    return Datum("report:" + ",".join(map(str, sorted(support))), "Report")


def ticket_datum(support: frozenset[int]) -> Datum:
    return Datum("ticket:" + ",".join(map(str, sorted(support))), "Ticket")


def finder_schema(support: frozenset[int]) -> Schema:
    datum = support_datum(support)
    return Schema("finder:" + datum.name,
                  PNode("Inspect", "Report", (Exact(datum), Var("store", "Store"))),
                  frozenset({"store"}))


UNIFORM_FINDER = Schema(
    "uniform-finder",
    PNode("Inspect", "Report", (Var("support", "Support"), Var("store", "Store"))),
    frozenset({"support", "store"}),
)


SCAN_CONTROLLER = Schema(
    "scan-controller",
    PNode("SelectNext", "Use", (Var("plan", "Plan"), Var("cursor", "Cursor")), (
        PNode("Then", "Use", (Var("selected", "Callable"),), (
            Hole("inspection", "Report"),
            PNode("Branch", "Use", (Var("report", "Report"), Var("cursor", "Cursor")), (
                Hole("success", "Use"), Hole("failure", "Use"),
            )),
        )),
    )),
    frozenset({"plan", "cursor"}),
)


EXECUTOR = Schema("executor", PNode("Execute", "Use", (Var("ticket", "Ticket"),)),
                  frozenset({"ticket"}))


def scan_tree(order: tuple[frozenset[int], ...], index: int = 0) -> Tree:
    if index == len(order):
        return Return("none", handle=f"return-none:{index}")
    support = order[index]
    label = support_datum(support)
    report = report_datum(support)
    ticket = ticket_datum(support)
    cursor = cursor_datum(index)
    selected_call = selected_call_datum(index)
    inspect = Node("Inspect", "Report", (label, STORE), handle=f"inspect:{index}", guard=support)
    success = Return(label.name, needs=(ticket,), handle=f"success:{index}")
    failure = scan_tree(order, index + 1)
    branch = Node("Branch", "Use", (report, cursor), (success, failure),
                  (Ready(frozenset({ticket})), Ready(frozenset({cursor_datum(index + 1)}))),
                  f"branch:{index}", support)
    sequence = Node("Then", "Use", (selected_call,), (inspect, branch),
                    (Ready(), Ready(frozenset({report}))), f"then:{index}")
    return Node("SelectNext", "Use", (PLAN, cursor), (sequence,),
                (Ready(frozenset({selected_call})),), f"next:{index}", support)


def scan_run(tree: Tree, store: frozenset[int]) -> tuple[str, tuple[Path, ...]]:
    """Execute the source-certified scan; the analyst does not credit this as routine."""
    plan: list[frozenset[int]] = []
    following = tree
    while isinstance(following, Node) and following.op == "SelectNext":
        require(following.guard is not None, "Scan plan has no source support.")
        plan.append(following.guard)
        following = following.children[0].children[1].children[1]
    values: dict[Datum, object] = {STORE: store, PLAN: tuple(plan), cursor_datum(0): 0}
    trace: list[Path] = []

    def run(item: Tree, here: Path) -> str | bool:
        if isinstance(item, Return):
            require(all(datum in values for datum in item.needs), "Scan returned an unfound ticket.")
            return item.value
        trace.append(here)
        if item.op == "SelectNext":
            current_plan = values[item.inputs[0]]
            cursor = values[item.inputs[1]]
            require(isinstance(current_plan, tuple) and isinstance(cursor, int), "Malformed control input.")
            require(0 <= cursor < len(current_plan), "Control cursor is outside the supplied plan.")
            chosen = current_plan[cursor]
            require(chosen == item.guard, "Selection did not produce the source-prescribed next callable.")
            selected_call = next(iter(item.grants[0].data))
            values[selected_call] = chosen
            return run(item.children[0], here + (0,))
        if item.op == "Inspect":
            require(item.guard is not None, "Inspection has no source support.")
            return item.guard <= store
        if item.op == "Then":
            require(values[item.inputs[0]] == item.children[0].guard,
                    "The finder was invoked without its selected callable binding.")
            report_value = run(item.children[0], here + (0,))
            require(isinstance(report_value, bool), "Finder returned a malformed report.")
            report = next(iter(item.grants[1].data))
            values[report] = report_value
            return run(item.children[1], here + (1,))
        if item.op == "Branch":
            report_value = values[item.inputs[0]]
            require(isinstance(report_value, bool), "Branch did not receive a report.")
            chosen = 0 if report_value else 1
            if chosen == 0:
                for ticket in item.grants[0].data:
                    values[ticket] = item.guard
            else:
                cursor = values[item.inputs[1]]
                require(isinstance(cursor, int), "Continuation lost its cursor.")
                for next_cursor in item.grants[1].data:
                    values[next_cursor] = cursor + 1
            return run(item.children[chosen], here + (chosen,))
        raise AssertionError(f"Unexpected scan operation: {item.op}")

    result = run(tree, ())
    require(isinstance(result, str), "Scan did not return an opportunity report.")
    return result, tuple(trace)


def exact_pattern(tree: Tree) -> Pattern:
    if isinstance(tree, Return):
        return PReturn(tree.value, tree.sort)
    return PNode(tree.op, tree.sort, tuple(Exact(datum) for datum in tree.inputs),
                 tuple(exact_pattern(child) for child in tree.children))


def small_trees(nodes: int, label: str = "root") -> tuple[Tree, ...]:
    if nodes == 1:
        return (Node("A", "Action", handle=label + ":A"),
                Node("B", "Action", handle=label + ":B"))
    result: list[Tree] = []
    for left_size in range(1, nodes - 1, 2):
        right_size = nodes - 1 - left_size
        for left, right in product(small_trees(left_size, label + "L"),
                                   small_trees(right_size, label + "R")):
            result.append(Node("Seq", "Action", children=(left, right), handle=label + ":Seq"))
    return tuple(result)


def verify() -> dict[str, object]:
    counts = {
        "dp_vs_exhaustive_tree_preparations": 0,
        "tiling_certificates_checked": 0,
        "native_uniform_instances": 0,
        "uniform_family_vs_pointwise_checks": 0,
        "source_renaming_covariance_checks": 0,
        "horn_sources_with_two_or_more_supports": 0,
        "ordered_scan_methods": 0,
        "scan_preparations": 0,
        "scan_store_runs": 0,
        "graph_decodings_without_original_preparation": 0,
        "missing_controller_state_collisions": 0,
        "exact_residual_profile_counts": 0,
        "bound_input_checks": 0,
        "typed_schema_rejections": 0,
        "fixed_executor_boundary_checks": 0,
        "minimal_preparation_dnf_checks": 0,
        "coverage_preorder_pair_checks": 0,
        "coverage_preorder_transitivity_checks": 0,
    }

    leaf_a = Schema("a", PNode("A", "Action"))
    leaf_b = Schema("b", PNode("B", "Action"))
    seq = Schema("seq", PNode("Seq", "Action", children=(Hole("left", "Action"), Hole("right", "Action"))))
    pair_a = Schema("pair-a", PNode("Seq", "Action", children=(PNode("A", "Action"), PNode("A", "Action"))))
    palette = (leaf_a, leaf_b, seq, pair_a)
    for size in (1, 3, 5):
        for tree in small_trees(size):
            initial = Ready(callbacks=handles(tree))
            for preparation in all_subsets(palette):
                table = cover_table(tree, preparation, initial)
                require(set(table) == brute_covers(tree, preparation, initial), "Dynamic programming omitted a cover.")
                for covered, certificate in table.items():
                    check_certificate(tree, preparation, initial, covered, certificate)
                    counts["tiling_certificates_checked"] += 1
                counts["dp_vs_exhaustive_tree_preparations"] += 1

    # A full native method and a prepared context with its prepared callbacks
    # are genuinely different minimal preparations for the same fixed target.
    alternative_tree = small_trees(3)[1]  # Seq(A,B), with a fixed given binding.
    whole_ab = Schema("whole-ab", PNode("Seq", "Action", children=(PNode("A", "Action"), PNode("B", "Action"))))
    alternatives = (leaf_a, leaf_b, seq, whole_ab)
    alternative_ready = Ready(callbacks=handles(alternative_tree))
    alternative_states = all_subsets(alternatives)
    alternative_tables = {
        frozenset(schema.name for schema in preparation): cover_table(alternative_tree, preparation, alternative_ready)
        for preparation in alternative_states
    }
    for required_tuple in all_subsets(tuple(sorted(work_positions(alternative_tree)))):
        required = frozenset(required_tuple)
        minimal = minimal_preparations(alternatives, alternative_tree, alternative_ready, required)
        for names, table in alternative_tables.items():
            actual = any(required <= covered for covered in table)
            formula = any(prerequisites <= names for prerequisites in minimal)
            require(actual == formula, "Minimal-preparation DNF lost a native alternative.")
            counts["minimal_preparation_dnf_checks"] += 1
    full_minimal = minimal_preparations(alternatives, alternative_tree, alternative_ready,
                                       work_positions(alternative_tree))
    require(full_minimal == frozenset({frozenset({"whole-ab"}), frozenset({"a", "b", "seq"})}),
            "Whole-method and context-with-callback alternatives were conflated.")
    require(minimal_preparations((leaf_a, leaf_b), alternative_tree, alternative_ready,
                                 work_positions(alternative_tree)) == frozenset(),
            "Infeasibility became a vacuous prerequisite set.")
    require(minimal_preparations((), alternative_tree, alternative_ready, frozenset())
            == frozenset({frozenset()}), "No required work was confused with infeasibility.")
    maximal = {names: maximal_covers(table) for names, table in alternative_tables.items()}
    for left, right in product(maximal, repeat=2):
        relation = dominates(maximal[left], maximal[right])
        if left <= right:
            require(relation, "Adding prepared schemas reduced coverage.")
        require((relation and dominates(maximal[right], maximal[left]))
                == (maximal[left] == maximal[right]), "Pareto coverage equivalence failed.")
        counts["coverage_preorder_pair_checks"] += 1
    for first, second, third in product(maximal, repeat=3):
        if dominates(maximal[first], maximal[second]) and dominates(maximal[second], maximal[third]):
            require(dominates(maximal[first], maximal[third]), "Coverage preorder is not transitive.")
        counts["coverage_preorder_transitivity_checks"] += 1

    # Explicit typing and linearity failures are rejected.
    bad_hole = Schema("wrong-type", PNode("Seq", "Action", children=(Hole("left", "Report"), Hole("right", "Action"))))
    sample_pair = small_trees(3)[0]
    require(match(bad_hole, sample_pair, (), Ready(callbacks=handles(sample_pair))) is None, "Ill-typed callback matched.")
    counts["typed_schema_rejections"] += 1
    try:
        Schema("nonlinear", PNode("Seq", "Action", children=(Hole("same", "Action"), Hole("same", "Action"))))
    except AssertionError:
        counts["typed_schema_rejections"] += 1
    else:
        raise AssertionError("Repeated callback hole was accepted.")

    # The same prepared native method works at every supplied literal support.
    for size in range(4):
        for mask in range(1 << size):
            support = frozenset(index for index in range(size) if mask & (1 << index))
            tree = Node("Inspect", "Report", (support_datum(support), STORE), handle="one-finder")
            table = cover_table(tree, (UNIFORM_FINDER,), Ready(frozenset({STORE})))
            require(work_positions(tree) in table, "A native uniform instance was not covered.")
            counts["native_uniform_instances"] += 1

    for size in range(2, 4):
        for family in antichains(size):
            if len(family) < 2 or any(not support for support in family):
                continue
            counts["horn_sources_with_two_or_more_supports"] += 1
            finders = tuple(finder_schema(support) for support in family)
            for order in permutations(family):
                tree = scan_tree(order)
                initial = Ready(frozenset({STORE, PLAN, cursor_datum(0)}), handles(tree))
                graph = EncodedGraph(finders + (SCAN_CONTROLLER,))
                work = work_positions(tree)
                profiles: set[frozenset[Path]] = set()
                counts["ordered_scan_methods"] += 1
                _, empty_trace = scan_run(tree, frozenset())
                require(frozenset(empty_trace) == work, "Empty-store scan did not visit every work node.")

                for preparation in all_subsets(graph.schemas):
                    table = cover_table(tree, preparation, initial)
                    decoded = decode_covers(graph, encode(graph, preparation), tree, initial)
                    require(set(decoded) == set(table), "Graph decoder used information missing from its state.")
                    counts["graph_decodings_without_original_preparation"] += 1
                    maximum = frozenset().union(*table)
                    require(maximum in table, "This disjoint controller/finder palette lacks its predicted maximum cover.")
                    profiles.add(maximum)
                    expected_autonomy = len(preparation) == len(graph.schemas)
                    require((work in table) == expected_autonomy, "Autonomy was inferred without all control or leaf applications.")
                    for covered, certificate in table.items():
                        check_certificate(tree, preparation, initial, covered, certificate)
                        counts["tiling_certificates_checked"] += 1
                    counts["scan_preparations"] += 1
                    for renaming in permutations(range(size)):
                        def renamed(support: frozenset[int]) -> frozenset[int]:
                            return frozenset(renaming[index] for index in support)

                        renamed_tree = scan_tree(tuple(renamed(support) for support in order))
                        renamed_graph = EncodedGraph(tuple(finder_schema(renamed(support)) for support in family)
                                                     + (SCAN_CONTROLLER,))
                        renamed_ready = Ready(frozenset({STORE, PLAN, cursor_datum(0)}), handles(renamed_tree))
                        renamed_table = decode_covers(renamed_graph, encode(graph, preparation),
                                                      renamed_tree, renamed_ready)
                        require(set(renamed_table) == set(table), "Transporting source AND preparation changed work coverage.")
                        counts["source_renaming_covariance_checks"] += 1

                require(len(profiles) == 2 ** (len(family) + 1), "Independent controller status was lost.")
                counts["exact_residual_profile_counts"] += 1
                coarse = EncodedGraph(finders)
                leaves_only = finders
                leaves_and_controller = finders + (SCAN_CONTROLLER,)
                require(encode(coarse, leaves_only) == encode(coarse, leaves_and_controller), "Counterexample changed retained preparation data.")
                before = cover_table(tree, leaves_only, initial)
                after = cover_table(tree, leaves_and_controller, initial)
                require(work not in before and work in after, "The collision does not change the requested work fact.")
                counts["missing_controller_state_collisions"] += 1

                # A whole prepared native scan can be autonomous without
                # independently exported finder or controller skills.
                pattern = exact_pattern(tree)
                require(isinstance(pattern, PNode), "Nonempty scan has no native root.")
                whole_scan = Schema("whole-native-scan", pattern,
                                    exact_inputs=frozenset({STORE, PLAN, cursor_datum(0)}))
                require(work in cover_table(tree, (whole_scan,), initial), "Prepared whole-method application was not retained.")

                for mask in range(1 << size):
                    store = frozenset(index for index in range(size) if mask & (1 << index))
                    result, trace = scan_run(tree, store)
                    expected = next((support_datum(support).name for support in order if support <= store), "none")
                    require(result == expected, "Native scan violates its source-derived opportunity contract.")
                    require(any(frozenset(trace) - covered for covered in before), "Unprepared control vanished from every cover.")
                    require(any(not (frozenset(trace) - covered) for covered in after), "Prepared scan still requests external work.")
                    counts["scan_store_runs"] += 1

    # Supplied callback binding is an independent input fact. A context cannot
    # acquire missing callable arguments merely because its code is stored.
    binding_tree = small_trees(3)[0]
    no_bindings = Ready()
    with_bindings = Ready(callbacks=handles(binding_tree))
    require(work_positions(binding_tree) not in cover_table(binding_tree, (leaf_a, seq), no_bindings), "Callback binding was credited for free.")
    require(work_positions(binding_tree) in cover_table(binding_tree, (leaf_a, seq), with_bindings), "Given native callback arguments were ignored.")
    wrapper = Node("BindCallbacks", "Action", children=(binding_tree,),
                   grants=(Ready(callbacks=handles(binding_tree)),), handle="bind-first")
    wrapped = cover_table(wrapper, (leaf_a, seq), Ready())
    require(all(() not in covered for covered in wrapped), "Unprepared binding node was erased.")
    require(any(work_positions(wrapper) - covered == frozenset({()}) for covered in wrapped), "Explicit binding did not enable subsequent native instantiation.")
    counts["bound_input_checks"] += 4

    # A parameter value that has not been supplied is not a native argument.
    selected_support = Datum("selected-support", "Support")
    parameterized = Node("Inspect", "Report", (selected_support, STORE), handle="selected-inspection")
    require(match(UNIFORM_FINDER, parameterized, (), Ready(frozenset({STORE}))) is None, "Unknown method parameter became given.")
    require(match(UNIFORM_FINDER, parameterized, (), Ready(frozenset({STORE, selected_support}))) is not None, "Given method parameter was rejected.")
    # A complete list of fixed-case routines does not introduce a runtime case
    # dispatcher for an arbitrary supplied support parameter. This is one
    # symbolic family request, not separate successful runs with chosen cases.
    for size in range(1, 4):
        fixed_cases = tuple(
            finder_schema(frozenset(index for index in range(size) if mask & (1 << index)))
            for mask in range(1 << size)
        )
        parameter_ready = Ready(frozenset({STORE, selected_support}))
        require(work_positions(parameterized) not in cover_table(parameterized, fixed_cases, parameter_ready),
                "Pointwise native instances were promoted to one uniform dispatcher.")
        require(work_positions(parameterized) in cover_table(parameterized, (UNIFORM_FINDER,), parameter_ready),
                "A supplied uniform procedure did not cover its supplied parameter.")
        counts["uniform_family_vs_pointwise_checks"] += 1
    selection = Node("SelectSupport", "Report", (STORE,), (parameterized,),
                     (Ready(frozenset({selected_support})),), "select-then-inspect")
    selected_table = cover_table(selection, (UNIFORM_FINDER,), Ready(frozenset({STORE})))
    require(frozenset({(0,)}) in selected_table and all(() not in cover for cover in selected_table), "Selection was not kept separate from native execution.")
    counts["bound_input_checks"] += 3

    # Execution given a ticket and finding-then-executing are different uses.
    support = frozenset({0, 1, 2})
    ticket = ticket_datum(support)
    report = report_datum(support)
    execution = Node("Execute", "Use", (ticket,), handle="given-ticket-executor")
    supplied_ticket = Ready(frozenset({ticket}))
    bare = cover_table(execution, (), supplied_ticket)
    found_only = cover_table(execution, (finder_schema(support),), supplied_ticket)
    require(set(bare) == set(found_only), "Finding was credited inside ticket-supplied execution.")
    require(work_positions(execution) in cover_table(execution, (EXECUTOR,), supplied_ticket), "Prepared execution was not covered.")
    inspection = Node("Inspect", "Report", (support_datum(support), STORE), handle="use-inspection", guard=support)
    branch = Node("Branch", "Use", (report,),
                  (execution, Return("not-applicable", handle="use-failure")),
                  (Ready(frozenset({ticket})), Ready()), "use-branch", support)
    use = Node("Then", "Use", children=(inspection, branch),
               grants=(Ready(), Ready(frozenset({report}))), handle="find-then-use")
    use_ready = Ready(frozenset({STORE}), handles(use))
    use_table = cover_table(use, (finder_schema(support), EXECUTOR), use_ready)
    require(work_positions(use) not in use_table, "Finding and execution silently acquired coordination.")
    require(any((0,) in cover and (1, 0) in cover for cover in use_table), "Prepared finding/execution were not credited in the full-use target.")
    counts["fixed_executor_boundary_checks"] += 4

    return {
        "result": "all checks passed",
        "counts": counts,
        "scope": {
            "methods": "finite acyclic typed source-certified method trees",
            "preparation": "exact native routine schemas with linear typed callback holes",
            "input_rule": "native data and callable arguments must be supplied or produced by explicit preceding binding work",
            "observation": "residual external mathematical requests, with source reports and effects retained",
            "not_inferred": [
                "automaticity from existence of a deterministic program",
                "routine coordination from routine constituent applications",
                "inability from omission in an incomplete preparation report",
                "a prerequisite for ticket-supplied execution merely from evidence finding",
            ],
        },
        "established_checks": [
            "all schema covers agree with independent exhaustive disjoint-tiling enumeration",
            "uniform native instantiation preserves one common method across supplied cases",
            "leaf-only preparation and the same preparation plus a native controller have different residual work",
            "a graph omitting controller status collides on those preparations despite complete static method descriptions",
            "the positive graph decoder reconstructs every cover from statuses without the original preparation",
            "unknown arguments and callback bindings remain explicit work",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
