"""Finite production-tree enumeration and structural identity."""

from __future__ import annotations

from dataclasses import dataclass, fields
from types import MappingProxyType
from typing import Iterator, Mapping, TypeAlias

from .spec import (
    Address, Advance, Apply, Bind, Block, Call, Contract, Cue, Expr, Finish, For, History, If,
    Literal, Match, Production, Ref, Set, Specification, SpecificationError, Statement,
    Storage, While,
)

Identity: TypeAlias = tuple[object, ...]


def _nodes(tree: object) -> Iterator[object]:
    if isinstance(tree, (Expr, Statement, Address)):
        yield tree
        if not isinstance(tree, Literal):
            for field in fields(tree):
                yield from _nodes(getattr(tree, field.name))
    elif isinstance(tree, tuple):
        for item in tree:
            yield from _nodes(item)


@dataclass(frozen=True, eq=False)
class Candidate:
    operation: Contract
    production: Production
    rank: int
    identity: Identity
    workspace: frozenset[Storage]
    reads_history: bool

    @property
    def cue(self) -> Cue | Contract:
        return self.production.cue or self.operation

    @property
    def name(self) -> str:
        return self.production.name

    def __hash__(self) -> int:
        return hash(self.identity)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Candidate) and self.identity == other.identity


@dataclass(frozen=True)
class CandidateSpace:
    by_interface: Mapping[Contract, tuple[Candidate, ...]]
    ranks: Mapping[Contract, int]
    specification: Specification

    @property
    def candidates(self) -> tuple[Candidate, ...]:
        return tuple(h for choices in self.by_interface.values() for h in choices)

    def restrict(self, available: set[Candidate]) -> CandidateSpace:
        return CandidateSpace(MappingProxyType({
            op: tuple(h for h in choices if h in available)
            for op, choices in self.by_interface.items()
        }), self.ranks, self.specification)


def _constant(value: object) -> object:
    if isinstance(value, tuple):
        return type(value), tuple(map(_constant, value))
    if isinstance(value, frozenset):
        return type(value), frozenset(map(_constant, value))
    try:
        hash(value)
    except TypeError as exc:
        raise SpecificationError("Literals must have immutable, hashable syntax") from exc
    return type(value), value


def _body_key(production: Production) -> Identity:
    local_storage: dict[Storage, int] = {}

    def slot(name: str, scope: list[str]) -> int:
        try:
            return scope[::-1].index(name)
        except ValueError as exc:
            raise SpecificationError(f"Unbound variable {name!r} in {production.name}") from exc

    def block(body: Block, scope: list[str]) -> Identity:
        scope = scope.copy()
        keys = []
        bound_here = set()
        for statement in body:
            keys.append(key(statement, scope))
            if isinstance(statement, Bind):
                if statement.name in bound_here:
                    raise SpecificationError(f"Duplicate binding {statement.name}")
                bound_here.add(statement.name)
                scope.append(statement.name)
        return tuple(keys)

    def test_key(test: Apply, scope: list[str]) -> object:
        if not isinstance(test, Apply) or test.primitive.kind != "T":
            raise SpecificationError("If and While require a declared Boolean test")
        return key(test, scope)

    def key(node: object, scope: list[str]) -> object:
        match node:
            case Ref(name):
                return Ref, slot(name, scope)
            case Literal(value):
                return Literal, _constant(value)
            case Bind(_, value):
                return Bind, key(value, scope)
            case Set(name, value):
                return Set, slot(name, scope), key(value, scope)
            case Call(operation, argument, cap, stream):
                if type(cap) is not int or cap < 1:
                    raise SpecificationError("Request attempt bounds must be positive integers")
                return Call, operation, key(argument, scope), cap, stream
            case If(test, then, otherwise):
                return If, test_key(test, scope), block(then, scope), block(otherwise, scope)
            case Match(guard, argument, then, otherwise):
                return Match, guard, key(argument, scope), block(then, scope), block(otherwise, scope)
            case For(item, traversal, cap, body, measured):
                return For, key(traversal, scope), key(cap, scope), block(body, [*scope, item]), measured
            case While(test, cap, body):
                return While, test_key(test, scope), key(cap, scope), block(body, scope)
            case Address(storage, index):
                declaration = storage if storage.workspace else (
                    local_storage.setdefault(storage, len(local_storage)),
                    storage.format, storage.private, storage.buffered,
                )
                return Address, declaration, key(index, scope)
            case Expr() | Statement():
                return type(node), tuple(key(getattr(node, f.name), scope) for f in fields(node))
            case tuple():
                return tuple(key(item, scope) for item in node)
            case _:
                return node

    return production.guard, block(production.body, [production.parameter])


def enumerate_candidates(specification: Specification) -> CandidateSpace:
    """Enumerate the explicit finite production trees within the presentation's bound."""
    bound = specification.presentation.node_bound
    if bound is not None and (type(bound) is not int or bound < 1):
        raise SpecificationError("The production node bound must be a positive integer")
    bodies = {}
    for operation in specification.presentation.operations:
        if operation.contract in bodies or not operation.productions:
            raise SpecificationError(f"Expected one nonempty grammar for {operation.contract.name}")
        limits = operation.production_bounds
        if limits is None:
            limits = (None,) * len(operation.productions)
        if len(limits) != len(operation.productions) or any(
            limit is not None and (type(limit) is not int or limit < 1) for limit in limits
        ):
            raise SpecificationError(f"Invalid production bounds for {operation.contract.name}")
        trees = ((body, tuple(_nodes(body.body)), limit)
                 for body, limit in zip(operation.productions, limits))
        bodies[operation.contract] = tuple(
            (body, nodes) for body, nodes, limit in trees
            if (bound is None or len(nodes) <= bound) and (limit is None or len(nodes) <= limit)
        )

    ranks: dict[Contract, int] = {}
    workspaces: dict[Contract, frozenset[Storage]] = {}
    history_interfaces: set[Contract] = set()
    visiting: set[Contract] = set()

    def visit(contract: Contract) -> None:
        if contract in ranks:
            return
        if contract in visiting:
            raise SpecificationError(f"Cyclic lower requests at {contract.name}")
        if contract not in bodies:
            raise SpecificationError(f"No interface declaration for {contract.name}")
        visiting.add(contract)
        required_rank, workspace = 0, set()
        for _, nodes in bodies[contract]:
            for node in nodes:
                if isinstance(node, Call):
                    visit(node.operation)
                    required_rank = max(required_rank, ranks[node.operation] + 1)
                    workspace.update(workspaces[node.operation])
                    if node.operation in history_interfaces:
                        history_interfaces.add(contract)
                elif isinstance(node, History):
                    history_interfaces.add(contract)
                elif isinstance(node, Address) and node.storage.workspace:
                    workspace.add(node.storage)
                elif isinstance(node, Advance):
                    if node.goal not in bodies or contract.output is not node.goal.input:
                        raise SpecificationError(f"Ill-typed goal transition from {contract.name}")
                elif isinstance(node, Finish) and node.formatter.kind != "wire":
                    raise SpecificationError("Finish requires a structural output formatter")
        rank = required_rank if contract.rank is None else contract.rank
        if type(rank) is not int or rank < required_rank:
            raise SpecificationError(f"Lower requests do not descend from {contract.name}")
        ranks[contract] = rank
        workspaces[contract] = frozenset(workspace)
        visiting.remove(contract)

    for contract in bodies:
        visit(contract)
    for request in specification.requests:
        if request.operation not in bodies:
            raise SpecificationError(f"No interface for {request.name}")

    grammar = {}
    for contract, productions in bodies.items():
        unique = {}
        for production, _ in productions:
            identity = (contract, production.cue or contract, *_body_key(production))
            unique.setdefault(identity, Candidate(
                contract, production, ranks[contract], identity, workspaces[contract], contract in history_interfaces,
            ))
        grammar[contract] = tuple(unique.values())
    return CandidateSpace(MappingProxyType(grammar), MappingProxyType(ranks), specification)
