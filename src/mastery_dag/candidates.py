"""Shared production choices and ordered, alpha-normalized candidate identity."""

from __future__ import annotations

from dataclasses import dataclass, fields
from types import MappingProxyType
from typing import Iterator, Mapping

from .spec import (
    Apply, Bind, Block, Call, Contract, Expr, For, If, Literal, Operation,
    Production, Ref, Request, Set, Specification, SpecificationError, Statement, While,
)

Identity = tuple[object, ...]


def _calls(node: object) -> Iterator[Contract]:
    if isinstance(node, Call):
        yield node.operation
    if isinstance(node, (Expr, Statement)):
        for field in fields(node):
            yield from _calls(getattr(node, field.name))
    if isinstance(node, tuple):
        for item in node:
            yield from _calls(item)


def _operations(specification: Specification) -> dict[Contract, Operation]:
    operations: dict[Contract, Operation] = {}
    for operation in specification.presentation.operations:
        if operation.contract in operations or not operation.productions:
            raise SpecificationError(f"Expected one nonempty grammar for {operation.contract.name}")
        operations[operation.contract] = operation
    return operations


def _ranks(operations: Mapping[Contract, Operation]) -> dict[Contract, int]:
    ranks: dict[Contract, int] = {}
    visiting: set[Contract] = set()

    def visit(contract: Contract) -> int:
        if contract in ranks:
            return ranks[contract]
        if contract in visiting:
            raise SpecificationError(f"Cyclic call graph at {contract.name}")
        if contract not in operations:
            raise SpecificationError(f"No productions for {contract.name}")
        visiting.add(contract)
        ranks[contract] = 1 + max(
            (visit(child) for p in operations[contract].productions for child in _calls(p.body)),
            default=-1,
        )
        visiting.remove(contract)
        return ranks[contract]

    for contract in operations:
        visit(contract)
    return ranks


def operation_ranks(specification: Specification) -> dict[Contract, int]:
    return _ranks(_operations(specification))


@dataclass(frozen=True, eq=False)
class Candidate:
    operation: Contract
    production: Production
    rank: int
    callees: Mapping[Contract, Candidate]
    identity: Identity

    def __hash__(self) -> int:
        return hash(self.identity)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Candidate) and self.identity == other.identity


@dataclass(frozen=True)
class CandidateSpace:
    roots: Mapping[Request, tuple[Candidate, ...]]
    candidates: tuple[Candidate, ...]
    ranks: Mapping[Contract, int]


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


def _body_key(production: Production, callees: Mapping[Contract, Candidate]) -> Identity:
    def slot(name: str, scope: list[str]) -> int:
        try:
            return scope[::-1].index(name)
        except ValueError as exc:
            raise SpecificationError(f"Unbound variable {name!r} in {production.name}") from exc

    def block(body: Block, scope: list[str]) -> tuple[tuple[object, ...], list[str]]:
        scope = scope.copy()
        keys = []
        for statement in body:
            keys.append(key(statement, scope))
            if isinstance(statement, Bind):
                scope.append(statement.name)
        return tuple(keys), scope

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
            case Call(operation, argument, on_miss):
                return Call, callees[operation].identity, key(argument, scope), key(on_miss, scope)
            case If(test, then, otherwise):
                return If, test_key(test, scope), block(then, scope)[0], block(otherwise, scope)[0]
            case For(item, traversal, cap, body, enter):
                entry, inner = block(enter, [*scope, item])
                return For, key(traversal, scope), key(cap, scope), entry, block(body, inner)[0]
            case While(test, cap, body):
                return While, test_key(test, scope), key(cap, scope), block(body, scope)[0]
            case Expr() | Statement():
                return type(node), tuple(key(getattr(node, f.name), scope) for f in fields(node))
            case tuple():
                return tuple(key(item, scope) for item in node)
            case _:
                return node

    return production.guard, block(production.body, [production.parameter])[0]


def enumerate_candidates(specification: Specification) -> CandidateSpace:
    """Enumerate syntactic roots and call boundaries, before profile filtering."""
    operations = _operations(specification)
    ranks = _ranks(operations)
    unique: dict[Identity, Candidate] = {}

    def selections(
        pending: tuple[Contract, ...], chosen: dict[Contract, Production],
    ) -> Iterator[dict[Contract, Production]]:
        if not pending:
            yield chosen
            return
        operation, *rest = pending
        if operation in chosen:
            yield from selections(tuple(rest), chosen)
            return
        for p in operations[operation].productions:
            children = tuple(dict.fromkeys(_calls(p.body)))
            yield from selections(tuple(rest) + children, {**chosen, operation: p})

    def expand(operation: Contract, chosen: Mapping[Contract, Production]) -> Candidate:
        production = chosen[operation]
        callees = {
            child: expand(child, chosen) for child in dict.fromkeys(_calls(production.body))
        }
        identity = (operation, *_body_key(production, callees))
        if identity not in unique:
            unique[identity] = Candidate(
                operation, production, ranks[operation], MappingProxyType(callees), identity,
            )
        return unique[identity]

    roots = {}
    for request in specification.requests:
        if request.operation not in operations:
            raise SpecificationError(f"No productions for request {request.name}")
        roots[request] = tuple(dict.fromkeys(
            expand(request.operation, choice) for choice in selections((request.operation,), {})
        ))
    return CandidateSpace(
        MappingProxyType(roots), tuple(unique.values()), MappingProxyType(ranks),
    )
