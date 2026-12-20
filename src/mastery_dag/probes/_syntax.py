"""Convenience constructors for declared probe syntax operations."""

from ..spec import Apply, Contract, Expr, Format, Pack, Primitive, SpecificationError, product, unrestricted

BOOL = Format("Boolean", lambda value: type(value) is bool)
NAT = Format("natural", lambda value: type(value) is int and value >= 0)


def sequence(name, item):
    return Format(name, lambda values: isinstance(values, tuple) and all(map(item.valid, values)))


def action(name, kind, inputs, output, interpret, *, domain=unrestricted, relation=None):
    if kind != "wire" and relation is None:
        raise SpecificationError(f"Primitive {name} requires an independent effect check")
    fields = product(*inputs)
    syntax = Format(fields.name, fields.valid, fields=inputs)
    return Primitive(
        Contract(
            name, syntax, output,
            relation or (lambda args, result: output.decode(interpret(*args)) == result),
            domain, unrestricted if kind == "wire" else None,
        ),
        kind,
        lambda args: interpret(*args),
    )


def apply(primitive: Primitive, *arguments: Expr) -> Apply:
    return Apply(primitive, Pack(arguments))
