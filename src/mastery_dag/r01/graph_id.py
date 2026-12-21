"""Canonical typed serialization of an open literal graph."""

from dataclasses import fields, is_dataclass
from functools import cache
from itertools import groupby, permutations, product

from .model import Term
from .primitive import Handle, Read, Wire, require
from .skills import Substitution, port_resource


def typed(value):
    if isinstance(value, tuple):
        return "tuple", tuple(map(typed, value))
    if is_dataclass(value):
        return type(value).__name__, tuple(typed(getattr(value, f.name))
                                          for f in fields(value) if f.compare)
    return type(value).__name__, value


def ordered_indices(keys):
    """Only equal typed labels can permute in a least serialization."""
    groups = [tuple(items) for _, items in groupby(sorted(range(len(keys)), key=keys.__getitem__),
                                                   key=keys.__getitem__)]
    for choice in product(*(permutations(group) for group in groups)):
        yield tuple(i for group in choice for i in group)


def resource_id(obj):
    return (-1, obj.id) if isinstance(obj, Handle) else (-2, obj.symbol)


def resources_and_wires(value):
    if isinstance(value, Wire):
        yield value
    elif isinstance(value, Handle) or isinstance(value, Term) and value.kind == "name":
        yield resource_id(value)
    elif isinstance(value, Term):
        if value.kind == "ptr":
            yield -1, value.symbol
        yield from resources_and_wires(value.args)
    elif isinstance(value, Read):
        yield resource_id(value.handle)
        if value.kind == "name":
            yield -2, value.label
    elif isinstance(value, tuple):
        for item in value:
            yield from resources_and_wires(item)
    elif is_dataclass(value):
        for f in fields(value):
            yield from resources_and_wires(getattr(value, f.name))


def is_resource(obj):
    return isinstance(obj, Handle) or isinstance(obj, Term) and obj.kind == "name"


@cache
def law_key(law):
    return law.canonical()


def graph_key(skill, theory, *, mark=None):
    """Minimize over typed renamings and topological numberings.

    Marking an output wire distinguishes an export without changing the graph.
    Factoring and replay order belong to the plan, outside the open graph ID.
    """
    origins = {}
    for i, (_, outputs) in enumerate(skill.steps):
        for obj in filter(is_resource, outputs):
            origins.setdefault(resource_id(obj), i)
    predecessors = []
    for i, (action, outputs) in enumerate(skill.steps):
        deps = {item.event if isinstance(item, Wire) else origins.get(item, -1)
                for item in resources_and_wires((action, outputs))}
        predecessors.append(frozenset(j for j in deps if j >= 0 and j != i))

    def steps(mapping, pending, done, counts):
        if not pending:
            return (), typed(mapping.map(mark))
        options = []
        for i in pending:
            if predecessors[i] - done:
                continue
            action, outputs = skill.steps[i]
            next_mapping = Substitution()
            next_mapping.handles = mapping.handles.copy()
            next_mapping.names = mapping.names.copy()
            next_mapping.wires = mapping.wires.copy()
            next_mapping.set_slots(mapping.slots)
            n_handles, n_names = counts
            for obj in filter(is_resource, outputs):
                if isinstance(obj, Handle) and obj.id not in next_mapping.handles:
                    next_mapping.handles[obj.id] = Handle(n_handles, obj.type)
                    n_handles += 1
                if isinstance(obj, Term) and obj.symbol not in next_mapping.names:
                    next_mapping.names[obj.symbol] = Term("name", n_names, obj.sort)
                    n_names += 1
            args = next_mapping.map(action.args)
            if action.op == "law":
                law_id, bindings, receipts = args
                key, order, premise_keys, _ = law_key(theory.laws[law_id])
                by_symbol = dict(zip((v.symbol for v in theory.laws[law_id].universals), bindings))
                args = (key, law_id, tuple(by_symbol[s] for s in order),
                        tuple(w for _, w in sorted(zip(premise_keys, receipts), key=lambda p: p[0])))
            prefix = typed((action.op, args, next_mapping.map(outputs), i in skill.probes))
            for j in range(len(outputs)):
                next_mapping.wires[Wire(i, j)] = Wire(len(done), j)
            options.append((prefix, i, next_mapping, (n_handles, n_names)))
        require(bool(options), "open graph contains a dependency cycle")
        least = min(row[0] for row in options)
        tails = [steps(m, tuple(j for j in pending if j != i), done | {i}, ns)
                 for prefix, i, m, ns in options if prefix == least]
        tail, export = min(tails)
        return (least, *tail), export

    keys = []
    for port_order in ordered_indices(skill.ports):
        ports = tuple(skill.ports[i] for i in port_order)
        mapping = Substitution(tuple((port_resource(old, skill.ports), port_resource(new, ports))
                                     for new, old in enumerate(port_order)))
        slots = tuple((sort, tuple(sorted(mapping.support(support)))) for sort, support in skill.slots)
        for slot_order in ordered_indices(slots):
            mapping.set_slots({old: Term("slot", new, slots[old][0])
                               for new, old in enumerate(slot_order)})
            imports = tuple(typed(mapping.map(a)) for a in skill.imports)
            for import_order in ordered_indices(imports):
                mapping.wires = {Wire(-1, old): Wire(-1, new) for new, old in enumerate(import_order)}
                keys.append((ports, tuple(slots[i] for i in slot_order),
                             tuple(imports[i] for i in import_order),
                             *steps(mapping, tuple(range(len(skill.steps))), frozenset(), (0, 0))))
    return min(keys)
