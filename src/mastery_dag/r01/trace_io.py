"""Deterministic JSON for experiment artifacts, sharing repeated literal terms."""

from dataclasses import fields, is_dataclass
import json

from .model import Atom, Term, Tree
from .primitive import Action, Edge, Handle, Read, Vertex, Wire
from .replay import Certificate


def dumps(value):
    ids = {}
    terms = []

    def node(obj):
        if isinstance(obj, Term):
            if obj not in ids:
                entry = [obj.kind, obj.symbol, obj.sort, [node(t)[1] for t in obj.args]]
                ids[obj] = len(terms)
                terms.append(entry)
            return ["t", ids[obj]]
        if isinstance(obj, tuple):
            return ["tuple", [node(x) for x in obj]]
        if is_dataclass(obj):
            return [type(obj).__name__, [node(getattr(obj, f.name)) for f in fields(obj) if f.init]]
        return obj

    items = node(value)
    return json.dumps({"terms": terms, "data": items}, ensure_ascii=False, separators=(",", ":"))


def loads(text):
    from .skills import Skill
    from .sleep import Site

    tags = {cls.__name__: cls for cls in
            (Action, Atom, Certificate, Edge, Handle, Read, Site, Skill, Tree, Vertex, Wire)}
    data = json.loads(text)
    terms = []
    for kind, symbol, sort, args in data["terms"]:
        terms.append(Term(kind, symbol, sort, tuple(terms[i] for i in args)))

    def node(obj):
        if not isinstance(obj, list):
            return obj
        tag, value = obj
        if tag == "t":
            return terms[value]
        if tag == "tuple":
            return tuple(map(node, value))
        return tags[tag](*map(node, value))

    return node(data["data"])
