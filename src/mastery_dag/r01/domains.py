"""R0 §4 presentations and R1b §1 samples. Wake never imports this module."""

from .model import (
    Atom, Constructor, Format, Law, Presentation, PublicType, Representation,
    Request, Term, Test, Theory, Tree, conjunction, eq, fun, var,
)


def chain(labels, end):
    tree = Tree("node", end)
    for label in reversed(labels):
        tree = Tree("node", label, (tree,))
    return tree


def words():
    sort, word = "group", "word"

    def mul(x, y):
        return fun("mul", sort, x, y)

    def inv(x):
        return fun("inv", sort, x)

    x, y, z = (var(s, sort) for s in "xyz")
    e, a, b = (fun(s, sort) for s in "eab")
    theory = Theory((sort,), {"mul": ((sort, sort), sort), "inv": ((sort,), sort),
                              **{s: ((), sort) for s in "eab"}}, {}, (
        Law("associativity", (x, y, z), (), (), (eq(mul(mul(x, y), z), mul(x, mul(y, z))),)),
        Law("right identity", (x,), (), (), (eq(mul(x, e), x),)),
        Law("right inverse", (x,), (), (), (eq(mul(x, inv(x)), e),)),
    ))
    letters = dict(zip("aAbB", (a, inv(a), b, inv(b))))
    repr_ = Representation({word: PublicType(sort)}, {
        "empty": Constructor("empty", word, (), e),
        **{s: Constructor(s, word, (word,), mul(t, Term("child", 0, sort)))
           for s, t in letters.items()},
    })
    reduced = Format(word, tuple(conjunction(Test("label", label=s),
                                             Test("label", (0,), s.swapcase()))
                                 for s in letters))
    request = Request((), (("x", Format(word)),), (("y", reduced),), (),
                      (eq(var("x", sort), var("y", sort)),))
    train = tuple((s, request, (chain(s, "empty"),)) for s in ("aA", "aAb", "bBa"))
    return Presentation(theory, repr_, (request,)), train, (
        "aAaAb", request, (chain("aAaAb", "empty"),))


def decimal():
    sort, word, tail = "N", "word", "tail"
    zero, one = (fun(s, sort) for s in ("0", "1"))

    def add(x, y):
        return fun("+", sort, x, y)

    def mul(x, y):
        return fun("*", sort, x, y)

    numbers = [zero, one]
    for _ in range(2, 11):
        numbers.append(add(numbers[-1], one))
    x, y, z = (var(s, sort) for s in "xyz")
    laws = []
    for op, identity, label in ((add, zero, "add"), (mul, one, "multiply")):
        laws.extend((
            Law(label + " identity", (x,), (), (), (eq(op(x, identity), x),)),
            Law(label + " commutativity", (x, y), (), (), (eq(op(x, y), op(y, x)),)),
            Law(label + " associativity", (x, y, z), (), (),
                (eq(op(op(x, y), z), op(x, op(y, z))),)),
        ))
    laws.extend((
        Law("absorption", (x,), (), (), (eq(mul(x, zero), zero),)),
        Law("distribution", (x, y, z), (), (),
            (eq(mul(x, add(y, z)), add(mul(x, y), mul(x, z))),)),
    ))
    theory = Theory((sort,), {"0": ((), sort), "1": ((), sort),
                              "+": ((sort, sort), sort), "*": ((sort, sort), sort)}, {}, tuple(laws))
    hole = Term("hole", 0, sort)
    constructors = {"empty": Constructor("empty", tail, (), hole)}
    for digit, n in enumerate(numbers[:10]):
        first, rest = f"first{digit}", f"digit{digit}"
        constructors[first] = Constructor(first, word, (tail,), Term("child", 0, sort, (n,)))
        constructors[rest] = Constructor(rest, tail, (tail,),
                                        Term("child", 0, sort, (add(mul(numbers[10], hole), n),)))
    repr_ = Representation({word: PublicType(sort), tail: PublicType(sort, sort)}, constructors)
    canonical = Format(word, (conjunction(Test("label", label="first0"),
                                          Test("not", children=(Test("label", (0,), "empty"),))),))
    request = Request((), (("x", Format(word)), ("y", Format(word))), (("z", canonical),),
                      (), (eq(add(x, y), z),))

    def example(left):
        return (left + "+1", request,
                (chain(["first" + left[0], *("digit" + d for d in left[1:])], "empty"),
                 chain(["first1"], "empty")))

    return Presentation(theory, repr_, (request,)), (example("29"), example("39")), example("199")


def geometry():
    point, length, circle = "point", "length", "circle"

    def d(x, y):
        return fun("d", length, x, y)

    def c(x, p):
        return fun("c", circle, x, p)

    def add(x, y):
        return fun("+", length, x, y)

    def atom(predicate, *args):
        return Atom(predicate, args)

    x, y, p, q, z, w = (var(s, point) for s in ("x", "y", "p", "q", "z", "w"))
    r, s = (var(t, length) for t in ("r", "s"))
    k, l = (var(t, circle) for t in ("k", "l"))
    a, b, h = d(x, y), d(x, p), d(y, q)
    zero = fun("0", length)
    laws = (
        Law("distance symmetry", (x, y), (), (), (eq(a, d(y, x)),)),
        Law("separation", (x, y), (atom("D", x, y),), (), (atom("<", zero, a),)),
        Law("increment", (r, s), (atom("<", zero, s),), (), (atom("<", r, add(r, s)),)),
        Law("crossing", (x, y, p, q),
            (atom("<", a, add(b, h)), atom("<", b, add(a, h)), atom("<", h, add(a, b))),
            (), (atom("Cross", c(x, p), c(y, q)),)),
        Law("intersection", (k, l), (atom("Cross", k, l),), (z,),
            (atom("O", z, k), atom("O", z, l))),
        Law("radius", (x, p, z), (atom("O", z, c(x, p)),), (), (eq(d(x, z), d(x, p)),)),
        Law("converse separation", (x, y), (atom("<", zero, a),), (), (atom("D", x, y),)),
        Law("ray", (x, y, p), (atom("D", x, y), atom("D", y, p)), (w,),
            (atom("Bet", x, y, w), atom("O", w, c(y, p)))),
    )
    theory = Theory((point, length, circle),
                    {"d": ((point, point), length), "c": ((point, point), circle),
                     "+": ((length, length), length), "0": ((), length)},
                    {"<": (length, length), "D": (point, point), "Cross": (circle, circle),
                     "O": (point, circle), "Bet": (point, point, point)}, laws)
    repr_ = Representation({point: PublicType(point)}, {})
    A, B, C, E = (var(t, point) for t in "ABCE")
    goals = (eq(d(A, C), d(A, B)), eq(d(B, C), d(A, B)))
    given = (atom("D", A, B),)
    i1 = Request((A, B), (), (("C", Format(point)),), given, goals)
    transfer = Request((A, B), (), (("C", Format(point)), ("E", Format(point))), given,
                       goals + (atom("Bet", A, C, E), eq(d(C, E), d(C, B))))
    return Presentation(theory, repr_, (i1, transfer)), (
        ("I.1 #1", i1, ()), ("I.1 #2", i1, ())), ("Dependent transfer", transfer, ())


DOMAINS = {"words": words, "decimal": decimal, "geometry": geometry}
