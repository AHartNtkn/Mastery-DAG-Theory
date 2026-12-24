"""Adversarial verification cases for Apex's checked C2 calls."""

from dataclasses import replace

from mastery_dag.apex import discovery, practice
from mastery_dag.apex.linkage import CodeRef, Module, link
from mastery_dag.c123 import c1, c2


def verify_calls():
    O, R, L, I = c2.Op, c2.Reg, c2.Lit, c2.ins
    root = CodeRef("driver")
    continuation = R(c2.DATA_WORDS - 1)
    result = R(0)
    raw = c1.Incidence((6, 7), ((1, *c1.EMPTY_SLOTS[1:]), c1.EMPTY_SLOTS), (0,))
    answer = c1.Incidence((7,), (c1.EMPTY_SLOTS,), (0,))

    def accepts(binding, submitted):
        return binding == raw and submitted == answer

    def call(name, offset=0):
        return I(O.CALL, continuation, CodeRef(name, offset))

    ret = I(O.RETURN, continuation)
    stop = I(O.STOP, result)
    leaf = Module("leaf", (
        I(O.FOLLOW, R(1), result, 0), I(O.READ, R(1), R(1)), I(O.ALLOC, result, R(1)), ret,
    ))
    parent = Module("parent", (
        I(O.COPY, R(14), continuation), call(leaf.name), I(O.COPY, continuation, R(14)), ret,
    ))
    build = (I(O.ALLOC, result, L(6)), I(O.ALLOC, R(1), L(7)), I(O.LINK, result, 0, R(1)))

    def installed(outer, *children):
        return link((Module(root.module, outer), *children), entry=root)

    def verify(outer, *children):
        image = installed(outer, *children)
        contracts = {module.name: practice.CallContract(module, accepts) for module in children}
        factors = practice.checked_factors(image, contracts)
        replay, calls = factors.verify(raw)
        assert replay.submission == answer
        for _ in range(2):
            meter, uncollected = factors.verify(raw, collect=False)
            assert meter == replace(replay, trace=(), final_paper=None) and not uncollected
        return image, calls

    def expected(image, name, start, stop):
        extraction = discovery.infer_head(
            image.image, raw, entry=image.addresses[CodeRef(name)], callable_entry=True,
        )
        return practice.Invocation(extraction.head, extraction.binding(raw), start, stop)

    image, calls = verify((call(parent.name), stop), parent, leaf)
    assert calls == (expected(image, leaf.name, 2, 7), expected(image, parent.name, 0, 9))

    inactive = Module("inactive", (I(O.FAIL),))
    inactive_entry = CodeRef(inactive.name)
    router = discovery.dispatch_module("router", ((raw.labels[0], root), (8, inactive_entry)))
    routed = link((*image.modules.values(), router, inactive), entry=CodeRef(router.name),
                  entries=(root, inactive_entry), router=(router.name,))
    contracts = {module.name: practice.CallContract(module, accepts) for module in (parent, leaf)}
    checker = practice.checked_factors(routed, contracts, public_entries=(root,))
    outer_head = discovery.infer_head(
        routed.image, raw, entry=routed.addresses[CodeRef(parent.name)], callable_entry=True,
    )
    record = practice.capture(routed.machine(), raw, head=outer_head.head,
                              binding=outer_head.binding(raw), accepts=accepts, factors=checker)
    assert len(record.invocations) == 1
    assert record.invocations[0].head == calls[0].head
    assert record.invocations[0].binding == calls[0].binding

    image, calls = verify((*build, call(leaf.name), stop), leaf)
    assert calls == (expected(image, leaf.name, 3, 8),)

    modules = [leaf]
    for i in range(5):
        saved_pc, live = R(14 - 2 * i), R(13 - 2 * i)
        modules.append(Module(f"level-{i}", (
            I(O.COPY, saved_pc, continuation), I(O.COPY, live, result),
            call(modules[-1].name),
            I(O.FOLLOW, R(2), live, 0), I(O.READ, R(2), R(2)), I(O.READ, R(3), result),
            I(O.EQ, R(2), R(3), 8), I(O.FAIL), I(O.COPY, continuation, saved_pc), ret,
        )))
    outer = (call(modules[-1].name), stop)
    image, calls = verify(outer, *modules)
    assert len(calls) == len(modules)
    assert all(call == expected(image, module.name, call.start, call.stop)
               for call, module in zip(calls, modules))
    assert all(inner.stop < outer.stop and outer.start < inner.start
               for inner, outer in zip(calls, calls[1:]))

    def rejects(image, contracts, reason):
        bare = image.machine().run(raw, submission=True)
        assert bare.reason is None, bare.reason
        for collect in (True, False):
            try:
                practice.checked_factors(image, contracts).verify(raw, collect=collect)
            except ValueError as error:
                assert reason in str(error), error
            else:
                raise AssertionError(f"accepted invalid invocation: {reason}")

    def reject(reason, body, outer=None, *, registered=None, law=accepts, tables=()):
        actual = Module(leaf.name, body, tables)
        image = installed(outer if outer is not None else (call(leaf.name), stop), actual)
        rejects(image, {leaf.name: practice.CallContract(registered or actual, law)}, reason)

    literal = I(O.ALLOC, result, L(7))
    reject("body", (literal, ret), registered=leaf)
    reject("entry", (I(O.FAIL), literal, ret), (call(leaf.name, 1), stop))
    reject("domain or result law", leaf.code, law=lambda binding, result: False)
    reject("domain or result law", (I(O.ALLOC, result, L(8)), ret))
    reject("hidden scratch", (I(O.ALLOC, result, R(1)), ret),
           (I(O.COPY, R(1), L(7)), call(leaf.name), stop))
    reject("envelope tag", (I(O.READ, R(1), result), literal, ret))
    reject("mutated borrowed paper", (I(O.RELABEL, result, L(6)), literal, ret),
           (*build, call(leaf.name), stop))
    reject("borrowed root", (I(O.FOLLOW, result, result, 0), ret),
           (*build, call(leaf.name), stop))
    reject("borrowed descendant", (I(O.COPY, R(2), result), literal, I(O.LINK, result, 0, R(2)), ret),
           (*build, call(leaf.name), stop))
    reject("unclosed", (literal, stop))
    reject("escaped activation", (literal, I(O.JUMP, CodeRef(root.module, 1))))
    reject("unpaired", (literal, I(O.COPY, R(2), continuation), I(O.RETURN, R(2))))

    for register in (R(5), R(6)):
        changed = Module(leaf.name, (
            I(O.EQ, result, L(None), 2), I(O.JUMP, 3), I(O.COPY, register, L(0)), *leaf.code,
        ))
        children = (changed, *modules[1:])
        rejects(installed(outer, *children),
                {module.name: practice.CallContract(module, accepts) for module in children},
                "hidden scratch")

    reject("probe miss", (
        I(O.COPY, R(1), L(7)), I(O.PROBE, 0, R(1), L(7), R(2), R(3)), literal, ret,
    ), tables=(c2.Table(6, 6, (((6, 6),),)),))
    print("G1 checked calls: 3 positives, 14 invalid invocations and 1 probe miss rejected")


if __name__ == "__main__":
    verify_calls()
