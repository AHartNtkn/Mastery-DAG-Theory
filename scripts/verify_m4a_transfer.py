#!/usr/bin/env python3
"""Verify local observation regimes, exact residuals, and Grade 4 column prices."""

from dataclasses import replace
from fractions import Fraction as F

from verify_m4a import action_occurrences, affine_profile, equal, scope, scoped, unique_replays
from verify_m4a_auto import discover, identity_contract, identity_observations, new_context
from mastery_dag import (
    Access, Acquire, Accounting, Address, Apply, Bind, Call, Choose, Contract, DEFAULT_PARAMS,
    EffortParams, For, Format, Guard, HoldingKey, Literal, Match, Miss, Operation, Primitive, Production,
    Ref, Release, Return, ScopeDictionary, ScopedEffort, Set, Storage, Tool, UnifiedEffort, Update, While,
    observe, replay, root_transfer_keys, scope_columns,
)
from mastery_dag.probes import arithmetic
from reference_grade4 import grade4_full
from mastery_dag.progressive import _scope_rows


def add_columns(context, *, row=False):
    """Decode column cases using integer arithmetic, independent of trace metadata."""
    left, right = context.argument.syntax
    width = len(left) if row else max(len(left), len(right))
    carry = 0
    seen_digit = seen_carry = False
    for j in range(width):
        digit = int(left[-j - 1]) if j < len(left) else 0
        other = right if row else int(right[-j - 1]) if j < len(right) else 0
        outgoing, result = divmod((digit * other if row else digit + other) + carry, 10)
        last = j == width - 1
        yield (context.tool, last, bool(carry), bool(result), bool(outgoing),
               not last and seen_digit and result == 0, not last and seen_carry and outgoing == 0)
        carry = outgoing
        seen_digit |= result != 0
        seen_carry |= outgoing != 0


def subtract_columns(context):
    left, right = context.argument.syntax
    width = max(len(left), len(right))
    digits = tuple(int(x) for x in reversed(left))
    corrections = {}

    def digit(j):
        return digits[j] if j < len(digits) else 0

    for j in range(width):
        corrected = j in corrections
        current = corrections.pop(j, digit(j))
        deficiency = current < (int(right[-j - 1]) if j < len(right) else 0)
        across_zero = False
        if deficiency:
            donor = j + 1
            across_zero = digit(donor) == 0
            while digit(donor) == 0:
                corrections[donor] = 9
                donor += 1
            corrections[donor] = digit(donor) - 1
        yield context.tool, j == width - 1, corrected, deficiency, across_zero


def measure_columns(effort, schema, stages, signatures, direct, lower):
    observed = effort.dictionary.observed
    practice = [
        {column for z in stage.contexts for column in signatures[z]} for stage in stages
    ]
    work, peak, hits = {}, {}, {}
    for z, replays in observed.replays[schema].items():
        trace, = replays
        actions = action_occurrences(trace)
        columns = signatures[z]
        measured = tuple(k for k in actions if k.kind == "I")
        equal("Each decoded column accounts for one measured event", len(measured), len(columns))
        if direct == 2:
            tests = tuple(k for k in actions if k.kind == "T")
            equal("Each subtraction column has one deficiency test", len(tests), len(columns))
            for iteration, test in zip(measured, tests):
                equal("Subtraction test shares the column observation", test.observations, iteration.observations)
        accounting = Accounting.from_trace(trace)
        lower_schemas = {s.schema for s in lower}
        fresh = accounting.work(lower_schemas)
        automatic = accounting.work(lower_schemas | {schema})
        peak[z] = accounting.peak(lower_schemas)
        equal("Fresh and covered column accounting", (effort.work(trace, lower),
              effort.work(trace, lower | {effort.dictionary.full[schema]})),
              ((fresh, peak[z]), (automatic, peak[z])))
        equal("Direct work removed by full coverage", fresh - automatic, direct * len(columns))
        prices, matches = [fresh, automatic], []
        for stage, seen in zip(stages, practice):
            expected = tuple(column in seen for column in columns)
            equal("Per-column transfer matches the decoded case",
                  tuple(key in effort.transfer_keys[stage] for key in measured), expected)
            if direct == 2:
                equal("Deficiency tests match exactly the same columns",
                      tuple(key in effort.transfer_keys[stage] for key in tests), expected)
            if z in stage.contexts:
                price, match = automatic, "covered"
            else:
                price = fresh - F(3, 4) * direct * sum(expected)
                match = sum(expected)
            equal("Column work and peak from independent occurrence counts",
                  effort.work(trace, lower | {stage}), (price, peak[z]))
            prices.append(price)
            matches.append(match)
        work[z], hits[z] = tuple(prices), tuple(matches)
    return work, peak, hits


def verify_grade4():
    observed = observe(grade4_full.build())
    effort, provenance = discover(observed)
    dictionary = effort.dictionary
    for operation, count, width_size, zero_size, stage_price, maximums in (
        (arithmetic.ADD, 147, 108, 115, 13, (33, F(129, 4), 33, F(57, 2))),
        (arithmetic.SUB, 107, 70, 85, 17, (48, F(93, 2), 48, F(75, 2))),
        (arithmetic.ROW, 141, 128, None, 13, (18, F(63, 4))),
    ):
        schema, = (h for h in observed.candidates if h.operation is operation)
        is_sub = operation is arithmetic.SUB
        is_row = operation is arithmetic.ROW
        lower = {s for s in dictionary.full.values() if s.schema.rank < schema.rank}

        def trip_cut(limit):
            return next(s for s in dictionary.by_schema[schema] if any(
                p.column is not None and p.column.kind == "trips" and p.column.site == scope_columns(schema)[0].site
                and p.cut == limit for p in provenance[s]
            ))

        width = trip_cut(2)
        signatures = {z: tuple(subtract_columns(z) if is_sub else add_columns(z, row=is_row))
                      for z in observed.contexts(schema)}
        equal("Width cut includes all contextual widths at most two",
              width.contexts, {z for z, columns in signatures.items() if len(columns) <= 2})
        equal("Width stage cardinality and prompted price",
              (len(width.contexts), len(signatures), effort.learn(width, lower)), (width_size, count, stage_price))
        stages = [width]
        if not is_row:
            zero_entries = {z for z, columns in signatures.items() if not any(c[3 if is_sub else 4] for c in columns)}
            zero, = (s for s in dictionary.by_schema[schema] if s.contexts == zero_entries)
            equal("Zero stage cardinality and price", (len(zero_entries), effort.learn(zero, lower)),
                  (zero_size, 25 if is_sub else 30))
            stages.extend((zero, trip_cut(4)))

        work, peak, hits = measure_columns(effort, schema, stages, signatures, 2 if is_sub else 1, lower)
        maxima = (max(row[0] for row in work.values()), *(
            max(row[i] for row in work.values()) for i in range(2, len(stages) + 2)
        ))
        equal("All-entry decoded maxima", maxima, maximums)
        full = dictionary.full[schema]
        equal("Full certification agrees with all-entry maxima", (
            effort.learn(full, lower), *(effort.learn(full, lower | {s}) for s in stages),
        ), maximums)
        if is_row:
            continue

        request, = (q for q in observed.target_runs if q.tool is Tool.PAPER and q.operation is operation)
        paper = tuple(trace.attempts[0].context for (trace,) in observed.target_runs[request])
        equal("Paper widths", tuple(len(signatures[z]) for z in paper), (2, 2, 3, 3, 5, 7))
        expected = (
            (12, 17, 24, 28, 36, 48), (8, 13, 18, 22, 26, 34),
            (8, 13, F(45, 2), 25, F(69, 2), F(93, 2)), (8, 17, 24, 28, 36, 48),
        ) if is_sub else (
            (10, 13, 17, 17, 25, 33), (8, 11, 14, 14, 20, 26),
            (8, 11, F(31, 2), F(65, 4), F(47, 2), F(129, 4)), (8, 13, 17, 17, F(97, 4), 33),
        )
        equal("Paper price vectors", tuple(zip(*(work[z][:4] for z in paper))), expected)
        equal("Paper width hits", tuple(hits[z][0] for z in paper),
              ("covered", "covered", *((1, 2, 1, 1) if is_sub else (2, 1, 2, 1))))
        equal("Paper peaks", tuple(peak[z] for z in paper), (1,) * 6 if is_sub else (1, 2, 2, 2, 2, 2))
        equal("Last paper input attains the maxima", (work[paper[-1]][0], *work[paper[-1]][2:]), maxima)
        practice = set().union(*(set(signatures[z]) for z in paper[:2]))
        reps = tuple(next(iter(observed.replays[schema][z])) for z in paper)
        keys = set().union(*(root_transfer_keys(trace) for trace in reps[:2]))
        matches = tuple(sum(k.kind == "I" and k in keys for k in action_occurrences(trace)) for trace in reps[2:])
        equal("Two paper examples give the decoded wider hits",
              matches, tuple(sum(c in practice for c in signatures[z]) for z in paper[2:]))
        equal("Two paper examples only", matches, (1, 2, 1, 1) if is_sub else (1, 1, 2, 0))

        practice_keys = effort.transfer_keys[width]
        if is_sub:
            ordinary, across = (action_occurrences(trace)[0] for trace in reps[1:3])
            borrow = lambda key: next(o for o in key.observations if getattr(o, "contract", None) is arithmetic.B)
            for key, outcome in ((ordinary, False), (across, True)):
                equal("Borrow's immediate child decision", {b for _, kind, b in borrow(key).decisions if kind == "If"},
                      {outcome})
            equal("Borrow across zero is a fresh measured occurrence", (ordinary in practice_keys, across in practice_keys),
                  (True, False))
        else:
            plain, overflow = (action_occurrences(reps[i])[-1] for i in (0, 1))
            carry = next(key for key in action_occurrences(reps[2]) if key.kind == "I" and key not in practice_keys)
            returned = lambda key: next(o.fields for o in key.observations if getattr(o, "contract", None) is arithmetic.A)
            equal("Final emission distinguishes overflow even without a carry write",
                  (returned(plain)[1], returned(overflow)[1]), (("zero", False), ("nonzero", False)))
            equal("Final overflow is new to the no-carry practice replay", overflow in root_transfer_keys(reps[0]), False)
            equal("Fresh carry occurrence has a new occupied carry observation",
                  any(getattr(o, "kind", None) == "Match" and o.outcome for o in carry.observations), True)

    head = next(h for h in observed.candidates if h.operation is grade4_full.DIV)
    args = ("603", "3")
    leading_args = ("1234", "5")

    def digit_keys(inputs):
        trace, = replay(observed.space, head, new_context(head.operation, inputs))
        return action_occurrences(trace)

    def quotient_field(key):
        return next(o.fields[0] for o in key.observations if getattr(o, "contract", None) is grade4_full.DIV_DIGIT)

    internal = digit_keys(args)[1]
    leading = digit_keys(leading_args)[0]
    equal("Internal and leading quotient-zero field tags", (quotient_field(internal), quotient_field(leading)),
          (("zero", True), ("zero", False)))
    equal("Leading zero gives no practice for the internal zero", internal in digit_keys(leading_args), False)
    print("Grade 4: independent column hits and peaks agree. Width maxima Add 129/4, Subtract 93/2, Row 63/4.")


def verify_grounded_payload():
    operation = identity_contract("Grounded retrieval and procedural edit")
    x = Ref("input")
    fact = Primitive(operation, "F", lambda n: n)
    edit = Primitive(operation, "P", lambda n: n)
    observed, _ = identity_observations(operation, (
        Production(operation.name, (Bind("fact", Apply(fact, x)), Return(Apply(edit, x)))),
    ), (4, 5))
    schema, = observed.candidates
    short = scope(observed, schema, "grounding four", lambda z: z.argument.syntax == 4)
    effort = scoped(observed, short)
    first, second = tuple(unique_replays(observed, schema))
    f1, p1 = action_occurrences(first)
    f2, p2 = action_occurrences(second)
    equal("Exact fact payloads carry both formats and bindings", (f1.payload, f2.payload),
          tuple((operation.input.represent(n), operation.output.represent(n)) for n in (4, 5)))
    equal("Fact grounding differs; edit transfers across bindings", (f1 == f2, p1 == p2, p2.payload),
          (False, True, ()))
    equal("Only the edit of the new grounding is familiar", (f2 in effort.transfer_keys[short],
          p2 in effort.transfer_keys[short], effort.work(second, {short})), (False, True, (F(13, 4), 0)))


def verify_arms_and_replays():
    operation = identity_contract("Explicit exhausted-cell branch")
    x = Ref("input")
    edit = Primitive(operation, "P", lambda n: n)
    branch = Guard("cell present", lambda present: present)
    choices = Format("possible cell presence", lambda xs: isinstance(xs, tuple))
    alternatives = Primitive(Contract("Presence alternatives", operation.input, choices, lambda _, __: True),
                             "wire", lambda n: (True,) if n == 1 else (True, False))
    observed, _ = identity_observations(operation, (Production(operation.name, (
        Match(branch, Choose(Apply(alternatives, x)), (Bind("arm", Apply(edit, Literal(1))),),
              (Bind("arm", Apply(edit, Literal(1))),)),
        Bind("common", Apply(edit, Literal(1))), Return(x),
    )),), (1, 2))
    schema, = observed.candidates
    one, mixed = observed.contexts(schema)
    present, = observed.replays[schema][one]
    present_again, exhausted = observed.replays[schema][mixed]
    equal("Present transition transfers with identical edit bindings",
          action_occurrences(present), action_occurrences(present_again))
    left, common = action_occurrences(present)
    right, fresh_common = action_occurrences(exhausted)
    equal("Opposite arms have different canonical paths",
          (left.site[-3], right.site[-3]), ("then", "otherwise"))
    equal("The exhausted-cell decision also conditions the common site",
          (common.site == fresh_common.site, common == fresh_common), (True, False))
    equal("Observed branch bindings are identical",
          tuple(tuple(event.operands for event in t.attempts[0].events if event.kind == "P")
                for t in (present, present_again, exhausted)), ((1, 1),) * 3)
    stage = scope(observed, schema, "mixed replays", lambda z: z == mixed)
    for alternatives in ((present_again, exhausted), (exhausted, present_again),
                         (present_again, exhausted, present_again, exhausted)):
        varied = replace(observed, replays={schema: {one: (present,), mixed: alternatives}})
        effort = scoped(varied, stage)
        equal("Neither one-sided observation can be practiced by the mixed entry",
              effort.transfer_keys[stage], frozenset())
        equal("Unwitnessed common-site occurrence is still fresh", effort.work(present, {stage}), (3, 0))


def verify_header_and_lifetimes():
    root = identity_contract("Header and holding caller")
    child = Contract("Child supplies the cap", root.input, root.output, root.relation)
    leaf = Contract("Grandchild visible only to the child", root.input, root.output, root.relation)
    x = Ref("input")
    temp = Address(Storage("temporary", root.output, private=True), Ref("trip"))
    across_call = Address(Storage("across call", root.output, private=True))
    across_iterations = Address(Storage("running", root.output, private=True))
    edit = Primitive(root, "P", lambda n: n)
    child_edit = Primitive(child, "P", lambda n: n)
    lower = (
        Operation(child, (Production(child.name, (
            Match(Guard("large cap", lambda n: n >= 3), x, ()),
            Bind("leaf", Call(leaf, x)),
            Return(Apply(child_edit, x)),
        )),)),
        Operation(leaf, (Production(leaf.name, (
            Match(Guard("even leaf", lambda n: n % 2 == 0), x, ()), Return(x),
        )),)),
    )
    body = (
        Acquire(across_iterations, x),
        For("trip", Literal((0, 1)), Apply(edit, Call(child, x)), (
            Acquire(temp, x), Update(temp, Apply(edit, x)), Update(temp, Apply(edit, x)), Release(temp),
            Acquire(across_call, x), Bind("call", Call(leaf, Literal(2))), Release(across_call),
        )),
        Return(Access(across_iterations, "take")),
    )
    observed, _ = identity_observations(root, (Production(root.name, body),), (2, 3, 4), lower)
    schema, child_schema, _ = observed.candidates
    first, second, third = tuple(unique_replays(observed, schema))
    head1, head2, head3 = (action_occurrences(t)[0] for t in (first, second, third))
    equal("Header keys see the child's direct decision", head1 == head2, False)
    equal("Header keys exclude changes inside grandchildren", head2, head3)
    for trace in (first, second, third):
        frame, = trace.attempts
        cap_child = frame.attempts[0]
        equal("Cap child starts with a local outside record", tuple(r.role for r in cap_child.records), ("outside",))
        child_key, = root_transfer_keys(replace(trace, attempts=(cap_child,)))
        equal("A charged child edit in a caller's cap has its own key", (child_key.schema, child_key.kind),
              (child_schema, "P"))
        equal("Cap call stays in setup; measured events are in their own iteration",
              tuple((event.kind, frame.records[event.record].role) for event in frame.events
                    if event.kind in {"I", "request"}),
              (("request", "setup"), ("I", "iteration"), ("request", "iteration"),
               ("I", "iteration"), ("request", "iteration")))
        equal("Holding eligibility excludes call and iteration crossings",
              tuple((u.storage.name, u.crosses_call, u.crosses_loop) for u in frame.holdings),
              (("temporary", False, False), ("across call", True, False),
               ("temporary", False, False), ("across call", True, False), ("running", True, True)))
        holding, = (k for k in root_transfer_keys(trace) if isinstance(k, HoldingKey))
        equal("Two scratch cells share a structural key with both ordered update sites",
              (holding.updates, tuple(k.kind for k in holding.actions)),
              ((("body", 1, "body", 1), ("body", 1, "body", 2)), ("I", "P", "P")))
    stage = scope(observed, schema, "cap two", lambda z: z.argument.syntax == 2)
    effort = scoped(observed, stage)
    equal("Header mismatch leaves independent iterations familiar",
          tuple(key in effort.transfer_keys[stage] for key in action_occurrences(second)),
          (False, True, True, True, True, True, True))
    equal("Grandchild changes still alter a key in the immediate child when its own request observes them",
          root_transfer_keys(replace(third, attempts=(third.attempts[0].attempts[0],))) ==
          root_transfer_keys(replace(second, attempts=(second.attempts[0].attempts[0],))), False)


def verify_while_records():
    operation = identity_contract("While condition and independent unmeasured trip")
    truth = Format("Boolean", lambda x: type(x) is bool)
    test = Primitive(Contract("continue", truth, truth, lambda x, y: x == y), "T", lambda b: b)
    edit = Primitive(operation, "P", lambda n: n)
    x, more = Ref("input"), Ref("more")
    observed, _ = identity_observations(operation, (Production(operation.name, (
        Bind("more", Literal(True)),
        While(Apply(test, more), Literal(1), (
            For("nested", Literal((0,)), Literal(1), (Bind("edit", Apply(edit, x)),), measured=False),
            Set("more", Literal(False)),
        )),
        Return(x),
    )),), (1,))
    schema, = observed.candidates
    trace, = unique_replays(observed, schema)
    frame, = trace.attempts
    yes, iteration, nested, no = action_occurrences(trace)
    equal("While test joins its admitted trip; exit and unmeasured nested trip are separate",
          tuple(record.role for record in frame.records), ("outside", "setup", "iteration", "setup", "iteration", "exit"))
    equal("Even empty setup records retain their enclosing AST path",
          tuple(record.site for record in frame.records if record.role == "setup"),
          (("body", 1), ("body", 1, "body", 0)))
    equal("While true test and measured event share both decision observations",
          (yes.observations, tuple((o.kind, o.outcome) for o in iteration.observations)),
          (iteration.observations, (("T", True), ("While", True))))
    equal("While exit has its own Boolean record", tuple((o.kind, o.outcome) for o in no.observations),
          (("T", False), ("While", False)))
    equal("True While practice cannot pay for the false exit at the same test site", (yes.site == no.site, yes == no),
          (True, False))
    equal("Nested unmeasured body events have their own record", (nested.kind, nested.observations), ("P", ()))


def verify_discovery_and_length():
    operation = identity_contract("Silent loop regimes")
    x = Ref("input")
    options = Format("Boolean vector", lambda xs: isinstance(xs, tuple))
    vectors = {1: (False, False), 2: (False, True), 3: (True, True), 4: (True, False)}
    traversal = Primitive(Contract("Boolean vector", operation.input, options, lambda n, xs: vectors[n] == xs),
                          "wire", vectors.__getitem__)
    guard = Guard("Which silent arm", bool)
    observed, _ = identity_observations(operation, (Production(operation.name, (
        For("flag", Apply(traversal, x), Literal(2), (Match(guard, Ref("flag"), ()),)),
        Return(x),
    )),), (1, 2, 3))
    effort, provenance = discover(observed)
    schema, = observed.candidates
    columns = scope_columns(schema)
    equal("Only procedural variety separates FF/FT/TT",
          tuple(_scope_rows(observed, schema, columns, DEFAULT_PARAMS)),
          ((2, 0, 3, 1), (2, 0, 3, 2), (2, 0, 3, 1)))
    level, full = effort.dictionary.skills
    rule, = provenance[level]
    equal("Variety cut and provenance follow work", (columns[-2].kind, rule.column, rule.cut),
          ("work", columns[-1], 1))
    equal("FF and TT coalesce despite witnessing distinct keys", tuple(
        z.argument.syntax for z in observed.contexts(schema) if z in level.contexts
    ), (1, 3))
    equal("Variety prediction for observed and unobserved joint outcomes", tuple(
        rule.matches(new_context(operation, n)) for n in (1, 2, 3, 4)
    ), (True, False, True, False))
    ff, ft, tt = tuple(unique_replays(observed, schema))
    equal("FF and TT have disjoint keys, with FT exercising both",
          (root_transfer_keys(ff) & root_transfer_keys(tt), root_transfer_keys(ft)),
          (frozenset(), root_transfer_keys(ff) | root_transfer_keys(tt)))
    equal("Full label stays at the final M5 index", effort.dictionary.index[full], 1)

    counts = Format("Length-bound indices", lambda xs: isinstance(xs, tuple))
    indices = Primitive(Contract("indices", operation.input, counts, lambda n, xs: xs == tuple(range(n))),
                        "wire", lambda n: tuple(range(n)))
    observed, _ = identity_observations(operation, (Production(operation.name, (
        For("trip", Apply(indices, x), x, ()), Return(x),
    )),), (1, 2, 7))
    effort, provenance = discover(observed)
    schema, = observed.candidates
    one, two, full = effort.dictionary.skills
    length_one, length_two, length_seven = tuple(unique_replays(observed, schema))
    for trace, n in ((length_one, 1), (length_two, 2), (length_seven, 7)):
        equal("All lengths have one distinct measured key", root_transfer_keys(trace), effort.transfer_keys[one])
        equal("Uncovered repetitions cost one residual per trip", effort.work(trace, {one}),
              (1 if n == 1 else 1 + F(n, 4), 0))
        equal("Coverage alone makes every trip automatic", effort.work(trace, {full}), (1, 0))
    equal("Overlapping practice does not stack", effort.work(length_seven, {one, two}), (F(11, 4), 0))
    for skill, n in ((one, 1), (two, 2)):
        equal("Dyadic trip and work cuts coalesce in generating order",
              tuple((p.column.kind, p.cut) for p in provenance[skill]), ((("trips", 1), ("work", 2)) if n == 1 else (("trips", 2), ("trips", 4), ("work", 4))))
    for n in range(1, 18):
        varied, _ = identity_observations(operation, (Production(operation.name, (
            For("trip", Apply(indices, x), x, ()), Return(x),
        )),), range(1, n + 1))
        dictionary, cuts = discover(varied)
        p_plus_one = len(scope_columns(varied.candidates[0]))
        bound = 1 + p_plus_one * (1 + n.bit_length())
        equal("The size bound holds even before equal extensions coalesce",
              len(dictionary.dictionary.skills) <= sum(map(len, cuts.values())) <= bound, True)


def verify_eighths_and_full_identity():
    for invalid in (True, False, 0, -1, F(-1, 2), F(5, 4), 1.0, 0.25, "1/4"):
        try:
            EffortParams(procedural_residual=invalid)
        except ValueError as error:
            equal("Residual validation identifies its own parameter", "procedural_residual" in str(error), True)
        else:
            raise AssertionError(f"Accepted invalid residual {invalid!r}")
    equal("Integer residual is normalized to a Fraction", type(EffortParams(procedural_residual=1).procedural_residual),
          F)
    equal("Default residual", DEFAULT_PARAMS.procedural_residual, F(1, 4))
    observed, request = affine_profile()
    schema, = observed.candidates
    seed = scope(observed, schema, "seed zero only", lambda z: z.argument.syntax == (0, 1))
    dictionary = scoped(observed, seed).dictionary
    full = dictionary.full[schema]
    params = EffortParams(p=F(1, 2), w=F(3, 2), procedural_residual=F(1, 4))
    scoped_effort, unified = ScopedEffort(dictionary, params), UnifiedEffort(dictionary, params=params)
    trace = tuple(unique_replays(observed, schema))[-1]
    expected = (1 + F(3, 2) + 8 * (2 * F(1, 2) + 1) * F(1, 4) + F(3, 2) * F(1, 4), F(5, 4))
    equal("Independent eighths arithmetic", expected, (F(55, 8), F(5, 4)))
    equal("Scoped and unified retain exact fractional peaks and prices",
          (scoped_effort.work(trace, {seed}), unified.work(trace, {seed})), (expected, expected))
    equal("Prompted certification keeps the same exact eighths value",
          unified.prepared_work(full, trace, {seed}), F(55, 8))
    whole = ScopeDictionary(observed)
    for residual in (F(1, 4), F(1, 2), F(3, 4), F(1)):
        sensitivity = replace(params, procedural_residual=residual)
        automatic = UnifiedEffort(whole, params=sensitivity)
        stats = Accounting.from_trace(trace, params)
        equal("Full-only fresh and covered prices are invariant in eta",
              tuple(automatic.work(trace, mask) for mask in ((), (whole.full[schema],))),
              tuple((stats.work(mask), stats.peak(mask)) for mask in ((), (schema,))))
        equal("Full-only open price at every residual", automatic.solve(request, automatic.candidates).worst, F(5, 2))


def verify_peak_ties_and_miss():
    operation = identity_contract("Applicability and tied peaks")
    x = Ref("input")
    applicable = Guard("accepted input", lambda n: n < 4)
    edit = Primitive(operation, "P", lambda n: n)
    shared = Address(Storage("shared", operation.output))
    private = Address(Storage("private", operation.output, private=True))
    body = (
        Acquire(shared, x), Release(shared),
        For("trip", Literal((0, 1)), Literal(2), (
            Acquire(private, x), Bind("edit", Apply(edit, x)), Release(private),
        )),
        Match(applicable, x, (Return(x),), (Miss(),)),
    )
    observed, _ = identity_observations(operation, (
        Production("Guarded method", body, guard=applicable), Production("Fallback", (Return(x),)),
    ), (1, 2, 3, 4))
    method, = (h for h in observed.candidates if h.name == "Guarded method")
    left = scope(observed, method, "left and middle", lambda z: z.argument.syntax <= 2)
    right = scope(observed, method, "middle and right", lambda z: z.argument.syntax >= 2)
    effort = scoped(observed, left, right)
    full = effort.dictionary.full[method]
    rightmost = tuple(unique_replays(observed, method))[-1]
    equal("The fresh peak is tied across shared-only and private-only instants", {
        (instant.shared, len(instant.private_holdings))
        for instant in rightmost.instants if instant.shared + len(instant.private_holdings) == 1
    }, {(1, 0), (0, 1)})
    equal("A tied shared instant keeps the peak when both private lifetimes receive credit",
          tuple(effort.work(rightmost, selected) for selected in ((), (left,), (left, right))),
          ((8, 1), (5, 1), (4, 1)))
    miss, = replay(observed.space, method, new_context(operation, 4))
    equal("A miss has no practice keys", (miss.attempts[0].outcome, root_transfer_keys(miss)),
          ("miss", frozenset()))
    equal("Even a union covering every success needs the literal full label to discount a miss",
          tuple(effort.work(miss, selected) for selected in ((), (left, right), (full,))),
          ((8, 1), (8, 1), (4, 1)))


def main():
    verify_grounded_payload()
    verify_arms_and_replays()
    verify_header_and_lifetimes()
    verify_while_records()
    verify_discovery_and_length()
    verify_eighths_and_full_identity()
    verify_peak_ties_and_miss()
    verify_grade4()
    print("M4a transfer verification passed.")


if __name__ == "__main__":
    main()
