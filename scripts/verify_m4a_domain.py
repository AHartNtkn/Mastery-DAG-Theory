#!/usr/bin/env python3
"""Reproduce the four M4a-domain experiments with exact arithmetic."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from hashlib import sha256
from itertools import chain, product
import sys

from verify_m4a import BALANCED, COMPRESSION, affine_profile, equal, word_profile
from verify_m4a_load import SETTINGS, ReplayOracle, all_orders, charge
from verify_s1 import BRING, QUOTIENT, TARGET_BOUNDS, certify_lower_bounds, fresh_cut, label, witness
from mastery_dag import (
    Accounting, Budgets, DEFAULT_PARAMS, ObjectiveWeights, ScopeDictionary, StructuralDomain,
    UnifiedEffort, check_witness_sufficiency, construct_optimal_unified_dag, derive, enumerate_candidates, observe,
    refine_domain, solve_unified_mip, synthesize_scopes, validate_unified_dag, verify_domain_certificate,
)
from mastery_dag.probes import arithmetic
from reference_grade4 import grade4_full as grade
from mastery_dag.progressive import _scope_rows, scope_columns

AFFINE_KEY = (F(111, 4), 2, 1, F(83, 4), 4, 1, (0, 4), ((0, 4),))
POOL_DIGEST = "3fd94929918710aa280017f13188cbaa495475f06162c588d3b6273b8b7b0690"
WITNESS_DIGEST = "366470ad40f55f936ba8e579b8fa7a8bdd749fd39f9ab66a8604bdc3ad1961e0"


def affine(pairs, spec=None):
    if spec is None:
        observed, _ = affine_profile()
        spec = observed.space.specification
    q, = spec.requests
    domain = StructuralDomain(spec, {q.name: map(q.input.represent, pairs)},
                              version="Affine M4a", generator="residue, trips", bounds=(5, 8))
    return domain, q.name


def rank_extensions(observed):
    labels = set()
    for h in observed.candidates:
        contexts = observed.contexts(h)
        columns = scope_columns(h)
        labels.add((h, frozenset(contexts)))
        for values in zip(*_scope_rows(observed, h, columns, DEFAULT_PARAMS)):
            ordered = sorted(set(values))
            j = 1
            while j < len(ordered):
                labels.add((h, frozenset(z for z, v in zip(contexts, values) if v <= ordered[j - 1])))
                j *= 2
    return labels


def observe_domain(domain):
    return observe(replace(domain.specification, requests=tuple(
        domain.request_profiles(domain.inputs, domain.masses).values()
    )))


def raw_cuts(observed, kind):
    dictionary, provenance = synthesize_scopes(observed)
    h, = observed.candidates
    return {
        p.cut: (p, scope) for scope, predicates in (
            (frozenset(), dictionary.dormant[h]),
            *((s.contexts, provenance[s]) for s in dictionary.skills),
        ) for p in predicates if p.column is not None and p.column.kind == kind and p.cut > 0
    }


def test_insertion(observed_grade):
    old, tag = affine((0, i) for i in (1, 4, 8))
    new, _ = affine(((0, i) for i in (1, 2, 4, 8)), old.specification)
    old_obs, new_obs = map(observe_domain, (old, new))
    rank = []
    for observation in (old_obs, new_obs):
        h, = observation.candidates
        values = sorted({row[0] for row in _scope_rows(observation, h, scope_columns(h), DEFAULT_PARAMS)})
        rank.append(tuple(values[i] for i in (0, 1)))
    equal("insertion rank cuts", rank, [(1, 4), (1, 2)])
    old_cuts, new_cuts = raw_cuts(old_obs, "trips"), raw_cuts(new_obs, "trips")
    assert tuple(old_cuts) == tuple(new_cuts) == (1, 2, 4)
    assert old_cuts[1][1] == old_cuts[2][1] and new_cuts[1][1] < new_cuts[2][1]
    old_dict, old_provenance = synthesize_scopes(old_obs)
    for schema in old_obs.candidates:
        generators = [(p, frozenset()) for p in old_dict.dormant[schema]]
        generators.extend((p, s.contexts) for s in old_dict.skills for p in old_provenance[s])
        for predicate, extension in generators:
            for z in old_obs.contexts(schema):
                assert replace(predicate, _space=new_obs.space).matches(z) == (z in extension)
    repeated, _ = affine((0, i) for i in (1, 1, 2, 4, 2, 8))
    assert repeated.digest == new.digest and tuple(repeated.masses.values()) == tuple(new.masses.values())
    assert new.ordered(reversed(new.inputs)) == new.inputs
    dup_observed = observe_domain(repeated)
    assert [(p.cut, sorted(z.argument.syntax for z in scope)) for p, scope in raw_cuts(dup_observed, "trips").values()
            ] == [(p.cut, sorted(z.argument.syntax for z in scope)) for p, scope in new_cuts.values()]

    add = arithmetic.request(arithmetic.ADD, ("12", "26"), ("47", "86"), ("312", "126"))
    for name, obs, expected in (
        ("Affine", affine_profile()[0], (2, 2, 2)),
        ("Add", observe(replace(arithmetic.build(), requests=(add,))), (5, 5, 5)),
        ("Word", word_profile()[0], (5, 5, 5)),
        ("Grade 4", observed_grade, (315, 296, 266)),
    ):
        old_labels = rank_extensions(obs)
        dictionary, _ = synthesize_scopes(obs)
        grid = {(s.schema, s.contexts) for s in dictionary.skills}
        equal(f"{name} rank/grid/intersection", (len(old_labels), len(grid), len(old_labels & grid)), expected)
        print(f"{name} rank/grid/intersection {expected}")


def exhaustive_key(effort, budgets, weights):
    oracle = ReplayOracle(effort)
    bound, = budgets.bounds_for(effort.observed).values()
    q, = effort.requests
    keys = []
    for relation, prep, covers in all_orders(effort.candidates):
        full = effort.candidates[-1]
        if any(s != full and (s, full) not in relation for s in prep):
            continue
        costs = oracle.terminal(frozenset(prep), q)
        if max(costs) > bound:
            continue
        raw = {s: oracle.raw(s, bg) for s, bg in prep.items()}
        if any(v > budgets.learn_budget for v in raw.values()) or any(
            oracle.raw(s, prep[s] - {u}) <= raw[s] for u, s in covers
        ):
            continue
        phi = sum(charge(v, oracle.reference(s), effort.params) for s, v in raw.items())
        D = sum(w * d for w, d in zip(q.masses, costs))
        ids = effort.dictionary.index
        n, r = len(prep), len(relation)
        J = weights.w_V * n + weights.w_R * r + weights.w_L * phi + weights.w_D * D
        keys.append((J, n, r, phi, D, len(covers), tuple(sorted(ids[s] for s in prep)),
                     tuple(sorted((ids[u], ids[s]) for u, s in covers))))
    return min(keys)


def test_reduction():
    domain, tag = affine(product(range(5), range(1, 9)))
    seed = tuple((tag, i) for i in range(8))
    q = domain.requests[tag]
    budgets = Budgets(11, {q: 4})
    weights = ObjectiveWeights(1, 1, 1, 1, {q: 1})
    for name, (rho, c, gamma) in zip("LNO", SETTINGS):
        params = replace(DEFAULT_PARAMS, routine_share=F(rho), comfort_load=F(c), overload_slope=F(gamma))
        full = refine_domain(domain, budgets, weights, seed=domain.inputs, params=params, optimize=False)
        result = refine_domain(domain, budgets, weights, seed=reversed(seed), params=params, optimize=False)
        rows = refine_domain(domain, budgets, weights, seed=seed, params=params, pricing="rows", optimize=False)
        assert rows.certificate.witnesses == result.certificate.witnesses == seed
        assert tuple(result.certificate.evidence.weights.values()) == (F(1, 8),) * 8
        assert all(point[1] % 8 == rep[1] for point, rep in result.certificate.evidence.cells.items())
        a, w = full.effort, result.effort
        assert tuple(len(s.contexts) for s in a.candidates) == (5, 10, 15, 20, 40)
        assert tuple(len(s.contexts) for s in w.candidates) == (1, 2, 3, 4, 8)
        for s, v in zip(a.candidates, w.candidates):
            assert a.reference_load(s) == w.reference_load(v)
            assert a._scoped.transfer_keys[s] == w._scoped.transfer_keys[v]
        assert [row.predicates for row in full.certificate.evidence.scopes] == [
            row.predicates for row in result.certificate.evidence.scopes
        ]
        for mask in range(32):
            assert a.task(0, mask) == w.task(0, mask)
            for s in range(5):
                if not mask & (1 << s):
                    assert a.learning(s, mask) == w.learning(s, mask)
        keys = []
        for run in (full, result):
            effort, b, objective = run.effort, run.budgets, run.weights
            exact = exhaustive_key(effort, b, objective)
            assert construct_optimal_unified_dag(effort, b, objective).key == exact
            for pricing in ("table", "trace"):
                solved = solve_unified_mip(effort, b, objective, full_key=True, pricing=pricing,
                                           num_workers=1, random_seed=0)
                assert solved.status == "OPTIMAL" and solved.proven_full_key and solved.key == exact
            keys.append(exact)
        assert keys[0] == keys[1]
        if name == "L":
            assert keys[0] == AFFINE_KEY
        print(f"Affine 40 -> 8 {name} exact full key {keys[0]}")


def test_refinement():
    domain, tag = affine(product(range(5), range(1, 9)))
    budgets = Budgets(11, 4)
    result = refine_domain(domain, budgets, BALANCED, seed=((tag, 0),))
    cert = result.certificate
    assert len(cert.rounds) == 2
    first, last = cert.rounds
    assert tuple(w.point for w in first.batch) == tuple((tag, i) for i in range(1, 8))
    assert first.solver_status == "OPTIMAL" and first.key[0] == 15
    assert len(first.audit.steps) == 1 and first.audit.steps[0][3:5] == (10, 31)
    assert first.audit.steps[0][-1].point == (tag, 7)
    assert first.audit.step_failures == (4,) and first.audit.splits == (0,) and not last.batch
    assert cert.key == AFFINE_KEY
    assert check_witness_sufficiency(domain, cert.seed) is None
    evidence = cert.evidence
    assert check_witness_sufficiency(domain, cert.witnesses, masses=evidence.weights) is not None
    assert verify_domain_certificate(domain, budgets, BALANCED, cert)
    keys = dict(evidence.key_witnesses)
    key = next(iter(keys))
    keys[key] = replace(keys[key], frame=999)
    weights = dict(evidence.weights)
    weights[tag, 0] += F(1, 8)
    assert check_witness_sufficiency(domain, cert.witnesses, pricing="circuits", masses=weights | {(tag, 1): F(1, 16), (tag, 2): F(1, 16)}) is None
    first_scope, *scopes = evidence.scopes
    for tampered in (replace(evidence, key_witnesses=keys), replace(evidence, weights=weights),
                     replace(evidence, scopes=(replace(first_scope, cardinality=999), *scopes))):
        assert not verify_domain_certificate(domain, budgets, BALANCED, replace(cert, evidence=tampered))
    prices = []
    for trips in ((1, 2, 3, 4, 5), (1, 2, 3, 4, 5, 8)):
        probe, _ = affine((0, n) for n in trips)
        full = refine_domain(probe, Budgets(31, 4), COMPRESSION, seed=probe.inputs)
        effort = full.effort
        assert (full.certificate.key[0], len(full.dag.vertices)) == (100, 1)
        prices.append(effort.learn(effort.candidates[-1], {effort.candidates[0]}))
    assert prices == [F(17, 2), F(43, 4)]
    print("Affine refinement 1 -> 8, lift 31 > 11, three tamper rejections, prepared price 17/2 -> 43/4")


def numeral_tuple(*values):
    return tuple(map(str, values))


def grade_extras(q):
    h = q.operation
    if h is grade.ADD and q.tool.value == "paper":
        return tuple(numeral_tuple(*p) for p in ((9999999, 9999999), (9999999, 1), (9090909, 909091)))
    if h is grade.SUB and q.tool.value == "paper":
        return tuple(numeral_tuple(*p) for p in ((1000000, 1), (9999999, 8888888), (9000000, 8999999)))
    if h is grade.QUOTIENT:
        return (*(
            numeral_tuple(d * k + r, d) for d in (11, 19, 29, 79, 89, 98, 99)
            for k in (99, 909) for r in (0, d - 1) if d * k + r <= 9999
        ), ("9999", "99"), ("9899", "99"), ("9999", "98"))
    return {
        grade.FRAC_COMPARE: ((("11", "12"), ("9", "10")), (("2", "3"), ("8", "12"))),
        grade.REDUCE: (("11", "12"), ("0", "12"), ("12", "12")),
        grade.DECIMAL_COMPARE: (("0.09", "0.1"), ("1.0", "1.00")),
        grade.DECIMAL_SUM: (("9.99", "0.01"), ("0.99", "0.99")),
        grade.UNIT_KIND: tuple(grade.UNITS),
        grade.ANGLE_CLASS: numeral_tuple(1, 89, 91, 179, 181, 359),
        grade.ANGLE_SUM: (("359", "1"), ("180", "180")),
        grade.ANGLE_PART: (("360", "1"), ("90", "90")),
        grade.TRI_ANGLES: (("89", "90", "1"), ("91", "88", "1"), ("0", "90", "90"), ("60", "60", "60")),
        grade.TRI_SIDES: (("8", "9", "17"), ("8", "9", "16"), ("8", "9", "18")),
        grade.QUAD: ((1, 0, False), (0, 1, False), (0, 2, False)),
    }.get(h, ())


def mutations(syntax):
    if isinstance(syntax, tuple):
        for i, element in enumerate(syntax):
            for changed in mutations(element):
                yield (*syntax[:i], changed, *syntax[i + 1:])
    elif isinstance(syntax, str):
        for i, char in enumerate(syntax):
            if char.isdigit():
                for digit in "0918546273":
                    yield syntax[:i] + digit + syntax[i + 1:]


def interleave(streams):
    active = list(streams)
    while active:
        remaining = []
        for stream in active:
            for value in stream:
                remaining.append(stream)
                yield value
                break
        active = remaining


def grade_inputs(q):
    baseline = tuple(v.syntax for v in q.profile)
    values = {}
    for raw in chain(baseline, grade_extras(q), interleave(map(mutations, baseline))):
        value = q.input.represent(raw)
        if q.operation.accepts(value) and (q.operation is not grade.REDUCE or int(raw[1]) <= 12):
            values.setdefault(raw, value)
            if len(values) == len(baseline) + 28:
                break
    return tuple(values.values())


def shape(raw):
    if isinstance(raw, tuple):
        return tuple(map(shape, raw))
    if isinstance(raw, str) and raw and raw[0].isdigit():
        return tuple(map(len, raw.split(".")))
    return raw


def grade_domain(spec):
    return StructuralDomain(
        spec, {q.name: grade_inputs(q) for q in spec.requests},
        classifiers={q.name: lambda value: shape(value.syntax) for q in spec.requests},
        version="M4a-domain Grade 4", generator="baseline, ordered boundary cases, round-robin 0918546273",
        bounds=("236 baseline", "28 additional per request", "Reduce denominator <= 12"),
    )


def count_contexts(effort):
    return sum(map(len, effort.observed.replays.values()))


def nested(effort):
    return {(frame.candidate, frame.context)
            for groups in effort.observed.target_runs.values() for group in groups for trace in group
            for parent in trace.frames() for frame in parent.attempts if frame.succeeded}


def key_union(effort):
    return frozenset().union(*(effort._scoped.transfer_keys[s] for s in effort.dictionary.full.values()))


def test_grade(spec, units, observed):
    domain = grade_domain(spec)
    counts = Counter(units[domain.requests[tag].operation] for tag, _ in domain.inputs)
    equal("pool digest", domain.digest, POOL_DIGEST)
    assert len(domain.inputs) == 1980 and len({(p[0], s) for p, s in domain.strata.items()}) == 205
    assert tuple(counts[i] for i in range(1, 8)) == (159, 189, 223, 283, 114, 653, 359)
    print(f"Grade 4 pool {len(domain.inputs)} inputs, 205 strata, SHA-256 {domain.digest}", flush=True)
    dictionary, _ = synthesize_scopes(observed)
    baseline = UnifiedEffort(dictionary)
    base_graph = witness(baseline)
    bounds = {q: F(TARGET_BOUNDS[q.name]) for q in spec.requests}
    budgets = Budgets(120, bounds)
    report = validate_unified_dag(baseline, base_graph, budgets)
    assert report.admissible
    assert (len(base_graph.vertices), len(base_graph.edges), len(base_graph.transitive_closure)) == (89, 111, 376)
    assert count_contexts(baseline) == 2149 and len(nested(baseline)) == 1873
    assert max(report.step_costs.values()) == 110 and report.Phi == F(4249, 2)
    certify_lower_bounds(UnifiedEffort(ScopeDictionary(observed)), baseline, bounds)
    sharp = witness(baseline, (fresh_cut(baseline, label(dictionary, QUOTIENT), 32),
                               fresh_cut(baseline, label(dictionary, BRING), 128)))
    sharp_report = validate_unified_dag(baseline, sharp, Budgets(95, bounds))
    assert sharp_report.admissible and (len(sharp.vertices), len(sharp.edges)) == (91, 113)
    seed = tuple(domain.locate(q.name, v) for q in spec.requests for v in q.profile)
    division = next(q for q in spec.requests if q.operation is grade.QUOTIENT)
    hard_case = domain.locate(division.name, division.input.represent(("9899", "99")))
    final = refine_domain(domain, budgets, BALANCED, seed=seed, candidate=base_graph, optimize=False,
                          terminal_witness=hard_case)
    cert, effort = final.certificate, final.effort
    assert len(cert.rounds) == 2 and len(cert.rounds[0].batch) == 1472
    assert len(cert.witnesses) == 1708
    counts = Counter(units[domain.requests[tag].operation] for tag, _ in cert.witnesses)
    assert tuple(counts[i] for i in range(1, 8)) == (159, 113, 223, 253, 114, 513, 333)
    digest = sha256(repr([[v.syntax for v in q.profile] for q in effort.requests]).encode()).hexdigest()
    equal("witness digest", digest, WITNESS_DIGEST)
    print(f"Grade 4 witnesses {len(cert.witnesses)}, SHA-256 {digest}", flush=True)
    pool = final.population_effort
    assert len(pool.observed.candidates) == len(effort.observed.candidates) == 90
    assert (count_contexts(pool), count_contexts(effort)) == (18251, 17990)
    nested_pool = nested(pool)
    assert len(nested_pool) == 16076 and nested_pool == nested(effort)
    assert len(pool.candidates) == len(effort.candidates) == 399
    keys, old_keys = key_union(pool), key_union(baseline)
    assert (len(old_keys), len(keys)) == (756, 1413)
    assert Counter(k.kind for k in keys - old_keys) == {"F": 567, "T": 47, "I": 26, "P": 17}
    comparisons = tuple((row.local_id, row.ambient_id) for row in cert.evidence.scopes if row.local_id != row.ambient_id)
    assert len(comparisons) == 9
    for h in pool.observed.candidates:
        ambient_entries = pool.observed.contexts(h)
        retained_entries = effort.observed.contexts(h)
        ambient_positions = {id(z): i for i, z in enumerate(ambient_entries)}
        by_context = {z: i for i, z in enumerate(ambient_entries)}
        retained_positions = {id(z): i for i, z in enumerate(retained_entries)}
        to_ambient = {
            id(z): ambient_positions[id(z)] if id(z) in ambient_positions else by_context[z]
            for z in retained_entries
        }
        present = set(to_ambient.values())
        local_order = sorted(effort.dictionary.by_schema[h], key=lambda s: (
            len(s.contexts), tuple(sorted(retained_positions[id(z)] for z in s.contexts)),
        ))
        first = pool.dictionary.index[pool.dictionary.by_schema[h][0]]
        local_ids = {s: first + i for i, s in enumerate(local_order)}
        for population, retained in zip(pool.dictionary.by_schema[h], effort.dictionary.by_schema[h]):
            ambient_id = pool.dictionary.index[population]
            evidence = cert.evidence.scopes[ambient_id]
            assert {ambient_positions[id(z)] for z in population.contexts} & present == {
                to_ambient[id(z)] for z in retained.contexts
            }
            assert evidence.local_id == local_ids[retained]
            assert evidence.ambient_id == effort.dictionary.index[retained] == ambient_id
            assert len(population.contexts) == evidence.cardinality
            assert pool._scoped.transfer_keys[population] == effort._scoped.transfer_keys[retained]
            assert pool.reference_load(population) == effort.reference_load(retained)
    print(f"Grade 4 local to ambient IDs {comparisons}")
    references = tuple(tuple(model.reference_load(label(model.dictionary, h)) for h in (QUOTIENT, BRING))
                       for model in (baseline, pool))
    equal("Grade 4 quotient and bring-down references", references, ((78, 88), (183, 359)))

    audit = cert.rounds[0].audit
    assert not audit.undefined and audit.closure_valid and not audit.missing_culmination
    assert all(pool.candidates[choices[0]] == pool.dictionary.full[dictionary.skills[old].schema]
               for old, choices in audit.labels)
    equal("Grade 4 full reference increases", sum(
        pool.reference_load(pool.dictionary.full[h]) > baseline.reference_load(dictionary.full[h])
        for h in pool.observed.candidates
    ), 32)
    equal("Grade 4 transported increases, failures, peak, and charges", (
        sum(new > old for _, _, _, old, new, *_ in audit.steps),
        sum(new > old for _, old, new, _, _ in audit.tasks),
        len(audit.step_failures), len({point[0] for point, *_ in audit.input_failures}),
        max(row[4] for row in audit.steps), sum(row[6] for row in audit.steps),
    ), (31, 23, 4, 11, 369, F(6445, 2)))
    edge_names = {(pool.candidates[u].schema.name, pool.candidates[s].schema.name) for u, s in audit.unsupported}
    assert ("Shift and sum partial products", "Scale both fraction fields") in edge_names
    mean = F(7094053821157, 7317500400)
    assert sum(row[-1] for row in audit.tasks) == mean
    assert cert.final_audit is not None
    assert all(old == new and old_mean == new_mean for _, old, new, old_mean, new_mean in cert.final_audit.tasks)
    assert cert.final_audit.unsupported == audit.unsupported
    id_map = {old: choices[0] for old, choices in audit.labels}
    transported = type(base_graph)(effort.dictionary, (effort.candidates[i] for i in id_map.values()), (
        (effort.candidates[id_map[dictionary.index[u]]], effort.candidates[id_map[dictionary.index[s]]])
        for u, s in base_graph.edges
    ))
    refined = validate_unified_dag(effort, transported, final.budgets)
    assert {effort.dictionary.index[s]: cost for s, cost in refined.learning_charges.items()} == {
        row[0]: row[6] for row in audit.steps
    }
    assert {(effort.dictionary.index[d.edge[0]], effort.dictionary.index[d.edge[1]])
            for d in refined.unsupported_covers} == set(audit.unsupported)
    assert tuple(s.coordinates for s in refined.task_solutions.values()) == tuple((r[2], r[4]) for r in audit.tasks)

    impossible = []
    automatic = pool.observed.candidates
    for q, groups in pool.observed.target_runs.items():
        for value, traces in zip(q.profile, groups):
            cost = min((Accounting.from_trace(t).work(automatic) for t in traces if t.answer is not None),
                       default=float("inf"))
            if cost > F(TARGET_BOUNDS[q.name]):
                impossible.append((q.name, value.syntax, cost))
    assert (len(impossible), len({q for q, _, _ in impossible})) == (59, 11)
    q = next(q for q in pool.requests if q.operation is grade.QUOTIENT)
    raw = q.input.represent(("9899", "99"))
    unrestricted = enumerate_candidates(pool.observed.space.specification)
    routes = {}
    for trace in derive(unrestricted, q, raw):
        if trace.answer is not None:
            a = Accounting.from_trace(trace)
            routes[trace.attempts[-1].candidate.name] = (
                a.N, a.J, a.S, a.W, a.R, a.peak(unrestricted.candidates), a.work(unrestricted.candidates),
            )
    assert routes == {"Use long division": (112, 89, 52, 104, 104, 1, 360),
                      "Accumulate place-valued partial quotients": (131, 103, 62, 117, 117, 2, 419)}
    assert cert.solver_status == "INFEASIBLE"
    assert cert.infeasibility.minimum == 360 > cert.infeasibility.bound == F(47, 2)
    assert len(cert.infeasibility.routes) == 2
    assert dict(cert.infeasibility.routes) == {name: row[-1] for name, row in routes.items()}
    assert (q.name, raw.syntax, 360) in impossible and raw in next(r.profile for r in effort.requests if r.name == q.name)
    print(f"Grade 4 peak 110 -> 369, L 4249/2 -> 6445/2, pool mean {mean}")
    print("Grade 4 infeasibility: 59 inputs in 11 requests, 9899/99 costs 360 or 419 against 47/2")


if __name__ == "__main__":
    if "--affine" in sys.argv:
        test_reduction()
        test_refinement()
    else:
        spec, units = grade.build_with_units()
        observed = observe(spec)
        test_insertion(observed)
        test_reduction()
        test_refinement()
        test_grade(spec, units, observed)
