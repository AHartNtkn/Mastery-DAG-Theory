from dataclasses import replace
from fractions import Fraction
from itertools import combinations

from ortools.sat.python import cp_model

from mastery_dag.apex import linkage, practice, solver
from mastery_dag.c123 import c1, c2


def verify_polynomial_local_bound():
    # The target's active proper representatives and eleven incoming heads vary independently.
    # Synthetic tick donors isolate the schedule equations from synthesis and relocation.
    root = c2.Reg(0)
    module = linkage.Module("local_fixture", (c2.ins(c2.Op.STOP, root),))
    install = linkage.link((module,), entry=linkage.CodeRef(module.name))
    machine = install.machine()
    records = []

    def add(prompt, head, ticks, measure, calls=()):
        raw = c1.Incidence((prompt,), (c1.EMPTY_SLOTS,), (0,))
        keys = tuple(("step", ("shared", i if not calls or i < len(calls) else 0), None)
                     for i in range(ticks))
        records.append(practice.TraceRecord(
            raw, head, None, replace(machine.run(raw), ticks=ticks), keys, {"scope": measure},
            tuple(practice.Invocation(donor, None, i, i + 1) for i, donor in enumerate(calls)),
            machine, {}, machine.limits.ticks,
        ))
        return len(records) - 1

    def option(key, *rows):
        return solver.Schedule(key, rows, install.atoms)

    donors = tuple(f"donor {i}" for i in range(11))
    blocks = []
    for i, donor in enumerate(donors):
        blocks.append(solver.Block(i, (option(True, add(i, donor, 1, 1)),
                                       option(False, add(i, ("other", i), 2, 1)))))
    first = add(11, "target", 2, 1)
    early = add(12, "target", 6, 2)
    late = add(12, "target", 7, 4)
    last = add(13, "target", 17, 8, donors)
    blocks.append(solver.Block("target", (option(True, first, early, last),
                                          option(False, first, late, last))))
    frozen = practice.freeze(records)
    catalogue = solver.Catalogue(
        frozen, blocks, solver.Parameters(H=8, eta=Fraction(1, 3), rho=Fraction(1, 2),
                                         c=5, gamma=2, assessment_weight=2),
        link=lambda _: install,
    )

    def subsets(values):
        for n in range(len(values) + 1):
            yield from combinations(values, n)

    for faithful in (False, True):
        for bits, alternative in (((True,) * 11, True), ((True,) * 11, False),
                                  ((True,) * 7 + (False,) * 4, False)):
            search, master = solver._make_search(catalogue, faithful, cp_model)
            head = search.full["target"]
            choice = (*bits, alternative)
            active = frozenset(r for block, selected in zip(catalogue.blocks, choice, strict=True)
                               for row in block.schedules if row.key == selected for r in row.records)
            for wanted, options in zip(choice, master.switches, strict=True):
                master.model.Add(next(var for row, var in options if row.key == wanted) == 1)
            rows = search.rows(head, active & search.scope_records[head])
            incoming = tuple(solver._labels(rows.foreign))
            foreign = tuple(sum(1 << label for label in mask) for mask in subsets(incoming))
            best = search.infinity
            for proper in subsets(rows.local):
                cost = len(proper) * search.pair
                prefix = 0
                for stage in (*proper, head):
                    if faithful and stage != head and rows.load(head, prefix | rows.foreign) <= search.ceiling:
                        break
                    prices = [rows.charge(stage, load) + search.pair * held.bit_count()
                              for held in foreign
                              if (load := rows.load(stage, prefix | held)) <= search.ceiling]
                    if not prices:
                        break
                    cost += min(prices)
                    prefix |= 1 << stage
                else:
                    best = min(best, cost)
            cp = cp_model.CpSolver()
            value = master.minimum(cp, cp_model, lambda: None)
            if best == search.infinity:
                assert value is None
            else:
                assert value is not None and master.local_bounds(cp, search)[head] == best


    timed = solver.solve(catalogue, time_limit=0.3)
    assert timed.status in {"FEASIBLE", "OPTIMAL"} and timed.design is not None
    assert timed.lower_bound <= timed.design.objective
    solver.verify(catalogue, timed.design)
    interrupted = solver.solve(catalogue, time_limit=1e-9, incumbent=timed.design)
    assert interrupted.status in {"FEASIBLE", "OPTIMAL"}
    assert interrupted.objective <= timed.objective
    assert interrupted.lower_bound <= interrupted.objective
    solver.verify(catalogue, interrupted.design)

    # A sizable fixed image cost makes an interrupted order proof unnecessary.
    priced = replace(catalogue, parameters=replace(catalogue.parameters, kappa=1000))
    gap = Fraction(1, 100)
    near = solver.solve(priced, relative_gap=gap)
    assert near.design is not None
    assert 0 <= near.objective - near.lower_bound <= gap * near.objective
    assert near.status == ("OPTIMAL" if near.objective == near.lower_bound else "FEASIBLE")
    solver.verify(priced, near.design)

    wide = replace(priced, parameters=replace(priced.parameters, kappa=2**62 + 1))
    incumbent = solver.certify(wide, near.design.schedules, near.design.stages, near.design.covers)
    near_wide = solver.solve(wide, incumbent=incumbent, relative_gap=gap)
    assert 0 <= near_wide.objective - near_wide.lower_bound <= gap * near_wide.objective
    solver.verify(wide, near_wide.design)

    early = solver.solve(priced, incumbent=near.design, relative_gap=1)
    assert early.status == "FEASIBLE" and early.lower_bound == 0
    solver.verify(priced, early.design)

    def expired_compile():
        raise solver._SearchExpired()

    _, eager = solver._make_search(catalogue, False, cp_model)
    _, deferred = solver._make_search(catalogue, False, cp_model, compile_check=expired_compile)
    assert eager.lazy.keys() < deferred.lazy.keys()
    for master in (eager, deferred):
        for block in master.switches:
            master.model.Add(next(var for row, var in block if row.key is True) == 1)
    cp = cp_model.CpSolver()
    assert deferred.minimum(cp, cp_model, lambda: None) == eager.minimum(cp, cp_model, lambda: None)


if __name__ == "__main__":
    verify_polynomial_local_bound()
