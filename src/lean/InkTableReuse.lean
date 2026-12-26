import InkMachine

/-! Zero-demand reuse of local inference tables at fixed mastery. -/

set_option autoImplicit false

namespace Ink

variable {limits : Limits}

private theorem turn_injective (index : Nat) {first second : Row limits}
    (same : turn index first = turn index second) : first = second := by
  simpa only [turn, exchange_twice, Prod.eta] using congrArg (turn index) same

private theorem zero_assembly_source {known : Code limits → Prop} {width cost : Nat}
    {rows : List (Row limits)} (built : Assembly known width rows cost) (zero : cost = 0) :
    rows.Nodup ∧ ∃ source : Table limits, source.inputs.length = width ∧
      known (.inferAt source .stop) ∧ ∃ moves : List Nat,
        (moves.foldl (fun items index => items.map (turn index)) source.rows).Perm rows := by
  induction built with
  | raw => contradiction
  | trained table size seen =>
    refine ⟨table.proper.1.imp ?_, table, size, seen, [], List.Perm.refl _⟩
    intro first second less same
    subst second
    exact List.lt_irrefl _ less
  | join => omega
  | reorder _ perm ih =>
    obtain ⟨distinct, source, size, seen, moves, aligned⟩ := ih zero
    exact ⟨perm.nodup distinct, source, size, seen, moves, aligned.trans perm⟩
  | swap _ index ih =>
    obtain ⟨distinct, source, size, seen, moves, aligned⟩ := ih zero
    refine ⟨?_, source, size, seen, moves ++ [index], ?_⟩
    · exact List.pairwise_map.mpr (distinct.imp fun different same =>
        different (turn_injective index same))
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact aligned.map (turn index)
  | dedup _ distinct same ih =>
    obtain ⟨priorDistinct, source, size, seen, moves, aligned⟩ := ih zero
    have perm := (List.perm_ext_iff_of_nodup distinct priorDistinct).mpr same
    exact ⟨distinct, source, size, seen, moves, aligned.trans perm.symm⟩

/-- A table has zero assembly demand exactly when one known table of equal width has
the same rows after uniform adjacent input-column swaps and a row reordering. -/
theorem table_demand_zero_iff (known : Code limits → Prop) (target : Table limits) :
    demand known (.inferAt target .stop) = 0 ↔
      ∃ source : Table limits, source.inputs.length = target.inputs.length ∧
        known (.inferAt source .stop) ∧ ∃ moves : List Nat,
          (moves.foldl (fun items index => items.map (turn index)) source.rows).Perm target.rows := by
  constructor
  · intro zero
    exact (zero_assembly_source (optimum known target.inputs.length target.rows).1 zero).2
  · rintro ⟨source, width, seen, moves, rows⟩
    rw [← relocate known source target width moves rows]
    exact demand_automatic known _ seen

end Ink
