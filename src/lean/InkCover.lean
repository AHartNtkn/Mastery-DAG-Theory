import InkTableReuse

/-! Covers for inference table assembly. -/

set_option autoImplicit false

namespace Ink

variable {limits : Limits}

/-- One group is a raw fragment or the rows of one trained table after applying
the same sequence of input-column swaps to every row. -/
inductive CoverGroup (known : Code limits → Prop) (width : Nat) : List (Row limits) → Prop where
  | raw (rows : List (Row limits)) (small : rows.length ≤ 1) : CoverGroup known width rows
  | trained (table : Table limits) (size : table.inputs.length = width)
      (seen : known (.inferAt table .stop)) (moves : List Nat) :
      CoverGroup known width (moves.foldl (fun items index => items.map (turn index)) table.rows)

/-- A nonempty list of admissible groups whose union is exactly the target's row set.
Groups may overlap. -/
def TableCover (known : Code limits → Prop) (target : Table limits)
    (groups : List (List (Row limits))) : Prop :=
  groups ≠ [] ∧
  (∀ group ∈ groups, CoverGroup known target.inputs.length group) ∧
  (∀ row, row ∈ target.rows ↔ row ∈ groups.flatten)

variable {known : Code limits → Prop} {width cost : Nat} {rows : List (Row limits)}

private theorem CoverGroup.swap (group : CoverGroup known width rows) (index : Nat) :
    CoverGroup known width (rows.map (turn index)) := by
  cases group with
  | raw rows small => exact .raw _ (by simpa using small)
  | trained table size seen moves =>
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
      CoverGroup.trained table size seen (moves ++ [index])

private theorem assembly_groups (built : Assembly known width rows cost) :
    ∃ groups : List (List (Row limits)), groups.length = max 1 cost ∧
      (∀ group ∈ groups, CoverGroup known width group) ∧
      ∀ row, row ∈ rows ↔ row ∈ groups.flatten := by
  induction built with
  | raw rows small => exact ⟨[rows], by simp, by simpa using CoverGroup.raw rows small, by simp⟩
  | trained table size seen =>
    exact ⟨[table.rows], by simp, by simpa using CoverGroup.trained table size seen [], by simp⟩
  | join _ _ left right =>
    obtain ⟨firstGroups, firstLength, firstValid, firstMembers⟩ := left
    obtain ⟨secondGroups, secondLength, secondValid, secondMembers⟩ := right
    refine ⟨firstGroups ++ secondGroups, ?_, ?_, ?_⟩
    · simp only [List.length_append, firstLength, secondLength]
      omega
    · intro group member
      exact (List.mem_append.mp member).elim (firstValid group) (secondValid group)
    · intro row
      simp only [List.flatten_append, List.mem_append, firstMembers row, secondMembers row]
  | reorder _ perm ih =>
    obtain ⟨groups, length, valid, members⟩ := ih
    exact ⟨groups, length, valid, fun row => (perm.mem_iff).symm.trans (members row)⟩
  | swap _ index ih =>
    obtain ⟨groups, length, valid, members⟩ := ih
    refine ⟨groups.map (List.map (turn index)), by simpa using length, ?_, ?_⟩
    · intro group member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact (valid original present).swap index
    · intro row
      simp only [List.mem_map, List.mem_flatten]
      constructor
      · rintro ⟨original, present, rfl⟩
        obtain ⟨group, member, inside⟩ := List.mem_flatten.mp ((members original).mp present)
        exact ⟨group.map (turn index), ⟨group, member, rfl⟩, List.mem_map_of_mem inside⟩
      · intro present
        obtain ⟨_, member, inside⟩ := present
        obtain ⟨group, member, rfl⟩ := member
        obtain ⟨original, inside, equality⟩ := List.mem_map.mp inside
        exact ⟨original, (members original).mpr (List.mem_flatten.mpr ⟨group, member, inside⟩), equality⟩
  | dedup _ _ same ih =>
    obtain ⟨groups, length, valid, members⟩ := ih
    exact ⟨groups, length, valid, fun row => (same row).trans (members row)⟩

private theorem CoverGroup.assemble (group : CoverGroup known width rows) :
    ∃ cost, Assembly known width rows cost ∧ max 1 cost = 1 := by
  cases group with
  | raw rows small => exact ⟨1, .raw rows small, by simp⟩
  | trained table size seen moves =>
    refine ⟨0, ?_, by simp⟩
    suffices ∀ {initial : List (Row limits)}, Assembly known width initial 0 →
        Assembly known width (moves.foldl (fun items index => items.map (turn index)) initial) 0
      from this (.trained table size seen)
    induction moves with
    | nil => exact fun built => built
    | cons index rest ih => exact fun built => ih (built.swap index)

private theorem assemble_groups (groups : List (List (Row limits))) (nonempty : groups ≠ [])
    (valid : ∀ group ∈ groups, CoverGroup known width group) :
    ∃ cost, Assembly known width groups.flatten cost ∧ max 1 cost = groups.length := by
  induction groups with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨headCost, headBuilt, headCount⟩ := (valid head (by simp)).assemble
    cases tail with
    | nil => exact ⟨headCost, by simpa using headBuilt, by simpa using headCount⟩
    | cons next rest =>
      obtain ⟨tailCost, tailBuilt, tailCount⟩ := ih (by simp)
        (fun group member => valid group (List.mem_cons_of_mem head member))
      refine ⟨_, headBuilt.join tailBuilt, ?_⟩
      simp only [headCount, tailCount, List.length_cons]
      omega

/-- The minimum length of a table cover is the assembly demand with a floor of one.
For the distinction between zero and one unit of demand, see `table_demand_zero_iff`. -/
theorem tableCover_minimum (known : Code limits → Prop) (target : Table limits) :
    (∃ groups, TableCover known target groups ∧
      groups.length = max 1 (demand known (.inferAt target .stop))) ∧
    ∀ groups, TableCover known target groups →
      max 1 (demand known (.inferAt target .stop)) ≤ groups.length := by
  obtain ⟨best, lower⟩ := optimum known target.inputs.length target.rows
  constructor
  · obtain ⟨groups, length, valid, members⟩ := assembly_groups best
    refine ⟨groups, ⟨?_, valid, members⟩, length⟩
    intro empty
    subst groups
    simp only [List.length_nil] at length
    omega
  · rintro groups ⟨nonempty, valid, members⟩
    obtain ⟨cost, built, length⟩ := assemble_groups groups nonempty valid
    have distinct : target.rows.Nodup := target.proper.1.imp (by
      intro first second less equal
      subst second
      exact List.lt_irrefl _ less)
    have bound := lower cost (built.dedup distinct members)
    change max 1 (load known target.inputs.length target.rows) ≤ groups.length
    omega

/-- A demand budget with a floor of one is feasible exactly when a table cover
fits within the same budget. -/
theorem tableCover_iff_le (known : Code limits → Prop) (target : Table limits) (bound : Nat) :
    max 1 (demand known (.inferAt target .stop)) ≤ bound ↔
      ∃ groups, TableCover known target groups ∧ groups.length ≤ bound := by
  obtain ⟨⟨groups, cover, length⟩, lower⟩ := tableCover_minimum known target
  constructor
  · intro feasible
    exact ⟨groups, cover, length ▸ feasible⟩
  · rintro ⟨candidate, valid, within⟩
    exact Nat.le_trans (lower candidate valid) within

end Ink
