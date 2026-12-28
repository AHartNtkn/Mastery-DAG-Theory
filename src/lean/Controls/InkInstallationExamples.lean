import InkInstallation

/-! Installation controls for regrouped dispatches and table selection. -/

set_option autoImplicit false

namespace Ink.Control.Installation

variable {limits : Limits}

/-- The keys below a branch header are the union of its written arms' keys. -/
theorem keys_branch (field : Field limits) (cases : Cases field)
    (arms : {sample // sample ∈ cases.samples} → Term limits) :
    keys (.branch field cases arms) =
      .branch field cases arms :: (cases.samples.attach.flatMap fun sample => keys (arms sample)) := by
  simp only [keys, instructions, List.filterMap_cons, Key.ofInstruction]
  congr 1
  apply List.filterMap_flatMap

/-- Any two distinct routing headers and a common body inventory cost the
sum of their header weights and the pooled weight of the body inventory. -/
theorem paired_branch_weight
    {field₁ field₂ : Field limits} {cases₁ : Cases field₁} {cases₂ : Cases field₂}
    (arms₁ : {sample // sample ∈ cases₁.samples} → Term limits)
    (arms₂ : {sample // sample ∈ cases₂.samples} → Term limits)
    (body : List (Term limits))
    (different : Key.branch field₁ cases₁ arms₁ ≠ .branch field₂ cases₂ arms₂)
    (firstOutside : Key.branch field₁ cases₁ arms₁ ∉ body.flatMap keys)
    (secondOutside : Key.branch field₂ cases₂ arms₂ ∉ body.flatMap keys)
    (bodyCoverage : ∀ key, key ∈ body.flatMap keys ↔
      (∃ sample, key ∈ keys (arms₁ sample)) ∨ (∃ sample, key ∈ keys (arms₂ sample))) :
    weight ([Term.branch field₁ cases₁ arms₁, .branch field₂ cases₂ arms₂].flatMap keys) =
      max 1 cases₁.samples.length + max 1 cases₂.samples.length + weight (body.flatMap keys) := by
  let header₁ := Key.branch field₁ cases₁ arms₁
  let header₂ := Key.branch field₂ cases₂ arms₂
  have distinctKeys : (header₁ :: header₂ :: distinct (body.flatMap keys)).Nodup := by
    simp [header₁, header₂, List.nodup_cons, different, firstOutside, secondOutside, nodup_distinct]
  have covers (key : Key limits) : key ∈
        ([Term.branch field₁ cases₁ arms₁, .branch field₂ cases₂ arms₂].flatMap keys) ↔
      key ∈ header₁ :: header₂ :: distinct (body.flatMap keys) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, keys_branch, List.cons_append,
      List.mem_cons, List.mem_append, mem_distinct, bodyCoverage, List.mem_flatMap, List.mem_attach,
      true_and, header₁, header₂]
    exact or_congr Iff.rfl or_left_comm
  rw [weight_eq_sum distinctKeys covers]
  simp only [List.map_cons, List.sum_cons, header₁, header₂, Key.weight, weight, Nat.add_assoc]

@[simp] private theorem keys_lookup_stop (table : Table limits) :
    keys (.inferAt table .stop) = [.lookup table] := rfl

/-- A routing arm moves once, then uses one of the two lookup tables. -/
def lookupArm (first second : Table limits) (route : UnitStep × Bool) : Term limits :=
  .move route.1 (.inferAt (if route.2 then first else second) .stop)

private theorem keys_lookupArm (first second : Table limits) (route : UnitStep × Bool) :
    keys (lookupArm first second route) = [.lookup (if route.2 then first else second)] := rfl

/-- Grouping move-and-lookup arms into two branch roots counts both headers,
then each distinct lookup table once across their arms. The direction of
movement and the grouping by table or direction do not change this weight
when the two header case counts agree. -/
theorem paired_lookup_dispatch_weight
    {field₁ field₂ : Field limits} {cases₁ : Cases field₁} {cases₂ : Cases field₂}
    (first second : Table limits) (differentTables : first ≠ second)
    (route₁ : {sample // sample ∈ cases₁.samples} → UnitStep × Bool)
    (route₂ : {sample // sample ∈ cases₂.samples} → UnitStep × Bool)
    (differentHeaders : Key.branch field₁ cases₁ (lookupArm first second ∘ route₁) ≠
      .branch field₂ cases₂ (lookupArm first second ∘ route₂))
    (bothTablesUsed : ∀ choice : Bool,
      (∃ sample, (route₁ sample).2 = choice) ∨ (∃ sample, (route₂ sample).2 = choice)) :
    weight ([Term.branch field₁ cases₁ (lookupArm first second ∘ route₁),
        .branch field₂ cases₂ (lookupArm first second ∘ route₂)].flatMap keys) =
      max 1 cases₁.samples.length + max 1 cases₂.samples.length +
        (max 1 first.rows.length + max 1 second.rows.length) := by
  let body := [Term.inferAt first .stop, .inferAt second .stop]
  have bodyKeys : body.flatMap keys = [.lookup first, .lookup second] := rfl
  have distinctBody : (body.flatMap keys).Nodup := by
    simp [bodyKeys, List.nodup_cons, differentTables]
  have bodyWeight : weight (body.flatMap keys) = max 1 first.rows.length + max 1 second.rows.length := by
    rw [weight_of_nodup distinctBody, bodyKeys]
    simp [Key.weight]
  rw [← bodyWeight]
  apply paired_branch_weight _ _ body differentHeaders
  · simp [bodyKeys]
  · simp [bodyKeys]
  intro key
  simp only [bodyKeys, List.mem_cons, List.not_mem_nil, or_false, Function.comp_apply, keys_lookupArm]
  constructor
  · intro member
    have routeUsed (choice : Bool) (selected : key = .lookup (if choice then first else second)) :
        (∃ sample, key = .lookup (if (route₁ sample).2 then first else second)) ∨
        (∃ sample, key = .lookup (if (route₂ sample).2 then first else second)) := by
      rcases bothTablesUsed choice with ⟨sample, same⟩ | ⟨sample, same⟩
      · exact Or.inl ⟨sample, by simpa only [same] using selected⟩
      · exact Or.inr ⟨sample, by simpa only [same] using selected⟩
    rcases member with rfl | rfl
    · exact routeUsed true rfl
    · exact routeUsed false rfl
  · rintro (⟨sample, rfl⟩ | ⟨sample, rfl⟩)
    · cases (route₁ sample).2 <;> simp
    · cases (route₂ sample).2 <;> simp

/-- Adding an exact table distinct from both supplied tables incurs the weight
of its entire row list, even when every new row occurs in a supplied table. -/
theorem lookup_selection_increment {first second selected : Table limits}
    (distinctConstants : first ≠ second)
    (newFirst : selected ≠ first) (newSecond : selected ≠ second) :
    weight ([Term.inferAt selected .stop, .inferAt first .stop, .inferAt second .stop].flatMap keys) =
      weight ([Term.inferAt first .stop, .inferAt second .stop].flatMap keys) + max 1 selected.rows.length := by
  have constants : (([Term.inferAt first .stop, .inferAt second .stop]).flatMap keys).Nodup := by
    simpa [List.nodup_cons] using distinctConstants
  have withSelection :
      (([Term.inferAt selected .stop, .inferAt first .stop, .inferAt second .stop]).flatMap keys).Nodup := by
    simp [List.nodup_cons, distinctConstants, newFirst, newSecond]
  rw [weight_of_nodup constants, weight_of_nodup withSelection]
  simp [Key.weight, Nat.add_comm, Nat.add_assoc]

/-- A lookup that uses both Boolean outputs incurs its whole row count
when added to two constant tables for those outputs. -/
theorem mixed_boolean_lookup_increment {constantFalse constantTrue mixed : Table limits}
    {falseGlyph trueGlyph : Glyph limits} (differentGlyphs : falseGlyph ≠ trueGlyph)
    (constantFalseRows : ∀ row ∈ constantFalse.rows, row.1 = falseGlyph)
    (constantTrueRows : ∀ row ∈ constantTrue.rows, row.1 = trueGlyph)
    (someConstantFalse : constantFalse.rows ≠ [])
    (writesFalse : ∃ operands, (falseGlyph, operands) ∈ mixed.rows)
    (writesTrue : ∃ operands, (trueGlyph, operands) ∈ mixed.rows) :
    weight ([Term.inferAt mixed .stop, .inferAt constantFalse .stop, .inferAt constantTrue .stop].flatMap keys) =
      weight ([Term.inferAt constantFalse .stop, .inferAt constantTrue .stop].flatMap keys) + mixed.rows.length := by
  obtain ⟨falseOperands, falseRow⟩ := writesFalse
  obtain ⟨trueOperands, trueRow⟩ := writesTrue
  have constantsDiffer : constantFalse ≠ constantTrue := by
    intro same
    obtain ⟨row, member⟩ := List.exists_mem_of_ne_nil _ someConstantFalse
    exact differentGlyphs ((constantFalseRows row member).symm.trans
      (constantTrueRows row (same ▸ member)))
  have mixedNotFalse : mixed ≠ constantFalse := by
    intro same
    exact differentGlyphs (constantFalseRows _ (same ▸ trueRow)).symm
  have mixedNotTrue : mixed ≠ constantTrue := by
    intro same
    exact differentGlyphs (constantTrueRows _ (same ▸ falseRow))
  have nonempty := List.length_pos_of_mem falseRow
  rw [lookup_selection_increment constantsDiffer mixedNotFalse mixedNotTrue,
    Nat.max_eq_right nonempty]

end Ink.Control.Installation
