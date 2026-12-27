import SkillModel
import InkMachine

/-! Ternary addition and independence from a unary lookup. -/

set_option autoImplicit false

namespace TableStaging

open Ink SkillModel Contracts Comparison

/-- Three operand digits and five possible sums on three adjacent tracks. -/
@[reducible] def limits : Limits := ⟨5, 2, 3, 9⟩

private def here : Offset limits := ⟨(0, 0), by decide⟩
private def below : Offset limits := ⟨(0, 1), by decide⟩

private def table (rows : List (Row limits)) (bounded : rows.length ≤ limits.rows)
    (proper : rows.Pairwise (fun first second => (first.1 :: first.2) < (second.1 :: second.2)) ∧
      ∀ row ∈ rows, row.2.length = 2) : Table limits where
  target := ⟨(0, 2), by decide⟩
  inputs := [here, below]
  ordered := by decide
  distinct := by decide
  small := by decide
  rows := rows
  bounded := bounded
  proper := proper

/-- Low sums, zero and one. -/
def subA := table [(0, [0, 0]), (1, [0, 1]), (1, [1, 0])] (by decide) (by decide)

/-- High sums, three and four. -/
def subB := table [(3, [1, 2]), (3, [2, 1]), (4, [2, 2])] (by decide) (by decide)

private def middle : List (Row limits) := [(2, [0, 2]), (2, [1, 1]), (2, [2, 0])]

/-- Exact addition on the nine ordered pairs of ternary digits. -/
def fullTable := table (subA.rows ++ middle ++ subB.rows) (by decide) (by decide)

/-- The six additions with smaller or equal first operand. -/
def halfTable := table [(0, [0, 0]), (1, [0, 1]), (2, [0, 2]), (2, [1, 1]), (3, [1, 2]),
  (4, [2, 2])] (by decide) (by decide)

/-- The same additions with the larger operand at the cursor. -/
def swappedTable := table [(0, [0, 0]), (1, [1, 0]), (2, [1, 1]), (2, [2, 0]), (3, [2, 1]),
  (4, [2, 2])] (by decide) (by decide)

/-- A single inference as a standalone program. -/
def lesson (rule : Table limits) : Code limits := .inferAt rule .stop

/-- The two triangular tables coincide exactly on the three doubles. -/
theorem diagonal (row : Row limits) :
    row ∈ halfTable.rows ∧ row ∈ swappedTable.rows ↔
      row ∈ [(0, [0, 0]), (2, [1, 1]), (4, [2, 2])] := by
  simp only [halfTable, swappedTable, table, List.mem_cons, List.not_mem_nil]
  grind

private abbrev State := MasteryState (Code limits)

/-- Mastery before studying any of the tables. -/
def empty : MasteryState (Code limits) := fun _ => False

private theorem low_ne_high : lesson subA ≠ lesson subB := by
  intro equal
  exact (by decide : subA.rows ≠ subB.rows) (congrArg Table.rows (Code.inferAt.inj equal).1)

private theorem low_ne_full : lesson subA ≠ lesson fullTable := by
  intro equal
  exact (by decide : subA.rows ≠ fullTable.rows) (congrArg Table.rows (Code.inferAt.inj equal).1)

private theorem high_ne_full : lesson subB ≠ lesson fullTable := by
  intro equal
  exact (by decide : subB.rows ≠ fullTable.rows) (congrArg Table.rows (Code.inferAt.inj equal).1)

private def single (program : Code limits) : Curriculum (Code limits) Unit where
  vertices := [program]
  nodup := by simp
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp
  indexed := fun _ item => item = program
  indexed_mem := by simp

/-- Offer the complete addition table alone. -/
def alone := single (lesson fullTable)

/-- Offer all three lessons immediately, retrieving only the complete table. -/
def bag : Curriculum (Code limits) Unit where
  vertices := [lesson subA, lesson subB, lesson fullTable]
  nodup := by simp [low_ne_high, low_ne_full, high_ne_full]
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp
  indexed := fun _ item => item = lesson fullTable
  indexed_mem := by simp

/-- Both groups must precede the complete addition table. -/
def staged : Curriculum (Code limits) Unit where
  vertices := bag.vertices
  nodup := bag.nodup
  before := fun prior target =>
    (prior = lesson subA ∨ prior = lesson subB) ∧ target = lesson fullTable
  ends := by rintro _ _ ⟨either, rfl⟩; rcases either with rfl | rfl <;> simp [bag]
  irrefl := by rintro _ ⟨either, rfl⟩; simp [Ne.symm low_ne_full, Ne.symm high_ne_full] at either
  trans := fun _ _ _ first second => ⟨first.1, second.2⟩
  indexed := bag.indexed
  indexed_mem := bag.indexed_mem

/-- Unit prices for all five components. -/
def prices : Weights := ⟨1, 1, 1, 1, 1, by decide⟩

/-- The two partial tables leave the full table's study peak at twelve. -/
theorem full_peak_after_groups :
    (study (machine limits) prices (fun prior => staged.before prior (lesson fullTable))
      (lesson fullTable)).live = 12 := by
  let prior : State := fun program => staged.before program (lesson fullTable)
  have unfamiliar : ¬ easy (machine limits) prior (lesson fullTable) := by
    rintro ⟨program, ⟨learned, _⟩, event, member, direct⟩
    rcases learned with rfl | rfl
    · rw [List.mem_singleton.mp (show event ∈ [lookup subA] from member)] at direct
      exact low_ne_full (Option.some.inj direct)
    · rw [List.mem_singleton.mp (show event ∈ [lookup subB] from member)] at direct
      exact high_ne_full (Option.some.inj direct)
  change (study (machine limits) prices prior (.inferAt fullTable .stop)).live = 12
  rw [tableStudy, demand_unfamiliar _ (.inferAt fullTable .stop) unfamiliar]
  rfl

/-- At full mastery the cue retrieves the complete table alone. -/
theorem staged_count : rivalCount staged () (full staged.toMasteryDAG) = 1 := by
  simp [rivalCount, rivals, full, staged, bag, low_ne_full, high_ne_full]

/-- The operand pair is independent of the table implementation. -/
abbrev Input := Fin 3 × Fin 3

/-- Require exactly the ordinary sum in the output cell. -/
def tasks (_ : Unit) : Task Input (Option Nat) where
  inhabited := ⟨(0, 0)⟩
  accepts input result := result = some (input.1.val + input.2.val)
  total _ := ⟨_, rfl⟩

/-- Mount the operands vertically and read only the cell below them. -/
def ports (tag : Unit) : Port (tasks tag) (Board limits) (Board limits) where
  display input := ⟨fun site =>
    if site = (0, 0) then some ⟨input.1.val, by change input.1.val < 5; omega⟩
    else if site = (0, 1) then some ⟨input.2.val, by change input.2.val < 5; omega⟩
    else none, (0, 0)⟩
  readout board := (board.ink (0, 2)).map Fin.val

/-- Every operand pair produces its sum with exactly one fresh mark. -/
theorem eval_marks (input : Input) :
    ∃ output, eval 2 (lesson fullTable) ((ports ()).display input) =
      some ((output, true), [lookup fullTable]) ∧
      (tasks ()).accepts input ((ports ()).readout output) ∧
      Writes ((ports ()).display input) output 1 ∧ (lookup fullTable).marks = 1 := by
  have results : ∀ first second : Fin 3,
      (fill fullTable ((ports ()).display (first, second))).bind (ports ()).readout =
        some (first.val + second.val) := by decide
  obtain ⟨output, filled, correct⟩ := Option.bind_eq_some_iff.mp (results input.1 input.2)
  have ran : eval 2 (lesson fullTable) ((ports ()).display input) =
      some ((output, true), [lookup fullTable]) := by
    simp [eval, lesson, filled]
  exact ⟨output, ran, correct, Ink.eval_marks ran, rfl⟩

private def init (_ : Unit) := empty

/-- Start with no mastered lessons. -/
noncomputable def candidate (course : Curriculum (Code limits) Unit) :=
  toPortCandidate (machine limits) prices course id ports init

/-- The compiled exam call costs four ticks, three live slots and one mark, with no rival charge. -/
theorem staged_call (input : Input) :
    (compile (candidate staged)).call (full staged.toMasteryDAG) () [[lesson fullTable]] input =
      some ⟨0, 0, 4, 3, 1⟩ := by
  obtain ⟨output, ran, correct, _⟩ := eval_marks input
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ⟨2, ran⟩
  have license : Licensed staged () (full staged.toMasteryDAG) [[lesson fullTable]] :=
    ⟨⟨fun _ member => member, fun _ _ prior _ => (staged.ends _ _ prior).1⟩,
      by simp [Available, full, staged, bag]⟩
  have played : play (machine limits) [[lesson fullTable]] ((ports ()).display input) =
      some (output, [lookup fullTable], [lesson fullTable]) := by simp [play, attempt, fired]
  refine (exact_toPortCandidate_call (machine limits) prices staged id ports init).mpr
    ⟨license, output, _, _, played, correct, ?_⟩
  have time := (no_competition_iff prices license played).mpr staged_count
  have live := execution_live_eq_slots prices license played
  change _ = assessCost (machine limits) prices staged () (full staged.toMasteryDAG) [lookup fullTable] [lesson fullTable]
  change _ = SkillCost.mk 0 0
    (assessCost (machine limits) prices staged () (full staged.toMasteryDAG) [lookup fullTable] [lesson fullTable]).time
    (assessCost (machine limits) prices staged () (full staged.toMasteryDAG) [lookup fullTable] [lesson fullTable]).live 1
  rw [time, live]
  rfl

/-- A unary lookup that exchanges zero and one and fixes two. -/
def unaryFlip : Table limits where
  target := fullTable.target
  inputs := [here]
  ordered := by decide
  distinct := by decide
  small := by decide
  rows := [(0, [1]), (1, [0]), (2, [2])]
  bounded := by decide
  proper := by decide

/-- The addition block consists of exactly the staged lessons. -/
def block (program : Code limits) : Prop := program ∈ staged.vertices

private theorem binary_lesson {program : Code limits} (inside : block program) :
    ∃ rule : Table limits, program = lesson rule ∧ rule.inputs.length = 2 := by
  simp [block, staged, bag] at inside
  rcases inside with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

private theorem outside : ¬ block (lesson unaryFlip) := by
  intro inside
  obtain ⟨rule, equal, width⟩ := binary_lesson inside
  cases (Code.inferAt.inj equal).1
  contradiction

/-- The true cue retrieves addition and the false cue retrieves the unary lookup. -/
def combined : Curriculum (Code limits) Bool where
  vertices := lesson unaryFlip :: staged.vertices
  nodup := List.nodup_cons.mpr ⟨outside, staged.nodup⟩
  before := staged.before
  ends := by
    intro first second before
    obtain ⟨left, right⟩ := staged.ends first second before
    exact ⟨List.mem_cons_of_mem _ left, List.mem_cons_of_mem _ right⟩
  irrefl := staged.irrefl
  trans := staged.trans
  indexed := fun cue program => if cue then staged.indexed () program else program = lesson unaryFlip
  indexed_mem := by
    rintro (_ | _) program indexed
    · exact List.mem_cons.mpr (.inl indexed)
    · exact List.mem_cons_of_mem _ (staged.indexed_mem () program indexed)

/-- At every stage the unary lesson supplies a genuinely new automatic key. -/
theorem new_binding {mastered : State} (ideal : Ideal staged.toMasteryDAG mastered) :
    ¬ easy (machine limits) mastered (lesson unaryFlip) ∧
    easy (machine limits) (gain mastered (lesson unaryFlip)) (lesson unaryFlip) := by
  refine ⟨?_, _, Or.inr rfl, _, List.mem_cons_self, rfl⟩
  rintro ⟨program, learned, moment, member, direct⟩
  have inside := ideal.1 program learned
  obtain ⟨rule, rfl, _⟩ := binary_lesson inside
  rw [List.mem_singleton.mp (show moment ∈ [lookup rule] from member)] at direct
  exact outside ((show lesson rule = lesson unaryFlip from Option.some.inj direct) ▸ inside)

/-- Learning the unary lookup preserves deliberate demand for every addition binding. -/
theorem separated : BlockSeparated (machine limits) combined block (· = true) := by
  constructor
  · exact fun prior target _ before => (staged.ends prior target before).1
  · intro mastered program moment key supported inside member used
    obtain ⟨rule, rfl, width⟩ := binary_lesson inside
    rw [List.mem_singleton.mp (show moment ∈ [lookup rule] from member)] at used
    have equal : key = lesson rule := by simpa [lookup, lesson, eq_comm] using used
    subst key
    let restricted := fun item => mastered item ∧ block item
    apply Nat.le_antisymm
    · exact demand_antitone (known := easy (machine limits) restricted)
        (later := easy (machine limits) mastered)
        (fun _ => easy_mono (machine limits) (fun _ known => known.1)) (lesson rule)
    change demand (easy (machine limits) restricted) (lesson rule) ≤
      demand (easy (machine limits) mastered) (lesson rule)
    by_cases known : easy (machine limits) mastered (lesson rule)
    · rw [demand_automatic _ _ known]
      obtain ⟨source, learned, event, present, direct⟩ := known
      rcases List.mem_cons.mp (supported source learned) with rfl | localSource
      · rw [List.mem_singleton.mp (show event ∈ [lookup unaryFlip] from present)] at direct
        cases (Code.inferAt.inj (Option.some.inj direct)).1
        exact False.elim ((by decide : unaryFlip.inputs.length ≠ 2) width)
      · rw [demand_automatic _ _ ⟨source, ⟨learned, localSource⟩, event, present, direct⟩]
        exact Nat.le_refl _
    · have unfamiliar : ¬ easy (machine limits) restricted (lesson rule) :=
        fun easy => known (easy_mono (machine limits) (fun _ source => source.1) easy)
      rw [demand_unfamiliar _ _ known, demand_unfamiliar _ _ unfamiliar]
      exact Nat.le_refl _
  · rintro cue program (rfl : cue = true) indexed
    exact staged.indexed_mem () program indexed

/-- A local assessment checks addition without requiring mastery of the unary lookup. -/
noncomputable def checkpoint :=
  toPortCandidate (machine limits) prices combined (fun _ => true) ports init

/-- Learning the unary lookup at any stage leaves every addition decision, charge and call unchanged. -/
theorem independent {mastered : State} (ideal : Ideal staged.toMasteryDAG mastered) :
    let extended := gain mastered (lesson unaryFlip)
    (∀ program ∈ staged.vertices,
      (Front combined.toMasteryDAG extended program ↔ Front combined.toMasteryDAG mastered program) ∧
      study (machine limits) prices extended program = study (machine limits) prices mastered program) ∧
    rivalCount combined true extended = rivalCount combined true mastered ∧
    (∀ method, Licensed combined true extended method ↔
      Licensed combined true mastered method) ∧
    ∀ method input, (compile checkpoint).call extended () method input =
      (compile checkpoint).call mastered () method input := by
  intro extended
  have valid : Ideal combined.toMasteryDAG extended := by
    constructor
    · intro program learned
      exact List.mem_cons.mpr (learned.symm.imp_right (ideal.1 program))
    · rintro prior target before (learned | rfl)
      · exact Or.inl (ideal.2 prior target before learned)
      · exact False.elim (outside (staged.ends _ _ before).2)
  have restrict : (fun item => extended item ∧ block item) = mastered := by
    funext item
    apply propext
    constructor
    · rintro ⟨learned | rfl, bound⟩
      · exact learned
      · exact False.elim (outside bound)
    · exact fun learned => ⟨Or.inl learned, ideal.1 item learned⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro program member
    simpa only [restrict] using And.intro (separable_front_iff separated extended member)
      (separable_study_eq prices separated extended valid.1 member)
  · simpa only [restrict] using separable_rivalCount_eq separated extended (cue := true) rfl
  · intro method
    simpa only [restrict] using
      separable_licensed_iff separated extended valid (cue := true) (method := method) rfl
  · intro method input
    simpa only [restrict, checkpoint] using separable_call_eq prices separated extended (lawful limits) valid
      (fun _ => true) ports init (tag := ()) rfl method input

/-- After both blocks are mastered the local addition call succeeds at its original price. -/
theorem combined_call (input : Input) :
    (compile checkpoint).call (gain (full staged.toMasteryDAG) (lesson unaryFlip)) () [[lesson fullTable]] input =
      some ⟨0, 0, 4, 3, 1⟩ := by
  rw [(independent (full_is_ideal staged.toMasteryDAG)).2.2.2]
  obtain ⟨license, output, trace, visits, played, correct, cost⟩ :=
    (exact_toPortCandidate_call (machine limits) prices staged id ports init).mp
      (staged_call input)
  refine (exact_toPortCandidate_call (machine limits) prices combined
    (fun _ => true) ports init).mpr
      ⟨⟨⟨fun _ member => List.mem_cons_of_mem _ member, license.1.2⟩, license.2⟩, output, trace, visits, played, correct, ?_⟩
  have same : rivalCount combined true (full staged.toMasteryDAG) =
      rivalCount staged () (full staged.toMasteryDAG) := by
    have distinct : lesson unaryFlip ≠ lesson fullTable := by
      intro equal
      exact outside (equal.symm ▸ (show block (lesson fullTable) by simp [block, staged, bag]))
    simp [rivalCount, rivals, combined, staged, bag, distinct]
    rfl
  simpa only [assessCost, same] using cost

end TableStaging
