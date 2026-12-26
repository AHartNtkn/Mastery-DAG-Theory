import SkillModel
import InkMachine

/-! Ternary addition, staged acquisition and independence from a unary lookup. -/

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

/-- Exchanging the two operand positions preserves demand in every knowledge state. -/
theorem column_invariance (known : Code limits → Prop) :
    demand known (lesson halfTable) = demand known (lesson swappedTable) := by
  apply relocate known halfTable swappedTable rfl [0]
  decide

private abbrev State := MasteryState (Code limits)

/-- Mastery before studying any of the tables. -/
def empty : MasteryState (Code limits) := fun _ => False

/-- Learning one triangle reduces the nine cold rows to two overlapping pieces. -/
theorem half_suffices :
    cold (machine limits) empty (lesson fullTable) = 9 ∧
    cold (machine limits) (gain empty (lesson halfTable)) (lesson fullTable) = 2 := by
  constructor
  · exact shattered (easy (machine limits) empty) fullTable (by simp [easy, empty]) (by decide)
  have seen : easy (machine limits) (gain empty (lesson halfTable)) (lesson halfTable) :=
    ⟨_, Or.inr rfl, _, List.mem_cons_self, rfl⟩
  apply Nat.le_antisymm
  case h₂ =>
    let known := easy (machine limits) (gain empty (lesson halfTable))
    have prior (other : Table limits) (_ : other.inputs.length = fullTable.inputs.length)
        (automatic : known (lesson other)) : other.rows.length ≤ 6 := by
      obtain ⟨program, learned, moment, member, direct⟩ := automatic
      rcases learned with impossible | rfl
      · exact False.elim impossible
      rw [List.mem_singleton.mp (show moment ∈ [lookup halfTable] from member)] at direct
      cases (Code.inferAt.inj (Option.some.inj direct)).1
      decide
    have lower : 9 ≤ 6 * demand known (lesson fullTable) :=
      jump_bound known fullTable (bound := 6) (by decide) prior (by decide)
    change 2 ≤ demand known (lesson fullTable)
    omega
  apply overlap_union_bound _ fullTable halfTable halfTable rfl rfl seen seen [] [0]
  intro row
  simp only [fullTable, subA, middle, subB, halfTable, table, List.foldl_cons, List.foldl_nil,
    List.map_cons, List.map_nil, turn, exchange, List.mem_append, List.mem_cons, List.not_mem_nil]
  grind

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

private theorem assemble_full (mastered : State) (low : mastered (lesson subA))
    (high : mastered (lesson subB)) :
    Assembly (easy (machine limits) mastered) 2 fullTable.rows 5 := by
  let known := easy (machine limits) mastered
  have first : Assembly known 2 subA.rows 0 :=
    .trained subA rfl ⟨_, low, _, List.mem_cons_self, rfl⟩
  have last : Assembly known 2 subB.rows 0 :=
    .trained subB rfl ⟨_, high, _, List.mem_cons_self, rfl⟩
  exact (first.join (fromRows known 2 middle)).join last

private theorem both_fit (mastered : State) (low : mastered (lesson subA))
    (high : mastered (lesson subB)) : Fits (machine limits) prices mastered (lesson fullTable) 8 := by
  let known := easy (machine limits) mastered
  have bound := (optimum known 2 fullTable.rows).2 _ (assemble_full mastered low high)
  unfold Fits lesson
  rw [tableStudy]
  change 1 * (2 + 1) + 1 * load known 2 fullTable.rows ≤ 8
  omega

private theorem group_fits (mastered : State) (rule : Table limits) (size : rule.rows.length = 3) :
    Fits (machine limits) prices mastered (lesson rule) 8 := by
  have bound := (optimum (easy (machine limits) mastered) rule.inputs.length rule.rows).2 _
    (fromRows _ _ _)
  have width := rule.small
  change rule.inputs.length + 1 ≤ 3 at width
  unfold Fits lesson
  rw [tableStudy]
  simp only [prices, Nat.one_mul, Ink.demand]
  omega

private theorem frontier_fits {mastered : State} {program : Code limits}
    (front : Front staged.toMasteryDAG mastered program) :
    Fits (machine limits) prices mastered program 8 := by
  rcases (show program = lesson subA ∨ program = lesson subB ∨ program = lesson fullTable by
    simpa [staged, bag] using front.1) with rfl | rfl | rfl
  · exact group_fits _ _ rfl
  · exact group_fits _ _ rfl
  · exact both_fit _ (front.2.2 _ ⟨Or.inl rfl, rfl⟩) (front.2.2 _ ⟨Or.inr rfl, rfl⟩)

-- Column exchange preserves the output glyph, so previously unseen sums require raw rows.
private theorem unseen_bound (unseen : Glyph limits → Bool) {known : Code limits → Prop}
    (prior : ∀ rule : Table limits, known (lesson rule) →
      (rule.rows.filter fun row => unseen row.1) = [])
    {rows : List (Row limits)} {cost : Nat} (built : Assembly known 2 rows cost) :
    (rows.filter fun row => unseen row.1).length ≤ cost := by
  induction built with
  | raw rows small => exact Nat.le_trans (List.length_filter_le _ _) small
  | trained rule _ seen => simp [prior rule seen]
  | join _ _ first second =>
    rw [List.filter_append, List.length_append]
    omega
  | reorder _ perm previous => exact (perm.filter _).length_eq ▸ previous
  | swap _ index previous =>
    rw [List.filter_map, List.length_map]
    exact previous
  | dedup _ distinct same previous =>
    apply Nat.le_trans _ previous
    apply List.Nodup.length_le_of_subset (distinct.filter _)
    intro row member
    obtain ⟨present, selected⟩ := List.mem_filter.mp member
    exact List.mem_filter.mpr ⟨(same row).mp present, selected⟩

private theorem missing_group (mastered : State) (other : Table limits)
    (onlyOther : ∀ program, mastered program → program = lesson other)
    (unseen : Glyph limits → Bool) (prior : (other.rows.filter fun row => unseen row.1) = [])
    (missing : (fullTable.rows.filter fun row => unseen row.1).length = 6) :
    ¬ Fits (machine limits) prices mastered (lesson fullTable) 8 := by
  let known := easy (machine limits) mastered
  have trained (rule : Table limits) (seen : known (lesson rule)) :
      (rule.rows.filter fun row => unseen row.1) = [] := by
    obtain ⟨program, learned, moment, member, direct⟩ := seen
    rw [onlyOther program learned] at member
    change moment ∈ [lookup other] at member
    rw [List.mem_singleton.mp member] at direct
    have equal := (Code.inferAt.inj (Option.some.inj direct)).1
    exact equal ▸ prior
  have bound := unseen_bound unseen trained (optimum known 2 fullTable.rows).1
  rw [missing] at bound
  unfold Fits lesson
  rw [tableStudy]
  change ¬ 1 * (2 + 1) + 1 * load known 2 fullTable.rows ≤ 8
  omega

/-- Each prerequisite enables the complete table at a feasible peak. -/
theorem enabled (group : Code limits) (member : group = lesson subA ∨ group = lesson subB) :
    EnablesPeak (machine limits) prices staged.toMasteryDAG group (lesson fullTable) := by
  refine ⟨⟨⟨member, rfl⟩, ?_⟩, 8, both_fit _ ⟨Or.inl rfl, rfl⟩ ⟨Or.inr rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, ⟨_, rfl⟩, either, _⟩
    exact either.elim (Ne.symm low_ne_full) (Ne.symm high_ne_full)
  · rcases member with rfl | rfl
    · exact missing_group _ subB (fun _ evidence => evidence.1.1.resolve_left evidence.2)
        (fun glyph => decide (glyph.val ≤ 2)) (by decide) (by decide)
    · exact missing_group _ subA (fun _ evidence => evidence.1.1.resolve_right evidence.2)
        (fun glyph => decide (2 ≤ glyph.val)) (by decide) (by decide)
  · rintro _ ⟨either, _⟩
    rcases either with rfl | rfl <;> exact group_fits _ _ rfl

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

private theorem initial_ideal (course : Curriculum (Code limits) Unit) :
    Ideal course.toMasteryDAG empty :=
  ⟨fun _ impossible => impossible.elim, fun _ _ _ impossible => impossible.elim⟩

variable {Continuation : Type}

/-- All staged frontiers are safe at eight, including those reached off the chosen study path. -/
theorem staged_ready (entry : Unit) (exam : Demand Unit Continuation)
    (plan : Prescription (Code limits) (fun _ => Method (Code limits)) exam) :
    Ready SkillCost.orderedCost SkillCost.peakBound (compile (candidate staged)) entry 8 exam plan := by
  apply (ready_iff_front_fits (machine limits) prices staged id ports init entry
    (initial_ideal staged) 8 exam plan).mpr
  exact fun _ _ _ _ frontier => frontier_fits frontier

private def afterLow := gain empty (lesson subA)
private def afterBoth := gain afterLow (lesson subB)
/-- Comparing the full outline at entry and after both groups are mastered saves at least
four units of work and four units of peak at unit prices. -/
theorem staged_study_savings :
    let before := study (machine limits) prices empty (lesson fullTable)
    let after := study (machine limits) prices afterBoth (lesson fullTable)
    after.work + 4 ≤ before.work ∧ after.live + 4 ≤ before.live := by
  have built := assemble_full afterBoth (Or.inl (Or.inr rfl)) (Or.inr rfl)
  have coldDemand : load (easy (machine limits) empty) 2 fullTable.rows = 9 := half_suffices.1
  have baseline : ∀ cost, Assembly (easy (machine limits) empty) 2 fullTable.rows cost →
      9 ≤ cost := by
    intro cost construction
    rw [← coldDemand]
    exact (optimum (easy (machine limits) empty) 2 fullTable.rows).2 cost construction
  simpa [prices, lesson] using tableStudy_savings fullTable prices empty afterBoth
    (saving := 4) built baseline (by decide)

private def lessons := [lesson subA, lesson subB, lesson fullTable]

private theorem learn_step {mastered : State} {program : Code limits}
    (ideal : Ideal staged.toMasteryDAG mastered) (frontier : Front staged.toMasteryDAG mastered program) :
    ∃ charge, (compile (candidate staged)).learn mastered program = some (gain mastered program, charge) ∧
      charge.peak ≤ 8 :=
  ⟨_, (exact_toPortCandidate_learn (machine limits) prices staged id ports init).mpr
    ⟨_, ⟨ideal, frontier, rfl, rfl⟩, rfl⟩, frontier_fits frontier⟩

private theorem study_all :
    ∃ charge, Study SkillCost.orderedCost (compile (candidate staged)) lessons empty SkillCost.zero =
      some (full staged.toMasteryDAG, charge) ∧ charge.peak ≤ 8 := by
  obtain ⟨low, learnedLow, lowFits⟩ := learn_step (program := lesson subA) (initial_ideal staged)
    (by simp [Front, staged, bag, empty, low_ne_full])
  obtain ⟨high, learnedHigh, highFits⟩ := learn_step (mastered := afterLow) (program := lesson subB)
    (by simp [Ideal, afterLow, gain, empty, staged, bag, Ne.symm low_ne_full])
    (by simp [Front, afterLow, gain, empty, staged, bag, high_ne_full, Ne.symm low_ne_high])
  obtain ⟨complete, learnedFull, fullFits⟩ := learn_step (mastered := afterBoth) (program := lesson fullTable)
    (by simp [Ideal, afterBoth, afterLow, gain, empty, staged, bag, Ne.symm low_ne_full, Ne.symm high_ne_full])
    (by simp [Front, afterBoth, afterLow, gain, empty, staged, bag, Ne.symm low_ne_full, Ne.symm high_ne_full])
  have terminal : gain afterBoth (lesson fullTable) = full staged.toMasteryDAG := by
    funext program
    simp [gain, afterBoth, afterLow, empty, full, staged, bag, or_assoc]
  unfold afterBoth afterLow at learnedFull terminal
  unfold afterLow at learnedHigh
  unfold lessons
  simp only [study_cons, learnedLow, learnedHigh, learnedFull, study_nil, terminal, Option.bind_some]
  refine ⟨_, rfl, ?_⟩
  simp [SkillCost.orderedCost, SkillCost.add, SkillCost.zero, Nat.max_le, lowFits, highFits, fullFits]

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

/-- Staging passes the addition exam from scratch at the enabling cap. -/
theorem staged_passes :
    Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (compile (candidate staged))
      (fun _ => True) (Demand.terminal (Continuation := Continuation) ()) (fun _ _ _ => True) (some 8) := by
  obtain ⟨charge, studied, fits⟩ := study_all
  intro observation occupied
  refine ⟨(lessons, fun _ _ => [[lesson fullTable]], fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry observed
  refine ⟨⟨_, _, studied, ?_⟩, ?_⟩
  · rintro ⟨⟩ offered input
    refine ⟨_, staged_call input, ⟨trivial, ?_⟩, fun _ impossible => impossible.elim⟩
    rintro _ equal
    cases equal
    change max charge.peak 0 ≤ 8
    simpa using fits
  · intro bound equal
    cases equal
    exact staged_ready _ _ _

private theorem learned_member (course : Curriculum (Code limits) Unit)
    {sequence : List (Code limits)} {initial terminal : State} {startCharge charge : SkillCost}
    (studied : Study SkillCost.orderedCost (compile (candidate course)) sequence initial startCharge =
      some (terminal, charge)) (learned : terminal (lesson fullTable)) :
    initial (lesson fullTable) ∨ lesson fullTable ∈ sequence := by
  induction sequence generalizing initial startCharge with
  | nil =>
    cases Option.some.inj studied
    exact Or.inl learned
  | cons program rest previous =>
    rw [study_cons] at studied
    cases step : (compile (candidate course)).learn initial program with
    | none => simp [step] at studied
    | some transition =>
      obtain ⟨nextState, cost⟩ := transition
      rw [step] at studied
      obtain ⟨_, ⟨_, _, rfl, _⟩, _⟩ :=
        (exact_toPortCandidate_learn (machine limits) prices course id ports init).mp step
      simpa [gain, or_assoc] using previous studied

/-- All populated, downward-closed tests with study peak capped at eight. -/
def atPeak (cohort : Unit → Prop) (exam : Demand Unit Continuation)
    (limit : Limit SkillCost (fun _ => Input) exam) (cap : Option Nat) :=
  Admitted SkillCost.orderedCost cohort exam limit ∧ cap = some 8

private theorem strict_at_peak (course : Curriculum (Code limits) Unit)
    (offered : Front course.toMasteryDAG empty (lesson fullTable))
    (onlyFull : ∀ program, course.indexed () program → program = lesson fullTable) :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate staged) (candidate course) (atPeak (Continuation := Continuation)) := by
  have fails (cohort : Unit → Prop) (populated : ∃ entry, cohort entry) (exam : Demand Unit Continuation)
      (limit : Limit SkillCost (fun _ => Input) exam) :
      ¬ Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (compile (candidate course))
        cohort exam limit (some 8) := by
    intro passing
    obtain ⟨entry, member⟩ := populated
    obtain ⟨plan, plays⟩ := passing entry ⟨entry, member, rfl⟩
    obtain ⟨root, ready⟩ := plays ⟨entry, member⟩ rfl
    have frontFits := (ready_iff_front_fits (machine limits) prices course id ports init entry
      (initial_ideal course) 8 exam plan).mp (ready 8 rfl)
    have used : Uses (lesson fullTable) exam plan := by
      cases exam with
      | node tags live next child =>
        obtain ⟨⟨⟩, allowed⟩ := live
        obtain ⟨sequence, methods, continuations⟩ := plan
        obtain ⟨mastered, cost, studied, calls⟩ := root
        obtain ⟨_, called, _⟩ := calls () allowed (0, 0)
        obtain ⟨⟨_, nonempty, available⟩, _⟩ :=
          (exact_toPortCandidate_call (machine limits) prices course id ports init).mp called
        obtain ⟨queue, queued⟩ := List.exists_mem_of_ne_nil (methods () allowed) nonempty
        obtain ⟨populated, usable⟩ := available queue queued
        obtain ⟨program, member⟩ := List.exists_mem_of_ne_nil queue populated
        obtain ⟨known, indexed⟩ := usable program member
        have complete : mastered (lesson fullTable) := (onlyFull program indexed) ▸ known
        exact Or.inl ((learned_member course studied complete).resolve_left (fun impossible => impossible))
    have fit := frontFits _ _ used .start offered
    change Fits (machine limits) prices empty (lesson fullTable) 8 at fit
    unfold Fits lesson at fit
    rw [tableStudy] at fit
    have coldFull : demand (easy (machine limits) empty) (lesson fullTable) = 9 := half_suffices.1
    change 1 * 3 + 1 * demand (easy (machine limits) empty) (lesson fullTable) ≤ 8 at fit
    omega
  refine ⟨?_, ⟨fun _ => True, Demand.terminal (), fun _ _ _ => True, some 8⟩, ?_, ?_⟩
  · rintro ⟨cohort, exam, limit, cap⟩ ⟨⟨admitted, rfl⟩, passed⟩
    exact (fails cohort admitted.1 exam limit passed).elim
  · exact ⟨⟨⟨⟨(), trivial⟩, fun _ _ _ _ _ _ => trivial⟩, rfl⟩, staged_passes⟩
  · exact fun passed => fails _ ⟨(), trivial⟩ _ _ passed.2

/-- At peak eight the staged table strictly dominates the single cold lesson. -/
theorem dominates_alone :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate staged) (candidate alone) (atPeak (Continuation := Continuation)) := by
  exact strict_at_peak alone (by simp [Front, alone, single, empty]) (fun _ indexed => indexed)

/-- At peak eight the same vertices without prerequisites fail readiness at entry. -/
theorem dominates_bag :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate staged) (candidate bag) (atPeak (Continuation := Continuation)) := by
  exact strict_at_peak bag (by simp [Front, bag, empty]) (fun _ indexed => indexed)

/-- Empty entrants face the same baseline with or without the two prerequisite groups. -/
theorem baseline_alone :
    SharedBaseline SkillCost.orderedCost (candidate staged) (candidate alone) := by
  exact sharedBaseline_empty (Entrant := Unit) (machine limits) prices staged alone id ports

/-- Empty entrants face the same baseline with or without the prerequisite edges. -/
theorem baseline_bag :
    SharedBaseline SkillCost.orderedCost (candidate staged) (candidate bag) := by
  exact sharedBaseline_empty (Entrant := Unit) (machine limits) prices staged bag id ports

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

/-- Unary bindings cannot supply trained groups for binary addition. -/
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
    apply (optimum (easy (machine limits) restricted) rule.inputs.length rule.rows).2
    apply transfer (optimum (easy (machine limits) mastered) rule.inputs.length rule.rows).1
    rintro other size ⟨source, learned, event, present, direct⟩
    rcases List.mem_cons.mp (supported source learned) with rfl | localSource
    · rw [List.mem_singleton.mp (show event ∈ [lookup unaryFlip] from present)] at direct
      cases (Code.inferAt.inj (Option.some.inj direct)).1
      exact absurd (size.trans width) (by decide : unaryFlip.inputs.length ≠ 2)
    · exact .trained other size ⟨source, ⟨learned, localSource⟩, event, present, direct⟩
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
