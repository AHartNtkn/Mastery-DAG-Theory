import InkDecimal

/-! Preparing the ordered decimal digit table from the unordered addition facts. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Grade4.InkTriangle
open Ink SkillModel Comparison Contracts Ink.Preparation InkDecimal

private def orderedCue (row : Row limits) : Bool :=
  match row.2 with
  | [left, right] => decide (left.val ≤ right.val)
  | _ => false

/-- The 55 unordered digit facts, written with the smaller input first. -/
def unorderedTable : Table limits :=
  { pairTable with
    rows := pairTable.rows.filter orderedCue
    bounded := Nat.le_trans (List.length_filter_le _ _) pairTable.bounded
    proper := ⟨pairTable.proper.1.filter _, fun _ member =>
      pairTable.proper.2 _ ((List.mem_filter.mp member).1)⟩ }

theorem unordered_count : unorderedTable.rows.length = 55 := by decide +kernel

theorem ordered_count : pairTable.rows.length = 100 := by decide +kernel

/-- Read one unordered addition fact on a fresh decimal board. -/
def unorderedFacts : Code limits := .inferAt unorderedTable .stop

private abbrev afterUnordered := gain empty unorderedFacts
private abbrev afterOrdered := gain afterUnordered digitFacts
private abbrev afterCarryingColumn := gain afterOrdered column

def DisplayChecks (table : Table limits) : Prop :=
  ∀ index : Fin table.rows.length, ∃ first second : Digit,
    let board := display (first.val, second.val)
    table.inputs.mapM (sample board) = some table.rows[index.val].2 ∧
      (fill table board).bind (fun output => sample output table.target) =
        some table.rows[index.val].1

theorem ordered_display_checks : DisplayChecks pairTable := by
  unfold DisplayChecks
  decide +kernel

private theorem supported_of_checks (table : Table limits) (scope : Board limits → Prop)
    (entry : ∀ (first second : Digit) output, fill table (display (first.val, second.val)) = some output →
      scope (display (first.val, second.val)))
    (checks : DisplayChecks table) :
    FullySupported scope table := by
  intro row member
  obtain ⟨index, inBounds, rfl⟩ := List.getElem_of_mem member
  obtain ⟨first, second, read, effect⟩ := checks ⟨index, inBounds⟩
  obtain ⟨output, filled, written⟩ := Option.bind_eq_some_iff.mp effect
  exact ⟨display (first.val, second.val), output, entry first second output filled, read, filled, written⟩

private theorem unordered_supported : FullySupported (fun _ => True) unorderedTable :=
  supported_of_checks unorderedTable _ (fun _ _ _ _ => trivial) (by unfold DisplayChecks; decide +kernel)

private theorem ordered_supported : FullySupported (Completed digitFacts) pairTable :=
  supported_of_checks pairTable _ (by
    intro first second output filled
    exact ⟨(output, true), _, Procedure.standalone_lookup_runs filled⟩) ordered_display_checks

/-- Copy the known group, exchange its input columns, and identify the repeated doubles. -/
theorem assemble_ordered :
    Assembly (TrainedLookup afterUnordered) 2 pairTable.rows 2 := by
  have known : Assembly (TrainedLookup afterUnordered) 2 unorderedTable.rows 0 :=
    .trained unorderedTable rfl
      ⟨unorderedTable, rfl, by decide +kernel, unordered_supported,
        unorderedFacts, Or.inr rfl, Procedure.Equivalent.refl _⟩
  apply (known.join (known.swap 0)).dedup (by decide +kernel)
  intro row
  have same : pairTable.rows.Perm
      (unorderedTable.rows ++ unorderedTable.rows.map (turn 0)).eraseDups := by decide +kernel
  exact same.mem_iff.trans List.mem_eraseDups

theorem unordered_acquirable : Achievable weights empty unorderedFacts 59 58 :=
  ⟨_, Procedure.Equivalent.refl _, .lookup (Or.inl rfl) .stop⟩

theorem ordered_acquirable : Achievable weights afterUnordered digitFacts 6 5 :=
  ⟨_, Procedure.Equivalent.refl _, .lookup (Or.inr ⟨ordered_supported, assemble_ordered⟩) .stop⟩

theorem carrying_column_acquirable : Achievable weights afterOrdered column 93 41 :=
  column_acquirable.monotone (by
    rintro _ (impossible | rfl)
    · exact impossible.elim
    · exact Or.inr rfl)

theorem sweep_after_unordered_acquirable : Achievable weights afterCarryingColumn program 19 5 :=
  sweep_acquirable.monotone (by
    rintro _ ((impossible | rfl) | rfl)
    · exact impossible.elim
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl)

private theorem unordered_ne_ordered : unorderedFacts ≠ digitFacts := by
  intro same
  have equal := congrArg (fun table : Table limits => table.rows.length) (Code.inferAt.inj same).1
  rw [unordered_count, ordered_count] at equal
  contradiction

private theorem unordered_ne_column : unorderedFacts ≠ column := by
  intro same
  cases (Code.inferAt.inj same).2

private theorem ordered_ne_column : digitFacts ≠ column := by
  intro same
  cases (Code.inferAt.inj same).2

private theorem unordered_ne_program : unorderedFacts ≠ program := by
  intro same
  cases same

private theorem ordered_ne_program : digitFacts ≠ program := by
  intro same
  cases same

private theorem column_ne_program : column ≠ program := by
  intro same
  cases same

/-- Offer the unordered facts, the ordered lookup, a carrying column, and the full sweep. -/
def staged : Repertoire limits :=
  ⟨[unorderedFacts, digitFacts, column, program], by
    simp [unordered_ne_ordered, unordered_ne_column, unordered_ne_program,
      ordered_ne_column, ordered_ne_program, column_ne_program]⟩

/-- All four programs are ready in sequence under the repertoire's study semantics. -/
theorem staged_study :
    Repertoire.StudyReady weights staged empty ⟨unorderedFacts, 59, 58⟩ ∧
    Repertoire.StudyReady weights staged afterUnordered ⟨digitFacts, 6, 5⟩ ∧
    Repertoire.StudyReady weights staged afterOrdered ⟨column, 93, 41⟩ ∧
    Repertoire.StudyReady weights staged afterCarryingColumn ⟨program, 19, 5⟩ := by
  refine ⟨⟨fun _ h => h.elim, by simp [staged], id, unordered_acquirable⟩,
    ⟨?_, by simp [staged], ?_, ordered_acquirable⟩,
    ⟨?_, by simp [staged], ?_, carrying_column_acquirable⟩,
    ⟨?_, by simp [staged], ?_, sweep_after_unordered_acquirable⟩⟩
  · simp [afterUnordered, gain, empty, staged]
  · simp [afterUnordered, gain, empty, Ne.symm unordered_ne_ordered]
  · simp [afterOrdered, afterUnordered, gain, empty, staged]
  · simp [afterOrdered, afterUnordered, gain, empty, Ne.symm unordered_ne_column, Ne.symm ordered_ne_column]
  · rintro _ (((impossible | rfl) | rfl) | rfl)
    · exact impossible.elim
    · simp [staged]
    · simp [staged]
    · simp [staged]
  · simp [afterCarryingColumn, afterOrdered, afterUnordered, gain, empty,
      program, unorderedFacts, digitFacts, column]


abbrev fourProgramMastery := gain afterCarryingColumn program
private abbrev afterShortColumn := gain afterUnordered column
abbrev threeProgramMastery := gain afterShortColumn program
abbrev twoProgramMastery := gain afterUnordered program

private theorem assembly_in_column (scope : Board limits → Prop)
    (entry : ∀ first second : Digit, scope (display (first.val, second.val))) :
    Derives weights afterUnordered scope column 95 41 := by
  have supported : FullySupported scope pairTable :=
    supported_of_checks pairTable _ (fun first second _ _ => entry first second) ordered_display_checks
  exact .lookup (Or.inr ⟨supported, assemble_ordered⟩) finish_cold

theorem column_from_unordered : Achievable weights afterUnordered column 95 41 :=
  ⟨_, Procedure.Equivalent.refl _, assembly_in_column _ column_starts_digit_pair⟩

theorem program_from_unordered : Achievable weights afterUnordered program 99 43 :=
  ⟨_, Procedure.Equivalent.refl _, .sweep (assembly_in_column _ sweep_starts_digit_pair) .stop⟩

private theorem sweep_from_short_column : Achievable weights afterShortColumn program 19 5 := by
  refine ⟨program, Procedure.Equivalent.refl _, ?_⟩
  exact .sweep (.reuse ⟨_, sweep_starts_digit_pair 0 0⟩
    ⟨column, Or.inr rfl, Procedure.Equivalent.refl _⟩ .stop) .stop

private theorem short_column_ready :
    Repertoire.StudyReady weights staged afterUnordered ⟨column, 95, 41⟩ :=
  ⟨by simp [afterUnordered, gain, empty, staged], by simp [staged],
    by simp [afterUnordered, gain, empty, Ne.symm unordered_ne_column], column_from_unordered⟩

private theorem short_column_sweep_ready :
    Repertoire.StudyReady weights staged afterShortColumn ⟨program, 19, 5⟩ :=
  ⟨by simp [afterShortColumn, afterUnordered, gain, empty, staged], by simp [staged],
    by simp [afterShortColumn, afterUnordered, gain, empty, Ne.symm unordered_ne_program,
      Ne.symm column_ne_program], sweep_from_short_column⟩

private theorem short_sweep_ready :
    Repertoire.StudyReady weights staged afterUnordered ⟨program, 99, 43⟩ :=
  ⟨by simp [afterUnordered, gain, empty, staged], by simp [staged],
    by simp [afterUnordered, gain, empty, Ne.symm unordered_ne_program], program_from_unordered⟩

/-- The common repertoire admits three checked paths with the same study peak. -/
theorem checked_study_charges :
    Study SkillCost.orderedCost (staged.ops weights ports)
      [⟨unorderedFacts, 59, 58⟩, ⟨digitFacts, 6, 5⟩, ⟨column, 93, 41⟩, ⟨program, 19, 5⟩]
      empty SkillCost.zero = some (fourProgramMastery, ⟨177, 58, 0, 0, 0⟩) ∧
    Study SkillCost.orderedCost (staged.ops weights ports)
      [⟨unorderedFacts, 59, 58⟩, ⟨column, 95, 41⟩, ⟨program, 19, 5⟩]
      empty SkillCost.zero = some (threeProgramMastery, ⟨173, 58, 0, 0, 0⟩) ∧
    Study SkillCost.orderedCost (staged.ops weights ports)
      [⟨unorderedFacts, 59, 58⟩, ⟨program, 99, 43⟩]
      empty SkillCost.zero = some (twoProgramMastery, ⟨158, 58, 0, 0, 0⟩) := by
  have first := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨staged_study.1, rfl, rfl⟩
  have second := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨staged_study.2.1, rfl, rfl⟩
  have third := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨staged_study.2.2.1, rfl, rfl⟩
  have fourth := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨staged_study.2.2.2, rfl, rfl⟩
  have shortColumn := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨short_column_ready, rfl, rfl⟩
  have sweepWithColumn :=
    (Repertoire.learn_eq_some_iff weights ports).mpr ⟨short_column_sweep_ready, rfl, rfl⟩
  have shortSweep := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨short_sweep_ready, rfl, rfl⟩
  constructor
  · simp only [study_cons, first, second, third, fourth, Option.bind_some, study_nil]
    rfl
  constructor
  · simp only [study_cons, first, shortColumn, sweepWithColumn, Option.bind_some, study_nil]
    rfl
  · simp only [study_cons, first, shortSweep, Option.bind_some, study_nil]
    rfl

private theorem terminal_license (repertoire : Repertoire limits)
    (mastered : MasteryState (Code limits))
    (inside : ∀ code, mastered code → code ∈ repertoire.vertices)
    (complete : mastered program) :
    Licensed repertoire.curriculum () mastered [[program]] := by
  have ideal : Ideal repertoire.toMasteryDAG mastered := ⟨inside, fun _ _ impossible => impossible.elim⟩
  exact ⟨ideal, by
    simpa [SkillModel.Available, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG]
      using And.intro complete (inside _ complete)⟩

/-- Check the identical sweep at each final state and count the available retrieval rivals. -/
theorem checked_calls (input : Nat × Nat) :
    ∃ directCharge fourCharge threeCharge twoCharge,
      (direct.ops weights ports).call directMastery () [[program]] input = some directCharge ∧
      (staged.ops weights ports).call fourProgramMastery () [[program]] input = some fourCharge ∧
      (staged.ops weights ports).call threeProgramMastery () [[program]] input = some threeCharge ∧
      (staged.ops weights ports).call twoProgramMastery () [[program]] input = some twoCharge ∧
      fourCharge.time = directCharge.time + 3 ∧
      threeCharge.time = directCharge.time + 2 ∧ twoCharge.time = directCharge.time + 1 := by
  obtain ⟨output, trace, ran, correct⟩ := solves_addition input
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ⟨_, ran⟩
  have played : play (machine limits) [[program]] (display input) =
      some (output, trace, [program]) := by simp [play, attempt, fired]
  have result (repertoire : Repertoire limits) (mastered : MasteryState (Code limits))
      (inside : ∀ code, mastered code → code ∈ repertoire.vertices)
      (complete : mastered program) :
      (repertoire.ops weights ports).call mastered () [[program]] input =
        some (assessCost (machine limits) weights repertoire.curriculum () mastered trace [program]) :=
    (exact_toPortCandidate_call (machine limits) weights repertoire.curriculum
      (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mpr
      ⟨terminal_license repertoire mastered inside complete, output, trace, [program], played,
        ⟨input.fst + input.snd, correct, rfl⟩, rfl⟩
  refine ⟨_, _, _, _, result direct directMastery ?_ (Or.inr rfl),
    result staged fourProgramMastery ?_ (Or.inr rfl),
    result staged threeProgramMastery ?_ (Or.inr rfl),
    result staged twoProgramMastery ?_ (Or.inr rfl), ?_⟩
  · simp [directMastery, gain, empty, direct]
  · simp [fourProgramMastery, afterCarryingColumn, afterOrdered, afterUnordered, gain, empty, staged, or_assoc]
  · rintro _ (((impossible | rfl) | rfl) | rfl)
    · exact impossible.elim
    · simp [staged]
    · simp [staged]
    · simp [staged]
  · rintro _ ((impossible | rfl) | rfl)
    · exact impossible.elim
    · simp [staged]
    · simp [staged]
  · have one : rivalCount direct.curriculum () directMastery = 1 := by
      simp [rivalCount, rivals, direct, Repertoire.curriculum, openCurriculum,
        Repertoire.toMasteryDAG, directMastery, gain]
    have four : rivalCount staged.curriculum () fourProgramMastery = 4 := by
      simp [rivalCount, rivals, staged, Repertoire.curriculum, openCurriculum,
        Repertoire.toMasteryDAG, fourProgramMastery, afterCarryingColumn, afterOrdered, afterUnordered, gain]
    have three : rivalCount staged.curriculum () threeProgramMastery = 3 := by
      simp [rivalCount, rivals, staged, Repertoire.curriculum, openCurriculum,
        Repertoire.toMasteryDAG, threeProgramMastery, afterShortColumn, afterUnordered, gain, empty,
        Ne.symm unordered_ne_ordered, ordered_ne_column, ordered_ne_program]
    have two : rivalCount staged.curriculum () twoProgramMastery = 2 := by
      simp [rivalCount, rivals, staged, Repertoire.curriculum, openCurriculum,
        Repertoire.toMasteryDAG, twoProgramMastery, afterUnordered, gain, empty,
        Ne.symm unordered_ne_ordered, ordered_ne_program, Ne.symm unordered_ne_column, column_ne_program]
    simp [assessCost, one, four, three, two, weights]

end Grade4.InkTriangle
