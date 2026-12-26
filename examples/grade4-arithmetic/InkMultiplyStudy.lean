import InkMultiply
import InkTriangle

/-! Preparing long multiplication through addition and smaller-first multiplication facts. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace Grade4.InkMultiply
open Ink Ink.Procedure Ink.Preparation SkillModel Comparison
open InkDecimal (Digit digitGlyph limits weights empty)

private def smallerFirst (row : Row limits) : Bool :=
  match row.2 with
  | [first, second] => decide (first.val ≤ second.val)
  | _ => false

private def smallerTable (table : Table limits) : Table limits :=
  { table with
    rows := table.rows.filter smallerFirst
    bounded := Nat.le_trans (List.length_filter_le _ _) table.bounded
    proper := ⟨table.proper.1.filter _, fun _ member =>
      table.proper.2 _ ((List.mem_filter.mp member).1)⟩ }

def unitsProductFacts : Code limits := .inferAt (smallerTable productLowFacts) .stop
def tensProductFacts : Code limits := .inferAt (smallerTable productHighFacts) .stop

abbrev afterAddFacts := gain empty InkTriangle.unorderedFacts
abbrev afterUnitsFacts := gain afterAddFacts unitsProductFacts
abbrev arithmeticFacts := gain afterUnitsFacts tensProductFacts
abbrev afterMultiplyColumn := gain arithmeticFacts column

theorem units_acquirable {mastered : Code limits → Prop} :
    Achievable weights mastered unitsProductFacts 59 58 :=
  ⟨_, Equivalent.refl _, .lookup (Or.inl rfl) .stop⟩

theorem tens_acquirable {mastered : Code limits → Prop} :
    Achievable weights mastered tensProductFacts 59 58 :=
  ⟨_, Equivalent.refl _, .lookup (Or.inl rfl) .stop⟩

/-- An isolated worked column supplies the four decimal digits used by the operation. -/
private def exercise (spacing : ColumnSpacing) (a b acc carry : Digit) : Board limits :=
  ⟨fun site =>
    if site = (0,-4) then some (digitGlyph a) else
    if site = (0,spacing.relayY) then some (digitGlyph b) else
    if site = (0,-3) then some (digitGlyph acc) else
    if site = (0,-2) then some (digitGlyph carry) else none,
    (0,0)⟩

private theorem exercise_completes (spacing : ColumnSpacing) (a b acc carry : Digit) :
    Completed (columnFor spacing) (exercise spacing a b acc carry) := by
  have fresh : ∀ target ∈ targetsFor spacing, sample (exercise spacing a b acc carry) target = none := by
    intro target member
    have shape := target_shape_for spacing target member
    simp only [sample, exercise, shift, Int.zero_add, Prod.mk.injEq]
    have relay : spacing.relayY = 0 ∨ spacing.relayY = 2 := by cases spacing <;> decide
    have stride : 2 ≤ spacing.stride := by cases spacing <;> decide
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨out, actions, ran, _, _⟩ :=
    columnFor_runs spacing (exercise spacing a b acc carry) 0 0 a b acc carry rfl
      (by cases spacing <;> rfl) (by cases spacing <;> rfl)
      (by cases spacing <;> rfl) (by cases spacing <;> rfl) fresh
  exact ⟨(out,true), actions, ran⟩

private def runLookups : List (Table limits) → Board limits → Option (Board limits)
  | [], input => some input
  | table :: rest, input => (fill table input).bind (runLookups rest)

private def entryAfter (scope : Board limits → Prop) :
    List (Table limits) → Board limits → Prop
  | [], input => scope input
  | table :: rest, input =>
    entryAfter (fun board => ∃ previous, scope previous ∧ fill table previous = some board) rest input

private theorem entered (priorTables : List (Table limits)) (scope : Board limits → Prop)
    (input output : Board limits) (entry : scope input)
    (worked : runLookups priorTables input = some output) : entryAfter scope priorTables output := by
  induction priorTables generalizing input scope with
  | nil =>
    simp only [runLookups, Option.some.injEq] at worked
    simpa [entryAfter, ← worked] using entry
  | cons table rest ih =>
    obtain ⟨mid, wrote, later⟩ := Option.bind_eq_some_iff.mp worked
    exact ih _ mid ⟨input, entry, wrote⟩ later

private def check (priorTables : List (Table limits)) (table : Table limits)
    (board : Board limits) (row : Row limits) : Option (Glyph limits) := do
  let entry ← runLookups priorTables board
  let cues ← table.inputs.mapM (sample entry)
  guard (cues = row.2)
  let output ← fill table entry
  sample output table.target

private def Checks (priorTables : List (Table limits)) (table : Table limits)
    (setup : Row limits → Board limits) : Prop :=
  ∀ i : Fin table.rows.length, check priorTables table (setup table.rows[i]) table.rows[i] =
    some table.rows[i].1

private theorem supported (priorTables : List (Table limits)) (table : Table limits)
    (scope : Board limits → Prop) (setup : Row limits → Board limits)
    (entry : ∀ row, scope (setup row)) (checked : Checks priorTables table setup) :
    FullySupported (entryAfter scope priorTables) table := by
  intro row member
  obtain ⟨i, within, rfl⟩ := List.getElem_of_mem member
  have result := checked ⟨i,within⟩
  simp only [check, bind, Option.bind_eq_some_iff, guard, pure] at result
  obtain ⟨input, reached, cues, sampled, accepted, guarded, out, filled, written⟩ := result
  have same : cues = table.rows[i].2 := by
    by_cases equal : cues = table.rows[i].2
    · exact equal
    · change (if cues = table.rows[i].2 then some () else none) = some accepted at guarded
      simp [equal] at guarded
  rw [same] at sampled
  exact ⟨input, out, entered priorTables scope _ _ (entry _) reached, sampled, filled, written⟩

private def cue (row : Row limits) (i : Nat) : Digit :=
  InkDecimal.units (((row.2[i]?).map Fin.val).getD 0)

private def productExercise (spacing : ColumnSpacing) (row : Row limits) : Board limits :=
  exercise spacing (cue row 0) (cue row 1) 0 0

private def firstSumExercise (spacing : ColumnSpacing) (row : Row limits) : Board limits :=
  exercise spacing 1 (cue row 1) (cue row 0) 0

private def secondSumExercise (spacing : ColumnSpacing) (row : Row limits) : Board limits :=
  exercise spacing 1 (cue row 1) 0 (cue row 0)

private theorem smallerLowSupported : FullySupported (fun _ => True) (smallerTable productLowFacts) :=
  supported [] _ _ (productExercise .adjacent) (fun _ => trivial) (by unfold Checks; decide +kernel)

private theorem smallerHighSupported : FullySupported (fun _ => True) (smallerTable productHighFacts) :=
  supported [] _ _ (productExercise .adjacent) (fun _ => trivial) (by unfold Checks; decide +kernel)

private theorem lowSupported (spacing : ColumnSpacing) :
    FullySupported (entryAfter (Completed (columnFor spacing)) []) spacing.lowTable := by
  cases spacing <;> apply supported [] _ _ (productExercise _)
    (fun _ => exercise_completes _ _ _ _ _)
  all_goals unfold Checks; decide +kernel

private theorem highSupported (spacing : ColumnSpacing) :
    FullySupported (entryAfter (Completed (columnFor spacing)) [spacing.lowTable]) spacing.highTable := by
  cases spacing <;> apply supported [_] _ _ (productExercise _)
    (fun _ => exercise_completes _ _ _ _ _)
  all_goals unfold Checks; decide +kernel

private theorem firstSumSupported (spacing : ColumnSpacing) :
    FullySupported (entryAfter (Completed (columnFor spacing)) [spacing.lowTable,spacing.highTable]) partialSumFacts := by
  cases spacing <;> apply supported [_,_] _ _ (firstSumExercise _)
    (fun _ => exercise_completes _ _ _ _ _)
  all_goals unfold Checks; decide +kernel

private theorem secondSumSupported (spacing : ColumnSpacing) :
    FullySupported (entryAfter (Completed (columnFor spacing)) [spacing.lowTable,spacing.highTable,partialSumFacts,partialLowFacts,partialCarryFacts]) finalSumFacts := by
  cases spacing <;> apply supported [_,_,_,_,_] _ _ (secondSumExercise _)
    (fun _ => exercise_completes _ _ _ _ _)
  all_goals unfold Checks; decide +kernel

private theorem assembleProduct (table : Table limits) (size : table.inputs.length = 2)
    (supported : FullySupported (fun _ => True) (smallerTable table))
    (nonempty : (smallerTable table).rows ≠ [])
    (known : arithmeticFacts (.inferAt (smallerTable table) .stop))
    (distinct : table.rows.Nodup)
    (bothOrders : table.rows.Perm
      ((smallerTable table).rows ++ (smallerTable table).rows.map (turn 0)).eraseDups) :
    Assembly (TrainedLookup arithmeticFacts) 2 table.rows 2 := by
  have ready : Assembly (TrainedLookup arithmeticFacts) 2 (smallerTable table).rows 0 :=
    .trained _ size ⟨_, rfl, nonempty, supported, _, known, Equivalent.refl _⟩
  exact (ready.join (ready.swap 0)).dedup distinct
    fun row => bothOrders.mem_iff.trans List.mem_eraseDups

private theorem lowAssembly : Assembly (TrainedLookup arithmeticFacts) 2 productLowFacts.rows 2 :=
  assembleProduct _ rfl smallerLowSupported (by decide +kernel) (Or.inl (Or.inr rfl))
    (by decide +kernel) (by decide +kernel)

private theorem highAssembly : Assembly (TrainedLookup arithmeticFacts) 2 productHighFacts.rows 2 :=
  assembleProduct _ rfl smallerHighSupported (by decide +kernel) (Or.inr rfl)
    (by decide +kernel) (by decide +kernel)

private theorem sumAssembly : Assembly (TrainedLookup arithmeticFacts) 2 InkDecimal.pairTable.rows 2 := by
  apply Ink.transfer InkTriangle.assemble_ordered
  intro table size known
  obtain ⟨other, same, nonempty, full, program, learned, equivalent⟩ := known
  exact .trained table size
    ⟨other,same,nonempty,full,program,Or.inl (Or.inl learned),equivalent⟩

private def advanceWork : ColumnSpacing → Nat
  | .adjacent => 2
  | .interleaved => 4

private theorem advanceDerives (spacing : ColumnSpacing) (scope : Board limits → Prop) :
    Derives weights arithmeticFacts scope spacing.advance (advanceWork spacing) 0 := by
  cases spacing
  · exact .move (.move .stop)
  · exact .move (.move (.move (.move .stop)))

local macro "prepare_column " spacing:term : tactic => `(tactic|
  exact .lookup (Or.inr ⟨lowSupported $spacing,lowAssembly⟩)
    (.lookup (Or.inr ⟨highSupported $spacing,highAssembly⟩)
      (.lookup (Or.inr ⟨firstSumSupported $spacing,sumAssembly⟩)
        (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
          (.lookup (Or.inr ⟨secondSumSupported $spacing,sumAssembly⟩)
            (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
              (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
                (.lookup (Or.inl rfl) (advanceDerives $spacing _)))))))))))))

theorem columnFor_from_arithmetic (spacing : ColumnSpacing) :
    Achievable weights arithmeticFacts (columnFor spacing) (186 + advanceWork spacing) 23 := by
  cases spacing with
  | adjacent =>
    refine ⟨columnFor .adjacent, Equivalent.refl _, ?_⟩
    prepare_column .adjacent
  | interleaved =>
    refine ⟨columnFor .interleaved, Equivalent.refl _, ?_⟩
    prepare_column .interleaved

theorem column_from_arithmetic : Achievable weights arithmeticFacts column 188 23 :=
  columnFor_from_arithmetic .adjacent

theorem interleaved_from_arithmetic :
    Achievable weights arithmeticFacts (columnFor .interleaved) 190 23 :=
  columnFor_from_arithmetic .interleaved

/-- Other tasks can supply the same addition facts before this column is studied. -/
theorem column_from_shared_facts {mastered : Code limits → Prop}
    (addition : mastered InkTriangle.unorderedFacts) (units : mastered unitsProductFacts)
    (tens : mastered tensProductFacts) : Achievable weights mastered column 188 23 :=
  column_from_arithmetic.monotone (by
    rintro _ (((absent | rfl) | rfl) | rfl)
    · exact absent.elim
    · exact addition
    · exact units
    · exact tens)

private theorem column_cold {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope column 580 103 := by
  exact .lookup (Or.inl rfl) (.lookup (Or.inl rfl)
    (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
      (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
        (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
          (.lookup (Or.inl rfl) (.move (.move .stop)))))))))))))

private theorem rewind_preparation {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope nextBand 13 2 :=
  .sweep (.move (.move .stop)) (.move (.move (.move (.move (.move (.move (.move .stop)))))))

private theorem scan_preparation {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope scan 6 2 :=
  .sweep (.move (.move .stop)) .stop

theorem program_cold : Achievable weights empty program 607 107 :=
  ⟨program, Equivalent.refl _, .sweep (.sweep column_cold rewind_preparation) scan_preparation⟩

/-- The enclosing loops reuse the same mastered column, whose call really occurs. -/
theorem program_from_mastered_column {mastered : Code limits → Prop}
    (known : Available mastered column) : Achievable weights mastered program 71 7 := by
  let input := display (0,0)
  have completed : Completed program input := by
    obtain ⟨out, acts, ran, _⟩ := solves_multiplication (0,0)
    exact ⟨(out,true), acts, ran⟩
  have outer : SweepHead (Completed program) headSensor partialProduct input ∧
      sees input headSensor = true :=
    ⟨.entry completed, by decide +kernel⟩
  have active : SweepHead (fun board => SweepHead (Completed program) headSensor partialProduct board ∧
      sees board headSensor = true) hasAccumulator column input ∧
      sees input hasAccumulator = true :=
    ⟨.entry outer, by decide +kernel⟩
  refine ⟨program, Equivalent.refl _, ?_⟩
  exact .sweep (.sweep (.reuse ⟨input, active⟩ known .stop) rewind_preparation)
    scan_preparation

theorem program_from_column : Achievable weights afterMultiplyColumn program 71 7 :=
  program_from_mastered_column ⟨column, Or.inr rfl, Equivalent.refl _⟩

private theorem low_ne_high : unitsProductFacts ≠ tensProductFacts := by
  intro same
  have ports := congrArg Table.target (Code.inferAt.inj same).1
  exact (by decide : (smallerTable productLowFacts).target ≠ (smallerTable productHighFacts).target) ports

private theorem add_ne_low : InkTriangle.unorderedFacts ≠ unitsProductFacts := by
  intro same
  have ports := congrArg Table.target (Code.inferAt.inj same).1
  exact (by decide : InkTriangle.unorderedTable.target ≠ (smallerTable productLowFacts).target) ports

private theorem add_ne_high : InkTriangle.unorderedFacts ≠ tensProductFacts := by
  intro same
  have ports := congrArg Table.target (Code.inferAt.inj same).1
  exact (by decide : InkTriangle.unorderedTable.target ≠ (smallerTable productHighFacts).target) ports

private theorem add_ne_column : InkTriangle.unorderedFacts ≠ column := by
  intro same
  cases (Code.inferAt.inj same).2

private theorem low_ne_column : unitsProductFacts ≠ column := by
  intro same
  cases (Code.inferAt.inj same).2

private theorem high_ne_column : tensProductFacts ≠ column := by
  intro same
  cases (Code.inferAt.inj same).2

private theorem add_ne_program : InkTriangle.unorderedFacts ≠ program := by intro same; cases same
private theorem low_ne_program : unitsProductFacts ≠ program := by intro same; cases same
private theorem high_ne_program : tensProductFacts ≠ program := by intro same; cases same
private theorem column_ne_program : column ≠ program := by intro same; cases same

def staged : Repertoire limits :=
  ⟨[InkTriangle.unorderedFacts, unitsProductFacts, tensProductFacts, column, program], by
    simp [low_ne_high, add_ne_low, add_ne_high, add_ne_column, low_ne_column, high_ne_column,
      add_ne_program, low_ne_program, high_ne_program, column_ne_program]⟩

theorem add_ready : Repertoire.StudyReady weights staged empty ⟨InkTriangle.unorderedFacts,59,58⟩ :=
  ⟨by simp [empty], by simp [staged], id, InkTriangle.unordered_acquirable⟩

theorem units_ready : Repertoire.StudyReady weights staged afterAddFacts ⟨unitsProductFacts,59,58⟩ :=
  ⟨by simp [gain, empty, staged], by simp [staged],
    by simp [gain, empty, Ne.symm add_ne_low], units_acquirable⟩

theorem tens_ready : Repertoire.StudyReady weights staged afterUnitsFacts ⟨tensProductFacts,59,58⟩ := by
  refine ⟨?_, by simp [staged], ?_, tens_acquirable⟩
  · rintro _ ((impossible | rfl) | rfl) <;> first | exact impossible.elim | simp [staged]
  · simp [gain, empty, Ne.symm add_ne_high, Ne.symm low_ne_high]

theorem column_ready : Repertoire.StudyReady weights staged arithmeticFacts ⟨column,188,23⟩ := by
  refine ⟨?_, by simp [staged], ?_, column_from_arithmetic⟩
  · rintro _ (((impossible | rfl) | rfl) | rfl) <;> first | exact impossible.elim | simp [staged]
  · simp [gain, empty, Ne.symm add_ne_column, Ne.symm low_ne_column, Ne.symm high_ne_column]

theorem program_ready : Repertoire.StudyReady weights staged afterMultiplyColumn ⟨program,71,7⟩ := by
  refine ⟨?_, by simp [staged], ?_, program_from_column⟩
  · rintro _ ((((impossible | rfl) | rfl) | rfl) | rfl) <;> first | exact impossible.elim | simp [staged]
  · simp [gain, empty, Ne.symm add_ne_program, Ne.symm low_ne_program,
      Ne.symm high_ne_program, Ne.symm column_ne_program]

/-- The checked study path starts without any arithmetic mastery and includes the addition facts. -/
theorem checked_study {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Contracts.Task (Input tag) (Output tag)}
    (ports : ∀ tag, Contracts.Port (tasks tag) (Board limits) (Board limits)) :
    Study SkillCost.orderedCost (staged.ops weights ports)
      [⟨InkTriangle.unorderedFacts,59,58⟩, ⟨unitsProductFacts,59,58⟩,
        ⟨tensProductFacts,59,58⟩, ⟨column,188,23⟩, ⟨program,71,7⟩]
      empty SkillCost.zero = some (gain afterMultiplyColumn program, ⟨436,58,0,0,0⟩) := by
  have add := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨add_ready,rfl,rfl⟩
  have units := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨units_ready,rfl,rfl⟩
  have tens := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨tens_ready,rfl,rfl⟩
  have mulColumn := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨column_ready,rfl,rfl⟩
  have finish := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨program_ready,rfl,rfl⟩
  simp only [study_cons, add, units, tens, mulColumn, finish, Option.bind_some, study_nil]
  rfl

end Grade4.InkMultiply
