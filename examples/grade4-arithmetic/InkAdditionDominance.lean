import InkDecimal
import InkRowSupport

/-! A separating preparation limit for the frozen addition task. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Grade4.InkAdditionDominance
open Ink SkillModel Contracts Comparison Ink.Preparation InkDecimal

private theorem ordered_count : pairTable.rows.length = 100 := by decide +kernel

private def DisplayChecks (table : Table limits) : Prop :=
  ∀ index : Fin table.rows.length, ∃ first second : Digit,
    let board := display (first.val, second.val)
    table.inputs.mapM (sample board) = some table.rows[index.val].2 ∧
      (fill table board).bind (fun output => sample output table.target) =
        some table.rows[index.val].1

private theorem ordered_display_checks : DisplayChecks pairTable := by
  unfold DisplayChecks
  decide +kernel

private theorem column_acquired_directly {mastered : Code limits → Prop} :
    Achievable weights mastered column 193 103 :=
  ⟨column, Procedure.Equivalent.refl _, .lookup finish_cold⟩

private theorem entered_parts {sensor : Sensor limits} {body rest : Code limits}
    {board : Board limits} {output : Board limits × Bool} {actions : List (Procedure.Action limits)}
    {trace : Trace (Code limits)} {fuel : Nat}
    (guard : sees board sensor = true)
    (ran : Procedure.evaluate (fuel + 1) (.sweep sensor body rest) board =
      some (output, actions, trace)) :
    ∃ returned bodyActions tailActions, Procedure.Runs body board returned bodyActions ∧
      actions = .sweepTest sensor true :: (bodyActions ++ .sweepReturn returned.2 :: tailActions) := by
  simp only [Procedure.evaluate, guard, ite_true, bind, Option.bind, pure] at ran
  cases ranBody : Procedure.evaluate fuel body board with
  | none => simp [ranBody] at ran
  | some bodyResult =>
    obtain ⟨returned, bodyActions, bodyTrace⟩ := bodyResult
    rw [ranBody] at ran
    dsimp only at ran
    by_cases committed : returned.2 = true
    · rw [ite_eq_left committed] at ran
      cases ranTail : Procedure.evaluate fuel (.sweep sensor body rest) returned.1 with
      | none => simp [ranTail] at ran
      | some tailResult =>
        obtain ⟨final, tailActions, tailTrace⟩ := tailResult
        simp only [ranTail, Option.some.injEq, Prod.mk.injEq] at ran
        exact ⟨returned, bodyActions, tailActions, ⟨fuel, bodyTrace, ranBody⟩, ran.2.1.symm⟩
    · rw [ite_eq_right committed] at ran
      simp only [Option.some.injEq, Prod.mk.injEq] at ran
      exact ⟨returned, bodyActions, [], ⟨fuel, bodyTrace, ranBody⟩, ran.2.1.symm⟩

private theorem sweep_first_lookup
    {code : Code limits} {board : Board limits} {output : Board limits × Bool}
    {sensor : Sensor limits} {target : Offset limits} {inputs : List (Offset limits)}
    {written : Option (Glyph limits)} {actions : List (Procedure.Action limits)}
    (ran : Procedure.Runs code board output
      (.sweepTest sensor true :: .lookup target inputs written :: actions)) :
    ∃ body rest table tail updated,
      code = .sweep sensor body rest ∧ body = .inferAt table tail ∧
      table.inputs = inputs ∧ fill table board = some updated ∧
      sample updated table.target = written := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [Procedure.evaluate] at ran
  | succ fuel =>
    cases code with
    | stop => simp [Procedure.evaluate] at ran
    | move step next =>
      simp only [Procedure.evaluate, bind, Option.bind, pure] at ran
      split at ran <;> simp_all
    | inferAt table next =>
      simp only [Procedure.evaluate, bind, Option.bind, pure] at ran
      split at ran <;> try simp_all
      split at ran <;> simp_all
    | require seen next =>
      simp only [Procedure.evaluate, bind, Option.bind, pure] at ran
      split at ran
      · split at ran <;> simp_all
      · simp_all
    | sweep guard body rest =>
      by_cases entered : sees board guard = true
      · obtain ⟨returned, bodyActions, tailActions, ranBody, shape⟩ := entered_parts entered ran
        have actionHeads := List.cons.inj shape
        have guardEq := (Procedure.Action.sweepTest.inj actionHeads.1).1
        subst guard
        cases bodyActions with
        | nil => simp at actionHeads
        | cons first later =>
          simp only [List.cons_append, List.cons.injEq] at actionHeads
          have starts : first = .lookup target inputs written := actionHeads.2.1.symm
          subst first
          obtain ⟨table, tail, updated, bodyEq, _, inputsEq, filled, wrote⟩ :=
            Procedure.first_lookup ranBody
          exact ⟨body, rest, table, tail, updated, rfl, bodyEq, inputsEq, filled, wrote⟩
      · have notEntered : sees board guard = false := Bool.eq_false_iff.mpr entered
        simp only [Procedure.evaluate, notEntered, Bool.false_eq_true, ite_false, bind, Option.bind, pure] at ran
        cases h : Procedure.evaluate fuel rest board <;> simp_all


private theorem lookup_head {table : Table limits} {rest : Code limits}
    {board updated : Board limits} {output : Board limits × Bool}
    {actions : List (Procedure.Action limits)}
    (filled : fill table board = some updated)
    (ran : Procedure.Runs (.inferAt table rest) board output actions) :
    ∃ tail, actions = .lookup table.target table.inputs (sample updated table.target) :: tail := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [Procedure.evaluate] at ran
  | succ fuel =>
    simp only [Procedure.evaluate, filled, bind, Option.bind, pure] at ran
    cases next : Procedure.evaluate fuel rest updated with
    | none => simp [next] at ran
    | some result =>
      obtain ⟨final, tail, tailTrace⟩ := result
      simp only [next, Option.some.injEq, Prod.mk.injEq] at ran
      exact ⟨tail, ran.2.1.symm⟩

/-- Every displayed addition row occurs in the first table of an equivalent sweep. -/
private theorem equivalent_lookup {realization : Code limits}
    (same : Procedure.Equivalent realization program) {row : Row limits}
    (member : row ∈ pairTable.rows) :
    ∃ table rest tail, realization = .sweep hasColumn (.inferAt table tail) rest ∧
      table.inputs = pairTable.inputs ∧ row ∈ table.rows := by
  obtain ⟨index, within, rfl⟩ := List.getElem_of_mem member
  obtain ⟨a, b, read, effect⟩ := ordered_display_checks ⟨index, within⟩
  let board := display (a.val, b.val)
  obtain ⟨updated, filled, wrote⟩ := Option.bind_eq_some_iff.mp effect
  obtain ⟨out, trace, checked, _⟩ := solves_addition (a.val, b.val)
  obtain ⟨actions, labelled⟩ := Procedure.eval_iff_exists_actions.mp checked
  have run : Procedure.Runs program board (out, true) actions := ⟨_, trace, labelled⟩
  obtain ⟨fuel, trace, ran⟩ := run
  cases fuel with
  | zero => simp [Procedure.evaluate] at ran
  | succ fuel =>
    obtain ⟨returned, writtenActions, tailActions, ranBody, shape⟩ :=
      entered_parts (rest := .stop) (body := column) (sweep_starts_digit_pair a b).2 ran
    obtain ⟨tail, head⟩ := lookup_head (rest := finishColumn) filled ranBody
    rw [head, wrote] at shape
    simp only [List.cons_append] at shape
    have original : Procedure.Runs program board (out, true) actions := ⟨fuel + 1, trace, ran⟩
    have alternative := (same _ _ _).mpr original
    rw [shape] at alternative
    obtain ⟨_, rest, table, restBody, newOutput, starts, body, inputs, executed, written⟩ :=
      sweep_first_lookup alternative
    rw [body] at starts
    exact ⟨table, rest, restBody, starts, inputs,
      observedRow_mem (scope := fun _ => True)
        ⟨board, newOutput, trivial, inputs.symm ▸ read, executed, written⟩⟩

private theorem sweep_lookup_peak {scope : Board limits → Prop} {table : Table limits}
    {sensor : Sensor limits} {code tail rest : Code limits} {work peak : Nat}
    (derives : Derives weights empty scope code work peak)
    (starts : code = .sweep sensor (.inferAt table tail) rest) (width : table.inputs.length = 2) (rows : 100 ≤ table.rows.length) : 105 ≤ peak := by
  cases derives with
  | stop | move | probe | lookup => cases starts
  | sweep child _ =>
    cases starts
    have bodyPeak := child.firstLookup_peak
    simp only [weights, Ink.lookup, width, Nat.one_mul] at bodyPeak
    simp only [weights, heldBodyPeak]
    omega
  | reuse _ known _ =>
    obtain ⟨_, impossible, _⟩ := known
    exact impossible.elim

/-- Unprepared study needs at least the first table's 100 rows and the sweep holdings. -/
theorem direct_peak_lower_bound {work peak : Nat}
    (achievable : Achievable weights empty program work peak) : 105 ≤ peak := by
  obtain ⟨realization, same, derives⟩ := achievable
  obtain ⟨table, rest, tail, rfl, inputs, _⟩ := equivalent_lookup same
    (by decide +kernel : (0, [0, 0]) ∈ pairTable.rows)
  have included : pairTable.rows ⊆ table.rows := by
    intro row member
    obtain ⟨otherTable, _, _, shape, _, observed⟩ := equivalent_lookup same member
    exact (Code.inferAt.inj (Code.sweep.inj shape).2.1).1 ▸ observed
  have rows := List.Nodup.length_le_of_subset (by decide +kernel : pairTable.rows.Nodup) included
  rw [ordered_count] at rows
  exact sweep_lookup_peak derives rfl (congrArg List.length inputs) rows


private theorem direct_study_peak {sequence : List (Repertoire.StudyStep limits)}
    {mastered : MasteryState (Code limits)} {charge : SkillCost}
    (studied : Study SkillCost.orderedCost (direct.ops weights ports) sequence empty SkillCost.zero =
      some (mastered, charge)) (known : mastered program) : 105 ≤ charge.peak := by
  cases sequence with
  | nil =>
    rw [study_nil] at studied
    cases Option.some.inj studied
    exact False.elim known
  | cons step rest =>
    rw [study_cons] at studied
    obtain ⟨⟨state, firstCharge⟩, learned, later⟩ := Option.bind_eq_some_iff.mp studied
    obtain ⟨⟨_, member, _, achievable⟩, _, rfl⟩ :=
      (Repertoire.learn_eq_some_iff weights ports).mp learned
    have equal : step.target = program := List.mem_singleton.mp member
    rw [equal] at achievable
    exact Nat.le_trans (direct_peak_lower_bound achievable)
      (study_le SkillCost.orderedCost (direct.ops weights ports) later).2.1

variable {Continuation : Type}

private def exam : Demand Unit Continuation := Demand.terminal ()

private def observedPeak : Limit SkillCost (fun _ : Unit => Nat × Nat)
    (exam (Continuation := Continuation)) :=
  fun _ _ charge => charge.peak ≤ 103

/-- Offer just the carrying column and the complete sweep. -/
def twoProgramRepertoire : Repertoire limits :=
  ⟨[column, program], by simp [column, program]⟩

private abbrev beforeSweep := gain empty column

private abbrev columnAndSweep := gain beforeSweep program

private theorem sweep_from_column : Achievable weights beforeSweep program 19 5 := by
  refine ⟨program, Procedure.Equivalent.refl _, ?_⟩
  exact .sweep (.reuse ⟨_, sweep_starts_digit_pair 0 0⟩
    ⟨column, Or.inr rfl, Procedure.Equivalent.refl _⟩ .stop) .stop

private theorem two_program_study :
    Study SkillCost.orderedCost (twoProgramRepertoire.ops weights ports)
      [⟨column, 193, 103⟩, ⟨program, 19, 5⟩] empty SkillCost.zero =
      some (columnAndSweep, ⟨212, 103, 0, 0, 0⟩) := by
  have first : Repertoire.StudyReady weights twoProgramRepertoire empty
      ⟨column, 193, 103⟩ :=
    ⟨fun _ h => h.elim, by simp [twoProgramRepertoire], id, column_acquired_directly⟩
  have next : Repertoire.StudyReady weights twoProgramRepertoire beforeSweep ⟨program, 19, 5⟩ :=
    ⟨by simp [beforeSweep, gain, empty, twoProgramRepertoire], by simp [twoProgramRepertoire],
      by simp [beforeSweep, gain, empty, program, column],
      sweep_from_column⟩
  have learnedFirst := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨first, rfl, rfl⟩
  have learnedNext := (Repertoire.learn_eq_some_iff weights ports).mpr ⟨next, rfl, rfl⟩
  simp only [study_cons, learnedFirst, learnedNext, Option.bind_some, study_nil]
  rfl

private theorem two_program_call (input : Nat × Nat) :
    ∃ charge, (twoProgramRepertoire.ops weights ports).call columnAndSweep
      () [[program]] input = some charge ∧ charge.peak = 0 := by
  obtain ⟨output, trace, ran, correct⟩ := solves_addition input
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ⟨_, ran⟩
  have played : play (machine limits) [[program]] (display input) =
      some (output, trace, [program]) := by simp [play, attempt, fired]
  have inside : ∀ code, columnAndSweep code → code ∈ twoProgramRepertoire.vertices := by
    change ∀ code, gain beforeSweep program code → _
    simp [beforeSweep, gain, empty, twoProgramRepertoire]
  have ideal : Ideal twoProgramRepertoire.toMasteryDAG columnAndSweep :=
    ⟨inside, fun _ _ impossible => impossible.elim⟩
  have complete : columnAndSweep program := Or.inr rfl
  have licensed : Licensed twoProgramRepertoire.curriculum () columnAndSweep [[program]] :=
    ⟨ideal, by
      simpa [SkillModel.Available, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG]
        using And.intro complete (inside _ complete)⟩
  refine ⟨_, (exact_toPortCandidate_call (machine limits) weights twoProgramRepertoire.curriculum
    (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mpr
      ⟨licensed, output, trace, [program], played, (acceptance_iff _ _).2 correct, rfl⟩, rfl⟩

private theorem two_program_passes :
    Repertoire.Passes weights ports twoProgramRepertoire (exam (Continuation := Continuation)) observedPeak := by
  intro observation _
  refine ⟨([⟨column, 193, 103⟩, ⟨program, 19, 5⟩],
    fun _ _ => [[program]], fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  refine ⟨⟨_, _, two_program_study, ?_⟩, fun _ impossible => by cases impossible⟩
  rintro ⟨⟩ _ input
  obtain ⟨charge, called, chargePeak⟩ := two_program_call input
  refine ⟨charge, called, ⟨?_, fun _ impossible => by cases impossible⟩,
    fun _ impossible => impossible.elim⟩
  change max 103 charge.peak ≤ 103
  omega

private theorem direct_fails :
    ¬ Repertoire.Passes weights ports direct (exam (Continuation := Continuation)) observedPeak := by
  intro passes
  obtain ⟨⟨sequence, methods, _⟩, plays⟩ := passes () ⟨(), trivial, rfl⟩
  obtain ⟨⟨mastered, studyCharge, studied, calls⟩, _⟩ := plays ⟨(), trivial⟩ rfl
  obtain ⟨callCharge, called, ⟨within, _⟩, _⟩ := calls () rfl (0, 0)
  obtain ⟨⟨_, nonempty, retrievable⟩, _⟩ :=
    (exact_toPortCandidate_call (machine limits) weights direct.curriculum
      (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mp called
  obtain ⟨queue, member⟩ := List.exists_mem_of_ne_nil (methods () rfl) nonempty
  obtain ⟨populated, licensed⟩ := retrievable queue member
  obtain ⟨retrieved, present⟩ := List.exists_mem_of_ne_nil queue populated
  obtain ⟨known, indexed⟩ := licensed retrieved present
  have equal : retrieved = program := by
    simpa [Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG, direct] using indexed
  have lower := direct_study_peak studied (equal ▸ known)
  change max studyCharge.peak callCharge.peak ≤ 103 at within
  omega

private theorem strictly_dominates_of_two_programs {repertoire : Repertoire limits}
    (included : ∀ method, method ∈ twoProgramRepertoire.vertices → method ∈ repertoire.vertices)
    : Repertoire.StrictlyDominates weights ports Continuation repertoire direct := by
  refine ⟨Repertoire.dominates_of_inclusion weights ports ?_, ?_⟩
  · intro method member
    exact included method (List.mem_cons_of_mem _ member)
  · have downward : Downward SkillCost.orderedCost (observedPeak (Continuation := Continuation)) :=
      fun _ _ _ _ smaller within => Nat.le_trans smaller.2.1 within
    have lifted := (Repertoire.dominates_iff_downward_limits weights ports).mp
      (Repertoire.dominates_of_inclusion weights ports included) exam observedPeak downward
      two_program_passes
    exact (Repertoire.hasGain_iff_separating_limit weights ports).mpr
      ⟨exam, observedPeak, downward, lifted, direct_fails⟩

/-- The carrying column suffices as added repertoire content for strict dominance. -/
theorem two_programs_strictly_dominate :
    Repertoire.StrictlyDominates weights ports Continuation twoProgramRepertoire direct :=
  strictly_dominates_of_two_programs (fun _ member => member)

/-- The repertoire with digit facts preserves the carrying-column gain under the same addition ports. -/
theorem staged_strictly_dominates :
    Repertoire.StrictlyDominates weights ports Continuation staged direct := by
  apply strictly_dominates_of_two_programs
  intro method member
  simp only [twoProgramRepertoire, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [staged]

end Grade4.InkAdditionDominance
