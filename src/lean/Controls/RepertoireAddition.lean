import Repertoire
import InkRowSupport
import InkSequence
import Controls.TableStaging

/-! Ternary addition with a triangular subtable. -/

set_option autoImplicit false

namespace RepertoireAddition
open Ink SkillModel Contracts Comparison TableStaging

/-- Offer the full addition table alone. -/
def direct : Repertoire limits := ⟨[lesson fullTable], by simp⟩

private theorem distinct : lesson halfTable ≠ lesson fullTable := by
  intro equal
  exact (by decide : halfTable.rows ≠ fullTable.rows)
    (congrArg Table.rows (Code.inferAt.inj equal).1)

/-- Offer both tables without prerequisites. -/
def withTriangle : Repertoire limits :=
  ⟨[lesson halfTable, lesson fullTable], by simp [distinct]⟩

private noncomputable abbrev runOps (repertoire : Repertoire limits) := repertoire.ops prices ports
private abbrev afterTriangle := gain empty (lesson halfTable)
private abbrev afterDirect := gain empty (lesson fullTable)
private abbrev afterBoth := gain afterTriangle (lesson fullTable)

private def directStep : Repertoire.StudyStep limits := ⟨lesson fullTable, 13, 12⟩
private def triangleStep : Repertoire.StudyStep limits := ⟨lesson halfTable, 10, 9⟩
private def finishStep : Repertoire.StudyStep limits := ⟨lesson fullTable, 13, 12⟩

private theorem support_of_checks (table : Table limits) (scope : Board limits → Prop)
    (covered : ∀ (input : Input) output, fill table ((ports ()).display input) = some output →
      scope ((ports ()).display input))
    (checks : ∀ index : Fin table.rows.length, ∃ first second : Fin 3,
      let board := (ports ()).display (first, second)
      table.inputs.mapM (sample board) = some table.rows[index.val].2 ∧
        (fill table board).bind (fun output => sample output table.target) =
          some table.rows[index.val].1) :
    FullySupported scope table := by
  intro row member
  obtain ⟨index, inBounds, rfl⟩ := List.getElem_of_mem member
  obtain ⟨first, second, read, effect⟩ := checks ⟨index, inBounds⟩
  obtain ⟨output, filled, written⟩ := Option.bind_eq_some_iff.mp effect
  exact ⟨(ports ()).display (first, second), output, covered (first, second) output filled, read, filled, written⟩

private theorem full_supported : FullySupported (Preparation.Completed (lesson fullTable)) fullTable :=
  support_of_checks fullTable _ (by
    intro input _ _
    obtain ⟨output, ran, _⟩ := eval_marks input
    obtain ⟨actions, labelled⟩ := Procedure.eval_iff_exists_actions.mp ran
    exact ⟨(output, true), actions, 2, [lookup fullTable], labelled⟩) (by decide)

private theorem learn_direct :
    (runOps direct).learn empty directStep = some (afterDirect, ⟨13, 12, 0, 0, 0⟩) := by
  apply (Repertoire.learn_eq_some_iff prices ports).mpr
  refine ⟨⟨fun _ impossible => impossible.elim, List.mem_cons_self, id, ?_⟩, rfl, rfl⟩
  exact ⟨_, Procedure.Equivalent.refl _, Preparation.Derives.lookup .stop⟩

private theorem learn_triangle :
    (runOps withTriangle).learn empty triangleStep = some (afterTriangle, ⟨10, 9, 0, 0, 0⟩) := by
  apply (Repertoire.learn_eq_some_iff prices ports).mpr
  refine ⟨⟨fun _ impossible => impossible.elim, List.mem_cons_self, id, ?_⟩, rfl, rfl⟩
  exact ⟨_, Procedure.Equivalent.refl _, Preparation.Derives.lookup .stop⟩

private theorem learn_after_triangle :
    (runOps withTriangle).learn afterTriangle finishStep = some (afterBoth, ⟨13, 12, 0, 0, 0⟩) := by
  apply (Repertoire.learn_eq_some_iff prices ports).mpr
  refine ⟨⟨?_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩, rfl, rfl⟩
  · rintro _ (impossible | rfl)
    · exact impossible.elim
    · exact List.mem_cons_self
  · simpa [finishStep, gain, empty] using Ne.symm distinct
  · exact ⟨_, Procedure.Equivalent.refl _, Preparation.Derives.lookup .stop⟩

private theorem study_with_triangle :
    Study SkillCost.orderedCost (runOps withTriangle) [triangleStep, finishStep]
      empty SkillCost.zero = some (afterBoth, ⟨23, 12, 0, 0, 0⟩) := by
  simp only [study_cons, learn_triangle, learn_after_triangle, Option.bind_some, study_nil]
  rfl

private theorem terminal_call (repertoire : Repertoire limits)
    (mastered : MasteryState (Code limits)) (ideal : Ideal repertoire.toMasteryDAG mastered)
    (known : mastered (lesson fullTable)) (input : Input) :
    (runOps repertoire).call mastered () [[lesson fullTable]] input =
      some ⟨0, 0, 4 + (rivalCount repertoire.curriculum () mastered - 1), 3, 1⟩ := by
  obtain ⟨output, ran, correct, _⟩ := eval_marks input
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ⟨2, ran⟩
  have played : play (machine limits) [[lesson fullTable]] ((ports ()).display input) =
      some (output, [lookup fullTable], [lesson fullTable]) := by simp [play, attempt, fired]
  have license : Licensed repertoire.curriculum () mastered [[lesson fullTable]] :=
    ⟨ideal, by
      simpa [Available, Repertoire.curriculum, openCurriculum] using And.intro known (ideal.1 _ known)⟩
  apply (exact_toPortCandidate_call (machine limits) prices repertoire.curriculum
    (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mpr
  refine ⟨license, output, _, _, played, correct, ?_⟩
  have automatic : easy (machine limits) mastered (lesson fullTable) :=
    ⟨_, known, _, List.mem_cons_self, rfl⟩
  have cold_zero : cold (machine limits) mastered (.inferAt fullTable .stop) = 0 :=
    cold_eq_zero_of_easy (machine limits) automatic
  have width : fullTable.inputs.length = 2 := rfl
  simp [assessCost, SkillModel.measure, momentLive, prices, lookup, width, cold_zero,
    List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

private theorem triangle_call (input : Input) :
    (runOps withTriangle).call afterBoth () [[lesson fullTable]] input = some ⟨0, 0, 5, 3, 1⟩ := by
  have count : rivalCount withTriangle.curriculum () afterBoth = 2 := by
    simp [rivalCount, rivals, withTriangle, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG, gain, empty]
  simpa only [count] using terminal_call withTriangle afterBoth
    (by simp [Ideal, withTriangle, Repertoire.toMasteryDAG, gain, empty]) (Or.inr rfl) input

private theorem equivalent_lookup {realization : Code limits}
    (same : Procedure.Equivalent realization (lesson fullTable)) {row : Row limits}
    (member : row ∈ fullTable.rows) :
    ∃ rule rest, realization = .inferAt rule rest ∧ rule.inputs = fullTable.inputs ∧
      row ∈ rule.rows := by
  obtain ⟨board, output, _, read, filled, written⟩ := full_supported row member
  have original := Procedure.standalone_lookup_runs filled
  obtain ⟨rule, rest, updated, shape, _, inputs, ran, wrote⟩ :=
    Procedure.first_lookup ((same _ _ _).mpr original)
  exact ⟨rule, rest, shape, inputs,
    observedRow_mem (scope := fun _ => True) ⟨board, updated, trivial, inputs.symm ▸ read, ran,
      wrote.trans written⟩⟩

private theorem first_lookup_peak_of_unavailable
    {mastered : MasteryState (Code limits)} {scope : Board limits → Prop}
    {code : Code limits} {work peak : Nat} {rule : Table limits} {rest : Code limits}
    {input : Board limits}
    (derived : Preparation.Derives prices mastered scope code work peak)
    (starts : code = .inferAt rule rest)
    (finished : Preparation.Completed code input)
    (unavailable : ∀ source, mastered source → ¬ Preparation.Completed source input) :
    prices.slot * (lookup rule).shared + prices.focus * max 1 rule.rows.length ≤ peak := by
  cases derived with
  | stop | move | probe | sweep => cases starts
  | lookup _ =>
    cases starts
    exact Nat.le_max_left _ _
  | reuse _ known _ =>
    obtain ⟨source, board, output, actions, learned, rfl, ran⟩ :=
      Procedure.mastered_source_runs (scope := (· = input))
        (fun _ equal => equal.symm ▸ finished) ⟨input, rfl⟩ known
    exact (unavailable source learned ⟨output, actions, ran⟩).elim

private def outsideTriangle : Board limits := (ports ()).display (2, 0)

private theorem full_peak {mastered : MasteryState (Code limits)} {work peak : Nat}
    (achievable : Preparation.Achievable prices mastered (lesson fullTable) work peak)
    (unavailable : ∀ source, mastered source → ¬ Preparation.Completed source outsideTriangle) :
    12 ≤ peak := by
  obtain ⟨realization, same, derives⟩ := achievable
  obtain ⟨rule, rest, rfl, inputs, _⟩ := equivalent_lookup same
    (by decide : (0, [0, 0]) ∈ fullTable.rows)
  have included : fullTable.rows ⊆ rule.rows := by
    intro row member
    obtain ⟨otherRule, _, shape, _, inOther⟩ := equivalent_lookup same member
    exact (Code.inferAt.inj shape).1 ▸ inOther
  have count := List.Nodup.length_le_of_subset (by decide : fullTable.rows.Nodup) included
  have finished : Preparation.Completed (.inferAt rule rest) outsideTriangle := by
    obtain ⟨output, filled⟩ := Option.isSome_iff_exists.mp
      (by decide : (fill fullTable outsideTriangle).isSome = true)
    exact ⟨_, _, (same _ _ _).mpr (Procedure.standalone_lookup_runs filled)⟩
  have bound := first_lookup_peak_of_unavailable derives rfl finished unavailable
  have width : rule.inputs.length = 2 := congrArg List.length inputs
  change 9 ≤ rule.rows.length at count
  simp [prices, lookup, width] at bound
  omega

/-- The triangle gives no full-table peak discount in any equivalent realization. -/
theorem peak_after_triangle {work peak : Nat}
    (achievable : Preparation.Achievable prices afterTriangle (lesson fullTable) work peak) :
    12 ≤ peak := by
  apply full_peak achievable
  rintro source (impossible | rfl)
  · exact impossible.elim
  · rintro ⟨output, actions, fuel, trace, ran⟩
    have noFill : fill halfTable outsideTriangle = none :=
      Option.isNone_iff_eq_none.mp (by decide)
    cases fuel <;> simp [lesson, Procedure.evaluate, noFill] at ran

theorem direct_study_peak {sequence : List (Repertoire.StudyStep limits)}
    {mastered : MasteryState (Code limits)} {charge : SkillCost}
    (studied : Study SkillCost.orderedCost (runOps direct) sequence empty SkillCost.zero =
      some (mastered, charge)) (known : mastered (lesson fullTable)) :
    12 ≤ charge.peak := by
  cases sequence with
  | nil =>
    rw [study_nil] at studied
    cases Option.some.inj studied
    exact False.elim known
  | cons step rest =>
    rw [study_cons] at studied
    obtain ⟨⟨state, firstCharge⟩, learned, later⟩ := Option.bind_eq_some_iff.mp studied
    obtain ⟨⟨_, member, _, achievable⟩, _, rfl⟩ :=
      (Repertoire.learn_eq_some_iff prices ports).mp learned
    have equal : step.target = lesson fullTable := List.mem_singleton.mp member
    rw [equal] at achievable
    exact Nat.le_trans (full_peak achievable (fun _ impossible => impossible.elim)) (study_le SkillCost.orderedCost (runOps direct) later).2.1

variable {Continuation : Type}

private def exam : Demand Unit Continuation := Demand.terminal ()

/-- Offering another lesson preserves all passes by repertoire inclusion. -/
theorem dominates : Repertoire.Dominates prices ports Continuation withTriangle direct :=
  Repertoire.dominates_of_inclusion prices ports fun _ member => List.mem_cons_of_mem _ member

/-- Direct study spends thirteen units at peak twelve. Each assessment costs four ticks. -/
theorem direct_charges (input : Input) :
    Study SkillCost.orderedCost (runOps direct) [directStep] empty SkillCost.zero =
      some (afterDirect, ⟨13, 12, 0, 0, 0⟩) ∧
    (runOps direct).call afterDirect () [[lesson fullTable]] input = some ⟨0, 0, 4, 3, 1⟩ := by
  constructor
  · simp only [study_cons, learn_direct, Option.bind_some, study_nil]
    rfl
  · have count : rivalCount direct.curriculum () afterDirect = 1 := by
      simp [rivalCount, rivals, direct, Repertoire.curriculum, openCurriculum,
        Repertoire.toMasteryDAG, gain, empty]
    simpa only [count] using terminal_call direct afterDirect
      (by simp [Ideal, direct, Repertoire.toMasteryDAG, gain, empty]) (Or.inr rfl) input

/-- Studying the subtable first spends twenty-three units at peak twelve.
Each assessment costs four ticks plus one unit for the retrieval rival. -/
theorem triangle_charges (input : Input) :
    Study SkillCost.orderedCost (runOps withTriangle) [triangleStep, finishStep]
      empty SkillCost.zero = some (afterBoth, ⟨23, 12, 0, 0, 0⟩) ∧
    (runOps withTriangle).call afterBoth () [[lesson fullTable]] input = some ⟨0, 0, 5, 3, 1⟩ :=
  ⟨study_with_triangle, triangle_call input⟩
end RepertoireAddition
