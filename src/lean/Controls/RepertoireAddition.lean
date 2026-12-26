import Repertoire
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

private theorem learn {repertoire : Repertoire limits} {mastered : MasteryState (Code limits)}
    {rule : Table limits} (ideal : Ideal repertoire.toMasteryDAG mastered)
    (frontier : Front repertoire.toMasteryDAG mastered (lesson rule))
    (units : Nat) (width : rule.inputs.length = 2)
    (demand_eq : cold (machine limits) mastered (lesson rule) = units) :
    (runOps repertoire).learn mastered (lesson rule) =
      some (gain mastered (lesson rule), ⟨4 + units, 3 + units, 0, 0, 0⟩) := by
  apply (exact_toPortCandidate_learn (machine limits) prices repertoire.curriculum
    (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mpr
  refine ⟨⟨4 + units, 3 + units, 1⟩, ⟨ideal, frontier, rfl, ?_⟩, rfl⟩
  symm
  unfold lesson
  rw [tableStudy, width]
  simp only [prices, Nat.one_mul]
  change Effort.mk (4 + cold (machine limits) mastered (lesson rule))
    (3 + cold (machine limits) mastered (lesson rule)) 1 = _
  rw [demand_eq]

private theorem learn_direct :
    (runOps direct).learn empty (lesson fullTable) = some (afterDirect, ⟨13, 12, 0, 0, 0⟩) := by
  exact learn (by simp [Ideal, empty]) (by simp [Front, direct, Repertoire.toMasteryDAG, empty])
    9 rfl half_suffices.1

private theorem learn_triangle :
    (runOps withTriangle).learn empty (lesson halfTable) = some (afterTriangle, ⟨10, 9, 0, 0, 0⟩) := by
  apply learn (by simp [Ideal, empty])
    (by simp [Front, withTriangle, Repertoire.toMasteryDAG, empty]) 6 rfl
  exact shattered (easy (machine limits) empty) halfTable (by simp [easy, empty]) (by decide)

private theorem learn_after_triangle :
    (runOps withTriangle).learn afterTriangle (lesson fullTable) = some (afterBoth, ⟨6, 5, 0, 0, 0⟩) := by
  exact learn (by simp [Ideal, withTriangle, Repertoire.toMasteryDAG, gain, empty])
    (by simp [Front, withTriangle, Repertoire.toMasteryDAG, gain, empty, Ne.symm distinct])
    2 rfl half_suffices.2

private theorem study_with_triangle :
    Study SkillCost.orderedCost (runOps withTriangle) [lesson halfTable, lesson fullTable]
      empty SkillCost.zero = some (afterBoth, ⟨16, 9, 0, 0, 0⟩) := by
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

private theorem direct_study_peak {sequence : List (Code limits)} {mastered : MasteryState (Code limits)}
    {charge : SkillCost}
    (studied : Study SkillCost.orderedCost (runOps direct) sequence empty SkillCost.zero =
      some (mastered, charge)) (known : mastered (lesson fullTable)) :
    12 ≤ charge.peak := by
  cases sequence with
  | nil =>
    rw [study_nil] at studied
    cases Option.some.inj studied
    exact False.elim known
  | cons program rest =>
    rw [study_cons] at studied
    obtain ⟨⟨state, firstCharge⟩, learned, later⟩ := Option.bind_eq_some_iff.mp studied
    have front := (runOps direct).learn_front _ _ _ _ learned
    have equal : program = lesson fullTable := by
      have member := front.1
      change program ∈ [lesson fullTable] at member
      exact List.mem_singleton.mp member
    subst program
    rw [learn_direct] at learned
    cases Option.some.inj learned
    exact (study_le SkillCost.orderedCost (runOps direct) later).2.1

variable {Continuation : Type}

private def exam : Demand Unit Continuation := Demand.terminal ()

private def observedPeak : Limit SkillCost (fun _ : Unit => Input) (exam (Continuation := Continuation)) :=
  fun _ _ charge => charge.peak ≤ 9

private theorem triangle_passes : Repertoire.Passes prices ports withTriangle (exam (Continuation := Continuation)) observedPeak := by
  intro observation _
  refine ⟨([lesson halfTable, lesson fullTable], fun _ _ => [[lesson fullTable]],
    fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  refine ⟨⟨_, _, study_with_triangle, ?_⟩, fun _ impossible => by cases impossible⟩
  rintro ⟨⟩ _ input
  exact ⟨_, triangle_call input, ⟨by change 9 ≤ 9; exact Nat.le_refl _, fun _ impossible => by cases impossible⟩,
    fun _ impossible => impossible.elim⟩

private theorem direct_fails : ¬ Repertoire.Passes prices ports direct (exam (Continuation := Continuation)) observedPeak := by
  intro passes
  obtain ⟨⟨sequence, methods, _⟩, plays⟩ := passes () ⟨(), trivial, rfl⟩
  obtain ⟨⟨mastered, studyCharge, studied, calls⟩, _⟩ := plays ⟨(), trivial⟩ rfl
  obtain ⟨callCharge, called, ⟨within, _⟩, _⟩ := calls () rfl (0, 0)
  obtain ⟨⟨_, nonempty, retrievable⟩, _⟩ :=
    (exact_toPortCandidate_call (machine limits) prices direct.curriculum
      (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mp called
  obtain ⟨queue, member⟩ := List.exists_mem_of_ne_nil (methods () rfl) nonempty
  obtain ⟨populated, licensed⟩ := retrievable queue member
  obtain ⟨program, present⟩ := List.exists_mem_of_ne_nil queue populated
  obtain ⟨known, indexed⟩ := licensed program present
  have equal : program = lesson fullTable := by
    simpa [Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG, direct] using indexed
  have lower := direct_study_peak studied (equal ▸ known)
  change max studyCharge.peak callCharge.peak ≤ 9 at within
  omega

/-- Adding the triangular subtable preserves all former passes and realizes a lower observed study peak. -/
theorem strictly_dominates : Repertoire.StrictlyDominates prices ports Continuation withTriangle direct := by
  refine ⟨Repertoire.dominates_of_inclusion prices ports ?_, ?_⟩
  · intro program member
    exact List.mem_cons_of_mem _ member
  · exact (Repertoire.hasGain_iff_separating_limit prices ports).mpr
      ⟨exam, observedPeak, fun _ _ _ _ smaller within => Nat.le_trans smaller.2.1 within,
        triangle_passes, direct_fails⟩

/-- Direct study spends thirteen units at peak twelve. Each assessment costs four ticks. -/
theorem direct_charges (input : Input) :
    Study SkillCost.orderedCost (runOps direct) [lesson fullTable] empty SkillCost.zero =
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

/-- Studying the subtable first spends sixteen units at peak nine.
Each assessment costs four ticks plus one unit for the retrieval rival. -/
theorem triangle_charges (input : Input) :
    Study SkillCost.orderedCost (runOps withTriangle) [lesson halfTable, lesson fullTable]
      empty SkillCost.zero = some (afterBoth, ⟨16, 9, 0, 0, 0⟩) ∧
    (runOps withTriangle).call afterBoth () [[lesson fullTable]] input = some ⟨0, 0, 5, 3, 1⟩ :=
  ⟨study_with_triangle, triangle_call input⟩
end RepertoireAddition
