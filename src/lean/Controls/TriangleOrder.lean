import OrderRelaxation
import Repertoire
import Controls.TableStaging

/-! Removing a redundant compulsory ordering between two addition tables. -/

set_option autoImplicit false

namespace TriangleOrder

open Ink SkillModel Contracts Comparison TableStaging Order

private abbrev A := lesson halfTable
private abbrev B := lesson swappedTable
private theorem distinct : A ≠ B := by
  intro equal
  exact (by decide : halfTable.rows ≠ swappedTable.rows) (congrArg Table.rows (Code.inferAt.inj equal).1)

def independent : Curriculum (Code limits) Unit where
  vertices := [A, B]
  nodup := by simp [distinct]
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp
  indexed := fun _ program => program ∈ [A, B]
  indexed_mem := by simp

def compulsory : Curriculum (Code limits) Unit where
  toMasteryDAG := { independent.toMasteryDAG with
    before := fun a b => a = A ∧ b = B
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp [independent]
    irrefl := by rintro _ ⟨rfl, equal⟩; exact distinct equal
    trans := by rintro _ _ _ ⟨rfl, _⟩ ⟨_, rfl⟩; exact ⟨rfl, rfl⟩ }
  indexed := independent.indexed
  indexed_mem := independent.indexed_mem

private theorem coldA : cold (machine limits) empty A = 6 :=
  shattered _ halfTable (by simp [easy, empty]) (by decide)

private theorem studyB : study (machine limits) prices empty B = ⟨10, 9, 1⟩ := by
  have coldB : cold (machine limits) empty B = 6 := (column_invariance _).symm.trans coldA
  change study (machine limits) prices empty (.inferAt swappedTable .stop) = _
  rw [tableStudy]
  rw [show demand (easy (machine limits) empty) (.inferAt swappedTable .stop) = 6 from coldB]
  rfl

private theorem studyA : study (machine limits) prices empty A = ⟨10, 9, 1⟩ := by
  change study (machine limits) prices empty (.inferAt halfTable .stop) = _
  rw [tableStudy]
  rw [show demand (easy (machine limits) empty) (.inferAt halfTable .stop) = 6 from coldA]
  rfl

theorem relaxation : OrderRelaxation (machine limits) prices compulsory independent where
  sameVertices _ := Iff.rfl
  sameIndex _ _ := Iff.rfl
  before_subset _ _ h := h.elim
  prior_fits program member cap fits := by
    have priorA : (fun prior => compulsory.before prior A) = empty := by
      funext prior
      exact propext (by simp [compulsory, empty, distinct])
    rcases (show program = A ∨ program = B by simpa [compulsory, independent] using member) with rfl | rfl
    · change Fits (machine limits) prices empty A cap
      simpa only [priorA] using fits A (.inl rfl)
    · have bound := fits A (.inr ⟨rfl, rfl⟩)
      rw [priorA] at bound
      change Fits (machine limits) prices empty B cap
      simpa [Fits, studyB] using (show 9 ≤ cap by simpa [Fits, studyA] using bound)

/-- Removing the prerequisite raises the study peak of the swapped table from three to nine. -/
theorem raised_peak :
    (study (machine limits) prices (fun p => compulsory.before p B) B).live = 3 ∧
    (study (machine limits) prices (fun p => independent.before p B) B).live = 9 := by
  constructor
  · let prior : MasteryState (Code limits) := fun p => compulsory.before p B
    have easyA : easy (machine limits) prior A :=
      ⟨A, ⟨rfl, rfl⟩, lookup halfTable, List.mem_cons_self, rfl⟩
    have coldB : cold (machine limits) prior B = 0 :=
      (column_invariance _).symm.trans (cold_eq_zero_of_easy _ easyA)
    change (study (machine limits) prices prior (.inferAt swappedTable .stop)).live = _
    rw [tableStudy]
    rw [show demand (easy (machine limits) prior) (.inferAt swappedTable .stop) = 0 from coldB]
    rfl
  · rw [show (fun p => independent.before p B) = empty from rfl, studyB]

/-- Add a pair of ternary digits presented with the larger operand first. -/
abbrev OrderedInput := { input : TableStaging.Input // input.2 ≤ input.1 }

private def tasks (_ : Unit) : Task OrderedInput (Option Nat) where
  inhabited := ⟨⟨(0, 0), by decide⟩⟩
  accepts input output := output = some (input.val.1.val + input.val.2.val)
  total _ := ⟨_, rfl⟩

private def ports (tag : Unit) : Port (tasks tag) (Board limits) (Board limits) where
  display input := (TableStaging.ports tag).display input.val
  readout := (TableStaging.ports tag).readout

noncomputable def candidate (course : Curriculum (Code limits) Unit) :=
  toPortCandidate (Entrant := Unit) (machine limits) prices course id ports

private abbrev BOnly := gain empty B

private theorem BOnly_ideal : Ideal independent.toMasteryDAG BOnly :=
  ⟨fun program h => by rcases h with h | rfl; exact h.elim; simp [independent],
    fun _ _ before _ => before.elim⟩

private theorem BOnly_count : rivalCount independent () BOnly = 1 := by
  classical
  simp [rivalCount, rivals, independent, gain, empty, distinct]

private theorem B_call (input : OrderedInput) :
    (compile (candidate independent)).call BOnly () [[B]] input = some ⟨0, 0, 4, 3, 1⟩ := by
  have results : ∀ first second : Fin 3, second ≤ first →
      (fill swappedTable ((TableStaging.ports ()).display (first, second))).bind (TableStaging.ports ()).readout =
        some (first.val + second.val) := by decide
  obtain ⟨output, filled, correct⟩ := Option.bind_eq_some_iff.mp (results _ _ input.property)
  have ran : eval 2 B ((ports ()).display input) = some ((output, true), [lookup swappedTable]) := by
    simp [eval, lesson, ports, filled]
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ⟨2, ran⟩
  have licensed : Licensed independent () BOnly [[B]] :=
    ⟨BOnly_ideal, by simp [Available, independent, gain]⟩
  have played : play (machine limits) [[B]] ((ports ()).display input) =
      some (output, [lookup swappedTable], [B]) := by simp [play, attempt, fired]
  refine (exact_toPortCandidate_call (machine limits) prices independent id ports _).mpr
    ⟨licensed, output, _, _, played, correct, ?_⟩
  have time := (no_competition_iff prices licensed played).mpr BOnly_count
  have live := execution_live_eq_slots prices licensed played
  change _ = SkillCost.mk 0 0
    (assessCost (machine limits) prices independent () BOnly [lookup swappedTable] [B]).time
    (assessCost (machine limits) prices independent () BOnly [lookup swappedTable] [B]).live 1
  rw [time, live]
  rfl

private def hard : OrderedInput := ⟨(2, 0), by decide⟩

private theorem failsA : fire (machine limits) A ((ports ()).display hard) = none := by
  have miss : (fill halfTable ((ports ()).display hard)).isNone = true := by decide
  cases fired : fire (machine limits) A ((ports ()).display hard) with
  | none => rfl
  | some result =>
    obtain ⟨⟨output, commit⟩, trace⟩ := result
    obtain ⟨fuel, ran⟩ := (fire_iff (machine limits) (lawful limits) _ _ _ _).mp fired
    have noFill := Option.isNone_iff_eq_none.mp miss
    cases fuel <;> simp [eval, lesson, noFill] at ran

private theorem firesB : ∃ output, fire (machine limits) B ((ports ()).display hard) =
    some ((output, true), [lookup swappedTable]) := by
  have hit : (fill swappedTable ((ports ()).display hard)).isSome = true := by decide
  obtain ⟨output, filled⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨output, (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr
    ⟨2, by simp [eval, lesson, filled]⟩⟩

private theorem compulsory_call_slow {mastered charge method}
    (called : (compile (candidate compulsory)).call mastered () method hard = some charge) :
    4 < (charge : SkillCost).time := by
  obtain ⟨license, _, trace, visits, ran, _, priced⟩ :=
    (exact_toPortCandidate_call (machine limits) prices compulsory id ports _).mp called
  have positive := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr license.2.1) (visits_bound ran)
  cases method with
  | nil => exact (license.2.1 rfl).elim
  | cons queue tail =>
    rw [play] at ran
    obtain ⟨⟨_, firstTrace, firstVisits⟩, first, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, tailTrace, tailVisits⟩, _, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    cases queue with
    | nil => cases first
    | cons program list =>
      obtain ⟨known, indexed⟩ := (license.2.2 _ List.mem_cons_self).2 program List.mem_cons_self
      rcases (show program = A ∨ program = B by simpa [compulsory, independent] using indexed) with rfl | rfl
      · simp [attempt, failsA] at first
      · have knownA := license.1.2 A B ⟨rfl, rfl⟩ known
        have count : rivalCount compulsory () mastered = 2 := by
          classical
          simp [rivalCount, rivals, compulsory, independent, knownA, known]
        obtain ⟨out, fired⟩ := firesB
        have firstResult : attempt (machine limits) (B :: list) ((ports ()).display hard) =
            some (out, [lookup swappedTable], [B]) := by simp [attempt, fired]
        rw [firstResult] at first
        cases first
        rw [priced]
        change 4 < 1 * (([lookup swappedTable] ++ tailTrace).map Moment.ticks).sum +
          1 * (rivalCount compulsory () mastered - 1) * ([B] ++ tailVisits).length
        rw [count]
        have lookupTicks : (lookup swappedTable).ticks = 4 := rfl
        simp [lookupTicks] <;> omega

private def exam {Continuation : Type} := Demand.terminal (Continuation := Continuation) ()

private def timeLimit {Continuation : Type} : Limit SkillCost (fun _ : Unit => OrderedInput) (exam (Continuation := Continuation)) :=
  fun _ _ charge => charge.time ≤ 4

private theorem independent_passes {Continuation : Type} :
    Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (compile (candidate independent))
      (fun _ => True) (exam (Continuation := Continuation)) timeLimit (some 9) := by
  have emptyIdeal : Ideal independent.toMasteryDAG empty := ⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩
  have front : Front independent.toMasteryDAG empty B := by simp [Front, independent, empty]
  have learn : (compile (candidate independent)).learn empty B = some (BOnly, ⟨10, 9, 0, 0, 0⟩) :=
    (exact_toPortCandidate_learn (machine limits) prices independent id ports _).mpr
      ⟨_, ⟨emptyIdeal, front, rfl, rfl⟩, by rw [studyB]; rfl⟩
  intro observation occupied
  refine ⟨([B], fun _ _ => [[B]], fun _ _ _ impossible => impossible.elim), fun entry observed => ?_⟩
  refine ⟨⟨BOnly, ⟨10, 9, 0, 0, 0⟩, ?_, ?_⟩, ?_⟩
  · change Study SkillCost.orderedCost (compile (candidate independent)) [B] empty _ = _
    rw [study_cons, learn]; rfl
  · rintro ⟨⟩ offered input
    exact ⟨_, B_call input, ⟨Nat.le_refl 4, fun bound equal => by cases equal; exact Nat.le_refl 9⟩, fun _ impossible => impossible.elim⟩
  · intro cap equal
    cases equal
    apply (ready_iff_front_fits (machine limits) prices independent id ports _
      entry.val emptyIdeal 9 _ _).mpr
    intro program mastered used _ frontier
    have only : program = B := by
      rcases used with member | ⟨_, _, _, impossible, _⟩
      · exact List.mem_singleton.mp member
      · exact impossible.elim
    subst program
    apply front_fits_of_prior_fits (machine limits) prices independent.toMasteryDAG frontier
    change (study (machine limits) prices empty B).live ≤ 9
    rw [studyB]
    exact Nat.le_refl 9

private theorem compulsory_fails {Continuation : Type} :
    ¬ Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (compile (candidate compulsory))
      (fun _ => True) (exam (Continuation := Continuation)) timeLimit (some 9) := by
  intro pass
  obtain ⟨plan, offered⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨_, studied, _, calls⟩, _⟩ := offered ⟨(), trivial⟩ rfl
  obtain ⟨charge, called, checked, _⟩ := calls () rfl hard
  have slow := compulsory_call_slow called
  have within := checked.1
  change studied.time + charge.time ≤ 4 at within
  omega

/-- Dropping the prerequisite strictly improves the curriculum for larger-first addition. -/
theorem strict {Continuation : Type} :
    OrderedStrictlyDominates prices ports (id : Unit → Unit) Continuation
      independent.toMasteryDAG compulsory.toMasteryDAG := by
  refine ⟨relaxation.portDominates id ports, ?_⟩
  refine ⟨⟨fun _ => True, exam, timeLimit, some 9⟩, ⟨⟨⟨(), trivial⟩, ?_⟩, independent_passes⟩,
    fun fails => compulsory_fails fails.2⟩
  intro position log charge smaller below within
  exact Nat.le_trans below.2.2.1 within

/-- With the supplied order removed, both presentations give the same repertoire operations. -/
theorem repertoire_tie :
    Repertoire.ops prices ports ⟨independent.vertices, independent.nodup⟩ =
      Repertoire.ops prices ports ⟨compulsory.vertices, compulsory.nodup⟩ :=
  Repertoire.ops_eq_of_same_members prices ports (fun _ => Iff.rfl)

end TriangleOrder
