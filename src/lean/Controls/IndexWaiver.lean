import InkReplacement

/-! A strict comparison obtained by changing cue availability alone. -/

set_option autoImplicit false

namespace IndexWaiver

open Ink SkillModel Contracts Comparison

def limits : Limits := ⟨1, 0, 1, 1⟩
abbrev Program := Code limits
abbrev Display := Board limits

private def east : UnitStep := ⟨(1, 0), by decide⟩
private def west : UnitStep := ⟨(-1, 0), by decide⟩

/-- True requests east and false requests west. -/
def direction (tag : Bool) : Site := if tag then (1, 0) else (-1, 0)

def step (tag : Bool) : UnitStep := if tag then east else west

def move (tag : Bool) : Program := .move (step tag) .stop

private theorem different : move true ≠ move false := by
  intro same
  have equal := (Code.move.inj same).1
  exact (by decide : east.val ≠ west.val) (congrArg Subtype.val equal)

def dag : MasteryDAG Program where
  vertices := [move true, move false]
  nodup := by simp [different]
  before _ _ := False
  ends := by simp
  irrefl := by simp
  trans := by simp

/-- The two versions have identical programs and preparation. -/
def course (selective : Bool) : Curriculum Program Bool where
  toMasteryDAG := dag
  indexed cue program := if selective then program = move cue else program ∈ dag.vertices
  indexed_mem := by
    intro cue program member
    cases selective
    · exact member
    · obtain rfl : program = move cue := member
      cases cue <;> simp [dag]

/-- Request one horizontal step from any starting site. -/
def task (tag : Bool) : Task Site Site :=
  ⟨⟨(0, 0)⟩, fun start answer => answer = shift start (direction tag), fun _ => ⟨_, rfl⟩⟩

def ports (tag : Bool) : Port (task tag) Display Display :=
  ⟨fun site => ⟨fun _ => none, site⟩, Board.pos⟩

def weights : Weights := ⟨1, 1, 1, 1, 1, by decide⟩

noncomputable def candidate (selective : Bool) :
    PortCandidate SkillCost ports Unit Program (MasteryState Program) (fun _ => Method Program) :=
  toPortCandidate (machine limits) weights (course selective) id (fun _ => true) ports

private noncomputable abbrev ops (selective : Bool) := compile (candidate selective)

private def moved (tag : Bool) (board : Display) : Display :=
  {board with pos := shift board.pos (direction tag)}

private theorem fires (tag : Bool) (board : Display) :
    fire (machine limits) (move tag) board = some ((moved tag board, true), [walk]) :=
  (fire_iff _ (lawful limits) _ _ _ _).mpr
    ⟨2, by cases tag <;> rfl⟩

private theorem counts (tag : Bool) :
    rivalCount (course true) tag (full dag) = 1 ∧
    rivalCount (course false) tag (full dag) = 2 := by
  classical
  cases tag <;> simp [rivalCount, rivals, course, full, dag, different, Ne.symm different]

private def bill : SkillCost := ⟨0, 0, 1, 0, 0⟩

private theorem indexed_call (tag : Bool) (input : Site) :
    (ops true).call (full dag) tag [[move tag]] input = some bill := by
  have licensed : Licensed (course true) tag true (full dag) [[move tag]] :=
    ⟨full_is_ideal _, fun _ => rfl, by cases tag <;> simp [Available, course, full, dag]⟩
  have played : play (machine limits) [[move tag]] (ports tag |>.display input) =
      some (moved tag (ports tag |>.display input), [walk], [move tag]) := by
    simp [play, attempt, fires]
  apply (exact_toPortCandidate_call (machine limits) weights (course true) id
    (fun _ => true) ports (fun _ _ => False)).mpr
  refine ⟨licensed, _, _, _, played, rfl, ?_⟩
  have live := execution_live_eq_slots weights licensed played
  change (measure (machine limits) weights (full dag) [walk]).live = _ at live
  rw [assessCost, live]
  simp [bill, (counts tag).1, weights, walk]

private theorem open_call_bound {state : MasteryState Program} {tag : Bool}
    {method : Method Program} {input : Site} {charge : SkillCost}
    (called : (ops false).call state tag method input = some charge) :
    state = full dag ∧ 2 ≤ charge.time := by
  obtain ⟨licensed, output, events, visits, played, _, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) weights (course false) id
      (fun _ => true) ports (fun _ _ => False)).mp called
  have graduated : state = full dag := licensed.2.1 rfl
  refine ⟨graduated, ?_⟩
  cases method with
  | nil => exact (licensed.2.2.1 rfl).elim
  | cons queue rest =>
    obtain ⟨nonempty, available⟩ := licensed.2.2.2 queue List.mem_cons_self
    cases queue with
    | nil => exact (nonempty rfl).elim
    | cons first tail =>
      have entry : first = move true ∨ first = move false := by
        simpa [course, dag] using (available first List.mem_cons_self).2
      rcases entry with rfl | rfl <;>
        simp only [play, attempt, fires, bind, Option.bind, pure, ↓reduceIte] at played <;>
        obtain ⟨⟨finish, later, remaining⟩, _, equal⟩ := Option.bind_eq_some_iff.mp played <;>
        cases equal <;>
        simp [assessCost, graduated, (counts tag).2, weights, walk] <;> omega

/-- Every admitted test, with any optional peak bound and continuation type. -/
def tests {Continuation : Type} (cohort : Unit → Prop) (demand : Demand Bool Continuation)
    (limit : Limit SkillCost (fun _ => Site) demand) (_ : Option Nat) : Prop :=
  Admitted SkillCost.orderedCost cohort demand limit

private theorem forward {Continuation : Type} :
    PortDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate true) (candidate false) (tests (Continuation := Continuation)) := by
  rintro ⟨cohort, demand, limit, cap⟩ ⟨valid, passed⟩
  refine ⟨valid, ?_⟩
  apply pass_transport_blocks SkillCost.orderedCost SkillCost.peakBound (view := id)
    (sourceOps := ops false) (targetOps := ops true)
    (lessonBlock := fun lesson => [lesson]) (relatedStates := Eq)
    (chargeRel := SkillCost.le) (within := fun _ => True)
    (fun _ => ⟨(0, 0)⟩) (fun tag _ => [[move tag]])
  · intros; trivial
  · intros; trivial
  · intro position log charge smaller below accepted
    exact ⟨valid.2 position log below accepted.1,
      fun bound equal => SkillCost.peakBound.fits_le below (accepted.2 bound equal)⟩
  · exact SkillCost.orderedCost.add_le_add
  · rintro source _ lesson successor paid charge current rfl learned _ below
    change (ops true).learn source lesson = some (successor, paid) at learned
    exact ⟨successor, _, by rw [study_cons, learned]; rfl, rfl,
      SkillCost.orderedCost.add_le_add below (SkillCost.orderedCost.le_refl _)⟩
  · rintro source _ tag method input paid rfl called _
    obtain ⟨rfl, lower⟩ := open_call_bound called
    exact ⟨bill, indexed_call tag input,
      ⟨Nat.zero_le _, Nat.zero_le _, by change 1 ≤ _; omega, Nat.zero_le _, Nat.zero_le _⟩⟩
  · intros; rfl
  · exact SkillCost.orderedCost.le_refl _
  · intro observation occupied plan plays entry member observed bound equal
    apply (ready_iff_safeFrom SkillCost.orderedCost SkillCost.peakBound (ops true)).mp
    intro lesson current used reach offered
    exact (plays entry member observed).2 bound equal lesson current
      ((uses_map id id (fun _ => rfl) (fun _ => rfl)
        (fun tag _ => [[move tag]]) lesson demand plan).mp used) reach offered
  · exact passed

private def exam {Continuation : Type} : Demand Bool Continuation := .terminal true

private def deadline {Continuation : Type} :
    Limit SkillCost (fun _ => Site) (exam (Continuation := Continuation)) :=
  fun _ _ charge => charge.time ≤ 1

private theorem indexed_pass {Continuation : Type} :
    Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (ops true)
      (fun _ => True) (exam (Continuation := Continuation)) deadline none := by
  let empty : MasteryState Program := fun _ => False
  let first := gain empty (move true)
  have finished : gain first (move false) = full dag := by
    funext program
    simp [first, empty, gain, full, dag]
  have eastLearn :
      (ops true).learn empty (move true) =
        some (first, SkillCost.studyCharge (study (machine limits) weights empty (move true))) :=
    (exact_toPortCandidate_learn (machine limits) weights (course true) id
      (fun _ => true) ports (fun _ _ => False)).mpr
      ⟨_, ⟨by simp [Ideal, empty], by simp [Front, empty, course, dag], rfl, rfl⟩, rfl⟩
  have westLearn :
      (ops true).learn first (move false) =
        some (full dag, SkillCost.studyCharge (study (machine limits) weights first (move false))) :=
    (exact_toPortCandidate_learn (machine limits) weights (course true) id
      (fun _ => true) ports (fun _ _ => False)).mpr
      ⟨_, ⟨by simp [Ideal, first, empty, gain, course, dag],
        by simp [Front, first, empty, gain, course, dag, Ne.symm different],
        finished.symm, rfl⟩, rfl⟩
  rintro ⟨⟩ _
  refine ⟨([move true, move false], fun tag _ => [[move tag]],
    fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  let paid := SkillCost.add
    (SkillCost.add SkillCost.zero (SkillCost.studyCharge (study (machine limits) weights empty (move true))))
    (SkillCost.studyCharge (study (machine limits) weights first (move false)))
  refine ⟨⟨full dag, paid, ?_, ?_⟩, by simp⟩
  · change Study _ _ [move true, move false] empty _ = _
    rw [study_cons, eastLearn]
    simp only [Option.bind_some]
    rw [study_cons, westLearn]
    rfl
  · rintro _ rfl input
    exact ⟨bill, indexed_call true input, ⟨by exact Nat.le_refl 1, by simp⟩, fun _ impossible => impossible.elim⟩

private theorem open_fails {Continuation : Type} :
    ¬ Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (ops false)
      (fun _ => True) (exam (Continuation := Continuation)) deadline none := by
  intro passed
  obtain ⟨plan, works⟩ := passed () ⟨(), trivial, rfl⟩
  obtain ⟨state, paid, _, calls⟩ := (works ⟨(), trivial⟩ rfl).1
  obtain ⟨charge, called, accepted, _⟩ := calls true rfl (0, 0)
  have lower := (open_call_bound called).2
  have upper : paid.time + charge.time ≤ 1 := accepted.1
  omega

/-- The direction-indexed course strictly improves the open-indexed course. -/
theorem strictly_better {Continuation : Type} :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate true) (candidate false) (tests (Continuation := Continuation)) := by
  refine ⟨forward, ⟨⟨fun _ => True, exam, deadline, none⟩, ⟨?_, indexed_pass⟩,
    fun passed => open_fails passed.2⟩⟩
  exact ⟨⟨(), trivial⟩, fun _ _ _ _ below within => Nat.le_trans below.2.2.1 within⟩

end IndexWaiver
