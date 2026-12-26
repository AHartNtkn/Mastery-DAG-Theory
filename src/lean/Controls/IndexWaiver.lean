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
  toPortCandidate (machine limits) weights (course selective) id ports

private noncomputable abbrev ops (selective : Bool) := compile (candidate selective)

private def moved (tag : Bool) (board : Display) : Display :=
  {board with pos := shift board.pos (direction tag)}

private theorem fires (tag : Bool) (board : Display) :
    fire (machine limits) (move tag) board = some ((moved tag board, true), [walk]) :=
  (fire_iff _ (lawful limits) _ _ _ _).mpr
    ⟨2, by cases tag <;> rfl⟩

private def bill : SkillCost := ⟨0, 0, 1, 0, 0⟩

private theorem indexed_call (tag : Bool) (input : Site) {state : MasteryState Program}
    (ideal : Ideal dag state) (known : state (move tag)) :
    (ops true).call state tag [[move tag]] input = some bill := by
  have licensed : Licensed (course true) tag state [[move tag]] :=
    ⟨ideal, by simp [Available, course, known]⟩
  have played : play (machine limits) [[move tag]] (ports tag |>.display input) =
      some (moved tag (ports tag |>.display input), [walk], [move tag]) := by
    simp [play, attempt, fires]
  apply (exact_toPortCandidate_call (machine limits) weights (course true) id
    ports (fun _ _ => False)).mpr
  refine ⟨licensed, _, _, _, played, rfl, ?_⟩
  have live := execution_live_eq_slots weights licensed played
  have count : rivalCount (course true) tag state = 1 := by
    classical
    cases tag <;> simp_all [rivalCount, rivals, course, dag, different, Ne.symm different]
  change (measure (machine limits) weights state [walk]).live = _ at live
  rw [assessCost, live]
  simp [bill, count, weights, walk]

/-- A method containing only the opposite direction cannot move toward the requested side. -/
private theorem wrong_motion {tag : Bool} {method : Method Program} {input output : Display}
    {events : Trace Program} {visits : List Program}
    (wrong : ∀ queue ∈ method, ∀ program ∈ queue, program = move (!tag))
    (played : play (machine limits) method input = some (output, events, visits)) :
    if tag then output.pos.1 ≤ input.pos.1 else input.pos.1 ≤ output.pos.1 := by
  induction method generalizing input events visits with
  | nil => cases played; cases tag <;> simp
  | cons queue rest ih =>
    cases queue with
    | nil => simp [play, attempt] at played
    | cons first tail =>
      have equal := wrong (first :: tail) List.mem_cons_self first List.mem_cons_self
      subst first
      rw [play] at played
      have tried : attempt (machine limits) (move (!tag) :: tail) input =
          some (moved (!tag) input, [walk], [move (!tag)]) := by simp [attempt, fires]
      simp only [tried, bind, Option.bind, pure] at played
      obtain ⟨⟨finish, later, remaining⟩, continued, equal⟩ := Option.bind_eq_some_iff.mp played
      cases equal
      have bound := ih (fun queue member => wrong queue (List.mem_cons_of_mem _ member)) continued
      cases tag <;> simp [moved, shift, direction] at bound ⊢ <;> omega

private theorem open_call_bound {state : MasteryState Program} {tag : Bool}
    {method : Method Program} {input : Site} {charge : SkillCost}
    (called : (ops false).call state tag method input = some charge) :
    Ideal dag state ∧ state (move tag) ∧ 1 ≤ charge.time ∧
      (state (move true) → state (move false) → 2 ≤ charge.time) := by
  obtain ⟨licensed, output, events, visits, played, correct, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) weights (course false) id
      ports (fun _ _ => False)).mp called
  have known : state (move tag) := by
    apply Classical.byContradiction
    intro missing
    have wrong : ∀ queue ∈ method, ∀ program ∈ queue, program = move (!tag) := by
      intro queue queued program member
      obtain ⟨mastered, indexed⟩ := (licensed.2.2 queue queued).2 program member
      rcases (show program = move true ∨ program = move false by simpa [course, dag] using indexed) with rfl | rfl <;>
        cases tag <;> simp_all
    have motion := wrong_motion wrong played
    change output.pos = shift input (direction tag) at correct
    have x := congrArg Prod.fst correct
    cases tag <;> simp [ports, shift, direction] at motion x <;> omega
  refine ⟨licensed.1, known, ?_⟩
  cases method with
  | nil => exact (licensed.2.1 rfl).elim
  | cons queue rest =>
    obtain ⟨nonempty, available⟩ := licensed.2.2 queue List.mem_cons_self
    cases queue with
    | nil => exact (nonempty rfl).elim
    | cons first tail =>
      have entry : first = move true ∨ first = move false := by
        simpa [course, dag] using (available first List.mem_cons_self).2
      rcases entry with rfl | rfl <;>
        simp only [play, attempt, fires, bind, Option.bind, pure, ↓reduceIte] at played <;>
        obtain ⟨⟨finish, later, remaining⟩, _, equal⟩ := Option.bind_eq_some_iff.mp played <;>
        cases equal <;>
        constructor
      all_goals first
      | simp [assessCost, weights, walk] <;> omega
      | intro eastMastered westMastered
        classical
        have count : rivalCount (course false) tag state = 2 := by
          simp [rivalCount, rivals, course, dag, eastMastered, westMastered]
        simp [assessCost, count, weights, walk] <;> omega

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
    obtain ⟨ideal, known, lower, _⟩ := open_call_bound called
    exact ⟨bill, indexed_call tag input ideal known,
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

/-- Both direction requests share one study plan. -/
private def exam {Continuation : Type} : Demand Bool Continuation :=
  .node (fun _ => True) ⟨true, trivial⟩
    (fun _ _ _ => False) (fun _ _ _ impossible => impossible.elim)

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
      ports (fun _ _ => False)).mpr
      ⟨_, ⟨by simp [Ideal, empty], by simp [Front, empty, course, dag], rfl, rfl⟩, rfl⟩
  have westLearn :
      (ops true).learn first (move false) =
        some (full dag, SkillCost.studyCharge (study (machine limits) weights first (move false))) :=
    (exact_toPortCandidate_learn (machine limits) weights (course true) id
      ports (fun _ _ => False)).mpr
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
  · intro tag _ input
    have known : full dag (move tag) := by cases tag <;> simp [dag, full]
    exact ⟨bill, indexed_call tag input (full_is_ideal _) known, ⟨by exact Nat.le_refl 1, by simp⟩, fun _ impossible => impossible.elim⟩

private theorem open_fails {Continuation : Type} :
    ¬ Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (ops false)
      (fun _ => True) (exam (Continuation := Continuation)) deadline none := by
  intro passed
  obtain ⟨plan, works⟩ := passed () ⟨(), trivial, rfl⟩
  obtain ⟨state, paid, _, calls⟩ := (works ⟨(), trivial⟩ rfl).1
  obtain ⟨charge, called, accepted, _⟩ := calls true trivial (0, 0)
  obtain ⟨_, westCall, _, _⟩ := calls false trivial (0, 0)
  obtain ⟨_, east, _, both⟩ := open_call_bound called
  have lower := both east (open_call_bound westCall).2.1
  have upper : paid.time + charge.time ≤ 1 := accepted.1
  omega

/-- Direction-selective retrieval dominates open retrieval. An exam offering both directions
witnesses strictness because a shared study plan must prepare both moves. -/
theorem strictly_better {Continuation : Type} :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate true) (candidate false) (tests (Continuation := Continuation)) := by
  refine ⟨forward, ⟨⟨fun _ => True, exam, deadline, none⟩, ⟨?_, indexed_pass⟩,
    fun passed => open_fails passed.2⟩⟩
  exact ⟨⟨(), trivial⟩, fun _ _ _ _ below within => Nat.le_trans below.2.2.1 within⟩

end IndexWaiver
