import InkControlStudy

/-! The physical work of studying a skill depends on its written procedure alone. Mastery
saves the learner the decisions, so whether it helps does not depend on the prices. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel

variable {limits : Limits}

open Classical in
/-- The ticks of working once through a written procedure, including the procedures it calls.
Equal arms of a branch are practised once. -/
noncomputable def practiceTicks : Term limits → Nat
  | .stop => 0
  | .decline => 1
  | .move _ rest => 1 + practiceTicks rest
  | .inferAt table rest => (table.inputs.length + 2) + practiceTicks rest
  | .occupied _ rest => 2 + practiceTicks rest
  | .branch field cases arms => (field.sites.length + 1) +
      ((cases.samples.attach.map fun entry => (arms entry, practiceTicks (arms entry))).eraseDups.map
        Prod.snd).sum
  | .sweep _ body rest => 3 + practiceTicks body + practiceTicks rest
  | .call target onSuccess onDecline =>
      2 + practiceTicks target + practiceTicks onSuccess + practiceTicks onDecline
  | .recall field => field.sites.length + 1
termination_by structural term => term

private theorem map_eraseDups_graph {Item : Type} [BEq Item] [LawfulBEq Item]
    [BEq (Item × Nat)] [LawfulBEq (Item × Nat)] (value : Item → Nat) (items : List Item) :
    ((items.map fun item => (item, value item)).eraseDups).map Prod.snd = items.eraseDups.map value := by
  generalize size : items.length = bound
  induction bound using Nat.strongRecOn generalizing items with
  | ind bound smaller =>
    cases items with
    | nil => simp
    | cons head tail =>
      simp only [List.map_cons, List.eraseDups_cons]
      congr 1
      have kept : (tail.map fun item => (item, value item)).filter (fun pair => !(pair == (head, value head))) =
          (tail.filter fun item => !(item == head)).map (fun item => (item, value item)) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro item _
        by_cases same : item = head
        · simp [same]
        · have pairs : ((item, value item) == (head, value head)) = false := by simp [same]
          have heads : (item == head) = false := by simp [same]
          simp only [Function.comp_apply, pairs, heads]
      rw [kept]
      refine smaller _ ?_ _ rfl
      have shorter := List.length_filter_le (fun item => !(item == head)) tail
      simp only [List.length_cons] at size
      omega

private theorem practiceTicks_branch {field : Field limits} {cases : Cases field}
    {arms : {observed // observed ∈ cases.samples} → Term limits} :
    practiceTicks (.branch field cases arms) =
      (field.sites.length + 1) + ((distinctArms cases arms).map practiceTicks).sum := by
  classical
  simp only [practiceTicks, distinctArms]
  rw [← map_eraseDups_graph practiceTicks (cases.samples.attach.map arms), List.map_map]
  rfl

private theorem practiceTicks_glyph (offset : Offset limits) (glyph : Glyph limits) (rest : Term limits) :
    practiceTicks (Term.require (.isGlyph offset glyph) rest) = 2 + practiceTicks rest := by
  simp only [Term.require, practiceTicks_branch]
  simp [distinctArms, glyphCases, sensorField, List.attach, List.attachWith, List.pmap, List.eraseDups_cons]

/-- Splicing adds the work of the two pieces. -/
theorem practiceTicks_splice (source : Code limits) (rest : Term limits) :
    practiceTicks (Term.splice source rest) = practiceTicks (Term.ofCode source) + practiceTicks rest := by
  induction source with
  | stop => simp [Term.ofCode, Term.splice, practiceTicks]
  | move | inferAt | sweep =>
    simp only [Term.ofCode, Term.splice, practiceTicks] at *
    omega
  | require sensor tail ih =>
    cases sensor with
    | occupied =>
      simp only [Term.ofCode, Term.splice, Term.require, practiceTicks] at *
      omega
    | isGlyph =>
      simp only [Term.ofCode, Term.splice, practiceTicks_glyph] at *
      omega

/-- However a skill is studied, the physical work is that of working through its procedure. -/
theorem Derives.work_eq {prices : Weights} {earlier resulting : Memory limits} {mode : Mode}
    {scope : Scope limits} {term : Term limits} {learned : List (Installation.Key limits)} {work peak : Nat}
    (derives : Derives prices earlier resulting mode scope term learned work peak) :
    work = prices.tick * practiceTicks term := by
  induction derives with
  | stop | decline | «recall» => simp [practiceTicks]
  | move _ ih => simp [practiceTicks, ih, Ink.walk, Nat.mul_add]
  | lookup _ ih =>
    simp only [practiceTicks, ih, Ink.lookup, Nat.mul_add]
    omega
  | occupied _ ih => simp [practiceTicks, ih, Nat.mul_add]
  | @branch _ _ _ cases arms _ work _ _ _ ih =>
    rw [practiceTicks_branch, Nat.mul_add prices.tick (_ + 1)]
    congr 1
    revert ih
    induction distinctArms cases arms with
    | nil => simp
    | cons arm rest remaining =>
      intro ih
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [ih arm List.mem_cons_self, remaining fun later member => ih later (List.mem_cons_of_mem _ member)]
  | sweep _ _ first second => simp [practiceTicks, first, second, Ink.test, Ink.resumeAt, Nat.mul_add]
  | call _ _ _ _ first second third => simp [practiceTicks, first, second, third, Nat.mul_add]
  | reuse _ _ _ _ first second => rw [practiceTicks_splice, first, second, Nat.mul_add]

/-- The ways of studying a skill, and the decisions each leaves to learn, are the same at all prices. -/
theorem Derives.reprice {prices : Weights} {earlier resulting : Memory limits} {mode : Mode}
    {scope : Scope limits} {term : Term limits} {learned : List (Installation.Key limits)} {work peak : Nat}
    (derives : Derives prices earlier resulting mode scope term learned work peak) (other : Weights) :
    ∃ otherPeak, Derives other earlier resulting mode scope term learned
      (other.tick * practiceTicks term) otherPeak := by
  classical
  suffices found : ∃ otherWork otherPeak,
      Derives other earlier resulting mode scope term learned otherWork otherPeak by
    obtain ⟨_, otherPeak, derived⟩ := found
    exact ⟨otherPeak, derived.work_eq ▸ derived⟩
  induction derives with
  | stop => exact ⟨_, _, .stop⟩
  | decline => exact ⟨_, _, .decline⟩
  | «recall» allowed => exact ⟨_, _, .recall allowed⟩
  | move _ ih => obtain ⟨_, _, tail⟩ := ih; exact ⟨_, _, .move tail⟩
  | lookup _ ih => obtain ⟨_, _, tail⟩ := ih; exact ⟨_, _, .lookup tail⟩
  | occupied _ ih => obtain ⟨_, _, tail⟩ := ih; exact ⟨_, _, .occupied tail⟩
  | sweep _ _ first second =>
    obtain ⟨_, _, body⟩ := first
    obtain ⟨_, _, rest⟩ := second
    exact ⟨_, _, .sweep body rest⟩
  | call known _ _ _ first second third =>
    obtain ⟨_, _, callee⟩ := first
    obtain ⟨_, _, success⟩ := second
    obtain ⟨_, _, declined⟩ := third
    exact ⟨_, _, .call known callee success declined⟩
  | reuse invoked known _ _ first second =>
    obtain ⟨_, _, outline⟩ := first
    obtain ⟨_, _, tail⟩ := second
    exact ⟨_, _, .reuse invoked known outline tail⟩
  | @branch _ _ _ cases arms _ _ _ allowed _ ih =>
    let otherPeak (arm : Term limits) : Nat :=
      if member : arm ∈ distinctArms cases arms then (ih arm member).choose_spec.choose else 0
    let otherWork (arm : Term limits) : Nat :=
      if member : arm ∈ distinctArms cases arms then (ih arm member).choose else 0
    refine ⟨_, _, .branch (work := otherWork) (peak := otherPeak) allowed fun arm member => ?_⟩
    simpa only [otherPeak, otherWork, dite_eq_left member] using (ih arm member).choose_spec.choose_spec

/-- The effort of a way of learning is the fixed work of the procedure and the decisions that
the way leaves to learn. -/
theorem learnsAt_iff {prices : Weights} {earlier : Memory limits} {term : Term limits} {effort : Nat} :
    LearnsAt prices earlier term effort ↔ ∃ learned peak,
      Derives prices earlier (install earlier term) .study (Completed (install earlier term) term)
        term learned (prices.tick * practiceTicks term) peak ∧
      effort = prices.tick * practiceTicks term +
        prices.bind * Installation.weight (Installation.unmastered earlier.procedures learned) := by
  constructor
  · rintro ⟨learned, work, peak, derives, rfl⟩
    have same := derives.work_eq
    subst same
    exact ⟨learned, peak, derives, rfl⟩
  · rintro ⟨learned, peak, derives, total⟩
    exact ⟨learned, _, peak, derives, total⟩

end Ink.Control.Study
