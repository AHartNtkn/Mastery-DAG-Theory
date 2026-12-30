import Machine

/-! Draft: what the learner may do while working, and how much they have to think about at each step.

A skill can contribute new rules, and it can limit rules that are already known: from now on, a rule isn't used where something else is
seen too. That is how an exception, or a quicker method, takes over.

Everything rests on one count: how much the learner has to think about at a step. That is the act, the marks held in mind, the other
options that are ruled out, and what comes from being new. Something new that is used at this step takes one look at each part of its cue,
because the learner can't yet see the cue as one thing. Something new that is still needed later in the question takes one, because the
learner can't yet count on it to come to mind. Something mastered takes nothing of its own. That each of these takes exactly one is an
assumption, and not a measurement.

This is about one way of doing one question. It doesn't say what it takes to learn a skill, or how hard a skill is. -/

set_option autoImplicit false

namespace Ink

variable {Mark Question : Type} [DecidableEq Mark]

/-- The questions of a subject, as they look on the page, and the finished pages that answer them. -/
structure Subject (Mark Question : Type) where
  page : Question → Page Mark
  right : Question → Page Mark → Bool

def Subject.start (subject : Subject Mark Question) (question : Question) : Work Mark := ⟨subject.page question, []⟩

/-- “Don't use this rule where this is seen as well.” The places are relative to where the rule is used. If there is nothing to be seen,
the rule isn't used any more at all. -/
structure Limit (Mark : Type) where
  rule : Step Mark
  sees : List (Site × Option (Sign Mark)) := []
deriving DecidableEq

/-- What a skill can contribute: a rule, or a limit on a rule. Nothing says in which order limits were learned, and all of them hold. -/
inductive Entry (Mark : Type) where
  | step (rule : Step Mark)
  | limit (limit : Limit Mark)
deriving DecidableEq

def rules (all : List (Entry Mark)) : List (Step Mark) := all.filterMap fun | .step rule => some rule | .limit _ => none
def limits (all : List (Entry Mark)) : List (Limit Mark) := all.filterMap fun | .step _ => none | .limit limit => some limit

/-- A skill that only has rules. -/
def steps (all : List (Step Mark)) : List (Entry Mark) := all.map .step

/-- Something that the learner does: the step taken, where, and what comes of it. -/
structure Move (Mark : Type) where
  step : Step Mark
  place : Site
  act : Act Mark
deriving DecidableEq

/-- All that these rules offer now. -/
def moves (all : List (Step Mark)) (work : Work Mark) : List (Move Mark) :=
  all.flatMap fun step => (step.places work.page).flatMap fun place => (step.here work place).map (⟨step, place, ·⟩)

def Limit.stops (limit : Limit Mark) (work : Work Mark) (move : Move Mark) : Bool :=
  limit.rule = move.step && (looks work.page move.place limit.sees fun _ => none).isSome

/-- The moves that the learner chooses from: all that the rules offer and no limit stops. A rule that was taught twice is still one rule. -/
def choices (all : List (Entry Mark)) (work : Work Mark) : List (Move Mark) :=
  ((moves (rules all) work).filter fun move => !(limits all).any (·.stops work move)).eraseDups

/-! What comes up while a question is done, and what it costs that something is new. -/

/-- What the learner has to look at for a rule: the marks and blanks of its cue and the marks that it needs in mind. -/
def Step.parts (rule : Step Mark) : Nat := rule.sees.length + rule.recalls.length

/-- What the learner has to look at for something new. For a limit, that is that the rule comes to mind, and what else has to be seen. -/
def Entry.parts : Entry Mark → Nat
  | .step rule => rule.parts
  | .limit this => 1 + this.sees.length

/-- There is something now that the learner would do if it weren't for this limit. -/
def Entry.stopsSome (all : List (Entry Mark)) (work : Work Mark) : Entry Mark → Bool
  | .step _ => false
  | .limit this => (moves (rules all) work).any (this.stops work ·)

/-- What the learner thinks about at a step when everything is mastered: the act, the marks held in mind, and the options that the move
rules out, which are those that the learner can choose before it and not after it.

What a limit stops is no option to begin with. While the limit is new, noticing it costs effort. Once it is mastered, it costs nothing, like
everything mastered: the learner sees at once that this is a case for something else, as they would with a longer cue. An exception that takes
working out isn't a limit but steps, and each of them counts. An option that stays open doesn't count yet. It counts later, as a step if the
learner takes it, or as ruled out if another move takes it away. -/
def busy (all : List (Entry Mark)) (work : Work Mark) (move : Move Mark) : Nat :=
  1 + work.mind.length + ((options (rules all) work).filter fun act => act ≠ move.act ∧ (∃ other ∈ choices all work, other.act = act) ∧
    ∀ other ∈ choices all (work.after move.act), other.act ≠ act).length

/-- Limits that stop something now for the first time in the question. -/
def noticed (all seen : List (Entry Mark)) (work : Work Mark) : List (Entry Mark) :=
  all.filter fun entry => entry.stopsSome all work && entry ∉ seen

/-- A step of the learner. -/
structure Moment (Mark : Type) where
  /-- The rule that is used, and the limits that are noticed just before. -/
  uses : List (Entry Mark)
  /-- What the learner thinks about apart from anything new. -/
  busy : Nat

/-- The steps of the learner, in order. Limits can also be noticed at the end, when the learner sees that nothing is left to do. -/
def timeline (all : List (Entry Mark)) : List (Entry Mark) → Work Mark → List (Move Mark) → List (Moment Mark)
  | seen, work, [] => [⟨noticed all seen work, 0⟩]
  | seen, work, move :: later =>
      ⟨.step move.step :: noticed all seen work, busy all work move⟩ :: timeline all (noticed all seen work ++ seen) (work.after move.act) later

/-- What the learner has to think about in addition at a step because this entry is new. If it is used now, they look at each part of its
cue. If it is only needed later, they have to keep in mind that it is. -/
def newness (entry : Entry Mark) (item : Moment Mark) (later : List (Moment Mark)) : Nat :=
  if entry ∈ item.uses then entry.parts else if later.any (entry ∈ ·.uses) then 1 else 0

/-- What it costs in a question that this entry is new. It doesn't depend on what else is new. -/
def charge (entry : Entry Mark) : List (Moment Mark) → Nat
  | [] => 0
  | item :: later => newness entry item later + charge entry later

/-- All that the learner has to think about at a step while these entries are new. -/
def demand (new : List (Entry Mark)) (item : Moment Mark) (later : List (Moment Mark)) : Nat :=
  item.busy + (new.map (newness · item later)).sum

/-- The most that the learner has to think about at any step. -/
def peak (new : List (Entry Mark)) : List (Moment Mark) → Nat
  | [] => 0
  | item :: later => max (demand new item later) (peak new later)

/-- All that the learner has to think about in a question, step by step, added up. -/
def total (new : List (Entry Mark)) : List (Moment Mark) → Nat
  | [] => 0
  | item :: later => demand new item later + total new later

/-- With nothing new, only the work is left. -/
theorem total_mastered : ∀ items : List (Moment Mark), total [] items = (items.map (·.busy)).sum
  | [] => rfl
  | item :: later => by simp [total, demand, total_mastered later]

/-- What the new entries cost is what their newness adds to the work. -/
theorem total_new (new : List (Entry Mark)) : ∀ items : List (Moment Mark), total new items = total [] items + (new.map (charge · items)).sum
  | [] => by
    have : ∀ new : List (Entry Mark), (new.map fun _ => 0).sum = 0 := fun new => by induction new <;> simp_all
    simp [total, charge, this]
  | item :: later => by
    have apart : (new.map (charge · (item :: later))).sum = (new.map (newness · item later)).sum + (new.map (charge · later)).sum := by
      induction new with
      | nil => rfl
      | cons entry rest ih => simp only [List.map_cons, List.sum_cons, charge] at ih ⊢; omega
    rw [apart, total, total, total_new new later]; simp only [demand, List.map_nil, List.sum_nil]; omega
/-! Getting a question right. -/

/-- Whatever the learner chooses, the work is over within this many steps and leaves a right answer. -/
def EndsRight (all : List (Entry Mark)) (right : Page Mark → Bool) : Nat → Work Mark → Prop
  | 0, work => choices all work = [] ∧ right work.page
  | count + 1, work => (choices all work = [] → right work.page) ∧ ∀ move ∈ choices all work, EndsRight all right count (work.after move.act)

instance (all : List (Entry Mark)) (right : Page Mark → Bool) : ∀ count work, Decidable (EndsRight all right count work)
  | 0, _ => inferInstanceAs (Decidable (_ ∧ _))
  | count + 1, work =>
    have := fun act => instDecidableEndsRight all right count (work.after act)
    inferInstanceAs (Decidable (_ ∧ ∀ move ∈ choices all work, EndsRight all right count (work.after move.act)))

/-! What the learner may do, move by move. -/

theorem mem_moves {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ moves all work) :
    move.step ∈ all ∧ move.act ∈ move.step.acts work := by
  simp only [moves, List.mem_flatMap, List.mem_map] at member
  obtain ⟨step, there, place, at_, act, can, rfl⟩ := member
  exact ⟨there, List.mem_flatMap.mpr ⟨place, at_, can⟩⟩

theorem moves_options {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ moves all work) : move.act ∈ options all work :=
  mem_options.mpr ⟨_, mem_moves member⟩

theorem options_moves {all : List (Step Mark)} {work : Work Mark} {act : Act Mark} (can : act ∈ options all work) : ∃ move ∈ moves all work, move.act = act := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨place, there, offers⟩ := List.mem_flatMap.mp offers
  exact ⟨⟨step, place, act⟩, List.mem_flatMap.mpr ⟨step, member, List.mem_flatMap.mpr ⟨place, there, List.mem_map.mpr ⟨act, offers, rfl⟩⟩⟩, rfl⟩

theorem choices_sub {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ choices all work) : move ∈ moves (rules all) work :=
  (List.mem_filter.mp (List.mem_eraseDups.mp member)).1

theorem choices_options {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ choices all work) : move.act ∈ options (rules all) work :=
  moves_options (choices_sub member)

omit [DecidableEq Mark] in
theorem mem_rules {all : List (Entry Mark)} {rule : Step Mark} : rule ∈ rules all ↔ .step rule ∈ all := by
  simp only [rules, List.mem_filterMap]
  exact ⟨fun ⟨entry, member, same⟩ => by cases entry <;> simp at same; subst same; exact member, fun member => ⟨_, member, rfl⟩⟩

omit [DecidableEq Mark] in
theorem mem_limits {all : List (Entry Mark)} {limit : Limit Mark} : limit ∈ limits all ↔ .limit limit ∈ all := by
  simp only [limits, List.mem_filterMap]
  exact ⟨fun ⟨entry, member, same⟩ => by cases entry <;> simp at same; subst same; exact member, fun member => ⟨_, member, rfl⟩⟩

/-- Without limits, the learner may do whatever the rules offer. -/
theorem choices_nil {all : List (Step Mark)} {work : Work Mark} : choices (steps all) work = [] ↔ options all work = [] := by
  have only : rules (steps all) = all := by simp [rules, steps, List.filterMap_map, Function.comp_def]
  have none_ : limits (steps all) = [] := by simp [limits, steps, List.filterMap_map, Function.comp_def]
  have same : choices (steps all) work = (moves all work).eraseDups := by
    simp only [choices, only, none_, List.any_nil, Bool.not_false, List.filter_eq_self.mpr fun _ _ => rfl]
  rw [same]
  constructor
  · intro none_
    refine List.eq_nil_iff_forall_not_mem.mpr fun act can => ?_
    obtain ⟨move, member, _⟩ := options_moves can
    rw [← List.mem_eraseDups, none_] at member; cases member
  · intro none_
    refine List.eq_nil_iff_forall_not_mem.mpr fun move member => ?_
    have := moves_options (List.mem_eraseDups.mp member); rw [none_] at this; cases this

omit [DecidableEq Mark] in
theorem rules_steps {all : List (Step Mark)} : rules (steps all) = all := by simp [rules, steps, List.filterMap_map, Function.comp_def]

/-- So a program without limits that always solves a problem by the model in `Paper.lean` always ends right here too. -/
theorem ends_of_over {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark}, OverWithin all count work →
    (∀ last, Reaches all work last → options all last = [] → right last.page) → EndsRight (steps all) right count work
  | 0, _, over, ends => ⟨choices_nil.mpr over, ends _ .refl over⟩
  | _ + 1, _, over, ends => ⟨fun none_ => ends _ .refl (choices_nil.mp none_), fun _ member =>
      have can := rules_steps (all := all) ▸ choices_options member
      ends_of_over (over _ can) fun last reaches => ends last (.step can reaches)⟩

/-! Showing that the learner can go wrong. -/

/-- Work on, each time with the choice at this number in the list. -/
def follow (all : List (Entry Mark)) : List Nat → Work Mark → Work Mark
  | [], work => work
  | pick :: picks, work => match (choices all work)[pick]? with
    | none => work
    | some move => follow all picks (work.after move.act)

theorem right_of_ends {all : List (Entry Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} (picks : List Nat) {work : Work Mark}, EndsRight all right count work →
    choices all (follow all picks work) = [] → right (follow all picks work).page
  | 0, [], _, ends, _ => ends.2
  | _ + 1, [], _, ends, over => ends.1 over
  | 0, pick :: picks, work, ends, _ => by unfold follow; simp only [ends.1, List.getElem?_nil]; exact ends.2
  | count + 1, pick :: picks, work, ends, over => by
    unfold follow at over ⊢
    split at over
    · exact ends.1 over
    · rename_i move some_; exact right_of_ends picks (ends.2 _ (List.mem_of_getElem? some_)) over
/-- One way of doing a question that ends with a wrong answer is enough. -/
theorem not_right {all : List (Entry Mark)} {right : Page Mark → Bool} {work : Work Mark} (picks : List Nat)
    (over : choices all (follow all picks work) = []) (wrong : ¬ right (follow all picks work).page) (count : Nat) : ¬ EndsRight all right count work :=
  fun ends => wrong (right_of_ends picks ends over)

/-! Allowing more steps changes nothing. -/

theorem EndsRight.more {all : List (Entry Mark)} {right : Page Mark → Bool} (more : Nat) : ∀ {count : Nat} {work : Work Mark},
    EndsRight all right count work → EndsRight all right (count + more) work
  | 0, work, ends => by
    cases more with
    | zero => exact ends
    | succ more => exact ⟨fun _ => ends.2, fun move member => by rw [ends.1] at member; cases member⟩
  | count + 1, work, ends => by
    rw [show count + 1 + more = (count + more) + 1 by omega]
    exact ⟨ends.1, fun move member => EndsRight.more more (ends.2 move member)⟩

end Ink
