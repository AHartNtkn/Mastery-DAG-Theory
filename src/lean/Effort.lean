import Machine

/-! Draft: what the learner may do while working, and how much they think about at each step once everything is mastered.

A skill can contribute new rules, and it can limit rules that are already known: from now on, a rule isn't used where something else is
seen too. That is how an exception, or a quicker method, takes over.

The count at a step is what the learner thinks about there when everything is mastered: the act, the marks held in mind, and the other
options that are ruled out. That each of these takes exactly one is an assumption, and not a measurement. What it takes to learn something new
is counted in `Better.lean`. -/

set_option autoImplicit false

namespace Ink

variable {Mark Question : Type} [DecidableEq Mark]

/-- The questions of a subject, as they look on the page, and the finished pages that answer them. -/
structure Subject (Mark Question : Type) where
  page : Question → Page Mark
  right : Question → Page Mark → Bool

def Subject.start (subject : Subject Mark Question) (question : Question) : Work Mark := ⟨subject.page question, []⟩

/-- “Don't use this rule where this is seen as well.” The ways start at the mark where the rule is used. If there is nothing to be seen,
the rule isn't used any more at all. -/
structure Limit (Mark : Type) where
  rule : Step Mark
  sees : List (Path × Option (Sign Mark)) := []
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

/-! What comes up while a question is done, and how much the learner thinks about. -/

/-- What the learner has to look at for a rule: the squares that they go through on the page and the marks that it needs in mind. -/
def Step.parts (rule : Step Mark) : Nat := rule.cue + rule.recalls.length

/-- What the learner goes by, written as a rule. A limit is learned like a rule for the case that it is about: the learner sees all that brings the limited rule to mind, and
what the limit adds. -/
def Entry.case : Entry Mark → Step Mark
  | .step rule => rule
  | .limit this => { this.rule with sees := this.rule.sees ++ this.sees }

/-- What the learner has to look at for something new. -/
def Entry.parts (entry : Entry Mark) : Nat := entry.case.parts

/-- The square that is written on, if one is. -/
def Act.site (act : Act Mark) : Option Site := match act.done with | .written site _ => some site | .held _ => none

/-- The mark that is written or taken into mind. -/
def Act.mark (act : Act Mark) : Mark := match act.done with | .written _ mark => mark | .held mark => mark

/-- The squares that the learner goes through for a move, with the one to write on. -/
def Move.squares (page : Page Mark) (move : Move Mark) : List Site :=
  ((move.step.sees.map (·.1) ++ match move.step.does with | .write way _ => [way] | .hold _ => []).flatMap prefixes).map (Path.to page move.place)

/-- This other move is one that the learner decides against by making the move: it starts at the same mark, or it goes through the square that is written on now. -/
def Move.Against (page : Page Mark) (move other : Move Mark) : Prop := other.place = move.place ∨ ∃ site ∈ other.squares page, some site = move.act.site

instance (page : Page Mark) (move other : Move Mark) : Decidable (move.Against page other) := inferInstanceAs (Decidable (_ ∨ _))

/-- What the learner rules out by this move, as pairs of a rule and what it would have written or taken into mind. The same thing in many places is one thing to decide about. -/
def against (all : List (Entry Mark)) (work : Work Mark) (move : Move Mark) : List (Step Mark × Mark) :=
  (((choices all work).filter fun other => other.act ≠ move.act ∧ move.Against work.page other ∧ ∀ still ∈ choices all (work.after move.act), still.act ≠ other.act).map
    fun other => (other.step, other.act.mark)).eraseDups

/-- What the learner thinks about at a step when everything is mastered: the act, the marks held in mind, and the options that the move
rules out, which are those that the learner can choose before it and not after it. Only what the learner is dealing with now counts: options at the same mark, and options
that go through the square that is written on. The rest of a large sheet of work doesn't, even if this move changes what can be done there.

What a limit stops is no option to begin with. While the limit is new, noticing it costs effort. Once it is mastered, it costs nothing, like
everything mastered: the learner sees at once that this is a case for something else, as they would with a longer cue. An exception that takes
working out isn't a limit but steps, and each of them counts. An option that stays open doesn't count yet. It counts later, as a step if the
learner takes it, or as ruled out if another move takes it away. -/
def busy (all : List (Entry Mark)) (work : Work Mark) (move : Move Mark) : Nat := 1 + work.mind.length + (against all work move).length

/-- What the learner thinks about at each step of this work when everything is mastered. -/
def busys (all : List (Entry Mark)) : Work Mark → List (Move Mark) → List Nat
  | _, [] => []
  | work, move :: later => busy all work move :: busys all (work.after move.act) later

/-- The learner can work in this way. -/
def Way (all : List (Entry Mark)) : Work Mark → List (Move Mark) → Prop
  | _, [] => True
  | work, move :: later => move ∈ choices all work ∧ Way all (work.after move.act) later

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

/-- Without limits, it is enough that the work is over at some point, and right whenever it is. -/
theorem ends_of_over {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark}, OverWithin all count work →
    (∀ last, Reaches all work last → options all last = [] → right last.page) → EndsRight (steps all) right count work
  | 0, _, over, ends => ⟨choices_nil.mpr over, ends _ .refl over⟩
  | _ + 1, _, over, ends => ⟨fun none_ => ends _ .refl (choices_nil.mp none_), fun _ member =>
      have can := rules_steps (all := all) ▸ choices_options member
      ends_of_over (over _ can) fun last reaches => ends last (.step can reaches)⟩

/-- A limit stops nothing for a learner who doesn't know its rule. So the skill that teaches where a rule doesn't hold needs the rule. -/
theorem limit_idle {all : List (Entry Mark)} {limit : Limit Mark} (unknown : limit.rule ∉ rules all) {work : Work Mark} {move : Move Mark}
    (there : move ∈ moves (rules all) work) : limit.stops work move = false :=
  Bool.eq_false_iff.mpr fun stops => by
    simp only [Limit.stops, Bool.and_eq_true, decide_eq_true_eq] at stops
    exact unknown (stops.1 ▸ (mem_moves there).1)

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
