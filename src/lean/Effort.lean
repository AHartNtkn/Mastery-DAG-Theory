import Machine

/-! Draft: what it costs to learn a skill, and how much the learner has to think about at once. `Helping.lean` says when mastering one skill
helps with learning another.

An author gives each skill a distribution: questions with weights, on which the skill is to be mastered. The questions say only what
a right answer is. They are not the tasks of a DAG.

A skill can contribute new rules, and it can limit rules that are already known: from now on, a rule isn't used where something else is
seen too. That is how an exception, or a quicker method, takes over.

Everything rests on one count: how much the learner has to think about at a step. That is the act, the marks held in mind, the other
options that are ruled out, and what comes from being new. Something new that is used at this step takes one look at each part of its cue,
because the learner can't yet see the cue as one thing. Something new that is still needed later in the question takes one, because the
learner can't yet count on it to come to mind. Something mastered takes nothing of its own.

The load is the highest count at any step. The work is the sum over the steps, with everything mastered. The learning cost of something new is
what its newness adds to that sum, averaged over the questions where it comes up, and a skill adds up everything new in it. That each of these takes exactly one is an assumption, and not a measurement. -/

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

/-! What comes up while a question is done, and what it costs that something is new. -/

/-- What the learner has to look at for a rule: the squares that they go through on the page and the marks that it needs in mind. -/
def Step.parts (rule : Step Mark) : Nat := rule.cue + rule.recalls.length

/-- What the learner has to look at for something new. For a limit, that is that the rule comes to mind at a mark, and the squares that they
go through from there. -/
def Entry.parts : Entry Mark → Nat
  | .step rule => rule.parts
  | .limit this => looked (this.sees.map (·.1))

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

/-! The ways of doing a question. -/

/-- A distribution: things with weights. -/
abbrev Weights (Question : Type) := List (Question × Rat)

/-- The average over a distribution. -/
def weighted (weights : Weights Question) (value : Question → Rat) : Rat := (weights.map fun pair => pair.2 * value pair.1).sum / (weights.map (·.2)).sum

/-- Every way of working on until there is nothing left to do, or until this many moves, and how likely it is. All the moves that the
learner can choose from are equally likely, assuming that nothing they know tells them which is better. If a mark on the page shows which one
is, going by it is something to learn, and a skill can teach it as a limit. -/
def ways (all : List (Entry Mark)) : Nat → Work Mark → Weights (List (Move Mark))
  | 0, _ => [([], 1)]
  | count + 1, work => match choices all work with
    | [] => [([], 1)]
    | now => now.flatMap fun move => (ways all count (work.after move.act)).map fun way => (move :: way.1, way.2 / now.length)

/-- This comes up on the way: the rule is used, or the limit stops something. -/
def comes (all : List (Entry Mark)) (entry : Entry Mark) : Work Mark → List (Move Mark) → Bool
  | work, [] => entry.stopsSome all work
  | work, move :: later => entry.stopsSome all work || .step move.step = entry || comes all entry (work.after move.act) later

/-- Whatever the learner chooses, the work is over within this many steps and leaves a right answer. -/
def EndsRight (all : List (Entry Mark)) (right : Page Mark → Bool) : Nat → Work Mark → Prop
  | 0, work => choices all work = [] ∧ right work.page
  | count + 1, work => (choices all work = [] → right work.page) ∧ ∀ move ∈ choices all work, EndsRight all right count (work.after move.act)

instance (all : List (Entry Mark)) (right : Page Mark → Bool) : ∀ count work, Decidable (EndsRight all right count work)
  | 0, _ => inferInstanceAs (Decidable (_ ∧ _))
  | count + 1, work =>
    have := fun act => instDecidableEndsRight all right count (work.after act)
    inferInstanceAs (Decidable (_ ∧ ∀ move ∈ choices all work, EndsRight all right count (work.after move.act)))

/-- The learner can work in this way. -/
def Way (all : List (Entry Mark)) : Work Mark → List (Move Mark) → Prop
  | _, [] => True
  | work, move :: later => move ∈ choices all work ∧ Way all (work.after move.act) later

def highest : List Nat → Nat
  | [] => 0
  | value :: values => max value (highest values)

theorem highest_le_of {most : Nat} : ∀ {values : List Nat}, (∀ value ∈ values, value ≤ most) → highest values ≤ most
  | [], _ => Nat.zero_le _
  | value :: _, less => Nat.max_le.mpr ⟨less value List.mem_cons_self, highest_le_of fun other member => less other (List.mem_cons_of_mem _ member)⟩

theorem le_highest {least : Nat} : ∀ {values : List Nat} {value : Nat}, value ∈ values → least ≤ value → least ≤ highest values
  | first :: rest, value, member, more => by
    unfold highest
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have := le_highest member more; omega

/-! Learning a skill. -/

variable (subject : Subject Mark Question)

/-- The ways of doing a question on which this comes up. -/
def waysWith (all : List (Entry Mark)) (entry : Entry Mark) (count : Nat) (question : Question) : Weights (List (Move Mark)) :=
  (ways all count (subject.start question)).filter fun way => comes all entry (subject.start question) way.1

/-- The cost of learning one new entry: what its newness costs in a question where it comes up, on average over those questions. -/
def entryCost (all : List (Entry Mark)) (count : Nat) (weights : Weights Question) (entry : Entry Mark) : Rat :=
  weighted (weights.filter fun pair => waysWith subject all entry count pair.1 ≠ []) fun question =>
    weighted (waysWith subject all entry count question) fun way => (charge entry (timeline all [] (subject.start question) way) : Rat)

def cost (all : List (Entry Mark)) (count : Nat) (weights : Weights Question) (entries : List (Entry Mark)) : Rat :=
  (entries.map (entryCost subject all count weights)).sum

/-- What the learner already knows is not learned again, and listing something twice makes no difference. -/
def fresh (known skill : List (Entry Mark)) : List (Entry Mark) := (skill.filter (· ∉ known)).eraseDups

omit [DecidableEq Mark] in
theorem mem_fresh [DecidableEq Mark] {known skill : List (Entry Mark)} {entry : Entry Mark} : entry ∈ fresh known skill ↔ entry ∈ skill ∧ entry ∉ known := by
  simp [fresh]

/-- The learner always answers every question in the distribution, within this many steps. -/
def Answers (all : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Prop :=
  ∀ pair ∈ weights, EndsRight all (subject.right pair.1) count (subject.start pair.1)

instance (all : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Decidable (Answers subject all count weights) :=
  inferInstanceAs (Decidable (∀ pair ∈ weights, _))

/-- The skill can be mastered on its distribution. The learner always answers every question in it, within this many steps, and everything
in the skill can come up in some question, whether it is new or not. -/
structure Masters (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Prop where
  fair : ∀ pair ∈ weights, 0 < pair.2
  ends : Answers subject (known ++ skill) count weights
  used : ∀ entry ∈ skill, ∃ pair ∈ weights, waysWith subject (known ++ skill) entry count pair.1 ≠ []

/-- What it costs to learn the skill when this is known. This and the load mean something only when the skill can be mastered on these
questions within this many steps. -/
def learning (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Rat :=
  cost subject (known ++ skill) count weights (fresh known skill)

/-- The most that the learner has to think about at any step of these questions while these entries are new. -/
def loadOf (all : List (Entry Mark)) (count : Nat) (weights : Weights Question) (new : List (Entry Mark)) : Nat :=
  highest (weights.map fun pair => highest ((ways all count (subject.start pair.1)).map fun way =>
    peak new (timeline all [] (subject.start pair.1) way.1)))

/-- The most that the learner has to think about at any step while learning the skill. -/
def load (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Nat :=
  loadOf subject (known ++ skill) count weights (fresh known skill)

/-- The average work of a question once the skill is mastered. -/
def use (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Rat :=
  weighted weights fun question => weighted (ways (known ++ skill) count (subject.start question)) fun way =>
    ((((timeline (known ++ skill) [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)

/-- The skill is mastered on whole tasks, and everything that can come up in a task has come up in them. So the learner has put the parts
together. This doesn't say that every task gets a right answer, which a DAG has to show as well. -/
def Anchors (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) (task : Page Mark → Prop) : Prop :=
  Masters subject known skill count weights ∧ (∀ pair ∈ weights, task (subject.page pair.1)) ∧
    ∀ page, task page → ∀ way, Way (known ++ skill) ⟨page, []⟩ way → ∀ entry ∈ known ++ skill, comes (known ++ skill) entry ⟨page, []⟩ way = true →
      ∃ pair ∈ weights, waysWith subject (known ++ skill) entry count pair.1 ≠ []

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

theorem mem_ways {all : List (Entry Mark)} : ∀ {count : Nat} {work : Work Mark} {way : List (Move Mark) × Rat},
    way ∈ ways all count work → Way all work way.1 ∧ 0 < way.2
  | 0, _, _, member => by simp only [ways, List.mem_singleton] at member; subst member; exact ⟨trivial, (by decide : (0 : Rat) < 1)⟩
  | count + 1, work, way, member => by
    unfold ways at member
    split at member
    · simp only [List.mem_singleton] at member; subst member; exact ⟨trivial, (by decide : (0 : Rat) < 1)⟩
    · obtain ⟨move, there, member⟩ := List.mem_flatMap.mp member
      obtain ⟨later, here, rfl⟩ := List.mem_map.mp member
      have ⟨can, more⟩ := mem_ways here
      refine ⟨⟨there, can⟩, ?_⟩
      dsimp only
      rw [Rat.div_def]
      exact Rat.mul_pos more (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_of_mem there)))

/-- There is always a way. -/
theorem ways_some {all : List (Entry Mark)} : ∀ {count : Nat} {work : Work Mark}, ways all count work ≠ []
  | 0, _ => by simp [ways]
  | count + 1, work => by
    unfold ways
    split
    · simp
    · rename_i some_
      obtain ⟨move, there⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ (ways_some (all := all) (count := count) (work := work.after move.act))
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨move, there, List.mem_map.mpr ⟨way, here, rfl⟩⟩)

theorem waysWith_fair {all : List (Entry Mark)} {entry : Entry Mark} {count : Nat} {question : Question} :
    ∀ way ∈ waysWith subject all entry count question, 0 < way.2 := fun _ member => (mem_ways (List.mem_filter.mp member).1).2

/-! What is on the timeline. -/

theorem mem_noticed {all seen : List (Entry Mark)} {work : Work Mark} {entry : Entry Mark} :
    entry ∈ noticed all seen work ↔ entry ∈ all ∧ entry.stopsSome all work = true ∧ entry ∉ seen := by
  simp [noticed, List.mem_filter]

/-- An entry that comes up on the way is on the timeline. -/
theorem any_of_comes {all : List (Entry Mark)} {entry : Entry Mark} (known : entry ∈ all) : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark},
    entry ∉ seen → comes all entry work way = true → (timeline all seen work way).any (entry ∈ ·.uses) = true
  | [], _, _, unseen, up => by simp [timeline, mem_noticed.mpr ⟨known, up, unseen⟩]
  | move :: later, seen, work, unseen, up => by
    unfold timeline
    rw [List.any_cons]
    by_cases now : entry ∈ noticed all seen work
    · simp [now]
    · have still : entry.stopsSome all work = false := by
        cases here : entry.stopsSome all work with
        | false => rfl
        | true => exact absurd (mem_noticed.mpr ⟨known, here, unseen⟩) now
      unfold comes at up
      rw [still, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at up
      rcases up with same | up
      · simp [same]
      · rw [any_of_comes known (fun member => (List.mem_append.mp member).elim now unseen) up, Bool.or_true]

/-- What is on the timeline comes up on the way. -/
theorem comes_of_mem {all : List (Entry Mark)} : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark} {item : Moment Mark} {entry : Entry Mark},
    item ∈ timeline all seen work way → entry ∈ item.uses → comes all entry work way = true
  | [], _, _, _, _, member, uses => by
    rw [timeline, List.mem_singleton] at member; subst member
    exact (mem_noticed.mp uses).2.1
  | move :: later, seen, work, item, entry, member, uses => by
    unfold comes
    rcases List.mem_cons.mp member with rfl | member
    · rcases List.mem_cons.mp uses with rfl | uses
      · simp
      · simp [(mem_noticed.mp uses).2.1]
    · simp [comes_of_mem member uses]

/-! Averages. -/

theorem total_nonneg {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 ≤ pair.2) : 0 ≤ (weights.map (·.2)).sum := by
  induction weights with
  | nil => exact Rat.le_refl
  | cons pair rest ih =>
    rw [List.map_cons, List.sum_cons]
    have := ih fun other member => fair other (List.mem_cons_of_mem _ member)
    have := fair pair List.mem_cons_self
    grind

theorem sum_const {weights : Weights Question} (value : Rat) : (weights.map fun pair => pair.2 * value).sum = (weights.map (·.2)).sum * value := by
  induction weights with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem total_pos {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) (some_ : weights ≠ []) : 0 < (weights.map (·.2)).sum := by
  cases weights with
  | nil => exact absurd rfl some_
  | cons pair rest =>
    have := total_nonneg (weights := rest) fun other member => Rat.le_of_lt (fair other (List.mem_cons_of_mem _ member))
    have := fair pair List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]; grind

theorem weighted_const {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) (some_ : weights ≠ []) (value : Rat) :
    weighted weights (fun _ => value) = value := by
  have := total_pos fair some_
  unfold weighted
  rw [sum_const, Rat.div_def, Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]

theorem weighted_le_on {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) {one other : Question → Rat}
    (less : ∀ pair ∈ weights, one pair.1 ≤ other pair.1) : weighted weights one ≤ weighted weights other := by
  unfold weighted
  rw [Rat.div_def, Rat.div_def]
  refine Rat.mul_le_mul_of_nonneg_right (sum_le_sum _ _ _ fun pair member => Rat.mul_le_mul_of_nonneg_left (less pair member) (Rat.le_of_lt (fair pair member))) ?_
  rcases Rat.le_iff_lt_or_eq.mp (total_nonneg fun pair member => Rat.le_of_lt (fair pair member)) with more | same
  · exact Rat.le_of_lt (Rat.inv_pos.mpr more)
  · rw [← same, Rat.inv_zero]; exact Rat.le_refl

omit [DecidableEq Mark] in
theorem weighted_congr {weights : Weights Question} {one other : Question → Rat} (same : ∀ pair ∈ weights, one pair.1 = other pair.1) :
    weighted weights one = weighted weights other :=
  congrArg (· / _) (congrArg List.sum (List.map_congr_left fun pair member => congrArg (pair.2 * ·) (same pair member)))

/-- On the same questions, a skill costs exactly as much as its two parts, each learned with the other mastered. So splitting a skill saves
learning cost only when a part can be mastered on questions that are shorter for it. That less is new at a time shows in the load. -/
theorem split {all one other : List (Entry Mark)} {count : Nat} {weights : Weights Question} :
    cost subject all count weights (one ++ other) = cost subject all count weights one + cost subject all count weights other := by
  simp [cost, List.map_append, List.sum_append]

-- Waits for `cost` to become a sum of looks. Then this is immediate.
theorem cost_nonneg (all : List (Entry Mark)) (count : Nat) (weights : Weights Question) (new : List (Entry Mark)) : 0 ≤ cost subject all count weights new := sorry

/-- More that is new never makes a step easier. -/
theorem peak_more {new more : List (Entry Mark)} : ∀ items : List (Moment Mark), peak new items ≤ peak (new ++ more) items
  | [] => Nat.le_refl _
  | item :: later => by
    have := peak_more (new := new) (more := more) later
    simp only [peak, demand, List.map_append, List.sum_append]; omega

theorem loadOf_more {all new more : List (Entry Mark)} {count : Nat} {weights : Weights Question} :
    loadOf subject all count weights new ≤ loadOf subject all count weights (new ++ more) := by
  refine highest_le_of fun value member => ?_
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  refine highest_le_of fun value member => ?_
  obtain ⟨way, here, rfl⟩ := List.mem_map.mp member
  exact le_highest (List.mem_map.mpr ⟨pair, there, rfl⟩) (le_highest (List.mem_map.mpr ⟨way, here, rfl⟩) (peak_more _))

/-! Steps that can't come up make no difference. This makes the work of a question quicker to calculate, when it is known which marks
can be written where. Different ways of working may write different marks at the same place. -/

/-- The situation can hold here at some time, when the work starts with one page and only these marks can be written. Where a way goes along
a row or a column depends on what is written, so then nothing is ruled out. -/
def Step.canFit (start final : Page Mark) (step : Step Mark) (place : Site) : Bool :=
  step.sees.all fun look => match look.1.far, look.2 with
    | some far, some (.mark mark) => (shift place far, mark) ∈ final
    | some far, none => start.at (shift place far) = none
    | none, some (.mark mark) => final.any (·.2 = mark)
    | _, _ => true

/-- Every mark that the step looks for can be on the page. This is quick to check, and most steps fail it. -/
def Step.canAppear (final : Page Mark) (step : Step Mark) : Bool :=
  step.sees.all fun look => match look.2 with
    | some (.mark mark) => final.any (·.2 = mark)
    | _ => true

theorem canAppear_of {start final : Page Mark} {step : Step Mark} {place : Site} (fits : step.canFit start final place = true) : step.canAppear final = true := by
  refine List.all_eq_true.mpr fun look member => ?_
  have := List.all_eq_true.mp fits look member
  split at this
  · rename_i mark _ here; simp only [here]; exact List.any_eq_true.mpr ⟨_, of_decide_eq_true this, by simp⟩
  · rename_i _ here; simp [here]
  · rename_i _ here; simp only [here]; exact this
  · rename_i one two three
    split
    · rename_i mark here
      cases far : look.1.far with
      | none => exact absurd here (three mark far)
      | some far' => exact absurd here (one far' mark far)
    · rfl

/-- The step can come up somewhere. -/
def Step.canCome (start final : Page Mark) (step : Step Mark) : Bool := step.canAppear final && (step.places final).any (step.canFit start final)

/-- Taken here, the step writes one of these marks. -/
def Step.agrees (final : Page Mark) (step : Step Mark) (place : Site) : Bool :=
  match step.does with
  | .write way (.mark mark) => match way.far with
    | some far => (shift place far, mark) ∈ final
    | none => false
  | _ => false

/-- Wherever a step can come up, it writes one of these marks. -/
def Closed (all : List (Step Mark)) (start final : Page Mark) : Prop :=
  ∀ step ∈ all, ∀ place ∈ step.places final, step.canFit start final place = true → step.agrees final place = true

instance (all : List (Step Mark)) (start final : Page Mark) : Decidable (Closed all start final) :=
  decidable_of_iff (∀ step ∈ all, step.canAppear final = true → ∀ place ∈ step.places final, step.canFit start final place = true → step.agrees final place = true)
    ⟨fun fine step member place there fits => fine step member (canAppear_of fits) place there fits, fun fine step member _ => fine step member⟩

/-- The page still has everything from the start, and otherwise only these marks. -/
def Stays (start final : Page Mark) (work : Work Mark) : Prop :=
  (∀ place mark, start.at place = some mark → work.page.at place = some mark) ∧
    ∀ place mark, work.page.at place = some mark → (place, mark) ∈ final

theorem looks_canFit {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {place : Site} :
    ∀ {sees : List (Path × Option (Sign Mark))} {names last : Names Mark}, looks work.page place sees names = some last →
      sees.all (fun look => match look.1.far, look.2 with
        | some far, some (.mark mark) => decide ((shift place far, mark) ∈ final)
        | some far, none => decide (start.at (shift place far) = none)
        | none, some (.mark mark) => final.any (·.2 = mark)
        | _, _ => true) = true
  | [], _, _, _ => rfl
  | (way, sign) :: rest, names, last, found => by
    unfold looks at found
    rw [List.all_cons, Bool.and_eq_true]
    cases to : way.to work.page place with
    | none => simp [to] at found
    | some site =>
      simp only [to] at found
      split at found
      · rename_i blank
        refine ⟨?_, looks_canFit inside found⟩
        cases known : way.far with
        | none => rfl
        | some far =>
          rw [Path.to_far work.page known place] at to; cases to
          cases here : start.at (shift place far) with
          | none => simp [here]
          | some mark => rw [inside.1 _ _ here] at blank; cases blank
      · rename_i sign mark here
        obtain ⟨names', read, found⟩ := Option.bind_eq_some_iff.mp found
        refine ⟨?_, looks_canFit inside found⟩
        cases sign with
        | name _ => cases way.far <;> rfl
        | mark this =>
          simp only [Sign.read] at read
          split at read
          · rename_i same; subst same
            have there := inside.2 _ _ here
            cases known : way.far with
            | none => exact List.any_eq_true.mpr ⟨_, there, by simp⟩
            | some far => rw [Path.to_far work.page known place] at to; cases to; simpa using there
          · cases read
      · cases found

omit [DecidableEq Mark] in
theorem at_isSome {page : Page Mark} {place : Site} : (page.at place).isSome ↔ ∃ mark ∈ page, mark.1 = place := by
  simp [Page.at, List.find?_isSome]

omit [DecidableEq Mark] in
theorem places_canCome {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {step : Step Mark} {place : Site}
    (there : place ∈ step.places work.page) : place ∈ step.places final := by
  unfold Step.places at there ⊢
  split
  · rename_i here; rwa [ite_eq_left here] at there
  · rename_i here
    rw [ite_eq_right here] at there
    obtain ⟨mark, member, same⟩ := List.mem_map.mp there
    obtain ⟨seen, here⟩ := Option.isSome_iff_exists.mp (at_isSome.mpr ⟨mark, member, same⟩)
    exact List.mem_map.mpr ⟨_, inside.2 _ _ here, rfl⟩

theorem canFit_here {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {step : Step Mark} {place : Site}
    {act : Act Mark} (offers : act ∈ step.here work place) : step.canFit start final place = true := by
  unfold Step.here Step.fits at offers
  split at offers
  · simp at offers
  · rename_i names found
    exact looks_canFit inside found

theorem here_none {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {step : Step Mark}
    (never : step.canCome start final = false) {place : Site} (there : place ∈ step.places work.page) : step.here work place = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ offers => by
    have := List.any_eq_true.mpr ⟨place, places_canCome inside there, canFit_here inside offers⟩
    rw [Step.canCome, this, canAppear_of (canFit_here inside offers)] at never; cases never

theorem flatMap_filter {Item Other : Type} (keep : Item → Bool) (value : Item → List Other) : ∀ items : List Item,
    (∀ item, keep item = false → value item = []) → items.flatMap value = (items.filter keep).flatMap value
  | [], _ => rfl
  | item :: items, none_ => by
    cases here : keep item <;> simp [here, flatMap_filter keep value items none_, none_ item]

theorem moves_within {all : List (Step Mark)} {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) :
    moves all work = moves (all.filter (·.canCome start final)) work :=
  flatMap_filter _ _ _ fun step never => List.flatMap_eq_nil_iff.mpr fun place there => by rw [here_none inside never there]; rfl

theorem options_within {all : List (Step Mark)} {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) :
    options all work = options (all.filter (·.canCome start final)) work := by
  refine congrArg List.eraseDups (flatMap_filter (·.canCome start final) (·.acts work) all fun step never => List.flatMap_eq_nil_iff.mpr fun place there => here_none inside never there)

theorem stays_after {all : List (Step Mark)} {start final : Page Mark} (closed : Closed all start final) {work : Work Mark}
    (inside : Stays start final work) {act : Act Mark} (can : act ∈ options all work) : Stays start final (work.after act) := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨place, there, offers⟩ := List.mem_flatMap.mp offers
  have fine := closed step member place (places_canCome inside there) (canFit_here inside offers)
  unfold Step.agrees at fine
  split at fine
  · rename_i way mark does
    split at fine
    case h_2 => cases fine
    rename_i far known
    simp only [Step.here, List.mem_filterMap, does, Doing.here, Sign.value, Option.bind_some, Path.to_far work.page known] at offers
    obtain ⟨found, _, offers⟩ := offers
    split at offers
    · rename_i blank
      simp only [Option.map_some, Option.some.injEq] at offers
      subst offers
      have now : ∀ other, (work.after ⟨work.mind.filter (· ∈ found.2), .written (shift place far) mark⟩).page.at other =
          if shift place far = other then some mark else work.page.at other := by
        intro other
        simp only [Work.after, Page.at, List.find?_cons]
        by_cases same : shift place far = other <;> simp [same]
      refine ⟨fun other seen here => ?_, fun other seen here => ?_⟩
      · rw [now]
        split
        · rename_i same; subst same; rw [inside.1 _ _ here] at blank; cases blank
        · exact inside.1 _ _ here
      · rw [now] at here
        split at here
        · rename_i same; subst same; cases here; simpa using fine
        · exact inside.2 _ _ here
    · simp at offers
  · cases fine

/-- The entry can come up somewhere. -/
def Entry.canCome (start final : Page Mark) : Entry Mark → Bool
  | .step rule => rule.canCome start final
  | .limit this => this.rule.canCome start final

theorem rules_filter {start final : Page Mark} (all : List (Entry Mark)) : rules (all.filter (·.canCome start final)) = (rules all).filter (·.canCome start final) := by
  induction all with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | step rule =>
      have cons : ∀ rest, rules (.step rule :: rest) = rule :: rules rest := fun _ => rfl
      by_cases here : rule.canCome start final <;>
        simp only [List.filter_cons, show Entry.canCome start final (.step rule) = rule.canCome start final from rfl, cons, here, ite_true, Bool.false_eq_true, ite_false, ih]
    | limit limit =>
      have cons : ∀ rest, rules (.limit limit :: rest) = rules rest := fun _ => rfl
      by_cases here : limit.rule.canCome start final <;>
        simp only [List.filter_cons, show Entry.canCome start final (.limit limit) = limit.rule.canCome start final from rfl, cons, here, ite_true, Bool.false_eq_true, ite_false, ih]

section Within

variable {all : List (Entry Mark)} {start final : Page Mark}

theorem step_canCome {work : Work Mark} {move : Move Mark} (inside : Stays start final work) (member : move ∈ moves (rules all) work) : move.step.canCome start final = true := by
  rw [moves_within inside] at member
  exact (List.mem_filter.mp (mem_moves member).1).2

theorem moves_few {work : Work Mark} (inside : Stays start final work) : moves (rules (all.filter (·.canCome start final))) work = moves (rules all) work := by
  rw [rules_filter]; exact (moves_within inside).symm

theorem options_few {work : Work Mark} (inside : Stays start final work) : options (rules (all.filter (·.canCome start final))) work = options (rules all) work := by
  rw [rules_filter]; exact (options_within inside).symm

/-- A limit on a rule that can't come up stops nothing. -/
theorem canCome_of_stops {work : Work Mark} {move : Move Mark} {limit : Limit Mark} (inside : Stays start final work) (member : move ∈ moves (rules all) work)
    (stops : limit.stops work move = true) : (Entry.limit limit).canCome start final = true := by
  simp only [Limit.stops, Bool.and_eq_true, decide_eq_true_eq] at stops
  simp only [Entry.canCome, stops.1]; exact step_canCome inside member

theorem stopsSome_few {work : Work Mark} (inside : Stays start final work) (entry : Entry Mark) :
    entry.stopsSome (all.filter (·.canCome start final)) work = entry.stopsSome all work := by
  cases entry with
  | step _ => rfl
  | limit limit => simp only [Entry.stopsSome, moves_few inside]

theorem canCome_of_stopsSome {work : Work Mark} (inside : Stays start final work) {entry : Entry Mark} (stops : entry.stopsSome all work = true) : entry.canCome start final = true := by
  cases entry with
  | step _ => cases stops
  | limit limit =>
    obtain ⟨move, member, stops⟩ := List.any_eq_true.mp stops
    exact canCome_of_stops inside member stops

theorem choices_within {work : Work Mark} (inside : Stays start final work) : choices all work = choices (all.filter (·.canCome start final)) work := by
  unfold choices
  rw [moves_few inside]
  refine congrArg List.eraseDups (List.filter_congr fun move member => congrArg not (Bool.eq_iff_iff.mpr ?_))
  simp only [List.any_eq_true, mem_limits, List.mem_filter]
  exact ⟨fun ⟨limit, there, stops⟩ => ⟨limit, ⟨there, canCome_of_stops inside member stops⟩, stops⟩, fun ⟨limit, there, stops⟩ => ⟨limit, there.1, stops⟩⟩

variable (closed : Closed (rules all) start final)
include closed

theorem ways_within : ∀ (count : Nat) (work : Work Mark), Stays start final work → ways all count work = ways (all.filter (·.canCome start final)) count work
  | 0, _, _ => rfl
  | count + 1, work, inside => by
    unfold ways
    rw [← choices_within inside]
    split
    · rfl
    · refine congrArg List.flatten (List.map_congr_left fun move member => ?_)
      rw [ways_within count _ (stays_after closed inside (choices_options member))]

omit closed in
theorem noticed_within {seen : List (Entry Mark)} {work : Work Mark} (inside : Stays start final work) :
    noticed all seen work = noticed (all.filter (·.canCome start final)) seen work := by
  unfold noticed
  rw [List.filter_filter]
  refine List.filter_congr fun entry _ => ?_
  rw [stopsSome_few inside]
  cases here : entry.stopsSome all work with
  | false => simp
  | true => simp [canCome_of_stopsSome inside here]

theorem busy_within {work : Work Mark} {move : Move Mark} (inside : Stays start final work) (can : move ∈ choices all work) :
    busy all work move = busy (all.filter (·.canCome start final)) work move := by
  unfold busy
  rw [options_few inside, choices_within (stays_after closed inside (choices_options can)), choices_within inside]

theorem timeline_within : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    timeline all seen work way = timeline (all.filter (·.canCome start final)) seen work way
  | [], _, _, inside, _ => by rw [timeline, timeline, ← noticed_within inside]
  | move :: way, seen, work, inside, can => by
    rw [timeline, timeline, ← noticed_within inside, busy_within closed inside can.1, timeline_within (stays_after closed inside (choices_options can.1)) can.2]

theorem canCome_of_comes {entry : Entry Mark} : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    comes all entry work way = true → entry.canCome start final = true
  | [], _, inside, _, up => canCome_of_stopsSome inside up
  | move :: way, work, inside, can, up => by
    unfold comes at up
    rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq] at up
    rcases up with (stops | rfl) | up
    · exact canCome_of_stopsSome inside stops
    · exact step_canCome inside (choices_sub can.1)
    · exact canCome_of_comes (stays_after closed inside (choices_options can.1)) can.2 up

theorem comes_within {entry : Entry Mark} : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    comes all entry work way = comes (all.filter (·.canCome start final)) entry work way
  | [], _, inside, _ => (stopsSome_few inside entry).symm
  | move :: way, work, inside, can => by
    rw [comes, comes, stopsSome_few inside, comes_within (stays_after closed inside (choices_options can.1)) can.2]

theorem timeline_canCome {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark} (inside : Stays start final work) (can : Way all work way) :
    ∀ item ∈ timeline all seen work way, ∀ entry ∈ item.uses, entry.canCome start final = true := fun _ member _ uses =>
  canCome_of_comes closed inside can (comes_of_mem member uses)

omit closed in
theorem peak_new {new : List (Entry Mark)} : ∀ {items : List (Moment Mark)}, (∀ item ∈ items, ∀ entry ∈ item.uses, entry.canCome start final = true) →
    peak new items = peak (new.filter (·.canCome start final)) items
  | [], _ => rfl
  | item :: later, can => by
    have none_ : ∀ entry : Entry Mark, entry.canCome start final = false → newness entry item later = 0 := fun entry never => by
      have out : ∀ one ∈ item :: later, entry ∉ one.uses := fun one member uses => by rw [can one member entry uses] at never; cases never
      have : later.any (entry ∈ ·.uses) = false := List.any_eq_false.mpr fun one member => by simpa using out one (List.mem_cons_of_mem _ member)
      simp [newness, out item List.mem_cons_self, this]
    have same : (new.map (newness · item later)).sum = ((new.filter (·.canCome start final)).map (newness · item later)).sum := by
      induction new with
      | nil => rfl
      | cons entry rest ih =>
        cases here : entry.canCome start final with
        | true => simp [here, ih]
        | false => simp [here, ih, none_ entry here]
    rw [peak, peak, demand, demand, same, peak_new fun other member => can other (List.mem_cons_of_mem _ member)]

theorem ends_within (right : Page Mark → Bool) : ∀ (count : Nat) {work : Work Mark}, Stays start final work →
    (EndsRight all right count work ↔ EndsRight (all.filter (·.canCome start final)) right count work)
  | 0, work, inside => by rw [EndsRight, EndsRight, ← choices_within inside]
  | count + 1, work, inside => by
    unfold EndsRight
    rw [← choices_within inside]
    exact and_congr_right fun _ => forall_congr' fun move => imp_congr_right fun can =>
      ends_within right count (stays_after closed inside (choices_options can))

end Within

/-! Showing that a skill can't be mastered. -/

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

/-- One way of doing one question that ends with a wrong answer is enough. -/
theorem not_answers {all : List (Entry Mark)} {weights : Weights Question} (pair : Question × Rat) (member : pair ∈ weights) (picks : List Nat)
    (over : choices all (follow all picks (subject.start pair.1)) = []) (wrong : ¬ subject.right pair.1 (follow all picks (subject.start pair.1)).page) (count : Nat) :
    ¬ Answers subject all count weights :=
  fun answers => wrong (right_of_ends picks (answers pair member) over)

theorem not_masters {known skill : List (Entry Mark)} {weights : Weights Question} (pair : Question × Rat) (member : pair ∈ weights) (picks : List Nat)
    (over : choices (known ++ skill) (follow (known ++ skill) picks (subject.start pair.1)) = [])
    (wrong : ¬ subject.right pair.1 (follow (known ++ skill) picks (subject.start pair.1)).page) (count : Nat) : ¬ Masters subject known skill count weights :=
  fun masters => not_answers subject pair member picks over wrong count masters.ends

/-! Once the work is sure to be over, allowing more steps changes nothing. -/

theorem ways_more {all : List (Entry Mark)} {right : Page Mark → Bool} (more : Nat) : ∀ {count : Nat} {work : Work Mark},
    EndsRight all right count work → ways all (count + more) work = ways all count work
  | 0, work, ends => by
    cases more with
    | zero => rfl
    | succ more => simp only [ways, ends.1]
  | count + 1, work, ends => by
    rw [show count + 1 + more = (count + more) + 1 by omega]
    unfold ways
    split
    · rfl
    · refine congrArg List.flatten (List.map_congr_left fun move member => ?_)
      rw [ways_more more (ends.2 _ member)]

theorem ways_same {all : List (Entry Mark)} {right : Page Mark → Bool} {one other : Nat} {work : Work Mark}
    (first : EndsRight all right one work) (second : EndsRight all right other work) : ways all one work = ways all other work := by
  rw [← ways_more other first, ← ways_more one second, Nat.add_comm]

omit [DecidableEq Mark] in
/-- At the start, the page has only marks from this list. -/
theorem stays_start {question : Question} {final : Page Mark} (start : ∀ mark ∈ subject.page question, mark ∈ final) :
    Stays (subject.page question) final (subject.start question) := by
  refine ⟨fun _ _ here => here, fun place mark here => ?_⟩
  simp only [Subject.start, Page.at, Option.map_eq_some_iff] at here
  obtain ⟨other, found, same⟩ := here
  have at_ := List.find?_some found
  have := start other (List.mem_of_find?_eq_some found)
  simp only [decide_eq_true_eq] at at_
  subst at_ same
  exact this

/-- So the cost of learning a skill and its load don't depend on how many steps are allowed, as long as they are enough. -/
theorem cost_same {known skill : List (Entry Mark)} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) (new : List (Entry Mark)) :
    cost subject (known ++ skill) one weights new = cost subject (known ++ skill) other weights new := by
  have same : ∀ pair ∈ weights, ∀ entry, waysWith subject (known ++ skill) entry one pair.1 = waysWith subject (known ++ skill) entry other pair.1 := fun pair member _ =>
    congrArg (List.filter _) (ways_same (first.ends pair member) (second.ends pair member))
  refine congrArg List.sum (List.map_congr_left fun entry _ => ?_)
  unfold entryCost
  rw [List.filter_congr fun pair member => by rw [same pair member entry]]
  exact weighted_congr fun pair member => by rw [same pair (List.mem_filter.mp member).1 entry]

theorem learning_same {known skill : List (Entry Mark)} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) :
    learning subject known skill one weights = learning subject known skill other weights := cost_same subject first second _

theorem loadOf_same {known skill : List (Entry Mark)} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) (new : List (Entry Mark)) :
    loadOf subject (known ++ skill) one weights new = loadOf subject (known ++ skill) other weights new :=
  congrArg highest (List.map_congr_left fun pair member => by rw [ways_same (first.ends pair member) (second.ends pair member)])

theorem load_same {known skill : List (Entry Mark)} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) :
    load subject known skill one weights = load subject known skill other weights := loadOf_same subject first second _

/-! And a skill that can be mastered within some number of steps can be mastered within more. -/

theorem EndsRight.more {all : List (Entry Mark)} {right : Page Mark → Bool} (more : Nat) : ∀ {count : Nat} {work : Work Mark},
    EndsRight all right count work → EndsRight all right (count + more) work
  | 0, work, ends => by
    cases more with
    | zero => exact ends
    | succ more => exact ⟨fun _ => ends.2, fun move member => by rw [ends.1] at member; cases member⟩
  | count + 1, work, ends => by
    rw [show count + 1 + more = (count + more) + 1 by omega]
    exact ⟨ends.1, fun move member => EndsRight.more more (ends.2 move member)⟩

theorem Masters.more {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights) (more : Nat) :
    Masters subject known skill (count + more) weights where
  fair := masters.fair
  ends pair member := (masters.ends pair member).more more
  used entry member := by
    obtain ⟨pair, there, uses⟩ := masters.used entry member
    exact ⟨pair, there, by unfold waysWith at uses ⊢; rwa [ways_more more (masters.ends pair there)]⟩

/-! The same for a whole distribution, when it is known for each question which marks can be written where. -/

/-- In each question, only these marks can be written. -/
def Known (all : List (Entry Mark)) (weights : Weights Question) (final : Question → Page Mark) : Prop :=
  ∀ pair ∈ weights, Closed (rules all) (subject.page pair.1) (final pair.1) ∧ ∀ mark ∈ subject.page pair.1, mark ∈ final pair.1

instance (all : List (Entry Mark)) (weights : Weights Question) (final : Question → Page Mark) : Decidable (Known subject all weights final) :=
  inferInstanceAs (Decidable (∀ pair ∈ weights, _ ∧ _))

/-- What can come up in this question. -/
def few (final : Question → Page Mark) (entries : List (Entry Mark)) (question : Question) : List (Entry Mark) :=
  entries.filter (·.canCome (subject.page question) (final question))

section Known

variable {subject} {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
  (marks : Known subject (known ++ skill) weights final)
include marks

theorem ways_few {pair : Question × Rat} (member : pair ∈ weights) : ways (known ++ skill) count (subject.start pair.1) =
    ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1) :=
  ways_within (marks pair member).1 _ _ (stays_start subject (marks pair member).2)

theorem waysWith_few {pair : Question × Rat} (member : pair ∈ weights) (entry : Entry Mark) :
    waysWith subject (known ++ skill) entry count pair.1 = waysWith subject (few subject final (known ++ skill) pair.1) entry count pair.1 := by
  unfold waysWith
  rw [← ways_few marks member]
  exact List.filter_congr fun way here => comes_within (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways here).1

theorem timeline_few {pair : Question × Rat} (member : pair ∈ weights) {way : List (Move Mark)} (can : Way (known ++ skill) (subject.start pair.1) way) :
    timeline (known ++ skill) [] (subject.start pair.1) way = timeline (few subject final (known ++ skill) pair.1) [] (subject.start pair.1) way :=
  timeline_within (marks pair member).1 (stays_start subject (marks pair member).2) can

theorem load_within : load subject known skill count weights = highest (weights.map fun pair =>
    highest ((ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1)).map fun way =>
      peak (few subject final (fresh known skill) pair.1) (timeline (few subject final (known ++ skill) pair.1) [] (subject.start pair.1) way.1))) := by
  refine congrArg highest (List.map_congr_left fun pair member => ?_)
  rw [← ways_few marks member]
  refine congrArg highest (List.map_congr_left fun way here => ?_)
  rw [peak_new (timeline_canCome (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways here).1), timeline_few marks member (mem_ways here).1]; rfl

theorem Masters.within (fair : ∀ pair ∈ weights, 0 < pair.2)
    (ends : ∀ pair ∈ weights, EndsRight (few subject final (known ++ skill) pair.1) (subject.right pair.1) count (subject.start pair.1))
    (used : ∀ entry ∈ skill, ∃ pair ∈ weights, waysWith subject (few subject final (known ++ skill) pair.1) entry count pair.1 ≠ []) :
    Masters subject known skill count weights :=
  ⟨fair, fun pair member => (ends_within (marks pair member).1 _ _ (stays_start subject (marks pair member).2)).mpr (ends pair member),
    fun entry member => have ⟨pair, there, here⟩ := used entry member; ⟨pair, there, by rw [waysWith_few marks there]; exact here⟩⟩

end Known

/-- What has to be checked for one question, with only what can come up. -/
structure Checked (known skill : List (Entry Mark)) (count : Nat) (final : Question → Page Mark) (question : Question) : Prop where
  closed : Closed (rules (known ++ skill)) (subject.page question) (final question)
  start : ∀ mark ∈ subject.page question, mark ∈ final question
  ends : EndsRight (few subject final (known ++ skill) question) (subject.right question) count (subject.start question)
  uses : ∀ entry ∈ few subject final skill question, waysWith subject (few subject final (known ++ skill) question) entry count question ≠ []

instance (known skill : List (Entry Mark)) (count : Nat) (final : Question → Page Mark) (question : Question) : Decidable (Checked subject known skill count final question) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨one, two, three, four⟩ => ⟨one, two, three, four⟩, fun ⟨one, two, three, four⟩ => ⟨one, two, three, four⟩⟩

theorem Known.of {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (each : ∀ pair ∈ weights, Checked subject known skill count final pair.1) : Known subject (known ++ skill) weights final :=
  fun pair member => ⟨(each pair member).closed, (each pair member).start⟩

theorem Masters.of {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark} (fair : ∀ pair ∈ weights, 0 < pair.2)
    (each : ∀ pair ∈ weights, Checked subject known skill count final pair.1)
    (covers : ∀ entry ∈ skill, ∃ pair ∈ weights, entry ∈ few subject final skill pair.1) : Masters subject known skill count weights :=
  .within (Known.of subject each) fair (fun pair member => (each pair member).ends) fun entry member =>
    have ⟨pair, there, here⟩ := covers entry member; ⟨pair, there, (each pair there).uses entry here⟩

/-! Limits for the learning cost. -/

/-- Something new costs at least one look at each part of its cue. -/
theorem charge_least {entry : Entry Mark} : ∀ {items : List (Moment Mark)}, items.any (entry ∈ ·.uses) = true → entry.parts ≤ charge entry items
  | [], used => by cases used
  | item :: later, used => by
    unfold charge newness
    split
    · omega
    · rename_i other
      rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at used
      have := charge_least (used.resolve_left other)
      omega

omit [DecidableEq Mark] in
theorem sum_cast {Item : Type} (items : List Item) (value : Item → Nat) : (((items.map value).sum : Nat) : Rat) = (items.map fun item => (value item : Rat)).sum := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]; push_cast; rfl

theorem fair_with {all : List (Entry Mark)} {entry : Entry Mark} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) :
    ∀ pair ∈ weights.filter fun pair => waysWith subject all entry count pair.1 ≠ [], 0 < pair.2 := fun pair member => fair pair (List.mem_filter.mp member).1

/-- However the distribution is chosen, a skill costs at least this much to learn. -/
theorem learning_least {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights) :
    ((((fresh known skill).map Entry.parts).sum : Nat) : Rat) ≤ learning subject known skill count weights := by
  rw [sum_cast]
  refine sum_le_sum _ _ _ fun entry member => ?_
  obtain ⟨pair, there, uses⟩ := masters.used entry (mem_fresh.mp member).1
  rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (entry.parts : Rat)]
  refine weighted_le_on (fair_with subject masters.fair) fun pair here => ?_
  rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp here).2) (entry.parts : Rat)]
  exact weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr
    (charge_least (any_of_comes (List.mem_append_right _ (mem_fresh.mp member).1) (by simp) (List.mem_filter.mp here).2))

/-- When no way of doing any question charges an entry more than this, that limits the cost of the skill. -/
theorem learning_most {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (known ++ skill) count (subject.start pair.1), ∀ entry ∈ fresh known skill,
      charge entry (timeline (known ++ skill) [] (subject.start pair.1) way.1) ≤ most) :
    learning subject known skill count weights ≤ (((fresh known skill).length * most : Nat) : Rat) := by
  have each : learning subject known skill count weights ≤ ((fresh known skill).map fun _ => (most : Rat)).sum := by
    refine sum_le_sum _ _ _ fun entry member_ => ?_
    obtain ⟨pair, there, uses⟩ := masters.used entry (mem_fresh.mp member_).1
    rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (most : Rat)]
    refine weighted_le_on (fair_with subject masters.fair) fun pair member => ?_
    rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp member).2) (most : Rat)]
    exact weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr
      (less pair (List.mem_filter.mp member).1 way (List.mem_filter.mp here).1 entry member_)
  refine Rat.le_trans each ?_
  rw [← sum_cast, List.map_const', List.sum_replicate_nat]; exact Rat.le_refl

theorem charge_none {entry : Entry Mark} : ∀ {items : List (Moment Mark)}, items.any (entry ∈ ·.uses) = false → charge entry items = 0
  | [], _ => rfl
  | item :: later, never => by
    rw [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at never
    rw [charge, newness, ite_eq_right never.1, never.2, charge_none never.2]; simp

theorem steps_of_way {all : List (Entry Mark)} : ∀ {way : List (Move Mark)} {work : Work Mark}, Way all work way → ∀ move ∈ way, .step move.step ∈ all
  | [], _, _, _, member => by cases member
  | first :: rest, work, can, move, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact mem_rules.mp (mem_moves (choices_sub can.1)).1
    · exact steps_of_way can.2 move member

/-- The same limit for one question, checked with only what can come up. -/
theorem charge_few {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) {pair : Question × Rat} (member : pair ∈ weights) {most : Nat}
    (less : ∀ way ∈ ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1), ∀ entry ∈ few subject final (fresh known skill) pair.1,
      charge entry
        (timeline (few subject final (known ++ skill) pair.1) [] (subject.start pair.1) way.1) ≤ most) :
    ∀ way ∈ ways (known ++ skill) count (subject.start pair.1), ∀ entry ∈ fresh known skill,
      charge entry (timeline (known ++ skill) [] (subject.start pair.1) way.1) ≤ most := by
  intro way here entry new
  have inside := stays_start subject (marks pair member).2
  by_cases can : entry.canCome (subject.page pair.1) (final pair.1) = true
  · rw [timeline_few marks member (mem_ways here).1]
    exact less way (ways_few marks member ▸ here) entry (List.mem_filter.mpr ⟨new, can⟩)
  · rw [charge_none]
    · exact Nat.zero_le _
    · refine List.any_eq_false.mpr fun item there same => can ?_
      exact timeline_canCome (marks pair member).1 inside (mem_ways here).1 item there entry (of_decide_eq_true same)

/-- When something new costs the same in every way of doing any question where it comes up, the skill costs the sum of these. Checked
with only what can come up. -/
theorem learning_is {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) (masters : Masters subject known skill count weights) (value : Entry Mark → Nat)
    (same : ∀ pair ∈ weights, ∀ entry ∈ few subject final (fresh known skill) pair.1,
      ∀ way ∈ waysWith subject (few subject final (known ++ skill) pair.1) entry count pair.1,
        charge entry
          (timeline (few subject final (known ++ skill) pair.1) [] (subject.start pair.1) way.1) = value entry) :
    learning subject known skill count weights = ((fresh known skill).map fun entry => (value entry : Rat)).sum := by
  refine congrArg List.sum (List.map_congr_left fun entry member => ?_)
  obtain ⟨used, there, uses⟩ := masters.used entry (mem_fresh.mp member).1
  rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (value entry : Rat)]
  refine weighted_congr fun pair there => ?_
  have ⟨here, some_⟩ := List.mem_filter.mp there
  rw [← weighted_const (waysWith_fair subject) (by simpa using some_) (value entry : Rat)]
  refine weighted_congr fun way way_ => congrArg Nat.cast ?_
  have ⟨can, up⟩ := List.mem_filter.mp way_
  rw [timeline_few marks here (mem_ways can).1]
  exact same pair here entry (List.mem_filter.mpr ⟨member, canCome_of_comes (marks pair here).1 (stays_start subject (marks pair here).2) (mem_ways can).1 up⟩) way
    (waysWith_few marks here entry ▸ way_)

/-- The work of using a skill, question by question, with only what can come up. -/
theorem use_is {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) (value : Question → Rat)
    (same : ∀ pair ∈ weights, weighted (ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1)) (fun way =>
      ((((timeline (few subject final (known ++ skill) pair.1) [] (subject.start pair.1) way).map (·.busy)).sum : Nat) : Rat)) = value pair.1) :
    use subject known skill count weights = weighted weights value := by
  refine weighted_congr fun pair member => ?_
  rw [← same pair member, ← ways_few marks member]
  exact weighted_congr fun way here => by rw [timeline_few marks member (mem_ways here).1]

/-- The load, checked question by question with only what can come up. -/
theorem load_most {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1),
      peak (few subject final (fresh known skill) pair.1)
        (timeline (few subject final (known ++ skill) pair.1) [] (subject.start pair.1) way.1) ≤ most) :
    load subject known skill count weights ≤ most := by
  rw [load_within marks]
  refine highest_le_of fun value member => ?_
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  refine highest_le_of fun value member => ?_
  obtain ⟨way, here, rfl⟩ := List.mem_map.mp member
  exact less pair there way here

/-- When every way of doing some question comes to at least this load, so does the skill. -/
theorem load_least {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {least : Nat} (pair : Question × Rat) (member : pair ∈ weights)
    (more : ∀ way ∈ ways (known ++ skill) count (subject.start pair.1), least ≤ peak (fresh known skill) (timeline (known ++ skill) [] (subject.start pair.1) way.1)) :
    least ≤ load subject known skill count weights := by
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ (ways_some (all := known ++ skill) (count := count) (work := subject.start pair.1))
  exact le_highest (List.mem_map.mpr ⟨pair, member, rfl⟩) (le_highest (List.mem_map.mpr ⟨way, here, rfl⟩) (more way here))

#print axioms choices_nil
#print axioms ends_of_over
#print axioms split
#print axioms total_new
#print axioms learning_least
#print axioms learning_most
#print axioms learning_is
#print axioms use_is
#print axioms load_most
#print axioms load_least
#print axioms learning_same
#print axioms load_same
#print axioms not_masters
#print axioms Masters.of
end Ink
