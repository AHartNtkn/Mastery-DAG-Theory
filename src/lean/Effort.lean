import Machine

/-! Draft: what it costs to learn a skill, how much the learner has to think about at once, and when mastering one skill helps with
learning another.

An author gives each skill a distribution: questions with weights, on which the skill is to be mastered. The questions say only what
a right answer is. They are not the tasks of a DAG.

A skill can contribute new rules, and it can limit rules that are already known: from now on, a rule isn't used where something else is
seen too. That is how an exception, or a quicker method, takes over.

While something is new, the learner looks at each part of its cue in turn, and keeps it in mind until it isn't needed any more in the
question. A mastered rule takes one moment, and a mastered limit takes none. The learning cost counts what this newness adds, and not how
often anything is practised. The work of using a mastered skill is counted separately. -/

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

/-- What the learner has to look at: for a rule, the marks and blanks of its cue and the marks that it needs in mind. For a limit, that
the rule comes to mind, and what else has to be seen. -/
def Entry.parts : Entry Mark → Nat
  | .step rule => rule.sees.length + rule.recalls.length
  | .limit this => 1 + this.sees.length

/-- There is something now that the learner would do if it weren't for this limit. -/
def Entry.stopsSome (all : List (Entry Mark)) (work : Work Mark) : Entry Mark → Bool
  | .step _ => false
  | .limit this => (moves (rules all) work).any (this.stops work ·)

/-- In the learner's head at every moment of a move: the act, the marks held in mind, and the options that the move rules out, which are
those that the learner can't choose after it. What a mastered limit stops is no option to begin with. What a new limit stops still comes to
mind, and has to be ruled out. -/
def busy (all new : List (Entry Mark)) (work : Work Mark) (move : Move Mark) : Nat :=
  1 + work.mind.length + ((options (rules all) work).filter fun act => act ≠ move.act ∧ (∀ other ∈ choices all (work.after move.act), other.act ≠ act) ∧
    (moves (rules all) work).any fun other => other.act = act && (limits all).all fun limit => .limit limit ∈ new || !limit.stops work other).length

/-- New limits that stop something now for the first time in the question. -/
def noticed (all new seen : List (Entry Mark)) (work : Work Mark) : List (Entry Mark) :=
  new.filter fun entry => entry ∉ seen && entry.stopsSome all work

/-- Something that comes up. -/
structure Moment (Mark : Type) where
  entry : Entry Mark
  /-- What is in the learner's head besides the cue. -/
  busy : Nat
  /-- The new limits noticed at the same time. Which of them is listed first makes no difference. -/
  together : List (Entry Mark) := []

/-- New limits, all noticed now. -/
def notice (now : List (Entry Mark)) (busy : Nat) : List (Moment Mark) := now.map (⟨·, busy, now⟩)

/-- What comes up on the way, in order. -/
def timeline (all new : List (Entry Mark)) : List (Entry Mark) → Work Mark → List (Move Mark) → List (Moment Mark)
  | seen, work, [] => notice (noticed all new seen work) (1 + work.mind.length)
  | seen, work, move :: later => notice (noticed all new seen work) (1 + work.mind.length) ++
      ⟨.step move.step, busy all new work move, []⟩ :: timeline all new (noticed all new seen work ++ seen) (work.after move.act) later

/-- What it costs that this is new, while all the `new` entries are new. Using it takes a moment for each part of the cue, with the parts
looked at so far in mind, along with what is there at every moment. Until its last use the learner keeps it in mind through every moment
of everything else. New limits that are noticed at the same time don't wait for each other. -/
def charge (new : List (Entry Mark)) (entry : Entry Mark) : List (Moment Mark) → Nat
  | [] => 0
  | item :: later => (if item.entry = entry then entry.parts * item.busy + entry.parts * (entry.parts + 1) / 2
      else if entry ∉ item.together ∧ later.any (·.entry = entry) then (if item.entry ∈ new then 1 + item.entry.parts else 1) else 0) + charge new entry later

/-- New things that are still to come up, or come up now, other than this one. -/
def pending (new : List (Entry Mark)) (entry : Entry Mark) (others : List (Entry Mark)) : Nat :=
  ((others.filter fun other => other ∈ new ∧ other ≠ entry).eraseDups).length

/-- The most that the learner has to think about at any moment. For something new, that is when all of its cue has been looked at. The
other new things that are still to come up count too. -/
def peak (new : List (Entry Mark)) : List (Moment Mark) → Nat
  | [] => 0
  | item :: later => max (item.busy + (if item.entry ∈ new then item.entry.parts else 0) + pending new item.entry (item.together ++ later.map (·.entry))) (peak new later)

/-! The ways of doing a question. -/

/-- A distribution: things with weights. -/
abbrev Weights (Question : Type) := List (Question × Rat)

/-- The average over a distribution. -/
def weighted (weights : Weights Question) (value : Question → Rat) : Rat := (weights.map fun pair => pair.2 * value pair.1).sum / (weights.map (·.2)).sum

/-- Every way of working on until there is nothing left to do, or until this many moves, and how likely it is. All the moves that the
learner can choose from are equally likely. -/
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

/-! Learning a skill, and what helps. -/

variable (subject : Subject Mark Question)

/-- The ways of doing a question on which this comes up. -/
def waysWith (all : List (Entry Mark)) (entry : Entry Mark) (count : Nat) (question : Question) : Weights (List (Move Mark)) :=
  (ways all count (subject.start question)).filter fun way => comes all entry (subject.start question) way.1

/-- The cost of learning one new entry: what its newness costs in a question where it comes up, on average over those questions. -/
def entryCost (all new : List (Entry Mark)) (count : Nat) (weights : Weights Question) (entry : Entry Mark) : Rat :=
  weighted (weights.filter fun pair => waysWith subject all entry count pair.1 ≠ []) fun question =>
    weighted (waysWith subject all entry count question) fun way => (charge new entry (timeline all new [] (subject.start question) way) : Rat)

def cost (all new : List (Entry Mark)) (count : Nat) (weights : Weights Question) (entries : List (Entry Mark)) : Rat :=
  (entries.map (entryCost subject all new count weights)).sum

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
  cost subject (known ++ skill) (fresh known skill) count weights (fresh known skill)

/-- The most that the learner has to think about at any moment while learning the skill. -/
def load (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Nat :=
  highest (weights.map fun pair => highest ((ways (known ++ skill) count (subject.start pair.1)).map fun way =>
    peak (fresh known skill) (timeline (known ++ skill) (fresh known skill) [] (subject.start pair.1) way.1)))

/-- The average work of a question once the skill is mastered. -/
def use (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Rat :=
  weighted weights fun question => weighted (ways (known ++ skill) count (subject.start question)) fun way =>
    ((((timeline (known ++ skill) [] [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)

/-- The skill is mastered on whole tasks, and everything that can come up in a task has come up in them. So the learner has put the parts
together. This doesn't say that every task gets a right answer, which a DAG has to show as well. -/
def Anchors (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) (task : Page Mark → Prop) : Prop :=
  Masters subject known skill count weights ∧ (∀ pair ∈ weights, task (subject.page pair.1)) ∧
    ∀ page, task page → ∀ way, Way (known ++ skill) ⟨page, []⟩ way → ∀ entry ∈ known ++ skill, comes (known ++ skill) entry ⟨page, []⟩ way = true →
      ∃ pair ∈ weights, waysWith subject (known ++ skill) entry count pair.1 ≠ []

/-! Three ways in which mastering A can help with B, all judged on B's own distribution. -/

/-- B can be mastered with A, and without A the learner can't always answer B's questions. It isn't enough that something in B never comes
up without A. A limit that only undoes A is like that, and undoing A isn't help. -/
def Needs (known first second : List (Entry Mark)) (weights : Weights Question) : Prop :=
  (∃ count, Masters subject (known ++ first) second count weights) ∧ ∀ count, ¬ Answers subject (known ++ second) count weights

/-- B costs less to learn with A. Everything new in B has to come up in the same questions with A as without it. Otherwise A could make B
look cheaper by answering B's harder questions, although nothing in B gets easier. A can still take over one of several uses in the same
question. -/
def Cheaper (known first second : List (Entry Mark)) (weights : Weights Question) : Prop :=
  ∃ count, Masters subject (known ++ first) second count weights ∧ Masters subject known second count weights ∧
    fresh (known ++ first) second = fresh known second ∧
    (∀ entry ∈ fresh known second, ∀ pair ∈ weights,
      waysWith subject (known ++ first ++ second) entry count pair.1 ≠ [] ↔ waysWith subject (known ++ second) entry count pair.1 ≠ []) ∧
    learning subject (known ++ first) second count weights < learning subject known second count weights

/-- B's questions can be answered without A, and with A they take less work. -/
def Quicker (known first second : List (Entry Mark)) (weights : Weights Question) : Prop :=
  ∃ count, Masters subject (known ++ first) second count weights ∧ Answers subject (known ++ second) count weights ∧
    use subject (known ++ first) second count weights < use subject known second count weights

/-- Mastering A helps with B. -/
def Helps (known first second : List (Entry Mark)) (weights : Weights Question) : Prop :=
  Needs subject known first second weights ∨ Cheaper subject known first second weights ∨ Quicker subject known first second weights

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

omit [DecidableEq Mark] in
theorem mem_noticed [DecidableEq Mark] {all new seen : List (Entry Mark)} {work : Work Mark} {entry : Entry Mark} :
    entry ∈ noticed all new seen work ↔ entry ∈ new ∧ entry ∉ seen ∧ entry.stopsSome all work = true := by
  simp [noticed, List.mem_filter]

theorem any_here {here : List (Entry Mark)} {entry : Entry Mark} {value : Nat} (member : entry ∈ here) : (notice here value).any (·.entry = entry) = true :=
  List.any_eq_true.mpr ⟨⟨entry, value, here⟩, List.mem_map.mpr ⟨entry, member, rfl⟩, by simp⟩

/-- A new entry that comes up on the way is on the timeline. -/
theorem any_of_comes {all new : List (Entry Mark)} {entry : Entry Mark} (new_ : entry ∈ new) : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark},
    entry ∉ seen → comes all entry work way = true → (timeline all new seen work way).any (·.entry = entry) = true
  | [], _, _, unseen, up => any_here (mem_noticed.mpr ⟨new_, unseen, up⟩)
  | move :: later, seen, work, unseen, up => by
    unfold timeline
    rw [List.any_append, List.any_cons]
    by_cases now : entry ∈ noticed all new seen work
    · simp [any_here now]
    · have still : entry.stopsSome all work = false := by
        cases here : entry.stopsSome all work with
        | false => rfl
        | true => exact absurd (mem_noticed.mpr ⟨new_, unseen, here⟩) now
      unfold comes at up
      rw [still, Bool.false_or, Bool.or_eq_true] at up
      rcases up with same | up
      · simp only [same, Bool.true_or, Bool.or_true]
      · rw [any_of_comes new_ (fun member => (List.mem_append.mp member).elim now unseen) up]; simp

/-- What is on the timeline comes up on the way. -/
theorem comes_of_mem {all new : List (Entry Mark)} : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark} {item : Moment Mark},
    item ∈ timeline all new seen work way → comes all item.entry work way = true
  | [], _, _, _, member => by
    obtain ⟨entry, there, rfl⟩ := List.mem_map.mp member
    exact (mem_noticed.mp there).2.2
  | move :: later, seen, work, item, member => by
    unfold comes
    rcases List.mem_append.mp member with member | member
    · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp member
      simp [(mem_noticed.mp there).2.2]
    · rcases List.mem_cons.mp member with rfl | member
      · simp
      · simp [comes_of_mem member]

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

/-! Learning something while more is new costs more. -/

/-- The first timeline has some of what is on the second, with no more in the learner's head. What is noticed together on the second
and is among the `less` is noticed together on the first. -/
inductive Under (less : List (Entry Mark)) : List (Moment Mark) → List (Moment Mark) → Prop where
  | nil : Under less [] []
  | both {entry few many here there rest later} (fewer : few ≤ many) (same : ∀ other ∈ less, other ∈ there → other ∈ here)
      (under : Under less rest later) : Under less (⟨entry, few, here⟩ :: rest) (⟨entry, many, there⟩ :: later)
  | skip {item rest later} (under : Under less rest later) : Under less rest (item :: later)

omit [DecidableEq Mark] in
theorem Under.append {less : List (Entry Mark)} {one other three four : List (Moment Mark)} (first : Under less one other) (second : Under less three four) :
    Under less (one ++ three) (other ++ four) := by
  induction first with
  | nil => exact second
  | both fewer same _ ih => exact .both fewer same ih
  | skip _ ih => exact .skip ih

omit [DecidableEq Mark] in
theorem Under.of_sublist {less here there : List (Entry Mark)} {value : Nat} (same : ∀ other ∈ less, other ∈ there → other ∈ here) {one other : List (Entry Mark)}
    (sub : one.Sublist other) : Under less (one.map (⟨·, value, here⟩)) (other.map (⟨·, value, there⟩)) := by
  induction sub with
  | slnil => exact .nil
  | cons _ _ ih => exact .skip ih
  | cons_cons _ _ ih => exact .both (Nat.le_refl _) same ih

omit [DecidableEq Mark] in
theorem Under.any {less : List (Entry Mark)} {one other : List (Moment Mark)} (under : Under less one other) (keep : Entry Mark → Bool)
    (some_ : one.any (fun item => keep item.entry) = true) : other.any (fun item => keep item.entry) = true := by
  induction under with
  | nil => exact some_
  | both _ _ _ ih =>
    rw [List.any_cons, Bool.or_eq_true] at some_ ⊢
    exact some_.imp id ih
  | skip _ ih => rw [List.any_cons, ih some_, Bool.or_true]

theorem charge_mono {less more : List (Entry Mark)} (sub : ∀ entry ∈ less, entry ∈ more) {entry : Entry Mark} (member : entry ∈ less) {one other : List (Moment Mark)}
    (under : Under less one other) : charge less entry one ≤ charge more entry other := by
  induction under with
  | nil => exact Nat.le_refl _
  | @both this few many here there rest later fewer same under ih =>
    unfold charge
    refine Nat.add_le_add ?_ ih
    dsimp only
    by_cases is_ : this = entry
    · simp only [is_, ite_true]; have := Nat.mul_le_mul_left entry.parts fewer; omega
    · simp only [is_, ite_false]
      by_cases last : entry ∉ here ∧ rest.any (·.entry = entry) = true
      · have yes : entry ∉ there ∧ later.any (·.entry = entry) = true := ⟨fun there_ => last.1 (same entry member there_), under.any (fun other => decide (other = entry)) last.2⟩
        rw [ite_eq_left last, ite_eq_left yes]
        have := sub this
        split <;> split <;> simp_all
      · rw [ite_eq_right last]; exact Nat.zero_le _
  | skip _ ih => rw [charge.eq_2 (new := more)]; exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem busy_mono {all less more : List (Entry Mark)} (sub : ∀ entry ∈ less, entry ∈ more) (work : Work Mark) (move : Move Mark) :
    busy all less work move ≤ busy all more work move := by
  unfold busy
  refine Nat.add_le_add_left ?_ _
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun act _ keep => ?_
  simp only [decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at keep ⊢
  obtain ⟨one, two, other, there, same, free⟩ := keep
  exact ⟨one, two, other, there, same, fun limit member => (free limit member).imp (fun new => sub _ new) id⟩

theorem timeline_mono {all less more : List (Entry Mark)} (sub : less.Sublist more) : ∀ (way : List (Move Mark)) (work : Work Mark) (seen others : List (Entry Mark)),
    (∀ entry ∈ less, entry ∈ seen ↔ entry ∈ others) → Under less (timeline all less seen work way) (timeline all more others work way) := by
  have now : ∀ (work : Work Mark) (seen others : List (Entry Mark)), (∀ entry ∈ less, entry ∈ seen ↔ entry ∈ others) →
      (noticed all less seen work).Sublist (noticed all more others work) := by
    intro work seen others same
    unfold noticed
    rw [List.filter_congr fun entry member => by rw [decide_eq_decide.mpr (not_congr (same entry member))]]
    exact sub.filter _
  have together : ∀ (work : Work Mark) (seen others : List (Entry Mark)), (∀ entry ∈ less, entry ∈ seen ↔ entry ∈ others) →
      ∀ other ∈ less, other ∈ noticed all more others work → other ∈ noticed all less seen work := by
    intro work seen others same other member there
    rw [mem_noticed] at there ⊢
    exact ⟨member, fun old => there.2.1 ((same other member).mp old), there.2.2⟩
  intro way
  induction way with
  | nil => intro work seen others same; exact .of_sublist (together work seen others same) (now work seen others same)
  | cons move later ih =>
    intro work seen others same
    refine (Under.of_sublist (together work seen others same) (now work seen others same)).append
      (.both (busy_mono (fun _ member => sub.subset member) work move) (fun _ _ member => member) (ih _ _ _ fun entry member => ?_))
    have := same entry member
    have more_ := sub.subset member
    simp only [List.mem_append, mem_noticed]
    grind

/-- Learning something while other things are new too costs at least as much as learning it with those mastered. -/
theorem cost_mono {all less more : List (Entry Mark)} (sub : less.Sublist more) {count : Nat} {weights : Weights Question}
    (fair : ∀ pair ∈ weights, 0 < pair.2) {entries : List (Entry Mark)} (among : ∀ entry ∈ entries, entry ∈ less) :
    cost subject all less count weights entries ≤ cost subject all more count weights entries :=
  sum_le_sum _ _ _ fun entry there => weighted_le_on (fun pair member => fair pair (List.mem_filter.mp member).1) fun _ _ =>
    weighted_le_on (waysWith_fair subject) fun way _ => Rat.natCast_le_natCast.mpr
      (charge_mono (fun _ member => sub.subset member) (among entry there) (timeline_mono sub way.1 _ [] [] fun _ _ => Iff.rfl))

/-- One skill costs at least as much as its two parts, each learned with the other mastered. -/
theorem split {all one other : List (Entry Mark)} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) :
    cost subject all one count weights one + cost subject all other count weights other ≤ cost subject all (one ++ other) count weights (one ++ other) := by
  have := cost_mono subject (all := all) (count := count) (List.sublist_append_left one other) fair fun _ member => member
  have := cost_mono subject (all := all) (count := count) (List.sublist_append_right one other) fair fun _ member => member
  have same : cost subject all (one ++ other) count weights (one ++ other) = cost subject all (one ++ other) count weights one + cost subject all (one ++ other) count weights other := by
    simp [cost, List.map_append, List.sum_append]
  rw [same]; grind

/-! Steps that can't come up make no difference. This makes the work of a question quicker to calculate, when it is known which marks
can be written where. Different ways of working may write different marks at the same place. -/

/-- The situation can hold here at some time, when the work starts with one page and only these marks can be written. -/
def Step.canFit (start final : Page Mark) (step : Step Mark) (place : Site) : Bool :=
  step.sees.all fun look => match look.2 with
    | some (.mark mark) => (shift place look.1, mark) ∈ final
    | some (.name _) => true
    | none => start.at (shift place look.1) = none

/-- Every mark that the step looks for can be on the page. This is quick to check, and most steps fail it. -/
def Step.canAppear (final : Page Mark) (step : Step Mark) : Bool :=
  step.sees.all fun look => match look.2 with
    | some (.mark mark) => final.any (·.2 = mark)
    | _ => true

theorem canAppear_of {start final : Page Mark} {step : Step Mark} {place : Site} (fits : step.canFit start final place = true) : step.canAppear final = true := by
  refine List.all_eq_true.mpr fun look member => ?_
  have := List.all_eq_true.mp fits look member
  split at this
  · rename_i mark here; simp only [here]; exact List.any_eq_true.mpr ⟨_, of_decide_eq_true this, by simp⟩
  · rename_i here; simp [here]
  · rename_i here; simp [here]

/-- The step can come up somewhere. -/
def Step.canCome (start final : Page Mark) (step : Step Mark) : Bool := step.canAppear final && (step.places final).any (step.canFit start final)

/-- Taken here, the step writes one of these marks. -/
def Step.agrees (final : Page Mark) (step : Step Mark) (place : Site) : Bool :=
  match step.does with
  | .write far (.mark mark) => (shift place far, mark) ∈ final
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
    ∀ {sees : List (Site × Option (Sign Mark))} {names last : Names Mark}, looks work.page place sees names = some last →
      sees.all (fun look => match look.2 with
        | some (.mark mark) => decide ((shift place look.1, mark) ∈ final)
        | some (.name _) => true
        | none => decide (start.at (shift place look.1) = none)) = true
  | [], _, _, _ => rfl
  | (far, sign) :: rest, names, last, found => by
    unfold looks at found
    rw [List.all_cons, Bool.and_eq_true]
    split at found
    · rename_i blank
      refine ⟨?_, looks_canFit inside found⟩
      cases here : start.at (shift place far) with
      | none => simp
      | some mark => rw [inside.1 _ _ here] at blank; cases blank
    · rename_i sign mark here
      obtain ⟨names', read, found⟩ := Option.bind_eq_some_iff.mp found
      refine ⟨?_, looks_canFit inside found⟩
      cases sign with
      | name _ => rfl
      | mark this =>
        simp only [Sign.read] at read
        split at read
        · rename_i same; subst same; simpa using inside.2 _ _ here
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
  · rename_i look here
    rw [here] at there
    obtain ⟨mark, member, same⟩ := List.mem_map.mp there
    have some_ := at_isSome.mpr ⟨mark, member, rfl⟩
    obtain ⟨seen, here⟩ := Option.isSome_iff_exists.mp some_
    exact List.mem_map.mpr ⟨_, inside.2 _ _ here, same⟩
  · rename_i here
    rw [here] at there
    exact there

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
  · rename_i far mark does
    simp only [Step.here, List.mem_filterMap, does, Doing.here, Sign.value, Option.bind_some] at offers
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

variable {all new : List (Entry Mark)} {start final : Page Mark}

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
    noticed all new seen work = noticed (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) seen work := by
  unfold noticed
  rw [List.filter_filter]
  refine List.filter_congr fun entry _ => ?_
  rw [stopsSome_few inside]
  cases here : entry.stopsSome all work with
  | false => simp
  | true => simp [canCome_of_stopsSome inside here]

theorem busy_within {work : Work Mark} {move : Move Mark} (inside : Stays start final work) (can : move ∈ choices all work) :
    busy all new work move = busy (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) work move := by
  unfold busy
  rw [options_few inside, choices_within (stays_after closed inside (choices_options can)), moves_few inside]
  refine congrArg (fun items : List (Act Mark) => 1 + work.mind.length + items.length) (List.filter_congr fun act _ => decide_eq_decide.mpr ?_)
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, mem_limits, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine exists_congr fun other => and_congr_right fun member => and_congr_right fun _ => ⟨fun free limit there => ?_, fun free limit there => ?_⟩
  · exact (free limit there.1).imp (fun new => ⟨new, there.2⟩) id
  · cases stops : limit.stops work other with
    | false => exact .inr rfl
    | true => exact .inl ((free limit ⟨there, canCome_of_stops inside member stops⟩).resolve_right (by simp [stops])).1

theorem timeline_within : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    timeline all new seen work way = timeline (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) seen work way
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

omit closed in
theorem charge_new (entry : Entry Mark) : ∀ {items : List (Moment Mark)}, (∀ item ∈ items, item.entry.canCome start final = true) →
    charge new entry items = charge (new.filter (·.canCome start final)) entry items
  | [], _ => rfl
  | item :: later, can => by
    rw [charge, charge, charge_new entry fun other member => can other (List.mem_cons_of_mem _ member)]
    simp [List.mem_filter, can item List.mem_cons_self]

omit closed in
theorem peak_new : ∀ {items : List (Moment Mark)}, (∀ item ∈ items, item.entry.canCome start final = true ∧ ∀ other ∈ item.together, other.canCome start final = true) →
    peak new items = peak (new.filter (·.canCome start final)) items
  | [], _ => rfl
  | item :: later, can => by
    have rest := fun other member => can other (List.mem_cons_of_mem item member)
    have here := can item List.mem_cons_self
    have same : pending new item.entry (item.together ++ later.map (·.entry)) = pending (new.filter (·.canCome start final)) item.entry (item.together ++ later.map (·.entry)) := by
      unfold pending
      refine congrArg (fun items : List (Entry Mark) => items.eraseDups.length) (List.filter_congr fun other member => ?_)
      have : other.canCome start final = true := by
        rcases List.mem_append.mp member with member | member
        · exact here.2 other member
        · obtain ⟨one, there, rfl⟩ := List.mem_map.mp member
          exact (rest one there).1
      simp [List.mem_filter, this]
    rw [peak, peak, peak_new rest, same]
    simp [List.mem_filter, here.1]

theorem timeline_canCome {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark} (inside : Stays start final work) (can : Way all work way) :
    ∀ item ∈ timeline all new seen work way, item.entry.canCome start final = true := fun _ member =>
  canCome_of_comes closed inside can (comes_of_mem member)

omit closed in
/-- What is noticed together is on the timeline. -/
theorem mem_together : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark}, ∀ item ∈ timeline all new seen work way,
    ∀ other ∈ item.together, ∃ one ∈ timeline all new seen work way, one.entry = other
  | [], _, _, item, member, other, there => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact ⟨_, List.mem_map.mpr ⟨other, there, rfl⟩, rfl⟩
  | move :: way, seen, work, item, member, other, there => by
    rcases List.mem_append.mp member with member | member
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨other, there, rfl⟩), rfl⟩
    · rcases List.mem_cons.mp member with rfl | member
      · cases there
      · obtain ⟨one, here, same⟩ := mem_together item member other there
        exact ⟨one, List.mem_append_right _ (List.mem_cons_of_mem _ here), same⟩

theorem timeline_all {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark} (inside : Stays start final work) (can : Way all work way) :
    ∀ item ∈ timeline all new seen work way, item.entry.canCome start final = true ∧ ∀ other ∈ item.together, other.canCome start final = true := fun item member =>
  ⟨timeline_canCome closed inside can item member, fun other there => by
    obtain ⟨one, here, rfl⟩ := mem_together (all := all) item member other there
    exact timeline_canCome closed inside can one here⟩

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
theorem learning_same {known skill : List (Entry Mark)} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) :
    learning subject known skill one weights = learning subject known skill other weights := by
  have same : ∀ pair ∈ weights, ∀ entry, waysWith subject (known ++ skill) entry one pair.1 = waysWith subject (known ++ skill) entry other pair.1 := fun pair member _ =>
    congrArg (List.filter _) (ways_same (first.ends pair member) (second.ends pair member))
  refine congrArg List.sum (List.map_congr_left fun entry _ => ?_)
  unfold entryCost
  rw [List.filter_congr fun pair member => by rw [same pair member entry]]
  exact weighted_congr fun pair member => by rw [same pair (List.mem_filter.mp member).1 entry]

theorem load_same {known skill : List (Entry Mark)} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) :
    load subject known skill one weights = load subject known skill other weights :=
  congrArg highest (List.map_congr_left fun pair member => by rw [ways_same (first.ends pair member) (second.ends pair member)])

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

theorem timeline_few {new : List (Entry Mark)} {pair : Question × Rat} (member : pair ∈ weights) {way : List (Move Mark)} (can : Way (known ++ skill) (subject.start pair.1) way) :
    timeline (known ++ skill) new [] (subject.start pair.1) way = timeline (few subject final (known ++ skill) pair.1) (few subject final new pair.1) [] (subject.start pair.1) way :=
  timeline_within (marks pair member).1 (stays_start subject (marks pair member).2) can

theorem charge_few_eq (entry : Entry Mark) {new : List (Entry Mark)} {pair : Question × Rat} (member : pair ∈ weights) {way : List (Move Mark)} (can : Way (known ++ skill) (subject.start pair.1) way) :
    charge new entry (timeline (known ++ skill) new [] (subject.start pair.1) way) = charge (few subject final new pair.1) entry
      (timeline (few subject final (known ++ skill) pair.1) (few subject final new pair.1) [] (subject.start pair.1) way) := by
  rw [charge_new entry (timeline_canCome (marks pair member).1 (stays_start subject (marks pair member).2) can), timeline_few marks member can]; rfl

theorem load_within : load subject known skill count weights = highest (weights.map fun pair =>
    highest ((ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1)).map fun way =>
      peak (few subject final (fresh known skill) pair.1) (timeline (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) [] (subject.start pair.1) way.1))) := by
  refine congrArg highest (List.map_congr_left fun pair member => ?_)
  rw [← ways_few marks member]
  refine congrArg highest (List.map_congr_left fun way here => ?_)
  rw [peak_new (timeline_all (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways here).1), timeline_few marks member (mem_ways here).1]; rfl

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

/-- What something new costs at the very least: coming up once, with nothing else to keep in mind. -/
def Entry.least (entry : Entry Mark) : Nat := entry.parts + entry.parts * (entry.parts + 1) / 2

theorem one_le_timeline {all new : List (Entry Mark)} : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark} {item : Moment Mark},
    item ∈ timeline all new seen work way → 1 ≤ item.busy
  | [], _, _, _, member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; dsimp only; omega
  | move :: later, _, _, _, member => by
    rcases List.mem_append.mp member with member | member
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; dsimp only; omega
    · rcases List.mem_cons.mp member with rfl | member
      · unfold busy; dsimp only; omega
      · exact one_le_timeline member

theorem charge_least {new : List (Entry Mark)} {entry : Entry Mark} : ∀ {items : List (Moment Mark)}, (∀ item ∈ items, 1 ≤ item.busy) → items.any (·.entry = entry) = true →
    entry.least ≤ charge new entry items
  | [], _, used => by cases used
  | item :: later, some_, used => by
    unfold charge
    split
    · have : entry.parts * 1 ≤ entry.parts * item.busy := Nat.mul_le_mul_left _ (some_ item List.mem_cons_self)
      unfold Entry.least; omega
    · rename_i other
      rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at used
      have := charge_least (new := new) (fun item member => some_ item (List.mem_cons_of_mem _ member)) (used.resolve_left other)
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
    ((((fresh known skill).map Entry.least).sum : Nat) : Rat) ≤ learning subject known skill count weights := by
  rw [sum_cast]
  refine sum_le_sum _ _ _ fun entry member => ?_
  obtain ⟨pair, there, uses⟩ := masters.used entry (mem_fresh.mp member).1
  rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (entry.least : Rat)]
  refine weighted_le_on (fair_with subject masters.fair) fun pair here => ?_
  rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp here).2) (entry.least : Rat)]
  exact weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr
    (charge_least (fun _ => one_le_timeline) (any_of_comes member (by simp) (List.mem_filter.mp here).2))

/-- When no way of doing any question charges an entry more than this, that limits the cost of the skill. -/
theorem learning_most {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (known ++ skill) count (subject.start pair.1), ∀ entry ∈ fresh known skill,
      charge (fresh known skill) entry (timeline (known ++ skill) (fresh known skill) [] (subject.start pair.1) way.1) ≤ most) :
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

theorem charge_none {new : List (Entry Mark)} {entry : Entry Mark} : ∀ {items : List (Moment Mark)}, items.any (·.entry = entry) = false →
    charge new entry items = 0
  | [], _ => rfl
  | item :: later, never => by
    rw [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at never
    unfold charge
    rw [ite_eq_right never.1, never.2, charge_none never.2]; simp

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
      charge (few subject final (fresh known skill) pair.1) entry
        (timeline (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) [] (subject.start pair.1) way.1) ≤ most) :
    ∀ way ∈ ways (known ++ skill) count (subject.start pair.1), ∀ entry ∈ fresh known skill,
      charge (fresh known skill) entry (timeline (known ++ skill) (fresh known skill) [] (subject.start pair.1) way.1) ≤ most := by
  intro way here entry new
  have inside := stays_start subject (marks pair member).2
  by_cases can : entry.canCome (subject.page pair.1) (final pair.1) = true
  · rw [charge_few_eq marks entry member (mem_ways here).1]
    exact less way (ways_few marks member ▸ here) entry (List.mem_filter.mpr ⟨new, can⟩)
  · rw [charge_none]
    · exact Nat.zero_le _
    · refine List.any_eq_false.mpr fun item there same => can ?_
      rw [← of_decide_eq_true same]
      exact timeline_canCome (marks pair member).1 inside (mem_ways here).1 item there

/-- When something new costs the same in every way of doing any question where it comes up, the skill costs the sum of these. Checked
with only what can come up. -/
theorem learning_is {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) (masters : Masters subject known skill count weights) (value : Entry Mark → Nat)
    (same : ∀ pair ∈ weights, ∀ entry ∈ few subject final (fresh known skill) pair.1,
      ∀ way ∈ waysWith subject (few subject final (known ++ skill) pair.1) entry count pair.1,
        charge (few subject final (fresh known skill) pair.1) entry
          (timeline (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) [] (subject.start pair.1) way.1) = value entry) :
    learning subject known skill count weights = ((fresh known skill).map fun entry => (value entry : Rat)).sum := by
  refine congrArg List.sum (List.map_congr_left fun entry member => ?_)
  obtain ⟨used, there, uses⟩ := masters.used entry (mem_fresh.mp member).1
  rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (value entry : Rat)]
  refine weighted_congr fun pair there => ?_
  have ⟨here, some_⟩ := List.mem_filter.mp there
  rw [← weighted_const (waysWith_fair subject) (by simpa using some_) (value entry : Rat)]
  refine weighted_congr fun way way_ => congrArg Nat.cast ?_
  have ⟨can, up⟩ := List.mem_filter.mp way_
  rw [charge_few_eq marks entry here (mem_ways can).1]
  exact same pair here entry (List.mem_filter.mpr ⟨member, canCome_of_comes (marks pair here).1 (stays_start subject (marks pair here).2) (mem_ways can).1 up⟩) way
    (waysWith_few marks here entry ▸ way_)

/-- The work of using a skill, question by question, with only what can come up. -/
theorem use_is {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) (value : Question → Rat)
    (same : ∀ pair ∈ weights, weighted (ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1)) (fun way =>
      ((((timeline (few subject final (known ++ skill) pair.1) [] [] (subject.start pair.1) way).map (·.busy)).sum : Nat) : Rat)) = value pair.1) :
    use subject known skill count weights = weighted weights value := by
  refine weighted_congr fun pair member => ?_
  rw [← same pair member, ← ways_few marks member]
  exact weighted_congr fun way here => by rw [timeline_few marks member (mem_ways here).1]; rfl

theorem highest_le_of {most : Nat} : ∀ {values : List Nat}, (∀ value ∈ values, value ≤ most) → highest values ≤ most
  | [], _ => Nat.zero_le _
  | value :: _, less => Nat.max_le.mpr ⟨less value List.mem_cons_self, highest_le_of fun other member => less other (List.mem_cons_of_mem _ member)⟩

theorem le_highest {least : Nat} : ∀ {values : List Nat} {value : Nat}, value ∈ values → least ≤ value → least ≤ highest values
  | first :: rest, value, member, more => by
    unfold highest
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have := le_highest member more; omega

/-- The load, checked question by question with only what can come up. -/
theorem load_most {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (few subject final (known ++ skill) pair.1) count (subject.start pair.1),
      peak (few subject final (fresh known skill) pair.1)
        (timeline (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) [] (subject.start pair.1) way.1) ≤ most) :
    load subject known skill count weights ≤ most := by
  rw [load_within marks]
  refine highest_le_of fun value member => ?_
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  refine highest_le_of fun value member => ?_
  obtain ⟨way, here, rfl⟩ := List.mem_map.mp member
  exact less pair there way here

/-- When every way of doing some question comes to at least this load, so does the skill. -/
theorem load_least {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {least : Nat} (pair : Question × Rat) (member : pair ∈ weights)
    (more : ∀ way ∈ ways (known ++ skill) count (subject.start pair.1), least ≤ peak (fresh known skill) (timeline (known ++ skill) (fresh known skill) [] (subject.start pair.1) way.1)) :
    least ≤ load subject known skill count weights := by
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ (ways_some (all := known ++ skill) (count := count) (work := subject.start pair.1))
  exact le_highest (List.mem_map.mpr ⟨pair, member, rfl⟩) (le_highest (List.mem_map.mpr ⟨way, here, rfl⟩) (more way here))

#print axioms choices_nil
#print axioms ends_of_over
#print axioms split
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
