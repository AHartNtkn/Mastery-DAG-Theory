import Machine

/-! Draft: what it costs to learn a skill, how much the learner has to think about at once, and when mastering one skill helps with
learning another.

An author gives each skill a distribution: questions with weights, on which the skill is to be mastered. The questions say only what
a right answer is. They are not the tasks of a DAG.

While a rule is new, the learner looks at each part of its cue in turn, and keeps the rule in mind until it isn't needed any more in the
question. A mastered rule takes one moment. The learning cost counts what this newness adds, and not how often anything is
practised. The work of using a mastered skill is counted separately. -/

set_option autoImplicit false

namespace Ink

variable {Mark Question : Type} [DecidableEq Mark]

/-- The questions of a subject, as they look on the page, and the finished pages that answer them. -/
structure Subject (Mark Question : Type) where
  page : Question → Page Mark
  right : Question → Page Mark → Bool

def Subject.start (subject : Subject Mark Question) (question : Question) : Work Mark := ⟨subject.page question, []⟩

/-- Something that the learner does: the step taken, where, and what comes of it. -/
structure Move (Mark : Type) where
  step : Step Mark
  place : Site
  act : Act Mark

/-- All that the learner can do now. -/
def moves (all : List (Step Mark)) (work : Work Mark) : List (Move Mark) :=
  all.flatMap fun step => (step.places work.page).flatMap fun place => (step.here work place).map (⟨step, place, ·⟩)

/-! A rule and its exceptions. -/

/-- What the page must have for this move, and where. The place that it fills is always blank. -/
def Move.wants (move : Move Mark) : List (Site × Option (Sign Mark)) :=
  (match move.act.done with | .written site _ => [(site, none)] | .held _ => []) ++ move.step.sees.map fun look => (shift move.place look.1, look.2)

/-- A place that has what the second one looks for also has what the first one looks for: any mark, that very mark, or a blank. -/
def allows : Option (Sign Mark) → Option (Sign Mark) → Bool
  | some (.name _), some _ => true
  | one, other => one = other

/-- Wherever the exception fits, the rule fits too. This goes by the cues as they are placed on this page. If the rule looks for the same
mark in two places, so must the exception. A rule that recalls whichever mark is in mind has no exceptions here. -/
def Move.fitsWherever (rule exception : Move Mark) : Bool :=
  rule.wants.all (fun look => exception.wants.any (·.1 = look.1) && exception.wants.all fun other => other.1 ≠ look.1 || allows look.2 other.2) &&
    (rule.wants.all fun look => rule.wants.all fun again => match look.2, again.2 with
      | some (.name one), some (.name other) => one ≠ other ||
          exception.wants.all fun first => exception.wants.all fun second => first.1 ≠ look.1 || second.1 ≠ again.1 || first.2 = second.2
      | _, _ => true) &&
    rule.step.recalls.all (fun held => exception.step.recalls.any (·.1 = held.1) && match held.1 with | .mark _ => true | .name _ => false)

/-- This move fills the same place as the other one and is for fewer situations. -/
def Move.closer (one other : Move Mark) : Bool :=
  match one.act.done, other.act.done with
  | .written site _, .written place _ => site = place && other.fitsWherever one && !one.fitsWherever other
  | _, _ => false

/-- The two moves write different marks, and this one is for fewer situations. So it wins, as an exception does over its rule. -/
def Move.beats (one other : Move Mark) : Bool := one.closer other && one.act.done ≠ other.act.done

/-- The moves that the learner chooses from: all but the ones that another move beats. -/
def choices (all : List (Step Mark)) (work : Work Mark) : List (Move Mark) :=
  (moves all work).filter fun move => !(moves all work).any (·.beats move)

/-! What a new rule costs in a question. -/

/-- What a step goes by: the marks and blanks that it looks for, and the marks that it needs in mind. -/
def Step.parts (step : Step Mark) : Nat := step.sees.length + step.recalls.length

/-- Moments that a move takes: one to act and, while the step is new, one for each part of its cue. -/
def Move.moments (new : List (Step Mark)) (move : Move Mark) : Nat := if move.step ∈ new then 1 + move.step.parts else 1

/-- In the learner's head at every moment of a move: the act, the options that it rules out, and the marks held in mind. -/
def busy (all : List (Step Mark)) (work : Work Mark) (move : Move Mark) : Nat := 1 + ruledOut all work move.act + work.mind.length

/-- What it costs that this step is new, in one way of doing a question while all the `new` steps are new. Until its last use the learner
keeps it in mind through every moment of the other moves. Using it takes a moment for each part of the cue, with the parts looked at so far
in mind, along with what is there at every moment. -/
def charge (all new : List (Step Mark)) (step : Step Mark) : Work Mark → List (Move Mark) → Nat
  | _, [] => 0
  | work, move :: later =>
    (if move.step = step then step.parts * busy all work move + step.sees.length * (step.sees.length + 1) / 2
      else if later.any (·.step = step) then move.moments new else 0) + charge all new step (work.after move.act) later

/-- New steps that the learner still has to use, other than this one. -/
def pending (new : List (Step Mark)) (step : Step Mark) (later : List (Move Mark)) : Nat :=
  (((later.map (·.step)).filter fun other => other ∈ new ∧ other ≠ step).eraseDups).length

/-- The most that the learner has to think about at any moment. For a new step, that is when all of its cue has been looked at. The other
new steps that are still to be used count too. -/
def peak (all new : List (Step Mark)) : Work Mark → List (Move Mark) → Nat
  | _, [] => 0
  | work, move :: later => max (busy all work move + (if move.step ∈ new then move.step.sees.length else 0) + pending new move.step later)
      (peak all new (work.after move.act) later)

/-- The work of doing a question with everything mastered. -/
def using_ (all : List (Step Mark)) : Work Mark → List (Move Mark) → Nat
  | _, [] => 0
  | work, move :: later => busy all work move + using_ all (work.after move.act) later

/-- A distribution: things with weights. -/
abbrev Weights (Question : Type) := List (Question × Rat)

/-- The average over a distribution. -/
def weighted (weights : Weights Question) (value : Question → Rat) : Rat := (weights.map fun pair => pair.2 * value pair.1).sum / (weights.map (·.2)).sum

/-- Which steps the learner would rather take, best first. The habit is the same in every question, so it can't make use of luck. It isn't
part of a skill or a DAG. What a DAG takes to learn is what it takes by the best habits. A learner may have others, and still gets every
answer right. -/
abbrev Habit (Mark : Type) := List (Step Mark)

/-- The moves with the step that the learner likes best of those that can be taken now. Steps that aren't in the habit come last, and
there is no preference among them. -/
def preferred : Habit Mark → List (Move Mark) → List (Move Mark)
  | [], now => now
  | step :: rest, now => match now.filter (·.step = step) with
    | [] => preferred rest now
    | best => best

/-- Every way of working on by this habit until there is nothing left to do, or until this many moves, and how likely it is. The
moves that the habit doesn't decide between, such as the same step in two places, are equally likely. -/
def ways (all : List (Step Mark)) (habit : Habit Mark) : Nat → Work Mark → Weights (List (Move Mark))
  | 0, _ => [([], 1)]
  | count + 1, work => match preferred habit (choices all work) with
    | [] => [([], 1)]
    | now => now.flatMap fun move => (ways all habit count (work.after move.act)).map fun way => (move :: way.1, way.2 / now.length)

def highest : List Nat → Nat
  | [] => 0
  | value :: values => max value (highest values)

/-- Whatever the learner chooses, the work is over within this many steps and leaves a right answer. -/
def EndsRight (all : List (Step Mark)) (right : Page Mark → Bool) : Nat → Work Mark → Prop
  | 0, work => choices all work = [] ∧ right work.page
  | count + 1, work => (choices all work = [] → right work.page) ∧ ∀ move ∈ choices all work, EndsRight all right count (work.after move.act)

instance (all : List (Step Mark)) (right : Page Mark → Bool) : ∀ count work, Decidable (EndsRight all right count work)
  | 0, _ => inferInstanceAs (Decidable (_ ∧ _))
  | count + 1, work =>
    have := fun act => instDecidableEndsRight all right count (work.after act)
    inferInstanceAs (Decidable (_ ∧ ∀ move ∈ choices all work, EndsRight all right count (work.after move.act)))

/-- The learner can work in this way. -/
def Way (all : List (Step Mark)) : Work Mark → List (Move Mark) → Prop
  | _, [] => True
  | work, move :: later => move ∈ choices all work ∧ Way all (work.after move.act) later

/-! Learning a skill, and what helps. -/

variable (subject : Subject Mark Question)

/-- The ways of doing a question that use this step. -/
def waysWith (all : List (Step Mark)) (habit : Habit Mark) (step : Step Mark) (count : Nat) (question : Question) : Weights (List (Move Mark)) :=
  (ways all habit count (subject.start question)).filter fun way => way.1.any (·.step = step)

/-- The cost of learning one new step: what its newness costs in a question that uses it, on average over those questions. -/
def stepCost (all new : List (Step Mark)) (habit : Habit Mark) (count : Nat) (weights : Weights Question) (step : Step Mark) : Rat :=
  weighted (weights.filter fun pair => waysWith subject all habit step count pair.1 ≠ []) fun question =>
    weighted (waysWith subject all habit step count question) fun way => (charge all new step (subject.start question) way : Rat)

def cost (all new : List (Step Mark)) (habit : Habit Mark) (count : Nat) (weights : Weights Question) (steps : List (Step Mark)) : Rat :=
  (steps.map (stepCost subject all new habit count weights)).sum

/-- Rules that the learner already knows are not learned again, and listing a rule twice makes no difference. -/
def fresh (known skill : List (Step Mark)) : List (Step Mark) := (skill.filter (· ∉ known)).eraseDups

omit [DecidableEq Mark] in
theorem mem_fresh [DecidableEq Mark] {known skill : List (Step Mark)} {step : Step Mark} : step ∈ fresh known skill ↔ step ∈ skill ∧ step ∉ known := by
  simp [fresh]

/-- The skill can be mastered on its distribution. The learner always answers every question in it, within this many steps, and every
rule of the skill can come up in some question, whether it is new or not. -/
structure Masters (known skill : List (Step Mark)) (count : Nat) (weights : Weights Question) : Prop where
  fair : ∀ pair ∈ weights, 0 < pair.2
  ends : ∀ pair ∈ weights, EndsRight (known ++ skill) (subject.right pair.1) count (subject.start pair.1)
  used : ∀ step ∈ skill, ∃ pair ∈ weights, waysWith subject (known ++ skill) [] step count pair.1 ≠ []

/-- By this habit, every new rule comes up in some question. So the learner can't leave out what is hard to learn. -/
def Practises (known skill : List (Step Mark)) (habit : Habit Mark) (count : Nat) (weights : Weights Question) : Prop :=
  ∀ step ∈ fresh known skill, ∃ pair ∈ weights, waysWith subject (known ++ skill) habit step count pair.1 ≠ []

/-- What it costs to learn the skill by this habit, with these rules known. This and the load mean something only when the skill can be
mastered on these questions within this many steps, and the habit practises it. -/
def learning (known skill : List (Step Mark)) (habit : Habit Mark) (count : Nat) (weights : Weights Question) : Rat :=
  cost subject (known ++ skill) (fresh known skill) habit count weights (fresh known skill)

/-- The most that the learner has to think about at any moment while learning the skill by this habit. -/
def load (known skill : List (Step Mark)) (habit : Habit Mark) (count : Nat) (weights : Weights Question) : Nat :=
  highest (weights.map fun pair => highest ((ways (known ++ skill) habit count (subject.start pair.1)).map fun way =>
    peak (known ++ skill) (fresh known skill) (subject.start pair.1) way.1))

/-- The average work of a question by this habit, once the skill is mastered. -/
def use (known skill : List (Step Mark)) (habit : Habit Mark) (count : Nat) (weights : Weights Question) : Rat :=
  weighted weights fun question => weighted (ways (known ++ skill) habit count (subject.start question)) fun way =>
    (using_ (known ++ skill) (subject.start question) way : Rat)

/-- The skill is mastered on whole tasks, and every step that can come up in a task has come up in them. So the learner has put the
parts together. This doesn't say that every task gets a right answer, which a DAG has to show as well. -/
def Anchors (known skill : List (Step Mark)) (count : Nat) (weights : Weights Question) (task : Page Mark → Prop) : Prop :=
  Masters subject known skill count weights ∧ (∀ pair ∈ weights, task (subject.page pair.1)) ∧
    ∀ page, task page → ∀ way, Way (known ++ skill) ⟨page, []⟩ way → ∀ move ∈ way,
      ∃ pair ∈ weights, waysWith subject (known ++ skill) [] move.step count pair.1 ≠ []

/-! Three ways in which mastering A can help with B, all judged on B's own distribution. -/

/-- B can be mastered with A, and not without it. -/
def Needs (known first second : List (Step Mark)) (weights : Weights Question) : Prop :=
  (∃ count, Masters subject (known ++ first) second count weights) ∧ ∀ count, ¬ Masters subject known second count weights

/-- With A, there is a habit by which B costs less to learn than by any habit without A. It may leave A out in some questions. -/
def Cheaper (known first second : List (Step Mark)) (weights : Weights Question) : Prop :=
  ∃ count, Masters subject (known ++ first) second count weights ∧ Masters subject known second count weights ∧
    ∃ habit, Practises subject (known ++ first) second habit count weights ∧ ∀ other, Practises subject known second other count weights →
      learning subject (known ++ first) second habit count weights < learning subject known second other count weights

/-- With A, there is a habit by which B takes less work to use than by any habit without A. -/
def Quicker (known first second : List (Step Mark)) (weights : Weights Question) : Prop :=
  ∃ count, Masters subject (known ++ first) second count weights ∧ Masters subject known second count weights ∧
    ∃ habit, ∀ other, use subject (known ++ first) second habit count weights < use subject known second other count weights

/-- Mastering A helps with B. -/
def Helps (known first second : List (Step Mark)) (weights : Weights Question) : Prop :=
  Needs subject known first second weights ∨ Cheaper subject known first second weights ∨ Quicker subject known first second weights

/-! What the learner may do, move by move. -/

theorem mem_moves {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ moves all work) :
    move.step ∈ all ∧ move.act ∈ move.step.acts work := by
  simp only [moves, List.mem_flatMap, List.mem_map] at member
  obtain ⟨step, there, place, at_, act, can, rfl⟩ := member
  exact ⟨there, List.mem_flatMap.mpr ⟨place, at_, can⟩⟩

theorem preferred_sub {move : Move Mark} : ∀ {habit : Habit Mark} {now : List (Move Mark)}, move ∈ preferred habit now → move ∈ now
  | [], _, member => member
  | step :: rest, now, member => by
    unfold preferred at member
    split at member
    · exact preferred_sub member
    · exact (List.mem_filter.mp member).1

theorem preferred_nil : ∀ {habit : Habit Mark} {now : List (Move Mark)}, preferred habit now = [] ↔ now = []
  | [], _ => Iff.rfl
  | step :: rest, now => by
    unfold preferred
    split
    · exact preferred_nil
    · rename_i some_
      exact ⟨fun none_ => absurd none_ some_, fun none_ => by simp [none_]⟩

theorem mem_ways {all : List (Step Mark)} {habit : Habit Mark} : ∀ {count : Nat} {work : Work Mark} {way : List (Move Mark) × Rat},
    way ∈ ways all habit count work → Way all work way.1 ∧ 0 < way.2
  | 0, _, _, member => by simp only [ways, List.mem_singleton] at member; subst member; exact ⟨trivial, (by decide : (0 : Rat) < 1)⟩
  | count + 1, work, way, member => by
    unfold ways at member
    split at member
    · simp only [List.mem_singleton] at member; subst member; exact ⟨trivial, (by decide : (0 : Rat) < 1)⟩
    · obtain ⟨move, there, member⟩ := List.mem_flatMap.mp member
      obtain ⟨later, here, rfl⟩ := List.mem_map.mp member
      have ⟨can, more⟩ := mem_ways here
      refine ⟨⟨preferred_sub there, can⟩, ?_⟩
      dsimp only
      rw [Rat.div_def]
      exact Rat.mul_pos more (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_of_mem there)))

/-- A habit only picks from what the learner could do without it. -/
theorem ways_any {all : List (Step Mark)} {habit : Habit Mark} : ∀ {count : Nat} {work : Work Mark} {way : List (Move Mark) × Rat},
    way ∈ ways all habit count work → ∃ other ∈ ways all [] count work, other.1 = way.1
  | 0, _, way, member => by simp only [ways, List.mem_singleton] at member; exact ⟨([], 1), by simp [ways], by rw [member]⟩
  | count + 1, work, way, member => by
    unfold ways at member ⊢
    split at member
    · rename_i none_
      simp only [List.mem_singleton] at member
      rw [preferred_nil] at none_
      exact ⟨([], 1), by simp [preferred, none_], by rw [member]⟩
    · obtain ⟨move, there, member⟩ := List.mem_flatMap.mp member
      obtain ⟨later, here, rfl⟩ := List.mem_map.mp member
      obtain ⟨other, found, same⟩ := ways_any here
      split
      · rename_i none_
        have := preferred_sub there; simp only [preferred] at none_; rw [none_] at this; cases this
      · exact ⟨_, List.mem_flatMap.mpr ⟨move, preferred_sub there, List.mem_map.mpr ⟨other, found, rfl⟩⟩, by simp [same]⟩

/-- There is always a way. -/
theorem ways_some {all : List (Step Mark)} {habit : Habit Mark} : ∀ {count : Nat} {work : Work Mark}, ways all habit count work ≠ []
  | 0, _ => by simp [ways]
  | count + 1, work => by
    unfold ways
    split
    · simp
    · rename_i some_
      obtain ⟨move, there⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ (ways_some (habit := habit) (all := all) (count := count) (work := work.after move.act))
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨move, there, List.mem_map.mpr ⟨way, here, rfl⟩⟩)

theorem waysWith_fair {all : List (Step Mark)} {habit : Habit Mark} {step : Step Mark} {count : Nat} {question : Question} :
    ∀ way ∈ waysWith subject all habit step count question, 0 < way.2 := fun _ member => (mem_ways (List.mem_filter.mp member).1).2

theorem highest_le {Item : Type} {one other : Item → Nat} : ∀ {items : List Item}, (∀ item ∈ items, one item ≤ other item) →
    highest (items.map one) ≤ highest (items.map other)
  | [], _ => Nat.le_refl _
  | item :: items, less => by
    have := highest_le (items := items) fun item member => less item (List.mem_cons_of_mem _ member)
    have := less item List.mem_cons_self
    simp only [List.map_cons, highest]
    omega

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

theorem choices_sub {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ choices all work) : move ∈ moves all work :=
  (List.mem_filter.mp member).1

theorem moves_options {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ moves all work) : move.act ∈ options all work :=
  mem_options.mpr ⟨_, mem_moves member⟩

theorem options_moves {all : List (Step Mark)} {work : Work Mark} {act : Act Mark} (can : act ∈ options all work) : ∃ move ∈ moves all work, move.act = act := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨place, there, offers⟩ := List.mem_flatMap.mp offers
  exact ⟨⟨step, place, act⟩, List.mem_flatMap.mpr ⟨step, member, List.mem_flatMap.mpr ⟨place, there, List.mem_map.mpr ⟨act, offers, rfl⟩⟩⟩, rfl⟩

theorem closer_irrefl (move : Move Mark) : move.closer move = false := by
  unfold Move.closer; split <;> simp

theorem allows_trans {one two three : Option (Sign Mark)} (first : allows one two = true) (second : allows two three = true) : allows one three = true := by
  rcases one with _ | _ | _ <;> rcases two with _ | _ | _ <;> rcases three with _ | _ | _ <;> simp_all [allows]

theorem fitsWherever_trans {one two three : Move Mark} (first : one.fitsWherever two = true) (second : two.fitsWherever three = true) :
    one.fitsWherever three = true := by
  simp only [Move.fitsWherever, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  obtain ⟨⟨parts, names⟩, mind⟩ := first
  obtain ⟨⟨parts', names'⟩, mind'⟩ := second
  refine ⟨⟨fun look member => ?_, fun look member again there => ?_⟩, fun held member => by
    obtain ⟨⟨other, there, same⟩, fine⟩ := mind held member
    obtain ⟨⟨last, here, again⟩, _⟩ := mind' other there
    exact ⟨⟨last, here, again.trans same⟩, fine⟩⟩
  · obtain ⟨⟨middle, here, same⟩, fine⟩ := parts look member
    obtain ⟨⟨last, here', same'⟩, fine'⟩ := parts' middle here
    refine ⟨⟨last, here', same'.trans same⟩, fun other mem => ?_⟩
    by_cases at_ : other.1 = look.1
    · exact .inr (allows_trans ((fine middle here).resolve_left (by simp [same])) ((fine' other mem).resolve_left (by simp [at_, same])))
    · exact .inl at_
  · have names := names look member again there
    split
    · rename_i a b lookIs againIs
      simp only [lookIs, againIs, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at names ⊢
      rcases names with apart | names
      · exact .inl apart
      · refine .inr fun e mem e' mem' => ?_
        by_cases p : e.1 = look.1
        · by_cases p' : e'.1 = again.1
          · obtain ⟨⟨m, here, same⟩, fine⟩ := parts look member
            obtain ⟨⟨m', here', same'⟩, fine'⟩ := parts again there
            have eq : m.2 = m'.2 := by have := names m here m' here'; grind
            have one_ := (fine m here).resolve_left (by simp [same])
            rw [lookIs] at one_
            have left := ((parts' m here).2 e mem).resolve_left (by simp [p, same])
            have right := ((parts' m' here').2 e' mem').resolve_left (by simp [p', same'])
            have twice := names' m here m' here'
            rw [← eq] at right twice
            cases known : m.2 with
            | none => rw [known] at one_; simp [allows] at one_
            | some sign => cases sign with
              | mark this => rw [known] at left right; simp only [allows, decide_eq_true_eq] at left right; exact .inr (left.symm.trans right)
              | name label =>
                simp only [known, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at twice
                have := twice.resolve_left (by simp) e mem e' mem'; grind
          · exact .inl (.inr p')
        · exact .inl (.inl p)
    · rfl

theorem closer_trans {one two three : Move Mark} (first : one.closer two = true) (second : two.closer three = true) : one.closer three = true := by
  unfold Move.closer at *
  cases is_one : one.act.done <;> cases is_two : two.act.done <;> cases is_three : three.act.done <;>
    simp only [is_one, is_two, is_three, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.false_eq_true] at first second ⊢
  refine ⟨⟨first.1.1.trans second.1.1, fitsWherever_trans second.1.2 first.1.2⟩, ?_⟩
  cases here : one.fitsWherever three with
  | false => rfl
  | true => exact absurd (fitsWherever_trans here second.1.2) (by simp [first.2])

theorem exists_closest : ∀ {items : List (Move Mark)}, items ≠ [] → ∃ best ∈ items, ∀ other ∈ items, other.closer best = false
  | [], some_ => absurd rfl some_
  | [item], _ => ⟨item, List.mem_cons_self, by simp [closer_irrefl]⟩
  | item :: next :: items, _ => by
    obtain ⟨best, member, most⟩ := exists_closest (items := next :: items) (by simp)
    by_cases here : item.closer best = true
    · refine ⟨item, List.mem_cons_self, fun other there => ?_⟩
      rcases List.mem_cons.mp there with rfl | there
      · exact closer_irrefl _
      · cases more : other.closer item with
        | false => rfl
        | true => exact absurd (most other there) (by simp [closer_trans more here])
    · refine ⟨best, List.mem_cons_of_mem _ member, fun other there => ?_⟩
      rcases List.mem_cons.mp there with rfl | there
      · simpa using here
      · exact most other there

/-- An exception never leaves the learner without anything to do. -/
theorem choices_nil {all : List (Step Mark)} {work : Work Mark} : choices all work = [] ↔ options all work = [] := by
  constructor
  · intro none_
    refine List.eq_nil_iff_forall_not_mem.mpr fun act can => ?_
    obtain ⟨move, member, _⟩ := options_moves can
    obtain ⟨best, there, most⟩ := exists_closest (List.ne_nil_of_mem member)
    have : best ∈ choices all work := List.mem_filter.mpr ⟨there, by
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro other here; simp [Move.beats, most other here]⟩
    rw [none_] at this; cases this
  · intro none_
    refine List.eq_nil_iff_forall_not_mem.mpr fun move member => ?_
    have := moves_options (choices_sub member); rw [none_] at this; cases this

/-- When the learner always ends with a right answer without the rule about exceptions, they do with it too. So it can only add to
what a DAG covers. -/
theorem ends_of_over {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark}, OverWithin all count work →
    (∀ last, Reaches all work last → options all last = [] → right last.page) → EndsRight all right count work
  | 0, _, over, ends => ⟨choices_nil.mpr over, ends _ .refl over⟩
  | _ + 1, _, over, ends => ⟨fun none_ => ends _ .refl (choices_nil.mp none_), fun _ member =>
      have can := moves_options (choices_sub member)
      ends_of_over (over _ can) fun last reaches => ends last (.step can reaches)⟩

theorem charge_mono {all less more : List (Step Mark)} (sub : ∀ step ∈ less, step ∈ more) (step : Step Mark) : ∀ (work : Work Mark) (way : List (Move Mark)),
    charge all less step work way ≤ charge all more step work way
  | _, [] => Nat.le_refl _
  | work, move :: later => by
    have rest := charge_mono (all := all) sub step (work.after move.act) later
    have : move.moments less ≤ move.moments more := by
      unfold Move.moments; have := sub move.step; split <;> split <;> simp_all
    unfold charge; split
    · omega
    · split <;> omega

/-- Learning steps while others are new too costs at least as much as learning them with the others mastered. -/
theorem cost_mono {all less more : List (Step Mark)} (sub : ∀ step ∈ less, step ∈ more) {habit : Habit Mark} {count : Nat} {weights : Weights Question}
    (fair : ∀ pair ∈ weights, 0 < pair.2) (steps : List (Step Mark)) :
    cost subject all less habit count weights steps ≤ cost subject all more habit count weights steps :=
  sum_le_sum _ _ _ fun step _ => weighted_le_on (fun pair member => fair pair (List.mem_filter.mp member).1) fun _ _ =>
    weighted_le_on (waysWith_fair subject) fun way _ => Rat.natCast_le_natCast.mpr (charge_mono sub step _ way.1)

/-- One skill costs at least as much as its two parts, each learned with the other mastered and by the same
habit. -/
theorem split {all one other : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) :
    cost subject all one habit count weights one + cost subject all other habit count weights other ≤ cost subject all (one ++ other) habit count weights (one ++ other) := by
  have := cost_mono subject (all := all) (habit := habit) (count := count) (fun step (member : step ∈ one) => List.mem_append_left other member) fair one
  have := cost_mono subject (all := all) (habit := habit) (count := count) (fun step (member : step ∈ other) => List.mem_append_right one member) fair other
  have same : cost subject all (one ++ other) habit count weights (one ++ other) = cost subject all (one ++ other) habit count weights one + cost subject all (one ++ other) habit count weights other := by
    simp [cost, List.map_append, List.sum_append]
  rw [same]; grind

theorem charge_same {all less more : List (Step Mark)} {step : Step Mark} : ∀ (work : Work Mark) (way : List (Move Mark)),
    ((∃ move ∈ way, move.step = step) → ∀ move ∈ way, move.step ∈ less ↔ move.step ∈ more) → charge all less step work way = charge all more step work way
  | _, [], _ => rfl
  | work, move :: later, apart => by
    have rest := charge_same (all := all) (less := less) (more := more) (step := step) (work.after move.act) later fun ⟨other, member, same⟩ one there =>
      apart ⟨other, List.mem_cons_of_mem _ member, same⟩ one (List.mem_cons_of_mem _ there)
    unfold charge; rw [rest]; congr 1
    split
    · rfl
    · split
      · rename_i later_
        obtain ⟨other, member, same⟩ := List.any_eq_true.mp later_
        have := apart ⟨other, List.mem_cons_of_mem _ member, by simpa using same⟩ move List.mem_cons_self
        unfold Move.moments; simp [this]
      · rfl

/-- When no question uses steps of both parts, one skill costs exactly as much as the two parts, by the same habit. -/
theorem split_same {all one other : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question}
    (apart : ∀ pair ∈ weights, ∀ way, Way all (subject.start pair.1) way →
      ¬ ((∃ move ∈ way, move.step ∈ one) ∧ ∃ move ∈ way, move.step ∈ other)) :
    cost subject all (one ++ other) habit count weights (one ++ other) = cost subject all one habit count weights one + cost subject all other habit count weights other := by
  have part : ∀ {part : List (Step Mark)}, (∀ pair ∈ weights, ∀ way, Way all (subject.start pair.1) way → ∀ step ∈ part, (∃ move ∈ way, move.step = step) →
      ∀ move ∈ way, move.step ∈ part ↔ move.step ∈ one ++ other) → cost subject all (one ++ other) habit count weights part = cost subject all part habit count weights part := by
    intro part alone
    refine congrArg List.sum (List.map_congr_left fun step member => ?_)
    refine weighted_congr fun pair there => weighted_congr fun way here => congrArg Nat.cast ?_
    have here := List.mem_filter.mp here
    exact (charge_same _ way.1 fun used move moved => alone pair (List.mem_filter.mp there).1 way.1 (mem_ways here.1).1 step member used move moved).symm
  have whole : cost subject all (one ++ other) habit count weights (one ++ other) = cost subject all (one ++ other) habit count weights one + cost subject all (one ++ other) habit count weights other := by
    simp [cost, List.map_append, List.sum_append]
  rw [whole, part, part]
  · intro pair there way can step member ⟨used, here, same⟩ move moved
    have := apart pair there way can
    grind
  · intro pair there way can step member ⟨used, here, same⟩ move moved
    have := apart pair there way can
    grind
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

theorem choices_within {all : List (Step Mark)} {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) :
    choices all work = choices (all.filter (·.canCome start final)) work := by
  unfold choices; rw [← moves_within inside]

theorem ways_within {all : List (Step Mark)} {habit : Habit Mark} {start final : Page Mark} (closed : Closed all start final) : ∀ (count : Nat) (work : Work Mark),
    Stays start final work → ways all habit count work = ways (all.filter (·.canCome start final)) habit count work
  | 0, _, _ => rfl
  | count + 1, work, inside => by
    unfold ways
    rw [← choices_within inside]
    split
    · rfl
    · refine congrArg List.flatten (List.map_congr_left fun move member => ?_)
      rw [ways_within closed count _ (stays_after closed inside (moves_options (choices_sub (preferred_sub member))))]

section Within

variable {all new : List (Step Mark)} {start final : Page Mark} (closed : Closed all start final)
include closed

omit closed in
theorem new_within {work : Work Mark} {move : Move Mark} (inside : Stays start final work) (member : move ∈ moves all work) :
    move.step ∈ new ↔ move.step ∈ new.filter (·.canCome start final) := by
  rw [moves_within inside] at member
  have := (List.mem_filter.mp (mem_moves member).1).2
  simp [List.mem_filter, this]

theorem busy_within {work : Work Mark} {move : Move Mark} (inside : Stays start final work) (can : move ∈ choices all work) :
    busy all work move = busy (all.filter (·.canCome start final)) work move := by
  rw [busy, busy, ruledOut, ruledOut, options_within inside, options_within (stays_after closed inside (moves_options (choices_sub can)))]

theorem charge_within (step : Step Mark) : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    charge all new step work way = charge (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) step work way
  | [], _, _, _ => rfl
  | move :: way, work, inside, can => by
    have next := stays_after closed inside (moves_options (choices_sub can.1))
    have moments : move.moments new = move.moments (new.filter (·.canCome start final)) :=
      ite_congr (propext (new_within inside (choices_sub can.1))) (fun _ => rfl) fun _ => rfl
    rw [charge, charge, charge_within step next can.2, moments, busy_within closed inside can.1]

theorem using_within : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    using_ all work way = using_ (all.filter (·.canCome start final)) work way
  | [], _, _, _ => rfl
  | move :: way, work, inside, can => by
    have next := stays_after closed inside (moves_options (choices_sub can.1))
    rw [using_, using_, using_within next can.2, busy_within closed inside can.1]

theorem pending_within (step : Step Mark) {way : List (Move Mark)} {work : Work Mark} (inside : Stays start final work) (can : Way all work way) :
    pending new step way = pending (new.filter (·.canCome start final)) step way := by
  have same : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
      ∀ move ∈ way, move.step ∈ new ↔ move.step ∈ new.filter (·.canCome start final) := by
    intro way
    induction way with
    | nil => intro _ _ _ _ member; cases member
    | cons first rest ih =>
      intro work inside can move member
      rcases List.mem_cons.mp member with rfl | member
      · exact new_within inside (choices_sub can.1)
      · exact ih (stays_after closed inside (moves_options (choices_sub can.1))) can.2 move member
  unfold pending
  refine congrArg (fun items : List (Step Mark) => items.eraseDups.length) (List.filter_congr fun other member => ?_)
  obtain ⟨move, there, rfl⟩ := List.mem_map.mp member
  simp only [same inside can move there]

theorem peak_within : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    peak all new work way = peak (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) work way
  | [], _, _, _ => rfl
  | move :: way, work, inside, can => by
    have next := stays_after closed inside (moves_options (choices_sub can.1))
    have cue : (if move.step ∈ new then move.step.sees.length else 0) = if move.step ∈ new.filter (·.canCome start final) then move.step.sees.length else 0 :=
      ite_congr (propext (new_within inside (choices_sub can.1))) (fun _ => rfl) fun _ => rfl
    rw [peak, peak, peak_within next can.2, cue, busy_within closed inside can.1, pending_within closed move.step next can.2]

theorem ends_within (right : Page Mark → Bool) : ∀ (count : Nat) {work : Work Mark}, Stays start final work →
    (EndsRight all right count work ↔ EndsRight (all.filter (·.canCome start final)) right count work)
  | 0, work, inside => by rw [EndsRight, EndsRight, ← choices_within inside]
  | count + 1, work, inside => by
    unfold EndsRight
    rw [← choices_within inside]
    exact and_congr_right fun _ => forall_congr' fun move => imp_congr_right fun can =>
      ends_within right count (stays_after closed inside (moves_options (choices_sub can)))

end Within

/-! Showing that a skill can't be mastered. -/

/-- Work on, each time with the choice at this number in the list. -/
def follow (all : List (Step Mark)) : List Nat → Work Mark → Work Mark
  | [], work => work
  | pick :: picks, work => match (choices all work)[pick]? with
    | none => work
    | some move => follow all picks (work.after move.act)

theorem right_of_ends {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} (picks : List Nat) {work : Work Mark}, EndsRight all right count work →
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
theorem not_masters {known skill : List (Step Mark)} {weights : Weights Question} (pair : Question × Rat) (member : pair ∈ weights) (picks : List Nat)
    (over : choices (known ++ skill) (follow (known ++ skill) picks (subject.start pair.1)) = [])
    (wrong : ¬ subject.right pair.1 (follow (known ++ skill) picks (subject.start pair.1)).page) (count : Nat) : ¬ Masters subject known skill count weights :=
  fun masters => wrong (right_of_ends picks (masters.ends pair member) over)

/-! Once the work is sure to be over, allowing more steps changes nothing. -/

theorem ways_more {all : List (Step Mark)} {habit : Habit Mark} {right : Page Mark → Bool} (more : Nat) : ∀ {count : Nat} {work : Work Mark},
    EndsRight all right count work → ways all habit (count + more) work = ways all habit count work
  | 0, work, ends => by
    cases more with
    | zero => rfl
    | succ more => simp only [ways, ends.1, preferred_nil.mpr rfl]
  | count + 1, work, ends => by
    rw [show count + 1 + more = (count + more) + 1 by omega]
    unfold ways
    split
    · rfl
    · refine congrArg List.flatten (List.map_congr_left fun move member => ?_)
      rw [ways_more more (ends.2 _ (preferred_sub member))]

theorem ways_same {all : List (Step Mark)} {habit : Habit Mark} {right : Page Mark → Bool} {one other : Nat} {work : Work Mark}
    (first : EndsRight all right one work) (second : EndsRight all right other work) : ways all habit one work = ways all habit other work := by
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
theorem learning_same {known skill : List (Step Mark)} {habit : Habit Mark} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) :
    learning subject known skill habit one weights = learning subject known skill habit other weights := by
  have same : ∀ pair ∈ weights, ∀ step, waysWith subject (known ++ skill) habit step one pair.1 = waysWith subject (known ++ skill) habit step other pair.1 := fun pair member _ =>
    congrArg (List.filter _) (ways_same (first.ends pair member) (second.ends pair member))
  refine congrArg List.sum (List.map_congr_left fun step _ => ?_)
  unfold stepCost
  rw [List.filter_congr fun pair member => by rw [same pair member step]]
  exact weighted_congr fun pair member => by rw [same pair (List.mem_filter.mp member).1 step]

theorem load_same {known skill : List (Step Mark)} {habit : Habit Mark} {one other : Nat} {weights : Weights Question}
    (first : Masters subject known skill one weights) (second : Masters subject known skill other weights) :
    load subject known skill habit one weights = load subject known skill habit other weights :=
  congrArg highest (List.map_congr_left fun pair member => by rw [ways_same (first.ends pair member) (second.ends pair member)])

/-! The same for a whole distribution, when it is known for each question which marks can be written where. -/

/-- In each question, only these marks can be written. -/
def Known (all : List (Step Mark)) (weights : Weights Question) (final : Question → Page Mark) : Prop :=
  ∀ pair ∈ weights, Closed all (subject.page pair.1) (final pair.1) ∧ ∀ mark ∈ subject.page pair.1, mark ∈ final pair.1

instance (all : List (Step Mark)) (weights : Weights Question) (final : Question → Page Mark) : Decidable (Known subject all weights final) :=
  inferInstanceAs (Decidable (∀ pair ∈ weights, _ ∧ _))

/-- The steps that can come up in this question. -/
def few (final : Question → Page Mark) (steps : List (Step Mark)) (question : Question) : List (Step Mark) :=
  steps.filter (·.canCome (subject.page question) (final question))

section Known

variable {subject} {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
  (marks : Known subject (known ++ skill) weights final)
include marks

theorem ways_few {habit : Habit Mark} {pair : Question × Rat} (member : pair ∈ weights) : ways (known ++ skill) habit count (subject.start pair.1) =
    ways (few subject final (known ++ skill) pair.1) habit count (subject.start pair.1) :=
  ways_within (marks pair member).1 _ _ (stays_start subject (marks pair member).2)

theorem waysWith_few {habit : Habit Mark} {pair : Question × Rat} (member : pair ∈ weights) (step : Step Mark) :
    waysWith subject (known ++ skill) habit step count pair.1 = waysWith subject (few subject final (known ++ skill) pair.1) habit step count pair.1 :=
  congrArg (List.filter _) (ways_few marks member)

theorem learning_within {habit : Habit Mark} : learning subject known skill habit count weights = ((fresh known skill).map fun step =>
    weighted (weights.filter fun pair => waysWith subject (few subject final (known ++ skill) pair.1) habit step count pair.1 ≠ []) fun question =>
      weighted (waysWith subject (few subject final (known ++ skill) question) habit step count question) fun way =>
        (charge (few subject final (known ++ skill) question) (few subject final (fresh known skill) question) step (subject.start question) way : Rat)).sum := by
  refine congrArg List.sum (List.map_congr_left fun step _ => ?_)
  unfold stepCost
  rw [List.filter_congr fun pair member => by rw [waysWith_few marks member step]]
  refine weighted_congr fun pair there => ?_
  have member := (List.mem_filter.mp there).1
  rw [← waysWith_few marks member step]
  exact weighted_congr fun way here => congrArg Nat.cast
    (charge_within (marks pair member).1 step (stays_start subject (marks pair member).2) (mem_ways (List.mem_filter.mp here).1).1)

theorem use_within {habit : Habit Mark} : use subject known skill habit count weights = weighted weights fun question =>
    weighted (ways (few subject final (known ++ skill) question) habit count (subject.start question)) fun way =>
      (using_ (few subject final (known ++ skill) question) (subject.start question) way : Rat) := by
  refine weighted_congr fun pair member => ?_
  rw [← ways_few marks member]
  exact weighted_congr fun way here => congrArg Nat.cast (using_within (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways here).1)

theorem load_within {habit : Habit Mark} : load subject known skill habit count weights = highest (weights.map fun pair =>
    highest ((ways (few subject final (known ++ skill) pair.1) habit count (subject.start pair.1)).map fun way =>
      peak (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) (subject.start pair.1) way.1)) := by
  refine congrArg highest (List.map_congr_left fun pair member => ?_)
  rw [← ways_few marks member]
  exact congrArg highest (List.map_congr_left fun way here => peak_within (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways here).1)

theorem Masters.within (fair : ∀ pair ∈ weights, 0 < pair.2)
    (ends : ∀ pair ∈ weights, EndsRight (few subject final (known ++ skill) pair.1) (subject.right pair.1) count (subject.start pair.1))
    (used : ∀ step ∈ skill, ∃ pair ∈ weights, waysWith subject (few subject final (known ++ skill) pair.1) [] step count pair.1 ≠ []) :
    Masters subject known skill count weights :=
  ⟨fair, fun pair member => (ends_within (marks pair member).1 _ _ (stays_start subject (marks pair member).2)).mpr (ends pair member),
    fun step member => have ⟨pair, there, here⟩ := used step member; ⟨pair, there, by rw [waysWith_few marks there]; exact here⟩⟩

end Known

/-- What has to be checked for one question, with only the steps that can come up. -/
structure Checked (known skill : List (Step Mark)) (count : Nat) (final : Question → Page Mark) (question : Question) : Prop where
  closed : Closed (known ++ skill) (subject.page question) (final question)
  start : ∀ mark ∈ subject.page question, mark ∈ final question
  ends : EndsRight (few subject final (known ++ skill) question) (subject.right question) count (subject.start question)
  uses : ∀ step ∈ few subject final skill question, waysWith subject (few subject final (known ++ skill) question) [] step count question ≠ []

instance (known skill : List (Step Mark)) (count : Nat) (final : Question → Page Mark) (question : Question) : Decidable (Checked subject known skill count final question) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨one, two, three, four⟩ => ⟨one, two, three, four⟩, fun ⟨one, two, three, four⟩ => ⟨one, two, three, four⟩⟩

theorem Known.of {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (each : ∀ pair ∈ weights, Checked subject known skill count final pair.1) : Known subject (known ++ skill) weights final :=
  fun pair member => ⟨(each pair member).closed, (each pair member).start⟩

theorem Masters.of {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark} (fair : ∀ pair ∈ weights, 0 < pair.2)
    (each : ∀ pair ∈ weights, Checked subject known skill count final pair.1)
    (covers : ∀ step ∈ skill, ∃ pair ∈ weights, step ∈ few subject final skill pair.1) : Masters subject known skill count weights :=
  .within (Known.of subject each) fair (fun pair member => (each pair member).ends) fun step member =>
    have ⟨pair, there, here⟩ := covers step member; ⟨pair, there, (each pair there).uses step here⟩

/-! Limits for the learning cost. -/

/-- What a new step costs at the very least: its own use, with nothing else to keep in mind. -/
def Step.least (step : Step Mark) : Nat := step.parts + step.sees.length * (step.sees.length + 1) / 2

theorem charge_least {all new : List (Step Mark)} {step : Step Mark} : ∀ {way : List (Move Mark)} {work : Work Mark}, way.any (·.step = step) = true →
    step.least ≤ charge all new step work way
  | [], _, used => by cases used
  | move :: later, work, used => by
    unfold charge
    split
    · have : step.parts * 1 ≤ step.parts * busy all work move := Nat.mul_le_mul_left _ (by unfold busy; omega)
      unfold Step.least; omega
    · rename_i other
      rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at used
      have := charge_least (all := all) (new := new) (work := work.after move.act) (used.resolve_left other)
      omega

omit [DecidableEq Mark] in
theorem sum_cast (items : List (Step Mark)) (value : Step Mark → Nat) : (((items.map value).sum : Nat) : Rat) = (items.map fun step => (value step : Rat)).sum := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]; push_cast; rfl

/-- With no preferences, everything that can come up in a question may be practised. -/
theorem Masters.practises {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights) :
    Practises subject known skill [] count weights := fun step member => masters.used step (mem_fresh.mp member).1

theorem fair_with {all : List (Step Mark)} {habit : Habit Mark} {step : Step Mark} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 < pair.2) :
    ∀ pair ∈ weights.filter fun pair => waysWith subject all habit step count pair.1 ≠ [], 0 < pair.2 := fun pair member => fair pair (List.mem_filter.mp member).1

/-- However the distribution and the habit are chosen, a skill costs at least this much to learn. -/
theorem learning_least {known skill : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights)
    (practises : Practises subject known skill habit count weights) :
    ((((fresh known skill).map Step.least).sum : Nat) : Rat) ≤ learning subject known skill habit count weights := by
  rw [sum_cast]
  refine sum_le_sum _ _ _ fun step member => ?_
  obtain ⟨pair, there, uses⟩ := practises step member
  rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (step.least : Rat)]
  refine weighted_le_on (fair_with subject masters.fair) fun pair member => ?_
  rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp member).2) (step.least : Rat)]
  exact weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr (charge_least (List.mem_filter.mp here).2)

/-- When no way of doing any question charges a step more than this, that limits the cost of the skill, whatever the habit. -/
theorem learning_most {known skill : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} (masters : Masters subject known skill count weights)
    (practises : Practises subject known skill habit count weights) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (known ++ skill) [] count (subject.start pair.1), ∀ step ∈ fresh known skill, charge (known ++ skill) (fresh known skill) step (subject.start pair.1) way.1 ≤ most) :
    learning subject known skill habit count weights ≤ (((fresh known skill).length * most : Nat) : Rat) := by
  have each : learning subject known skill habit count weights ≤ ((fresh known skill).map fun _ => (most : Rat)).sum := by
    refine sum_le_sum _ _ _ fun step member_ => ?_
    obtain ⟨pair, there, uses⟩ := practises step member_
    rw [← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (most : Rat)]
    refine weighted_le_on (fair_with subject masters.fair) fun pair member => ?_
    rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp member).2) (most : Rat)]
    refine weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr ?_
    obtain ⟨other, found, same⟩ := ways_any (List.mem_filter.mp here).1
    exact same ▸ less pair (List.mem_filter.mp member).1 other found step member_
  refine Rat.le_trans each ?_
  rw [← sum_cast, List.map_const', List.sum_replicate_nat]; exact Rat.le_refl

theorem charge_none {all new : List (Step Mark)} {step : Step Mark} : ∀ {way : List (Move Mark)} {work : Work Mark}, (∀ move ∈ way, move.step ≠ step) →
    charge all new step work way = 0
  | [], _, _ => rfl
  | move :: later, work, never => by
    have rest : ∀ other ∈ later, other.step ≠ step := fun other member => never other (List.mem_cons_of_mem _ member)
    have none_ : later.any (·.step = step) = false := List.any_eq_false.mpr fun other member => by simpa using rest other member
    unfold charge
    rw [ite_eq_right (never move List.mem_cons_self), none_, charge_none rest]; rfl

theorem steps_of_way {all : List (Step Mark)} : ∀ {way : List (Move Mark)} {work : Work Mark}, Way all work way → ∀ move ∈ way, move.step ∈ all
  | [], _, _, _, member => by cases member
  | first :: rest, work, can, move, member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact (mem_moves (choices_sub can.1)).1
    · exact steps_of_way can.2 move member

/-- The same limit for one question, checked with only the steps that can come up. -/
theorem charge_few {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) {pair : Question × Rat} (member : pair ∈ weights) {most : Nat}
    (less : ∀ way ∈ ways (few subject final (known ++ skill) pair.1) [] count (subject.start pair.1), ∀ step ∈ few subject final (fresh known skill) pair.1,
      charge (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) step (subject.start pair.1) way.1 ≤ most) :
    ∀ way ∈ ways (known ++ skill) [] count (subject.start pair.1), ∀ step ∈ fresh known skill,
      charge (known ++ skill) (fresh known skill) step (subject.start pair.1) way.1 ≤ most := by
  intro way here step new
  have inside := stays_start subject (marks pair member).2
  rw [charge_within (marks pair member).1 step inside (mem_ways here).1]
  by_cases comes : step.canCome (subject.page pair.1) (final pair.1) = true
  · exact less way (ways_few marks member ▸ here) step (List.mem_filter.mpr ⟨new, comes⟩)
  · rw [charge_none]
    · exact Nat.zero_le _
    · intro move moved same
      have := steps_of_way (mem_ways (ways_few marks member ▸ here)).1 move moved
      rw [same] at this
      exact comes (List.mem_filter.mp this).2

/-- When a new step costs the same in every way of doing any question that uses it, the skill costs the sum of these, whatever the habit.
Checked with only the steps that can come up. -/
theorem learning_is {known skill : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) (masters : Masters subject known skill count weights)
    (practises : Practises subject known skill habit count weights) (value : Step Mark → Nat)
    (same : ∀ pair ∈ weights, ∀ step ∈ few subject final (fresh known skill) pair.1,
      ∀ way ∈ waysWith subject (few subject final (known ++ skill) pair.1) [] step count pair.1,
        charge (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) step (subject.start pair.1) way.1 = value step) :
    learning subject known skill habit count weights = ((fresh known skill).map fun step => (value step : Rat)).sum := by
  rw [learning_within marks]
  refine congrArg List.sum (List.map_congr_left fun step member => ?_)
  obtain ⟨used, there, uses⟩ := practises step member
  rw [waysWith_few marks there] at uses
  have fair : ∀ pair ∈ weights.filter fun pair => waysWith subject (few subject final (known ++ skill) pair.1) habit step count pair.1 ≠ [], 0 < pair.2 := fun pair member =>
    masters.fair pair (List.mem_filter.mp member).1
  rw [← weighted_const fair (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (value step : Rat)]
  refine weighted_congr fun pair there => ?_
  have ⟨here, some_⟩ := List.mem_filter.mp there
  rw [← weighted_const (waysWith_fair subject) (by simpa using some_) (value step : Rat)]
  refine weighted_congr fun way way_ => congrArg Nat.cast ?_
  have ⟨can, uses⟩ := List.mem_filter.mp way_
  obtain ⟨other, found, same_way⟩ := ways_any can
  obtain ⟨move, moved, same_⟩ := List.any_eq_true.mp uses
  have from_ := steps_of_way (mem_ways can).1 move moved
  rw [of_decide_eq_true same_] at from_
  rw [← same_way]
  exact same pair here step (List.mem_filter.mpr ⟨member, (List.mem_filter.mp from_).2⟩) other (List.mem_filter.mpr ⟨found, by rw [same_way]; exact uses⟩)

/-- When every way of doing a question takes the same work, the habit makes no difference to it. -/
theorem use_is {known skill : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) (value : Question → Nat)
    (same : ∀ pair ∈ weights, ∀ way ∈ ways (few subject final (known ++ skill) pair.1) [] count (subject.start pair.1),
      using_ (few subject final (known ++ skill) pair.1) (subject.start pair.1) way.1 = value pair.1) :
    use subject known skill habit count weights = weighted weights fun question => (value question : Rat) := by
  rw [use_within marks]
  refine weighted_congr fun pair member => ?_
  rw [← weighted_const (weights := ways (few subject final (known ++ skill) pair.1) habit count (subject.start pair.1)) (fun way here => (mem_ways here).2) ways_some (value pair.1 : Rat)]
  refine weighted_congr fun way here => congrArg Nat.cast ?_
  obtain ⟨other, found, same_way⟩ := ways_any here
  exact same_way ▸ same pair member other found

theorem highest_le_of {most : Nat} : ∀ {values : List Nat}, (∀ value ∈ values, value ≤ most) → highest values ≤ most
  | [], _ => Nat.zero_le _
  | value :: _, less => Nat.max_le.mpr ⟨less value List.mem_cons_self, highest_le_of fun other member => less other (List.mem_cons_of_mem _ member)⟩

/-- The load, checked question by question with only the steps that can come up. This is a limit whatever the habit. -/
theorem load_most {known skill : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
    (marks : Known subject (known ++ skill) weights final) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (few subject final (known ++ skill) pair.1) [] count (subject.start pair.1),
      peak (few subject final (known ++ skill) pair.1) (few subject final (fresh known skill) pair.1) (subject.start pair.1) way.1 ≤ most) :
    load subject known skill habit count weights ≤ most := by
  rw [load_within marks]
  refine highest_le_of fun value member => ?_
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  refine highest_le_of fun value member => ?_
  obtain ⟨way, here, rfl⟩ := List.mem_map.mp member
  obtain ⟨other, found, same⟩ := ways_any here
  exact same ▸ less pair there other found

theorem le_highest {least : Nat} : ∀ {values : List Nat} {value : Nat}, value ∈ values → least ≤ value → least ≤ highest values
  | first :: rest, value, member, more => by
    unfold highest
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have := le_highest member more; omega

/-- When every way of doing some question comes to at least this load, no habit makes it lower. -/
theorem load_least {known skill : List (Step Mark)} {habit : Habit Mark} {count : Nat} {weights : Weights Question} {least : Nat} (pair : Question × Rat)
    (member : pair ∈ weights) (more : ∀ way ∈ ways (known ++ skill) [] count (subject.start pair.1), least ≤ peak (known ++ skill) (fresh known skill) (subject.start pair.1) way.1) :
    least ≤ load subject known skill habit count weights := by
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ (ways_some (all := known ++ skill) (habit := habit) (count := count) (work := subject.start pair.1))
  obtain ⟨other, found, same⟩ := ways_any here
  exact le_highest (List.mem_map.mpr ⟨pair, member, rfl⟩) (le_highest (List.mem_map.mpr ⟨way, here, rfl⟩) (same ▸ more other found))

#print axioms choices_nil
#print axioms ends_of_over
#print axioms split
#print axioms learning_least
#print axioms learning_most
#print axioms split_same
#print axioms learning_is
#print axioms use_is
#print axioms load_most
#print axioms load_least
#print axioms learning_same
#print axioms load_same
#print axioms not_masters
end Ink
