import MultiplyingEffort

/-! Draft: writing down the sum of a column, as a skill of its own.

In `gradual` from `Multiplying.lean`, multiplying by one digit brings two new things together: what to do with a sum such as 63, and how a
multiplication ends. Here the first comes before it as a skill of its own. The learner sees 63 in a column, writes 3 below and carries 6.
The rules are the same as before.

Whichever questions `gradual` uses, the new DAG can use the same ones for the times tables, for adding a carry and for multiplying without
carrying. Its total is then lower by at least 514 (`apart_total`), and its load is no higher (`apart_better`). Each of its edges helps with
the questions given here (`edge_writing` and the theorems after it). `ColumnsDraft.lean` proves the edges for the draft DAG.

What the split saves is this. In a whole multiplication, the learner first notes the multiplier, recalls the product and adds the carry, all
while a new rule for the sum waits. In a question that shows only the sum, nothing else is in the way. `gradual` can't ask such questions, because
its last skill has to be mastered on whole multiplications. The measure favors small skills in general, so whether a split makes sense to a
teacher has to be judged as well. `DAG.md` gives the reason for this one.

Checking this takes a few minutes with the files that it imports. `build.sh` leaves it out. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.MultiplyingEffort

open Multiplying Decimal Columns Columns.Mark Mastery

/-- See 63 in a column, write 3 below and carry 6. The sums below 10 are learned in multiplying without carrying. -/
def writingSums : List (Step Mark) := otherSums.flatMap Multiplying.split

/-- Every sum that is 10 or more, and 1. -/
def writeQuestions : Weights Question := otherSums.map fun value => (.write value, 1)

inductive Finer where
  | timesTables
  | addingTheCarry
  | withoutCarrying
  | writingSums
  | byOneDigit
deriving DecidableEq

/-- `gradual` with writing sums as a skill of its own. What is left for multiplying by one digit is to write the last carry in front, and to put
everything together. -/
def apart : Course (learner subject tasks) Finer where
  dag := {
    vertices := [.timesTables, .addingTheCarry, .withoutCarrying, .writingSums, .byOneDigit]
    nodup := by decide
    before := fun one other => (one = .timesTables ∧ other = .withoutCarrying) ∨ (one ≠ .byOneDigit ∧ other = .byOneDigit)
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; cases one <;> simp
    trans := by intro one other third; cases one <;> cases other <;> cases third <;> simp }
  part := fun
    | .timesTables => steps timesTables
    | .addingTheCarry => steps addingTheCarry
    | .withoutCarrying => steps withoutCarrying
    | .writingSums => steps writingSums
    | .byOneDigit => steps lastCarries
  anchor _ := .byOneDigit
  taught _ := by simp
  writing := ()

instance (first second : Finer) : Decidable (apart.dag.before first second) :=
  inferInstanceAs (Decidable ((first = .timesTables ∧ second = .withoutCarrying) ∨ (first ≠ .byOneDigit ∧ second = .byOneDigit)))

/-- The same questions as the other DAG for the skills that didn't change. -/
def sharing (theirs : SmallSkill → Weights Question) : Finer → Weights Question
  | .timesTables => theirs .timesTables
  | .addingTheCarry => theirs .addingTheCarry
  | .withoutCarrying => theirs .withoutCarrying
  | .writingSums => writeQuestions
  | .byOneDigit => each problems

/-! Writing sums. -/

theorem writing_simple : ∀ pair ∈ writeQuestions, Simple writingSums pair.1 := by decide +kernel

theorem writing_masters : Masters subject [] (steps writingSums) 20 writeQuestions :=
  .of subject (by decide +kernel) (fun pair member => (writing_simple pair member).1) (by decide +kernel)

theorem writing_costs : learning subject [] (steps writingSums) 20 writeQuestions ≤ 810 ∧ load subject [] (steps writingSums) 20 writeQuestions ≤ 3 := by
  have := simple_costs writing_simple writing_masters
  rwa [show (fresh [] (steps writingSums)).length * 5 = 810 by decide +kernel] at this

/-! Multiplying by one digit, once sums can be written down. -/

def soFar : List (Step Mark) := timesTables ++ (addingTheCarry ++ (withoutCarrying ++ writingSums))

theorem soFar_mem (step : Step Mark) : step ∈ soFar ++ lastCarries ↔ step ∈ inSteps := by
  simp only [soFar, inSteps, withCarrying, writingSums, List.mem_append]; grind

/-- Only writing the last carry is new. -/
def mostLast (problem : Problem) (place : Site) : Nat := if place = site (size problem) 5 then 9 else 1

theorem last_most : ∀ problem ∈ problems, ((blanks true problem).map (mostLast problem)).sum ≤ 24 := by decide +kernel
theorem last_news : ∀ problem ∈ problems, ((blanks true problem).map fun place => if 1 < mostLast problem place then 1 else 0).sum ≤ 1 := by decide +kernel

/-- Only the place in front of the number calls for the last carry. -/
theorem only_last {problem : Problem} {place : Site} (due : place ∈ blanks true problem) (last : ruleAt true problem place ∈ lastCarries) : place = site (size problem) 5 := by
  obtain ⟨value, _, same⟩ := List.mem_map.mp last
  obtain ⟨x, y⟩ := place
  obtain ⟨left, here⟩ := mem_blanks.mp due
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change _ = ruleAt true problem (site count y) at same
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-1)) = firstCarry by simp [ruleAt, site]] at same; simp [firstCarry, lastCarry, see_inj] at same
    | succ count => rw [rule_carry] at same; simp [lastCarry, see_inj] at same
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]] at same; simp [note, lastCarry, see_inj] at same
    | succ count => rw [rule_times] at same; simp [noteNext, lastCarry, see_inj] at same
  · rw [rule_product] at same; simp [fact, lastCarry, see_inj] at same
  · rw [rule_answer few] at same; simp [lastCarry, see_inj] at same
  · rw [rule_sum] at same; simp [Multiplying.add, lastCarry, see_inj] at same
  · rfl

theorem last_adds {problem : Problem} : ∀ place ∈ blanks true problem, adds (untaught soFar lastCarries) (ruleAt true problem place) ≤ mostLast problem place := by
  intro place due
  by_cases new : ruleAt true problem place ∈ untaught soFar lastCarries
  · obtain rfl := only_last due (mem_untaught.mp new).1
    refine Nat.le_trans adds_most ?_
    rw [rule_last]; simp [mostLast, lastCarry, Step.parts, Step.least, see]
  · rw [adds_known new]; unfold mostLast; split <;> omega

theorem last_masters : Masters subject (steps soFar) (steps lastCarries) 20 (each problems) := all_masters soFar_mem

theorem last_costs : learning subject (steps soFar) (steps lastCarries) 20 (each problems) ≤ 192 ∧ load subject (steps soFar) (steps lastCarries) 20 (each problems) ≤ 4 := by
  have := (all_suits soFar_mem).costs (parts := 3) (by decide) (fun step member => small_looks step ((soFar_mem step).mp member)) last_masters mostLast
    (fun _ _ => last_adds) last_most last_news
  rwa [show (untaught soFar lastCarries).length = 8 by decide +kernel] at this

/-! At least this much has to be learned when writing sums is not a skill of its own. -/

theorem later_enough_ : Enough true (earlier ++ withCarrying) := Enough.perm inSteps_enough fun step => (later_mem step).symm

/-- A sum that can come up without a carry. -/
def Product (value : Nat) : Prop := ∃ multiplier ∈ multipliers, ∃ digit ∈ List.range 10, digit * multiplier = value
instance (value : Nat) : Decidable (Product value) := inferInstanceAs (Decidable (∃ multiplier ∈ multipliers, _))

/-- What a rule costs at least: its own cue, and a moment for everything that has to be on the page first. For most sums that includes the
column before, because a carry has to come from there. -/
def belowLater (step : Step Mark) : Nat := match step.sees with
  | [(_, some (.mark (.sum value)))] => if Product value then 6 else 10
  | [(_, some (.mark (.carry _))), (_, none), _] => 14
  | _ => 0

section Later

variable {problem : Problem} {new : List (Step Mark)}

theorem before_blank {count : Nat} : ∀ place ∈ before true count, (page problem).at place = none := by
  intro place member
  simp only [before, column, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact blank_start (by decide)

/-- A rule waits a moment for each place that has to be filled before it. -/
theorem least_moments {use : Site} {list : List Site} (distinct : list.Nodup) (away : use ∉ list) (blank : ∀ place ∈ list, (page problem).at place = none)
    (first : ∀ now, Grounded (page problem) (ruleAt true problem) now → now.at use ≠ none → ∀ place ∈ list, now.at place ≠ none)
    {way : List (Move Mark)} (can : Way (steps (earlier ++ withCarrying)) ⟨page problem, []⟩ way) (used : ∃ move ∈ way, move.site = use) :
    (ruleAt true problem use).least + list.length ≤ charge (steps new) (.step (ruleAt true problem use)) (events (earlier ++ withCarrying) new ⟨page problem, []⟩ way) := by
  have := charge_after (new := new) (fills later_enough_ problem) (written later_enough_.rule problem) distinct away (fun now _ => first now) blank can used
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) this
  clear this distinct away first used blank
  induction list with
  | nil => simp
  | cons place rest ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have : 1 ≤ waits new (ruleAt true problem place) := by (unfold waits; split <;> omega)
                          omega

/-- Writing down the sum of a column comes after everything in that column, and after the column before if there is a carry. -/
theorem least_sum {use : Site} {count : Nat} (few : count < size problem) (apart_ : ∀ other ≤ count, use ∉ before true other)
    (parts : (ruleAt true problem use).least = 2)
    (first : ∀ now, Grounded (page problem) (ruleAt true problem) now → now.at use ≠ none → ∀ place ∈ before true count, now.at place ≠ none)
    {way : List (Move Mark)} (can : Way (steps (earlier ++ withCarrying)) ⟨page problem, []⟩ way) (used : ∃ move ∈ way, move.site = use) :
    (if Product (columnSum problem count) then 6 else 10) ≤
      charge (steps new) (.step (ruleAt true problem use)) (events (earlier ++ withCarrying) new ⟨page problem, []⟩ way) := by
  by_cases zero : carryInto problem count = 0
  · have : Product (columnSum problem count) := ⟨_, problem.2.property, _, List.mem_range.mpr (digit_lt problem.1 count), by rw [columnSum, zero, Nat.add_zero]⟩
    rw [ite_eq_left this]
    have := least_moments (new := new) (list := before true count) (by simp [before, column, site]) (apart_ _ (Nat.le_refl _)) before_blank first can used
    rw [parts] at this; simpa [before, column] using this
  · cases count with
    | zero => exact absurd rfl zero
    | succ count =>
      have := least_moments (new := new) (list := before true (count + 1) ++ before true count) (by simp [before, column, site] <;> omega)
        (fun member => (List.mem_append.mp member).elim (apart_ _ (Nat.le_refl _)) (apart_ _ (Nat.le_succ _)))
        (fun place member => (List.mem_append.mp member).elim (before_blank _) (before_blank _))
        (fun now grounded here place member => (List.mem_append.mp member).elim (first now grounded here _)
          (carry_before grounded (first now grounded here _ (by simp [before, column])) _)) can used
      rw [parts] at this
      have : 10 ≤ charge (steps new) (.step (ruleAt true problem use)) (events (earlier ++ withCarrying) new ⟨page problem, []⟩ way) := by
        simpa [before, column] using this
      split <;> omega

theorem below_later {step : Step Mark} (member : step ∈ withCarrying) {way : List (Move Mark)} (can : Way (steps (earlier ++ withCarrying)) ⟨page problem, []⟩ way)
    (used : ∃ move ∈ way, move.step = step) :
    belowLater step ≤ charge (steps new) (.step step) (events (earlier ++ withCarrying) new ⟨page problem, []⟩ way) := by
  have done := fills later_enough_ problem
  obtain ⟨move, moved, same⟩ := used
  obtain ⟨there, writes⟩ := fills_only done (written later_enough_.rule problem) done.begin can move moved
  rw [same] at writes; subst writes
  have used : ∃ other ∈ way, other.site = move.site := ⟨move, moved, rfl⟩
  generalize move.site = place at *
  obtain ⟨x, y⟩ := place
  obtain ⟨left, here⟩ := mem_blanks.mp there
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change belowLater (ruleAt true problem (site count y)) ≤ charge (steps new) (.step (ruleAt true problem (site count y))) _
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-1)) = firstCarry by simp [ruleAt, site]]; exact Nat.zero_le _
    | succ count =>
      have := least_sum (new := new) (use := site (count + 1) (-1)) (count := count) few (fun other less => by simp [before, column, site]; omega)
        (by rw [rule_carry]; simp [Step.least, Step.parts, see]) (fun now grounded here => carry_before grounded here) can used
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      rw [rule_carry]; rfl
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]]; exact Nat.zero_le _
    | succ count => rw [rule_times]; exact Nat.zero_le _
  · rw [rule_product]; exact Nat.zero_le _
  · have := least_sum (new := new) (use := site count 5) (count := count) few (fun other less => by simp [before, column, site])
      (by rw [rule_answer few]; simp [Step.least, Step.parts, see]) (fun now grounded here => answer_before grounded few here) can used
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    rw [rule_answer few]; rfl
  · rw [rule_sum]; exact Nat.zero_le _
  · obtain ⟨count, last⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (size_pos problem))
    have := least_moments (new := new) (use := site (size problem) 5) (list := site (size problem) (-1) :: before true count)
      (by simp [before, column, site]; omega) (by simp [before, column, site])
      (fun place member => (List.mem_cons.mp member).elim (fun same => same ▸ blank_start (by decide)) (before_blank _))
      (fun now grounded here place member => by
        have carry_ := last_before grounded here
        rcases List.mem_cons.mp member with rfl | member
        · exact carry_
        · rw [last] at carry_; exact carry_before grounded carry_ _ member) can used
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    rw [rule_last]; simp [belowLater, lastCarry, see, Step.least, Step.parts, before, column]

end Later

theorem later_sum : ((untaught earlier withCarrying).map belowLater).sum = 1516 := by decide +kernel

theorem later_least {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps earlier) (steps withCarrying) count weights) :
    1516 ≤ learning subject (steps earlier) (steps withCarrying) count weights := by
  have := learning_from subject masters belowLater fun pair member way can step fresh_ used => by
    obtain ⟨problem, same⟩ := multiplies pair member
    rw [same] at can ⊢
    exact below_later (mem_untaught.mp fresh_).1 can used
  rwa [later_sum] at this

theorem sums_new : ∀ value ∈ otherSums, ∀ step ∈ Multiplying.split value, step ∈ untaught earlier withCarrying := by decide +kernel
theorem lasts_new : ∀ value < 8, lastCarry (value + 1) ∈ untaught earlier withCarrying := by decide +kernel

/-- A question that ends with a carry needs at least three new rules. -/
theorem later_load {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps earlier) (steps withCarrying) count weights) :
    4 ≤ load subject (steps earlier) (steps withCarrying) count weights := by
  obtain ⟨pair, there, uses⟩ := masters.used (.step (lastCarry 1)) (mem_steps.mpr (mem_untaught.mp (lasts_new 0 (by decide))).1)
  refine load_least subject pair there fun way here => ?_
  rw [fresh_steps, ← steps_append]
  rw [← steps_append] at uses here
  obtain ⟨problem, same⟩ := multiplies pair there
  have ends := masters.ends pair there
  rw [← steps_append] at ends
  rw [same] at uses here ends ⊢
  have done := fills later_enough_ problem
  have writes := written later_enough_.rule problem
  obtain ⟨other, found⟩ := List.exists_mem_of_ne_nil _ uses
  obtain ⟨found, used⟩ := List.mem_filter.mp found
  rw [comes_steps] at used
  obtain ⟨move, moved, step⟩ := List.any_eq_true.mp used
  obtain ⟨due, rule⟩ := fills_only done writes done.begin (mem_ways found).1 move moved
  rw [decide_eq_true_eq] at step
  rw [step] at rule
  have at_ := only_last due (rule ▸ List.mem_map.mpr ⟨0, by decide, rfl⟩)
  rw [at_] at due rule
  rw [rule_last] at rule
  have one : carryInto problem (size problem) = 1 := by simpa [lastCarry, see_inj, eq_comm] using rule
  obtain ⟨column, last⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (size_pos problem))
  have few : column < size problem := by omega
  have ten : 10 ≤ columnSum problem column := by rw [last, carryInto] at one; rw [columnSum]; omega
  have sum_ : columnSum problem column ∈ otherSums := List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨_, carried_mem _ problem.2.property _ (digit_lt problem.1 column) _ (carry_lt problem column), rfl⟩), by simp [small]; omega⟩
  let used_ : List (Step Mark) := lastCarry 1 :: Multiplying.split (columnSum problem column)
  have fresh_ : ∀ step ∈ used_, step ∈ untaught earlier withCarrying := fun step member =>
    (List.mem_cons.mp member).elim (fun same => same ▸ lasts_new 0 (by decide)) (sums_new _ sum_ _)
  refine peak_least (some_ := used_) (by simp [used_, Multiplying.split, lastCarry, see_inj]) fresh_ (fun step member => ?_) (fun step member => ?_) (by simp [used_])
  · obtain ⟨_, _, _, _, _, rfl⟩ := done.seeing _ (List.mem_append_right _ (mem_untaught.mp member).1)
    simp [see, Step.parts]
  · obtain ⟨place, due, rfl⟩ : ∃ place ∈ blanks true problem, ruleAt true problem place = step := by
      simp only [used_, Multiplying.split, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact ⟨_, due, by rw [rule_last, one]⟩
      · exact ⟨site column 5, inside few (by simp), rule_answer few⟩
      · exact ⟨site (column + 1) (-1), by rw [site, mem_blanks, back]; exact ⟨by omega, .inl ⟨rfl, few⟩⟩, by rw [rule_carry]; rfl⟩
    obtain ⟨move, moved, _, same⟩ := filled done writes due done.begin ((done.listed place).mp due).1 (full_of_ways ends here)
    exact ⟨move, moved, same⟩

/-! Comparing the DAGs. -/

theorem apart_with : known apart .byOneDigit = steps soFar := by
  show steps timesTables ++ (steps addingTheCarry ++ (steps withoutCarrying ++ (steps writingSums ++ []))) = _
  rw [List.append_nil, soFar, steps_append, steps_append, steps_append]
theorem apart_without : known apart .withoutCarrying = steps timesTables := List.append_nil _

theorem apart_rules (rule : Step Mark) : (∃ skill, .step rule ∈ apart.part skill) ↔ rule ∈ inSteps := by
  rw [← soFar_mem]; simp only [soFar, List.mem_append]
  constructor
  · rintro ⟨_ | _ | _ | _ | _, member⟩ <;> have := mem_steps.mp member <;> simp [this]
  · rintro ((member | member | member | member) | member)
    · exact ⟨.timesTables, mem_steps.mpr member⟩
    · exact ⟨.addingTheCarry, mem_steps.mpr member⟩
    · exact ⟨.withoutCarrying, mem_steps.mpr member⟩
    · exact ⟨.writingSums, mem_steps.mpr member⟩
    · exact ⟨.byOneDigit, mem_steps.mpr member⟩

theorem apart_works {theirs : SmallSkill → Weights Question} {count : Nat} (works : Works gradually theirs count) : Works apart (sharing theirs) (20 + count) where
  covers := by
    have solves : ∀ {skills : Finer → Prop}, (∀ skill, skills skill) → apart.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved_by inSteps_enough problem⟩
      constructor
      · intro member
        obtain ⟨rule, there, rfl⟩ := List.mem_map.mp member
        obtain ⟨skill, member⟩ := (apart_rules rule).mpr there
        exact ⟨skill, every _, member⟩
      · rintro ⟨skill, _, member⟩
        obtain ⟨rule, rfl⟩ : ∃ rule, entry = .step rule := by
          cases skill <;> obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member <;> exact ⟨rule, rfl⟩
        exact mem_steps.mpr ((apart_rules rule).mp ⟨skill, member⟩)
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, apart]), solves (by intro skill; cases skill <;> simp [Course.all, apart])⟩
  mastered := by
    have works := Nat.add_comm count 20 ▸ works.more 20
    rintro (_ | _ | _ | _ | _) _
    · exact works.mastered .timesTables (by simp [gradually, gradual])
    · exact works.mastered .addingTheCarry (by simp [gradually, gradual])
    · exact works.mastered .withoutCarrying (by simp [gradually, gradual])
    · exact writing_masters.more subject count
    · rw [apart_with]; exact last_masters.more subject count
  anchored := by
    rintro ⟨⟩
    show Anchors subject (known apart .byOneDigit) (steps lastCarries) (20 + count) (each problems) _
    rw [apart_with]
    obtain ⟨masters, tasks_, all⟩ := anchors soFar_mem
    refine ⟨masters.more subject count, tasks_, fun page task way can entry member up => ?_⟩
    obtain ⟨pair, there, uses⟩ := all page task way can entry member up
    exact ⟨pair, there, by unfold waysWith at uses ⊢; rwa [ways_more count (masters.ends pair there)]⟩

/-- With the same questions for the skills that the two DAGs share, the total is lower by at least 514. The new skill costs at most 810 and what is left
of multiplying by one digit at most 192, against at least 1516 for both at once. -/
theorem apart_total {theirs : SmallSkill → Weights Question} {count : Nat} (works : Works gradually theirs count) :
    totalLearning apart (sharing theirs) (20 + count) + 514 ≤ totalLearning gradually theirs (20 + count) := by
  have works : Works gradually theirs (20 + count) := Nat.add_comm count 20 ▸ works.more 20
  have masters := works.mastered .withCarrying (by simp [gradually, gradual])
  rw [before_with] at masters
  have multiplies : Multiplies (theirs .withCarrying) := whole_questions (works.anchored ()).2.1
  have least := later_least multiplies masters
  have writing_ := writing_costs.1
  rw [learning_same subject writing_masters (writing_masters.more subject count)] at writing_
  have last_ := last_costs.1
  rw [learning_same subject last_masters (last_masters.more subject count)] at last_
  show learning subject [] (steps timesTables) _ _ + (learning subject [] (steps addingTheCarry) _ _ + (learning subject (known apart .withoutCarrying) (steps withoutCarrying) _ _ +
      (learning subject [] (steps writingSums) _ writeQuestions + (learning subject (known apart .byOneDigit) (steps lastCarries) _ (each problems) + 0)))) + 514 ≤
    learning subject [] (steps timesTables) _ _ + (learning subject [] (steps addingTheCarry) _ _ + (learning subject (known gradually .withoutCarrying) (steps withoutCarrying) _ _ +
      (learning subject (known gradually .withCarrying) (steps withCarrying) _ _ + 0)))
  rw [apart_without, before_without, apart_with, before_with]
  dsimp only [sharing]
  grind

/-- Writing down sums is better learned as a skill of its own, whichever questions the other DAG uses. -/
theorem apart_better (theirs : SmallSkill → Weights Question) (works : ∃ count, Works gradually theirs count) (mix : Mix tasks) :
    Better mix apart gradually (sharing theirs) theirs := by
  obtain ⟨count, works⟩ := works
  have total_ := apart_total works
  have ours := apart_works works
  have works : Works gradually theirs (20 + count) := Nat.add_comm count 20 ▸ works.more 20
  have masters := works.mastered .withCarrying (by simp [gradually, gradual])
  rw [before_with] at masters
  have multiplies : Multiplies (theirs .withCarrying) := whole_questions (works.anchored ()).2.1
  have heavy := later_load multiplies masters
  have writing_ := writing_costs.2
  rw [load_same subject writing_masters (writing_masters.more subject count)] at writing_
  have last_ := last_costs.2
  rw [load_same subject last_masters (last_masters.more subject count)] at last_
  refine better_of_same ours works (fun entry => ?_) (by grind) ?_ (.inl (by grind)) mix
  · simp only [everything, List.mem_flatMap]
    constructor
    · rintro ⟨skill, _, member⟩
      obtain ⟨rule, rfl⟩ : ∃ rule, entry = .step rule := by
        cases skill <;> obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member <;> exact ⟨rule, rfl⟩
      have there := (apart_rules rule).mp ⟨skill, member⟩
      simp only [inSteps, List.mem_append] at there
      rcases there with ((there | there) | there) | there
      · exact ⟨.timesTables, by simp [gradually, gradual], mem_steps.mpr there⟩
      · exact ⟨.addingTheCarry, by simp [gradually, gradual], mem_steps.mpr there⟩
      · exact ⟨.withoutCarrying, by simp [gradually, gradual], mem_steps.mpr there⟩
      · exact ⟨.withCarrying, by simp [gradually, gradual], mem_steps.mpr there⟩
    · rintro ⟨skill, _, member⟩
      obtain ⟨rule, rfl⟩ : ∃ rule, entry = .step rule := by
        cases skill <;> obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member <;> exact ⟨rule, rfl⟩
      have there : rule ∈ inSteps := by
        have : rule ∈ timesTables ∨ rule ∈ addingTheCarry ∨ rule ∈ withoutCarrying ∨ rule ∈ withCarrying := by
          cases skill
          · exact .inl (mem_steps.mp member)
          · exact .inr (.inl (mem_steps.mp member))
          · exact .inr (.inr (.inl (mem_steps.mp member)))
          · exact .inr (.inr (.inr (mem_steps.mp member)))
        simpa only [inSteps, List.mem_append, or_assoc] using this
      obtain ⟨skill, member⟩ := (apart_rules rule).mpr there
      exact ⟨skill, by cases skill <;> simp [apart], member⟩
  show max (load subject [] (steps timesTables) _ _) (max (load subject [] (steps addingTheCarry) _ _) (max (load subject (known apart .withoutCarrying) (steps withoutCarrying) _ _)
      (max (load subject [] (steps writingSums) _ writeQuestions) (max (load subject (known apart .byOneDigit) (steps lastCarries) _ (each problems)) 0)))) ≤
    max (load subject [] (steps timesTables) _ _) (max (load subject [] (steps addingTheCarry) _ _) (max (load subject (known gradually .withoutCarrying) (steps withoutCarrying) _ _)
      (max (load subject (known gradually .withCarrying) (steps withCarrying) _ _) 0)))
  rw [apart_without, before_without, apart_with, before_with]
  dsimp only [sharing]
  omega

/-! Every edge helps. 35 × 4 can't be done if any one of the three skills before multiplying by one digit is missing. -/

theorem writing_helps : Helps subject (steps (timesTables ++ addingTheCarry ++ withoutCarrying)) (steps writingSums) (steps lastCarries) (each problems) :=
  have suits_ : Suits (timesTables ++ addingTheCarry ++ withoutCarrying ++ writingSums) lastCarries problems := all_suits fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind) (pair := (.multiply (35, ⟨4, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 2 5) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

theorem adding_helps : Helps subject (steps (timesTables ++ withoutCarrying ++ writingSums)) (steps addingTheCarry) (steps lastCarries) (each problems) :=
  have suits_ : Suits (timesTables ++ withoutCarrying ++ writingSums ++ addingTheCarry) lastCarries problems := all_suits fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind) (pair := (.multiply (35, ⟨4, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 2 5) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

theorem easy_helps : Helps subject (steps (timesTables ++ addingTheCarry ++ writingSums)) (steps withoutCarrying) (steps lastCarries) (each problems) :=
  have suits_ : Suits (timesTables ++ addingTheCarry ++ writingSums ++ withoutCarrying) lastCarries problems := all_suits fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind) (pair := (.multiply (35, ⟨4, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 2 5) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

/-- No skill comes between the two. -/
theorem apart_direct {first second : Finer} (edge : (first, second) ∈ [(Finer.writingSums, Finer.byOneDigit), (.addingTheCarry, .byOneDigit),
    (.withoutCarrying, .byOneDigit), (.timesTables, .withoutCarrying)] := by decide) :
    ¬ ∃ middle, apart.dag.before first middle ∧ apart.dag.before middle second := by
  rintro ⟨middle, one, two⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at edge
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases middle <;> simp [apart] at one two

theorem edge_writing : EdgeHelps apart (sharing questions) .writingSums .byOneDigit := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .writingSums .byOneDigit = steps (timesTables ++ addingTheCarry ++ withoutCarrying) by simp [knownWithout, apart, steps_append]]
  exact writing_helps

theorem edge_adding : EdgeHelps apart (sharing questions) .addingTheCarry .byOneDigit := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .addingTheCarry .byOneDigit = steps (timesTables ++ withoutCarrying ++ writingSums) by simp [knownWithout, apart, steps_append]]
  exact adding_helps

theorem edge_easy : EdgeHelps apart (sharing questions) .withoutCarrying .byOneDigit := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .withoutCarrying .byOneDigit = steps (timesTables ++ addingTheCarry ++ writingSums) by simp [knownWithout, apart, steps_append]]
  exact easy_helps

theorem edge_products : EdgeHelps apart (sharing questions) .timesTables .withoutCarrying := by
  refine ⟨⟨.inl ⟨rfl, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .timesTables .withoutCarrying = [] from rfl]
  exact tables_help

#print axioms apart_total
#print axioms apart_better
#print axioms edge_writing
#print axioms edge_adding
#print axioms edge_easy
#print axioms edge_products

end Ink.MultiplyingEffort
