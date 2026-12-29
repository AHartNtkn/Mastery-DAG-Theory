import Subtracting
import FillingEffort
import Comparing

/-! Draft: learning column subtraction in steps has a lower load than learning the same rules at once.

The learner knows the differences up to 18 − 9 first. Then `gradually` teaches subtracting without borrowing, borrowing, and borrowing from
a 0. `atOnce` teaches all of these together. Both teach the same rules, so what they teach costs the same and the work is the same. `split_lighter`
says that the load of what the skills teach is at most 9 in `gradually`, against at least 11, whichever questions the other DAG uses. Neither
number counts what practice has to correct later. `dag-comparison.md` has more about that.

The first skill is practiced on single digits only, such as 7 − 3, and a second column first comes with borrowing. That is enough here, because
no rule is new in the second column.

Every edge of `gradually` helps, because the learner can't do the questions of the later skill without the earlier one. In these DAGs the learner
knows nothing else. `ColumnsDraft.lean` proves the same edges for a learner who also knows what comes before them in `DAG.md`.

The learner always notes whether a ten was borrowed, also when nothing is. One who skipped it at first would have to learn later when to
look for it.

Checking this takes a few minutes. Only `make everything` includes this file. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.SubtractingEffort

open Subtracting Decimal Columns Columns.Mark Mastery

/-- A single difference such as 13 − 8, or a column subtraction. -/
inductive Question where
  | fact (value bottom : Nat)
  | subtract (problem : Problem)

/-- The page and the answer that is wanted. For a column subtraction, the digits of the difference have to be in the answer
row, with nothing on either side of them. -/
def subject : Subject Mark Question where
  page
    | .fact value bottom => [((0, 0), now value), ((0, 4), digit bottom)]
    | .subtract problem => page problem
  right
    | .fact value bottom, page => page.at (0, 6) = some (digit (value - bottom))
    | .subtract problem, page => page.at (0, 3) = none ∧ (List.range (size problem + 1)).all fun column =>
        page.at (site column 3) = if column < size problem then some (digit (digitOf (problem.first - problem.second) column)) else none

theorem finished_right {problem : Problem} {page : Page Mark} (ends : page.at = finished problem) : subject.right (.subtract problem) page = true := by
  simp only [subject, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  refine ⟨rfl, fun column _ => ?_⟩
  split
  · exact answer_right problem ‹_›
  · rw [finished_site]; simp [cell, *]

theorem written {all : List (Step Mark)} (rules : ∀ step ∈ all, Rule step) (problem : Problem) : Written all (page problem) (finished problem) (ruleAt problem) := by
  intro now midway move can
  simp only [moves, List.mem_flatMap, List.mem_map] at can
  obtain ⟨step, member, place, _, act, offers, rfl⟩ := can
  have rule := rules _ member
  obtain ⟨sees, target, mark, rfl, _⟩ := seeing rule
  obtain ⟨seen, _, made⟩ := see_here.mp offers
  have goes : (⟨see sees target mark, place, act⟩ : Move Mark).site = shift place target := by simp [Move.site, made]
  rw [goes]
  refine (fit rule fun look there => ?_).2.symm
  have here := seen look there
  obtain ⟨far, mark⟩ := look
  cases mark with
  | some mark => exact midway.right _ _ here
  | none =>
    exfalso; clear seen here made goes offers midway
    rcases rule with same | ⟨_, same⟩ | ⟨_, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ <;>
      obtain ⟨sees, _, _⟩ := see_inj.mp same <;> rw [sees] at there <;> simp at there

/-! Learning all the rules at once, after the differences. -/

def rest : List (Step Mark) := withoutBorrowing ++ borrowing ++ borrowingFromZero

theorem rest_same (step : Step Mark) : step ∈ differences ++ rest ↔ step ∈ inSteps := by simp [inSteps, rest, or_assoc]

/-- The rules that are new for a learner who knows only the differences. -/
abbrev new : List (Step Mark) := untaught differences rest

theorem mem_new {step : Step Mark} (member : step ∈ inSteps) (other : ∀ value bottom, step ≠ difference value bottom) : step ∈ new := by
  have : step ∉ differences := fun there => by
    obtain ⟨bottom, _, there⟩ := List.mem_flatMap.mp there
    obtain ⟨answer, _, rfl⟩ := List.mem_map.mp there
    exact other _ _ rfl
  exact mem_untaught.mpr ⟨(List.mem_append.mp ((rest_same step).mpr member)).resolve_left this, this⟩

/-- Only column subtractions, of any size. -/
def Subtracts (weights : Weights Question) : Prop := ∀ pair ∈ weights, ∃ problem, pair.1 = .subtract problem

/-! The load of learning everything at once. -/

theorem borrowed_from {problem : Problem} : ∀ {column : Nat}, borrowed problem column = 1 → ∃ first < column, borrowed problem first = 0 ∧ borrowed problem (first + 1) = 1
  | 0, one => by cases one
  | column + 1, one => by
    rcases borrowed_le problem column with none_ | before
    · exact ⟨column, by omega, none_, one⟩
    · obtain ⟨first, less, found⟩ := borrowed_from before; exact ⟨first, by omega, found⟩

/-- The borrowing comes to an end. -/
theorem borrowed_until {problem : Problem} : ∀ (count column : Nat), size problem - column = count → column ≤ size problem → borrowed problem column = 1 →
    ∃ last, column ≤ last ∧ last < size problem ∧ borrowed problem last = 1 ∧ borrowed problem (last + 1) = 0
  | 0, column, same, few, one => by obtain rfl : column = size problem := by omega
                                    rw [borrowed_last] at one; cases one
  | count + 1, column, same, few, one => by
    rcases borrowed_le problem (column + 1) with none_ | more
    · exact ⟨column, Nat.le_refl _, by omega, one, none_⟩
    · obtain ⟨last, less, found⟩ := borrowed_until count (column + 1) (by omega) (by omega) more
      exact ⟨last, by omega, found⟩

/-- Whatever the learner does first, they have to think of at least 11 things at once in a question where a ten is borrowed from a 0, when all the
rules are new. Some question must have this, because the rule for it has to come up. -/
theorem rest_load {count : Nat} {weights : Weights Question} (subtracts : Subtracts weights) (masters : Masters subject (steps differences) (steps rest) count weights) :
    11 ≤ load subject (steps differences) (steps rest) count weights := by
  obtain ⟨pair, there, uses⟩ := masters.used (.step fromZero) (mem_steps.mpr (by decide +kernel))
  refine load_least subject pair there fun way here => ?_
  rw [fresh_steps, ← steps_append]
  rw [← steps_append] at uses here
  obtain ⟨problem, same⟩ := subtracts pair there
  have ends := masters.ends pair there
  rw [← steps_append] at ends
  rw [same] at uses here ends ⊢
  have rules : ∀ step ∈ differences ++ rest, Rule step := fun step member => inSteps_rule step ((rest_same step).mp member)
  have done := fills rules fun _ due => (rest_same _).mpr (all_enough (problem := problem) _ due)
  have writes := written rules problem
  obtain ⟨other, found⟩ := List.exists_mem_of_ne_nil _ uses
  obtain ⟨found, used⟩ := List.mem_filter.mp found
  rw [comes_steps] at used
  obtain ⟨move, moved, step⟩ := List.any_eq_true.mp used
  obtain ⟨due, rule⟩ := fills_only done writes done.begin (mem_ways found).1 move moved
  rw [decide_eq_true_eq] at step
  rw [step] at rule
  -- the column with the 0
  obtain ⟨column, few, one, zero⟩ : ∃ column < size problem, borrowed problem column = 1 ∧ top problem column = 0 := by
    generalize move.site = place at *
    obtain ⟨x, y⟩ := place
    obtain ⟨column, rfl, here⟩ := mem_blanks.mp due
    change _ = ruleAt problem (site column y) at rule
    rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
    · cases column with
      | zero => rw [rule_first] at rule; simp [firstLent, fromZero, see_inj] at rule
      | succ column => rw [rule_lent] at rule; split at rule <;> simp [lend, lendNine, fromZero, see_inj] at rule
    · rw [rule_left] at rule
      have := borrowed_le problem column
      split at rule
      · simp [keep, fromZero, see_inj] at rule
      · split at rule
        · exact ⟨column, few, by omega, ‹_›⟩
        · simp [oneLess, fromZero, see_inj] at rule
    · rw [rule_now] at rule; split at rule <;> simp [take, takeNine, fromZero, see_inj] at rule
    · rw [rule_answer] at rule; simp [difference, fromZero, see_inj] at rule
  obtain ⟨first, less, none_, start⟩ := borrowed_from one
  obtain ⟨last, later, inside, still, stop⟩ := borrowed_until _ column rfl (Nat.le_of_lt few) one
  have top_ : top problem last ≠ 0 := fun gone => by rw [borrowed_zero ⟨still, gone⟩] at stop; cases stop
  have short : top problem first < bottom problem first := by
    have := borrowed_next (problem := problem) (column := first) (by omega)
    rw [start, none_] at this; split at this <;> omega
  have enough_ : ¬ top problem last - 1 < bottom problem last := by
    have := borrowed_next (problem := problem) (column := last) (by omega)
    rw [stop, still] at this; split at this <;> omega
  let used_ : List (Step Mark) := [firstLent, keep (top problem first), lend (top problem first) (bottom problem first), take (top problem first) 1, fromZero, lendNine, takeNine,
    oneLess (top problem last - 1), lend (top problem last - 1) (bottom problem last), take (top problem last - 1) 0]
  have places : ∀ step ∈ used_, ∃ place ∈ blanks problem, ruleAt problem place = step := by
    intro step member
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨site 0 (-1), blank_site.mpr (by simp), rule_first⟩
    · exact ⟨site first (-2), blank_site.mpr (by simp; omega), by rw [rule_left, ite_eq_left none_]⟩
    · exact ⟨site (first + 1) (-1), blank_site.mpr (by simp; omega), by rw [rule_lent, ite_eq_right (by omega), none_]; rfl⟩
    · exact ⟨site first (-3), blank_site.mpr (by simp; omega), by rw [rule_now, ite_eq_right (by omega), none_, start]; rfl⟩
    · exact ⟨site column (-2), blank_site.mpr (by simp; omega), by rw [rule_left, ite_eq_right (by omega), ite_eq_left zero]⟩
    · exact ⟨site (column + 1) (-1), blank_site.mpr (by simp; omega), by rw [rule_lent, ite_eq_left ⟨one, zero⟩]⟩
    · exact ⟨site column (-3), blank_site.mpr (by simp; omega), by rw [rule_now, ite_eq_left ⟨one, zero⟩]⟩
    · exact ⟨site last (-2), blank_site.mpr (by simp; omega), by rw [rule_left, ite_eq_right (by omega), ite_eq_right top_]⟩
    · exact ⟨site (last + 1) (-1), blank_site.mpr (by simp; omega), by rw [rule_lent, ite_eq_right (by omega), still]⟩
    · exact ⟨site last (-3), blank_site.mpr (by simp; omega), by rw [rule_now, ite_eq_right (by omega), still, stop]⟩
  have distinct : used_.Nodup := by
    simp [used_, firstLent, keep, lend, take, fromZero, lendNine, takeNine, oneLess, see_inj]; omega
  refine peak_least (some_ := used_) distinct (fun step member => ?_) (fun step member => ?_) (fun step member => ?_) (by simp [used_])
  · obtain ⟨place, due, rfl⟩ := places step member
    refine mem_new (all_enough _ due) fun value low same => ?_
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [same] at member
    simp [firstLent, keep, lend, take, fromZero, lendNine, takeNine, oneLess, difference, see_inj] at member
  · exact parts_pos done writes (List.mem_append_right _ (mem_untaught.mp member).1)
  · obtain ⟨place, due, rfl⟩ := places step member
    obtain ⟨move, moved, _, same⟩ := filled done writes due done.begin ((done.listed place).mp due).1 (full_of_ways ends here)
    exact ⟨move, moved, same⟩

/-! The questions for the split skills. -/

def subtracting (numbers : Nat × Nat) : Option Problem := if less : numbers.2 ≤ numbers.1 then some (shortest ⟨numbers, less⟩) else none

/-- 7 − 3 and all others with single digits. -/
def easy : List Problem := (List.range 10).flatMap fun top => (List.range (top + 1)).filterMap fun bottom => subtracting (top, bottom)

/-- 33 − 08 and others like it: a ten is borrowed for every pair of digits that needs it, and from every digit but 0. -/
def borrows : List Problem := (List.range 10).flatMap fun bottom => (List.range bottom).filterMap fun top => subtracting (10 * (1 + (top * 7 + bottom) % 9) + top, bottom)

/-- 403 − 105 and nine others that borrow from the 0. -/
def zeros : List Problem := (List.range 10).filterMap fun middle => subtracting (403, 105 + 10 * middle)

def problems : List Problem := easy ++ borrows ++ zeros

def facts : Weights Question := (List.range 10).flatMap fun bottom => (List.range 10).map fun answer => (.fact (bottom + answer) bottom, 1)
def each (problems : List Problem) : Weights Question := problems.map fun problem => (.subtract problem, 1)

/-! Mastering the skills on these questions. -/

theorem mem_each {problems : List Problem} {pair : Question × Rat} (member : pair ∈ each problems) : ∃ problem ∈ problems, pair = (.subtract problem, 1) := by
  obtain ⟨problem, there, rfl⟩ := List.mem_map.mp member; exact ⟨problem, there, rfl⟩

def finals : Question → Site → Option Mark | .subtract problem => finished problem | _ => fun _ => none
def placesOf : Question → List Site | .subtract problem => blanks problem | _ => []
def writers : Question → Site → Step Mark | .subtract problem => ruleAt problem | _ => fun _ => firstLent

/-- The rule for some place in one of these questions. -/
def Comes (problems : List Problem) (step : Step Mark) : Prop := ∃ problem ∈ problems, ∃ place ∈ blanks problem, ruleAt problem place = step

instance (problems : List Problem) (step : Step Mark) : Decidable (Comes problems step) := inferInstanceAs (Decidable (∃ problem ∈ problems, _))

/-- The skill has every rule that can come up in these questions, and each of its rules does. -/
structure Suits (known skill : List (Step Mark)) (problems : List Problem) : Prop where
  sub : ∀ step ∈ known ++ skill, step ∈ inSteps
  enough : ∀ problem ∈ problems, ∀ place ∈ blanks problem, ruleAt problem place ∈ known ++ skill
  comes : ∀ step ∈ skill, Comes problems step
  few : ∀ problem ∈ problems, (blanks problem).length ≤ 20

section Suits

variable {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems)
include suits

theorem Suits.completes : ∀ problem ∈ problems, Completes (known ++ skill) (page problem) (finished problem) (blanks problem) :=
  fun problem member => fills (fun step there => inSteps_rule step (suits.sub step there)) (suits.enough problem member)
theorem Suits.written : ∀ problem ∈ problems, Written (known ++ skill) (page problem) (finished problem) (ruleAt problem) :=
  fun problem _ => SubtractingEffort.written (fun step there => inSteps_rule step (suits.sub step there)) problem

theorem Suits.masters : Masters subject (steps known) (steps skill) 20 (each problems) := by
  refine .of_filled subject (finished := finals) (places := placesOf) (writer := writers) ?_ ?_ ?_ ?_ ?_ ?_
  · intro pair member; obtain ⟨_, _, rfl⟩ := mem_each member; exact (by decide : (0 : Rat) < 1)
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.completes _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.written _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact fun _ => finished_right
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.few _ there
  · intro step member
    obtain ⟨problem, there, place, due, same⟩ := suits.comes step member
    exact ⟨(.subtract problem, 1), List.mem_map.mpr ⟨problem, there, rfl⟩, place, due, same⟩

end Suits

section Loads

variable {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems) (fresh_ : untaught known skill = skill)
include suits fresh_

theorem Suits.load_most {news parts : Nat} (some_ : 0 < parts) (small : ∀ step ∈ skill, step.parts ≤ parts) (few : ∀ problem ∈ problems, ((blanks problem).map fun place => if ruleAt problem place ∈ skill then 1 else 0).sum ≤ news) :
    load subject (steps known) (steps skill) 20 (each problems) ≤ news + parts := by
  refine load_le subject fun pair member way can => ?_
  obtain ⟨problem, there, rfl⟩ := mem_each member
  have done := suits.completes problem there
  rw [fresh_]
  refine peak_adds done (suits.written problem there) some_ (fresh_ ▸ small) (fresh_ ▸ nodup_untaught _ _) done.begin can ?_
  exact Nat.le_trans (Nat.le_of_eq (done.left_all _)) (few problem there)

end Loads

/-! The differences. -/

/-- The finished page of a difference. -/
def single : Question → Page Mark
  | .fact value bottom => ((0, 6), digit (value - bottom)) :: subject.page (.fact value bottom)
  | .subtract problem => page problem

/-- The learner gets this question right with the differences alone, and the load is at most 8. -/
def Simple (question : Question) : Prop :=
  Checked subject [] (steps differences) 20 single question ∧ ∀ way ∈ ways (few subject single ([] ++ steps differences) question) 20 (subject.start question),
    peak (few subject single (fresh [] (steps differences)) question)
      (timeline (few subject single ([] ++ steps differences) question) [] (subject.start question) way.1) ≤ 8

instance (question : Question) : Decidable (Simple question) := inferInstanceAs (Decidable (_ ∧ _))

theorem facts_simple : ∀ pair ∈ facts, Simple pair.1 := by decide +kernel
theorem facts_masters : Masters subject [] (steps differences) 20 facts :=
  .of subject (by decide +kernel) (fun pair member => (facts_simple pair member).1) (by decide +kernel)

theorem facts_load : load subject [] (steps differences) 20 facts ≤ 8 :=
  load_most subject (Known.of subject fun pair member => (facts_simple pair member).1) fun pair member way here => (facts_simple pair member).2 way here

/-! Subtracting without borrowing, and then borrowing. -/

/-- No other rules come up. -/
theorem easy_simple : ∀ problem ∈ easy, ∀ place ∈ blanks problem, ruleAt problem place ∉ borrowing ++ borrowingFromZero := by decide +kernel

theorem easy_suits : Suits differences withoutBorrowing easy where
  sub step member := by simp only [inSteps, List.mem_append] at member ⊢; exact .inl (.inl member)
  enough problem member place due := by
    have := all_enough place due
    rw [inSteps, List.append_assoc] at this
    exact (List.mem_append.mp this).resolve_right (easy_simple problem member place due)
  comes := by decide +kernel
  few := by decide +kernel
theorem easy_news : ∀ problem ∈ easy, ((blanks problem).map fun place => if ruleAt problem place ∈ withoutBorrowing then 1 else 0).sum ≤ 4 := by decide +kernel
theorem easy_fresh : untaught differences withoutBorrowing = withoutBorrowing := by decide +kernel

theorem borrows_news : ∀ problem ∈ borrows, ((blanks problem).map fun place => if ruleAt problem place ∈ borrowing then 1 else 0).sum ≤ 3 := by decide +kernel
theorem borrows_fresh : untaught (differences ++ withoutBorrowing) borrowing = borrowing := by decide +kernel

/-- The rules for borrowing from a 0 never come up. -/
theorem borrows_simple : ∀ problem ∈ borrows, ∀ place ∈ blanks problem, ruleAt problem place ∉ borrowingFromZero := by decide +kernel

theorem borrows_suits : Suits (differences ++ withoutBorrowing) borrowing borrows where
  sub step member := by simp only [inSteps, List.mem_append] at member ⊢; exact .inl member
  enough problem member place due := (List.mem_append.mp (all_enough place due)).resolve_right (borrows_simple problem member place due)
  comes := by decide +kernel
  few := by decide +kernel

/-! All the questions together, for a skill that completes the rules. -/

theorem difference_comes : ∀ bottom_ < 10, ∀ answer < 10, ∃ problem ∈ easy ++ borrows, taken problem 0 = bottom_ + answer ∧ bottom problem 0 = bottom_ := by decide +kernel
theorem zero_comes : ∀ step ∈ borrowingFromZero, Comes zeros step := by decide +kernel

theorem all_come : ∀ step ∈ inSteps, Comes problems step := by
  intro step member
  simp only [inSteps, List.mem_append] at member
  rcases member with ((member | member) | member) | member
  · obtain ⟨bottom_, few, member⟩ := List.mem_flatMap.mp member
    obtain ⟨answer, few_, rfl⟩ := List.mem_map.mp member
    obtain ⟨problem, there, value, same⟩ := difference_comes _ (List.mem_range.mp few) _ (List.mem_range.mp few_)
    exact ⟨problem, List.mem_append_left _ there, site 0 3, blank_site.mpr (.inr ⟨by simp, size_pos _⟩), by rw [rule_answer, value, same]⟩
  · obtain ⟨problem, there, more⟩ := easy_suits.comes step member
    exact ⟨problem, by simp [problems, there], more⟩
  · obtain ⟨problem, there, more⟩ := borrows_suits.comes step member
    exact ⟨problem, by simp [problems, there], more⟩
  · obtain ⟨problem, there, more⟩ := zero_comes step member
    exact ⟨problem, by simp [problems, there], more⟩
theorem few_blanks : ∀ problem ∈ problems, (blanks problem).length ≤ 20 := by decide +kernel

theorem all_suits {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) : Suits known skill problems where
  sub step := (same step).mp
  enough _ _ place due := (same _).mpr (all_enough place due)
  comes step member := all_come step ((same step).mp (List.mem_append_right _ member))
  few := few_blanks

/-- What comes before borrowing from a 0, in the order of the DAG. -/
def earlier : List (Step Mark) := differences ++ (withoutBorrowing ++ borrowing)

theorem earlier_same (step : Step Mark) : step ∈ earlier ++ borrowingFromZero ↔ step ∈ inSteps := by simp [earlier, inSteps, or_assoc]
theorem earlier_fresh : untaught earlier borrowingFromZero = borrowingFromZero := by decide +kernel
theorem zero_news : ∀ problem ∈ problems, ((blanks problem).map fun place => if ruleAt problem place ∈ borrowingFromZero then 1 else 0).sum ≤ 3 := by decide +kernel

theorem zero_load : load subject (steps earlier) (steps borrowingFromZero) 20 (each problems) ≤ 6 :=
  (all_suits earlier_same).load_most earlier_fresh (parts := 3) (by decide) (by decide +kernel) zero_news

theorem easy_load : load subject (steps differences) (steps withoutBorrowing) 20 (each easy) ≤ 9 :=
  easy_suits.load_most easy_fresh (parts := 5) (by decide) (by decide +kernel) easy_news

theorem borrows_load : load subject (steps (differences ++ withoutBorrowing)) (steps borrowing) 20 (each borrows) ≤ 8 :=
  borrows_suits.load_most borrows_fresh (parts := 5) (by decide) (by decide +kernel) borrows_news

/-! Comparing the DAGs. -/

/-- The task is to subtract a number of any length from one that is at least as large. -/
def subtraction (_ : Unit) : Contracts.Task Numbers Nat := ⟨⟨⟨(0, 0), by decide⟩⟩, fun numbers answer => answer = numbers.val.1 - numbers.val.2, fun _ => ⟨_, rfl⟩⟩

/-- The question gives two numbers and the answer is one. -/
def content : Content (fun _ : Unit => Numbers) (fun _ => Nat) where
  Kind := Unit
  Value _ := Nat
  question _ numbers := [⟨(), numbers.val.1⟩, ⟨(), numbers.val.2⟩]
  answer _ rest := [⟨(), rest⟩]

def tasks : Unit → Question → Prop := fun _ question => ∃ problem, question = .subtract problem

/-- The numbers go under each other, left of the minus sign, and the answer goes in row 3. -/
def sheet : Sheet Mark where
  sign := some ({ first := (0, 0) }, minus)
  value index := { first := (-1, index), step := (-1, 0) }
  answer index := { first := if index = 0 then (-1, 3) else (0, 3), step := (-1, 0) }

theorem drawn (problem : Problem) (site : Site) : (page problem).at site =
    (sheet.page problem.places [(List.range problem.places).map fun place => digit (digitOf problem.first place), (List.range problem.places).map fun place => digit (digitOf problem.second place)]).at site := by
  obtain ⟨x, y⟩ := site
  rw [at_two_rows digit rfl (fun _ => rfl) fun _ => rfl]
  by_cases left : x < 0
  · rw [site_of left y, given_at, ite_eq_right (show ¬ (x = 0 ∧ y = 0) by omega)]
    unfold cell top bottom size
    grind
  · rw [page_right problem x y (by omega)]
    unfold finished
    grind

abbrev written_ : ∀ kind : content.Kind, Notation Mark (content.Value kind) := fun _ => padded digit fun same => by injection same

theorem fits_iff {numbers : Numbers} {room : Nat} : Fits written_ room (content.question () numbers) ↔ width numbers.val.1 ≤ room ∧ width numbers.val.2 ≤ room := by
  have least : ∀ number : Nat, (written_ ()).least number = width number := padded_least digit (fun same => by injection same)
  refine ⟨fun fits => ⟨least _ ▸ fits _ (.head _), least _ ▸ fits _ (.tail _ (.head _))⟩, fun ⟨one, two⟩ value member => ?_⟩
  cases member with
  | head => exact Nat.le_trans (Nat.le_of_eq (least _)) one
  | tail _ member => cases member with
    | head => exact Nat.le_trans (Nat.le_of_eq (least _)) two
    | tail _ member => cases member

theorem shorter {one other room : Nat} (less : other ≤ one) (fits : width one ≤ room) : width other ≤ room :=
  width_le (Nat.lt_of_lt_of_le (width_pos _) fits) (Nat.lt_of_le_of_lt less (Nat.lt_of_lt_of_le (lt_width one) (Nat.pow_le_pow_right (by decide) fits)))

theorem written_two {numbers : Numbers} {room : Nat} (enough : width numbers.val.1 ≤ room ∧ width numbers.val.2 ≤ room) : write written_ room (content.question () numbers) =
    [(List.range room).map fun place => digit (digitOf numbers.val.1 place), (List.range room).map fun place => digit (digitOf numbers.val.2 place)] := by
  have each : ∀ number : Nat, width number ≤ room → (written_ ()).writes room number = (List.range room).map fun place => digit (digitOf number place) := fun _ => padded_writes digit (fun same => by injection same)
  exact congr (congrArg List.cons (each _ enough.1)) (congrArg (· :: []) (each _ enough.2))

/-- The numbers are written with as many digits as there is room for, and so is the answer. -/
def asks : Asks subtraction content subject tasks where
  style := written_
  sheet _ := sheet
  ask _ numbers room fits := .subtract ⟨numbers.val.1, numbers.val.2, numbers.property, room, (fits_iff.mp fits).1⟩
  every _ question := ⟨fun ⟨problem, same⟩ => ⟨⟨(problem.first, problem.second), problem.less⟩, problem.places, fits_iff.mpr ⟨problem.fits, shorter problem.less problem.fits⟩, same⟩,
    fun ⟨_, _, _, same⟩ => ⟨_, same⟩⟩
  drawn _ numbers room fits site := by
    rw [written_two (fits_iff.mp fits)]; exact drawn ⟨numbers.val.1, numbers.val.2, numbers.property, room, (fits_iff.mp fits).1⟩ site
  apart _ _ room _ := two_rows_apart (fun _ => rfl) (fun _ => rfl) room _
  right _ numbers room fits last fine := by
    simp only [subject, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fine
    obtain ⟨after, fine⟩ := fine
    have enough := shorter (Nat.sub_le numbers.val.1 numbers.val.2) (fits_iff.mp fits).1
    have positive := width_pos (numbers.val.1 - numbers.val.2)
    refine ⟨_, rfl, Sheet.shows_one written_ (places := room) (Nat.le_trans (Nat.le_of_eq (padded_least digit (fun same => by injection same) _)) enough)
      ⟨?_, reads_padded enough (fun place => by simp only [sheet, Track.at, Place.site]; ext <;> simp; omega) fun column few => fine column (Nat.lt_succ_of_le few),
        fun place _ => ?_, by decide, fun _ mark here => ?_⟩ (by simpa [sheet, Track.at, Place.site] using after)⟩
    · intro none_
      rw [show (written_ ()).writes room (numbers.val.1 - numbers.val.2) = _ from padded_writes digit (fun same => by injection same) enough] at none_
      have := congrArg List.length none_
      simp at this; omega
    · rw [written_two (fits_iff.mp fits)]
      exact two_rows_blank digit rfl (fun _ => rfl) (fun _ => rfl) (fun index place => by simp only [sheet, Track.at, Place.site]; try split <;> simp) 0 place
    · rw [show (sheet.answer 0).front room = (0, 3) by simp [sheet, Track.front, Place.site], after] at here; cases here

theorem usually (numbers : Numbers) : asks.usually () numbers = .subtract ⟨numbers.val.1, numbers.val.2, numbers.property, width numbers.val.1, Nat.le_refl _⟩ :=
  asks.usually_is (fits_iff.mpr ⟨Nat.le_refl _, shorter numbers.property (Nat.le_refl _)⟩) fun _ fits => (fits_iff.mp fits).1

inductive Skill where
  | differences
  | withoutBorrowing
  | borrowing
  | borrowingFromZero
deriving DecidableEq

def Skill.place : Skill → Nat | .differences => 0 | .withoutBorrowing => 1 | .borrowing => 2 | .borrowingFromZero => 3

/-- Differences, subtracting without borrowing, borrowing, and borrowing from a 0, each after the one before. -/
def gradually : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.differences, .withoutBorrowing, .borrowing, .borrowingFromZero]
    nodup := by decide
    before := fun one other => one.place < other.place
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; simp
    trans := by intro one other third; exact Nat.lt_trans }
  part := fun | .differences => steps Subtracting.differences | .withoutBorrowing => steps Subtracting.withoutBorrowing | .borrowing => steps Subtracting.borrowing | .borrowingFromZero => steps Subtracting.borrowingFromZero
  anchor _ := .borrowingFromZero
  taught _ := by simp

inductive Large where
  | differences
  | subtracting
deriving DecidableEq

/-- Differences, and then all the rules for subtracting at once. -/
def atOnce : Course (learner subject tasks) Large where
  dag := {
    vertices := [.differences, .subtracting]
    nodup := by decide
    before := fun one other => one = .differences ∧ other = .subtracting
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; cases same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; cases same }
  part := fun | .differences => steps Subtracting.differences | .subtracting => steps rest
  anchor _ := .subtracting
  taught _ := by simp

instance (first second : Skill) : Decidable (gradually.dag.before first second) := inferInstanceAs (Decidable (first.place < second.place))
instance (first second : Large) : Decidable (atOnce.dag.before first second) := inferInstanceAs (Decidable (first = .differences ∧ second = .subtracting))

/-- The questions of each skill. -/
def questions : Skill → Weights Question
  | .differences => facts
  | .withoutBorrowing => each easy
  | .borrowing => each borrows
  | .borrowingFromZero => each problems

theorem solved (problem : Problem) :
    EndsRight (steps inSteps) (subject.right (.subtract problem)) (blanks problem).length (subject.start (.subtract problem)) :=
  ends_of_over (all_fill problem).over_within fun _ reaches over => finished_right ((all_fill problem).ends reaches over)

theorem before_zero : known gradually .borrowingFromZero = steps earlier := by
  show steps differences ++ (steps withoutBorrowing ++ (steps borrowing ++ [])) = _; rw [List.append_nil, earlier, steps_append, steps_append]
theorem before_borrowing : known gradually .borrowing = steps (differences ++ withoutBorrowing) := by
  show steps differences ++ (steps withoutBorrowing ++ []) = _; rw [List.append_nil, steps_append]
theorem before_without : known gradually .withoutBorrowing = steps differences := List.append_nil _
theorem before_all : known atOnce .subtracting = steps differences := List.append_nil _

/-- A skill that is mastered on all these questions with all the rules puts them together. -/
theorem anchors {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) :
    Anchors subject (steps known) (steps skill) 20 (each problems) fun page => ∃ question, tasks () question ∧ page = subject.page question := by
  have suits := all_suits same
  refine ⟨suits.masters, fun pair member => ?_, fun _ _ _ _ entry member _ => ?_⟩
  · obtain ⟨problem, _, rfl⟩ := mem_each member; exact ⟨_, ⟨problem, rfl⟩, rfl⟩
  · rw [← steps_append] at member ⊢
    obtain ⟨step, known_, rfl⟩ := List.mem_map.mp member
    obtain ⟨problem, there, place, due, writes⟩ := all_come step ((same _).mp known_)
    have listed : (.subtract problem, 1) ∈ each problems := List.mem_map.mpr ⟨problem, there, rfl⟩
    exact ⟨_, listed, writes ▸ comes_up subject (suits.completes problem there) (suits.written problem there) (steps_append ▸ suits.masters.ends _ listed) due⟩

theorem gradually_works : Works gradually questions 20 where
  covers := by
    have solves : ∀ {skills : Skill → Prop}, (∀ skill, skills skill) → gradually.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved problem⟩
      simp only [inSteps, steps_append, List.mem_append]
      constructor
      · rintro (((member | member) | member) | member)
        · exact ⟨.differences, every _, member⟩
        · exact ⟨.withoutBorrowing, every _, member⟩
        · exact ⟨.borrowing, every _, member⟩
        · exact ⟨.borrowingFromZero, every _, member⟩
      · rintro ⟨_ | _ | _ | _, _, member⟩
        · exact .inl (.inl (.inl member))
        · exact .inl (.inl (.inr member))
        · exact .inl (.inr member)
        · exact .inr member
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, gradually, Skill.place]), solves (by intro skill; cases skill <;> simp [Course.all, gradually])⟩
  mastered := by
    rintro (_ | _ | _ | _) _
    · exact facts_masters
    · rw [before_without]; exact easy_suits.masters
    · rw [before_borrowing]; exact borrows_suits.masters
    · rw [before_zero]; exact (all_suits earlier_same).masters
  anchored := by rintro ⟨⟩; show Anchors subject (known gradually .borrowingFromZero) (steps borrowingFromZero) 20 (each problems) _; rw [before_zero]; exact anchors earlier_same

/-- Both DAGs teach the same rules, so these cost the same. -/
theorem same_cost : totalLearning gradually = 1323 ∧ totalLearning atOnce = 1323 := by decide +kernel

theorem gradually_load : loadOfTaught gradually questions 20 ≤ 9 := by
  refine highest_le_of fun value member => ?_
  obtain ⟨skill, _, rfl⟩ := List.mem_map.mp member
  cases skill with
  | differences => exact Nat.le_trans facts_load (by decide)
  | withoutBorrowing => rw [before_without]; exact easy_load
  | borrowing => rw [before_borrowing]; exact Nat.le_trans borrows_load (by decide)
  | borrowingFromZero => rw [before_zero]; exact Nat.le_trans zero_load (by decide)

/-- Questions that look like a column subtraction are one. -/
theorem whole_questions {weights : Weights Question} (tasks_ : ∀ pair ∈ weights, ∃ question, tasks () question ∧ subject.page pair.1 = subject.page question) :
    Subtracts weights := by
  intro pair member
  obtain ⟨_, ⟨problem, rfl⟩, same⟩ := tasks_ pair member
  have here : ((0, 0), minus) ∈ subject.page pair.1 := by
    rw [same]; exact Page.mem_of_at (by show (page problem).at (0, 0) = _; rw [page_right problem 0 0 (by decide)]; simp [finished])
  cases question : pair.1 with
  | fact value bottom => rw [question] at here; simp [subject] at here
  | subtract other => exact ⟨other, rfl⟩

/-- Learning the same rules at once, on any questions, has a load of at least 11. -/
theorem whole_load {theirs : Large → Weights Question} {count : Nat} (works : Works atOnce theirs count) : 11 ≤ loadOfTaught atOnce theirs count := by
  have masters := works.mastered .subtracting (by simp [atOnce])
  rw [before_all] at masters
  refine le_highest (List.mem_map.mpr ⟨.subtracting, by simp [atOnce], rfl⟩) ?_
  rw [before_all]; exact rest_load (whole_questions (works.anchored ()).2.1) masters

/-- The other DAG can be learned, for example on the same questions. -/
def sameQuestions : Large → Weights Question
  | .differences => facts
  | .subtracting => each problems

theorem other_works : Works atOnce sameQuestions 20 where
  covers := by
    have solves : ∀ {skills : Large → Prop}, (∀ skill, skills skill) → atOnce.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved problem⟩
      have same : entry ∈ steps inSteps ↔ entry ∈ steps differences ∨ entry ∈ steps rest := by
        rw [← List.mem_append, ← steps_append]; simp only [steps, List.mem_map, rest_same]
      rw [same]
      constructor
      · rintro (member | member)
        · exact ⟨.differences, every _, member⟩
        · exact ⟨.subtracting, every _, member⟩
      · rintro ⟨_ | _, _, member⟩
        · exact .inl member
        · exact .inr member
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, atOnce]), solves (by intro skill; cases skill <;> simp [Course.all, atOnce])⟩
  mastered := by
    rintro (_ | _) _
    · exact facts_masters
    · rw [before_all]; exact (all_suits rest_same).masters
  anchored := by rintro ⟨⟩; show Anchors subject (known atOnce .subtracting) (steps rest) 20 (each problems) _; rw [before_all]; exact anchors rest_same

/-- Splitting the skill keeps the load of what the skills teach lower than learning the same rules at once, whichever questions the other DAG uses:
at most 9 against at least 11. Both cost the same to learn, apart from what is new again. -/
theorem split_lighter {theirs : Large → Weights Question} {count : Nat} (works : Works atOnce theirs count) :
    loadOfTaught gradually questions 20 < loadOfTaught atOnce theirs count ∧ totalLearning gradually = totalLearning atOnce :=
  ⟨Nat.lt_of_le_of_lt gradually_load (Nat.lt_of_lt_of_le (by decide) (whole_load works)), same_cost.1.trans same_cost.2.symm⟩

/-! Every edge of `gradually` helps, because the learner can't do without the skill before. -/

/-- 0 − 0 can't be finished without the differences. -/
theorem differences_help : Helps subject (steps []) (steps differences) (steps withoutBorrowing) (each easy) :=
  helps_of_wrong subject easy_suits.masters (pair := (.subtract (shortest ⟨(0, 0), by decide⟩), 1)) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (easy_suits.completes _ (by decide +kernel)) (easy_suits.written _ (by decide +kernel)) (place := site 0 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 20 0) (by decide +kernel) (by decide +kernel)

/-- Without subtracting without borrowing, the learner doesn't know how to start 20 − 1. -/
theorem without_helps : Helps subject (steps differences) (steps withoutBorrowing) (steps borrowing) (each borrows) :=
  helps_of_wrong subject borrows_suits.masters (pair := (.subtract (shortest ⟨(20, 1), by decide⟩), 1)) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (borrows_suits.completes _ (by decide +kernel)) (borrows_suits.written _ (by decide +kernel)) (place := site 1 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 20 0) (by decide +kernel) (by decide +kernel)

theorem every_suits : Suits (differences ++ withoutBorrowing ++ borrowing) borrowingFromZero problems := all_suits fun step => by simp [inSteps, or_assoc]

/-- 403 − 105 can't be done without borrowing, also when the learner knows how to borrow from a 0. -/
theorem borrowing_helps : Helps subject (steps (differences ++ withoutBorrowing)) (steps borrowing) (steps borrowingFromZero) (each problems) :=
  helps_of_wrong subject every_suits.masters (pair := (.subtract (shortest ⟨(403, 105), by decide⟩), 1)) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (every_suits.completes _ (by decide +kernel)) (every_suits.written _ (by decide +kernel)) (place := site 2 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 20 0) (by decide +kernel) (by decide +kernel)

theorem edge_differences : EdgeHelps gradually questions .differences .withoutBorrowing :=
  ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, differences_help⟩

theorem edge_without : EdgeHelps gradually questions .withoutBorrowing .borrowing := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  rw [show knownWithout gradually .withoutBorrowing .borrowing = steps differences from List.append_nil _]
  exact without_helps

theorem edge_borrowing : EdgeHelps gradually questions .borrowing .borrowingFromZero := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  rw [show knownWithout gradually .borrowing .borrowingFromZero = steps (differences ++ withoutBorrowing) from
    (congrArg (steps differences ++ ·) (List.append_nil _)).trans steps_append.symm]
  exact borrowing_helps


end Ink.SubtractingEffort
