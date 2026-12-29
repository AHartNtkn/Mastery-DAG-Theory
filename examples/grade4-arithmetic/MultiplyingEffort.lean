import Multiplying
import FillingEffort
import Comparing

/-! Draft: splitting “multiplying by one digit” into smaller skills, against teaching the same rules at once.

This compares `gradual` with `whole` from `Multiplying.lean`. They teach the same rules, so what they teach costs the same, 2885, and the work is
the same. `split_no_heavier` says that the load of what the skills teach isn't higher in `gradual` either, whichever questions the author of the other DAG
picks. Neither number counts what practice has to correct later. `dag-comparison.md` has more about that.

`short`, which never forms the sums, costs 3950 (`costs`). Its load isn't settled here, and it is calculated to be lower than that of `gradual`.
So neither of those two is shown to be better.

Which skills help which is proved for the questions given here. Multiplying with carrying needs both adding the carry and multiplying without
carrying, which in turn needs the times tables. Adding the carry doesn't help with multiplying without carrying. In these DAGs the learner
knows nothing but the skills for multiplying. `WritingSumsEffort.lean` splits off one more skill, and `ColumnsDraft.lean` proves the edges of that version for a
learner who also knows what comes before them in `DAG.md`.

In all of these DAGs the learner writes down a carry of 0 and adds it, also in multiplying without carrying. A learner who skipped it there
would have to learn later when to look at the carry.

Checking this takes several minutes and gigabytes of memory. Only `make everything` includes this file. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.MultiplyingEffort

open Multiplying Decimal Columns Columns.Mark Mastery

/-- A fact from the times tables, adding a carry to a product in its column, writing down the sum of a column, or multiplying a number by one
digit. Only `WritingSumsEffort.lean` asks to write down a sum. -/
inductive Question where
  | fact (value multiplier : Nat)
  | add (value over : Nat)
  | write (value : Nat)
  | multiply (problem : Problem)

/-- The page and the answer that is wanted. For a multiplication, the digits of the product have to be in the answer
row, with nothing on either side of them. -/
def subject : Subject Mark Question where
  page
    | .fact value multiplier => [((0, 0), digit value), ((0, -2), times multiplier)]
    | .add value over => [((0, 3), product value), ((0, -1), carry over)]
    | .write value => [((0, 4), sum value)]
    | .multiply problem => page problem
  right
    | .fact value multiplier, page => page.at (0, 3) = some (product (value * multiplier))
    | .add value over, page => page.at (0, 4) = some (sum (value + over))
    | .write value, page => page.at (0, 5) = some (digit (value % 10)) ∧ page.at (-1, -1) = some (carry (value / 10))
    | .multiply problem, page =>
      let answer := problem.1 * problem.2.val
      page.at (0, 5) = none ∧ (List.range (size problem + 2)).all fun column => page.at (site column 5) =
        if column < size problem ∨ answer / 10 ^ column ≠ 0 then some (digit (answer / 10 ^ column % 10)) else none

theorem carry_is (problem : Problem) (count : Nat) : carryInto problem count = problem.1 % 10 ^ count * problem.2.val / 10 ^ count := by
  have small : value (answerDigits problem count) < 10 ^ count := by
    have := value_lt (digits := answerDigits problem count) (by intro digit member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact Nat.mod_lt _ (by decide))
    simpa [answerDigits] using this
  rw [← value_answer, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt small, Nat.zero_add]

theorem digit_is (problem : Problem) (column : Nat) : columnSum problem column % 10 = problem.1 * problem.2.val / 10 ^ column % 10 := by
  have power : 0 < 10 ^ column := Nat.pow_pos (by decide)
  have whole : problem.1 * problem.2.val = problem.1 % 10 ^ column * problem.2.val + 10 ^ column * (problem.1 / 10 ^ column * problem.2.val) := by
    conv => lhs; rw [← Nat.mod_add_div problem.1 (10 ^ column)]
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [whole, Nat.add_mul_div_left _ _ power, ← carry_is, columnSum, digitOf, Nat.add_comm, Nat.add_mod, Nat.add_mod (carryInto _ _), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem finished_right {sums : Bool} {problem : Problem} {page : Page Mark} (ends : page.at = finished sums problem) :
    subject.right (.multiply problem) page = true := by
  simp only [subject, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  refine ⟨rfl, fun column few => ?_⟩
  by_cases inside : column < size problem
  · rw [ite_eq_left (.inl inside), ← digit_is]
    exact (at_answer (by omega) (by omega)).trans (by rw [show (-1 - (-1 - (column : Int))).toNat = column by omega])
  by_cases last : column = size problem + 1
  · subst last
    have : problem.1 * problem.2.val / 10 ^ (size problem + 1) = 0 := by
      refine Nat.div_eq_of_lt ?_
      rw [Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le (lt_width problem.1) (by have := (multiplier_bounds problem).2; omega) (by decide)
    rw [ite_eq_right (by simp only [this]; omega)]
    simp only [finished, site]
    grind
  · obtain rfl : column = size problem := by omega
    have over := carry_is problem (size problem)
    rw [show problem.1 % 10 ^ size problem = problem.1 from Nat.mod_eq_of_lt (lt_width problem.1)] at over
    have := carry_lt problem (size problem)
    have := (multiplier_bounds problem).2
    refine (at_last (by omega) (by omega)).trans ?_
    rw [← over, Nat.mod_eq_of_lt (by omega)]
    simp

/-! Which rule fills which place. -/

/-- The rule that fills this place. -/
def ruleAt (sums : Bool) (problem : Problem) (place : Site) : Step Mark :=
  let column := (-1 - place.1).toNat
  let here := digitOf problem.1 column * problem.2.val
  let over := carryInto problem column
  if place.2 = -2 then if column = 0 then note problem.2.val else noteNext problem.2.val
  else if place.2 = -1 then if column = 0 then firstCarry
    else if sums then see [((0, 0), sum (columnSum problem (column - 1)))] (-1, -5) (carry over)
    else see [((0, 0), product (digitOf problem.1 (column - 1) * problem.2.val)), ((0, -4), carry (carryInto problem (column - 1)))] (-1, -4) (carry over)
  else if place.2 = 3 then fact (digitOf problem.1 column) problem.2.val
  else if place.2 = 4 then add here over
  else if column = size problem then lastCarry over
  else if sums then see [((0, 0), sum (columnSum problem column))] (0, 1) (digit (columnSum problem column % 10))
  else see [((0, 0), product here), ((0, -4), carry over)] (0, 2) (digit (columnSum problem column % 10))

theorem written {sums : Bool} {all : List (Step Mark)} (rules : ∀ step ∈ all, Rule sums step) (problem : Problem) :
    Written all (page problem) (finished sums problem) (ruleAt sums problem) := by
  intro now midway move can
  simp only [moves, List.mem_flatMap, List.mem_map] at can
  obtain ⟨step, member, ⟨x, y⟩, _, act, offers, rfl⟩ := can
  obtain ⟨sees, target, mark, rfl, _⟩ := seeing (rules _ member)
  obtain ⟨seen, blank, made⟩ := see_here.mp offers
  have goes : (⟨see sees target mark, (x, y), act⟩ : Move Mark).site = shift (x, y) target := by simp [Move.site, made]
  rw [goes]
  dsimp only
  have rule := rules _ member
  have fine := right problem rule now midway (x, y) seen blank
  have known : ∀ {look : Site × Mark}, (look.1, some look.2) ∈ sees → finished sums problem (shift (x, y) look.1) = some look.2 :=
    fun member => midway.right _ _ (seen _ member)
  clear offers made goes member
  unfold Rule at rule
  rcases rule with ⟨value, multiplier, same⟩ | same | ⟨multiplier, same⟩ | ⟨multiplier, same⟩ | ⟨value, same⟩ | rule
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    have one := of_digit (known (look := ((0, 0), digit value)) (by simp))
    obtain ⟨left, row, few, rfl⟩ := of_times (known (look := ((0, -2), times multiplier)) (by simp))
    simp only [Int.add_zero] at left few one row
    obtain rfl : y = 0 := by omega
    obtain rfl : value = digitOf problem.1 (-1 - x).toNat := by omega
    simp [ruleAt, shift]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨one, two⟩ := of_cross (known (look := ((0, 0), cross)) (by simp))
    simp only [Int.add_zero] at one two
    obtain rfl : y = 1 := by omega
    subst one
    simp [ruleAt, shift]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨one, two⟩ := of_cross (known (look := ((0, 0), cross)) (by simp))
    have three := of_digit (known (look := ((-1, 0), digit multiplier)) (by simp))
    simp only [Int.add_zero] at one two three
    obtain rfl : y = 1 := by omega
    subst one
    obtain rfl : multiplier = problem.2.val := by omega
    simp [ruleAt, shift]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨left, row, few, rfl⟩ := of_times (known (look := ((0, 0), times multiplier)) (by simp))
    simp only [Int.add_zero] at left row few
    obtain rfl : y = -2 := by omega
    have : (-1 - (x + -1)).toNat ≠ 0 := by omega
    simp [ruleAt, shift, this]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨left, row, few, over⟩ := of_carry (known (look := ((0, 0), carry (value + 1))) (by simp))
    simp only [Int.add_zero] at left row few over
    obtain rfl : y = -1 := by omega
    have last : (-1 - x).toNat = size problem := by
      refine Nat.le_antisymm few (Nat.le_of_not_lt fun less => ?_)
      have gone := fine.2 (0, 3) (by rw [sees]; simp)
      simp only [shift, Int.add_zero, Int.reduceAdd] at gone
      rw [at_line left less] at gone; cases gone
    simp [ruleAt, shift, last, over]
  · cases sums with
    | true =>
      rcases rule with ⟨value, over, same⟩ | ⟨value, member⟩
      · rw [same]
        obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
        rw [sees] at known
        obtain ⟨left, row, few, one⟩ := of_product (known (look := ((0, 0), product value)) (by simp))
        obtain ⟨_, _, _, two⟩ := of_carry (known (look := ((0, -4), carry over)) (by simp))
        simp only [Int.add_zero] at left row few one two
        obtain rfl : y = 3 := by omega
        subst one two
        simp [ruleAt, shift]
      · simp only [Multiplying.split, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same <;> rw [same] <;>
          obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same <;> rw [sees] at known <;>
          obtain ⟨_, left, row, few, one⟩ := of_sum (known (look := ((0, 0), sum value)) (by simp)) <;>
          simp only [Int.add_zero] at left row few one <;>
          obtain rfl : y = 4 := by omega
        all_goals subst one
        · have : (-1 - x).toNat ≠ size problem := by omega
          simp [ruleAt, shift, this]
        · have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
          simp [ruleAt, shift, next, carryInto, columnSum]
    | false =>
      obtain ⟨value, over, member⟩ := rule
      simp only [splitAtOnce, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with same | same <;> rw [same] <;>
        obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same <;> rw [sees] at known <;>
        obtain ⟨left, row, few, one⟩ := of_product (known (look := ((0, 0), product value)) (by simp)) <;>
        obtain ⟨_, _, _, two⟩ := of_carry (known (look := ((0, -4), carry over)) (by simp)) <;>
        simp only [Int.add_zero] at left row few one two <;>
        obtain rfl : y = 3 := by omega
      all_goals subst one two
      · have : (-1 - x).toNat ≠ size problem := by omega
        simp [ruleAt, shift, this, columnSum]
      · have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
        simp [ruleAt, shift, next, carryInto, columnSum]

/-! What has to be on the page before a place can be filled. -/

section Before

variable {sums : Bool} {problem : Problem} {now : Page Mark}

theorem blank_start {column : Nat} {row : Int} (free : row ≠ 0 ∧ row ≠ 1 ∧ row ≠ 2) : (page problem).at (site column row) = none := by
  rw [site, given_at true, ite_eq_right]; omega

theorem cue_there (grounded : Grounded (page problem) (ruleAt sums problem) now) {column : Nat} {row : Int} (free : row ≠ 0 ∧ row ≠ 1 ∧ row ≠ 2)
    (here : now.at (site column row) ≠ none) {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}
    (rule : ruleAt sums problem (site column row) = see sees target mark) (from_ : Nat) (row' : Int) (far : Site)
    (at_ : site from_ row' = shift (-1 - (column : Int) - target.1, row - target.2) far) {this : Mark} (looks : (far, some this) ∈ sees) :
    now.at (site from_ row') ≠ none := by
  rcases grounded _ here with start | ⟨⟨x, y⟩, sees', target', mark', rule', there, seen⟩
  · exact absurd (blank_start free) start
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp (rule.symm.trans rule')
    have := seen _ looks (by simp)
    simp only [shift, site, Prod.mk.injEq] at there at_ ⊢ this
    rwa [at_.1, at_.2, show -1 - (column : Int) - target.1 = x by omega, show row - target.2 = y by omega]

theorem back (column : Nat) : (-1 - (-1 - (column : Int))).toNat = column := by omega

omit now in
theorem rule_times (column : Nat) : ruleAt sums problem (site (column + 1) (-2)) = noteNext problem.2.val := by
  simp only [ruleAt, site, back]; simp

theorem rule_product (column : Nat) : ruleAt sums problem (site column 3) = fact (digitOf problem.1 column) problem.2.val := by
  simp only [ruleAt, site, back]; simp

theorem rule_sum (column : Nat) : ruleAt sums problem (site column 4) = add (digitOf problem.1 column * problem.2.val) (carryInto problem column) := by
  simp only [ruleAt, site, back]; simp

theorem rule_carry (column : Nat) : ruleAt true problem (site (column + 1) (-1)) =
    see [((0, 0), sum (columnSum problem column))] (-1, -5) (carry (carryInto problem (column + 1))) := by
  simp only [ruleAt, site, back]; simp

theorem rule_carry_once (column : Nat) : ruleAt false problem (site (column + 1) (-1)) =
    see [((0, 0), product (digitOf problem.1 column * problem.2.val)), ((0, -4), carry (carryInto problem column))] (-1, -4) (carry (carryInto problem (column + 1))) := by
  simp only [ruleAt, site, back]; simp

theorem rule_last : ruleAt sums problem (site (size problem) 5) = lastCarry (carryInto problem (size problem)) := by
  simp only [ruleAt, site, back]; simp

theorem rule_answer {column : Nat} (few : column < size problem) : ruleAt true problem (site column 5) =
    see [((0, 0), sum (columnSum problem column))] (0, 1) (digit (columnSum problem column % 10)) := by
  simp only [ruleAt, site, back]; simp [Nat.ne_of_lt few]

theorem rule_answer_once {column : Nat} (few : column < size problem) : ruleAt false problem (site column 5) =
    see [((0, 0), product (digitOf problem.1 column * problem.2.val)), ((0, -4), carry (carryInto problem column))] (0, 2) (digit (columnSum problem column % 10)) := by
  simp only [ruleAt, site, back]; simp [Nat.ne_of_lt few]

variable (grounded : Grounded (page problem) (ruleAt sums problem) now)
include grounded

theorem times_before {column : Nat} (here : now.at (site (column + 1) (-2)) ≠ none) : now.at (site column (-2)) ≠ none :=
  cue_there grounded (by decide) here (rule_times column) column (-2) (0, 0) (by simp [site, shift]; omega) (List.mem_cons_self ..)

theorem product_before {column : Nat} (here : now.at (site column 3) ≠ none) : now.at (site column (-2)) ≠ none :=
  cue_there grounded (by decide) here (rule_product column) column (-2) (0, -2) (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem sum_before {column : Nat} (here : now.at (site column 4) ≠ none) : now.at (site column 3) ≠ none ∧ now.at (site column (-1)) ≠ none :=
  ⟨cue_there grounded (by decide) here (rule_sum column) column 3 (0, 0) (by simp [site, shift]) (List.mem_cons_self ..),
    cue_there grounded (by decide) here (rule_sum column) column (-1) (0, -4) (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

theorem last_before (here : now.at (site (size problem) 5) ≠ none) : now.at (site (size problem) (-1)) ≠ none :=
  cue_there grounded (by decide) here rule_last (size problem) (-1) (0, 0) (by simp [site, shift]) (List.mem_cons_self ..)

/-- The multiplier, the product and the carry of a column. -/
def column (count : Nat) : List Site := [site count (-1), site count (-2), site count 3]

theorem column_before {count : Nat} (carry : now.at (site count (-1)) ≠ none) (product : now.at (site count 3) ≠ none) :
    ∀ place ∈ column count, now.at place ≠ none := by
  simp only [column, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · exact carry
  · exact product_before grounded product
  · exact product

end Before

/-- The sum of a column, if the learner writes it, and the rest of the column. -/
def before (sums : Bool) (count : Nat) : List Site := if sums then site count 4 :: column count else column count

theorem answer_before {sums : Bool} {problem : Problem} {now : Page Mark} (grounded : Grounded (page problem) (ruleAt sums problem) now) {count : Nat}
    (few : count < size problem) (here : now.at (site count 5) ≠ none) : ∀ place ∈ before sums count, now.at place ≠ none := by
  cases sums with
  | true =>
    have sum := cue_there grounded (by decide) here (rule_answer few) count 4 (0, 0) (by simp [site, shift]) (List.mem_cons_self ..)
    have := sum_before grounded sum
    exact List.forall_mem_cons.mpr ⟨sum, column_before grounded this.2 this.1⟩
  | false =>
    exact column_before grounded
      (cue_there grounded (by decide) here (rule_answer_once few) count (-1) (0, -4) (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (cue_there grounded (by decide) here (rule_answer_once few) count 3 (0, 0) (by simp [site, shift]) (List.mem_cons_self ..))

theorem carry_before {sums : Bool} {problem : Problem} {now : Page Mark} (grounded : Grounded (page problem) (ruleAt sums problem) now) {count : Nat}
    (here : now.at (site (count + 1) (-1)) ≠ none) : ∀ place ∈ before sums count, now.at place ≠ none := by
  cases sums with
  | true =>
    have sum := cue_there grounded (by decide) here (rule_carry count) count 4 (0, 0) (by simp [site, shift]; omega) (List.mem_cons_self ..)
    have := sum_before grounded sum
    exact List.forall_mem_cons.mpr ⟨sum, column_before grounded this.2 this.1⟩
  | false =>
    exact column_before grounded
      (cue_there grounded (by decide) here (rule_carry_once count) count (-1) (0, -4) (by simp [site, shift]; omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (cue_there grounded (by decide) here (rule_carry_once count) count 3 (0, 0) (by simp [site, shift]; omega) (List.mem_cons_self ..))

theorem ruleAt_mem {sums : Bool} {all : List (Step Mark)} (enough : Enough sums all) {problem : Problem} {place : Site} (member : place ∈ blanks sums problem) :
    ruleAt sums problem place ∈ all := by
  obtain ⟨x, y⟩ := place
  obtain ⟨left, here⟩ := mem_blanks.mp member
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  have known := problem.2.property
  have small : ∀ place, digitOf problem.1 place < 10 := digit_lt problem.1
  have over := carry_lt problem
  change ruleAt sums problem (site count y) ∈ all
  have rules := enough.column _ known _ (small count) _ (over count)
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, rfl⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => simpa [ruleAt, site] using enough.first
    | succ count =>
      have rules := enough.column _ known _ (small count) _ (over count)
      cases sums with
      | true => rw [rule_carry]; exact rules.2 _ (by simp [Multiplying.split, carryInto, columnSum])
      | false => rw [rule_carry_once]; exact rules _ (by simp [splitAtOnce, carryInto, columnSum])
  · cases count with
    | zero => simpa [ruleAt, site] using enough.note _ known
    | succ count => rw [rule_times]; exact enough.next _ known
  · rw [rule_product]; exact enough.facts _ (small _) _ known
  · cases sums with
    | true => rw [rule_answer few]; exact rules.2 _ (by simp [Multiplying.split, columnSum])
    | false => rw [rule_answer_once few]; exact rules _ (by simp [splitAtOnce, columnSum])
  · rw [rule_sum]; exact rules.1
  · rw [rule_last]
    have := over (size problem)
    have := (multiplier_bounds problem).2
    obtain ⟨value, same⟩ := Nat.exists_eq_succ_of_ne_zero some_
    rw [same]; exact enough.last value (by omega)

/-! The skills of `whole` and `short` after the times tables. -/

/-- Everything after the times tables, with the sums. -/
def rest : List (Step Mark) := addingTheCarry ++ withoutCarrying ++ withCarrying

theorem Enough.perm {sums : Bool} {one other : List (Step Mark)} (enough : Enough sums one) (same : ∀ step, step ∈ one ↔ step ∈ other) : Enough sums other := by
  refine ⟨fun step member => enough.rule step ((same step).mpr member), fun value small multiplier known => (same _).mp (enough.facts value small multiplier known),
    (same _).mp enough.first, fun multiplier known => (same _).mp (enough.note multiplier known), fun multiplier known => (same _).mp (enough.next multiplier known),
    fun value small => (same _).mp (enough.last value small), fun multiplier known value small over less => ?_⟩
  have := enough.column multiplier known value small over less
  cases sums with
  | true => exact ⟨(same _).mp this.1, fun step member => (same _).mp (this.2 step member)⟩
  | false => exact fun step member => (same _).mp (this step member)

theorem rest_enough : Enough true (timesTables ++ rest) := Enough.perm inSteps_enough fun step => by simp [inSteps, rest, or_assoc]

theorem mem_tables {step : Step Mark} (member : step ∈ timesTables) : ∃ value multiplier, step = fact value multiplier := by
  obtain ⟨multiplier, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
  exact ⟨_, _, rfl⟩

/-- Only multiplications by one digit, of any size. -/
def Multiplies (weights : Weights Question) : Prop := ∀ pair ∈ weights, ∃ problem, pair.1 = .multiply problem

/-! The questions for `gradual`. -/

def numbers : List Nat := List.range' 10 100

/-- All two-digit numbers and 100 to 109, times 2 to 9. The numbers from 100 on have a 0 in the middle, to which only the carry is added. -/
def problems : List Problem := numbers.flatMap fun number => multipliers.attach.map fun multiplier => (number, multiplier)

/-- Two-digit numbers in which every product is below 10, such as 32 × 3. -/
def easy : List Problem := problems.filter fun problem => decide (problem.1 < 100) && (List.range 2).all fun column => decide (digitOf problem.1 column * problem.2.val < 10)

def each (problems : List Problem) : Weights Question := problems.map fun problem => (.multiply problem, 1)

/-! Every rule comes up in these questions. -/

/-- For each product and carry there is a question with a column that has them. -/
theorem pair_comes : ∀ pair ∈ carried, ∃ problem ∈ problems, ∃ column < size problem, digitOf problem.1 column * problem.2.val = pair.1 ∧ carryInto problem column = pair.2 := by
  decide +kernel

theorem some_column : ∀ value ∈ small, ∃ problem ∈ easy, ∃ column < size problem, digitOf problem.1 column * problem.2.val = value ∧ carryInto problem column = 0 := by
  decide +kernel

theorem last_comes : ∀ value < 8, ∃ problem ∈ problems, carryInto problem (size problem) = value + 1 := by decide +kernel

theorem fact_comes : ∀ multiplier ∈ multipliers, ∀ value < 10, ∃ problem ∈ problems, ∃ column < size problem, digitOf problem.1 column = value ∧ problem.2.val = multiplier := by
  decide +kernel

theorem easy_comes : ∀ multiplier ∈ multipliers, ∃ problem ∈ easy, 1 < size problem ∧ problem.2.val = multiplier := by decide +kernel

theorem inside {sums : Bool} {problem : Problem} {count : Nat} {row : Int} (few : count < size problem) (which : row = -1 ∨ row = -2 ∨ row = 3 ∨ row = 5 ∨ (row = 4 ∧ sums = true)) :
    site count row ∈ blanks sums problem := by
  rw [site, mem_blanks, back]; refine ⟨by omega, ?_⟩
  rcases which with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ <;> simp <;> omega

/-- The rule for some place in one of these questions. -/
def Comes (problems : List Problem) (step : Step Mark) : Prop := ∃ problem ∈ problems, ∃ place ∈ blanks true problem, ruleAt true problem place = step

theorem every_comes {problems : List Problem} (notes : ∀ multiplier ∈ multipliers, ∃ problem ∈ problems, 1 < size problem ∧ problem.2.val = multiplier) :
    ∀ step ∈ everyDigit, Comes problems step := by
  intro step member
  simp only [everyDigit, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at member
  rcases member with rfl | ⟨multiplier, known, rfl | rfl⟩
  · obtain ⟨problem, there, few, _⟩ := notes 2 (by decide)
    exact ⟨problem, there, site 0 (-1), inside (by omega) (by simp), by simp [ruleAt, site]⟩
  · obtain ⟨problem, there, few, rfl⟩ := notes _ known
    exact ⟨problem, there, site 0 (-2), inside (by omega) (by simp), by simp [ruleAt, site]⟩
  · obtain ⟨problem, there, few, rfl⟩ := notes _ known
    exact ⟨problem, there, site 1 (-2), inside few (by simp), rule_times 0⟩

theorem sum_comes {problems : List Problem} {value over : Nat}
    (shows : ∃ problem ∈ problems, ∃ column < size problem, digitOf problem.1 column * problem.2.val = value ∧ carryInto problem column = over) :
    Comes problems (add value over) ∧ ∀ step ∈ Multiplying.split (value + over), Comes problems step := by
  obtain ⟨problem, there, column, few, rfl, rfl⟩ := shows
  refine ⟨⟨problem, there, site column 4, inside few (by simp), rule_sum column⟩, fun step member => ?_⟩
  simp only [Multiplying.split, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨problem, there, site column 5, inside few (by simp), rule_answer few⟩
  · refine ⟨problem, there, site (column + 1) (-1), ?_, rule_carry column⟩
    rw [site, mem_blanks, back]; exact ⟨by omega, .inl ⟨rfl, few⟩⟩

theorem without_comes : ∀ step ∈ withoutCarrying, Comes easy step := by
  intro step member
  simp only [withoutCarrying, List.mem_append, List.mem_map, List.mem_flatMap] at member
  rcases member with (member | ⟨value, known, rfl⟩) | ⟨value, known, member⟩
  · exact every_comes easy_comes step member
  · exact (sum_comes (some_column value known)).1
  · exact (sum_comes (some_column value known)).2 step (by simpa using member)

theorem all_come : ∀ step ∈ inSteps, Comes problems step := by
  have pair := fun value over (there : (value, over) ∈ carried) => sum_comes (pair_comes _ there)
  have easier : ∀ step, Comes easy step → Comes problems step := fun step ⟨problem, there, more⟩ => ⟨problem, (List.mem_filter.mp there).1, more⟩
  intro step member
  simp only [inSteps, List.mem_append] at member
  rcases member with ((member | member) | member) | member
  · obtain ⟨multiplier, known, member⟩ := List.mem_flatMap.mp member
    obtain ⟨value, digit, rfl⟩ := List.mem_map.mp member
    obtain ⟨problem, there, column, few, rfl, rfl⟩ := fact_comes _ known _ (List.mem_range.mp digit)
    exact ⟨problem, there, site column 3, inside few (by simp), rule_product column⟩
  · obtain ⟨⟨value, over⟩, there, rfl⟩ := List.mem_map.mp member
    exact (pair _ _ (List.mem_filter.mp there).1).1
  · exact easier _ (without_comes step member)
  · rcases List.mem_append.mp member with member | member
    · obtain ⟨value, few, rfl⟩ := List.mem_map.mp member
      obtain ⟨problem, there, same⟩ := last_comes _ (List.mem_range.mp few)
      refine ⟨problem, there, site (size problem) 5, ?_, by rw [rule_last, same]⟩
      rw [site, mem_blanks, back]; exact ⟨by omega, .inr (.inr ⟨rfl, rfl, by omega⟩)⟩
    · obtain ⟨value, there, member⟩ := List.mem_flatMap.mp member
      have there := (List.mem_filter.mp there).1
      rw [List.mem_eraseDups] at there
      obtain ⟨⟨product_, over⟩, known, same⟩ := List.mem_map.mp there
      dsimp only at same; subst same
      exact (pair _ _ known).2 step member

/-! Mastering a skill on these questions. -/

theorem mem_each {problems : List Problem} {pair : Question × Rat} (member : pair ∈ each problems) : ∃ problem ∈ problems, pair = (.multiply problem, 1) := by
  obtain ⟨problem, there, rfl⟩ := List.mem_map.mp member; exact ⟨problem, there, rfl⟩

theorem finished_page {sums : Bool} {problem : Problem} (page : Page Mark) (ends : page.at = finished sums problem) : subject.right (.multiply problem) page = true :=
  finished_right ends

/-- What the questions need, for a skill that has every rule that can come up in them. -/
structure Suits (known skill : List (Step Mark)) (problems : List Problem) : Prop where
  completes : ∀ problem ∈ problems, Completes (known ++ skill) (page problem) (finished true problem) (blanks true problem)
  written : ∀ problem ∈ problems, Written (known ++ skill) (page problem) (finished true problem) (ruleAt true problem)

theorem suits {known skill : List (Step Mark)} (sub : ∀ step ∈ known ++ skill, step ∈ inSteps) {problems : List Problem}
    (enough : ∀ problem ∈ problems, ∀ place ∈ blanks true problem, ruleAt true problem place ∈ known ++ skill) : Suits known skill problems where
  completes problem member := (fills inSteps_enough problem).only (written inSteps_enough.rule problem) sub (enough problem member)
  written problem _ := (written inSteps_enough.rule problem).only sub

def finals : Question → Site → Option Mark | .multiply problem => finished true problem | _ => fun _ => none
def placesOf : Question → List Site | .multiply problem => blanks true problem | _ => []
def writers : Question → Site → Step Mark | .multiply problem => ruleAt true problem | _ => fun _ => firstCarry

theorem Suits.masters {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems)
    (few : ∀ problem ∈ problems, (blanks true problem).length ≤ 20) (comes : ∀ step ∈ skill, Comes problems step) : Masters subject (steps known) (steps skill) 20 (each problems) := by
  refine .of_filled subject (finished := finals) (places := placesOf) (writer := writers) ?_ ?_ ?_ ?_ ?_ ?_
  · intro pair member; obtain ⟨_, _, rfl⟩ := mem_each member; exact (by decide : (0 : Rat) < 1)
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.completes _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.written _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact finished_page
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact few _ there
  · intro step member
    obtain ⟨problem, there, place, due, same⟩ := comes step member
    exact ⟨(.multiply problem, 1), List.mem_map.mpr ⟨problem, there, rfl⟩, place, due, same⟩

theorem few_blanks : ∀ problem ∈ problems, (blanks true problem).length ≤ 20 := by decide +kernel
theorem easy_sub {problem : Problem} (member : problem ∈ easy) : problem ∈ problems := (List.mem_filter.mp member).1

/-! What the easy questions call for. -/

theorem easy_small {problem : Problem} (member : problem ∈ easy) : (∀ column, digitOf problem.1 column * problem.2.val ∈ small) ∧ ∀ column, carryInto problem column = 0 := by
  have here := (List.mem_filter.mp member).2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at here
  have less : ∀ column, digitOf problem.1 column * problem.2.val < 10 := by
    intro column
    by_cases few : column < 2
    · exact here.2 column few
    · have : digitOf problem.1 column = 0 := by
        rw [digitOf, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le here.1 (Nat.pow_le_pow_right (n := 10) (by decide) (by omega : 2 ≤ column))), Nat.zero_mod]
      rw [this]; omega
  have two := (multiplier_bounds problem).1
  refine ⟨fun column => ?_, fun column => ?_⟩
  · have less := less column
    have : digitOf problem.1 column * problem.2.val ≠ 1 := by
      intro one; have := Nat.eq_one_of_mul_eq_one_left one; omega
    generalize digitOf problem.1 column * problem.2.val = value at *
    have : ∀ value < 10, value ≠ 1 → value ∈ small := by decide
    exact this value less ‹_›
  · induction column with
    | zero => rfl
    | succ column ih => rw [carryInto, ih]; have := less column; omega

theorem easy_enough {problem : Problem} (member : problem ∈ easy) : ∀ place ∈ blanks true problem, ruleAt true problem place ∈ timesTables ++ withoutCarrying := by
  obtain ⟨less, none_⟩ := easy_small member
  rintro ⟨x, y⟩ due
  have known := problem.2.property
  obtain ⟨left, here⟩ := mem_blanks.mp due
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change ruleAt true problem (site count y) ∈ _
  have every : ∀ {step}, step ∈ everyDigit → step ∈ timesTables ++ withoutCarrying := fun member => by simp [withoutCarrying, member]
  have splits : ∀ {step}, step ∈ Multiplying.split (columnSum problem count) → step ∈ timesTables ++ withoutCarrying := fun {step} member => by
    rw [columnSum, none_, Nat.add_zero] at member
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, less count, member⟩))
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => exact every (by simp [ruleAt, site, everyDigit])
    | succ count =>
      rw [rule_carry]
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, less count, ?_⟩))
      simp [Multiplying.split, carryInto, columnSum, none_]
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]]; exact every (note_mem known).1
    | succ count => rw [rule_times]; exact every (note_mem known).2
  · rw [rule_product]; exact List.mem_append_left _ (fact_mem (digit_lt _ _) known)
  · rw [rule_answer few]; exact splits (by simp [Multiplying.split])
  · rw [rule_sum, none_]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, less count, rfl⟩)))
  · exact absurd (none_ _) some_

theorem later_enough {problem : Problem} : ∀ place ∈ blanks true problem, ruleAt true problem place ∈ inSteps := fun _ => ruleAt_mem inSteps_enough

/-! The load of the skills of `gradual` that use the whole page. -/

/-- A quicker test for the rules of `withCarrying` than looking through all of them. -/
def comesLater (step : Step Mark) : Bool := match step.sees with
  | [(_, some (.mark (.sum value)))] => decide (value ∉ small)
  | [_, _, _] => true
  | _ => false

theorem later_first : ∀ step ∈ withCarrying, comesLater step = true := by decide +kernel

theorem small_looks : ∀ step ∈ inSteps, step.parts ≤ 8 := by decide +kernel

theorem Suits.load_most {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems)
    {parts : Nat} (some_ : 0 < parts) (small : ∀ step ∈ skill, step.parts ≤ parts) {count news : Nat}
    (few : ∀ problem ∈ problems, ((blanks true problem).map fun place => if ruleAt true problem place ∈ skill then 1 else 0).sum ≤ news) :
    load subject (steps known) (steps skill) count (each problems) ≤ news + parts := by
  refine load_le subject fun pair member way can => ?_
  obtain ⟨problem, there, rfl⟩ := mem_each member
  have done := suits.completes problem there
  refine peak_adds done (suits.written problem there) some_ (fun step member => small step (mem_untaught.mp member).1) (nodup_untaught _ _) done.begin can ?_
  refine Nat.le_trans (Nat.le_of_eq (done.left_all _)) (Nat.le_trans (sum_le fun place _ => ?_) (few problem there))
  split
  · rename_i new; rw [ite_eq_left (mem_untaught.mp new).1]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- A place that is always filled before this one, for the rules with the most to look at. -/
def earlierThan (place : Site) : List Site :=
  if place.2 = -2 ∧ place.1 ≠ -1 then [(place.1 + 1, -2)] else if place.2 = 4 then [(place.1, -1)]
  else if place.2 = -1 ∧ place.1 ≠ -1 then [(place.1 + 1, 4)] else []

theorem earlier_filled {problem : Problem} {now : Page Mark} (grounded : Grounded (page problem) (ruleAt true problem) now) :
    ∀ use ∈ blanks true problem, now.at use ≠ none → ∀ place ∈ earlierThan use, now.at place ≠ none := by
  rintro ⟨x, y⟩ due here place member
  obtain ⟨left, _⟩ := mem_blanks.mp due
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  unfold earlierThan at member
  split at member
  · rename_i row
    obtain ⟨rfl, more⟩ := row
    obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := count) (by rintro rfl; exact more rfl)
    cases List.mem_singleton.mp member
    rw [show (((-1 - ((count.succ : Nat) : Int)) + 1, -2) : Site) = site count (-2) by simp [site]; omega]
    exact times_before grounded here
  · split at member
    · rename_i row
      dsimp only at row; subst row
      cases List.mem_singleton.mp member
      exact (sum_before grounded here).2
    · split at member
      · rename_i row
        obtain ⟨rfl, more⟩ := row
        obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := count) (by rintro rfl; exact more rfl)
        cases List.mem_singleton.mp member
        rw [show (((-1 - ((count.succ : Nat) : Int)) + 1, 4) : Site) = site count 4 by simp [site]; omega]
        exact carry_before grounded here _ (by simp [before])
      · cases member

theorem easy_order : ∀ problem ∈ easy, ∀ use ∈ blanks true problem, (if ruleAt true problem use ∈ withoutCarrying then (ruleAt true problem use).parts else 0) +
    ((blanks true problem).filter fun place => place ≠ use ∧ place ∉ earlierThan use ∧ ruleAt true problem place ∈ withoutCarrying).length + 1 ≤ 14 := by decide +kernel
theorem easy_fresh : untaught timesTables withoutCarrying = withoutCarrying := by decide +kernel
theorem news_quick : ∀ problem ∈ problems, ((blanks true problem).map fun place => if comesLater (ruleAt true problem place) then 1 else 0).sum ≤ 5 := by decide +kernel
theorem later_news : ∀ problem ∈ problems, ((blanks true problem).map fun place => if ruleAt true problem place ∈ withCarrying then 1 else 0).sum ≤ 5 := fun problem there =>
  Nat.le_trans (sum_le fun place _ => by
    split
    · rename_i new; simp [later_first _ new]
    · exact Nat.zero_le _) (news_quick problem there)

/-! The load of learning everything at once. -/

theorem nine : ∀ multiplier ∈ multipliers, ∀ digit < 10, ∀ over < 10, 80 ≤ digit * multiplier + over → over ≤ 7 ∨ digit * multiplier = 81 → digit = 9 ∧ multiplier = 9 := by
  decide

/-- A carry of 8 first comes about somewhere. -/
theorem first_eight {problem : Problem} : ∀ {column : Nat}, carryInto problem column = 8 → ∃ earlier < column, carryInto problem earlier ≠ 8 ∧ carryInto problem (earlier + 1) = 8
  | 0, eight => by cases eight
  | column + 1, eight => by
    by_cases before : carryInto problem column = 8
    · obtain ⟨earlier, less, found⟩ := first_eight before; exact ⟨earlier, by omega, found⟩
    · exact ⟨column, by omega, before, eight⟩

/-- The nines come to an end. -/
theorem last_nine {problem : Problem} (nine : problem.2.val = 9) : ∀ (left column : Nat), size problem - column = left → column < size problem → digitOf problem.1 column = 9 →
    carryInto problem column = 8 → ∃ last, column ≤ last ∧ last < size problem ∧ digitOf problem.1 last = 9 ∧ carryInto problem last = 8 ∧
      (last + 1 = size problem ∨ (last + 1 < size problem ∧ digitOf problem.1 (last + 1) ≠ 9))
  | 0, column, rest, few, _, _ => by omega
  | rest + 1, column, same, few, nine_, over => by
    by_cases more : column + 1 < size problem ∧ digitOf problem.1 (column + 1) = 9
    · have := last_nine nine rest (column + 1) (by omega) more.1 more.2 (by rw [carryInto, nine_, over, nine])
      obtain ⟨last, less, found⟩ := this
      exact ⟨last, by omega, found⟩
    · refine ⟨column, Nat.le_refl _, few, nine_, over, ?_⟩
      by_cases end_ : column + 1 = size problem
      · exact .inl end_
      · exact .inr ⟨by omega, fun nine => more ⟨by omega, nine⟩⟩

/-- Whatever the learner does first, they have to think of at least 14 things at once in a question with 9 × 9 and a carry of 8, when all the rules
are new. Some question must have this, because the rule for it has to come up. -/
theorem rest_load {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps timesTables) (steps rest) count weights) :
    14 ≤ load subject (steps timesTables) (steps rest) count weights := by
  obtain ⟨pair, there, uses⟩ := masters.used (.step (add 81 8)) (mem_steps.mpr (by decide +kernel))
  refine load_least subject pair there fun way here => ?_
  rw [fresh_steps, ← steps_append]
  rw [← steps_append] at uses here
  obtain ⟨problem, same⟩ := multiplies pair there
  have ends := masters.ends pair there
  rw [← steps_append] at ends
  rw [same] at uses here ends ⊢
  have done := fills rest_enough problem
  have writes := written rest_enough.rule problem
  obtain ⟨other, found⟩ := List.exists_mem_of_ne_nil _ uses
  obtain ⟨found, used⟩ := List.mem_filter.mp found
  rw [comes_steps] at used
  obtain ⟨move, moved, step⟩ := List.any_eq_true.mp used
  obtain ⟨due, rule⟩ := fills_only done writes done.begin (mem_ways found).1 move moved
  rw [decide_eq_true_eq] at step
  rw [step] at rule
  -- the column with 9 × 9 and a carry of 8
  obtain ⟨column, few, product_, over⟩ : ∃ column < size problem, digitOf problem.1 column * problem.2.val = 81 ∧ carryInto problem column = 8 := by
    generalize move.site = place at *
    obtain ⟨x, y⟩ := place
    obtain ⟨left, here⟩ := mem_blanks.mp due
    obtain ⟨column, rfl⟩ : ∃ column : Nat, x = -1 - column := ⟨(-1 - x).toNat, by omega⟩
    rw [back] at here
    change _ = ruleAt true problem (site column y) at rule
    rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
    · cases column with
      | zero => rw [show ruleAt true problem (site 0 (-1)) = firstCarry by simp [ruleAt, site]] at rule; simp [firstCarry, Multiplying.add, see_inj] at rule
      | succ column => rw [rule_carry] at rule; simp [Multiplying.add, see_inj] at rule
    · cases column with
      | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]] at rule; simp [note, Multiplying.add, see_inj] at rule
      | succ column => rw [rule_times] at rule; simp [noteNext, Multiplying.add, see_inj] at rule
    · rw [rule_product] at rule; simp [fact, Multiplying.add, see_inj] at rule
    · rw [rule_answer few] at rule; simp [Multiplying.add, see_inj] at rule
    · rw [rule_sum] at rule; simp only [Multiplying.add, see_inj] at rule
      simp at rule; exact ⟨column, few, rule.1.1.symm, rule.1.2.symm⟩
    · rw [rule_last] at rule; simp [lastCarry, Multiplying.add, see_inj] at rule
  have known := problem.2.property
  obtain ⟨digit, multiplier⟩ := nine _ known _ (digit_lt problem.1 column) 8 (by decide) (by omega) (.inr product_)
  obtain ⟨first, less, not_, next_⟩ := first_eight over
  have low : carryInto problem first ≤ 7 := by have := carry_lt problem first; omega
  have digit_ : digitOf problem.1 first = 9 := by
    rw [carryInto] at next_
    exact (nine _ known _ (digit_lt problem.1 first) (carryInto problem first) (by omega) (by omega) (.inl low)).1
  obtain ⟨last, after_, few_, digit', over', end_⟩ := last_nine multiplier _ column rfl few digit over
  have final_ : carryInto problem (last + 1) = 8 := by rw [carryInto, digit', over', multiplier]
  generalize small_ : carryInto problem first = early at low
  -- one more rule that is used only once the nines are over
  obtain ⟨more, extra, due_, rule_, apart⟩ : ∃ more extra, more ∈ blanks true problem ∧ ruleAt true problem more = extra ∧
      ((extra = lastCarry 8) ∨ ∃ value, value ≠ 81 ∧ extra = add value 8) := by
    rcases end_ with end_ | ⟨end_, other⟩
    · refine ⟨site (size problem) 5, lastCarry 8, ?_, by rw [rule_last, ← end_, final_], .inl rfl⟩
      rw [site, mem_blanks, back]; exact ⟨by omega, .inr (.inr ⟨rfl, rfl, by rw [← end_, final_]; decide⟩)⟩
    · refine ⟨site (last + 1) 4, _, inside end_ (by simp), rule_sum _, .inr ⟨digitOf problem.1 (last + 1) * problem.2.val, ?_, by rw [final_]⟩⟩
      rw [multiplier]; omega
  have carry_due : ∀ column < size problem, site (column + 1) (-1) ∈ blanks true problem := fun column few => by
    rw [site, mem_blanks, back]; exact ⟨by omega, .inl ⟨rfl, few⟩⟩
  have two : 1 < size problem := by omega
  let used_ : List (Step Mark) := [noteNext 9, add 81 early, add 81 8, see [((0, 0), sum (81 + early))] (0, 1) (Mark.digit ((81 + early) % 10)),
    see [((0, 0), sum (81 + early))] (-1, -5) (carry 8), see [((0, 0), sum 89)] (0, 1) (Mark.digit 9), see [((0, 0), sum 89)] (-1, -5) (carry 8), extra]
  have places : ∀ step ∈ used_, ∃ place ∈ blanks true problem, ruleAt true problem place = step := by
    intro step member
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨site 1 (-2), inside two (by simp), by rw [rule_times, multiplier]⟩
    · exact ⟨site first 4, inside (by omega) (by simp), by rw [rule_sum, digit_, multiplier, small_]⟩
    · exact ⟨site last 4, inside few_ (by simp), by rw [rule_sum, digit', multiplier, over']⟩
    · exact ⟨site first 5, inside (by omega) (by simp), by rw [rule_answer (by omega), columnSum, digit_, multiplier, small_]⟩
    · exact ⟨site (first + 1) (-1), carry_due _ (by omega), by rw [rule_carry, next_, columnSum, digit_, multiplier, small_]⟩
    · exact ⟨site last 5, inside few_ (by simp), by rw [rule_answer few_, columnSum, digit', multiplier, over']⟩
    · exact ⟨site (last + 1) (-1), carry_due _ few_, by rw [rule_carry, final_, columnSum, digit', multiplier, over']⟩
    · exact ⟨more, due_, rule_⟩
  have distinct : used_.Nodup := by
    have : early ≠ 8 := by omega
    rcases apart with rfl | ⟨value, other, rfl⟩ <;>
      simp [used_, noteNext, Multiplying.add, lastCarry, see_inj] <;> omega
  have note_ : ruleAt true problem (site 0 (-2)) = note 9 := by simp [ruleAt, site, multiplier]
  have note_due : site 0 (-2) ∈ blanks true problem := inside (by omega) (by simp)
  have untaught_ : ∀ {step}, step ∈ note 9 :: used_ → (∃ place ∈ blanks true problem, ruleAt true problem place = step) → step ∈ untaught timesTables rest := by
    rintro step member ⟨place, due, rfl⟩
    have there := ruleAt_mem rest_enough due
    refine mem_untaught.mpr ((fun old => ⟨(List.mem_append.mp there).resolve_left old, old⟩) fun old => ?_)
    obtain ⟨_, _, same⟩ := mem_tables old
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [same] at member
    rcases apart with rfl | ⟨_, _, rfl⟩ <;> simp [note, noteNext, Multiplying.add, lastCarry, fact, see_inj] at member
  -- these all wait for the multiplier to be noted over the first column
  have waits_ : ∀ {now : Page Mark}, Grounded (page problem) (ruleAt true problem) now → ∀ place ∈ blanks true problem, ruleAt true problem place ≠ firstCarry →
      now.at place ≠ none → now.at (site 0 (-2)) ≠ none := by
    intro now grounded place due other here
    have back_ : ∀ count, now.at (site count (-2)) ≠ none → now.at (site 0 (-2)) ≠ none := by
      intro count
      induction count with
      | zero => exact id
      | succ count ih => exact fun here => ih (times_before grounded here)
    have column_ : ∀ count, (∀ place ∈ before true count, now.at place ≠ none) → now.at (site 0 (-2)) ≠ none := fun count all => back_ count (all _ (by simp [before, MultiplyingEffort.column]))
    obtain ⟨x, y⟩ := place
    obtain ⟨left, there⟩ := mem_blanks.mp due
    obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
    rw [back] at there
    change now.at (site count y) ≠ none at here
    change ruleAt true problem (site count y) ≠ _ at other
    rcases there with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
    · cases count with
      | zero => exact absurd (by simp [ruleAt, site]) other
      | succ count => exact column_ count (carry_before grounded here)
    · exact back_ count here
    · exact back_ count (product_before grounded here)
    · exact column_ count (answer_before grounded few here)
    · exact back_ count (product_before grounded (sum_before grounded here).1)
    · obtain ⟨count, last⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (size_pos problem))
      have := last_before grounded here
      rw [last] at this; exact column_ count (carry_before grounded this)
  have parts_ : (note 9).parts = 5 := by decide +kernel
  have := peak_waits done writes (use := site 0 (-2)) (others := used_) (new := untaught timesTables rest) note_due (note_ ▸ untaught_ (List.mem_cons_self ..) ⟨_, note_due, note_⟩) distinct
    (fun step member => by
      obtain ⟨place, due, same⟩ := places step member
      refine ⟨untaught_ (List.mem_cons_of_mem _ member) ⟨place, due, same⟩, ?_, place, due, same, fun now _ grounded => waits_ grounded place due ?_⟩
      · rw [note_]; rintro rfl
        simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases apart with rfl | ⟨_, _, rfl⟩ <;> simp [note, noteNext, Multiplying.add, lastCarry, see_inj] at member
      · rw [same]; rintro rfl
        simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases apart with rfl | ⟨_, _, rfl⟩ <;> simp [firstCarry, noteNext, Multiplying.add, lastCarry, see_inj] at member)
    done.begin grounded_start (full_of_ways ends here) (blank_start (by decide))
  rw [note_, parts_] at this
  exact this

/-! The skills whose questions are a single step. -/

/-- The finished page of a fact, or of a product with a carry. -/
def single : Question → Page Mark
  | .fact value multiplier => ((0, 3), product (value * multiplier)) :: subject.page (.fact value multiplier)
  | .add value over => ((0, 4), sum (value + over)) :: subject.page (.add value over)
  | .write value => ((0, 5), digit (value % 10)) :: ((-1, -1), carry (value / 10)) :: subject.page (.write value)
  | .multiply problem => page problem

def tableQuestions : Weights Question := multipliers.flatMap fun multiplier => (List.range 10).map fun value => (.fact value multiplier, 1)
def carryQuestions : Weights Question := (carried.filter fun pair => !(pair.2 = 0 && pair.1 ∈ small)).map fun pair => (.add pair.1 pair.2, 1)

/-- The learner gets this question right with this skill alone, and the load is at most 7. -/
def Simple (skill : List (Step Mark)) (question : Question) : Prop :=
  Checked subject [] (steps skill) 20 single question ∧ ∀ way ∈ ways (few subject single ([] ++ steps skill) question) 20 (subject.start question),
    peak (few subject single (fresh [] (steps skill)) question)
      (timeline (few subject single ([] ++ steps skill) question) [] (subject.start question) way.1) ≤ 7

instance (skill : List (Step Mark)) (question : Question) : Decidable (Simple skill question) := inferInstanceAs (Decidable (_ ∧ _))

theorem tables_simple : ∀ pair ∈ tableQuestions, Simple timesTables pair.1 := by decide +kernel
theorem adding_simple : ∀ pair ∈ carryQuestions, Simple addingTheCarry pair.1 := by decide +kernel

theorem tables_masters : Masters subject [] (steps timesTables) 20 tableQuestions :=
  .of subject (by decide +kernel) (fun pair member => (tables_simple pair member).1) (by decide +kernel)
theorem adding_masters : Masters subject [] (steps addingTheCarry) 20 carryQuestions :=
  .of subject (by decide +kernel) (fun pair member => (adding_simple pair member).1) (by decide +kernel)

theorem simple_load {skill : List (Step Mark)} {weights : Weights Question} (simple : ∀ pair ∈ weights, Simple skill pair.1) :
    load subject [] (steps skill) 20 weights ≤ 7 :=
  load_most subject (Known.of subject fun pair member => (simple pair member).1) fun pair member way here => (simple pair member).2 way here

/-! The other two skills of `gradual`. -/

theorem without_sub : ∀ step ∈ timesTables ++ withoutCarrying, step ∈ inSteps := by
  intro step member; rcases List.mem_append.mp member with member | member <;> simp [inSteps, member]

theorem without_suits : Suits timesTables withoutCarrying easy := suits without_sub fun _ => easy_enough
theorem without_masters : Masters subject (steps timesTables) (steps withoutCarrying) 20 (each easy) :=
  without_suits.masters (fun _ member => few_blanks _ (easy_sub member)) without_comes

theorem without_load : load subject (steps timesTables) (steps withoutCarrying) 20 (each easy) ≤ 14 := by
  refine load_le subject fun pair member way can => ?_
  obtain ⟨problem, there, rfl⟩ := mem_each member
  have done := without_suits.completes problem there
  rw [easy_fresh]
  exact peak_order done (without_suits.written problem there) (easy_fresh ▸ nodup_untaught _ _) (fun _ _ grounded => earlier_filled grounded) (easy_order problem there)
    done.begin grounded_start can

/-- What comes before multiplying with carrying, in the order of the DAG. -/
def earlier : List (Step Mark) := timesTables ++ (addingTheCarry ++ withoutCarrying)

theorem later_mem (step : Step Mark) : step ∈ earlier ++ withCarrying ↔ step ∈ inSteps := by simp [earlier, inSteps, or_assoc]

/-- With all the rules, however they are arranged. -/
theorem all_suits {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) : Suits known skill problems :=
  suits (fun step => (same step).mp) fun _ _ place due => (same _).mpr (later_enough place due)

theorem all_masters {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) : Masters subject (steps known) (steps skill) 20 (each problems) :=
  (all_suits same).masters few_blanks fun step member => all_come step ((same step).mp (List.mem_append_right _ member))

theorem with_load : load subject (steps earlier) (steps withCarrying) 20 (each problems) ≤ 13 :=
  (all_suits later_mem).load_most (parts := 8) (by decide) (fun step member => small_looks step ((later_mem step).mp (List.mem_append_right _ member))) later_news

/-! Which skills help which. -/

/-- 12 × 5 can't be done without adding the carry. The learner has to add the carry of 0 to the product 10, and that is one of the sums that
`addingTheCarry` teaches. -/
theorem carry_helps : Helps subject (steps (timesTables ++ withoutCarrying)) (steps addingTheCarry) (steps withCarrying) (each problems) :=
  have suits_ : Suits (timesTables ++ withoutCarrying ++ addingTheCarry) withCarrying problems := all_suits fun step => by simp only [inSteps, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [inSteps, List.mem_append]; grind) (pair := (.multiply (12, ⟨5, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 1 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

/-- Without multiplying without carrying, the learner doesn't know how to start. -/
theorem without_helps : Helps subject (steps (timesTables ++ addingTheCarry)) (steps withoutCarrying) (steps withCarrying) (each problems) :=
  have suits_ : Suits (timesTables ++ addingTheCarry ++ withoutCarrying) withCarrying problems := all_suits fun step => by simp only [inSteps, List.mem_append]
  helps_of_wrong subject (all_masters fun step => by simp only [inSteps, List.mem_append]) (pair := (.multiply (12, ⟨5, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 1 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

/-- 10 × 2 can't be done without the times tables. -/
theorem tables_help : Helps subject (steps []) (steps timesTables) (steps withoutCarrying) (each easy) :=
  helps_of_wrong subject without_masters (pair := (.multiply (10, ⟨2, by decide⟩), 1)) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (without_suits.completes _ (by decide +kernel)) (without_suits.written _ (by decide +kernel)) (place := site 0 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

/-- Adding the carry never comes up when nothing is carried. -/
theorem carry_no_help : ¬ Helps subject (steps timesTables) (steps addingTheCarry) (steps withoutCarrying) (each easy) := by
  have same : ∀ step ∈ timesTables ++ addingTheCarry ++ withoutCarrying, step ∈ inSteps := fun step member => List.mem_append_left _ member
  have fine : Suits (timesTables ++ addingTheCarry) withoutCarrying easy := suits same fun problem there place due => by
    have := easy_enough there place due
    simp only [List.mem_append] at this ⊢; grind
  refine not_helps subject (finished := finals) (places := placesOf) (writer := writers) ?_ ?_ ?_ (by decide +kernel) (by decide +kernel)
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact fine.completes _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact fine.written _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact easy_enough there

/-! Comparing the DAGs. -/

/-- Multiplying a number by one digit from 2 to 9. -/
def multiplication (_ : Unit) : Contracts.Task Problem Nat := ⟨⟨(0, ⟨2, by decide⟩)⟩, fun problem answer => answer = problem.1 * problem.2.val, fun _ => ⟨_, rfl⟩⟩

inductive Kind where
  | number
  | multiplier

def Value : Kind → Type
  | .number => Nat
  | .multiplier => {multiplier : Nat // multiplier ∈ multipliers}

def content : Content (fun _ : Unit => Problem) (fun _ => Nat) where
  Kind := Kind
  Value := Value
  question _ problem := [⟨.number, problem.1⟩, ⟨.multiplier, problem.2⟩]
  answer _ result := [⟨.number, result⟩]

def tasks : Unit → Question → Prop := fun _ question => ∃ problem, question = .multiply problem

/-- The multiplier goes under the units, next to a cross, and there is a line under each digit of the number. The answer goes in row 5. -/
def sheet : Sheet Mark where
  sign := some ({ first := (0, 1) }, cross)
  value index := { first := (-1, index), step := (-1, 0) }
  beside index := if index = 0 then some ((0, 2), line) else none
  answer index := { first := (if index = 0 then -1 else 0, 5), step := (-1, 0) }

theorem along (index place : Nat) : (sheet.value index).at 0 place = (-1 - (place : Int), (index : Int)) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; omega
theorem answers (place : Nat) : (sheet.answer 0).at 0 place = (-1 - (place : Int), 5) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; omega

theorem drawn (problem : Problem) (site : Site) : (page problem).at site = (sheet.page 0 [(digits problem.1).map digit, [digit problem.2.val]]).at site := by
  obtain ⟨x, y⟩ := site
  simp only [Sheet.page, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Page.at_append,
    Sheet.at_underlined (sheet := sheet) (index := 0) (right := -1) (row := 0) (along 0) rfl, Sheet.at_draw (sheet := sheet) (index := 0 + 1) (right := -1) (row := 1) (along 1) rfl]
  rw [given_at true]
  have sign : Page.at (sheet.printed 0) (x, y) = if x = 0 ∧ y = 1 then some cross else none := by
    rw [show sheet.printed 0 = [((0, 1), cross)] from rfl]; simp only [Page.at_cons, Page.at_nil, Prod.mk.injEq, eq_comm (a := (0 : Int)), eq_comm (a := (1 : Int))]
  rw [sign]
  by_cases here : x = 0 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := here; simp [at_cross]
  rw [ite_eq_right here, Option.none_or]
  by_cases second : x = -1 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := second; simp [at_multiplier]
  have rest : (if y = 1 ∧ x ≤ -1 then [digit problem.2.val][(-1 - x).toNat]? else none) = none := by
    split
    · rw [List.getElem?_eq_none]; simp; omega
    · rfl
  refine Eq.trans ?_ ((show ∀ one other : Option Mark, other = none → one = one.or other from fun _ _ none_ => by rw [none_, Option.or_none]) _ _ rest)
  by_cases left : x < 0
  · by_cases few : (-1 - x).toNat < size problem
    · have few' : (-1 - x).toNat < width problem.1 := few
      by_cases top : y = 0
      · subst top
        rw [ite_eq_left (.inr (.inr ⟨left, few, .inl rfl⟩)), at_digit left few]
        simp [show x ≤ -1 by omega, digits, few']
      · by_cases low : y = 2
        · subst low
          rw [ite_eq_left (.inr (.inr ⟨left, few, .inr rfl⟩)), at_line left few]
          simp [show x ≤ -1 by omega, digits, few']
        · rw [ite_eq_right (by omega)]; simp [top, low]
    · have past : width problem.1 ≤ (-1 - x).toNat := Nat.le_of_not_lt few
      rw [ite_eq_right (by omega)]
      simp [digits, List.getElem?_eq_none, past]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Numbers are written with no more digits than they need. -/
def word : ∀ kind, Value kind → List Mark
  | .number, number => (digits number).map digit
  | .multiplier, multiplier => [digit multiplier.val]

def asks : Asks multiplication content subject tasks := .plain word
  (fun kind value other same => match kind, value, other, same with
    | .number, one, two, same => word_apart digit (fun same => by injection same) one two same
    | .multiplier, _, _, same => Subtype.ext (by injection List.singleton_inj.mp same))
  (fun _ => sheet) (fun _ => ⟨fun _ same => (by cases same; rfl), fun _ => ⟨rfl, rfl⟩⟩) (fun _ problem => .multiply problem) (fun _ _ => Iff.rfl) (fun _ problem site => drawn problem site) (by
    intro _ problem one other first second ⟨x, y⟩ here there less
    match one, other with
    | 0, 1 =>
      rw [Sheet.at_underlined (sheet := sheet) (index := 0) (right := -1) (row := 0) (along 0) rfl, Sheet.at_draw (sheet := sheet) (index := 1) (right := -1) (row := 1) (along 1) rfl]
      by_cases row : y = 1
      · left; subst row; simp
      · right; rw [ite_eq_right (by omega)]
    | _ + 1, 1 => omega
    | _, 0 => omega
    | _, _ + 2 => cases there) (by
    intro _ problem last fine
    simp only [subject, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fine
    obtain ⟨after, fine⟩ := fine
    refine ⟨_, rfl, fun index value here => ?_, Sheet.separate_one, after⟩
    match index with
    | _ + 1 => cases here
    | 0 =>
      cases here
      have high := (multiplier_bounds problem).2
      have low := (multiplier_bounds problem).1
      have wide : width (problem.1 * problem.2.val) ≤ size problem + 1 := by
        refine width_le (by omega) ?_
        rw [Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le (lt_width problem.1) (by omega) (by decide)
      refine ⟨fun same => by have := congrArg List.length same; simp [word, digits] at this; have := width_pos (problem.1 * problem.2.val); omega, ?_, fun place _ => ?_, by decide,
        fun _ mark here => absurd (here.symm.trans after) nofun⟩
      rotate_left
      · refine (drawn problem _).symm.trans ?_
        rw [show (sheet.answer 0).at 0 place = (((sheet.answer 0).at 0 place).1, ((sheet.answer 0).at 0 place).2) from rfl, given_at true]
        rw [ite_eq_right (by simp [sheet, Track.at, Place.site])]
      refine reads_digits answers fun column few => (fine column (by have : column ≤ width (problem.1 * problem.2.val) := few; omega)).trans ?_
      have same : (column < size problem ∨ problem.1 * problem.2.val / 10 ^ column ≠ 0) ↔ column < width (problem.1 * problem.2.val) := by
        refine ⟨fun which => ?_, fun inside => (lt_width_iff.mp inside).imp (fun zero => by have := size_pos problem; omega) id⟩
        refine lt_width_iff.mpr (which.elim (fun inside => (lt_width_iff.mp inside).imp id fun some_ none_ => some_ ?_) .inr)
        have := (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp none_
        exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) this)
      by_cases inside : column < width (problem.1 * problem.2.val)
      · rw [ite_eq_left (same.mpr inside), ite_eq_left inside]; rfl
      · rw [ite_eq_right (mt same.mp inside), ite_eq_right inside])

/-- The three DAGs of `Multiplying.lean`, for a learner who works in the way described in `Effort.lean`. -/
def gradually : Course (learner subject tasks) SmallSkill :=
  { dag := gradual.dag, part := fun skill => steps (gradual.part skill), anchor := fun _ => .withCarrying, taught := fun _ => by simp [gradual] }
def atOnceWith : Course (learner subject tasks) Skill :=
  { dag := whole.dag, part := fun skill => steps (whole.part skill), anchor := fun _ => .multiplying, taught := fun _ => by simp [whole, short] }
def atOnceWithout : Course (learner subject tasks) Skill :=
  { dag := short.dag, part := fun skill => steps (short.part skill), anchor := fun _ => .multiplying, taught := fun _ => by simp [short] }

instance (first second : SmallSkill) : Decidable (gradually.dag.before first second) :=
  inferInstanceAs (Decidable ((first = .timesTables ∧ second = .withoutCarrying) ∨ (first ≠ .withCarrying ∧ second = .withCarrying)))
instance (first second : Skill) : Decidable (atOnceWith.dag.before first second) := inferInstanceAs (Decidable (first = .timesTables ∧ second = .multiplying))
instance (first second : Skill) : Decidable (atOnceWithout.dag.before first second) := inferInstanceAs (Decidable (first = .timesTables ∧ second = .multiplying))

theorem solved_by {sums : Bool} {all : List (Step Mark)} (enough : Enough sums all) (problem : Problem) :
    EndsRight (steps all) (subject.right (.multiply problem)) (blanks sums problem).length (subject.start (.multiply problem)) :=
  ends_of_over (fills enough problem).over_within fun _ reaches over => finished_right ((fills enough problem).ends reaches over)

/-- The questions of each skill: its facts, its sums, the easy multiplications, and then all of them. -/
def questions : SmallSkill → Weights Question
  | .timesTables => tableQuestions
  | .addingTheCarry => carryQuestions
  | .withoutCarrying => each easy
  | .withCarrying => each problems

theorem before_with : known gradually .withCarrying = steps earlier := by
  show steps timesTables ++ (steps addingTheCarry ++ (steps withoutCarrying ++ [])) = _; rw [List.append_nil, earlier, steps_append, steps_append]
theorem before_without : known gradually .withoutCarrying = steps timesTables := List.append_nil _

/-- A skill that is mastered on whole multiplications with all the rules puts them together. -/
theorem anchors {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) :
    Anchors subject (steps known) (steps skill) 20 (each problems) fun page => ∃ question, tasks () question ∧ page = subject.page question := by
  have masters := all_masters same
  refine ⟨masters, fun pair member => ?_, fun _ _ _ _ entry member _ => ?_⟩
  · obtain ⟨problem, _, rfl⟩ := mem_each member; exact ⟨_, ⟨problem, rfl⟩, rfl⟩
  · rw [← steps_append] at member ⊢
    obtain ⟨step, known_, rfl⟩ := List.mem_map.mp member
    obtain ⟨problem, there, place, due, writes⟩ := all_come step ((same _).mp known_)
    have listed : (.multiply problem, 1) ∈ each problems := List.mem_map.mpr ⟨problem, there, rfl⟩
    exact ⟨_, listed, writes ▸ comes_up subject ((all_suits same).completes problem there) ((all_suits same).written problem there) (steps_append ▸ masters.ends _ listed) due⟩

theorem gradually_works : Works gradually questions 20 where
  covers := by
    have solves : ∀ {skills : SmallSkill → Prop}, (∀ skill, skills skill) → gradually.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved_by inSteps_enough problem⟩
      simp only [inSteps, steps_append, List.mem_append]
      constructor
      · rintro (((member | member) | member) | member)
        · exact ⟨.timesTables, every _, member⟩
        · exact ⟨.addingTheCarry, every _, member⟩
        · exact ⟨.withoutCarrying, every _, member⟩
        · exact ⟨.withCarrying, every _, member⟩
      · rintro ⟨_ | _ | _ | _, _, member⟩
        · exact .inl (.inl (.inl member))
        · exact .inl (.inl (.inr member))
        · exact .inl (.inr member)
        · exact .inr member
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, gradually, gradual]), solves (by intro skill; cases skill <;> simp [Course.all, gradually, gradual])⟩
  mastered := by
    rintro (_ | _ | _ | _) _
    · exact tables_masters
    · exact adding_masters
    · rw [before_without]; exact without_masters
    · rw [before_with]; exact all_masters later_mem
  anchored := by rintro ⟨⟩; show Anchors subject (known gradually .withCarrying) (steps withCarrying) 20 (each problems) _; rw [before_with]; exact anchors later_mem

/-- A number for each rule, so that telling them apart is quick. -/
def key (step : Step Mark) : Nat :=
  let sign : Sign Mark → Nat
    | .mark (.digit value) => 10 * value + 1
    | .mark (.product value) => 10 * value + 2
    | .mark (.sum value) => 10 * value + 3
    | .mark (.carry value) => 10 * value + 4
    | .mark (.times value) => 10 * value + 5
    | .mark .line => 6
    | .mark .cross => 7
    | _ => 0
  step.sees.foldl (fun sofar look => 1000 * sofar + (look.2.map sign).getD 8) (match step.does with | .write _ mark => sign mark | .hold _ => 0)

theorem tables_cost : learning [] (steps timesTables) = 480 := (learning_all (known := []) key (by decide +kernel)).trans (by decide +kernel)
theorem adding_cost : learning [] (steps addingTheCarry) = 1476 := (learning_all (known := []) key (by decide +kernel)).trans (by decide +kernel)
theorem without_cost : learning (steps timesTables) (steps withoutCarrying) = 217 := (learning_all key (by decide +kernel)).trans (by decide +kernel)

theorem with_cost : learning (steps earlier) (steps withCarrying) = 712 := (learning_all key (by decide +kernel)).trans (by decide +kernel)
theorem whole_cost : learning (steps timesTables) (steps rest) = 2405 := (learning_all key (by decide +kernel)).trans (by decide +kernel)
theorem short_cost : learning (steps timesTables) (steps allAtOnce) = 3470 := (learning_all key (by decide +kernel)).trans (by decide +kernel)

/-- `gradual` and `whole` teach the same rules, so these cost the same. Without the sums there are more rules, and each has more to look at. -/
theorem costs : totalLearning gradually = 2885 ∧ totalLearning atOnceWith = 2885 ∧ totalLearning atOnceWithout = 3950 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [totalLearning, show gradually.dag.vertices = [.timesTables, .addingTheCarry, .withoutCarrying, .withCarrying] from rfl, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, before_without, before_with, show known gradually .timesTables = [] from rfl, show known gradually .addingTheCarry = [] from rfl,
      show gradually.part .timesTables = steps timesTables from rfl, show gradually.part .addingTheCarry = steps addingTheCarry from rfl,
      show gradually.part .withoutCarrying = steps withoutCarrying from rfl, show gradually.part .withCarrying = steps withCarrying from rfl, tables_cost, adding_cost, without_cost, with_cost, Nat.reduceAdd]
  · simp only [totalLearning, show atOnceWith.dag.vertices = [.timesTables, .multiplying] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show known atOnceWith .timesTables = [] from rfl, show known atOnceWith .multiplying = steps timesTables from List.append_nil _,
      show atOnceWith.part .timesTables = steps timesTables from rfl, show atOnceWith.part .multiplying = steps rest from rfl, tables_cost, whole_cost, Nat.reduceAdd]
  · simp only [totalLearning, show atOnceWithout.dag.vertices = [.timesTables, .multiplying] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show known atOnceWithout .timesTables = [] from rfl, show known atOnceWithout .multiplying = steps timesTables from List.append_nil _,
      show atOnceWithout.part .timesTables = steps timesTables from rfl, show atOnceWithout.part .multiplying = steps allAtOnce from rfl, tables_cost, short_cost, Nat.reduceAdd]

theorem gradually_load : loadOfTaught gradually questions 20 ≤ 14 := by
  refine highest_le_of fun value member => ?_
  obtain ⟨skill, _, rfl⟩ := List.mem_map.mp member
  cases skill with
  | timesTables => exact Nat.le_trans (simple_load tables_simple) (by decide)
  | addingTheCarry => exact Nat.le_trans (simple_load adding_simple) (by decide)
  | withoutCarrying => rw [before_without]; exact without_load
  | withCarrying => rw [before_with]; exact Nat.le_trans with_load (by decide)

/-- Questions that look like a whole multiplication are one. -/
theorem whole_questions {weights : Weights Question} (tasks_ : ∀ pair ∈ weights, ∃ question, tasks () question ∧ subject.page pair.1 = subject.page question) :
    Multiplies weights := by
  intro pair member
  obtain ⟨_, ⟨problem, rfl⟩, same⟩ := tasks_ pair member
  have here : ((0, 1), cross) ∈ subject.page pair.1 := by
    rw [same]; exact Page.mem_of_at (by show (page problem).at (0, 1) = _; rw [given_at true]; simp [at_cross])
  cases question : pair.1 with
  | fact value multiplier => rw [question] at here; simp [subject] at here
  | add value over => rw [question] at here; simp [subject] at here
  | write value => rw [question] at here; simp [subject] at here
  | multiply other => exact ⟨other, rfl⟩

/-- Learning the same rules at once, on any questions, has a load of at least 14. -/
theorem whole_load {theirs : Skill → Weights Question} {count : Nat} (works : Works atOnceWith theirs count) : 14 ≤ loadOfTaught atOnceWith theirs count := by
  have before : known atOnceWith .multiplying = steps timesTables := List.append_nil _
  have masters := works.mastered .multiplying (by simp [atOnceWith, whole, short])
  rw [before] at masters
  refine le_highest (List.mem_map.mpr ⟨.multiplying, by simp [atOnceWith, whole, short], rfl⟩) ?_
  rw [before]; exact rest_load (whole_questions (works.anchored ()).2.1) masters

/-- The other DAG can be learned, for example on the same questions. -/
def sameQuestions : Skill → Weights Question
  | .timesTables => tableQuestions
  | .multiplying => each problems

theorem other_works : Works atOnceWith sameQuestions 20 where
  covers := by
    have solves : ∀ {skills : Skill → Prop}, (∀ skill, skills skill) → atOnceWith.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps (timesTables ++ rest), _, fun entry => ?_, solved_by rest_enough problem⟩
      rw [steps_append, List.mem_append]
      constructor
      · rintro (member | member)
        · exact ⟨.timesTables, every _, member⟩
        · exact ⟨.multiplying, every _, member⟩
      · rintro ⟨_ | _, _, member⟩
        · exact .inl member
        · exact .inr member
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, atOnceWith, whole, short]), solves (by intro skill; cases skill <;> simp [Course.all, atOnceWith, whole, short])⟩
  mastered := by
    rintro (_ | _) _
    · exact tables_masters
    · rw [show known atOnceWith .multiplying = steps timesTables from List.append_nil _]; exact all_masters fun step => by simp [whole, inSteps, or_assoc, atOnceWith]
  anchored := by
    rintro ⟨⟩
    show Anchors subject (known atOnceWith .multiplying) (steps rest) 20 (each problems) _
    rw [show known atOnceWith .multiplying = steps timesTables from List.append_nil _]
    exact anchors fun step => by simp [rest, inSteps, or_assoc]

/-- Splitting the skill doesn't raise the load of what the skills teach, whichever questions the other DAG uses: it is at most 14 against at least 14.
Both cost the same to learn, apart from what is new again. -/
theorem split_no_heavier {theirs : Skill → Weights Question} {count : Nat} (works : Works atOnceWith theirs count) :
    loadOfTaught gradually questions 20 ≤ loadOfTaught atOnceWith theirs count ∧ totalLearning gradually = totalLearning atOnceWith :=
  ⟨Nat.le_trans gradually_load (whole_load works), costs.1.trans costs.2.1.symm⟩

/-- Without the sums, the DAG still covers multiplying by one digit. -/
theorem without_sums_covers : atOnceWithout.Valid := by
  have solves : ∀ {skills : Skill → Prop}, (∀ skill, skills skill) → atOnceWithout.Solves skills () := by
    rintro skills every ⟨_, problem, rfl⟩
    refine ⟨steps atOnce, _, fun entry => ?_, solved_by atOnce_enough problem⟩
    rw [atOnce, steps_append, List.mem_append]
    constructor
    · rintro (member | member)
      · exact ⟨.timesTables, every _, member⟩
      · exact ⟨.multiplying, every _, member⟩
    · rintro ⟨_ | _, _, member⟩
      · exact .inl member
      · exact .inr member
  rintro ⟨⟩
  exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, atOnceWithout, short]), solves (by intro skill; cases skill <;> simp [Course.all, atOnceWithout, short])⟩


/-! Every edge of `gradual` helps. -/

/-- No skill comes between the two. -/
theorem direct {first second : SmallSkill} (edge : (first, second) ∈ [(SmallSkill.addingTheCarry, SmallSkill.withCarrying),
    (.withoutCarrying, .withCarrying), (.timesTables, .withoutCarrying)] := by decide) :
    ¬ ∃ middle, gradually.dag.before first middle ∧ gradually.dag.before middle second := by
  rintro ⟨middle, one, two⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at edge
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases middle <;> simp [gradually, gradual] at one two

theorem edge_carry : EdgeHelps gradually questions .addingTheCarry .withCarrying := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, direct⟩, ?_⟩
  rw [show knownWithout gradually .addingTheCarry .withCarrying = steps (timesTables ++ withoutCarrying) from
    (congrArg (steps timesTables ++ ·) (List.append_nil _)).trans steps_append.symm]
  exact carry_helps

theorem edge_without : EdgeHelps gradually questions .withoutCarrying .withCarrying := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, direct⟩, ?_⟩
  rw [show knownWithout gradually .withoutCarrying .withCarrying = steps (timesTables ++ addingTheCarry) from
    (congrArg (steps timesTables ++ ·) (List.append_nil _)).trans steps_append.symm]
  exact without_helps

theorem edge_tables : EdgeHelps gradually questions .timesTables .withoutCarrying := by
  refine ⟨⟨.inl ⟨rfl, rfl⟩, direct⟩, ?_⟩
  rw [show knownWithout gradually .timesTables .withoutCarrying = [] from rfl]
  exact tables_help


end Ink.MultiplyingEffort
