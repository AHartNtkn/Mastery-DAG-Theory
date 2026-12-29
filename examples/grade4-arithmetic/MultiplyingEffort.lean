import Multiplying
import FillingEffort
import Comparing

/-! Draft: splitting “multiplying by one digit” into smaller skills is better than teaching the same rules at once.

`split_better` compares `gradual` with `whole` from `Multiplying.lean`. The author of the other DAG may pick any
questions for its skills. `gradual` costs at most 7118 to learn, and the other DAG at least 7422. The maximum load is at most 11, against at
least 11. So the split is proved to lower the learning cost, and not to raise the load. The other DAG isn't allowed to split the skill in some
other way, and the measure tends to favor smaller skills.

`short`, which never forms the sums, costs at least 8880. Its load isn't settled here, and it is calculated to be lower than that of
`gradual`. So neither of those two is shown to be better.

Which skills help which is proved for the questions given here. Multiplying with carrying needs both adding the carry and multiplying without
carrying, which in turn needs the times tables. Adding the carry doesn't help with multiplying without carrying. In these DAGs the learner
knows nothing but the skills for multiplying. `ColumnsDraft.lean` proves the same edges for a learner who also knows what comes before them in
`DAG.md`.

In all of these DAGs the learner writes down a carry of 0 and adds it, also in multiplying without carrying. A learner who skipped it there
would have to learn later when to look at the carry.

Checking this takes several minutes and gigabytes of memory. `build.sh` leaves this file out. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.MultiplyingEffort

open Multiplying Decimal Columns Columns.Mark Mastery

/-- A fact from the times tables, adding a carry to a product in its column, or multiplying a number by one digit. -/
inductive Question where
  | fact (value multiplier : Nat)
  | add (value over : Nat)
  | multiply (problem : Problem)

/-- The page and the answer that is wanted. For a multiplication, the digits of the product have to be in the answer row. -/
def subject : Subject Mark Question where
  page
    | .fact value multiplier => [((0, 0), digit value), ((0, -2), times multiplier)]
    | .add value over => [((0, 3), product value), ((0, -1), carry over)]
    | .multiply problem => page problem
  right
    | .fact value multiplier, page => page.at (0, 3) = some (product (value * multiplier))
    | .add value over, page => page.at (0, 4) = some (sum (value + over))
    | .multiply problem, page =>
      let answer := problem.1 * problem.2.val
      (List.range (size problem + 1)).all fun column => page.at (site column 5) =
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
  intro column few
  by_cases inside : column < size problem
  · rw [ite_eq_left (.inl inside), ← digit_is]
    exact (at_answer (by omega) (by omega)).trans (by rw [show (-1 - (-1 - (column : Int))).toNat = column by omega])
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
    else if sums then see [((0, 4), sum (columnSum problem (column - 1)))] (-1, -1) (carry over)
    else see [((0, 3), product (digitOf problem.1 (column - 1) * problem.2.val)), ((0, -1), carry (carryInto problem (column - 1)))] (-1, -1) (carry over)
  else if place.2 = 3 then fact (digitOf problem.1 column) problem.2.val
  else if place.2 = 4 then add here over
  else if column = size problem then lastCarry over
  else if sums then see [((0, 4), sum (columnSum problem column))] (0, 5) (digit (columnSum problem column % 10))
  else see [((0, 3), product here), ((0, -1), carry over)] (0, 5) (digit (columnSum problem column % 10))

theorem written {sums : Bool} {all : List (Step Mark)} (rules : ∀ step ∈ all, Rule sums step) (problem : Problem) :
    Written all (page problem) (finished sums problem) (ruleAt sums problem) := by
  intro now midway move can
  simp only [moves, List.mem_flatMap, List.mem_map] at can
  obtain ⟨step, member, ⟨x, y⟩, _, act, offers, rfl⟩ := can
  obtain ⟨far, first, rest, target, mark, rfl⟩ := seeing (rules _ member)
  obtain ⟨seen, blank, made⟩ := see_here.mp offers
  have goes : (⟨see ((far, some first) :: rest) target mark, (x, y), act⟩ : Move Mark).site = shift (x, y) target := by simp [Move.site, made]
  rw [goes]
  dsimp only
  have rule := rules _ member
  have fine := right problem rule now midway (x, y) seen blank
  have known : ∀ {look : Site × Mark}, (look.1, some look.2) ∈ (far, some first) :: rest → finished sums problem (shift (x, y) look.1) = some look.2 :=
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
    obtain ⟨one, two⟩ := of_cross (known (look := ((0, 1), cross)) (by simp))
    simp only [Int.add_zero] at one two
    obtain rfl : y = 0 := by omega
    subst one
    simp [ruleAt, shift]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨one, two⟩ := of_cross (known (look := ((0, 1), cross)) (by simp))
    have three := of_digit (known (look := ((-1, 1), digit multiplier)) (by simp))
    simp only [Int.add_zero] at one two three
    obtain rfl : y = 0 := by omega
    subst one
    obtain rfl : multiplier = problem.2.val := by omega
    simp [ruleAt, shift]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨left, row, few, rfl⟩ := of_times (known (look := ((0, -2), times multiplier)) (by simp))
    simp only [Int.add_zero] at left row few
    obtain rfl : y = 0 := by omega
    have : (-1 - (x + -1)).toNat ≠ 0 := by omega
    simp [ruleAt, shift, this]
  · rw [same]
    obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
    rw [sees] at known
    obtain ⟨left, row, few, over⟩ := of_carry (known (look := ((0, -1), carry (value + 1))) (by simp))
    simp only [Int.add_zero] at left row few over
    obtain rfl : y = 0 := by omega
    have last : (-1 - x).toNat = size problem := by
      refine Nat.le_antisymm few (Nat.le_of_not_lt fun less => ?_)
      have gone := fine.2 (0, 2) (by rw [sees]; simp)
      simp only [shift, Int.add_zero, Int.zero_add] at gone
      rw [at_line left less] at gone; cases gone
    simp [ruleAt, shift, last, over]
  · cases sums with
    | true =>
      rcases rule with ⟨value, over, same⟩ | ⟨value, member⟩
      · rw [same]
        obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same
        rw [sees] at known
        obtain ⟨left, row, few, one⟩ := of_product (known (look := ((0, 3), product value)) (by simp))
        obtain ⟨_, _, _, two⟩ := of_carry (known (look := ((0, -1), carry over)) (by simp))
        simp only [Int.add_zero] at left row few one two
        obtain rfl : y = 0 := by omega
        subst one two
        simp [ruleAt, shift]
      · simp only [Multiplying.split, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same <;> rw [same] <;>
          obtain ⟨sees, rfl, rfl⟩ := see_inj.mp same <;> rw [sees] at known <;>
          obtain ⟨_, left, row, few, one⟩ := of_sum (known (look := ((0, 4), sum value)) (by simp)) <;>
          simp only [Int.add_zero] at left row few one <;>
          obtain rfl : y = 0 := by omega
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
        obtain ⟨left, row, few, one⟩ := of_product (known (look := ((0, 3), product value)) (by simp)) <;>
        obtain ⟨_, _, _, two⟩ := of_carry (known (look := ((0, -1), carry over)) (by simp)) <;>
        simp only [Int.add_zero] at left row few one two <;>
        obtain rfl : y = 0 := by omega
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
    see [((0, 4), sum (columnSum problem column))] (-1, -1) (carry (carryInto problem (column + 1))) := by
  simp only [ruleAt, site, back]; simp

theorem rule_carry_once (column : Nat) : ruleAt false problem (site (column + 1) (-1)) =
    see [((0, 3), product (digitOf problem.1 column * problem.2.val)), ((0, -1), carry (carryInto problem column))] (-1, -1) (carry (carryInto problem (column + 1))) := by
  simp only [ruleAt, site, back]; simp

theorem rule_last : ruleAt sums problem (site (size problem) 5) = lastCarry (carryInto problem (size problem)) := by
  simp only [ruleAt, site, back]; simp

theorem rule_answer {column : Nat} (few : column < size problem) : ruleAt true problem (site column 5) =
    see [((0, 4), sum (columnSum problem column))] (0, 5) (digit (columnSum problem column % 10)) := by
  simp only [ruleAt, site, back]; simp [Nat.ne_of_lt few]

theorem rule_answer_once {column : Nat} (few : column < size problem) : ruleAt false problem (site column 5) =
    see [((0, 3), product (digitOf problem.1 column * problem.2.val)), ((0, -1), carry (carryInto problem column))] (0, 5) (digit (columnSum problem column % 10)) := by
  simp only [ruleAt, site, back]; simp [Nat.ne_of_lt few]

variable (grounded : Grounded (page problem) (ruleAt sums problem) now)
include grounded

theorem times_before {column : Nat} (here : now.at (site (column + 1) (-2)) ≠ none) : now.at (site column (-2)) ≠ none :=
  cue_there grounded (by decide) here (rule_times column) column (-2) (0, -2) (by simp [site, shift]; omega) (List.mem_cons_self ..)

theorem product_before {column : Nat} (here : now.at (site column 3) ≠ none) : now.at (site column (-2)) ≠ none :=
  cue_there grounded (by decide) here (rule_product column) column (-2) (0, -2) (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem sum_before {column : Nat} (here : now.at (site column 4) ≠ none) : now.at (site column 3) ≠ none ∧ now.at (site column (-1)) ≠ none :=
  ⟨cue_there grounded (by decide) here (rule_sum column) column 3 (0, 3) (by simp [site, shift]) (List.mem_cons_self ..),
    cue_there grounded (by decide) here (rule_sum column) column (-1) (0, -1) (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

theorem last_before (here : now.at (site (size problem) 5) ≠ none) : now.at (site (size problem) (-1)) ≠ none :=
  cue_there grounded (by decide) here rule_last (size problem) (-1) (0, -1) (by simp [site, shift]) (List.mem_cons_self ..)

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
    have sum := cue_there grounded (by decide) here (rule_answer few) count 4 (0, 4) (by simp [site, shift]) (List.mem_cons_self ..)
    have := sum_before grounded sum
    exact List.forall_mem_cons.mpr ⟨sum, column_before grounded this.2 this.1⟩
  | false =>
    exact column_before grounded
      (cue_there grounded (by decide) here (rule_answer_once few) count (-1) (0, -1) (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (cue_there grounded (by decide) here (rule_answer_once few) count 3 (0, 3) (by simp [site, shift]) (List.mem_cons_self ..))

theorem carry_before {sums : Bool} {problem : Problem} {now : Page Mark} (grounded : Grounded (page problem) (ruleAt sums problem) now) {count : Nat}
    (here : now.at (site (count + 1) (-1)) ≠ none) : ∀ place ∈ before sums count, now.at place ≠ none := by
  cases sums with
  | true =>
    have sum := cue_there grounded (by decide) here (rule_carry count) count 4 (0, 4) (by simp [site, shift]; omega) (List.mem_cons_self ..)
    have := sum_before grounded sum
    exact List.forall_mem_cons.mpr ⟨sum, column_before grounded this.2 this.1⟩
  | false =>
    exact column_before grounded
      (cue_there grounded (by decide) here (rule_carry_once count) count (-1) (0, -1) (by simp [site, shift]; omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (cue_there grounded (by decide) here (rule_carry_once count) count 3 (0, 3) (by simp [site, shift]; omega) (List.mem_cons_self ..))

/-! At least this much has to be learned, whatever the questions are. -/

/-- A limit for what a rule costs: its own cue, and the new rules that are always used before it. A carry other than 0 comes from the column
before. -/
def below (sums : Bool) (step : Step Mark) : Nat := match step.sees with
  | [(_, some (.mark (.product _))), (_, some (.mark (.carry over)))] => if over = 0 then 11 else if sums then 20 else 17
  | [(_, some (.mark (.sum _)))] => 11
  | [(_, some (.mark (.carry _))), (_, none), _] => if sums then 20 else 17
  | [(_, some (.mark (.times _))), (_, some (.mark .line))] => 8
  | _ => step.least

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

/-- Everything but the times tables is new. -/
def OnlyFacts (all new : List (Step Mark)) : Prop := ∀ step ∈ all, step ∉ new → ∃ value multiplier, step = fact value multiplier

/-- How long the rule for this row takes while it is new. -/
def slow (row : Int) : Nat := if row = -2 ∨ row = 4 then 3 else if row = -1 then 2 else 1

section Least

variable {sums : Bool} {all new : List (Step Mark)} (enough : Enough sums all) (facts : OnlyFacts all new) {problem : Problem}
include enough facts

theorem slow_waits {count : Nat} {row : Int} (member : site count row ∈ blanks sums problem) : slow row ≤ waits new (ruleAt sums problem (site count row)) := by
  have there := ruleAt_mem enough member
  have fresh_ : (∀ value multiplier, ruleAt sums problem (site count row) ≠ fact value multiplier) → ruleAt sums problem (site count row) ∈ new :=
    fun other => Classical.byContradiction fun gone => by obtain ⟨_, _, same⟩ := facts _ there gone; exact other _ _ same
  unfold slow
  split
  · rename_i which
    rcases which with rfl | rfl
    · cases count with
      | zero =>
        have same : ruleAt sums problem (site 0 (-2)) = note problem.2.val := by simp [ruleAt, site]
        rw [waits, ite_eq_left (fresh_ (by rw [same]; intro _ _ same; simp [note, fact, see_inj] at same)), same]; simp [Step.parts, note, see]
      | succ count =>
        rw [waits, ite_eq_left (fresh_ (by rw [rule_times]; intro _ _ same; simp [noteNext, fact, see_inj] at same)), rule_times]; simp [Step.parts, noteNext, see]
    · rw [waits, ite_eq_left (fresh_ (by rw [rule_sum]; intro _ _ same; simp [Multiplying.add, fact, see_inj] at same)), rule_sum]; simp [Step.parts, Multiplying.add, see]
  · split
    · rename_i which
      subst which
      cases count with
      | zero =>
        have same : ruleAt sums problem (site 0 (-1)) = firstCarry := by simp [ruleAt, site]
        rw [waits, ite_eq_left (fresh_ (by rw [same]; intro _ _ same; simp [firstCarry, fact, see_inj] at same)), same]; simp [Step.parts, firstCarry, see]
      | succ count =>
        cases sums with
        | true => rw [waits, ite_eq_left (fresh_ (by rw [rule_carry]; intro _ _ same; simp [fact, see_inj] at same)), rule_carry]; simp [Step.parts, see]
        | false => rw [waits, ite_eq_left (fresh_ (by rw [rule_carry_once]; intro _ _ same; simp [fact, see_inj] at same)), rule_carry_once]; simp [Step.parts, see]
    · unfold waits; split <;> omega

/-- A rule waits for everything that has to be there before it. -/
theorem least_with {use : Site} {list : List (Nat × Int)} (distinct : (list.map fun place => site place.1 place.2).Nodup)
    (inside : ∀ place ∈ list, site place.1 place.2 ∈ blanks sums problem) (apart : use ∉ list.map fun place => site place.1 place.2)
    (first : ∀ now, Grounded (page problem) (ruleAt sums problem) now → now.at use ≠ none → ∀ place ∈ list.map fun place => site place.1 place.2, now.at place ≠ none)
    {way : List (Move Mark)} (can : Way (steps all) ⟨page problem, []⟩ way) (used : ∃ move ∈ way, move.site = use) :
    (ruleAt sums problem use).least + (list.map fun place => slow place.2).sum ≤ charge (steps new) (.step (ruleAt sums problem use)) (events all new ⟨page problem, []⟩ way) := by
  have done := fills enough problem
  have := charge_after (new := new) done (written enough.rule problem) distinct apart (fun now _ => first now)
    (fun place member => by obtain ⟨_, there, rfl⟩ := List.mem_map.mp member; exact ((done.listed _).mp (inside _ there)).1) can used
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) this
  rw [List.map_map]
  clear this distinct apart first used
  induction list with
  | nil => simp
  | cons place rest ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp]
    exact Nat.add_le_add (slow_waits enough facts (inside _ List.mem_cons_self)) (ih fun place member => inside place (List.mem_cons_of_mem _ member))

end Least

section Costs

variable {sums : Bool} {all new : List (Step Mark)} (enough : Enough sums all) (facts : OnlyFacts all new) {problem : Problem}
include enough facts

/-- The rows of a column that come before its answer and the next carry. -/
def rows (sums : Bool) (count : Nat) : List (Nat × Int) := if sums then [(count, 4), (count, -1), (count, -2), (count, 3)] else [(count, -1), (count, -2), (count, 3)]

omit enough facts in
theorem rows_before (count : Nat) : ((rows sums count).map fun place => site place.1 place.2) = before sums count := by cases sums <;> rfl

omit enough facts in
theorem rows_inside {count : Nat} (few : count < size problem) : ∀ place ∈ rows sums count, site place.1 place.2 ∈ blanks sums problem := by
  intro place member
  have : place.1 = count ∧ (place.2 = -1 ∨ place.2 = -2 ∨ place.2 = 3 ∨ (place.2 = 4 ∧ sums = true)) := by
    cases sums <;> simp [rows] at member <;> rcases member with rfl | rfl | rfl | rfl <;> simp
  rw [this.1, site, mem_blanks, back]
  refine ⟨by omega, ?_⟩
  rcases this.2 with row | row | row | row <;> simp [row] <;> omega

/-- What a rule costs when another column has to be done first, or not. -/
theorem least_after {count : Nat} {row : Int} (tops : List (Nat × Int)) (earlier : Option Nat)
    (distinct : ((tops ++ earlier.elim [] (rows sums)).map fun place => site place.1 place.2).Nodup)
    (inside : ∀ place ∈ tops, site place.1 place.2 ∈ blanks sums problem) (few : ∀ count ∈ earlier, count < size problem)
    (apart : site count row ∉ (tops ++ earlier.elim [] (rows sums)).map fun place => site place.1 place.2)
    (first : ∀ now, Grounded (page problem) (ruleAt sums problem) now → now.at (site count row) ≠ none →
      (∀ place ∈ tops, now.at (site place.1 place.2) ≠ none) ∧ ∀ count ∈ earlier, now.at (site (count + 1) (-1)) ≠ none)
    {way : List (Move Mark)} (can : Way (steps all) ⟨page problem, []⟩ way) (used : ∃ move ∈ way, move.site = site count row) :
    (ruleAt sums problem (site count row)).least + ((tops ++ earlier.elim [] (rows sums)).map fun place => slow place.2).sum ≤
      charge (steps new) (.step (ruleAt sums problem (site count row))) (events all new ⟨page problem, []⟩ way) := by
  refine least_with enough facts distinct (fun place member => ?_) apart (fun now grounded here place member => ?_) can used
  · rcases List.mem_append.mp member with member | member
    · exact inside place member
    · cases earlier with
      | none => cases member
      | some count => exact rows_inside (few _ rfl) place member
  · obtain ⟨here, earlier_⟩ := first now grounded here
    rw [List.map_append] at member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨_, there, rfl⟩ := List.mem_map.mp member; exact here _ there
    · cases earlier with
      | none => cases member
      | some count =>
        change place ∈ (rows sums count).map _ at member
        rw [rows_before] at member
        exact carry_before grounded (earlier_ _ rfl) place member

/-- However the learner does the question, a rule other than a fact costs at least this. -/
theorem below_charge {step : Step Mark} (fresh_ : ∀ value multiplier, step ≠ fact value multiplier) {way : List (Move Mark)}
    (can : Way (steps all) ⟨page problem, []⟩ way) (used : ∃ move ∈ way, move.step = step) : below sums step ≤ charge (steps new) (.step step) (events all new ⟨page problem, []⟩ way) := by
  have done := fills enough problem
  obtain ⟨move, member, same⟩ := used
  obtain ⟨there, writes⟩ := fills_only done (written enough.rule problem) done.begin can move member
  rw [same] at writes; subst writes
  have used : ∃ other ∈ way, other.site = move.site := ⟨move, member, rfl⟩
  generalize move.site = place at *
  obtain ⟨x, y⟩ := place
  obtain ⟨left, here⟩ := mem_blanks.mp there
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  have start : carryInto problem 0 = 0 := rfl
  change below sums (ruleAt sums problem (site count y)) ≤ charge (steps new) (.step (ruleAt sums problem (site count y))) (events all new _ _)
  -- a rule that goes by the product and the carry of a column
  have pair : ∀ (more from_ : Nat), from_ < size problem → (count = from_ ∧ y ≠ -1 ∧ y ≠ -2 ∧ y ≠ 3) ∨ count = from_ + 1 →
      (∀ now, Grounded (page problem) (ruleAt sums problem) now → now.at (site count y) ≠ none → ∀ place ∈ column from_, now.at place ≠ none) →
      more = (if carryInto problem from_ = 0 then 0 else ((rows sums 0).map fun place => slow place.2).sum) →
      (ruleAt sums problem (site count y)).least + 6 + more ≤ charge (steps new) (.step (ruleAt sums problem (site count y))) (events all new ⟨page problem, []⟩ way) := by
    intro more from_ few apart first is_
    have base : ∀ place ∈ [(from_, -1), (from_, -2), (from_, (3 : Int))], site place.1 place.2 ∈ blanks sums problem := by
      intro place member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> simp [site, mem_blanks, back] <;> omega
    by_cases zero : carryInto problem from_ = 0
    · have := least_after enough facts (row := y) (count := count) [(from_, -1), (from_, -2), (from_, 3)] none (by simp [site]) base (by simp)
        (by simp [site]; omega) (fun now grounded here => ⟨by have := first now grounded here; simpa [column] using this, by simp⟩) can used
      rw [ite_eq_left zero] at is_; subst is_
      simpa [slow] using this
    · cases from_ with
      | zero => exact absurd start zero
      | succ from_ =>
        have := least_after enough facts (row := y) (count := count) [(from_ + 1, -1), (from_ + 1, -2), (from_ + 1, 3)] (some from_)
          (by cases sums <;> simp [rows, site] <;> omega) base (by simp; omega) (by cases sums <;> simp [rows, site] <;> omega)
          (fun now grounded here => ⟨by have := first now grounded here; simpa [column] using this, by have := first now grounded here; simp [column] at this ⊢; exact this.1⟩) can used
        rw [ite_eq_right zero] at is_; subst is_
        cases sums <;> simp [slow, rows] at this ⊢ <;> omega
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, rfl⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero =>
      have := least_after enough facts (row := -1) (count := 0) [] none (by simp) (by simp) (by simp) (by simp) (by simp) can used
      have same : ruleAt sums problem (site 0 (-1)) = firstCarry := by simp [ruleAt, site]
      rw [same] at this ⊢; simpa [below, firstCarry, see] using this
    | succ count =>
      have := least_after enough facts (row := -1) (count := count + 1) [] (some count) (by cases sums <;> simp [rows, site]) (by simp) (by simp; omega)
        (by cases sums <;> simp [rows, site] <;> omega) (fun now _ here => by simpa using here) can used
      cases sums with
      | true => rw [rule_carry] at this ⊢; simpa [below, see, Step.least, Step.parts, rows, slow] using this
      | false =>
        have := pair _ count (by omega) (.inr rfl) (fun now grounded here => carry_before grounded here) rfl
        rw [rule_carry_once] at this ⊢
        simp [below, see, Step.least, Step.parts, rows, slow] at this ⊢
        split at this <;> simp_all
  · cases count with
    | zero =>
      have := least_after enough facts (row := -2) (count := 0) [] none (by simp) (by simp) (by simp) (by simp) (by simp) can used
      have same : ruleAt sums problem (site 0 (-2)) = note problem.2.val := by simp [ruleAt, site]
      rw [same] at this ⊢; simpa [below, note, see] using this
    | succ count =>
      have := least_after enough facts (row := -2) (count := count + 1) [(count, -2)] none (by simp) (by simp [site, mem_blanks, back]; omega) (by simp)
        (by simp [site]; omega) (fun now grounded here => ⟨by simpa using times_before grounded here, by simp⟩) can used
      rw [rule_times] at this ⊢; simpa [below, noteNext, see, Step.least, Step.parts, slow] using this
  · exact absurd (rule_product count) (fresh_ _ _)
  · cases sums with
    | true =>
      have := least_after enough facts (row := 5) (count := count) (rows true count) none (by simp [rows, site]) (rows_inside few) (by simp)
        (by simp [rows, site]) (fun now grounded here => ⟨fun place member => answer_before grounded few here _ (by rw [← rows_before]; exact List.mem_map.mpr ⟨_, member, rfl⟩), by simp⟩) can used
      rw [rule_answer few] at this ⊢; simpa [below, see, Step.least, Step.parts, rows, slow] using this
    | false =>
      have := pair _ count few (.inl ⟨rfl, by decide⟩) (fun now grounded here => answer_before grounded few here) rfl
      rw [rule_answer_once few] at this ⊢
      simp [below, see, Step.least, Step.parts, rows, slow] at this ⊢
      split at this <;> simp_all
  · have := pair _ count few (.inl ⟨rfl, by decide⟩) (fun now grounded here => by have := sum_before grounded here; exact column_before grounded this.2 this.1) rfl
    rw [rule_sum] at this ⊢
    simp [below, Multiplying.add, see, Step.least, Step.parts, rows, slow] at this ⊢
    split at this <;> simp_all
  · obtain ⟨count, last⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (size_pos problem))
    have := least_after enough facts (row := 5) (count := size problem) [(size problem, -1)] (some count)
      (by cases sums <;> simp [rows, site] <;> omega) (by simp [site, mem_blanks, back]; omega) (by simp; omega)
      (by cases sums <;> simp [rows, site] <;> omega) (fun now grounded here => ⟨by simpa using last_before grounded here, by
        have := last_before grounded here
        intro _ same; cases same; rwa [last] at this⟩) can used
    rw [rule_last] at this ⊢
    cases sums <;> simpa [below, lastCarry, see, Step.least, Step.parts, rows, slow] using this

end Costs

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

theorem only_facts {skill : List (Step Mark)} : OnlyFacts (timesTables ++ skill) (untaught timesTables skill) := fun step member old => by
  refine mem_tables (Classical.byContradiction fun gone => old (mem_untaught.mpr ⟨?_, gone⟩))
  exact (List.mem_append.mp member).resolve_left gone

theorem facts_known {value multiplier : Nat} {sums : Bool} {all : List (Step Mark)} (enough : Enough sums all) {problem : Problem} {place : Site}
    (member : place ∈ blanks sums problem) (same : ruleAt sums problem place = fact value multiplier) : ruleAt sums problem place ∈ timesTables := by
  obtain ⟨x, y⟩ := place
  obtain ⟨left, here⟩ := mem_blanks.mp member
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change ruleAt sums problem (site count y) = _ at same
  change ruleAt sums problem (site count y) ∈ _
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, rfl⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => rw [show ruleAt sums problem (site 0 (-1)) = firstCarry by simp [ruleAt, site]] at same; simp [firstCarry, fact, see_inj] at same
    | succ count => cases sums with
      | true => rw [rule_carry] at same; simp [fact, see_inj] at same
      | false => rw [rule_carry_once] at same; simp [fact, see_inj] at same
  · cases count with
    | zero => rw [show ruleAt sums problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]] at same; simp [note, fact, see_inj] at same
    | succ count => rw [rule_times] at same; simp [noteNext, fact, see_inj] at same
  · rw [rule_product]; exact fact_mem (digit_lt _ _) problem.2.property
  · cases sums with
    | true => rw [rule_answer few] at same; simp [fact, see_inj] at same
    | false => rw [rule_answer_once few] at same; simp [fact, see_inj] at same
  · rw [rule_sum] at same; simp [Multiplying.add, fact, see_inj] at same
  · rw [rule_last] at same; simp [lastCarry, fact, see_inj] at same

/-- Only multiplications by one digit, of any size. -/
def Multiplies (weights : Weights Question) : Prop := ∀ pair ∈ weights, ∃ problem, pair.1 = .multiply problem

theorem skill_least {sums : Bool} {skill : List (Step Mark)} (enough : Enough sums (timesTables ++ skill)) {count : Nat} {weights : Weights Question}
    (multiplies : Multiplies weights) (masters : Masters subject (steps timesTables) (steps skill) count weights) :
    ((((untaught timesTables skill).map (below sums)).sum : Nat) : Rat) ≤ learning subject (steps timesTables) (steps skill) count weights := by
  refine learning_from subject masters _ fun pair member way can step fresh_ used => ?_
  obtain ⟨problem, same⟩ := multiplies pair member
  rw [same] at can ⊢
  refine below_charge enough only_facts (fun value multiplier same => ?_) can used
  obtain ⟨move, moved, same'⟩ := used
  have done := fills enough problem
  obtain ⟨there, writes⟩ := fills_only done (written enough.rule problem) done.begin can move moved
  have := facts_known enough there (by rw [← writes, same', same])
  rw [← writes, same'] at this
  exact (mem_untaught.mp fresh_).2 this

theorem whole_sum : ((untaught timesTables rest).map (below true)).sum = 7022 := by decide +kernel
theorem short_sum : ((untaught timesTables allAtOnce).map (below false)).sum = 8480 := by decide +kernel

/-- Learning all the rules of multiplying at once costs at least 7022 after the times tables, whichever multiplications they are
learned on. -/
theorem rest_least {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps timesTables) (steps rest) count weights) : 7022 ≤ learning subject (steps timesTables) (steps rest) count weights := by
  have := skill_least rest_enough multiplies masters
  rwa [whole_sum] at this

/-- Without the sums it is at least 8480. -/
theorem once_least {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps timesTables) (steps allAtOnce) count weights) : 8480 ≤ learning subject (steps timesTables) (steps allAtOnce) count weights := by
  have := skill_least atOnce_enough multiplies masters
  rwa [short_sum] at this

/-! The questions for `gradual`. -/

def numbers : List Nat := List.range' 10 100

/-- All two-digit numbers and 100 to 109, times 2 to 9. The numbers from 100 on have a 0 in the middle, to which only the carry is added. -/
def problems : List Problem := numbers.flatMap fun number => multipliers.attach.map fun multiplier => (number, multiplier)

/-- Two-digit numbers in which every product is below 10, such as 32 × 3. -/
def easy : List Problem := problems.filter fun problem => decide (problem.1 < 100) && (List.range 2).all fun column => decide (digitOf problem.1 column * problem.2.val < 10)

def each (problems : List Problem) : Weights Question := problems.map fun problem => (.multiply problem, 1)

/-- What the rule for this place adds to the cost of another at the most, if everything but dividing up a small sum is new, and if only
dividing up larger sums and writing the last carry is new. -/
def most (problem : Problem) (place : Site) : Nat :=
  if place.2 = -2 ∨ place.2 = 4 then 5 else if place.2 = -1 then 2 else if place.2 = 3 then 1 else if (-1 - place.1).toNat = size problem then 9 else 2

def mostLater (problem : Problem) (place : Site) : Nat :=
  let column := (-1 - place.1).toNat
  if place.2 = -1 ∧ column ≠ 0 then if columnSum problem (column - 1) ∈ small then 1 else 2
  else if place.2 = 5 then if column = size problem then 9 else if columnSum problem column ∈ small then 1 else 2
  else 1

theorem easy_most : ∀ problem ∈ easy, ((blanks true problem).map (most problem)).sum ≤ 32 := by decide +kernel
theorem later_most : ∀ problem ∈ problems, ((blanks true problem).map (mostLater problem)).sum ≤ 24 := by decide +kernel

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

theorem digit_far {problem : Problem} {column : Nat} (far : size problem ≤ column) : digitOf problem.1 column = 0 := by
  have := lt_width problem.1
  rw [digitOf, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) far)), Nat.zero_mod]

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

/-! At most this much has to be learned for `gradual`. -/

theorem adds_known {new : List (Step Mark)} {step : Step Mark} (old : step ∉ new) : adds new step = 1 := by simp [adds, old]

theorem adds_most {new : List (Step Mark)} {step : Step Mark} : adds new step ≤ max (1 + step.parts) (max step.least 1) := by unfold adds; split <;> omega

theorem most_adds {known skill : List (Step Mark)} (tables : ∀ step ∈ timesTables, step ∈ known) {problem : Problem} : ∀ place ∈ blanks true problem,
    adds (untaught known skill) (ruleAt true problem place) ≤ most problem place := by
  rintro ⟨x, y⟩ due
  obtain ⟨left, here⟩ := mem_blanks.mp due
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change adds _ (ruleAt true problem (site count y)) ≤ most problem (site count y)
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · refine Nat.le_trans adds_most ?_
    cases count with
    | zero => rw [show ruleAt true problem (site 0 (-1)) = firstCarry by simp [ruleAt, site]]; simp [firstCarry, Step.parts, Step.least, see, most, site]
    | succ count => rw [rule_carry]; simp [Step.parts, Step.least, see, most, site]
  · refine Nat.le_trans adds_most ?_
    cases count with
    | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]]; simp [note, Step.parts, Step.least, see, most, site]
    | succ count => rw [rule_times]; simp [noteNext, Step.parts, Step.least, see, most, site]
  · rw [rule_product, adds_known (fun new => (mem_untaught.mp new).2 (tables _ (fact_mem (digit_lt _ _) problem.2.property)))]; simp [most, site]
  · refine Nat.le_trans adds_most ?_
    rw [rule_answer few]; simp only [most, site, back]; simp [Step.parts, Step.least, see, Nat.ne_of_lt few]
  · refine Nat.le_trans adds_most ?_
    rw [rule_sum]; simp [Multiplying.add, Step.parts, Step.least, see, most, site]
  · refine Nat.le_trans adds_most ?_
    rw [rule_last]; simp only [most, site, back]; simp [lastCarry, Step.parts, Step.least, see]

theorem later_adds {known : List (Step Mark)} (knows : ∀ step, step ∈ known ↔ step ∈ timesTables ++ addingTheCarry ++ withoutCarrying) {problem : Problem} :
    ∀ place ∈ blanks true problem, adds (untaught known withCarrying) (ruleAt true problem place) ≤ mostLater problem place := by
  have old : ∀ {step}, step ∈ timesTables ++ addingTheCarry ++ withoutCarrying → adds (untaught known withCarrying) step = 1 :=
    fun member => adds_known fun new => (mem_untaught.mp new).2 ((knows _).mpr member)
  have every : ∀ {step}, step ∈ everyDigit → step ∈ timesTables ++ addingTheCarry ++ withoutCarrying := fun member => by simp [withoutCarrying, member]
  have splits : ∀ {step value}, step ∈ Multiplying.split value → value ∈ small → step ∈ timesTables ++ addingTheCarry ++ withoutCarrying := fun member there =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, there, member⟩))
  rintro ⟨x, y⟩ due
  obtain ⟨left, here⟩ := mem_blanks.mp due
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change adds _ (ruleAt true problem (site count y)) ≤ mostLater problem (site count y)
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => rw [old (every (by simp [ruleAt, site, everyDigit]))]; simp [mostLater, site]
    | succ count =>
      rw [rule_carry]
      simp only [mostLater, site, back]
      by_cases there : columnSum problem count ∈ small
      · rw [old (splits (by simp [Multiplying.split, carryInto, columnSum]) there)]; simp [there]
      · refine Nat.le_trans adds_most ?_; simp [there, Step.parts, Step.least, see]
  · have : ruleAt true problem (site count (-2)) ∈ everyDigit := by
      cases count with
      | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]]; exact (note_mem problem.2.property).1
      | succ count => rw [rule_times]; exact (note_mem problem.2.property).2
    rw [old (every this)]; simp [mostLater, site]
  · rw [rule_product, old (by simp [fact_mem (digit_lt problem.1 count) problem.2.property])]; simp [mostLater, site]
  · rw [rule_answer few]
    simp only [mostLater, site, back]
    by_cases there : columnSum problem count ∈ small
    · rw [old (splits (by simp [Multiplying.split]) there)]; simp [there, Nat.ne_of_lt few]
    · refine Nat.le_trans adds_most ?_; simp [there, Step.parts, Step.least, see, Nat.ne_of_lt few]
  · rw [rule_sum, old (by
      have := add_mem (carried_mem _ problem.2.property _ (digit_lt problem.1 count) _ (carry_lt problem count))
      simp only [List.mem_append] at this ⊢; rcases this with here | here <;> simp [here])]
    simp [mostLater, site]
  · refine Nat.le_trans adds_most ?_
    rw [rule_last]; simp only [mostLater, site, back]; simp [lastCarry, Step.parts, Step.least, see]

theorem small_looks : ∀ step ∈ inSteps, step.parts ≤ 3 := by decide +kernel
theorem easy_looks : ∀ step ∈ timesTables ++ withoutCarrying, step.parts ≤ 2 := by decide +kernel

theorem sum_le {Item : Type} {one other : Item → Nat} : ∀ {items : List Item}, (∀ item ∈ items, one item ≤ other item) → (items.map one).sum ≤ (items.map other).sum
  | [], _ => Nat.le_refl _
  | item :: items, less => by
    have := sum_le (items := items) fun item member => less item (List.mem_cons_of_mem _ member)
    have := less item List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]; omega

/-- The cost and the load of a skill whose rules add no more than this. -/
theorem Suits.costs {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems)
    {parts : Nat} (some_ : 0 < parts) (small : ∀ step ∈ known ++ skill, step.parts ≤ parts) {count : Nat} (masters : Masters subject (steps known) (steps skill) count (each problems))
    (price : Problem → Site → Nat) {top news : Nat} (cheap : ∀ problem ∈ problems, ∀ place ∈ blanks true problem, adds (untaught known skill) (ruleAt true problem place) ≤ price problem place)
    (sums : ∀ problem ∈ problems, ((blanks true problem).map (price problem)).sum ≤ top)
    (few : ∀ problem ∈ problems, ((blanks true problem).map fun place => if 1 < price problem place then 1 else 0).sum ≤ news) :
    learning subject (steps known) (steps skill) count (each problems) ≤ (((untaught known skill).length * top : Nat) : Rat) ∧ load subject (steps known) (steps skill) count (each problems) ≤ news + parts := by
  constructor
  · refine learning_le subject masters fun pair member way can step new => ?_
    obtain ⟨problem, there, rfl⟩ := mem_each member
    have done := suits.completes problem there
    refine Nat.le_trans (charge_adds done (suits.written problem there) new done.begin can) ?_
    refine Nat.le_trans (Nat.le_of_eq (done.left_all _)) ?_
    exact Nat.le_trans (sum_le (cheap problem there)) (sums problem there)
  · refine load_le subject fun pair member way can => ?_
    obtain ⟨problem, there, rfl⟩ := mem_each member
    have done := suits.completes problem there
    refine peak_adds done (suits.written problem there) some_ small done.begin can ?_
    refine Nat.le_trans (Nat.le_of_eq (done.left_all _)) ?_
    refine Nat.le_trans (sum_le fun place due => ?_) (few problem there)
    split
    · rename_i new
      have := cheap problem there place due
      have more := seeing_least done (suits.written problem there) (step := ruleAt true problem place) (by
        rcases mem_untaught.mp new with ⟨new, _⟩; exact List.mem_append_right _ new)
      have : 2 ≤ adds (untaught known skill) (ruleAt true problem place) := by
        obtain ⟨_, _, _, _, _, same⟩ := done.seeing _ (List.mem_append_right known (mem_untaught.mp new).1)
        rw [adds, ite_eq_left new, same]; simp only [Step.parts, see, List.length_map, List.length_cons, List.length_nil]; omega
      rw [ite_eq_left (by omega)]; exact Nat.le_refl _
    · exact Nat.zero_le _

theorem easy_news : ∀ problem ∈ easy, ((blanks true problem).map fun place => if 1 < most problem place then 1 else 0).sum ≤ 9 := by decide +kernel
theorem later_news : ∀ problem ∈ problems, ((blanks true problem).map fun place => if 1 < mostLater problem place then 1 else 0).sum ≤ 5 := by decide +kernel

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

/-- Whatever the learner does first, they have to think of at least 11 things at once in a question with 9 × 9 and a carry of 8, when all the rules
are new. Some question must have this, because the rule for it has to come up. -/
theorem rest_load {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps timesTables) (steps rest) count weights) :
    11 ≤ load subject (steps timesTables) (steps rest) count weights := by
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
  let used_ : List (Step Mark) := [firstCarry, note 9, noteNext 9, add 81 early, add 81 8, see [((0, 4), sum (81 + early))] (0, 5) (Mark.digit ((81 + early) % 10)),
    see [((0, 4), sum (81 + early))] (-1, -1) (carry 8), see [((0, 4), sum 89)] (0, 5) (Mark.digit 9), see [((0, 4), sum 89)] (-1, -1) (carry 8), extra]
  have places : ∀ step ∈ used_, ∃ place ∈ blanks true problem, ruleAt true problem place = step := by
    intro step member
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨site 0 (-1), inside (by omega) (by simp), by simp [ruleAt, site]⟩
    · exact ⟨site 0 (-2), inside (by omega) (by simp), by simp [ruleAt, site, multiplier]⟩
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
      simp [used_, firstCarry, note, noteNext, Multiplying.add, lastCarry, see_inj] <;> omega
  refine peak_least (some_ := used_) distinct (fun step member => ?_) (fun step member => ?_) (fun step member => ?_) (by simp [used_])
  · obtain ⟨place, due, rfl⟩ := places step member
    have there := ruleAt_mem rest_enough due
    refine Classical.byContradiction fun gone => ?_
    obtain ⟨_, _, same⟩ := only_facts _ there gone
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [same] at member
    rcases apart with rfl | ⟨_, _, rfl⟩ <;> simp [firstCarry, note, noteNext, Multiplying.add, lastCarry, fact, see_inj] at member
  · obtain ⟨_, _, _, _, _, rfl⟩ := done.seeing _ (List.mem_append_right _ (mem_untaught.mp member).1)
    simp [see, Step.parts]
  · obtain ⟨place, due, rfl⟩ := places step member
    obtain ⟨move, moved, _, same⟩ := filled done writes due done.begin ((done.listed place).mp due).1 (full_of_ways ends here)
    exact ⟨move, moved, same⟩

/-! The skills whose questions are a single step. -/

/-- The finished page of a fact, or of a product with a carry. -/
def single : Question → Page Mark
  | .fact value multiplier => ((0, 3), product (value * multiplier)) :: subject.page (.fact value multiplier)
  | .add value over => ((0, 4), sum (value + over)) :: subject.page (.add value over)
  | .multiply problem => page problem

def tableQuestions : Weights Question := multipliers.flatMap fun multiplier => (List.range 10).map fun value => (.fact value multiplier, 1)
def carryQuestions : Weights Question := (carried.filter fun pair => !(pair.2 = 0 && pair.1 ∈ small)).map fun pair => (.add pair.1 pair.2, 1)

/-- The learner gets this question right with this skill alone, no rule costs more than 5, and the load is at most 3. -/
def Simple (skill : List (Step Mark)) (question : Question) : Prop :=
  Checked subject [] (steps skill) 20 single question ∧ ∀ way ∈ ways (few subject single ([] ++ steps skill) question) 20 (subject.start question),
    (∀ entry ∈ few subject single (fresh [] (steps skill)) question, charge (few subject single (fresh [] (steps skill)) question) entry
      (timeline (few subject single ([] ++ steps skill) question) (few subject single (fresh [] (steps skill)) question) [] (subject.start question) way.1) ≤ 5) ∧
    peak (few subject single (fresh [] (steps skill)) question)
      (timeline (few subject single ([] ++ steps skill) question) (few subject single (fresh [] (steps skill)) question) [] (subject.start question) way.1) ≤ 3

instance (skill : List (Step Mark)) (question : Question) : Decidable (Simple skill question) := inferInstanceAs (Decidable (_ ∧ _))

theorem tables_simple : ∀ pair ∈ tableQuestions, Simple timesTables pair.1 := by decide +kernel
theorem adding_simple : ∀ pair ∈ carryQuestions, Simple addingTheCarry pair.1 := by decide +kernel

theorem tables_masters : Masters subject [] (steps timesTables) 20 tableQuestions :=
  .of subject (by decide +kernel) (fun pair member => (tables_simple pair member).1) (by decide +kernel)
theorem adding_masters : Masters subject [] (steps addingTheCarry) 20 carryQuestions :=
  .of subject (by decide +kernel) (fun pair member => (adding_simple pair member).1) (by decide +kernel)

theorem simple_costs {skill : List (Step Mark)} {weights : Weights Question} (simple : ∀ pair ∈ weights, Simple skill pair.1) (masters : Masters subject [] (steps skill) 20 weights) :
    learning subject [] (steps skill) 20 weights ≤ (((fresh [] (steps skill)).length * 5 : Nat) : Rat) ∧ load subject [] (steps skill) 20 weights ≤ 3 := by
  have marks : Known subject ([] ++ steps skill) weights single := Known.of subject fun pair member => (simple pair member).1
  exact ⟨learning_most subject masters fun pair member => charge_few subject marks member fun way here entry new => ((simple pair member).2 way here).1 entry new,
    load_most subject marks fun pair member way here => ((simple pair member).2 way here).2⟩

/-! The other two skills of `gradual`. -/

theorem without_sub : ∀ step ∈ timesTables ++ withoutCarrying, step ∈ inSteps := by
  intro step member; rcases List.mem_append.mp member with member | member <;> simp [inSteps, member]

theorem without_suits : Suits timesTables withoutCarrying easy := suits without_sub fun _ => easy_enough
theorem without_masters : Masters subject (steps timesTables) (steps withoutCarrying) 20 (each easy) :=
  without_suits.masters (fun _ member => few_blanks _ (easy_sub member)) without_comes

theorem without_costs : learning subject (steps timesTables) (steps withoutCarrying) 20 (each easy) ≤ 1408 ∧ load subject (steps timesTables) (steps withoutCarrying) 20 (each easy) ≤ 11 := by
  have := without_suits.costs (by decide) easy_looks without_masters most (fun _ _ => most_adds fun _ => id) easy_most easy_news
  rwa [show (untaught timesTables withoutCarrying).length = 44 by decide +kernel] at this

/-- What comes before multiplying with carrying, in the order of the DAG. -/
def earlier : List (Step Mark) := timesTables ++ (addingTheCarry ++ withoutCarrying)

theorem earlier_mem (step : Step Mark) : step ∈ earlier ↔ step ∈ timesTables ++ addingTheCarry ++ withoutCarrying := by simp [earlier, or_assoc]
theorem later_mem (step : Step Mark) : step ∈ earlier ++ withCarrying ↔ step ∈ inSteps := by simp [earlier, inSteps, or_assoc]

/-- With all the rules, however they are arranged. -/
theorem all_suits {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) : Suits known skill problems :=
  suits (fun step => (same step).mp) fun _ _ place due => (same _).mpr (later_enough place due)

theorem all_masters {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) : Masters subject (steps known) (steps skill) 20 (each problems) :=
  (all_suits same).masters few_blanks fun step member => all_come step ((same step).mp (List.mem_append_right _ member))

theorem with_costs : learning subject (steps earlier) (steps withCarrying) 20 (each problems) ≤ 4080 ∧ load subject (steps earlier) (steps withCarrying) 20 (each problems) ≤ 8 := by
  have := (all_suits later_mem).costs (parts := 3) (by decide) (fun step member => small_looks step ((later_mem step).mp member)) (all_masters later_mem) mostLater (fun _ _ => later_adds earlier_mem) later_most later_news
  rwa [show (untaught earlier withCarrying).length = 170 by decide +kernel] at this

/-! Which skills help which. -/

/-- 12 × 5 can't be done without adding the carry. The learner has to add the carry of 0 to the product 10, and that is one of the sums that
`addingTheCarry` teaches. -/
theorem carry_needed : Needs subject (steps (timesTables ++ withoutCarrying)) (steps addingTheCarry) (steps withCarrying) (each problems) :=
  ⟨⟨20, steps_append ▸ all_masters fun step => by simp only [inSteps, List.mem_append]; grind⟩,
    not_answers subject (.multiply (12, ⟨5, by decide⟩), 1) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (List.replicate 20 0) (by decide +kernel) (by decide +kernel)⟩

/-- Without multiplying without carrying, the learner doesn't know how to start. -/
theorem without_needed : Needs subject (steps (timesTables ++ addingTheCarry)) (steps withoutCarrying) (steps withCarrying) (each problems) :=
  ⟨⟨20, steps_append ▸ all_masters fun step => by simp only [inSteps, List.mem_append]⟩,
    not_answers subject (.multiply (12, ⟨5, by decide⟩), 1) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (List.replicate 20 0) (by decide +kernel) (by decide +kernel)⟩

theorem tables_needed : Needs subject [] (steps timesTables) (steps withoutCarrying) (each easy) :=
  ⟨⟨20, without_masters⟩,
    not_answers subject (.multiply (10, ⟨2, by decide⟩), 1) (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (List.replicate 20 0) (by decide +kernel) (by decide +kernel)⟩

/-- Adding the carry never comes up when nothing is carried. -/
theorem carry_no_help : ¬ Helps subject (steps timesTables) (steps addingTheCarry) (steps withoutCarrying) (each easy) := by
  have same : ∀ step ∈ timesTables ++ addingTheCarry ++ withoutCarrying, step ∈ inSteps := fun step member => List.mem_append_left _ member
  have fine : Suits (timesTables ++ addingTheCarry) withoutCarrying easy := suits same fun problem there place due => by
    have := easy_enough there place due
    simp only [List.mem_append] at this ⊢; grind
  refine not_helps subject without_masters (finished := finals) (places := placesOf) (writer := writers) ?_ ?_ ?_ (by decide +kernel) (by decide +kernel)
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact fine.completes _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact fine.written _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact easy_enough there

/-! Comparing the DAGs. -/

/-- The only task is multiplying a number of any length by a digit from 2 to 9. -/
def tasks : Unit → Question → Prop := fun _ question => ∃ problem, question = .multiply problem

/-- The three DAGs of `Multiplying.lean`, for a learner who works in the way described in `Effort.lean`. -/
def gradually : Course (learner subject tasks) SmallSkill :=
  { dag := gradual.dag, part := fun skill => steps (gradual.part skill), anchor := gradual.anchor, taught := gradual.taught, writing := () }
def atOnceWith : Course (learner subject tasks) Skill :=
  { dag := whole.dag, part := fun skill => steps (whole.part skill), anchor := whole.anchor, taught := whole.taught, writing := () }
def atOnceWithout : Course (learner subject tasks) Skill :=
  { dag := short.dag, part := fun skill => steps (short.part skill), anchor := short.anchor, taught := short.taught, writing := () }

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

theorem tables_costs : learning subject [] (steps timesTables) 20 tableQuestions ≤ 400 ∧ load subject [] (steps timesTables) 20 tableQuestions ≤ 3 := by
  have := simple_costs tables_simple tables_masters
  rwa [show (fresh [] (steps timesTables)).length * 5 = 400 by decide +kernel] at this

theorem adding_costs : learning subject [] (steps addingTheCarry) 20 carryQuestions ≤ 1230 ∧ load subject [] (steps addingTheCarry) 20 carryQuestions ≤ 3 := by
  have := simple_costs adding_simple adding_masters
  rwa [show (fresh [] (steps addingTheCarry)).length * 5 = 1230 by decide +kernel] at this

/-- What each skill costs at the most. -/
def limit : SmallSkill → Rat | .timesTables => 400 | .addingTheCarry => 1230 | .withoutCarrying => 1408 | .withCarrying => 4080

theorem within (skill : SmallSkill) :
    learning subject (known gradually skill) (gradually.part skill) 20 (questions skill) ≤ limit skill := by
  cases skill with
  | timesTables => rw [show known gradually .timesTables = [] from rfl]; exact tables_costs.1
  | addingTheCarry => rw [show known gradually .addingTheCarry = [] from rfl]; exact adding_costs.1
  | withoutCarrying => rw [before_without]; exact without_costs.1
  | withCarrying => rw [before_with]; exact with_costs.1

/-- What it costs to tell all the rules apart. It is the same for both DAGs, because they teach the same rules. -/
def toTellApart : Nat := apartCost (clashes inSteps)

theorem gradually_apart : (gradually.dag.vertices.map fun skill => apartCost (firstMet gradually skill)).sum ≤ toTellApart := by
  refine apart_most (fun skill _ rule member => ?_) ?_
  · obtain ⟨other, _, taught⟩ := rule_from member
    simp only [inSteps, List.mem_append]
    cases other
    · exact .inl (.inl (.inl (mem_steps.mp taught)))
    · exact .inl (.inl (.inr (mem_steps.mp taught)))
    · exact .inl (.inr (mem_steps.mp taught))
    · exact .inr (mem_steps.mp taught)
  · have apart : ∀ rule ∈ addingTheCarry, rule ∉ timesTables ∧ rule ∉ withoutCarrying := by decide +kernel
    have one_side : ∀ {skill}, ¬ gradually.dag.before skill .addingTheCarry := by rintro (_ | _ | _ | _) <;> simp [gradually, gradual]
    have adding : ∀ {rule}, rule ∈ rules (known gradually .addingTheCarry ++ gradually.part .addingTheCarry) → rule ∈ addingTheCarry := fun member => by
      obtain ⟨other, rfl | before, taught⟩ := rule_from member
      · exact mem_steps.mp taught
      · exact absurd before one_side
    have others : ∀ {skill}, skill = .timesTables ∨ skill = .withoutCarrying → ∀ {rule}, rule ∈ rules (known gradually skill ++ gradually.part skill) →
        rule ∈ timesTables ∨ rule ∈ withoutCarrying := fun which rule member => by
      obtain ⟨other, before, taught⟩ := rule_from member
      rcases which with rfl | rfl <;> cases other <;> simp [gradually, gradual] at before <;> first | exact .inl (mem_steps.mp taught) | exact .inr (mem_steps.mp taught)
    intro one _ other _ different before after rule first second
    cases one <;> cases other <;> simp [gradually, gradual] at different before after
    · exact (apart rule (adding second)).elim fun no no' => (others (.inl rfl) first).elim no no'
    · exact (apart rule (adding first)).elim fun no no' => (others (.inl rfl) second).elim no no'
    · exact (apart rule (adding first)).elim fun no no' => (others (.inr rfl) second).elim no no'
    · exact (apart rule (adding second)).elim fun no no' => (others (.inr rfl) first).elim no no'

theorem gradually_total : totalLearning gradually questions 20 ≤ 7118 + toTellApart := by
  have new_ : (gradually.dag.vertices.map fun skill => learning subject (known gradually skill) (gradually.part skill) 20 (questions skill)).sum ≤ 7118 := by
    refine Rat.le_trans (sum_le_sum _ limit _ fun skill _ => within skill) ?_
    rw [show gradually.dag.vertices = [.timesTables, .addingTheCarry, .withoutCarrying, .withCarrying] from rfl]
    decide +kernel
  have apart : ((gradually.dag.vertices.map fun skill => apartCost (firstMet gradually skill)).sum : Rat) ≤ toTellApart := by exact_mod_cast gradually_apart
  rw [totalLearning_is]; push_cast at apart ⊢; grind

theorem gradually_load : maxLoad gradually questions 20 ≤ 11 := by
  refine highest_le_of fun value member => ?_
  obtain ⟨skill, _, rfl⟩ := List.mem_map.mp member
  cases skill with
  | timesTables => exact Nat.le_trans tables_costs.2 (by decide)
  | addingTheCarry => exact Nat.le_trans adding_costs.2 (by decide)
  | withoutCarrying => rw [before_without]; exact without_costs.2
  | withCarrying => rw [before_with]; exact Nat.le_trans with_costs.2 (by decide)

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
  | multiply other => exact ⟨other, rfl⟩

theorem tables_least {count : Nat} {weights : Weights Question} (masters : Masters subject [] (steps timesTables) count weights) : 400 ≤ learning subject [] (steps timesTables) count weights := by
  have := learning_least subject masters
  rwa [show ((fresh [] (steps timesTables)).map Entry.least).sum = 400 by decide +kernel] at this

/-- Learning the same rules at once, on any questions, costs at least 7422 with a load of at least 11. -/
theorem whole_least {theirs : Skill → Weights Question} {count : Nat} (works : Works atOnceWith theirs count) :
    7422 + toTellApart ≤ totalLearning atOnceWith theirs count ∧ 11 ≤ maxLoad atOnceWith theirs count := by
  have before : known atOnceWith .multiplying = steps timesTables := List.append_nil _
  have multiplies : Multiplies (theirs .multiplying) := whole_questions (works.anchored ()).2.1
  have masters := works.mastered .multiplying (by simp [atOnceWith, whole, short])
  rw [before] at masters
  have more := rest_least multiplies masters
  have tables := tables_least (works.mastered .timesTables (by simp [atOnceWith, whole, short]))
  constructor
  · have apart : (toTellApart : Rat) ≤ ((atOnceWith.dag.vertices.map fun skill => apartCost (firstMet atOnceWith skill)).sum : Nat) := by
      exact_mod_cast apart_least (course := atOnceWith) (skill := .multiplying) (by simp [atOnceWith, whole, short]) fun rule member => by
        rw [before, show atOnceWith.part .multiplying = steps rest from rfl, ← steps_append, rules_steps]
        simpa [rest, inSteps, or_assoc] using member
    have new_ : 7422 ≤ (atOnceWith.dag.vertices.map fun skill => learning subject (known atOnceWith skill) (atOnceWith.part skill) count (theirs skill)).sum := by
      show 7422 ≤ learning subject [] (steps timesTables) _ _ + (learning subject (known atOnceWith .multiplying) (steps rest) _ _ + 0)
      rw [before]; grind
    rw [totalLearning_is]; grind
  · refine le_highest (List.mem_map.mpr ⟨.multiplying, by simp [atOnceWith, whole, short], rfl⟩) ?_
    rw [before]; exact rest_load multiplies masters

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

/-- Splitting the skill is better than learning the same rules at once, whichever questions the other DAG uses. The total is at most 7118
against at least 7422, and the maximum load is at most 11 against at least 11. -/
theorem split_better (theirs : Skill → Weights Question) (works : ∃ count, Works atOnceWith theirs count) : Better gradually atOnceWith questions theirs := by
  obtain ⟨count, works⟩ := works
  have ours := gradually_works.more count
  have works : Works atOnceWith theirs (20 + count) := Nat.add_comm count 20 ▸ works.more 20
  have least := whole_least works
  have same := gradually_works.same ours
  have total_ := gradually_total
  have load_ := gradually_load
  rw [same.1] at total_; rw [same.2] at load_
  exact ⟨20 + count, ours, works, by grind, by omega, .inl (by grind)⟩

/-- Without the sums, learning costs at least 8880. -/
theorem without_sums_least {theirs : Skill → Weights Question} {count : Nat} (works : Works atOnceWithout theirs count) : 8880 ≤ totalLearning atOnceWithout theirs count := by
  have before : known atOnceWithout .multiplying = steps timesTables := List.append_nil _
  have multiplies : Multiplies (theirs .multiplying) := whole_questions (works.anchored ()).2.1
  have masters := works.mastered .multiplying (by simp [atOnceWithout, short])
  rw [before] at masters
  have more := once_least multiplies masters
  have tables := tables_least (works.mastered .timesTables (by simp [atOnceWithout, short]))
  have new_ : 8880 ≤ (atOnceWithout.dag.vertices.map fun skill => learning subject (known atOnceWithout skill) (atOnceWithout.part skill) count (theirs skill)).sum := by
    show 8880 ≤ learning subject [] (steps timesTables) _ _ + (learning subject (known atOnceWithout .multiplying) (steps allAtOnce) _ _ + 0)
    rw [before]; grind
  have apart : (0 : Rat) ≤ ((atOnceWithout.dag.vertices.map fun skill => apartCost (firstMet atOnceWithout skill)).sum : Nat) := by exact_mod_cast Nat.zero_le _
  rw [totalLearning_is]; grind

/-! Every edge of `gradual` helps. -/

/-- No skill comes between the two. -/
theorem direct {first second : SmallSkill} (edge : (first, second) ∈ [(SmallSkill.addingTheCarry, SmallSkill.withCarrying),
    (.withoutCarrying, .withCarrying), (.timesTables, .withoutCarrying)] := by decide) :
    ¬ ∃ middle, gradually.dag.before first middle ∧ gradually.dag.before middle second := by
  rintro ⟨middle, one, two⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at edge
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases middle <;> simp [gradually, gradual] at one two

theorem edge_carry : EdgeHelps gradually questions .addingTheCarry .withCarrying := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, direct⟩, .inl ?_⟩
  rw [show knownWithout gradually .addingTheCarry .withCarrying = steps (timesTables ++ withoutCarrying) from
    (congrArg (steps timesTables ++ ·) (List.append_nil _)).trans steps_append.symm]
  exact carry_needed

theorem edge_without : EdgeHelps gradually questions .withoutCarrying .withCarrying := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, direct⟩, .inl ?_⟩
  rw [show knownWithout gradually .withoutCarrying .withCarrying = steps (timesTables ++ addingTheCarry) from
    (congrArg (steps timesTables ++ ·) (List.append_nil _)).trans steps_append.symm]
  exact without_needed

theorem edge_tables : EdgeHelps gradually questions .timesTables .withoutCarrying := by
  refine ⟨⟨.inl ⟨rfl, rfl⟩, direct⟩, .inl ?_⟩
  rw [show knownWithout gradually .timesTables .withoutCarrying = [] from rfl]
  exact tables_needed

#print axioms split_better
#print axioms other_works
#print axioms without_sums_least
#print axioms edge_carry
#print axioms edge_without
#print axioms edge_tables
#print axioms carry_no_help

end Ink.MultiplyingEffort
