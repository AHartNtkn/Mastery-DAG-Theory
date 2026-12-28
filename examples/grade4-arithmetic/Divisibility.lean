import Decimal
import Paper

/-! Telling whether 2, 3, … or 9 divides a number, for numbers of any length.

Long division works for every divisor. It comes after times tables, and reading off whether something is left over is a skill of its
own. The digit-sum test for 3 can be added without changing any of them, and it helps. A question such as “3 into 471” is written with a bar between the two
numbers, and the units are next to the edge. The remainder so far goes under each digit, as a mark such as “2, dividing by 3”. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Ink.Divisibility

open Decimal

inductive Mark where
  | digit (value : Nat)
  | bar
  | verdict (divides : Bool)
  /-- What is left over so far, dividing by this. -/
  | rem (divisor left : Nat)
  /-- How many times the divisor goes in. -/
  | times (divisor count : Nat)
  | product (value : Nat)
  /-- The digit sum so far, leaving out threes. -/
  | total (sum : Nat)
deriving DecidableEq

open Mark

def divisors : List Nat := [2, 3, 4, 5, 6, 7, 8, 9]

def begin_ (divisor : Nat) : Step Mark := see [((0, 0), bar), ((-1, 0), digit divisor)] (1, 1) (rem divisor 0)
def goesIn (divisor left next : Nat) : Step Mark :=
  see [((0, 1), rem divisor left), ((0, 0), digit next)] (0, 2) (times divisor ((10 * left + next) / divisor))
def multiply (divisor count : Nat) : Step Mark := see [((0, 2), times divisor count)] (0, 3) (product (count * divisor))
def subtract (divisor left next : Nat) : Step Mark :=
  see [((0, 1), rem divisor left), ((0, 0), digit next), ((0, 3), product ((10 * left + next) / divisor * divisor))] (1, 1)
    (rem divisor ((10 * left + next) % divisor))

/-- For each digit: how many times the divisor goes in, the product, and what is left. -/
def division : List (Step Mark) := divisors.flatMap fun divisor =>
  begin_ divisor :: (List.range 10).map (multiply divisor) ++ (List.range divisor).flatMap fun left => (List.range 10).flatMap fun next =>
    [goesIn divisor left next, subtract divisor left next]

def readOff (divisor left : Nat) : Step Mark := see [((0, 1), rem divisor left), ((0, 0), none)] (0, 2) (verdict (left = 0))

/-- After the last digit, see whether anything is left. -/
def test : List (Step Mark) := divisors.flatMap fun divisor => (List.range divisor).map (readOff divisor)

def beginSum : Step Mark := see [((0, 0), bar), ((-1, 0), digit 3)] (1, 1) (total 0)
def addDigit (sum next : Nat) : Step Mark := see [((0, 1), total sum), ((0, 0), digit next)] (1, 1) (total ((sum + next) % 3))
def readSum (sum : Nat) : Step Mark := see [((0, 1), total sum), ((0, 0), none)] (0, 2) (verdict (sum = 0))

/-- To see whether 3 divides a number, add up its digits, leaving out threes. -/
def trick : List (Step Mark) := beginSum :: (List.range 3).flatMap fun sum => readSum sum :: (List.range 10).map (addDigit sum)

abbrev Problem := {divisor : Nat // divisor ∈ divisors} × Nat

def size (problem : Problem) : Nat := width problem.2

/-! The finished page, by long division or by the digit sum. -/

/-- The number up to this place, counted from the edge. -/
def front (number : Nat) (x : Int) : Nat := number / 10 ^ (-x).toNat

/-- What the divisor has to go into at this place. -/
def dividend (divisor number : Nat) (x : Int) : Nat := 10 * (front number x % divisor) + digitOf number ((-x).toNat - 1)

def finished (bySum : Bool) (problem : Problem) (place : Site) : Option Mark :=
  let divisor := problem.1.val
  let x := place.1
  let inside := -(size problem : Int) ≤ x
  if place.2 = 0 then
    if x = -(size problem : Int) - 1 then some bar
    else if x = -(size problem : Int) - 2 then some (digit divisor)
    else if inside ∧ x < 0 then some (digit (digitOf problem.2 ((-x).toNat - 1)))
    else none
  else if place.2 = 1 then
    if inside ∧ x ≤ 0 then some (if bySum then total (front problem.2 x % 3) else rem divisor (front problem.2 x % divisor)) else none
  else if place = (0, 2) then some (verdict (problem.2 % divisor = 0))
  else if bySum = false ∧ inside ∧ x < 0 then
    if place.2 = 2 then some (times divisor (dividend divisor problem.2 x / divisor))
    else if place.2 = 3 then some (product (dividend divisor problem.2 x / divisor * divisor))
    else none
  else none

/-- The question as shown. -/
def page (problem : Problem) : Page Mark :=
  ((-(size problem : Int) - 1, 0), bar) :: ((-(size problem : Int) - 2, 0), digit problem.1.val) ::
    (List.range (size problem)).map fun (place : Nat) => ((-(place : Int) - 1, 0), digit (digitOf problem.2 place))

theorem divisor_bounds (problem : Problem) : 2 ≤ problem.1.val ∧ problem.1.val ≤ 9 := by
  have : ∀ divisor ∈ divisors, 2 ≤ divisor ∧ divisor ≤ 9 := by decide
  exact this _ problem.1.property

theorem mem_divisors {divisor : Nat} (low : 2 ≤ divisor) (high : divisor ≤ 9) : divisor ∈ divisors := by
  have : ∀ divisor < 10, 2 ≤ divisor → divisor ∈ divisors := by decide
  exact this _ (by omega) low

theorem page_at (bySum : Bool) (problem : Problem) (x y : Int) : (page problem).at (x, y) = if y = 0 then finished bySum problem (x, y) else none := by
  have row : ∀ count : Nat, Page.at ((List.range count).map fun (place : Nat) => (((-(place : Int) - 1, 0) : Site), digit (digitOf problem.2 place))) (x, y) =
      if y = 0 ∧ -(count : Int) ≤ x ∧ x < 0 then some (digit (digitOf problem.2 ((-x).toNat - 1))) else none := by
    intro count
    have built := Page.at_built (fun place : Site => some (digit (digitOf problem.2 ((-place.1).toNat - 1))))
      ((List.range count).map fun (place : Nat) => ((-(place : Int) - 1, 0) : Site)) (x, y)
    rw [List.filterMap_map] at built
    have same : (List.range count).filterMap ((fun place : Site => (some (digit (digitOf problem.2 ((-place.1).toNat - 1)))).map fun mark => (place, mark)) ∘
        fun (place : Nat) => ((-(place : Int) - 1, 0) : Site)) = (List.range count).map fun (place : Nat) => (((-(place : Int) - 1, 0) : Site), digit (digitOf problem.2 place)) := by
      have each : ∀ place : Nat, (-(-(place : Int) - 1)).toNat - 1 = place := by intro place; omega
      generalize List.range count = places
      induction places with
      | nil => rfl
      | cons first rest ih => rw [List.filterMap_cons, List.map_cons, ih]; simp [each]
    rw [same] at built
    rw [built]
    have : (x, y) ∈ (List.range count).map (fun (place : Nat) => ((-(place : Int) - 1, 0) : Site)) ↔ y = 0 ∧ -(count : Int) ≤ x ∧ x < 0 := by
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
      exact ⟨by rintro ⟨place, small, rfl, rfl⟩; omega, fun ⟨a, b, c⟩ => ⟨(-x).toNat - 1, by omega, by omega, a.symm⟩⟩
    simp only [this]
  simp only [page, Page.at_cons, row, finished, Prod.mk.injEq]
  grind

section Finished

variable {bySum : Bool} {problem : Problem} {x y : Int}

theorem of_bar (here : finished bySum problem (x, y) = some bar) : y = 0 ∧ x = -(size problem : Int) - 1 := by
  unfold finished at here; grind (splits := 16)

theorem of_digit {value : Nat} (here : finished bySum problem (x, y) = some (digit value)) : y = 0 ∧
    ((x = -(size problem : Int) - 2 ∧ value = problem.1.val) ∨
      (-(size problem : Int) ≤ x ∧ x < 0 ∧ value = digitOf problem.2 ((-x).toNat - 1))) := by
  unfold finished at here; grind (splits := 16)

theorem of_rem {divisor left : Nat} (here : finished bySum problem (x, y) = some (rem divisor left)) : bySum = false ∧ y = 1 ∧
    -(size problem : Int) ≤ x ∧ x ≤ 0 ∧ divisor = problem.1.val ∧ left = front problem.2 x % problem.1.val := by
  unfold finished at here; grind (splits := 16)

theorem of_total {sum : Nat} (here : finished bySum problem (x, y) = some (total sum)) : bySum = true ∧ y = 1 ∧
    -(size problem : Int) ≤ x ∧ x ≤ 0 ∧ sum = front problem.2 x % 3 := by
  unfold finished at here; grind (splits := 16)

theorem of_times {divisor count : Nat} (here : finished bySum problem (x, y) = some (times divisor count)) : bySum = false ∧ y = 2 ∧
    -(size problem : Int) ≤ x ∧ x < 0 ∧ divisor = problem.1.val ∧ count = dividend problem.1.val problem.2 x / problem.1.val := by
  unfold finished at here; grind (splits := 16)

theorem of_product {value : Nat} (here : finished bySum problem (x, y) = some (product value)) : bySum = false ∧ y = 3 ∧
    -(size problem : Int) ≤ x ∧ x < 0 ∧ value = dividend problem.1.val problem.2 x / problem.1.val * problem.1.val := by
  unfold finished at here; grind (splits := 16)

theorem at_state (low : -(size problem : Int) ≤ x) (high : x ≤ 0) : finished bySum problem (x, 1) =
    some (if bySum then total (front problem.2 x % 3) else rem problem.1.val (front problem.2 x % problem.1.val)) := by
  unfold finished; grind

theorem at_verdict : finished bySum problem (0, 2) = some (verdict (problem.2 % problem.1.val = 0)) := by
  simp [finished]

theorem at_times (low : -(size problem : Int) ≤ x) (high : x < 0) : finished false problem (x, 2) =
    some (times problem.1.val (dividend problem.1.val problem.2 x / problem.1.val)) := by
  unfold finished; grind

theorem at_product (low : -(size problem : Int) ≤ x) (high : x < 0) : finished false problem (x, 3) =
    some (product (dividend problem.1.val problem.2 x / problem.1.val * problem.1.val)) := by
  unfold finished; grind

theorem at_digit (low : -(size problem : Int) ≤ x) (high : x < 0) : finished bySum problem (x, 0) =
    some (digit (digitOf problem.2 ((-x).toNat - 1))) := by
  unfold finished; grind

theorem at_edge : finished bySum problem (0, 0) = none := by
  unfold finished; grind

theorem at_bar : finished bySum problem (-(size problem : Int) - 1, 0) = some bar := by simp [finished]

theorem at_divisor : finished bySum problem (-(size problem : Int) - 2, 0) = some (digit problem.1.val) := by
  unfold finished; grind

end Finished

/-! One digit further. -/

theorem front_zero (problem : Problem) : front problem.2 (-(size problem : Int)) = 0 := by
  have : (-(-(size problem : Int))).toNat = width problem.2 := by simp [size]
  rw [front, this, Nat.div_eq_of_lt (lt_width _)]

theorem front_edge (number : Nat) : front number 0 = number := by simp [front]

theorem front_next (number : Nat) {x : Int} (inside : x < 0) : front number (x + 1) = 10 * front number x + digitOf number ((-x).toNat - 1) := by
  obtain ⟨place, rfl⟩ : ∃ place : Nat, x = -(place : Int) - 1 := ⟨(-x).toNat - 1, by omega⟩
  have one : (-(-(place : Int) - 1)).toNat = place + 1 := by omega
  have two : (-(-(place : Int) - 1 + 1)).toNat = place := by omega
  simp only [front, digitOf, one, two, Nat.add_sub_cancel, Nat.pow_succ]
  rw [← Nat.div_div_eq_div_mul]; omega

theorem dividend_mod (divisor number : Nat) {x : Int} (inside : x < 0) : dividend divisor number x % divisor = front number (x + 1) % divisor := by
  rw [front_next number inside, dividend, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem sum_mod (number : Nat) {x : Int} (inside : x < 0) : (front number x % 3 + digitOf number ((-x).toNat - 1)) % 3 = front number (x + 1) % 3 := by
  rw [front_next number inside]; omega

/-! Which steps there are. -/

theorem mem_division {step : Step Mark} : step ∈ division ↔ ∃ divisor ∈ divisors, step = begin_ divisor ∨
    (∃ count < 10, step = multiply divisor count) ∨
    ∃ left < divisor, ∃ next < 10, step = goesIn divisor left next ∨ step = subtract divisor left next := by
  simp [division, List.mem_flatMap, List.mem_map, eq_comm, or_assoc]

theorem mem_test {step : Step Mark} : step ∈ test ↔ ∃ divisor ∈ divisors, ∃ left < divisor, step = readOff divisor left := by
  simp [test, List.mem_flatMap, List.mem_map, eq_comm]

theorem mem_trick {step : Step Mark} : step ∈ trick ↔ step = beginSum ∨
    ∃ sum < 3, step = readSum sum ∨ ∃ next < 10, step = addDigit sum next := by
  simp only [trick, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

/-- Any of the steps of the three skills. -/
def Any (step : Step Mark) : Prop := step ∈ division ∨ step ∈ test ∨ step ∈ trick

theorem seeing {step : Step Mark} (any : Any step) : Seeing step := by
  rcases any with member | member | member
  · obtain ⟨_, _, rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩⟩ := mem_division.mp member <;> exact ⟨_, _, _, _, _, rfl⟩
  · obtain ⟨_, _, _, _, rfl⟩ := mem_test.mp member; exact ⟨_, _, _, _, _, rfl⟩
  · obtain rfl | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ := mem_trick.mp member <;> exact ⟨_, _, _, _, _, rfl⟩

/-- The places to fill. -/
def blanks (bySum : Bool) (problem : Problem) : List Site :=
  (0, 2) :: ((List.range (size problem + 1)).map fun (place : Nat) => ((-(place : Int), 1) : Site)) ++
    if bySum then [] else ((List.range (size problem)).map fun (place : Nat) => ((-(place : Int) - 1, 2) : Site)) ++
      (List.range (size problem)).map fun (place : Nat) => ((-(place : Int) - 1, 3) : Site)

theorem mem_blanks {bySum : Bool} {problem : Problem} {x y : Int} : (x, y) ∈ blanks bySum problem ↔
    (x = 0 ∧ y = 2) ∨ (y = 1 ∧ -(size problem : Int) ≤ x ∧ x ≤ 0) ∨
      (bySum = false ∧ (y = 2 ∨ y = 3) ∧ -(size problem : Int) ≤ x ∧ x < 0) := by
  have row1 : (x, y) ∈ (List.range (size problem + 1)).map (fun (place : Nat) => ((-(place : Int), 1) : Site)) ↔
      y = 1 ∧ -(size problem : Int) ≤ x ∧ x ≤ 0 := by
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨by rintro ⟨place, small, rfl, rfl⟩; omega, fun ⟨a, b, c⟩ => ⟨(-x).toNat, by omega, by omega, a.symm⟩⟩
  have rows : ∀ row : Int, (x, y) ∈ (List.range (size problem)).map (fun (place : Nat) => ((-(place : Int) - 1, row) : Site)) ↔
      y = row ∧ -(size problem : Int) ≤ x ∧ x < 0 := by
    intro row
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨by rintro ⟨place, small, rfl, rfl⟩; omega, fun ⟨a, b, c⟩ => ⟨(-x).toNat - 1, by omega, by omega, a.symm⟩⟩
  cases bySum
  · simp only [blanks, List.mem_append, List.mem_cons, Prod.mk.injEq, row1, rows, Bool.false_eq_true, ite_false]; grind
  · simp only [blanks, List.mem_append, List.mem_cons, Prod.mk.injEq, row1, ite_true]; simp

theorem blanks_nodup (bySum : Bool) (problem : Problem) : (blanks bySum problem).Nodup := by
  have row1 : ((List.range (size problem + 1)).map fun (place : Nat) => ((-(place : Int), 1) : Site)).Nodup :=
    List.Pairwise.map _ (fun _ _ different same => different (by simp at same; omega)) List.nodup_range
  have rows : ∀ row : Int, ((List.range (size problem)).map fun (place : Nat) => ((-(place : Int) - 1, row) : Site)).Nodup := fun row =>
    List.Pairwise.map _ (fun _ _ different same => different (by simp at same; omega)) List.nodup_range
  cases bySum
  · simp only [blanks, Bool.false_eq_true, ite_false, List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, row1, ⟨rows 2, rows 3, ?_⟩, ?_⟩
    · simp; intro _ _ h; omega
    · intro one first other second
      simp only [List.mem_map] at first second
      obtain ⟨_, _, rfl⟩ := first; obtain ⟨_, _, rfl⟩ := second; simp
    · intro one first other second
      simp only [List.mem_map, List.mem_append] at first second
      obtain ⟨_, _, rfl⟩ := first
      rcases second with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · simp only [blanks, ite_true, List.append_nil, List.nodup_cons]
    exact ⟨by simp, row1⟩

/-- The first place where the calculation starts. -/
def first (problem : Problem) : Site := (-(size problem : Int), 1)

/-- From a page where only one way of working is open, the work ends with the finished page for it. -/
theorem fills (bySum : Bool) (problem : Problem) {all : List (Step Mark)} {start : Page Mark} (any : ∀ step ∈ all, Any step)
    (begun : Midway (page problem) start (finished bySum problem))
    (one : bySum = false → (∀ step ∈ division, step ∈ all) ∧ ∀ step ∈ test, step ∈ all)
    (two : bySum = true → problem.1.val = 3 ∧ ∀ step ∈ trick, step ∈ all)
    (closed : start.at (first problem) ≠ none ∨ (bySum = false ∧ (beginSum ∈ all → problem.1.val ≠ 3))) :
    Completes all start (finished bySum problem) ((blanks bySum problem).filter fun site => start.at site = none) := by
  have shown : ∀ now, Midway start now (finished bySum problem) → ∀ x : Int, now.at (x, 0) = finished bySum problem (x, 0) := by
    intro now midway x
    have here := (page_at bySum problem x 0).trans (ite_eq_left rfl)
    cases there : finished bySum problem (x, 0) with
    | some mark => exact midway.kept _ _ (begun.kept _ _ (here.trans there))
    | none => cases seen : now.at (x, 0) with
      | none => rfl
      | some mark => rw [midway.right _ _ seen] at there; cases there
  have low := divisor_bounds problem
  refine ⟨fun step member => seeing (any step member), ?_, begun.right, (blanks_nodup _ _).filter _, ?_, ?_⟩
  · rintro sees target mark member now midway ⟨x, y⟩ seen blank
    have becomes := midway.right
    have edge := fun (empty : now.at (x, 0) = none) => (shown now midway x).symm.trans empty
    have firstly : ∀ divisor, now.at (shift (x, y) (0, 0)) = some bar → now.at (shift (x, y) (-1, 0)) = some (digit divisor) →
        now.at (shift (x, y) (1, 1)) = none → shift (x, y) (1, 1) = first problem ∧ divisor = problem.1.val ∧ start.at (first problem) = none := by
      intro divisor one two blank
      obtain ⟨row, place⟩ := of_bar (becomes _ _ one)
      have where_ : shift (x, y) (1, 1) = first problem := by simp only [shift, first] at *; ext <;> simp <;> omega
      refine ⟨where_, ?_, ?_⟩
      · obtain ⟨_, ⟨_, same⟩ | ⟨_, _, _⟩⟩ := of_digit (becomes _ _ two)
        · exact same
        · simp only [shift] at *; omega
      · cases here : start.at (first problem) with
        | none => rfl
        | some mark => rw [where_, midway.kept _ _ here] at blank; cases blank
    have begins : finished bySum problem (first problem) = some (if bySum then total 0 else rem problem.1.val 0) := by
      rw [first, at_state (by omega) (by omega), front_zero]; simp
    rcases any _ member with belongs | belongs | belongs
    · obtain ⟨divisor, _, same | ⟨count, _, same⟩ | ⟨left, _, next, _, same | same⟩⟩ := mem_division.mp belongs <;>
        obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      · obtain ⟨where_, rfl, open_⟩ := firstly _ seen.1 seen.2 blank
        obtain ⟨rfl, _⟩ := closed.resolve_left (by simp [open_])
        exact ⟨by rw [where_, begins]; simp, by simp⟩
      · obtain ⟨rfl, row, a, b, rfl, rfl⟩ := of_times (becomes _ _ seen)
        refine ⟨?_, by simp⟩
        obtain rfl : y = 0 := by omega
        simp only [shift, Int.add_zero, Int.zero_add] at *
        exact at_product a b
      · obtain ⟨rfl, row, a, b, rfl, rfl⟩ := of_rem (becomes _ _ seen.1)
        obtain rfl : y = 0 := by omega
        simp only [shift, Int.add_zero, Int.zero_add] at *
        obtain ⟨_, ⟨_, _⟩ | ⟨_, inside, rfl⟩⟩ := of_digit (becomes _ _ seen.2)
        · omega
        · exact ⟨at_times a inside, by simp⟩
      · obtain ⟨rfl, row, a, b, rfl, rfl⟩ := of_rem (becomes _ _ seen.1)
        obtain rfl : y = 0 := by omega
        simp only [shift, Int.add_zero, Int.zero_add] at *
        obtain ⟨_, ⟨_, _⟩ | ⟨_, inside, rfl⟩⟩ := of_digit (becomes _ _ seen.2.1)
        · omega
        · refine ⟨?_, by simp⟩
          rw [at_state (by omega) (by omega), ← dividend_mod problem.1.val _ inside]; rfl
    · obtain ⟨divisor, _, left, _, same⟩ := mem_test.mp belongs
      obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      obtain ⟨rfl, row, a, b, rfl, rfl⟩ := of_rem (becomes _ _ seen.1)
      obtain rfl : y = 0 := by omega
      simp only [shift, Int.add_zero, Int.zero_add] at *
      have none_ := edge seen.2
      obtain rfl : x = 0 := by
        refine Int.le_antisymm b (Int.not_lt.mp fun inside => ?_)
        rw [at_digit a inside] at none_; cases none_
      exact ⟨by rw [at_verdict, front_edge], by simp [at_edge]⟩
    · obtain same | ⟨sum, _, same | ⟨next, _, same⟩⟩ := mem_trick.mp belongs <;>
        obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      · obtain ⟨where_, three, open_⟩ := firstly _ seen.1 seen.2 blank
        obtain ⟨_, no⟩ := closed.resolve_left (by simp [open_])
        exact absurd three.symm (no member)
      · obtain ⟨rfl, row, a, b, rfl⟩ := of_total (becomes _ _ seen.1)
        obtain rfl : y = 0 := by omega
        simp only [shift, Int.add_zero, Int.zero_add] at *
        have none_ := edge seen.2
        obtain rfl : x = 0 := by
          refine Int.le_antisymm b (Int.not_lt.mp fun inside => ?_)
          rw [at_digit a inside] at none_; cases none_
        exact ⟨by rw [at_verdict, front_edge, (two trivial).1], by simp [at_edge]⟩
      · obtain ⟨rfl, row, a, b, rfl⟩ := of_total (becomes _ _ seen.1)
        obtain rfl : y = 0 := by omega
        simp only [shift, Int.add_zero, Int.zero_add] at *
        obtain ⟨_, ⟨_, _⟩ | ⟨_, inside, rfl⟩⟩ := of_digit (becomes _ _ seen.2)
        · omega
        · refine ⟨?_, by simp⟩
          rw [at_state (by omega) (by omega), sum_mod _ inside]; rfl
  · rintro ⟨x, y⟩
    rw [List.mem_filter, mem_blanks]
    have here := page_at bySum problem x y
    constructor
    · rintro ⟨inside, empty⟩
      refine ⟨by simpa using empty, ?_⟩
      unfold finished
      grind
    · rintro ⟨empty, some_⟩
      refine ⟨?_, by simpa using empty⟩
      have row : y ≠ 0 := by
        rintro rfl
        have := shown start ⟨begun.right, fun _ _ => id⟩ x
        rw [empty] at this; exact some_ this.symm
      unfold finished at some_
      grind
  · rintro now midway ⟨⟨x, y⟩, member, empty⟩
    have member := mem_blanks.mp (List.mem_filter.mp member).1
    have full : ∀ place, now.at place ≠ none → now.at place = finished bySum problem place := by
      intro place there
      cases here : now.at place with
      | none => exact absurd here there
      | some mark => exact (midway.right _ _ here).symm
    have known := mem_divisors low.1 low.2
    have small : ∀ x, front problem.2 x % problem.1.val < problem.1.val := fun x => Nat.mod_lt _ (by omega)
    have few : ∀ x, dividend problem.1.val problem.2 x / problem.1.val < 10 := fun x => by
      have := small x
      have := digit_lt problem.2 ((-x).toNat - 1)
      rw [Nat.div_lt_iff_lt_mul (by omega), dividend]; omega
    have number := shown now midway
    have empty_start : now.at (first problem) = none → start.at (first problem) = none := fun empty => by
      cases here : start.at (first problem) with
      | none => rfl
      | some mark => rw [midway.kept _ _ here] at empty; cases empty
    /- In long division, what is missing next to a remainder can be filled in. -/
    have beside : bySum = false → ∀ x : Int, -(size problem : Int) ≤ x → x < 0 → now.at (x, 1) ≠ none →
        (now.at (x, 2) = none ∨ now.at (x, 3) = none ∨ now.at (x + 1, 1) = none) →
        ∃ sees target mark place, see sees target mark ∈ all ∧ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
          now.at (shift place target) = none := by
      rintro rfl x a b state missing
      have state := (full _ state).trans (at_state a (by omega))
      have next := (number x).trans (at_digit a b)
      by_cases how : now.at (x, 2) = none
      · exact ⟨_, _, _, (x, 0), (one rfl).1 _ (mem_division.mpr ⟨_, known, .inr (.inr ⟨_, small x, _, digit_lt _ _, .inl rfl⟩)⟩),
          by simpa [shift] using ⟨state, next⟩, by simpa [shift] using how⟩
      have how := (full _ how).trans (at_times a b)
      by_cases gone : now.at (x, 3) = none
      · exact ⟨_, _, _, (x, 0), (one rfl).1 _ (mem_division.mpr ⟨_, known, .inr (.inl ⟨_, few x, rfl⟩)⟩),
          by simpa [shift] using how, by simpa [shift] using gone⟩
      have after := missing.resolve_left (by simp [how]) |>.resolve_left gone
      have gone := (full _ gone).trans (at_product a b)
      exact ⟨_, _, _, (x, 0), (one rfl).1 _ (mem_division.mpr ⟨_, known, .inr (.inr ⟨_, small x, _, digit_lt _ _, .inr rfl⟩)⟩),
          by simpa [shift] using ⟨state, next, gone⟩, by simpa [shift] using after⟩
    by_cases states : ∀ x : Int, -(size problem : Int) ≤ x → x ≤ 0 → now.at (x, 1) ≠ none
    · rcases member with ⟨rfl, rfl⟩ | ⟨rfl, a, b⟩ | ⟨rfl, _, a, b⟩
      · have state := (full _ (states 0 (by omega) (by omega))).trans (at_state (by omega) (by omega))
        have edge := (number 0).trans at_edge
        cases bySum with
        | false =>
          exact ⟨_, _, _, (0, 0), (one rfl).2 _ (mem_test.mpr ⟨_, known, _, small 0, rfl⟩), by simpa [shift] using ⟨state, edge⟩, by simpa [shift] using empty⟩
        | true =>
          exact ⟨_, _, _, (0, 0), (two rfl).2 _ (mem_trick.mpr (.inr ⟨_, Nat.mod_lt _ (by decide), .inl rfl⟩)),
            by simpa [shift] using ⟨state, edge⟩, by simpa [shift] using empty⟩
      · exact absurd empty (states x a b)
      · refine beside rfl x a b (states x a (by omega)) ?_
        rcases (by assumption : y = 2 ∨ y = 3) with rfl | rfl
        · exact .inl empty
        · exact .inr (.inl empty)
    · /- Otherwise some place is the first one without a remainder or a sum so far. -/
      have least : ∃ place : Nat, place ≤ size problem ∧ now.at (-(size problem : Int) + place, 1) = none ∧
          ∀ other < place, now.at (-(size problem : Int) + (other : Nat), 1) ≠ none := by
        simp only [Classical.not_forall, Decidable.not_not] at states
        obtain ⟨x, a, b, empty⟩ := states
        have : ∃ place : Nat, place ≤ size problem ∧ now.at (-(size problem : Int) + place, 1) = none :=
          ⟨(x + size problem).toNat, by omega, by rw [show -(size problem : Int) + ((x + size problem).toNat : Int) = x by omega]; exact empty⟩
        obtain ⟨place, small, empty⟩ := this
        induction place using Nat.strongRecOn with
        | ind place ih =>
          by_cases earlier : ∃ other < place, now.at (-(size problem : Int) + (other : Nat), 1) = none
          · obtain ⟨other, less, blank⟩ := earlier
            exact ih other less (by omega) blank
          · exact ⟨place, small, empty, fun other less blank => earlier ⟨other, less, blank⟩⟩
      obtain ⟨place, inside, empty, before⟩ := least
      cases place with
      | zero =>
        have empty : now.at (first problem) = none := by simpa [first] using empty
        have b := (number _).trans at_bar
        have d := (number _).trans at_divisor
        have where_ : shift (-(size problem : Int) - 1, 0) (1, 1) = first problem := by simp [shift, first]
        have there : shift (-(size problem : Int) - 1, 0) (-1, 0) = (-(size problem : Int) - 2, 0) := by simp only [shift]; ext <;> simp; omega
        cases bySum with
        | false =>
          refine ⟨_, _, _, (-(size problem : Int) - 1, 0), (one rfl).1 _ (mem_division.mpr ⟨_, known, .inl rfl⟩), ?_, by rw [where_]; exact empty⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨by simpa [shift] using b, by rw [there]; exact d⟩
        | true =>
          refine ⟨_, _, _, (-(size problem : Int) - 1, 0), (two rfl).2 _ (mem_trick.mpr (.inl rfl)), ?_, by rw [where_]; exact empty⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨by simpa [shift] using b, by rw [there, d, (two rfl).1]⟩
      | succ place =>
        have state := before place (by omega)
        generalize same : -(size problem : Int) + (place : Int) = x at state
        have next : -(size problem : Int) + ((place + 1 : Nat) : Int) = x + 1 := by omega
        rw [next] at empty
        cases bySum with
        | false => exact beside rfl x (by omega) (by omega) state (.inr (.inr empty))
        | true =>
          have state := (full _ state).trans (at_state (by omega) (by omega))
          have next := (number x).trans (at_digit (by omega) (by omega))
          exact ⟨_, _, _, (x, 0), (two rfl).2 _ (mem_trick.mpr (.inr ⟨_, Nat.mod_lt _ (by decide), .inr ⟨_, digit_lt _ _, rfl⟩⟩)),
            by simpa [shift] using ⟨state, next⟩, by simpa [shift] using empty⟩

/-! The sheet. -/

def table : List Mark := (List.range 10).map digit ++ [bar, verdict true, verdict false] ++
  (List.range 9).flatMap (fun divisor => (List.range 9).map (rem (divisor + 1))) ++
  (List.range 9).flatMap (fun divisor => (List.range 10).map (times (divisor + 1))) ++ (List.range 82).map product ++ (List.range 3).map total

abbrev limits : Limits := ⟨269⟩

def mark (glyph : Glyph limits) : Mark := table.getD glyph.val bar

def glyph (number : Nat) : Glyph limits := ⟨number % 269, Nat.mod_lt _ (by decide)⟩

def glyphOf : Mark → Glyph limits
  | digit value => glyph value
  | bar => glyph 10
  | verdict divides => glyph (if divides then 11 else 12)
  | rem divisor left => glyph (13 + 9 * (divisor - 1) + left)
  | times divisor count => glyph (94 + 10 * (divisor - 1) + count)
  | product value => glyph (184 + value)
  | total sum => glyph (266 + sum)

theorem mark_distinct : ∀ {first second}, mark first = mark second → first = second := by
  have back : ∀ glyph, glyphOf (mark glyph) = glyph := by decide +kernel
  exact @fun first second same => by rw [← back first, same, back second]

theorem mark_digit : ∀ value < 10, mark (glyph value) = digit value := by decide +kernel
theorem apart : Apart glyph := by intro one other first second same; simp only [glyph, Fin.mk.injEq] at same; omega

/-- A mark that has a glyph. -/
def Drawn (this : Mark) : Prop := mark (glyphOf this) = this

theorem finished_drawn {bySum : Bool} {problem : Problem} {place : Site} {this : Mark} (here : finished bySum problem place = some this) : Drawn this := by
  have digits : ∀ value < 10, Drawn (digit value) := by unfold Drawn; decide +kernel
  have sign : Drawn bar := by unfold Drawn; decide +kernel
  have verdicts : ∀ divides, Drawn (verdict divides) := by unfold Drawn; decide +kernel
  have rems : ∀ divisor < 10, 2 ≤ divisor → ∀ left < divisor, Drawn (rem divisor left) := by unfold Drawn; decide +kernel
  have counts : ∀ divisor < 10, 2 ≤ divisor → ∀ count < 10, Drawn (times divisor count) := by unfold Drawn; decide +kernel
  have products : ∀ value < 82, Drawn (product value) := by unfold Drawn; decide +kernel
  have sums : ∀ sum < 3, Drawn (total sum) := by unfold Drawn; decide +kernel
  obtain ⟨low, high⟩ := divisor_bounds problem
  have few : ∀ x, dividend problem.1.val problem.2 x / problem.1.val < 10 := fun x => by
    have : front problem.2 x % problem.1.val < problem.1.val := Nat.mod_lt _ (by omega)
    have := digit_lt problem.2 ((-x).toNat - 1)
    rw [Nat.div_lt_iff_lt_mul (by omega), dividend]; omega
  simp only [finished] at here
  repeat' split at here
  all_goals first | (cases here; done) | skip
  all_goals cases here
  all_goals first
    | exact sign
    | exact verdicts _
    | exact digits _ (by omega)
    | exact digits _ (digit_lt _ _)
    | exact sums _ (Nat.mod_lt _ (by decide))
    | exact rems _ (by omega) low _ (Nat.mod_lt _ (by omega))
    | exact counts _ (by omega) low _ (few _)
    | exact products _ (Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_of_lt_succ (few _)) high))

/-- Does the divisor go into the number without anything left over? -/
def tasks (_ : Unit) : Contracts.Task Problem Bool :=
  ⟨⟨(⟨2, by decide⟩, 0)⟩, fun problem answer => answer = decide (problem.2 % problem.1.val = 0), fun _ => ⟨_, rfl⟩⟩

inductive Kind where
  | divisor
  | number
  | verdict

def Value : Kind → Type
  | .divisor => {divisor : Nat // divisor ∈ divisors}
  | .number => Nat
  | .verdict => Bool

def content : Content (fun _ : Unit => Problem) (fun _ => Bool) where
  Kind := Kind
  Value := Value
  question _ problem := [⟨.divisor, problem.1⟩, ⟨.number, problem.2⟩]
  answer _ divides := [⟨.verdict, divides⟩]

theorem divisor_small (divisor : {divisor : Nat // divisor ∈ divisors}) : divisor.val < 10 := by
  have := (divisor_bounds (divisor, 0)).2; simp only at this; omega

def divisorNotation : Notation limits (Value .divisor) where
  writes divisor words := words = [[glyph divisor.val]]
  writable _ := ⟨_, rfl⟩
  readable {first second _} one other := by
    have := one.symm.trans other
    simp only [List.cons.injEq, and_true] at this
    exact Subtype.ext (apart (divisor_small first) (divisor_small second) this)

def verdictNotation : Notation limits (Value .verdict) where
  writes divides words := words = [[glyphOf (verdict divides)]]
  writable _ := ⟨_, rfl⟩
  readable {first second _} one other := by
    have : ∀ one other : Bool, [[glyphOf (verdict one)]] = [[glyphOf (verdict other)]] → one = other := by decide
    exact this _ _ (one.symm.trans other)

def home : ∀ kind, Notation limits (Value kind)
  | .divisor => divisorNotation
  | .number => numerals apart
  | .verdict => verdictNotation

/-- The number ends at the edge. In front of it are a bar and the divisor. -/
def question : QuestionLayout limits where
  cell sizes place :=
    let long := (sizes.getD 1 []).getD 0 0
    if place.2 = 0 then
      if place.1 = -(long : Int) - 1 then .mark (some (glyph 10))
      else if place.1 = -(long : Int) - 2 then .glyph 0 0 0 none
      else if -(long : Int) ≤ place.1 ∧ place.1 < 0 then .glyph 1 0 ((-place.1).toNat - 1) none
      else .mark none
    else .mark none
  cursor _ := (0, 0)

/-- The answer is the mark in row 2 behind the number. -/
def verdictTrack : Track limits := ⟨(.edge, .edge), (0, 2), (1, 2), (1, 0), none, false, none, none⟩
def answer : AnswerLayout limits := fun value => if value = 0 then some verdictTrack else none

abbrev written (problem : Problem) : List (Words limits) := [[[glyph problem.1.val]], [(digits problem.2).map glyph]]

theorem spelled {problem : Problem} {words : List (Words limits)} (spells : Spells home (content.question () problem) words) :
    words = written problem := by
  match words, spells with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

theorem render_page (problem : Problem) (place : Site) :
    (page problem).at place = ((question.render (written problem)).ink place).map mark := by
  obtain ⟨x, y⟩ := place
  rw [page_at false]
  simp only [QuestionLayout.render, question, sizes, List.map_cons, List.map_nil, length_digits, List.getD_cons_zero, List.getD_cons_succ]
  by_cases row : y = 0
  · subst row
    simp only [ite_true, finished]
    change (if x = -(size problem : Int) - 1 then _ else _) = Option.map mark (Cell.shown _ (if x = -(size problem : Int) - 1 then _ else if x = -(size problem : Int) - 2 then _ else if -(size problem : Int) ≤ x ∧ x < 0 then _ else _))
    split
    · change some bar = some (mark (glyph 10))
      rw [show mark (glyph 10) = bar by decide +kernel]
    · split
      · simp only [Cell.shown, glyphAt]
        change _ = Option.map mark (some (glyph problem.1.val))
        rw [Option.map_some, mark_digit _ (divisor_small _)]
      · split
        · rename_i inside
          simp only [Cell.shown, glyphAt]
          change _ = Option.map mark ((((digits problem.2).map glyph)[(-x).toNat - 1]?).or none)
          have : (-x).toNat - 1 < width problem.2 := by have := inside; simp only [size] at this; omega
          rw [get_digits this]
          simp [mark_digit _ (digit_lt _ _)]
        · rfl
  · simp [row, Cell.shown]

theorem page_injective {first second : Problem} (same : ∀ place, (page first).at place = (page second).at place) : first = second := by
  have here : ∀ x : Int, finished false first (x, 0) = finished false second (x, 0) := fun x => by
    have := same (x, 0); rwa [page_at false, page_at false] at this
  have wide : size first = size second := by
    have := (of_bar ((here _).symm.trans at_bar)).2
    omega
  have divisor : first.1.val = second.1.val := by
    have := (here _).symm.trans at_divisor
    rw [wide, at_divisor] at this
    exact (Mark.digit.inj (Option.some.inj this)).symm
  refine Prod.ext (Subtype.ext divisor) ?_
  rw [← value_digits first.2, ← value_digits second.2]
  congr 1
  refine List.ext_getElem? fun place => ?_
  have wide : width first.2 = width second.2 := wide
  by_cases inside : place < width first.2
  · have := here (-(place : Int) - 1)
    rw [at_digit (by simp only [size]; omega) (by omega), at_digit (by simp only [size]; omega) (by omega)] at this
    have back : (-(-(place : Int) - 1)).toNat - 1 = place := by omega
    rw [back] at this
    have := Mark.digit.inj (Option.some.inj this)
    simp [digits, inside, wide ▸ inside, this]
  · rw [List.getElem?_eq_none (by simp [digits]; omega), List.getElem?_eq_none (by simp [digits]; omega)]

def presentation : Presentation limits tasks content where
  home := home
  definite kind {_ _ _} one other := by cases kind <;> exact Eq.trans one (Eq.symm other)
  sheet _ := {
    question := question
    answer := answer
    displays := by
      intro problem words spells
      cases spelled spells
      intro value word place present
      match value, word, place with
      | 0, 0, 0 =>
        refine ⟨(-(size problem : Int) - 2, 0), none, ?_⟩
        simp only [question, sizes, List.map_cons, List.map_nil, length_digits, List.getD_cons_zero, List.getD_cons_succ, size, ite_true]
        rw [ite_eq_right (by omega)]
      | 0, 0, _ + 1 => simp [glyphAt] at present
      | 1, 0, place =>
        have inside : place < width problem.2 := by simpa [glyphAt, digits] using present
        refine ⟨(-(place : Int) - 1, 0), none, ?_⟩
        have back : (-(-(place : Int) - 1)).toNat - 1 = place := by omega
        simp only [question, sizes, List.map_cons, List.map_nil, length_digits, List.getD_cons_zero, List.getD_cons_succ, back, ite_true]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      | 0, _ + 1, _ => simp [glyphAt] at present
      | 1, _ + 1, _ => simp [glyphAt] at present
      | _ + 2, _, _ => simp [glyphAt] at present
    legible := by
      intro first second one other spellsOne spellsOther same
      cases spelled spellsOne
      cases spelled spellsOther
      exact page_injective fun place => by rw [render_page, render_page, same] }

def drawing : Drawing presentation Mark where
  mark := mark
  distinct := mark_distinct
  page _ := page
  drawn _ {problem board} sets place := by
    obtain ⟨words, spells, rfl⟩ := sets
    cases spelled spells
    exact render_page problem place

theorem track_site (cursor : Site) : verdictTrack.site cursor 0 0 = (0, 2) ∧ verdictTrack.site cursor 0 1 = (1, 2) := by
  simp [Track.site, verdictTrack, Origin.start]

/-- What is read on the sheet is the mark behind the number, if nothing follows it. -/
theorem shows_verdict {board : Board limits} (divides : Bool) (behind : board.ink (1, 2) = none) :
    answer.Shows [[[glyphOf (verdict divides)]]] board ↔ board.ink (0, 2) = some (glyphOf (verdict divides)) := by
  obtain ⟨zero, one⟩ := track_site board.pos
  constructor
  · intro shows
    obtain ⟨_, text, along, _, _, same⟩ := shows 0 (Nat.zero_le _)
    have same : text = [glyphOf (verdict divides)] := by simpa [verdictTrack, padding] using same
    have := along 0 (Nat.zero_le _)
    change board.ink (verdictTrack.site board.pos 0 0) = _ at this
    rw [zero] at this; simp [this, same]
  · intro here value inside
    match value with
    | 0 =>
      refine ⟨Nat.le_refl _, [glyphOf (verdict divides)], fun place less => ?_, 0, 0, by simp [verdictTrack, padding]⟩
      change board.ink (verdictTrack.site board.pos 0 place) = _
      match place with
      | 0 => rw [zero, here]; rfl
      | 1 => rw [one, behind]; rfl
      | _ + 2 => simp at less
    | 1 => rfl
    | _ + 2 => exact absurd inside (by simp)

theorem answers (bySum : Bool) {problem : Problem} {last : Page Mark} (ends : last.at = finished bySum problem) :
    drawing.Answers () problem last := by
  intro start _
  have behind : last.at (1, 2) = none := by rw [ends]; cases bySum <;> simp [finished]
  have here : last.at (0, 2) = some (verdict (decide (problem.2 % problem.1.val = 0))) := by rw [ends]; exact at_verdict
  have shows := fun divides => shows_verdict (board := ⟨fun place => (last.at place).map glyphOf, start.pos⟩) divides (by simp [behind])
  refine ⟨⟨fun place => (last.at place).map glyphOf, start.pos⟩, rfl, fun place => ?_, decide (problem.2 % problem.1.val = 0),
    ⟨⟨[[[glyphOf (verdict (decide (problem.2 % problem.1.val = 0)))]]], ⟨rfl, trivial⟩, (shows _).mpr (by simp [here])⟩, ?_⟩, rfl⟩
  · cases seen : last.at place with
    | none => simp [seen]
    | some this => simp [seen]; exact (finished_drawn (ends ▸ seen)).symm
  · intro other words spells shown
    match words, spells with
    | [_], ⟨first, _⟩ =>
      cases show _ = _ from first
      have := (shows other).mp shown
      simp only [here, Option.map_some, Option.some.injEq] at this
      have same : ∀ right other : Bool, glyphOf (verdict right) = glyphOf (verdict other) → other = right := by decide
      exact same _ _ this

/-- With nothing behind the number, there is no answer. -/
theorem no_answer {problem : Problem} {last : Page Mark} (blank : last.at (0, 2) = none) : ¬ drawing.Answers () problem last := by
  intro answers
  obtain ⟨board, _, same, divides, ⟨⟨words, spells, shows⟩, _⟩, _⟩ := answers (question.render (written problem)) ⟨written problem, ⟨rfl, rfl, trivial⟩, rfl⟩
  match words, spells with
  | [_], ⟨first, _⟩ =>
    cases show _ = _ from first
    obtain ⟨_, text, along, _, _, padded⟩ := shows 0 (Nat.zero_le _)
    have start := along 0 (Nat.zero_le _)
    have empty : board.ink (0, 2) = none := by
      have := same (0, 2)
      rw [blank] at this
      exact Option.map_eq_none_iff.mp this.symm
    change board.ink (verdictTrack.site board.pos 0 0) = _ at start
    rw [(track_site board.pos).1, empty] at start
    have text_ : text = [glyphOf (verdict divides)] := by simpa [verdictTrack, padding] using padded
    simp [text_] at start

/-! What the work takes. -/

/-- Only reading off the remainder may still be new, and it goes by two things. -/
def price (known : Bool) (place : Site) : Nat := if place = (0, 2) then (if known then 0 else 2) else 0

theorem left_filter (places : List Site) (price : Site → Nat) (now : Page Mark) :
    Completes.left (places.filter fun site => now.at site = none) price now = Completes.left places price now := by
  simp [Completes.left, List.filter_filter]

theorem sum_const {Item : Type} (value : Item → Nat) (same : Nat) : ∀ items : List Item, (∀ item ∈ items, value item = same) →
    (items.map value).sum = items.length * same
  | [], _ => by simp
  | item :: items, all => by
    rw [List.map_cons, List.sum_cons, all item (by simp), sum_const value same items fun item member => all item (by simp [member])]
    rw [List.length_cons, Nat.succ_mul]; omega

theorem blank_blanks (bySum : Bool) (problem : Problem) : ∀ site ∈ blanks bySum problem, (page problem).at site = none := by
  rintro ⟨x, y⟩ member
  have := mem_blanks.mp member
  rw [page_at bySum, ite_eq_right (by omega)]

theorem left_page (bySum known : Bool) (problem : Problem) :
    Completes.left (blanks bySum problem) (fun site => 1 + price known site) (page problem) =
      (if bySum then size problem + 2 else 3 * size problem + 2) + if known then 0 else 2 := by
  rw [Completes.left, List.filter_eq_self.mpr fun site member => by simp [blank_blanks bySum problem site member]]
  have row1 : (((List.range (size problem + 1)).map fun (place : Nat) => ((-(place : Int), 1) : Site)).map fun site => 1 + price known site).sum = size problem + 1 := by
    rw [sum_const _ 1]
    · simp
    · intro site member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; simp [price]
  have rows : ∀ row : Int, (((List.range (size problem)).map fun (place : Nat) => ((-(place : Int) - 1, row) : Site)).map fun site => 1 + price known site).sum = size problem := by
    intro row
    rw [sum_const _ 1]
    · simp
    · intro site member; obtain ⟨place, _, rfl⟩ := List.mem_map.mp member
      have : ¬ (-(place : Int) - 1 = 0) := by omega
      simp [price, this]
  cases bySum <;> cases known <;>
    simp only [blanks, List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append_nat, row1, rows, ite_true, ite_false, Bool.false_eq_true,
      List.map_nil, List.sum_nil] <;> simp [price] <;> omega

/-- Which steps are automatic: all of them, except perhaps reading off the remainder. -/
def Known (all : List (Step Mark)) (known : Bool) (automatic : Step Mark → Bool) : Prop :=
  ∀ step ∈ all, (step ∈ test → automatic step = known) ∧ (step ∉ test → automatic step = true)

theorem apart_test : ∀ step ∈ test, step ∉ division ∧ step ∉ trick := by decide +kernel

section Work

variable {bySum : Bool} {problem : Problem} {all : List (Step Mark)} {start : Page Mark} {known : Bool} {automatic : Step Mark → Bool}

theorem priced (any : ∀ step ∈ all, Any step) (begun : Midway (page problem) start (finished bySum problem)) (which : Known all known automatic) :
    Completes.Priced all automatic start (finished bySum problem) (price (known || bySum)) := by
  intro now midway target this can
  refine recognizing_eq can fun step member offers => ?_
  have becomes := midway.right
  by_cases reads : step ∈ test
  · rw [(which step member).1 reads]
    obtain ⟨divisor, _, left, _, rfl⟩ := mem_test.mp reads
    obtain ⟨⟨x, y⟩, seen, _, same⟩ := see_acts.mp offers
    simp only [Act.mk.injEq, Done.written.injEq, true_and] at same
    obtain ⟨rfl, _⟩ := same
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
    obtain ⟨rfl, row, a, b, _⟩ := of_rem (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    have none_ := seen.2
    obtain rfl : x = 0 := by
      refine Int.le_antisymm b (Int.not_lt.mp fun inside => ?_)
      have := midway.kept _ _ (begun.kept (x, 0) _ (((page_at false problem x 0).trans (ite_eq_left rfl)).trans (at_digit a inside)))
      rw [this] at none_; cases none_
    simp [price, shift, Step.cue, see, readOff]
  · rw [(which step member).2 reads]
    simp only [ite_true, price]
    split
    · rename_i there
      subst there
      cases bySum with
      | true => simp
      | false =>
        exfalso
        rcases any step member with belongs | belongs | belongs
        · obtain ⟨divisor, _, rfl | ⟨count, _, rfl⟩ | ⟨left, _, next, _, rfl | rfl⟩⟩ := mem_division.mp belongs <;>
            obtain ⟨⟨x, y⟩, seen, _, same⟩ := see_acts.mp offers <;>
            simp only [Act.mk.injEq, Done.written.injEq, true_and, shift, Prod.mk.injEq] at same <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
          · have := of_bar (becomes _ _ seen.1); omega
          · have := of_times (becomes _ _ seen); omega
          · obtain ⟨_, ⟨_, _⟩ | ⟨_, _, _⟩⟩ := of_digit (becomes _ _ seen.2) <;> omega
          · have := of_rem (becomes _ _ seen.1); omega
        · exact reads belongs
        · obtain rfl | ⟨sum, _, rfl | ⟨next, _, rfl⟩⟩ := mem_trick.mp belongs <;>
            obtain ⟨⟨x, y⟩, seen, _, same⟩ := see_acts.mp offers <;>
            simp only [Act.mk.injEq, Done.written.injEq, true_and, shift, Prod.mk.injEq] at same <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
          · have := of_bar (becomes _ _ seen.1); omega
          · have := of_total (becomes _ _ seen.1); simp at this
          · have := of_total (becomes _ _ seen.1); simp at this
    · rfl

/-- Long division, when nothing else can start. -/
theorem division_fills (any : ∀ step ∈ all, Any step) (one : (∀ step ∈ division, step ∈ all) ∧ ∀ step ∈ test, step ∈ all)
    (closed : beginSum ∈ all → problem.1.val ≠ 3) : Completes all (page problem) (finished false problem)
      ((blanks false problem).filter fun site => (page problem).at site = none) := by
  refine fills false problem any ⟨?_, fun _ _ => id⟩ (fun _ => one) (fun same => by cases same) (.inr ⟨rfl, closed⟩)
  rintro ⟨x, y⟩ mark here
  rw [page_at false] at here
  split at here
  · exact here
  · cases here

theorem division_takes (any : ∀ step ∈ all, Any step) (one : (∀ step ∈ division, step ∈ all) ∧ ∀ step ∈ test, step ∈ all)
    (closed : beginSum ∈ all → problem.1.val ≠ 3) (which : Known all known automatic) (most : Rat) :
    Takes all automatic ⟨page problem, []⟩ most ↔ ((3 * size problem + 2 + if known then 0 else 2 : Nat) : Rat) ≤ most := by
  have filled := division_fills any one closed
  have begun : Midway (page problem) (page problem) (finished false problem) := ⟨filled.start, fun _ _ => id⟩
  rw [filled.takes (priced any begun which), ← filled.left_all, left_filter, Bool.or_false, left_page]; rfl

/-! With the digit-sum test there are two ways to start on a question about 3, and each rules out the other. -/

def marks (bySum : Bool) : Mark := if bySum then total 0 else rem 3 0

theorem begins (three : problem.1.val = 3) (bySum : Bool) : finished bySum problem (first problem) = some (marks bySum) := by
  rw [first, at_state (by omega) (by omega), front_zero, three]; simp [marks]

theorem begun (three : problem.1.val = 3) (bySum : Bool) :
    Midway (page problem) ((first problem, marks bySum) :: page problem) (finished bySum problem) := by
  constructor
  · rintro ⟨x, y⟩ mark here
    rw [Page.at_cons] at here
    split at here
    · rename_i same; rw [← same, begins three]; exact here
    · rw [page_at bySum] at here
      split at here
      · exact here
      · cases here
  · rintro ⟨x, y⟩ mark here
    rw [Page.at_cons, ite_eq_right]
    · exact here
    · intro same; simp only [first, Prod.mk.injEq] at same
      rw [page_at bySum, ite_eq_right (by omega)] at here; cases here

theorem after_fills (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3) (bySum : Bool) :
    Completes all ((first problem, marks bySum) :: page problem) (finished bySum problem)
      ((blanks bySum problem).filter fun site => Page.at ((first problem, marks bySum) :: page problem) site = none) :=
  fills bySum problem any (begun three bySum) (fun _ => ⟨fun step member => every step (.inl member), fun step member => every step (.inr (.inl member))⟩)
    (fun _ => ⟨three, fun step member => every step (.inr (.inr member))⟩) (.inl (by simp [Page.at_cons]))

theorem two_starts (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3) :
    (options all ⟨page problem, []⟩).Perm [⟨[], .written (first problem) (marks false)⟩, ⟨[], .written (first problem) (marks true)⟩] := by
  refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (by simp [marks])).mpr fun act => ?_
  have empty : (page problem).at (first problem) = none := by rw [first, page_at false, ite_eq_right (by decide)]
  have only : ∀ {x y mark}, (page problem).at (x, y) = some mark → y = 0 ∧ finished false problem (x, y) = some mark := by
    intro x y mark here
    rw [page_at false] at here
    split at here
    · exact ⟨by assumption, here⟩
    · cases here
  have firstly : ∀ {x y : Int} {divisor}, (page problem).at (shift (x, y) (0, 0)) = some bar →
      (page problem).at (shift (x, y) (-1, 0)) = some (digit divisor) → shift (x, y) (1, 1) = first problem ∧ divisor = 3 := by
    intro x y divisor one two
    obtain ⟨row, place⟩ := of_bar (only one).2
    refine ⟨by simp only [shift, first] at *; ext <;> simp <;> omega, ?_⟩
    obtain ⟨_, ⟨_, same⟩ | ⟨_, _, _⟩⟩ := of_digit (only two).2
    · exact same.trans three
    · simp only [shift] at *; omega
  have starts : ∀ mark, see [((0, 0), some bar), ((-1, 0), some (digit 3))] (1, 1) mark ∈ all →
      (⟨[], .written (first problem) mark⟩ : Act Mark) ∈ options all ⟨page problem, []⟩ := by
    intro mark member
    have where_ : shift (-(size problem : Int) - 1, 0) (1, 1) = first problem := by simp [shift, first]
    refine mem_options.mpr ⟨_, member, see_acts.mpr ⟨(-(size problem : Int) - 1, 0), ?_, by rw [where_]; exact empty, by rw [where_]⟩⟩
    have there : shift (-(size problem : Int) - 1, 0) (-1, 0) = (-(size problem : Int) - 2, 0) := by simp only [shift]; ext <;> simp; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · have := (page_at false problem (-(size problem : Int) - 1) 0).trans ((ite_eq_left rfl).trans at_bar)
      simpa [shift] using this
    · rw [there]
      exact (page_at false problem (-(size problem : Int) - 2) 0).trans ((ite_eq_left rfl).trans (at_divisor.trans (by rw [three])))
  constructor
  · intro can
    obtain ⟨step, member, offers⟩ := mem_options.mp can
    rcases any step member with belongs | belongs | belongs
    · obtain ⟨divisor, _, rfl | ⟨count, _, rfl⟩ | ⟨left, _, next, _, rfl | rfl⟩⟩ := mem_division.mp belongs <;>
        obtain ⟨⟨x, y⟩, seen, _, rfl⟩ := see_acts.mp offers <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      · obtain ⟨where_, rfl⟩ := firstly seen.1 seen.2
        simp [where_, marks]
      · obtain ⟨row, here⟩ := only seen; have := of_times here; omega
      · obtain ⟨row, here⟩ := only seen.1; have := of_rem here; omega
      · obtain ⟨row, here⟩ := only seen.1; have := of_rem here; omega
    · obtain ⟨divisor, _, left, _, rfl⟩ := mem_test.mp belongs
      obtain ⟨⟨x, y⟩, seen, _, rfl⟩ := see_acts.mp offers
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      obtain ⟨row, here⟩ := only seen.1; have := of_rem here; omega
    · obtain rfl | ⟨sum, _, rfl | ⟨next, _, rfl⟩⟩ := mem_trick.mp belongs <;>
        obtain ⟨⟨x, y⟩, seen, _, rfl⟩ := see_acts.mp offers <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      · obtain ⟨where_, _⟩ := firstly seen.1 seen.2
        simp [where_, marks]
      · obtain ⟨row, here⟩ := only seen.1; have := of_total here; omega
      · obtain ⟨row, here⟩ := only seen.1; have := of_total here; omega
  · intro member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact starts _ (every _ (.inl (mem_division.mpr ⟨3, by decide, .inl rfl⟩)))
    · exact starts _ (every _ (.inr (.inr (mem_trick.mpr (.inl rfl)))))

theorem left_first (known bySum : Bool) :
    Completes.left (blanks bySum problem) (fun site => 1 + price known site) ((first problem, marks bySum) :: page problem) + 1 =
      (if bySum then size problem + 2 else 3 * size problem + 2) + if known then 0 else 2 := by
  have member : first problem ∈ blanks bySum problem := mem_blanks.mpr (.inr (.inl ⟨rfl, by simp, by omega⟩))
  rw [← left_page, ← Completes.left_after (mark := marks bySum) (blanks_nodup bySum problem) _ member (blank_blanks bySum problem _ member)]
  simp [price, first]

theorem start_attention (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3)
    (which : Known all known automatic) (bySum : Bool) :
    attention all automatic ⟨page problem, []⟩ ⟨[], .written (first problem) (marks bySum)⟩ = 2 := by
  have starts := two_starts any every three
  have can : ⟨[], .written (first problem) (marks bySum)⟩ ∈ options all ⟨page problem, []⟩ := starts.mem_iff.mpr (by cases bySum <;> simp)
  have gone : ∀ other, (⟨[], .written (first problem) other⟩ : Act Mark) ∉
      options all (Work.after ⟨page problem, []⟩ ⟨[], .written (first problem) (marks bySum)⟩) := by
    intro other still
    obtain ⟨_, site, mark, same, _, blank, _⟩ := (after_fills any every three bySum).option
      ⟨(after_fills any every three bySum).start, fun _ _ => id⟩ (show _ ∈ options all ⟨(first problem, marks bySum) :: page problem, []⟩ from still)
    cases same
    simp [Page.at_cons] at blank
  have ruled : ruledOut all ⟨page problem, []⟩ ⟨[], .written (first problem) (marks bySum)⟩ = 1 := by
    rw [ruledOut, (starts.filter _).length_eq]
    cases bySum <;> simp [marks] at gone <;> simp [gone, marks]
  have free : recognizing all automatic ⟨page problem, []⟩ ⟨[], .written (first problem) (marks bySum)⟩ = 0 := by
    refine recognizing_eq can fun step member offers => ?_
    rw [(which step member).2, ite_eq_left rfl]
    intro reads
    obtain ⟨divisor, _, left, _, rfl⟩ := mem_test.mp reads
    obtain ⟨⟨x, y⟩, seen, _, _⟩ := see_acts.mp offers
    have here := seen _ (List.mem_cons_self)
    simp only [shift] at here
    rw [page_at false] at here
    split at here
    · have := of_rem here; omega
    · cases here
  simp [attention, ruled, free]

theorem both_average (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3)
    (which : Known all known automatic) : OverWithin all (3 * size problem + 2) ⟨page problem, []⟩ ∧
      average all automatic (3 * size problem + 2) ⟨page problem, []⟩ = ((2 * size problem + 3 + if known then 0 else 1 : Nat) : Rat) := by
  have starts := two_starts any every three
  have few : ∀ bySum, Completes.left ((blanks bySum problem).filter fun site => Page.at ((first problem, marks bySum) :: page problem) site = none)
      (fun _ => 1) ((first problem, marks bySum) :: page problem) ≤ 3 * size problem + 1 := by
    intro bySum
    have := left_first (problem := problem) true bySum
    have less : Completes.left (blanks bySum problem) (fun _ => 1) ((first problem, marks bySum) :: page problem) =
        Completes.left (blanks bySum problem) (fun site => 1 + price true site) ((first problem, marks bySum) :: page problem) := by
      congr 1; funext site; simp [price]
    rw [left_filter, less]
    cases bySum <;> simp at this <;> omega
  have rest : ∀ bySum, average all automatic (3 * size problem + 1) ⟨(first problem, marks bySum) :: page problem, []⟩ =
      ((if bySum then size problem + 1 else 3 * size problem + 1 + if known then 0 else 2 : Nat) : Rat) := by
    intro bySum
    have filled := after_fills any every three bySum
    rw [filled.average_eq (priced any (begun three bySum) which) _ _ ⟨filled.start, fun _ _ => id⟩ (few bySum), left_filter]
    have := left_first (problem := problem) (known || bySum) bySum
    congr 1
    cases bySum <;> cases known <;> simp at this ⊢ <;> omega
  constructor
  · intro act can
    have := starts.mem_iff.mp can
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact (after_fills any every three false).over _ _ ⟨(after_fills any every three false).start, fun _ _ => id⟩ (few false)
    · exact (after_fills any every three true).over _ _ ⟨(after_fills any every three true).start, fun _ _ => id⟩ (few true)
  · rw [average, sum_perm _ starts, starts.length_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      start_attention any every three which]
    rw [show Work.after ⟨page problem, []⟩ ⟨[], .written (first problem) (marks false)⟩ = ⟨(first problem, marks false) :: page problem, []⟩ from rfl,
      show Work.after ⟨page problem, []⟩ ⟨[], .written (first problem) (marks true)⟩ = ⟨(first problem, marks true) :: page problem, []⟩ from rfl,
      rest false, rest true]
    cases known <;> simp <;> push_cast <;> grind

theorem both_takes (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3)
    (which : Known all known automatic) (most : Rat) : Takes all automatic ⟨page problem, []⟩ most ↔
      ((2 * size problem + 3 + if known then 0 else 1 : Nat) : Rat) ≤ most := by
  obtain ⟨over, same⟩ := both_average any every three which
  rw [takes_iff over, same]

theorem division_right (any : ∀ step ∈ all, Any step) (one : (∀ step ∈ division, step ∈ all) ∧ ∀ step ∈ test, step ∈ all)
    (closed : beginSum ∈ all → problem.1.val ≠ 3) {last : Work Mark} (reaches : Reaches all ⟨page problem, []⟩ last)
    (over : options all last = []) : drawing.Answers () problem last.page :=
  answers false ((division_fills any one closed).ends reaches over)

theorem both_right (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3)
    {last : Work Mark} (reaches : Reaches all ⟨page problem, []⟩ last) (over : options all last = []) :
    drawing.Answers () problem last.page := by
  have starts := two_starts any every three
  cases reaches with
  | refl => have := starts.length_eq; simp [over] at this
  | step can rest =>
    have := starts.mem_iff.mp can
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact answers false ((after_fills any every three false).ends rest over)
    · exact answers true ((after_fills any every three true).ends rest over)

end Work

/-! What comes up. -/

/-- Paper and mind, for divisibility. -/
noncomputable abbrev model := paper tasks Mark
def onPaper : model.Writing := ⟨drawing⟩

/-- How many times each divisor goes, as a product. -/
def tables : List (Step Mark) := divisors.flatMap fun divisor => (List.range 10).map (multiply divisor)

/-- Long division, apart from the times tables. -/
def bringDown : List (Step Mark) := divisors.flatMap fun divisor =>
  begin_ divisor :: (List.range divisor).flatMap fun left => (List.range 10).flatMap fun next => [goesIn divisor left next, subtract divisor left next]

theorem division_split (step : Step Mark) : step ∈ division ↔ step ∈ tables ∨ step ∈ bringDown := by
  simp only [division, tables, bringDown, List.mem_flatMap, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨d, hd, (h | h) | h⟩
    · exact .inr ⟨d, hd, .inl h⟩
    · exact .inl ⟨d, hd, h⟩
    · exact .inr ⟨d, hd, .inr h⟩
  · rintro (⟨d, hd, h⟩ | ⟨d, hd, h | h⟩)
    · exact ⟨d, hd, .inl (.inr h)⟩
    · exact ⟨d, hd, .inl (.inl h)⟩
    · exact ⟨d, hd, .inr h⟩

/-- The page for a question of this size. -/
def shownIn (count divisor number : Nat) : Page Mark :=
  ((-(count : Int) - 1, 0), bar) :: ((-(count : Int) - 2, 0), digit divisor) ::
    (List.range count).map fun (place : Nat) => ((-(place : Int) - 1, 0), digit (digitOf number place))

def sized (number : Nat) : Nat := if number < 10 then 1 else 2

theorem sized_page {divisor : { this : Nat // this ∈ divisors }} {number : Nat} (small : number < 100) :
    page (divisor, number) = shownIn (sized number) divisor.val number := by
  have : size (divisor, number) = sized number := by
    unfold size sized width
    split
    · rfl
    · unfold width; rw [ite_eq_left (by omega)]
  unfold page; rw [this]; rfl

theorem any_some {Item : Type} {found : Option Item} {test : Item → Bool} (yes : found.any test = true) :
    ∃ item, found = some item ∧ test item = true := by cases found <;> simp_all

/-- After these steps on this question, this one can be taken. -/
def leadsTo (steps : List (Step Mark)) (divisor number : Nat) (step : Step Mark) : Bool :=
  (follow steps ⟨shownIn (sized number) divisor number, []⟩).any fun last => decide (step.acts last ≠ [])

theorem leadsTo_meets {all steps : List (Step Mark)} {divisor number : Nat} {step : Step Mark} (known : divisor ∈ divisors) (small : number < 100)
    (has : ∀ step ∈ steps, step ∈ all) (leads : leadsTo steps divisor number step = true) : drawing.Meets all step := by
  obtain ⟨last, here, some_⟩ := any_some leads
  refine ⟨(), (⟨divisor, known⟩, number), last, follow_reaches has (Eq.trans ?_ here), of_decide_eq_true some_⟩
  change follow _ ⟨page _, []⟩ = _
  rw [sized_page small]

/-- One digit of the calculation. -/
def round (divisor left next : Nat) : List (Step Mark) :=
  [goesIn divisor left next, multiply divisor ((10 * left + next) / divisor), subtract divisor left next]

/-- The steps up to the digit where this much is left. -/
def upTo (divisor left : Nat) : List (Step Mark) := begin_ divisor :: if left = 0 then [] else round divisor 0 left

theorem round_known {divisor left next : Nat} (known : divisor ∈ divisors) (one : left < divisor) (two : next < 10) :
    ∀ step ∈ round divisor left next, step ∈ division := by
  have low : ∀ divisor ∈ divisors, 0 < divisor := by decide
  have count : (10 * left + next) / divisor < 10 := (Nat.div_lt_iff_lt_mul (low divisor known)).mpr (by omega)
  intro step member
  simp only [round, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact mem_division.mpr ⟨divisor, known, .inr (.inr ⟨left, one, next, two, .inl rfl⟩)⟩
  · exact mem_division.mpr ⟨divisor, known, .inr (.inl ⟨_, count, rfl⟩)⟩
  · exact mem_division.mpr ⟨divisor, known, .inr (.inr ⟨left, one, next, two, .inr rfl⟩)⟩

theorem upTo_known {divisor left : Nat} (known : divisor ∈ divisors) (one : left < divisor) : ∀ step ∈ upTo divisor left, step ∈ division := by
  have high : ∀ divisor ∈ divisors, 0 < divisor ∧ divisor ≤ 9 := by decide
  have := high divisor known
  intro step member
  rcases List.mem_cons.mp member with rfl | member
  · exact mem_division.mpr ⟨divisor, known, .inl rfl⟩
  · split at member
    · cases member
    · exact round_known known this.1 (by omega) step member

theorem division_meets {all : List (Step Mark)} (has : ∀ step ∈ division, step ∈ all) : ∀ step ∈ division, drawing.Meets all step := by
  have whole : ∀ divisor ∈ divisors, leadsTo [] divisor 0 (begin_ divisor) = true ∧
      (∀ left ∈ List.range divisor, ∀ next ∈ List.range 10, let steps := upTo divisor left; let number := 10 * left + next
        leadsTo steps divisor number (goesIn divisor left next) = true ∧
        leadsTo (steps ++ (round divisor left next).take 1) divisor number (multiply divisor (number / divisor)) = true ∧
        leadsTo (steps ++ (round divisor left next).take 2) divisor number (subtract divisor left next) = true) := by decide +kernel
  have part : ∀ {steps : List (Step Mark)} {count}, ∀ step ∈ steps.take count, step ∈ steps := fun step => List.mem_of_mem_take
  intro step member
  obtain ⟨divisor, known, which⟩ := mem_division.mp member
  obtain ⟨start, rounds⟩ := whole divisor known
  have small : ∀ left < divisor, ∀ next < 10, 10 * left + next < 100 := fun left one next two => by
    have : ∀ divisor ∈ divisors, divisor ≤ 9 := by decide
    have := this divisor known; omega
  have both : ∀ left < divisor, ∀ next < 10, _ := fun left one next two => rounds left (List.mem_range.mpr one) next (List.mem_range.mpr two)
  rcases which with rfl | ⟨count, less, rfl⟩ | ⟨left, less, next, less', rfl | rfl⟩
  · exact leadsTo_meets known (by decide) (by simp) start
  · have pos : 0 < divisor := by have : ∀ divisor ∈ divisors, 0 < divisor := by decide
                                 exact this divisor known
    have low : count * divisor / 10 < divisor := by
      refine Nat.div_lt_of_lt_mul ?_
      exact Nat.mul_lt_mul_of_pos_right less pos
    have number : 10 * (count * divisor / 10) + count * divisor % 10 = count * divisor := Nat.div_add_mod _ _
    obtain ⟨_, leads, _⟩ := both _ low _ (Nat.mod_lt (count * divisor) (by decide))
    rw [show (10 * (count * divisor / 10) + count * divisor % 10) / divisor = count by rw [number]; exact Nat.mul_div_cancel _ pos] at leads
    refine leadsTo_meets known (small _ low _ (Nat.mod_lt _ (by decide))) (fun step member => has step ?_) leads
    exact (List.mem_append.mp member).elim (upTo_known known low step) fun one => round_known known low (Nat.mod_lt _ (by decide)) step (part _ one)
  · obtain ⟨leads, _, _⟩ := both left less next less'
    exact leadsTo_meets known (small _ less _ less') (fun step member => has step (upTo_known known less step member)) leads
  · obtain ⟨_, _, leads⟩ := both left less next less'
    refine leadsTo_meets known (small _ less _ less') (fun step member => has step ?_) leads
    exact (List.mem_append.mp member).elim (upTo_known known less step) fun one => round_known known less less' step (part _ one)

theorem test_meets {all : List (Step Mark)} (has : ∀ step ∈ division, step ∈ all) : ∀ step ∈ test, drawing.Meets all step := by
  have whole : ∀ divisor ∈ divisors, ∀ left ∈ List.range divisor, left < 10 ∧ leadsTo (begin_ divisor :: round divisor 0 left) divisor left (readOff divisor left) = true := by decide +kernel
  intro step member
  obtain ⟨divisor, known, left, less, rfl⟩ := mem_test.mp member
  obtain ⟨small, leads⟩ := whole divisor known left (List.mem_range.mpr less)
  refine leadsTo_meets known (by omega) (fun step member => has step ?_) leads
  rcases List.mem_cons.mp member with rfl | member
  · exact mem_division.mpr ⟨divisor, known, .inl rfl⟩
  · exact round_known known (by omega) small step member

theorem trick_meets {all : List (Step Mark)} (has : ∀ step ∈ trick, step ∈ all) : ∀ step ∈ trick, drawing.Meets all step := by
  have whole : leadsTo [] 3 0 beginSum = true ∧ ∀ sum ∈ List.range 3, let steps := beginSum :: if sum = 0 then [] else [addDigit 0 sum]
      (∀ step ∈ steps, step ∈ trick) ∧ leadsTo [beginSum, addDigit 0 sum] 3 sum (readSum sum) = true ∧ addDigit 0 sum ∈ trick ∧
      ∀ next ∈ List.range 10, leadsTo steps 3 (10 * sum + next) (addDigit sum next) = true := by decide +kernel
  intro step member
  obtain ⟨start, sums⟩ := whole
  obtain rfl | ⟨sum, less, rfl | ⟨next, less', rfl⟩⟩ := mem_trick.mp member
  · exact leadsTo_meets (by decide) (by decide) (by simp) start
  · obtain ⟨_, leads, inside, _⟩ := sums sum (List.mem_range.mpr less)
    exact leadsTo_meets (by decide) (by omega) (by simpa using ⟨has _ (mem_trick.mpr (.inl rfl)), has _ inside⟩) leads
  · obtain ⟨inside, _, _, leads⟩ := sums sum (List.mem_range.mpr less)
    exact leadsTo_meets (by decide) (by omega) (fun step member => has step (inside step member)) (leads next (List.mem_range.mpr less'))

theorem alone_lists (part : List (Step Mark)) : Drawing.Lists (· = part) part :=
  fun _ => ⟨fun member => ⟨_, rfl, member⟩, fun ⟨_, same, member⟩ => same ▸ member⟩

/-- A mark that isn't shown at the start and that no step writes never appears, so a step that looks for it never comes up. -/
theorem never_meets {all : List (Step Mark)} {this first mark : Mark} {place far target : Site} {rest : List (Site × Option Mark)}
    (writes : ∀ step ∈ all, ∃ far first rest target mark, step = see ((far, some first) :: rest) target mark ∧ mark ≠ this)
    (other : this ≠ bar ∧ ∀ value, this ≠ digit value) (looks : (place, some this) ∈ (far, some first) :: rest) :
    ¬ drawing.Meets all (see ((far, some first) :: rest) target mark) := by
  rintro ⟨⟨⟩, problem, work, reaches, some_⟩
  have never := only_writes (kind := (· ≠ this)) writes reaches rfl (by
    intro entry inside
    change entry ∈ page problem at inside
    simp only [page, List.mem_cons, List.mem_map] at inside
    rcases inside with rfl | rfl | ⟨_, _, rfl⟩
    · exact Ne.symm other.1
    · exact Ne.symm (other.2 _)
    · exact Ne.symm (other.2 _))
  obtain ⟨act, offers⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨page, mind⟩ := work
  cases never.1
  obtain ⟨place, seen, _⟩ := see_acts.mp offers
  exact never.2 _ (Page.mem_of_at (seen _ looks)) rfl

/-! The DAGs, with and without the digit-sum test. -/

open Mastery Course

inductive Skill where
  | tables
  | division
  | trick
  | test
deriving DecidableEq

/-- What each skill contributes. It is the same in both DAGs. -/
def part : Skill → List (Step Mark)
  | .tables => tables
  | .division => bringDown
  | .trick => trick
  | .test => test

/-- Times tables come before long division, and long division before testing divisibility. The digit-sum test, if it is taught,
also comes before testing divisibility. -/
def before (withTrick : Bool) : Skill → Skill → Bool
  | .tables, .division | .tables, .test | .division, .test => true
  | .trick, .test => withTrick
  | _, _ => false

def course (withTrick : Bool) : Course model Skill where
  dag := {
    vertices := if withTrick then [.tables, .division, .trick, .test] else [.tables, .division, .test]
    nodup := by cases withTrick <;> decide
    before := fun first second => before withTrick first second = true
    ends := by cases withTrick <;> intro first second <;> cases first <;> cases second <;> simp [before]
    irrefl := by cases withTrick <;> intro skill <;> cases skill <;> simp [before]
    trans := by cases withTrick <;> intro first middle second <;> cases first <;> cases middle <;> cases second <;> simp [before] }
  part := part
  anchor _ := .test
  taught _ := by cases withTrick <;> simp
  writing := onPaper

section Lists

open Classical in
/-- The steps of these skills. -/
noncomputable def stepsOf (skills : Skill → Prop) : List (Step Mark) :=
  (if skills .tables then tables else []) ++ (if skills .division then bringDown else []) ++ (if skills .test then test else []) ++
    if skills .trick then trick else []

theorem mem_stepsOf {skills : Skill → Prop} {step : Step Mark} : step ∈ stepsOf skills ↔
    (skills .tables ∧ step ∈ tables) ∨ (skills .division ∧ step ∈ bringDown) ∨ (skills .test ∧ step ∈ test) ∨ (skills .trick ∧ step ∈ trick) := by
  simp only [stepsOf, List.mem_append]
  by_cases zero : skills .tables <;> by_cases one : skills .division <;> by_cases two : skills .test <;> by_cases three : skills .trick <;>
    simp [zero, one, two, three, or_assoc]

theorem lists {withTrick : Bool} {skills : Skill → Prop} : Drawing.Lists ((course withTrick).parts skills) (stepsOf skills) := by
  intro step
  rw [mem_stepsOf]
  constructor
  · rintro (⟨taken, member⟩ | ⟨taken, member⟩ | ⟨taken, member⟩ | ⟨taken, member⟩)
    · exact ⟨_, ⟨.tables, taken, rfl⟩, member⟩
    · exact ⟨_, ⟨.division, taken, rfl⟩, member⟩
    · exact ⟨_, ⟨.test, taken, rfl⟩, member⟩
    · exact ⟨_, ⟨.trick, taken, rfl⟩, member⟩
  · rintro ⟨_, ⟨_ | _ | _ | _, taken, rfl⟩, member⟩
    · exact .inl ⟨taken, member⟩
    · exact .inr (.inl ⟨taken, member⟩)
    · exact .inr (.inr (.inr ⟨taken, member⟩))
    · exact .inr (.inr (.inl ⟨taken, member⟩))

theorem stepsOf_any {skills : Skill → Prop} : ∀ step ∈ stepsOf skills, Any step := fun step member => by
  rcases mem_stepsOf.mp member with ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨_, inside⟩
  · exact .inl ((division_split _).mpr (.inl inside))
  · exact .inl ((division_split _).mpr (.inr inside))
  · exact .inr (.inl inside)
  · exact .inr (.inr inside)

theorem beginSum_new : beginSum ∉ division ∧ beginSum ∉ test := by decide +kernel

theorem has_division {skills : Skill → Prop} (zero : skills .tables) (one : skills .division) : ∀ step ∈ division, step ∈ stepsOf skills :=
  fun step member => ((division_split step).mp member).elim (fun inside => mem_stepsOf.mpr (.inl ⟨zero, inside⟩))
    fun inside => mem_stepsOf.mpr (.inr (.inl ⟨one, inside⟩))

/-- Which steps are automatic, when long division and the digit-sum test are. -/
theorem which {skills : Skill → Prop} {automatic : List (Step Mark) → Prop} {known : Bool} (zero : automatic tables) (one : automatic bringDown)
    (two : skills .trick → automatic trick) (rest : automatic test ↔ known = true)
    (only : ∀ this, automatic this → this = tables ∨ this = bringDown ∨ this = trick ∨ this = test) :
    Known (stepsOf skills) known (Drawing.among automatic) := by
  intro step member
  constructor
  · intro reads
    have : (∃ this, automatic this ∧ step ∈ this) ↔ known = true := by
      refine Iff.trans ⟨?_, fun holds => ⟨_, holds, reads⟩⟩ rest
      rintro ⟨this, holds, inside⟩
      rcases only this holds with rfl | rfl | rfl | rfl
      · exact absurd ((division_split _).mpr (.inl inside)) (apart_test _ reads).1
      · exact absurd ((division_split _).mpr (.inr inside)) (apart_test _ reads).1
      · exact absurd inside (apart_test _ reads).2
      · exact holds
    cases known <;> simp_all [Drawing.among]
  · intro other
    simp only [Drawing.among, decide_eq_true_eq]
    rcases mem_stepsOf.mp member with ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨taken, inside⟩
    · exact ⟨_, zero, inside⟩
    · exact ⟨_, one, inside⟩
    · exact absurd inside other
    · exact ⟨_, two taken, inside⟩

end Lists

/-- The attention that a problem takes when the digit-sum test is known, or isn't, and when the rest is automatic, or reading
off the remainder is still new. -/
def cost (withTrick known : Bool) (problem : Problem) : Nat :=
  if withTrick ∧ problem.1.val = 3 then 2 * size problem + 3 + (if known then 0 else 1) else 3 * size problem + 2 + if known then 0 else 2

section Works

variable {withTrick trickThere : Bool} {skills : Skill → Prop} (zero : skills .tables) (one : skills .division) (two : skills .test)
  (three : skills .trick ↔ trickThere = true)
include zero one two three

omit zero one two in
theorem closed {problem : Problem} (not : ¬ (trickThere = true ∧ problem.1.val = 3)) : beginSum ∈ stepsOf skills → problem.1.val ≠ 3 := by
  intro member same
  rcases mem_stepsOf.mp member with ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨taken, _⟩
  · exact beginSum_new.1 ((division_split _).mpr (.inl inside))
  · exact beginSum_new.1 ((division_split _).mpr (.inr inside))
  · exact beginSum_new.2 inside
  · exact not ⟨three.mp taken, same⟩

theorem every (taken : trickThere = true) : ∀ step, Any step → step ∈ stepsOf skills := by
  rintro step (member | member | member)
  · exact has_division zero one step member
  · exact mem_stepsOf.mpr (.inr (.inr (.inl ⟨two, member⟩)))
  · exact mem_stepsOf.mpr (.inr (.inr (.inr ⟨three.mpr taken, member⟩)))

/-- With long division and reading off the remainder, every problem gets a right answer. -/
theorem solves : (course withTrick).Solves skills () := fun problem => by
  refine (right_iff (writing := onPaper) lists).mpr fun last reaches over => ?_
  by_cases mixed : trickThere = true ∧ problem.1.val = 3
  · exact both_right stepsOf_any (every zero one two three mixed.1) mixed.2 reaches over
  · exact division_right stepsOf_any ⟨has_division zero one, fun step member => mem_stepsOf.mpr (.inr (.inr (.inl ⟨two, member⟩)))⟩
      (closed three mixed) reaches over

/-- And this is the attention that it takes. -/
theorem works {automatic : List (Step Mark) → Prop} {known : Bool} (which : Known (stepsOf skills) known (Drawing.among automatic))
    (problem : Problem) (most : Rat) : model.attention onPaper automatic ((course withTrick).parts skills) () problem most ↔
      (cost trickThere known problem : Rat) ≤ most := by
  refine (attention_iff (writing := onPaper) lists most).trans ?_
  by_cases mixed : trickThere = true ∧ problem.1.val = 3
  · refine (both_takes stepsOf_any (every zero one two three mixed.1) mixed.2 which most).trans ?_
    simp only [cost, mixed, and_self, ite_true]
  · refine (division_takes stepsOf_any ⟨has_division zero one, fun step member => mem_stepsOf.mpr (.inr (.inr (.inl ⟨two, member⟩)))⟩
      (closed three mixed) which most).trans ?_
    simp only [cost, mixed, ite_false]

end Works

theorem all_skills (withTrick : Bool) : (course withTrick).all .tables ∧ (course withTrick).all .division ∧ (course withTrick).all .test ∧
    ((course withTrick).all .trick ↔ withTrick = true) := by
  cases withTrick <;> simp [Course.all, course]

theorem program_skills (withTrick : Bool) : (course withTrick).program .test .tables ∧ (course withTrick).program .test .division ∧
    (course withTrick).program .test .test ∧ ((course withTrick).program .test .trick ↔ withTrick = true) := by
  cases withTrick <;> simp [Course.program, course, before]

/-- What long division makes automatic, the times tables included: with both, all of it comes up. -/
theorem after_division (withTrick : Bool) {learned : Skill → Prop} (has : learned .division) :
    (course withTrick).automatic learned tables ∧ (course withTrick).automatic learned bringDown := by
  have both : (course withTrick).program .division .tables ∧ (course withTrick).program .division .division := by simp [Course.program, course, before]
  have meets := division_meets (has_division both.1 both.2)
  exact ⟨⟨.division, has, ⟨.tables, both.1, rfl⟩, (comesUp_iff (writing := onPaper) lists).mpr fun step member =>
      meets step ((division_split _).mpr (.inl member))⟩,
    ⟨.division, has, ⟨.division, both.2, rfl⟩, (comesUp_iff (writing := onPaper) lists).mpr fun step member =>
      meets step ((division_split _).mpr (.inr member))⟩⟩

theorem after_trick {learned : Skill → Prop} (has : learned .trick) : (course true).automatic learned trick := by
  have only : (course true).program .trick .trick := .inl rfl
  exact ⟨.trick, has, ⟨.trick, only, rfl⟩, (comesUp_iff (writing := onPaper) lists).mpr fun step member =>
    trick_meets (fun step member => mem_stepsOf.mpr (.inr (.inr (.inr ⟨only, member⟩)))) step member⟩

/-- Before testing divisibility is learned, everything before it is automatic, and reading off the remainder isn't. -/
theorem test_new (withTrick : Bool) {learned : Skill → Prop} (within : ∀ skill, learned skill → before withTrick skill .test = true) :
    ¬ (course withTrick).automatic learned test := by
  rintro ⟨skill, taken, ⟨other, inside, same⟩, _⟩
  have apart : ∀ skill, skill ≠ .test → part skill ≠ test := by
    intro skill different; cases skill <;> first | exact absurd rfl different | decide +kernel
  have : other = .test := Classical.byContradiction fun different => apart other different same
  subst this
  have := within skill taken
  rcases inside with rfl | inside
  · cases withTrick <;> cases this
  · have inside : before withTrick .test skill = true := inside
    cases withTrick <;> cases skill <;> cases inside

/-- What a learner of testing divisibility already does automatically. -/
theorem ready (withTrick : Bool) {learned : Skill → Prop} (within : ∀ skill, learned skill → before withTrick skill .test = true)
    (one : learned .division) {skills : Skill → Prop} (two : skills .trick → learned .trick ∧ withTrick = true) :
    Known (stepsOf skills) false (Drawing.among ((course withTrick).automatic learned)) := by
  obtain ⟨products, rest⟩ := after_division withTrick one
  refine which products rest (fun taken => ?_) (iff_of_false (test_new withTrick within) (by simp)) ?_
  · obtain ⟨known, rfl⟩ := two taken; exact after_trick known
  · rintro _ ⟨_, _, ⟨skill, _, rfl⟩, _⟩
    cases skill
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

/-- While testing divisibility is being learned with everything before it, a problem takes this much. -/
theorem learning_test (withTrick : Bool) (problem : Problem) (most : Rat) :
    (course withTrick).Learning .test () problem most ↔ (cost withTrick false problem : Rat) ≤ most := by
  obtain ⟨zero, one, two, three⟩ := program_skills withTrick
  refine works zero one two three (ready withTrick (fun _ => id) (by cases withTrick <;> rfl) fun taken => ?_) problem most
  obtain rfl := three.mp taken
  exact ⟨rfl, rfl⟩

/-- Once everything is mastered, a problem takes three marks for each digit and two more, or two for each digit and three more
if the divisor is 3 and the digit-sum test is taught. -/
theorem mastered (withTrick : Bool) (problem : Problem) (most : Rat) :
    (course withTrick).WhenMastered () problem most ↔ (cost withTrick true problem : Rat) ≤ most := by
  obtain ⟨zero, one, two, three⟩ := all_skills withTrick
  refine works zero one two three (which ⟨_, zero, rfl⟩ ⟨_, one, rfl⟩ (fun taken => ⟨_, taken, rfl⟩) (iff_of_true ⟨_, two, rfl⟩ rfl) ?_) problem most
  rintro _ ⟨skill, _, rfl⟩
  cases skill
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

theorem valid (withTrick : Bool) : (course withTrick).Valid := by
  obtain ⟨zero, one, two, three⟩ := program_skills withTrick
  obtain ⟨zero', one', two', three'⟩ := all_skills withTrick
  rintro ⟨⟩
  exact ⟨solves zero one two three, solves zero' one' two' three',
    fun problem => ⟨⟨_, (learning_test withTrick problem _).mpr Rat.le_refl⟩, ⟨_, (mastered withTrick problem _).mpr Rat.le_refl⟩⟩⟩

/-! Each edge helps. Long division never gets past its first step without times tables, and there is no remainder to read off
without long division. -/

theorem writes_of {all : List (Step Mark)} {this : Mark} (any : ∀ step ∈ all, Any step)
    (not : ∀ step ∈ all, step.does ≠ .write (0, 3) (.mark this) ∧ step.does ≠ .write (1, 1) (.mark this)) (kind : ∀ divisor count divides, this ≠ times divisor count ∧ this ≠ verdict divides) :
    ∀ step ∈ all, ∃ far first rest target mark, step = see ((far, some first) :: rest) target mark ∧ mark ≠ this := by
  intro step member
  have never := not step member
  rcases any step member with belongs | belongs | belongs
  · obtain ⟨divisor, _, rfl | ⟨count, _, rfl⟩ | ⟨left, _, next, _, rfl | rfl⟩⟩ := mem_division.mp belongs <;>
      refine ⟨_, _, _, _, _, rfl, ?_⟩
    · rintro rfl; exact never.2 rfl
    · rintro rfl; exact never.1 rfl
    · exact ((kind _ _ true).1 ·.symm)
    · rintro rfl; exact never.2 rfl
  · obtain ⟨divisor, _, left, _, rfl⟩ := mem_test.mp belongs
    exact ⟨_, _, _, _, _, rfl, ((kind 0 0 _).2 ·.symm)⟩
  · obtain rfl | ⟨sum, _, rfl | ⟨next, _, rfl⟩⟩ := mem_trick.mp belongs <;> refine ⟨_, _, _, _, _, rfl, ?_⟩
    · rintro rfl; exact never.2 rfl
    · exact ((kind 0 0 _).2 ·.symm)
    · rintro rfl; exact never.2 rfl

theorem tables_help (withTrick : Bool) : (course withTrick).Helps .tables .division := by
  have both : (course withTrick).program .division .tables ∧ (course withTrick).program .division .division := by simp [Course.program, course, before]
  refine ⟨rfl, .inl ⟨(comesUp_iff (writing := onPaper) lists).mpr fun step member =>
    division_meets (has_division both.1 both.2) step ((division_split _).mpr (.inr member)), fun up => ?_⟩⟩
  have only : ∀ step ∈ stepsOf ((course withTrick).without .tables .division).2, step ∈ bringDown := by
    intro step member
    rcases mem_stepsOf.mp member with ⟨⟨_, no⟩, _⟩ | ⟨_, inside⟩ | ⟨⟨yes, _⟩, _⟩ | ⟨⟨yes, _⟩, _⟩
    · exact absurd rfl no
    · exact inside
    all_goals cases withTrick <;> simp [Course.program, course, before] at yes
  have never : ∀ step ∈ bringDown, step.does ≠ .write (0, 3) (.mark (product 0)) ∧ step.does ≠ .write (1, 1) (.mark (product 0)) := by decide +kernel
  exact never_meets (this := product 0) (place := (0, 3)) (writes_of (fun step member => .inl ((division_split _).mpr (.inr (only step member))))
      (fun step member => never step (only step member)) (by simp)) (by simp) (by simp)
    ((comesUp_iff (writing := onPaper) lists).mp up (subtract 2 0 0) (by change _ ∈ bringDown; decide +kernel))

theorem division_help (withTrick : Bool) : (course withTrick).Helps .division .test := by
  obtain ⟨zero, one, two, _⟩ := program_skills withTrick
  refine ⟨by cases withTrick <;> rfl, .inl ⟨(comesUp_iff (writing := onPaper) lists).mpr (test_meets (has_division zero one)), fun up => ?_⟩⟩
  have never : (∀ step ∈ tables, step.does ≠ .write (0, 3) (.mark (rem 2 0)) ∧ step.does ≠ .write (1, 1) (.mark (rem 2 0))) ∧
      (∀ step ∈ test, step.does ≠ .write (0, 3) (.mark (rem 2 0)) ∧ step.does ≠ .write (1, 1) (.mark (rem 2 0))) ∧
      ∀ step ∈ trick, step.does ≠ .write (0, 3) (.mark (rem 2 0)) ∧ step.does ≠ .write (1, 1) (.mark (rem 2 0)) := by decide +kernel
  refine never_meets (this := rem 2 0) (place := (0, 1)) (writes_of stepsOf_any (fun step member => ?_) (by simp)) (by simp) (by simp)
    ((comesUp_iff (writing := onPaper) lists).mp up (readOff 2 0) (by change _ ∈ test; decide +kernel))
  rcases mem_stepsOf.mp member with ⟨_, inside⟩ | ⟨⟨_, no⟩, _⟩ | ⟨_, inside⟩ | ⟨_, inside⟩
  · exact never.1 _ inside
  · exact absurd rfl no
  · exact never.2.1 _ inside
  · exact never.2.2 _ inside

def seven : Problem := (⟨7, by decide⟩, 1)

theorem shown_page : page seven = [((-2, 0), bar), ((-3, 0), digit 7), ((-1, 0), digit 1)] := by
  have one : width 1 = 1 := by simp [width]
  simp only [page, seven, size, one]; decide +kernel

def three : Problem := (⟨3, by decide⟩, 1)

/-- With the digit-sum test, testing divisibility takes no more attention to learn on any problem, and less when the divisor is
3. The test can be put before it without changing any other skill. -/
theorem trick_helps : (course true).Helps .trick .test := by
  obtain ⟨zero, one, two, yes⟩ := program_skills true
  have none_ : ((course true).without .trick .test).2 .trick ↔ false = true := by simp [without]
  have old : ∀ problem most, (course true).Takes ((course true).without .trick .test).1 ((course true).without .trick .test).2 () problem most ↔
      (cost false false problem : Rat) ≤ most :=
    works (trickThere := false) ⟨zero, by simp⟩ ⟨one, by simp⟩ ⟨two, by simp⟩ none_
      (ready true (fun _ taken => taken.1) ⟨rfl, by simp⟩ fun taken => absurd rfl taken.2)
  have pos : ∀ problem : Problem, 1 ≤ size problem := fun problem => width_pos _
  refine ⟨rfl, .inr ⟨(), ⟨solves zero one two yes, solves (trickThere := false) ⟨zero, by simp⟩ ⟨one, by simp⟩ ⟨two, by simp⟩ none_,
    fun problem most enough => (learning_test true problem most).mpr ?_, three, _, (learning_test true three _).mpr Rat.le_refl, fun less => ?_⟩, ?_⟩⟩
  · refine Rat.le_trans ?_ ((old problem most).mp enough)
    have := pos problem
    exact_mod_cast (by simp only [cost]; split <;> simp <;> omega : cost true false problem ≤ cost false false problem)
  · have := (old three _).mp less
    have : cost false false three ≤ cost true false three := by exact_mod_cast this
    have := pos three
    simp [cost, three] at *; omega
  · rintro ⟨solves, _⟩
    have stops : let last := Ink.run (tables ++ bringDown ++ trick) 5 ⟨page seven, []⟩; options (tables ++ bringDown ++ trick) last = [] ∧ last.page.at (0, 2) = none := by
      rw [shown_page]; decide +kernel
    have steps : Drawing.Lists ((course true).parts ((course true).dag.before · .test)) (tables ++ bringDown ++ trick) := by
      have same : stepsOf ((course true).dag.before · .test) = tables ++ bringDown ++ trick := by simp [stepsOf, course, before]
      exact same ▸ lists
    exact no_answer stops.2 ((right_iff (writing := onPaper) steps).mp (solves seven) _ (run_reaches _ _ _) stops.1)

theorem justified (withTrick : Bool) : (course withTrick).Justified := by
  rintro first second ⟨here, between⟩
  have here : before withTrick first second = true := here
  cases first <;> cases second <;> first | cases here | skip
  · exact tables_help _
  · exact absurd ⟨.division, rfl, by cases withTrick <;> rfl⟩ between
  · exact division_help _
  · exact trick_helps

/-! There is more to learn with the digit-sum test, and problems about 3 take less, however long the number is. -/

theorem sizes : (tables.map (·.size)).sum = 160 ∧ (bringDown.map (·.size)).sum = 3104 ∧ (test.map (·.size)).sum = 132 ∧
    (trick.map (·.size)).sum = 102 := by decide +kernel

theorem totals : (course false).total = 3396 ∧ (course true).total = 3498 ∧ (course false).hardest = 3104 ∧ (course true).hardest = 3104 := by
  obtain ⟨zero, one, two, three⟩ := sizes
  simp [Course.total, Course.hardest, course, part, model, paper, zero, one, two, three]

theorem trick_tradeoff : TradesOff (course true) (course false) := by
  refine ⟨valid _, valid _, fun better => ?_, fun better => ?_⟩
  · have := better.total
    rw [totals.1, totals.2.1] at this; omega
  · let ten : Problem := (⟨3, by decide⟩, 10)
    have long : size ten = 2 := by simp [ten, size, width]
    have := (mastered false ten _).mp (better.mastered () ten _ ((mastered true ten _).mpr Rat.le_refl))
    have : cost false true ten ≤ cost true true ten := by exact_mod_cast this
    simp [cost, long] at this; simp [ten] at this

#print axioms valid
#print axioms justified
#print axioms trick_tradeoff
end Ink.Divisibility
