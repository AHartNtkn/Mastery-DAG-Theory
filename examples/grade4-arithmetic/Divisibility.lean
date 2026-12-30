import Decimal
import Learner
import Sheets
import Filling

/-! Telling whether 2, 3, … or 9 divides a number, for numbers of any length.

Long division works for every divisor. Reading off whether something is left over is a skill of its own. The digit-sum test for 3
can be added without changing either of them. A question such as “3 into 471” is written with a bar between the two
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
  | sumSoFar (sum : Nat)
deriving DecidableEq

open Mark

def divisors : List Nat := [2, 3, 4, 5, 6, 7, 8, 9]

def begin_ (divisor : Nat) : Step Mark := see [((0, 0), bar), ((-1, 0), digit divisor)] (1, 1) (rem divisor 0)
def goesIn (divisor left next : Nat) : Step Mark :=
  see [((0, 1), rem divisor left), ((0, 0), digit next)] (0, 2) (times divisor ((10 * left + next) / divisor))
def multiply (divisor count : Nat) : Step Mark := see [((0, 0), times divisor count)] (0, 1) (product (count * divisor))
def subtract (divisor left next : Nat) : Step Mark :=
  see [((0, 1), rem divisor left), ((0, 0), digit next), ((0, 3), product ((10 * left + next) / divisor * divisor))] (1, 1)
    (rem divisor ((10 * left + next) % divisor))

/-- For each digit: how many times the divisor goes in, the product, and what is left. -/
def division : List (Step Mark) := divisors.flatMap fun divisor =>
  begin_ divisor :: (List.range 10).map (multiply divisor) ++ (List.range divisor).flatMap fun left => (List.range 10).flatMap fun next =>
    [goesIn divisor left next, subtract divisor left next]

def readOff (divisor left : Nat) : Step Mark := see [((0, 0), rem divisor left), ((0, -1), none)] (0, 1) (verdict (left = 0))

/-- After the last digit, see whether anything is left. -/
def test : List (Step Mark) := divisors.flatMap fun divisor => (List.range divisor).map (readOff divisor)

def beginSum : Step Mark := see [((0, 0), bar), ((-1, 0), digit 3)] (1, 1) (sumSoFar 0)
def addDigit (sum next : Nat) : Step Mark := see [((0, 1), sumSoFar sum), ((0, 0), digit next)] (1, 1) (sumSoFar ((sum + next) % 3))
def readSum (sum : Nat) : Step Mark := see [((0, 0), sumSoFar sum), ((0, -1), none)] (0, 1) (verdict (sum = 0))

/-- To see whether 3 divides a number, add up its digits, leaving out threes. -/
def trick : List (Step Mark) := beginSum :: (List.range 3).flatMap fun sum => readSum sum :: (List.range 10).map (addDigit sum)

/-- Does this divisor go into this number? The number is written with this many digits, so there can be zeros in front. -/
structure Problem where
  divisor : {divisor : Nat // divisor ∈ divisors}
  number : Nat
  places : Nat
  fits : width number ≤ places
deriving DecidableEq

def size (problem : Problem) : Nat := problem.places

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
    if inside ∧ x ≤ 0 then some (if bySum then sumSoFar (front problem.2 x % 3) else rem divisor (front problem.2 x % divisor)) else none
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

theorem of_total {sum : Nat} (here : finished bySum problem (x, y) = some (sumSoFar sum)) : bySum = true ∧ y = 1 ∧
    -(size problem : Int) ≤ x ∧ x ≤ 0 ∧ sum = front problem.2 x % 3 := by
  unfold finished at here; grind (splits := 16)

theorem of_times {divisor count : Nat} (here : finished bySum problem (x, y) = some (times divisor count)) : bySum = false ∧ y = 2 ∧
    -(size problem : Int) ≤ x ∧ x < 0 ∧ divisor = problem.1.val ∧ count = dividend problem.1.val problem.2 x / problem.1.val := by
  unfold finished at here; grind (splits := 16)

theorem of_product {value : Nat} (here : finished bySum problem (x, y) = some (product value)) : bySum = false ∧ y = 3 ∧
    -(size problem : Int) ≤ x ∧ x < 0 ∧ value = dividend problem.1.val problem.2 x / problem.1.val * problem.1.val := by
  unfold finished at here; grind (splits := 16)

theorem at_state (low : -(size problem : Int) ≤ x) (high : x ≤ 0) : finished bySum problem (x, 1) =
    some (if bySum then sumSoFar (front problem.2 x % 3) else rem problem.1.val (front problem.2 x % problem.1.val)) := by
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
  rw [front, show (-(-(size problem : Int))).toNat = size problem by simp]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) problem.fits))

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
  · obtain ⟨_, _, rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩⟩ := mem_division.mp member <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩
  · obtain ⟨_, _, _, _, rfl⟩ := mem_test.mp member; first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩
  · obtain rfl | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ := mem_trick.mp member <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩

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
    have begins : finished bySum problem (first problem) = some (if bySum then sumSoFar 0 else rem problem.1.val 0) := by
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
        obtain rfl : y = 2 := by omega
        simp only [shift, Int.add_zero, Int.reduceAdd] at *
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
      obtain rfl : y = 1 := by omega
      simp only [shift, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at *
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
        obtain rfl : y = 1 := by omega
        simp only [shift, Int.add_zero, Int.reduceAdd, Int.reduceNeg] at *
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
      · exact ⟨_, _, _, (x, 2), (one rfl).1 _ (mem_division.mpr ⟨_, known, .inr (.inl ⟨_, few x, rfl⟩)⟩),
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
          exact ⟨_, _, _, (0, 1), (one rfl).2 _ (mem_test.mpr ⟨_, known, _, small 0, rfl⟩), by simpa [shift] using ⟨state, edge⟩, by simpa [shift] using empty⟩
        | true =>
          exact ⟨_, _, _, (0, 1), (two rfl).2 _ (mem_trick.mpr (.inr ⟨_, Nat.mod_lt _ (by decide), .inl rfl⟩)),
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

/-! How the task is asked. -/

/-- The verdict has to be in row 2 behind the number, with nothing after it. -/
def subject : Subject Mark Problem where
  page := page
  right problem last := last.at (0, 2) = some (verdict (problem.2 % problem.1.val = 0)) ∧ last.at (1, 2) = none ∧ ∀ divides, last.at (-1, 2) ≠ some (verdict divides)

/-- Does the divisor go into the number without anything left over? -/
def dividing (_ : Unit) : Contracts.Task ({divisor : Nat // divisor ∈ divisors} × Nat) Bool :=
  ⟨⟨(⟨2, by decide⟩, 0)⟩, fun numbers answer => answer = decide (numbers.2 % numbers.1.val = 0), fun _ => ⟨_, rfl⟩⟩

def tasks : Unit → Problem → Prop := fun _ _ => True

inductive Kind where
  | divisor
  | number
  | verdict

def Value : Kind → Type
  | .divisor => {divisor : Nat // divisor ∈ divisors}
  | .number => Nat
  | .verdict => Bool

/-- The question gives a divisor and a number. The answer is yes or no. -/
def content : Content (fun _ : Unit => {divisor : Nat // divisor ∈ divisors} × Nat) (fun _ => Bool) where
  Kind := Kind
  Value := Value
  question _ numbers := [⟨.divisor, numbers.1⟩, ⟨.number, numbers.2⟩]
  answer _ divides := [⟨.verdict, divides⟩]

/-- A divisor is one digit. The number has as many digits as there is room for. -/
def style : ∀ kind, Notation Mark (Value kind)
  | .divisor => .plain (fun divisor => [digit divisor.val]) fun _ _ same => Subtype.ext (by simpa using same)
  | .number => padded digit fun same => by injection same
  | .verdict => .plain (fun divides => [verdict divides]) fun _ _ same => Mark.verdict.inj (List.cons.inj same).1

/-- The number ends at the edge. In front of it are a bar and the divisor, and the answer goes in row 2 behind it. -/
def sheet : Sheet Mark where
  sign := some ({ first := (-1, 0), grow := (-1, 0) }, bar)
  value index := if index = 0 then { first := (-2, 0), grow := (-1, 0), step := (-1, 0) } else { first := (-1, 0), step := (-1, 0) }
  answer index := { first := (index, 2), step := (1, 0) }

theorem divisorAt (room place : Nat) : (sheet.value 0).at room place = (-(room : Int) - 2 - place, 0) := by
  simp only [sheet, ite_true, Track.at, Place.site]; ext <;> simp; omega
theorem numberAt (room place : Nat) : (sheet.value 1).at room place = (-1 - (place : Int), 0) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; omega

theorem drawn (problem : Problem) (site : Site) : (page problem).at site =
    (sheet.page problem.places [[digit problem.1.val], (List.range problem.places).map fun place => digit (digitOf problem.2 place)]).at site := by
  obtain ⟨x, y⟩ := site
  have sign : Page.at (sheet.printed problem.places) (x, y) = if x = -(problem.places : Int) - 1 ∧ y = 0 then some bar else none := by
    have there : sheet.printed problem.places = [((-(problem.places : Int) - 1, 0), bar)] := by
      simp only [Sheet.printed, sheet, Place.site, Option.map_some, Option.toList]; congr 3; simp; omega
    simp only [there, Page.at_cons, Page.at_nil, Prod.mk.injEq, eq_comm (b := x), eq_comm (b := y)]
  simp only [Sheet.page, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Page.at_append,
    Sheet.at_draw (sheet := sheet) (index := 0) (right := -(problem.places : Int) - 2) (row := 0) (divisorAt _) rfl,
    Sheet.at_draw (sheet := sheet) (index := 0 + 1) (right := -1) (row := 0) (numberAt _) rfl]
  rw [page_at false]
  rw [sign]
  by_cases row : y = 0
  · subst row
    simp only [finished, size, true_and, and_true, ite_true]
    by_cases one : x = -(problem.places : Int) - 1
    · simp [one]
    by_cases two : x = -(problem.places : Int) - 2
    · simp [two, one, Ne.symm one]
    by_cases three : -(problem.places : Int) ≤ x ∧ x < 0
    · have less : (-1 - x).toNat < problem.places := by omega
      simp [one, two, three, Ne.symm one, less, show ¬ x ≤ -(problem.places : Int) - 2 by omega, show x ≤ -1 by omega, show (-1 - x).toNat = (-x).toNat - 1 by omega, show (-x).toNat - 1 < problem.places by omega]
    · have none_ : ((List.range problem.places).map fun place => digit (digitOf problem.2 place))[(-1 - x).toNat]? = none ∨ ¬ x ≤ -1 := by
        by_cases left : x ≤ -1
        · exact .inl (List.getElem?_eq_none (by simp; omega))
        · exact .inr left
      rcases none_ with none_ | none_ <;> simp [one, two, three, Ne.symm one, none_] <;> grind
  · simp [row, Ne.symm row]

theorem fits_iff {numbers : {divisor : Nat // divisor ∈ divisors} × Nat} {room : Nat} :
    Fits (Kind := content.Kind) style room (content.question () numbers) ↔ width numbers.2 ≤ room := by
  have some_ := width_pos numbers.2
  have one : (style .divisor).least numbers.1 = 1 := rfl
  have two : (style .number).least numbers.2 = width numbers.2 := padded_least digit (fun same => by injection same) _
  refine ⟨fun fits => two ▸ fits _ (.tail _ (.head _)), fun fits value member => ?_⟩
  cases member with
  | head => exact Nat.le_trans (Nat.le_of_eq one) (by omega)
  | tail _ member => cases member with
    | head => exact Nat.le_trans (Nat.le_of_eq two) fits
    | tail _ member => cases member

theorem written {numbers : {divisor : Nat // divisor ∈ divisors} × Nat} {room : Nat} (enough : width numbers.2 ≤ room) :
    write (Kind := content.Kind) style room (content.question () numbers) = [[digit numbers.1.val], (List.range room).map fun place => digit (digitOf numbers.2 place)] := by
  have one : (style .divisor).writes room numbers.1 = [digit numbers.1.val] := rfl
  have two : (style .number).writes room numbers.2 = (List.range room).map fun place => digit (digitOf numbers.2 place) := padded_writes digit (fun same => by injection same) enough
  exact congr (congrArg List.cons one) (congrArg (· :: []) two)

def asks : Asks dividing content subject tasks where
  style := style
  sheet _ := sheet
  ask _ numbers room fits := ⟨numbers.1, numbers.2, room, fits_iff.mp fits⟩
  every _ problem := ⟨fun _ => ⟨(problem.1, problem.2), problem.places, fits_iff.mpr problem.fits, rfl⟩, fun _ => trivial⟩
  drawn := fun () numbers room fits site => (drawn ⟨numbers.1, numbers.2, room, fits_iff.mp fits⟩ site).trans
    (congrArg (fun words => (sheet.page room words).at site) (written (fits_iff.mp fits)).symm)
  apart := fun () numbers room fits => (congrArg (sheet.Apart room) (written (fits_iff.mp fits))).mpr (by
    intro one other first second ⟨x, y⟩ here there less
    match one, other with
    | 0, 1 =>
      cases there
      rw [Sheet.at_draw (sheet := sheet) (index := 0) (divisorAt room) rfl, Sheet.at_draw (sheet := sheet) (index := 1) (numberAt room) rfl]
      by_cases inside : x ≤ -(room : Int) - 2
      · right; split
        · exact List.getElem?_eq_none (by simp; omega)
        · rfl
      · left; rw [ite_eq_right (by omega)]
    | _ + 1, 1 => omega
    | _, 0 => omega
    | _, _ + 2 => cases there)
  right _ numbers room fits last fine := by
    simp only [subject, decide_eq_true_eq] at fine
    have along : ∀ place : Nat, (sheet.answer 0).at room place = ((place : Int), 2) := fun place => by simp only [sheet, Track.at, Place.site]; ext <;> simp
    refine ⟨_, rfl, Sheet.shows_one (Kind := content.Kind) style (places := 1) (Nat.le_refl _)
      ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place _ => ?_, by decide, fun _ mark here => ⟨nofun, fun divides there => ?_⟩⟩
      (by simpa [sheet, Track.at, Place.site] using fine.2.1)⟩
    · rw [along]
      match place with
      | 0 => exact fine.1
      | 1 => exact fine.2.1
      | _ + 2 => exact absurd few (by simp [style, Notation.plain, Notation.writes, fill])
    · refine (congrArg (fun words => (sheet.page room words).at _) (written (fits_iff.mp fits))).trans ?_
      rw [along]
      exact (drawn ⟨numbers.1, numbers.2, room, fits_iff.mp fits⟩ _).symm.trans (by rw [page_at false]; simp [finished])
    · rw [show (sheet.answer 0).front room = (-1, 2) by simp [sheet, Track.front, Place.site]] at here
      cases List.mem_singleton.mp there
      exact fine.2.2 _ here

theorem finished_right (bySum : Bool) {problem : Problem} {last : Page Mark} (ends : last.at = finished bySum problem) :
    subject.right problem last = true := by
  simp only [subject, decide_eq_true_eq, ends]
  exact ⟨at_verdict, by cases bySum <;> simp [finished], fun divides => by cases bySum <;> simp [finished] <;> split <;> simp⟩

/-! The work, whatever the learner chooses. -/

section Work

variable {bySum : Bool} {problem : Problem} {all : List (Step Mark)} 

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

/-! With the digit-sum test there are two ways to start on a question about 3, and each rules out the other. -/

def marks (bySum : Bool) : Mark := if bySum then sumSoFar 0 else rem 3 0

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
    refine mem_options.mpr ⟨_, member, (see_acts ⟨_, .head _⟩).mpr ⟨(-(size problem : Int) - 1, 0), ?_, by rw [where_]; exact empty, by rw [where_]⟩⟩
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
        obtain ⟨⟨x, y⟩, seen, _, rfl⟩ := (see_acts (by first | exact ⟨_, .head _⟩ | exact ⟨_, .tail _ (.head _)⟩)).mp offers <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      · obtain ⟨where_, rfl⟩ := firstly seen.1 seen.2
        simp [where_, marks]
      · obtain ⟨row, here⟩ := only seen; have := of_times here; omega
      · obtain ⟨row, here⟩ := only seen.1; have := of_rem here; omega
      · obtain ⟨row, here⟩ := only seen.1; have := of_rem here; omega
    · obtain ⟨divisor, _, left, _, rfl⟩ := mem_test.mp belongs
      obtain ⟨⟨x, y⟩, seen, _, rfl⟩ := (see_acts (by first | exact ⟨_, .head _⟩ | exact ⟨_, .tail _ (.head _)⟩)).mp offers
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
      obtain ⟨row, here⟩ := only seen.1; have := of_rem here; omega
    · obtain rfl | ⟨sum, _, rfl | ⟨next, _, rfl⟩⟩ := mem_trick.mp belongs <;>
        obtain ⟨⟨x, y⟩, seen, _, rfl⟩ := (see_acts (by first | exact ⟨_, .head _⟩ | exact ⟨_, .tail _ (.head _)⟩)).mp offers <;>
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

theorem both_over (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3) :
    ∃ count, OverWithin all count ⟨page problem, []⟩ := by
  have starts := two_starts any every three
  let left := fun bySum => Completes.left ((blanks bySum problem).filter fun site => Page.at ((first problem, marks bySum) :: page problem) site = none)
    (fun _ => 1) ((first problem, marks bySum) :: page problem)
  have rest : ∀ bySum, OverWithin all (left false + left true) ⟨(first problem, marks bySum) :: page problem, []⟩ := fun bySum =>
    (after_fills any every three bySum).over _ _ ⟨(after_fills any every three bySum).start, fun _ _ => id⟩ (by cases bySum <;> simp only [left] <;> omega)
  refine ⟨left false + left true + 1, fun act can => ?_⟩
  have := starts.mem_iff.mp can
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact rest false
  · exact rest true

theorem division_right (any : ∀ step ∈ all, Any step) (one : (∀ step ∈ division, step ∈ all) ∧ ∀ step ∈ test, step ∈ all)
    (closed : beginSum ∈ all → problem.1.val ≠ 3) {last : Work Mark} (reaches : Reaches all ⟨page problem, []⟩ last)
    (over : options all last = []) : subject.right problem last.page = true :=
  finished_right false ((division_fills any one closed).ends reaches over)

theorem both_right (any : ∀ step ∈ all, Any step) (every : ∀ step, Any step → step ∈ all) (three : problem.1.val = 3)
    {last : Work Mark} (reaches : Reaches all ⟨page problem, []⟩ last) (over : options all last = []) :
    subject.right problem last.page = true := by
  have starts := two_starts any every three
  cases reaches with
  | refl => have := starts.length_eq; simp [over] at this
  | step can rest =>
    have := starts.mem_iff.mp can
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact finished_right false ((after_fills any every three false).ends rest over)
    · exact finished_right true ((after_fills any every three true).ends rest over)

end Work

/-! The DAGs, with and without the digit-sum test. -/

open Mastery Course

inductive Skill where
  | division
  | trick
  | test
deriving DecidableEq

/-- What each skill contributes. It is the same in both DAGs. -/
def part : Skill → List (Entry Mark)
  | .division => steps division
  | .trick => steps trick
  | .test => steps test

/-- Testing divisibility comes after long division, and after the digit-sum test if that is taught. -/
def before (withTrick : Bool) : Skill → Skill → Bool
  | .division, .test => true
  | .trick, .test => withTrick
  | _, _ => false

def course (withTrick : Bool) : Course (learner subject tasks) Skill where
  dag := {
    vertices := if withTrick then [.division, .trick, .test] else [.division, .test]
    nodup := by cases withTrick <;> decide
    before := fun first second => before withTrick first second = true
    ends := by cases withTrick <;> intro first second <;> cases first <;> cases second <;> simp [before]
    irrefl := by cases withTrick <;> intro skill <;> cases skill <;> simp [before]
    trans := by cases withTrick <;> intro first middle second <;> cases first <;> cases middle <;> cases second <;> simp [before] }
  part := part
  anchor _ := .test
  taught _ := by cases withTrick <;> simp

section Lists

open Classical in
/-- The steps of these skills. -/
noncomputable def stepsOf (skills : Skill → Prop) : List (Step Mark) :=
  (if skills .division then division else []) ++ (if skills .test then test else []) ++ if skills .trick then trick else []

theorem mem_stepsOf {skills : Skill → Prop} {step : Step Mark} : step ∈ stepsOf skills ↔
    (skills .division ∧ step ∈ division) ∨ (skills .test ∧ step ∈ test) ∨ (skills .trick ∧ step ∈ trick) := by
  simp only [stepsOf, List.mem_append]
  by_cases one : skills .division <;> by_cases two : skills .test <;> by_cases three : skills .trick <;>
    simp [one, two, three, or_assoc]

theorem lists {withTrick : Bool} {skills : Skill → Prop} (entry : Entry Mark) : entry ∈ steps (stepsOf skills) ↔ (course withTrick).parts skills entry := by
  constructor
  · intro member
    obtain ⟨step, inside, rfl⟩ := List.mem_map.mp member
    rcases mem_stepsOf.mp inside with ⟨taken, member⟩ | ⟨taken, member⟩ | ⟨taken, member⟩
    · exact ⟨.division, taken, List.mem_map.mpr ⟨_, member, rfl⟩⟩
    · exact ⟨.test, taken, List.mem_map.mpr ⟨_, member, rfl⟩⟩
    · exact ⟨.trick, taken, List.mem_map.mpr ⟨_, member, rfl⟩⟩
  · rintro ⟨_ | _ | _, taken, member⟩ <;> obtain ⟨step, inside, rfl⟩ := List.mem_map.mp member
    · exact List.mem_map.mpr ⟨_, mem_stepsOf.mpr (.inl ⟨taken, inside⟩), rfl⟩
    · exact List.mem_map.mpr ⟨_, mem_stepsOf.mpr (.inr (.inr ⟨taken, inside⟩)), rfl⟩
    · exact List.mem_map.mpr ⟨_, mem_stepsOf.mpr (.inr (.inl ⟨taken, inside⟩)), rfl⟩

theorem stepsOf_any {skills : Skill → Prop} : ∀ step ∈ stepsOf skills, Any step := fun step member => by
  rcases mem_stepsOf.mp member with ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨_, inside⟩
  · exact .inl inside
  · exact .inr (.inl inside)
  · exact .inr (.inr inside)

theorem beginSum_new : beginSum ∉ division ∧ beginSum ∉ test := by decide +kernel

theorem has_division {skills : Skill → Prop} (one : skills .division) : ∀ step ∈ division, step ∈ stepsOf skills :=
  fun _ member => mem_stepsOf.mpr (.inl ⟨one, member⟩)

end Lists

section Works

variable {withTrick trickThere : Bool} {skills : Skill → Prop} (one : skills .division) (two : skills .test)
  (three : skills .trick ↔ trickThere = true)
include one two three

omit one two in
theorem closed {problem : Problem} (not : ¬ (trickThere = true ∧ problem.1.val = 3)) : beginSum ∈ stepsOf skills → problem.1.val ≠ 3 := by
  intro member same
  rcases mem_stepsOf.mp member with ⟨_, inside⟩ | ⟨_, inside⟩ | ⟨taken, _⟩
  · exact beginSum_new.1 inside
  · exact beginSum_new.2 inside
  · exact not ⟨three.mp taken, same⟩

theorem every (taken : trickThere = true) : ∀ step, Any step → step ∈ stepsOf skills := by
  rintro step (member | member | member)
  · exact has_division one step member
  · exact mem_stepsOf.mpr (.inr (.inl ⟨two, member⟩))
  · exact mem_stepsOf.mpr (.inr (.inr ⟨three.mpr taken, member⟩))

/-- With long division and reading off the remainder, every problem gets a right answer, and the work ends. -/
theorem solves : (course withTrick).Solves skills () := fun ⟨problem, _⟩ => by
  have both : (∀ step ∈ division, step ∈ stepsOf skills) ∧ ∀ step ∈ test, step ∈ stepsOf skills :=
    ⟨has_division one, fun step member => mem_stepsOf.mpr (.inr (.inl ⟨two, member⟩))⟩
  by_cases mixed : trickThere = true ∧ problem.1.val = 3
  · have known := every one two three mixed.1
    obtain ⟨count, over⟩ := both_over stepsOf_any known mixed.2
    exact ⟨steps (stepsOf skills), count, lists, ends_of_over over fun _ => both_right stepsOf_any known mixed.2⟩
  · exact ⟨steps (stepsOf skills), _, lists, ends_of_over (division_fills stepsOf_any both (closed three mixed)).over_within
      fun _ => division_right stepsOf_any both (closed three mixed)⟩

end Works

theorem all_skills (withTrick : Bool) : (course withTrick).all .division ∧ (course withTrick).all .test ∧
    ((course withTrick).all .trick ↔ withTrick = true) := by
  cases withTrick <;> simp [Course.all, course]

theorem program_skills (withTrick : Bool) : (course withTrick).program .test .division ∧
    (course withTrick).program .test .test ∧ ((course withTrick).program .test .trick ↔ withTrick = true) := by
  cases withTrick <;> simp [Course.program, course, before]

/-- Both DAGs cover the task. Adding the digit-sum test changes no other skill. -/
theorem valid (withTrick : Bool) : (course withTrick).Valid := by
  obtain ⟨one, two, three⟩ := program_skills withTrick
  obtain ⟨one', two', three'⟩ := all_skills withTrick
  rintro ⟨⟩
  exact ⟨solves one two three, solves one' two' three'⟩

def covers (withTrick : Bool) : Covers dividing content (course withTrick) := ⟨asks, valid withTrick⟩

end Ink.Divisibility
