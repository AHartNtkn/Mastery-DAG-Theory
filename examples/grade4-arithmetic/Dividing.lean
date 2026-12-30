import Subtracting
import Along

/-! Long division, for numbers of any length.

The learner compares what is left with the divisor. If the divisor fits, they take it away and compare again. If it doesn't, they write how often it
fitted over the line, and bring down the next digit. At the end they write what is left over the quotient. Each subtraction is done with the rules of
`Subtracting.lean`, and those rules aren't proved again here.

The dividend is in row 0, with a line over each digit. Every attempt takes seven rows below that. Both numbers have the same number of digits, so there can be
zeros in front. In an attempt they have one place more, because what is left with the next digit brought down can be longer than the divisor. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Dividing

open Decimal Columns Columns.Mark

structure Problem where
  number : Nat
  divisor : Nat
  places : Nat
  positive : 0 < divisor
  fits : width number ≤ places ∧ width divisor ≤ places

variable (problem : Problem)

/-! The numbers that come up. -/

/-- The digit that is brought down, counted from the left. -/
def next (stage : Nat) : Nat := digitOf problem.number (problem.places - 1 - stage)

/-- What is left after this many digits. -/
def rest : Nat → Nat
  | 0 => 0
  | stage + 1 => (10 * rest stage + next problem stage) % problem.divisor

/-- What the divisor is taken away from, with the next digit brought down. -/
def whole (stage : Nat) : Nat := 10 * rest problem stage + next problem stage

/-- The digit of the quotient. -/
def times (stage : Nat) : Nat := whole problem stage / problem.divisor

theorem rest_lt (stage : Nat) : rest problem stage < problem.divisor := by
  cases stage with
  | zero => exact problem.positive
  | succ stage => exact Nat.mod_lt _ problem.positive

theorem rest_next (stage : Nat) : rest problem (stage + 1) = whole problem stage % problem.divisor := rfl

theorem whole_lt (stage : Nat) : whole problem stage < 10 * problem.divisor := by
  have := rest_lt problem stage
  have : next problem stage < 10 := digit_lt _ _
  unfold whole; omega

theorem times_lt (stage : Nat) : times problem stage < 10 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact whole_lt problem stage)

theorem split_whole (stage : Nat) : problem.divisor * times problem stage + rest problem (stage + 1) = whole problem stage := Nat.div_add_mod _ _

theorem divisor_lt : problem.divisor < 10 ^ problem.places := Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) problem.fits.2)
theorem number_lt : problem.number < 10 ^ problem.places := Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) problem.fits.1)
theorem places_pos : 0 < problem.places := Nat.lt_of_lt_of_le (width_pos _) problem.fits.1

/-- After some digits, everything is as if only those digits had been there. -/
theorem so_far : ∀ stage ≤ problem.places, rest problem stage = problem.number / 10 ^ (problem.places - stage) % problem.divisor
  | 0, _ => by simp [rest, Nat.div_eq_of_lt (number_lt problem)]
  | stage + 1, few => by
    have ih := so_far stage (by omega)
    have power : problem.places - stage = problem.places - (stage + 1) + 1 := by omega
    rw [rest, ih, next, digitOf, power, Nat.pow_succ, ← Nat.div_div_eq_div_mul, show problem.places - 1 - stage = problem.places - (stage + 1) by omega]
    generalize problem.number / 10 ^ (problem.places - (stage + 1)) = part
    conv => rhs; rw [← Nat.div_add_mod part 10]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem rest_all : rest problem problem.places = problem.number % problem.divisor := by simpa using so_far problem problem.places (Nat.le_refl _)

theorem times_is {stage : Nat} (few : stage < problem.places) : times problem stage = digitOf (problem.number / problem.divisor) (problem.places - 1 - stage) := by
  have ih := so_far problem stage (by omega)
  have power : problem.places - stage = problem.places - 1 - stage + 1 := by omega
  have small := times_lt problem stage
  rw [times, whole, next] at *
  conv => rhs; rw [digitOf, Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  rw [ih, power, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at small ⊢
  simp only [digitOf] at small ⊢
  generalize problem.number / 10 ^ (problem.places - 1 - stage) = part at small ⊢
  have one := Nat.div_add_mod (part / 10) problem.divisor
  have two := Nat.div_add_mod part 10
  have : part = 10 * (part / 10 % problem.divisor) + part % 10 + problem.divisor * (10 * (part / 10 / problem.divisor)) := by
    rw [Nat.mul_left_comm]; omega
  conv => rhs; rw [this, Nat.add_mul_div_left _ _ problem.positive, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

/-! The attempts, one below the other. -/

structure Attempt where
  /-- How many digits were brought down before the last one. -/
  stage : Nat
  /-- How often the divisor was taken away since then. -/
  taken : Nat

/-- What is left at this attempt. -/
def left_ (attempt : Attempt) : Nat := whole problem attempt.stage - problem.divisor * attempt.taken

def attempt : Nat → Attempt
  | 0 => ⟨0, 0⟩
  | turn + 1 => if problem.divisor ≤ left_ problem (attempt turn) then ⟨(attempt turn).stage, (attempt turn).taken + 1⟩ else ⟨(attempt turn).stage + 1, 0⟩

abbrev stage (turn : Nat) : Nat := (attempt problem turn).stage
abbrev taken (turn : Nat) : Nat := (attempt problem turn).taken
/-- What is left before this attempt. -/
def now_ (turn : Nat) : Nat := left_ problem (attempt problem turn)
theorem now_eq (turn : Nat) : now_ problem turn = whole problem (stage problem turn) - problem.divisor * taken problem turn := rfl
abbrev Takes_ (turn : Nat) : Prop := problem.divisor ≤ now_ problem turn

theorem next_takes {turn : Nat} (takes : Takes_ problem turn) : stage problem (turn + 1) = stage problem turn ∧ taken problem (turn + 1) = taken problem turn + 1 := by
  simp only [stage, taken, attempt]; rw [ite_eq_left (show _ ≤ left_ problem (attempt problem turn) from takes)]; exact ⟨rfl, rfl⟩
theorem next_brings {turn : Nat} (takes : ¬ Takes_ problem turn) : stage problem (turn + 1) = stage problem turn + 1 ∧ taken problem (turn + 1) = 0 := by
  simp only [stage, taken, attempt]; rw [ite_eq_right (show ¬ _ ≤ left_ problem (attempt problem turn) from takes)]; exact ⟨rfl, rfl⟩

theorem taken_le : ∀ turn, taken problem turn ≤ times problem (stage problem turn)
  | 0 => Nat.zero_le _
  | turn + 1 => by
    have ih := taken_le turn
    by_cases takes : Takes_ problem turn
    · rw [(next_takes problem takes).1, (next_takes problem takes).2]
      have split := split_whole problem (stage problem turn)
      refine Nat.lt_of_le_of_ne ih fun same => ?_
      have : now_ problem turn = rest problem (stage problem turn + 1) := by
        rw [now_eq, same]; omega
      have := rest_lt problem (stage problem turn + 1)
      simp only [Takes_] at takes; omega
    · rw [(next_brings problem takes).2]; exact Nat.zero_le _

theorem taken_lt (turn : Nat) : taken problem turn < 10 := Nat.lt_of_le_of_lt (taken_le problem turn) (times_lt problem _)

theorem now_split (turn : Nat) : problem.divisor * taken problem turn + now_ problem turn = whole problem (stage problem turn) := by
  have := Nat.mul_le_mul_left problem.divisor (taken_le problem turn)
  have := split_whole problem (stage problem turn)
  rw [now_eq]; omega

/-- When the divisor doesn't fit any more, the count is the digit of the quotient, and what is left goes on. -/
theorem stops {turn : Nat} (takes : ¬ Takes_ problem turn) : taken problem turn = times problem (stage problem turn) ∧ now_ problem turn = rest problem (stage problem turn + 1) := by
  have split := now_split problem turn
  have : now_ problem turn < problem.divisor := by simpa [Takes_] using takes
  constructor
  · rw [times, ← split, Nat.mul_add_div problem.positive, Nat.div_eq_of_lt this]; omega
  · rw [rest_next, ← split, Nat.mul_add_mod, Nat.mod_eq_of_lt this]

theorem now_takes {turn : Nat} (takes : Takes_ problem turn) : now_ problem (turn + 1) = now_ problem turn - problem.divisor := by
  have one := now_split problem turn
  have two := now_split problem (turn + 1)
  rw [(next_takes problem takes).1, (next_takes problem takes).2, Nat.mul_succ] at two
  simp only [Takes_] at takes; omega

theorem now_brings {turn : Nat} (takes : ¬ Takes_ problem turn) : now_ problem (turn + 1) = 10 * now_ problem turn + next problem (stage problem (turn + 1)) := by
  have two := now_split problem (turn + 1)
  rw [(next_brings problem takes).2, (next_brings problem takes).1] at two
  rw [(stops problem takes).2, (next_brings problem takes).1]
  simp only [whole] at two; omega

theorem now_lt (turn : Nat) : now_ problem turn < 10 ^ (problem.places + 1) := by
  have := now_split problem turn
  have := whole_lt problem (stage problem turn)
  have := divisor_lt problem
  rw [Nat.pow_succ]; omega

theorem stage_mono {one other : Nat} (less : one ≤ other) : stage problem one ≤ stage problem other := by
  induction less with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ih ?_
    rename_i turn _
    by_cases takes : Takes_ problem turn
    · rw [(next_takes problem takes).1]; exact Nat.le_refl _
    · rw [(next_brings problem takes).1]; exact Nat.le_succ _

theorem turn_lt : ∀ turn, turn ≤ 10 * stage problem turn + taken problem turn
  | 0 => Nat.zero_le _
  | turn + 1 => by
    have ih := turn_lt turn
    have := taken_lt problem turn
    by_cases takes : Takes_ problem turn
    · rw [(next_takes problem takes).1, (next_takes problem takes).2]; omega
    · rw [(next_brings problem takes).1, (next_brings problem takes).2]; omega

/-! The rules. An attempt has the number in row 0 and the divisor in row 1, as in a subtraction, with the count to the right of the divisor.
Row 2 is for comparing. If the divisor doesn't fit, row 3 has notes for going on. -/

def compareFirst (top bottom : Nat) : Step Mark := see [((0, 0), some front), ((1, -1), some (digit top)), ((1, 0), some (digit bottom))] (1, 1) (noted (compare top bottom))
def compareNext (which : Ordering) (top bottom : Nat) : Step Mark :=
  see [((0, 0), some (noted which)), ((1, -2), some (digit top)), ((1, -1), some (digit bottom))] (1, 0) (noted (which.then (compare top bottom)))
/-- Compare two numbers place by place from the left. -/
def comparing : List (Step Mark) := (List.range 10).flatMap fun top => (List.range 10).flatMap fun bottom =>
  compareFirst top bottom :: [.lt, .eq, .gt].map fun which => compareNext which top bottom

def itFits (value : Nat) (which : Ordering) : Step Mark := see [((0, 0), some (count value)), ((-1, 1), some (noted which))] (0, -1) minus
def difference (from_ value : Nat) : Step Mark := see [((0, 0), some (now from_)), ((0, 6), some (digit value))] (0, 10) (digit value)
def sameDivisor (from_ value : Nat) : Step Mark := see [((0, 0), some (now from_)), ((0, 4), some (digit value))] (0, 11) (digit value)
def sameFront : Step Mark := see [((0, 0), some (lent 0)), ((0, 2), some front)] (0, 9) front
def oneMore (value : Nat) : Step Mark := see [((0, 0), some (count value)), ((0, -1), some minus)] (0, 7) (count (value + 1))
/-- If the divisor fits, take it away and go on with what is left. -/
def takingAway : List (Step Mark) := ((List.range 10).flatMap fun value => [itFits value .eq, itFits value .gt, oneMore value]) ++ sameFront ::
  (List.range 20).flatMap fun from_ => (List.range 10).flatMap fun value => [difference from_ value, sameDivisor from_ value]

def sweep (note : Mark) (value : Nat) : Step Mark := see [((0, 0), some note), ((-1, -3), some (digit value))] (-1, 0) note
def keepRest (value more : Nat) : Step Mark := see [((0, 0), some going), ((0, -3), some (digit value)), ((-1, -3), some (digit more))] (0, 4) (digit value)
def moveDivisor (value : Nat) : Step Mark := see [((0, 0), some going), ((0, -2), some (digit value))] (1, 5) (digit value)
def moveFront : Step Mark := see [((0, 0), some going), ((-1, -2), some front)] (0, 5) front

/-- Up to the first mark in the column. -/
abbrev up : Path := [.last .up]
abbrev upLeft : Path := [.beside .back .level, .last .up]
abbrev above : Goes := .beside .level .back
abbrev below : Goes := .beside .level .on
abbrev noteAt : Path := [.beside .back .on]
def quotientDigit (value : Nat) : Step Mark := along [([], some (count value)), (noteAt, some (noted .lt)), (upLeft, some line)] (upLeft ++ [above]) (digit value)
def bringDown (value new : Nat) : Step Mark := along [([], some (count value)), (noteAt, some (noted .lt)), (up, some line), (up ++ [below], some (digit new))] (walk 6 (0, 6)) (digit new)
def countAgain (value : Nat) : Step Mark := along [([], some (count value)), (noteAt, some (noted .lt)), (up, some line)] (walk 7 (1, 7)) (count 0)
def goOn (value : Nat) : Step Mark := along [([], some (count value)), (noteAt, some (noted .lt)), (up, some line)] (walk 2 (-1, 2)) going
/-- If it doesn't fit, write the count over the line, and bring down the next digit. -/
def bringingDown : List (Step Mark) := moveFront :: ((List.range 10).flatMap fun value => quotientDigit value :: countAgain value :: goOn value :: sweep going value :: moveDivisor value ::
  (List.range 10).flatMap fun other => [bringDown value other, keepRest value other])

def finish (value : Nat) : Step Mark := along [([], some (count value)), (noteAt, some (noted .lt)), (up, some Mark.rest)] (walk 2 (-1, 2)) finishing
def writeRest (value : Nat) : Step Mark := along [([], some finishing), (walk 3 (0, -3), some (digit value)), (up ++ [below], some line)] (up ++ [above]) (digit value)
/-- After the last digit, write what is left over the quotient. -/
def finishingUp : List (Step Mark) := (List.range 10).flatMap fun value => [finish value, sweep finishing value, writeRest value]

/-- Write the first digit over the divisor, with zeros in front, and a count of 0. The notes go from the first digit of the dividend to the left. -/
def begin_ : Step Mark := along [([], some Mark.rest), ([.last .left], some line)] [.last .left, below, below] starting
def firstDigit (value : Nat) : Step Mark := see [((0, 0), some starting), ((0, -1), some (digit value))] (0, 4) (digit value)
def firstCount (value : Nat) : Step Mark := see [((0, 0), some starting), ((0, -1), some (digit value))] (1, 5) (count 0)
def noDigit : Step Mark := see [((0, 0), some starting), ((0, -1), none)] (0, 4) (digit 0)
def startNext (value : Nat) : Step Mark := see [((0, 0), some starting), ((-1, 5), some (digit value))] (-1, 0) starting
def startLast : Step Mark := see [((0, 0), some starting), ((-1, 5), none)] (-1, 0) closing
def beginning : List (Step Mark) := begin_ :: noDigit :: startLast :: see [((0, 0), some closing)] (0, 4) (digit 0) :: see [((0, 0), some closing)] (0, 5) (digit 0) ::
  see [((0, 0), some closing)] (-1, 5) front :: (List.range 10).flatMap fun value => [firstDigit value, firstCount value, startNext value]

/-- What is new in long division. -/
def dividing : List (Step Mark) := comparing ++ takingAway ++ bringingDown ++ finishingUp ++ beginning

/-! The finished page. -/

/-- The attempts that are made. -/
abbrev Made (turn : Nat) : Prop := stage problem turn < problem.places

/-- The subtraction of an attempt. -/
def taking (turn : Nat) (takes : Takes_ problem turn) : Subtracting.Problem where
  first := now_ problem turn
  second := problem.divisor
  less := takes
  places := problem.places + 1
  fits := width_le (Nat.succ_pos _) (now_lt problem turn)

/-- An attempt. The place to the right of the numbers is column 0, and the units are in column −1. -/
def frame (turn : Nat) (x y : Int) : Option Mark :=
  let place := (-1 - x).toNat
  if x = 0 ∧ y = 1 then some (count (taken problem turn))
  else if x = -problem.places - 2 ∧ y = 1 then some front
  else if y = 2 then if -problem.places - 2 < x ∧ x < 0 then some (noted (compare (now_ problem turn / 10 ^ place) (problem.divisor / 10 ^ place))) else none
  else if takes : Takes_ problem turn then Subtracting.finished (taking problem turn takes) (x, y)
  else if -problem.places - 2 < x ∧ x < 0 then
    if y = 0 then some (digit (digitOf (now_ problem turn) place))
    else if y = 1 then some (digit (digitOf problem.divisor place))
    else if y = 3 then some (if stage problem turn + 1 = problem.places then finishing else going)
    else none
  else none

/-- What is above the attempts: what is left, the quotient, the line, the dividend, and the notes for the first attempt. -/
def head (x y : Int) : Option Mark :=
  if 0 ≤ x ∧ x < problem.places then
    if y = -3 then some (digit (digitOf (problem.number % problem.divisor) (problem.places - 1 - x.toNat)))
    else if y = -2 then some (digit (times problem x.toNat))
    else if y = -1 then some line
    else if y = 0 then some (digit (next problem x.toNat))
    else if y = 1 ∧ x = 0 then some starting
    else none
  else if y = -1 ∧ x = problem.places then some Mark.rest
  else if y = 1 ∧ -problem.places < x ∧ x < 0 then some starting
  else if y = 1 ∧ x = -problem.places then some closing
  else none

def finished (site : Site) : Option Mark :=
  let turn := ((site.2 - 2) / 7).toNat
  if site.2 < 2 then head problem site.1 site.2
  else if Made problem turn then frame problem turn (site.1 - stage problem turn - 1) ((site.2 - 2) % 7 - 3)
  else none

/-- A square of an attempt. -/
def spot (turn : Nat) (x y : Int) : Site := (stage problem turn + 1 + x, 5 + 7 * (turn : Int) + y)

theorem finished_head {x y : Int} (high : y < 2) : finished problem (x, y) = head problem x y := by unfold finished; exact ite_eq_left high

theorem finished_spot {turn : Nat} {x y : Int} (made : Made problem turn) (low : -3 ≤ y) (high : y ≤ 3) : finished problem (spot problem turn x y) = frame problem turn x y := by
  have one : ((5 + 7 * (turn : Int) + y - 2) / 7).toNat = turn := by omega
  have two : (5 + 7 * (turn : Int) + y - 2) % 7 - 3 = y := by omega
  have three : (stage problem turn + 1 + x : Int) - stage problem turn - 1 = x := by omega
  simp only [finished, spot, one, two, three]
  rw [ite_eq_right (show ¬ 5 + 7 * (turn : Int) + y < 2 by omega), ite_eq_left made]

theorem shift_spot {turn : Nat} {x y : Int} (far : Site) : shift (spot problem turn x y) far = spot problem turn (x + far.1) (y + far.2) := by
  simp only [shift, spot, Prod.mk.injEq]; omega

/-- The same square, seen from the next attempt. -/
theorem spot_takes {turn : Nat} (takes : Takes_ problem turn) (x y : Int) : spot problem turn x y = spot problem (turn + 1) x (y - 7) := by
  have same := (next_takes problem takes).1
  simp only [spot, Prod.mk.injEq]; rw [same]; constructor <;> omega
theorem spot_brings {turn : Nat} (takes : ¬ Takes_ problem turn) (x y : Int) : spot problem turn x y = spot problem (turn + 1) (x - 1) (y - 7) := by
  simp only [spot, (next_brings problem takes).1, Prod.mk.injEq]; omega

/-- Marks that are only used in the attempts. -/
def Inner : Mark → Prop
  | noted _ | count _ | front | going | finishing | minus | lent _ | left _ | nine | now _ => True
  | _ => False

theorem spot_of {site : Site} (low : 2 ≤ site.2) : ∃ turn x y, site = spot problem turn x y ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨x, y⟩ := site
  refine ⟨((y - 2) / 7).toNat, x - stage problem ((y - 2) / 7).toNat - 1, (y - 2) % 7 - 3, ?_, by omega, by omega⟩
  have : 2 ≤ y := low
  simp only [spot, Prod.mk.injEq]; omega

theorem made_of {turn : Nat} {x y : Int} (low : -3 ≤ y) (high : y ≤ 3) (there : finished problem (spot problem turn x y) ≠ none) : Made problem turn := by
  refine Classical.byContradiction fun not => there ?_
  have one : ((5 + 7 * (turn : Int) + y - 2) / 7).toNat = turn := by omega
  simp only [finished, spot, one]
  rw [ite_eq_right (by omega), ite_eq_right not]

theorem of_inner {site : Site} {mark : Mark} (here : finished problem site = some mark) (inner : Inner mark) :
    ∃ turn x y, site = spot problem turn x y ∧ -3 ≤ y ∧ y ≤ 3 ∧ Made problem turn ∧ frame problem turn x y = some mark := by
  by_cases high : site.2 < 2
  · obtain ⟨x, y⟩ := site
    rw [finished_head problem high] at here
    unfold head at here
    exfalso
    repeat' split at here
    all_goals first | (cases here; exact inner) | cases here
  · obtain ⟨turn, x, y, rfl, low, up_⟩ := spot_of problem (site := site) (by omega)
    have made := made_of problem (x := x) low up_ (fun none_ => by rw [none_] at here; cases here)
    exact ⟨turn, x, y, rfl, low, up_, made, (finished_spot problem made low up_).symm.trans here⟩

section Frame

variable {problem : Problem} {turn : Nat} {x y : Int}

theorem sub_only {sub : Subtracting.Problem} {mark : Mark} (here : Subtracting.finished sub (x, y) = some mark) :
    match mark with | .digit _ | .minus | .lent _ | .left _ | .nine | .now _ => True | _ => False := by
  simp only [Subtracting.finished, Subtracting.cell] at here
  repeat' split at here
  all_goals first | (cases here; trivial) | cases here

theorem of_count {value : Nat} (here : frame problem turn x y = some (count value)) : x = 0 ∧ y = 1 ∧ value = taken problem turn := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (cases here; exact ⟨by omega, by omega, rfl⟩) | cases here | exact (sub_only here).elim
theorem of_front (here : frame problem turn x y = some front) : x = -problem.places - 2 ∧ y = 1 := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (cases here; exact ⟨by omega, by omega⟩) | cases here | exact (sub_only here).elim
theorem of_noted {which : Ordering} (here : frame problem turn x y = some (noted which)) : y = 2 ∧ -problem.places - 2 < x ∧ x < 0 ∧
    which = compare (now_ problem turn / 10 ^ (-1 - x).toNat) (problem.divisor / 10 ^ (-1 - x).toNat) := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (cases here; exact ⟨by omega, by omega, by omega, rfl⟩) | cases here | exact (sub_only here).elim
theorem of_going (here : frame problem turn x y = some going) : y = 3 ∧ -problem.places - 2 < x ∧ x < 0 ∧ ¬ Takes_ problem turn ∧ stage problem turn + 1 ≠ problem.places := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (cases here; exact ⟨by omega, by omega, by omega, by assumption, by assumption⟩) | cases here | exact (sub_only here).elim
theorem of_finishing (here : frame problem turn x y = some finishing) : y = 3 ∧ -problem.places - 2 < x ∧ x < 0 ∧ ¬ Takes_ problem turn ∧ stage problem turn + 1 = problem.places := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (cases here; exact ⟨by omega, by omega, by omega, by assumption, by assumption⟩) | cases here | exact (sub_only here).elim
theorem of_minus (here : frame problem turn x y = some minus) : x = 0 ∧ y = 0 ∧ Takes_ problem turn := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (cases here; done) | cases here | (obtain ⟨rfl, rfl⟩ := Subtracting.of_minus here; exact ⟨rfl, rfl, by assumption⟩)
theorem of_now {value : Nat} (here : frame problem turn x y = some (now value)) : y = -3 ∧ -problem.places - 2 < x ∧ x < 0 ∧ Takes_ problem turn := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (rename_i takes; obtain ⟨column, rfl, rfl, few, _⟩ := Subtracting.of_now here; simp only [Subtracting.size, taking] at few; omega) | cases here
theorem of_lent {value : Nat} (here : frame problem turn x y = some (lent value)) : y = -1 ∧ -problem.places - 2 ≤ x ∧ x < 0 ∧ Takes_ problem turn := by
  simp only [frame] at here
  repeat' split at here
  all_goals first | (rename_i takes; obtain ⟨column, rfl, rfl, few, _⟩ := Subtracting.of_lent here; simp only [Subtracting.size, taking] at few; omega) | cases here

theorem top_at (left : -problem.places - 2 < x) (right : x < 0) : frame problem turn x 0 = some (digit (digitOf (now_ problem turn) (-1 - x).toNat)) := by
  unfold frame Subtracting.finished Subtracting.cell; simp only [Subtracting.size, Subtracting.top, taking]; grind
theorem bottom_at (left : -problem.places - 2 < x) (right : x < 0) : frame problem turn x 1 = some (digit (digitOf problem.divisor (-1 - x).toNat)) := by
  unfold frame Subtracting.finished Subtracting.cell; simp only [Subtracting.size, Subtracting.bottom, taking]; grind
theorem count_at : frame problem turn 0 1 = some (count (taken problem turn)) := by simp [frame]
theorem front_at : frame problem turn (-problem.places - 2) 1 = some front := by unfold frame; grind
theorem noted_at (left : -problem.places - 2 < x) (right : x < 0) :
    frame problem turn x 2 = some (noted (compare (now_ problem turn / 10 ^ (-1 - x).toNat) (problem.divisor / 10 ^ (-1 - x).toNat))) := by unfold frame; grind
theorem minus_at (takes : Takes_ problem turn) : frame problem turn 0 0 = some minus := by unfold frame Subtracting.finished; grind
theorem note_at (takes : ¬ Takes_ problem turn) (left : -problem.places - 2 < x) (right : x < 0) :
    frame problem turn x 3 = some (if stage problem turn + 1 = problem.places then finishing else going) := by
  simp only [frame]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right takes, ite_eq_left ⟨left, right⟩]; rfl
theorem answer_at (takes : Takes_ problem turn) (left : -(problem.places : Int) - 2 < x) (right : x < 0) :
    frame problem turn x 3 = some (digit (digitOf (now_ problem turn - problem.divisor) (-1 - x).toNat)) := by
  have := Subtracting.answer_right (taking problem turn takes) (column := (-1 - x).toNat) (show (-1 - x).toNat < problem.places + 1 by omega)
  have same : Subtracting.site (-1 - x).toNat 3 = (x, 3) := by ext <;> simp only [Subtracting.site]; omega
  rw [same] at this
  simp only [frame]; rw [ite_eq_right (show ¬ (x = 0 ∧ (3 : Int) = 1) by omega), ite_eq_right (show ¬ (x = -problem.places - 2 ∧ (3 : Int) = 1) by omega), ite_eq_right (show ¬ (3 : Int) = 2 by omega), dite_eq_left takes]; exact this
theorem no_front (left : x < -problem.places - 2) (row : y = 0 ∨ y = 1) : frame problem turn x y = none := by
  simp only [frame]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split
  · simp only [Subtracting.finished, Subtracting.cell, Subtracting.size, taking]
    have far : ¬ (-1 - x).toNat < problem.places + 1 := by omega
    simp only [far, Prod.mk.injEq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right not_false]
  · rw [ite_eq_right (by omega)]

end Frame

/-! What is on the page before a mark. -/

/-- What the learner writes when they bring down the digit of this stage: the note to go on, the digit, and the new count. -/
def Brought (stage_ : Nat) (other : Site) : Prop := ∃ turn, stage problem (turn + 1) = stage_ ∧ ¬ Takes_ problem turn ∧
  (other = spot problem turn (-1) 3 ∨ other = spot problem (turn + 1) (-1) 0 ∨ other = spot problem (turn + 1) 0 1)

/-- The digits of an attempt from the left up to this column. -/
def Digits (turn : Nat) (x : Int) (other : Site) : Prop := ∃ x' y', other = spot problem turn x' y' ∧ -problem.places - 2 < x' ∧ x' ≤ x ∧ (y' = 0 ∨ y' = 1)

/-- What a mark of an attempt needs. -/
def frameNeeds (turn : Nat) (x y : Int) (other : Site) : Prop :=
  (x = 0 ∧ y = 0 ∧ Digits problem turn (-1) other) ∨
  (y = 2 ∧ -problem.places - 2 < x ∧ x < 0 ∧ Digits problem turn x other) ∨
  (x = 0 ∧ y = 1 ∧ 0 < taken problem turn ∧ 0 < stage problem turn ∧ Brought problem (stage problem turn) other) ∨
  (y = 0 ∧ x < -1 ∧ ∃ before, turn = before + 1 ∧ ¬ Takes_ problem before ∧ other = spot problem before (-1) 3) ∨
  (y = 3 ∧ x < -1 ∧ ¬ Takes_ problem turn ∧ other = spot problem turn (-1) 3) ∨
  (Takes_ problem turn ∧ x < 0 ∧ (y = -1 ∨ y = -2 ∨ y = -3 ∨ y = 3) ∧ (other = spot problem turn 0 0 ∨ Digits problem turn (-1) other))

def needs (site other : Site) : Prop :=
  (∃ turn x y, site = spot problem turn x y ∧ -3 ≤ y ∧ y ≤ 3 ∧ Made problem turn ∧ frameNeeds problem turn x y other) ∨
  (site.2 = -2 ∧ 0 < site.1 ∧ site.1 < problem.places ∧ Brought problem site.1.toNat other) ∨
  (site.2 = -3 ∧ 0 ≤ site.1 ∧ site.1 < problem.places ∧ other = (site.1, -2)) ∨
  (site = (-(problem.places : Int), 6) ∧ other = (-(problem.places : Int), 1))

theorem spot_inj {turn turn' : Nat} {x y x' y' : Int} (low : -3 ≤ y) (high : y ≤ 3) (low' : -3 ≤ y') (high' : y' ≤ 3) (same : spot problem turn x y = spot problem turn' x' y') :
    turn = turn' ∧ x = x' ∧ y = y' := by
  simp only [spot, Prod.mk.injEq] at same
  obtain rfl : turn = turn' := by omega
  exact ⟨rfl, by omega, by omega⟩

/-- What a square of an attempt needs. The zero in front of the first divisor is the only square with something to add. -/
theorem needs_spot {turn : Nat} {x y : Int} (low : -3 ≤ y) (high : y ≤ 3) {other : Site} (need : needs problem (spot problem turn x y) other) :
    frameNeeds problem turn x y other ∨ (turn = 0 ∧ y = 1 ∧ x = -problem.places - 1 ∧ other = (-(problem.places : Int), 1)) := by
  rcases need with ⟨_, _, _, same, low', high', _, need⟩ | ⟨row, _⟩ | ⟨row, _⟩ | ⟨same, need⟩
  · obtain ⟨rfl, rfl, rfl⟩ := spot_inj problem low high low' high' same; exact .inl need
  · simp only [spot] at row; omega
  · simp only [spot] at row; omega
  · simp only [spot, Prod.mk.injEq] at same
    obtain rfl : turn = 0 := by omega
    have : stage problem 0 = 0 := rfl
    exact .inr ⟨rfl, by omega, by omega, need⟩

theorem needs_head {x y : Int} (high : y < 2) {other : Site} (need : needs problem (x, y) other) :
    (y = -2 ∧ 0 < x ∧ x < problem.places ∧ Brought problem x.toNat other) ∨ (y = -3 ∧ 0 ≤ x ∧ x < problem.places ∧ other = (x, -2)) := by
  rcases need with ⟨_, _, _, same, _⟩ | need | need | ⟨same, _⟩
  · simp only [spot, Prod.mk.injEq] at same; omega
  · exact .inl need
  · exact .inr need
  · simp only [Prod.mk.injEq] at same; omega

/-- The numbers of the question: the dividend with a line over each digit, the divisor, and the mark after the dividend. -/
def shown (site : Site) : Option Mark :=
  if (site.2 = -1 ∧ 0 ≤ site.1 ∧ site.1 ≤ problem.places) ∨ (site.2 = 0 ∧ 0 ≤ site.1 ∧ site.1 < problem.places) ∨ (site.2 = 6 ∧ -problem.places < site.1 ∧ site.1 ≤ 0) then finished problem site else none

/-- The page on the way to the finished one. -/
abbrev Going (now : Site → Option Mark) : Prop := Partway (shown problem) (finished problem) (needs problem) now

section Going

variable {problem : Problem} {now : Site → Option Mark} (going_ : Going problem now)
include going_

theorem need_there {site other : Site} (there : now site ≠ none) (blank : shown problem site = none) (need : needs problem site other) : now other ≠ none := going_.after site there blank other need

omit going_ in
theorem shown_spot {turn : Nat} {x y : Int} (inside : -3 ≤ y ∧ y ≤ 3) (new : ¬ (turn = 0 ∧ y = 1 ∧ -problem.places - 1 < x ∧ x < 0)) : shown problem (spot problem turn x y) = none := by
  unfold shown; refine ite_eq_right fun there => new ?_
  simp only [spot] at there
  obtain rfl : turn = 0 := by omega
  have : stage problem 0 = 0 := rfl
  rw [this] at there; omega

theorem at_spot {turn : Nat} {x y : Int} {mark : Mark} (low : -3 ≤ y) (high : y ≤ 3) (here : now (spot problem turn x y) = some mark) : Made problem turn ∧ frame problem turn x y = some mark := by
  have here := going_.right _ _ here
  have made := made_of problem (x := x) low high (fun none_ => by rw [none_] at here; cases here)
  exact ⟨made, (finished_spot problem made low high).symm.trans here⟩

theorem inner_at {site : Site} {mark : Mark} (here : now site = some mark) (inner : Inner mark) :
    ∃ turn x y, site = spot problem turn x y ∧ -3 ≤ y ∧ y ≤ 3 ∧ Made problem turn ∧ frame problem turn x y = some mark := of_inner problem (going_.right _ _ here) inner

/-- Once the comparing has come to the units, both numbers are there. -/
theorem noted_digits {turn : Nat} {x : Int} {which : Ordering} (here : now (spot problem turn x 2) = some (noted which)) {x' y' : Int} (left_ : -problem.places - 2 < x') (right_ : x' ≤ x) (row : y' = 0 ∨ y' = 1) :
    now (spot problem turn x' y') ≠ none := by
  obtain ⟨made, at_⟩ := at_spot going_ (by omega) (by omega) here
  obtain ⟨_, one, two, _⟩ := of_noted at_
  exact need_there going_ (by simp [here]) (shown_spot (by omega) (by omega)) (.inl ⟨turn, x, 2, rfl, by omega, by omega, made, .inr (.inl ⟨rfl, one, two, x', y', rfl, left_, right_, row⟩)⟩)

theorem minus_digits {turn : Nat} (here : now (spot problem turn 0 0) = some minus) {x' y' : Int} (left_ : -problem.places - 2 < x') (right_ : x' < 0) (row : y' = 0 ∨ y' = 1) :
    now (spot problem turn x' y') ≠ none := by
  obtain ⟨made, at_⟩ := at_spot going_ (by omega) (by omega) here
  exact need_there going_ (by simp [here]) (shown_spot (by omega) (by omega)) (.inl ⟨turn, 0, 0, rfl, by omega, by omega, made, .inl ⟨rfl, rfl, x', y', rfl, left_, by omega, row⟩⟩)

/-- By the time the comparing has come to the units, the digit of this stage was brought down. -/
theorem brought {turn : Nat} (made : Made problem turn) (new : 0 < stage problem turn) (counted : now (spot problem turn 0 1) ≠ none)
    (digits : ∀ x : Int, -problem.places - 2 < x → x < 0 → now (spot problem turn x 0) ≠ none) {other : Site} (need : Brought problem (stage problem turn) other) : now other ≠ none := by
  by_cases first : 0 < taken problem turn
  · exact need_there going_ counted (shown_spot (by omega) (by omega)) (.inl ⟨turn, 0, 1, rfl, by omega, by omega, made, .inr (.inr (.inl ⟨rfl, rfl, first, new, need⟩))⟩)
  · match turn, new, first with
    | 0, new, _ => exact absurd new (Nat.lt_irrefl 0)
    | before + 1, new, first =>
      have takes : ¬ Takes_ problem before := fun takes => by rw [(next_takes problem takes).2] at first; omega
      obtain ⟨before', same, takes', need⟩ := need
      have : before' = before := by
        rcases Nat.lt_trichotomy before' before with less | same_ | more
        · have := stage_mono problem (show before' + 1 ≤ before by omega)
          rw [(next_brings problem takes).1] at same; omega
        · exact same_
        · have := stage_mono problem (show before + 1 ≤ before' by omega)
          rw [(next_brings problem takes').1] at same; omega
      subst this
      have pos := places_pos problem
      rcases need with rfl | rfl | rfl
      · exact need_there going_ (digits (-2) (by omega) (by omega)) (shown_spot (by omega) (by omega))
          (.inl ⟨before' + 1, -2, 0, rfl, by omega, by omega, made, .inr (.inr (.inr (.inl ⟨rfl, by omega, before', rfl, takes, rfl⟩)))⟩)
      · exact digits (-1) (by omega) (by omega)
      · exact counted

end Going

end Ink.Dividing
