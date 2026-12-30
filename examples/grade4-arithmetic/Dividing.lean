import Together
import Along

/-! Long division, for numbers of any length.

The learner compares what is left with the divisor. If the divisor fits, they take it away and compare again. If it doesn't, they write how often it
fitted over the line, and bring down the next digit. At the end they write what is left over the quotient. Each subtraction is done with the rules of
`Subtracting.lean`, and those rules aren't proved again here.

The dividend is in row 0, with a line over each digit. Every attempt takes seven rows below that. Both numbers have the same number of digits, so there can be
zeros in front. In an attempt they have one place more, because what is left with the next digit brought down can be longer than the divisor.

Every division comes out right, whatever the learner does first (`division_right`). That also holds for a learner who can add and multiply. What each mark
needs before it (`needs`) is a part of the proof and nothing that the learner has to know. -/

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
  (y = 0 ∧ -problem.places - 2 < x ∧ x < -1 ∧ ∃ before, turn = before + 1 ∧ ¬ Takes_ problem before ∧ other = spot problem before (-1) 3) ∨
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
          (.inl ⟨before' + 1, -2, 0, rfl, by omega, by omega, made, .inr (.inr (.inr (.inl ⟨rfl, by omega, by omega, before', rfl, takes, rfl⟩)))⟩)
      · exact digits (-1) (by omega) (by omega)
      · exact counted


omit going_ in
theorem writes {turn : Nat} {x y : Int} {mark : Mark} (made : Made problem turn) (low : -3 ≤ y) (high : y ≤ 3) (is_ : frame problem turn x y = some mark)
    (ready : ∀ other, frameNeeds problem turn x y other → now other ≠ none) (front_ : turn = 0 → y = 1 → x ≠ -problem.places - 1) :
    finished problem (spot problem turn x y) = some mark ∧ ∀ other, needs problem (spot problem turn x y) other → now other ≠ none :=
  ⟨(finished_spot problem made low high).trans is_, fun other need => (needs_spot problem low high need).elim (ready other) fun ⟨one, two, three, _⟩ => absurd three (front_ one two)⟩

omit going_ in
theorem top_inv {turn value : Nat} {x : Int} (here : frame problem turn x 0 = some (digit value)) : -problem.places - 2 < x ∧ x < 0 ∧ value = digitOf (now_ problem turn) (-1 - x).toNat := by
  have inside : -problem.places - 2 < x ∧ x < 0 := by
    simp only [frame] at here
    repeat' split at here
    all_goals first | (exact ⟨by omega, by omega⟩) | cases here | skip
    simp only [Subtracting.finished, Subtracting.cell, Subtracting.size, taking] at here
    repeat' split at here
    all_goals first | (constructor <;> omega) | cases here
  refine ⟨inside.1, inside.2, ?_⟩
  have := (top_at (turn := turn) inside.1 inside.2).symm.trans here
  cases this; rfl

omit going_ in
theorem bottom_inv {turn value : Nat} {x : Int} (here : frame problem turn x 1 = some (digit value)) : -problem.places - 2 < x ∧ x < 0 ∧ value = digitOf problem.divisor (-1 - x).toNat := by
  have inside : -problem.places - 2 < x ∧ x < 0 := by
    simp only [frame] at here
    repeat' split at here
    all_goals first | (exact ⟨by omega, by omega⟩) | cases here | skip
    simp only [Subtracting.finished, Subtracting.cell, Subtracting.size, taking] at here
    repeat' split at here
    all_goals first | (constructor <;> omega) | cases here
  refine ⟨inside.1, inside.2, ?_⟩
  have := (bottom_at (turn := turn) inside.1 inside.2).symm.trans here
  cases this; rfl

omit going_ in
theorem compare_step (first second place : Nat) : compare (first / 10 ^ place) (second / 10 ^ place) =
    (compare (first / 10 ^ (place + 1)) (second / 10 ^ (place + 1))).then (compare (digitOf first place) (digitOf second place)) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  unfold digitOf
  generalize first / 10 ^ place = one, second / 10 ^ place = two
  rcases Nat.lt_trichotomy (one / 10) (two / 10) with less | same | more
  · rw [Nat.compare_eq_lt.mpr less, Nat.compare_eq_lt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_eq.mpr same]
    change compare one two = compare (one % 10) (two % 10)
    simp only [Nat.compare_eq_ite_lt]; repeat' split
    all_goals first | rfl | omega
  · rw [Nat.compare_eq_gt.mpr more, Nat.compare_eq_gt.mpr (by omega)]; rfl

/-- Once a note to go on is there, the first of them is. -/
theorem first_going {turn : Nat} {x : Int} {mark : Mark} (is_ : mark = going ∨ mark = finishing) (here : now (spot problem turn x 3) = some mark) : now (spot problem turn (-1) 3) ≠ none := by
  obtain ⟨made, at_⟩ := at_spot going_ (by omega) (by omega) here
  have inside : x < 0 ∧ ¬ Takes_ problem turn := by
    rcases is_ with rfl | rfl
    · have := of_going at_; exact ⟨this.2.2.1, this.2.2.2.1⟩
    · have := of_finishing at_; exact ⟨this.2.2.1, this.2.2.2.1⟩
  by_cases same : x = -1
  · subst same; simp [here]
  · exact need_there going_ (by simp [here]) (shown_spot (by omega) (by omega)) (.inl ⟨turn, x, 3, rfl, by omega, by omega, made, .inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, inside.2, rfl⟩))))⟩)

end Going

/-! Each rule writes what belongs. -/

section Fits

variable {problem : Problem}

/-- Every rule that is new in long division, on the way to the finished page. -/
abbrev Right (sees : List (Site × Option Mark)) (target : Site) (mark : Mark) : Prop := Belongs (shown problem) (finished problem) (needs problem) sees target mark

theorem compareFirst_right {top bottom : Nat} : Right (problem := problem) [((0, 0), some front), ((1, -1), some (digit top)), ((1, 0), some (digit bottom))] (1, 1) (noted (compare top bottom)) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one, two⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, rfl⟩ := of_front at_
  simp only [shift_spot] at one two empty ⊢
  have top_ := top_inv (at_spot going_ (by omega) (by omega) one).2
  have bottom_ := bottom_inv (at_spot going_ (by omega) (by omega) two).2
  refine writes made (by omega) (by omega) ((noted_at (by omega) (by omega)).trans ?_) ?_ (by omega)
  · have place : (-1 - (-(problem.places : Int) - 2 + 1)).toNat = problem.places := by omega
    rw [top_.2.2, bottom_.2.2, place, compare_step _ _ problem.places, Nat.div_eq_of_lt (now_lt problem turn),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (divisor_lt problem) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))]
    rfl
  · rintro other (need | ⟨_, _, _, x', y', rfl, left_, right_, row⟩ | need | need | need | need)
    · omega
    · obtain rfl : x' = -(problem.places : Int) - 2 + 1 := by omega
      rcases row with rfl | rfl
      · exact fun none_ => by cases one.symm.trans none_
      · exact fun none_ => by cases two.symm.trans none_
    all_goals omega

theorem compareNext_right {which : Ordering} {top bottom : Nat} :
    Right (problem := problem) [((0, 0), some (noted which)), ((1, -2), some (digit top)), ((1, -1), some (digit bottom))] (1, 0) (noted (which.then (compare top bottom))) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one, two⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, rfl⟩ := of_noted at_
  simp only [shift_spot] at one two empty ⊢
  have top_ := top_inv (at_spot going_ (by omega) (by omega) one).2
  have bottom_ := bottom_inv (at_spot going_ (by omega) (by omega) two).2
  refine writes made (by omega) (by omega) ((noted_at (by omega) (by omega)).trans ?_) ?_ (by omega)
  · have place : (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 := by omega
    rw [top_.2.2, bottom_.2.2, place, compare_step]
  · rintro other (need | ⟨_, _, _, x', y', rfl, left_, right_, row⟩ | need | need | need | need)
    · omega
    · by_cases same : x' = x + 1
      · subst same
        rcases row with rfl | rfl
        · exact fun none_ => by cases one.symm.trans none_
        · exact fun none_ => by cases two.symm.trans none_
      · exact noted_digits going_ here left_ (by omega) row
    all_goals omega

/-- Marks of the next attempt, after the divisor was taken away. -/
theorem writes_takes {now : Site → Option Mark} {turn : Nat} {x y : Int} {mark : Mark} (made : Made problem turn) (takes : Takes_ problem turn) (row : y = 7 ∧ x ≠ 0 ∨ y = 8)
    (is_ : frame problem (turn + 1) x (y - 7) = some mark) (ready : x = 0 → y = 8 → 0 < stage problem (turn + 1) → ∀ other, Brought problem (stage problem (turn + 1)) other → now other ≠ none) :
    finished problem (spot problem turn x y) = some mark ∧ ∀ other, needs problem (spot problem turn x y) other → now other ≠ none := by
  rw [spot_takes problem takes]
  refine writes (by simpa only [Made, (next_takes problem takes).1] using made) (by omega) (by omega) is_ ?_ (by omega)
  rintro other (need | need | ⟨zero, row', _, some_, need⟩ | ⟨_, _, _, before, same, not_, _⟩ | need | need)
  · omega
  · omega
  · exact ready zero (by omega) some_ _ need
  · cases same; exact absurd takes not_
  · omega
  · omega

/-- Marks of the next attempt, after a digit was brought down. -/
theorem writes_brings {now : Site → Option Mark} {turn : Nat} {x y : Int} {mark : Mark} (takes : ¬ Takes_ problem turn) (more : stage problem turn + 1 < problem.places) (row : y = 7 ∨ y = 8)
    (is_ : frame problem (turn + 1) (x - 1) (y - 7) = some mark) (off : ¬ (x = 1 ∧ y = 7)) (ready : x < 0 → y = 7 → now (spot problem turn (-1) 3) ≠ none) :
    finished problem (spot problem turn x y) = some mark ∧ ∀ other, needs problem (spot problem turn x y) other → now other ≠ none := by
  rw [spot_brings problem takes]
  refine writes (by simpa only [Made, (next_brings problem takes).1] using more) (by omega) (by omega) is_ ?_ (by omega)
  rintro other (need | need | ⟨_, _, some_, _⟩ | ⟨_, _, _, before, same, _, rfl⟩ | need | need)
  · omega
  · omega
  · rw [(next_brings problem takes).2] at some_; omega
  · cases same; exact ready (by omega) (by omega)
  · omega
  · omega

theorem itFits_right {value : Nat} {which : Ordering} (fits : which ≠ .lt) : Right (problem := problem) [((0, 0), some (count value)), ((-1, 1), some (noted which))] (0, -1) (minus) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, rfl, _⟩ := of_count at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨_, _, _, is_⟩ := of_noted (at_spot going_ (by omega) (by omega) one).2
  have takes : Takes_ problem turn := by
    refine Nat.le_of_not_lt fun less => fits (is_.trans ?_)
    simpa [Nat.compare_eq_lt] using less
  refine writes made (by omega) (by omega) (minus_at takes) ?_ (by omega)
  rintro other (⟨_, _, x', y', rfl, left_, right_, row⟩ | need | need | need | need | need)
  · exact noted_digits going_ one left_ (by omega) row
  all_goals omega

theorem difference_right {from_ value : Nat} : Right (problem := problem) [((0, 0), some (now from_)), ((0, 6), some (digit value))] (0, 10) (digit value) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, left_, right_, takes⟩ := of_now at_
  simp only [shift_spot] at one empty ⊢
  have is_ := (answer_at takes left_ right_).symm.trans (by simpa using (at_spot going_ (by omega) (by omega) one).2)
  refine writes_takes made takes (.inl ⟨by omega, by omega⟩) ((top_at (by omega) (by omega)).trans ?_) (by omega)
  rw [now_takes problem takes]; simpa using is_

theorem sameDivisor_right {from_ value : Nat} : Right (problem := problem) [((0, 0), some (now from_)), ((0, 4), some (digit value))] (0, 11) (digit value) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, left_, right_, takes⟩ := of_now at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨_, _, is_⟩ := bottom_inv (at_spot going_ (by omega) (by omega) one).2
  refine writes_takes made takes (.inr (by omega)) ((bottom_at (by omega) (by omega)).trans ?_) (by omega)
  rw [is_, Int.add_zero]

theorem front_inv {turn : Nat} {x y : Int} (here : frame problem turn x y = some front) : x = -problem.places - 2 := (of_front here).1

theorem sameFront_right : Right (problem := problem) [((0, 0), some (lent 0)), ((0, 2), some front)] (0, 9) (front) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, takes⟩ := of_lent at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨is_, _⟩ := of_front (at_spot going_ (by omega) (by omega) one).2
  refine writes_takes made takes (.inr (by omega)) ?_ (by omega)
  rw [is_]; exact front_at

theorem oneMore_right {value : Nat} : Right (problem := problem) [((0, 0), some (count value)), ((0, -1), some minus)] (0, 7) (count (value + 1)) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, rfl, rfl⟩ := of_count at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨_, _, takes⟩ := of_minus (at_spot going_ (by omega) (by omega) one).2
  refine writes_takes made takes (.inr (by omega)) (count_at.trans (by rw [(next_takes problem takes).2])) fun _ _ some_ other need => ?_
  rw [(next_takes problem takes).1] at some_ need
  exact brought going_ made some_ (by simp [here]) (fun x left_ right_ => minus_digits going_ one left_ right_ (.inl rfl)) need

theorem sweepGoing_right {value : Nat} : Right (problem := problem) [((0, 0), some going), ((-1, -3), some (digit value))] (-1, 0) (going) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, takes, last⟩ := of_going at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨_, _, _⟩ := top_inv (at_spot going_ (by omega) (by omega) one).2
  refine writes made (by omega) (by omega) ((note_at takes (by omega) (by omega)).trans (by simp [last])) ?_ (by omega)
  rintro other (need | need | need | need | ⟨_, _, _, rfl⟩ | need)
  · omega
  · omega
  · omega
  · omega
  · exact first_going going_ (by simp) here
  · exact absurd need.1 takes

theorem sweepFinishing_right {value : Nat} : Right (problem := problem) [((0, 0), some finishing), ((-1, -3), some (digit value))] (-1, 0) (finishing) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, takes, last⟩ := of_finishing at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨_, _, _⟩ := top_inv (at_spot going_ (by omega) (by omega) one).2
  refine writes made (by omega) (by omega) ((note_at takes (by omega) (by omega)).trans (by simp [last])) ?_ (by omega)
  rintro other (need | need | need | need | ⟨_, _, _, rfl⟩ | need)
  · omega
  · omega
  · omega
  · omega
  · exact first_going going_ (by simp) here
  · exact absurd need.1 takes

theorem more_left {turn : Nat} (made : Made problem turn) (last : stage problem turn + 1 ≠ problem.places) : stage problem turn + 1 < problem.places := by
  simp only [Made] at made; omega

theorem next_lt (stage : Nat) : next problem stage < 10 := digit_lt _ _

theorem keepRest_right {value more : Nat} : Right (problem := problem) [((0, 0), some going), ((0, -3), some (digit value)), ((-1, -3), some (digit more))] (0, 4) (digit value) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one, two⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, takes, last⟩ := of_going at_
  simp only [shift_spot] at one two empty ⊢
  obtain ⟨_, _, is_⟩ := top_inv (at_spot going_ (by omega) (by omega) one).2
  obtain ⟨_, _, _⟩ := top_inv (at_spot going_ (by omega) (by omega) two).2
  refine writes_brings takes (more_left made last) (.inl (by omega)) ((top_at (by omega) (by omega)).trans ?_) (by omega) fun _ _ => first_going going_ (.inl rfl) here
  have place : (-1 - (x + 0 - 1)).toNat = (-1 - (x + 0)).toNat + 1 := by omega
  rw [now_brings problem takes, is_, place, digitOf, digitOf, Nat.pow_succ, Nat.mul_comm _ 10, ← Nat.div_div_eq_div_mul]
  have := next_lt (problem := problem) (stage problem (turn + 1))
  rw [show (10 * now_ problem turn + next problem (stage problem (turn + 1))) / 10 = now_ problem turn by omega]

theorem moveDivisor_right {value : Nat} : Right (problem := problem) [((0, 0), some going), ((0, -2), some (digit value))] (1, 5) (digit value) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, takes, last⟩ := of_going at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨_, _, is_⟩ := bottom_inv (at_spot going_ (by omega) (by omega) one).2
  refine writes_brings takes (more_left made last) (.inr (by omega)) ((bottom_at (by omega) (by omega)).trans ?_) (by omega) (by omega)
  rw [is_]; congr 3; omega

theorem moveFront_right : Right (problem := problem) [((0, 0), some going), ((-1, -2), some front)] (0, 5) (front) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, _, _, takes, last⟩ := of_going at_
  simp only [shift_spot] at one empty ⊢
  obtain ⟨is_, _⟩ := of_front (at_spot going_ (by omega) (by omega) one).2
  refine writes_brings takes (more_left made last) (.inr (by omega)) ?_ (by omega) (by omega)
  rw [show x + 0 - 1 = -problem.places - 2 by omega]; exact front_at

/-- What a rule that looks along a row or a column is allowed to do. -/
theorem along_fits {page : Page Mark} (question : page.at = shown problem) {sees : List (Path × Option Mark)} {target : Path} {mark first : Mark} (rooted : ([], some first) ∈ sees)
    (right : ∀ now : Page Mark, Going problem now.at → ∀ place, (∀ look ∈ sees, look.1.mark now place = look.2) → now.at (target.to now place) = none →
      finished problem (target.to now place) = some mark ∧ ∀ other, needs problem (target.to now place) other → now.at other ≠ none) :
    (along sees target mark).Fits page (finished problem) (needs problem) := by
  intro now going_ act can
  obtain ⟨place, seen, empty, rfl⟩ := (along_acts rooted).mp can
  rw [question] at going_
  have := right now going_ place seen empty
  exact ⟨_, _, rfl, empty, this⟩

theorem line_at {site : Site} (here : finished problem site = some line) : site.2 = -1 ∧ 0 ≤ site.1 ∧ site.1 < problem.places := by
  obtain ⟨x, y⟩ := site
  by_cases high : y < 2
  · rw [finished_head problem high] at here
    unfold head at here
    repeat' split at here
    all_goals first | (exact ⟨by assumption, by omega, by omega⟩) | cases here
  · obtain ⟨turn, x, y, same, low, high⟩ := spot_of problem (site := (x, y)) (by simpa using high)
    rw [same] at here
    have made := made_of problem low high (x := x) (fun none_ => by rw [none_] at here; cases here)
    rw [finished_spot problem made low high] at here
    simp only [frame] at here
    repeat' split at here
    all_goals first | cases here | exact (sub_only here).elim

theorem rest_at {site : Site} (here : finished problem site = some Mark.rest) : site = ((problem.places : Int), -1) := by
  obtain ⟨x, y⟩ := site
  by_cases high : y < 2
  · rw [finished_head problem high] at here
    unfold head at here
    repeat' split at here
    all_goals first | (ext <;> simp only <;> omega) | cases here
  · obtain ⟨turn, x, y, same, low, high⟩ := spot_of problem (site := (x, y)) (by simpa using high)
    rw [same] at here
    have made := made_of problem low high (x := x) (fun none_ => by rw [none_] at here; cases here)
    rw [finished_spot problem made low high] at here
    simp only [frame] at here
    repeat' split at here
    all_goals first | cases here | exact (sub_only here).elim

/-- Looking up to a line over the dividend. -/
theorem up_line {now : Page Mark} (going_ : Going problem now.at) {x y : Int} (seen : up.mark now (x, y) = some line) :
    (Goes.last .up).to now (x, y) = some (x, -1) ∧ 0 ≤ x ∧ x < problem.places := by
  obtain ⟨site, found, here⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨top, _, rfl, _⟩ := up_last.mp found
  obtain ⟨rfl, one, two⟩ := line_at (going_.right _ _ here)
  exact ⟨found, one, two⟩

theorem up_rest {now : Page Mark} (going_ : Going problem now.at) {x y : Int} (seen : up.mark now (x, y) = some Mark.rest) : x = problem.places := by
  obtain ⟨site, found, here⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨top, _, rfl, _⟩ := up_last.mp found
  have := rest_at (going_.right _ _ here)
  simp only [Prod.mk.injEq] at this; exact this.1

/-- Everything that the rules for bringing down a digit see at first: a count, and that the divisor doesn't fit. -/
theorem no_fit {now : Page Mark} (going_ : Going problem now.at) {place : Site} {value : Nat} (here : Path.mark now place [] = some (count value)) (note : noteAt.mark now place = some (noted .lt)) :
    ∃ turn, place = spot problem turn 0 1 ∧ Made problem turn ∧ ¬ Takes_ problem turn ∧ value = taken problem turn ∧ now.at (spot problem turn 0 1) ≠ none ∧ now.at (spot problem turn (-1) 2) = some (noted .lt) := by
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, rfl, is_⟩ := of_count at_
  have note : now.at (spot problem turn (-1) 2) = some (noted .lt) := (congrArg now.at (shift_spot problem (turn := turn) (x := 0) (y := 1) (-1, 1))).symm.trans note
  refine ⟨turn, rfl, made, fun takes => ?_, is_, fun none_ => ?_, note⟩
  · obtain ⟨_, _, _, less⟩ := of_noted (at_spot going_ (by omega) (by omega) note).2
    have := Nat.compare_eq_lt.mp less.symm
    simp only [Takes_] at takes; simp at this; omega
  · cases none_.symm.trans here

variable {page : Page Mark} (question : page.at = shown problem)
include question

theorem quotientDigit_fits (value : Nat) : (quotientDigit value).Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := count value) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, note, top⟩ := seen
  obtain ⟨turn, rfl, made, takes, rfl, there, note⟩ := no_fit going_ here note
  obtain ⟨found, _, few⟩ := up_line going_ (x := stage problem turn) (y := 6 + 7 * turn) (by
    rw [← top]; simp only [Path.mark, Goes.to, Option.getD_some, spot, Side.value]; congr 3 <;> omega)
  have at_ : (upLeft ++ [above]).to now (spot problem turn 0 1) = ((stage problem turn : Int), -2) := by
    simp only [List.cons_append, List.nil_append, Path.to]
    rw [show ((Goes.beside Side.back Side.level).to now (spot problem turn 0 1)).getD (spot problem turn 0 1) = ((stage problem turn : Int), 6 + 7 * (turn : Int)) by
      simp only [Goes.to, Option.getD_some, spot, Side.value, Prod.mk.injEq]; omega, found]
    rfl
  rw [at_]
  refine ⟨?_, fun other need => ?_⟩
  · rw [finished_head problem (by omega)]
    simp only [head]; rw [ite_eq_left ⟨by omega, few⟩, (stops problem takes).1]; simp
  · rcases needs_head problem (by omega) need with ⟨_, some_, _, need⟩ | ⟨bad, _⟩
    · exact brought going_ made (by omega) there (fun x one two => noted_digits going_ note one (by omega) (.inl rfl)) (by simpa using need)
    · omega

theorem bringDown_fits (value new : Nat) : (bringDown value new).Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := count value) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, note, top, digit_⟩ := seen
  obtain ⟨turn, rfl, made, takes, rfl, there, note⟩ := no_fit going_ here note
  obtain ⟨found, _, few⟩ := up_line going_ top
  rw [Path.to_far now (path := walk 6 (0, 6)) (far := (0, 6)) (walk_far rfl), shift_spot]
  refine writes_brings takes (by omega) (.inl (by omega)) ((top_at (by omega) (by omega)).trans ?_) (by omega) (by omega)
  have digit_ : now.at ((stage problem (turn + 1) : Int), 0) = some (digit new) := by
    rw [← digit_, (next_brings problem takes).1]
    simp only [List.cons_append, List.nil_append, Path.mark]
    rw [show (Goes.last .up).to now (spot problem turn 0 1) = _ from found]
    simp [Goes.to, Side.value]
  have is_ := going_.right _ _ digit_
  rw [finished_head problem (by omega)] at is_
  simp only [head] at is_
  rw [ite_eq_left (by rw [(next_brings problem takes).1]; omega)] at is_
  simp at is_
  rw [now_brings problem takes, ← is_]
  have := next_lt (problem := problem) (stage problem (turn + 1))
  simp [digitOf]; omega

theorem countAgain_fits (value : Nat) : (countAgain value).Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := count value) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, note, top⟩ := seen
  obtain ⟨turn, rfl, made, takes, rfl, there, note⟩ := no_fit going_ here note
  obtain ⟨found, _, few⟩ := up_line going_ top
  rw [Path.to_far now (path := walk 7 (1, 7)) (far := (1, 7)) (walk_far rfl), shift_spot]
  exact writes_brings takes (by omega) (.inr (by omega)) (count_at.trans (by rw [(next_brings problem takes).2])) (by omega) (by omega)

theorem goOn_fits (value : Nat) : (goOn value).Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := count value) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, note, top⟩ := seen
  obtain ⟨turn, rfl, made, takes, rfl, there, note⟩ := no_fit going_ here note
  obtain ⟨found, _, few⟩ := up_line going_ top
  rw [Path.to_far now (path := walk 2 (-1, 2)) (far := (-1, 2)) (walk_far rfl), shift_spot]
  refine writes made (by omega) (by omega) ((note_at takes (by omega) (by omega)).trans (by rw [ite_eq_right (by omega)])) ?_ (by omega)
  rintro other (need | need | need | need | need | need)
  all_goals first | omega | exact absurd need.1 takes

theorem finish_fits (value : Nat) : (finish value).Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := count value) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, note, top⟩ := seen
  obtain ⟨turn, rfl, made, takes, rfl, there, note⟩ := no_fit going_ here note
  have last := up_rest going_ top
  rw [Path.to_far now (path := walk 2 (-1, 2)) (far := (-1, 2)) (walk_far rfl), shift_spot]
  refine writes made (by omega) (by omega) ((note_at takes (by omega) (by omega)).trans (by rw [ite_eq_left (by omega)])) ?_ (by omega)
  rintro other (need | need | need | need | need | need)
  all_goals first | omega | exact absurd need.1 takes

theorem writeRest_fits (value : Nat) : (writeRest value).Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := finishing) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, digit_, top⟩ := seen
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := inner_at going_ here trivial
  obtain ⟨rfl, left_, right_, takes, last⟩ := of_finishing at_
  rw [Path.mark_far now (path := walk 3 (0, -3)) (far := (0, -3)) (walk_far rfl), shift_spot] at digit_
  obtain ⟨_, _, is_⟩ := top_inv (at_spot going_ (by omega) (by omega) digit_).2
  have where_ : spot problem turn x 3 = ((problem.places : Int) + x, 8 + 7 * (turn : Int)) := by simp only [spot, Prod.mk.injEq]; omega
  rw [where_] at top ⊢
  cases found : (Goes.last .up).to now ((problem.places : Int) + x, 8 + 7 * (turn : Int)) with
  | none =>
    simp only [List.cons_append, List.nil_append, Path.mark, found, Option.getD_none] at top
    have := line_at (going_.right _ _ (by simpa [below, Goes.to] using top))
    simp [Side.value] at this; omega
  | some site =>
    obtain ⟨high, _, rfl, there, _⟩ := up_last.mp found
    simp only [List.cons_append, List.nil_append, Path.mark, Path.to, found, Option.getD_some] at top ⊢
    have := line_at (going_.right _ _ (by simpa [below, Goes.to] using top))
    simp only [Side.value, Goes.to, Option.getD_some] at this ⊢
    obtain rfl : high = -2 := by omega
    refine ⟨?_, fun other need => ?_⟩
    · rw [finished_head problem (by omega)]
      simp only [head]; rw [ite_eq_left (by omega), ite_eq_left (by omega), is_, (stops problem takes).2, last, rest_all]
      congr 3; omega
    · rcases needs_head problem (by omega) need with ⟨bad, _⟩ | ⟨_, _, _, rfl⟩
      · omega
      · simpa using there

omit question in
theorem note_inv {x y : Int} {mark : Mark} (here : finished problem (x, y) = some mark) (is_ : mark = starting ∨ mark = closing) :
    y = 1 ∧ (mark = starting ∧ -problem.places < x ∧ x ≤ 0 ∨ mark = closing ∧ x = -problem.places) := by
  have := places_pos problem
  by_cases high : y < 2
  · rw [finished_head problem high] at here
    unfold head at here
    repeat' split at here
    all_goals first | (exfalso; cases here; simp at is_; done) | cases here
    · exact ⟨by omega, .inl ⟨rfl, by omega, by omega⟩⟩
    · exact ⟨by omega, .inl ⟨rfl, by omega, by omega⟩⟩
    · exact ⟨by omega, .inr ⟨rfl, by omega⟩⟩
  · exfalso
    obtain ⟨turn, x, y, same, low, high⟩ := spot_of problem (site := (x, y)) (by simpa using high)
    rw [same] at here
    have made := made_of problem low high (x := x) (fun none_ => by rw [none_] at here; cases here)
    rw [finished_spot problem made low high] at here
    simp only [frame] at here
    repeat' split at here
    all_goals first | cases here | skip
    all_goals first | (simp at is_; done) | (rcases is_ with rfl | rfl <;> exact (sub_only here).elim)

omit question in
theorem spot_zero (x y : Int) : (x, y) = spot problem 0 (x - 1) (y - 5) := by
  have : stage problem 0 = 0 := rfl
  simp only [spot, this, Prod.mk.injEq]; omega

omit question in
theorem made_zero : Made problem 0 := places_pos problem

omit question in
theorem now_zero : now_ problem 0 = next problem 0 := by
  have := now_split problem 0
  have one : stage problem 0 = 0 := rfl
  have two : taken problem 0 = 0 := rfl
  rw [one, two] at this; simpa [whole, rest] using this

omit question in
/-- The marks of the first attempt that are written from the notes. -/
theorem writes_first {now : Site → Option Mark} {x y : Int} {mark : Mark} (row : y = 5 ∧ x ≠ 1 ∨ y = 6) (is_ : frame problem 0 (x - 1) (y - 5) = some mark)
    (closed : y = 6 → x = -problem.places → now (-(problem.places : Int), 1) ≠ none) :
    finished problem (x, y) = some mark ∧ ∀ other, needs problem (x, y) other → now other ≠ none := by
  rw [spot_zero (problem := problem) x y]
  refine ⟨(finished_spot problem made_zero (by omega) (by omega)).trans is_, fun other need => ?_⟩
  rcases needs_spot problem (by omega) (by omega) need with (need | need | ⟨_, _, _, bad, _⟩ | ⟨_, _, _, _, bad, _⟩ | need | need) | ⟨_, _, _, rfl⟩
  · omega
  · omega
  · exact absurd bad (Nat.lt_irrefl 0)
  · cases bad
  · omega
  · omega
  · exact closed (by omega) (by omega)

omit question in
theorem dividend_at {x : Int} {value : Nat} (low : x ≤ 0) (here : finished problem (x, 0) = some (digit value)) : x = 0 ∧ value = next problem 0 := by
  rw [finished_head problem (by omega)] at here
  unfold head at here
  split at here
  · obtain rfl : x = 0 := by omega
    simp at here; exact ⟨rfl, here.symm⟩
  · simp at here

theorem begin_fits : begin_.Fits page (finished problem) (needs problem) := by
  refine along_fits question (first := Mark.rest) (by simp) ?_
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
  obtain ⟨here, left_⟩ := seen
  obtain rfl := rest_at (going_.right _ _ here)
  obtain ⟨site, found, line_⟩ := Option.bind_eq_some_iff.mp left_
  obtain ⟨x, y⟩ := site
  obtain ⟨rfl, _, _⟩ := line_at (going_.right _ _ line_)
  obtain ⟨far, at_, most⟩ := last_far found
  have pos := places_pos problem
  have first : now.at ((0 : Int), (-1 : Int)) ≠ none := by
    rw [going_.kept _ line (by unfold shown; rw [ite_eq_left (by omega), finished_head problem (by omega)]; simp [head, pos])]; simp
  have := most _ first problem.places (by simp [Line.along]; omega)
  simp only [Line.along] at at_; split at at_ <;> simp at at_
  obtain rfl : x = 0 := by simp only at *; omega
  have to_ : Path.to now ((problem.places : Int), -1) [.last .left, below, below] = (0, 1) := by
    rw [Path.to, found]; rfl
  rw [to_]
  refine ⟨?_, fun other need => ?_⟩
  · rw [finished_head problem (by omega)]; simp [head, pos]
  · have := needs_head problem (by omega) need; omega

omit question

theorem firstDigit_right {value : Nat} : Right (problem := problem) [((0, 0), some starting), ((0, -1), some (digit value))] (0, 4) (digit value) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨here, one⟩ := seen
  obtain ⟨rfl, ⟨_, left_, right_⟩ | ⟨bad, _⟩⟩ := note_inv (going_.right _ _ here) (.inl rfl)
  rotate_left
  · cases bad
  simp only [shift, Int.add_zero] at one empty ⊢
  obtain ⟨rfl, rfl⟩ := dividend_at right_ (going_.right _ _ one)
  refine writes_first (.inl (by omega)) ((top_at (by omega) (by omega)).trans ?_) (by omega)
  have := next_lt (problem := problem) 0
  simp [now_zero, digitOf]; omega

theorem firstCount_right {value : Nat} : Right (problem := problem) [((0, 0), some starting), ((0, -1), some (digit value))] (1, 5) (count 0) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨here, one⟩ := seen
  obtain ⟨rfl, ⟨_, left_, right_⟩ | ⟨bad, _⟩⟩ := note_inv (going_.right _ _ here) (.inl rfl)
  rotate_left
  · cases bad
  simp only [shift, Int.add_zero] at one empty ⊢
  obtain ⟨rfl, rfl⟩ := dividend_at right_ (going_.right _ _ one)
  exact writes_first (.inr (by omega)) count_at (by omega)

theorem small_digit {value place : Nat} (small : value < 10) (pos : 0 < place) : digitOf value place = 0 := by
  obtain ⟨before, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have : value < 10 ^ (before + 1) := Nat.lt_of_lt_of_le small (by have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show 1 ≤ before + 1 by omega); simpa using this)
  rw [digitOf, Nat.div_eq_of_lt this]

theorem noDigit_right : Right (problem := problem) [((0, 0), some starting), ((0, -1), none)] (0, 4) (digit 0) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨here, one⟩ := seen
  obtain ⟨rfl, ⟨_, left_, right_⟩ | ⟨bad, _⟩⟩ := note_inv (going_.right _ _ here) (.inl rfl)
  rotate_left
  · cases bad
  simp only [shift, Int.add_zero] at one empty ⊢
  have pos := places_pos problem
  have : x ≠ 0 := by
    rintro rfl
    cases one.symm.trans (going_.kept ((0 : Int), 0) (digit (next problem 0)) (by unfold shown; rw [ite_eq_left (by omega), finished_head problem (by omega)]; simp [head, pos]))
  refine writes_first (.inl (by omega)) ((top_at (by omega) (by omega)).trans ?_) (by omega)
  rw [now_zero, small_digit (next_lt 0) (by omega)]

theorem startNext_right {value : Nat} : Right (problem := problem) [((0, 0), some starting), ((-1, 5), some (digit value))] (-1, 0) (starting) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨here, one⟩ := seen
  obtain ⟨rfl, ⟨_, left_, right_⟩ | ⟨bad, _⟩⟩ := note_inv (going_.right _ _ here) (.inl rfl)
  rotate_left
  · cases bad
  simp only [shift, Int.add_zero] at one empty ⊢
  have one_ := going_.right _ _ one
  rw [spot_zero (problem := problem), finished_spot problem made_zero (by omega) (by omega)] at one_
  obtain ⟨far, _, _⟩ := bottom_inv one_
  have : x + -1 ≠ -problem.places := fun same => by
    rw [same] at one empty
    exact need_there going_ (site := (-(problem.places : Int), 6)) (by rw [show ((6 : Int)) = 1 + 5 from rfl, one]; simp)
      (by unfold shown; exact ite_eq_right (by simp only; omega)) (.inr (.inr (.inr ⟨rfl, rfl⟩))) empty
  refine ⟨?_, fun other need => ?_⟩
  · rw [finished_head problem (by omega)]
    simp only [head]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ite_eq_left ⟨trivial, by omega, by omega⟩
  · have := needs_head problem (by omega) need; omega

theorem startLast_right : Right (problem := problem) [((0, 0), some starting), ((-1, 5), none)] (-1, 0) (closing) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨here, one⟩ := seen
  obtain ⟨rfl, ⟨_, left_, right_⟩ | ⟨bad, _⟩⟩ := note_inv (going_.right _ _ here) (.inl rfl)
  rotate_left
  · cases bad
  simp only [shift, Int.add_zero] at one empty ⊢
  have : ¬ -problem.places < x + -1 := fun inside => by
    have at_ : finished problem (x + -1, 1 + 5) = some (digit (digitOf problem.divisor (-1 - (x + -1 - 1)).toNat)) := by
      rw [spot_zero (problem := problem) (x + -1) (1 + 5), finished_spot problem made_zero (by omega) (by omega)]
      exact bottom_at (x := x + -1 - 1) (by omega) (by omega)
    cases one.symm.trans (going_.kept _ _ ((ite_eq_left (.inr (.inr ⟨rfl, inside, by simp only; omega⟩))).trans at_))
  refine ⟨?_, fun other need => ?_⟩
  · rw [finished_head problem (by omega)]
    simp only [head]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact ite_eq_left ⟨trivial, by omega⟩
  · have := needs_head problem (by omega) need; omega

theorem closeTop_right : Right (problem := problem) [((0, 0), some closing)] (0, 4) (digit 0) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨rfl, ⟨bad, _⟩ | ⟨_, rfl⟩⟩ := note_inv (going_.right _ _ seen) (.inr rfl)
  · cases bad
  simp only [shift, Int.add_zero] at seen empty ⊢
  have pos := places_pos problem
  refine writes_first (.inl (by omega)) ((top_at (by omega) (by omega)).trans ?_) (by omega)
  rw [now_zero, small_digit (next_lt 0) (by omega)]

theorem closeBottom_right : Right (problem := problem) [((0, 0), some closing)] (0, 5) (digit 0) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨rfl, ⟨bad, _⟩ | ⟨_, rfl⟩⟩ := note_inv (going_.right _ _ seen) (.inr rfl)
  · cases bad
  simp only [shift, Int.add_zero] at seen empty ⊢
  have pos := places_pos problem
  refine writes_first (.inr (by omega)) ((bottom_at (by omega) (by omega)).trans ?_) fun _ _ => by simp [seen]
  rw [show (-1 - (-(problem.places : Int) - 1)).toNat = problem.places by omega, digitOf, Nat.div_eq_of_lt (divisor_lt problem)]

theorem closeFront_right : Right (problem := problem) [((0, 0), some closing)] (-1, 5) (front) := by
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, shift_zero] at seen
  obtain ⟨x, y⟩ := place
  obtain ⟨rfl, ⟨bad, _⟩ | ⟨_, rfl⟩⟩ := note_inv (going_.right _ _ seen) (.inr rfl)
  · cases bad
  simp only [shift] at seen empty ⊢
  refine writes_first (.inr (by omega)) ?_ (by omega)
  rw [show -(problem.places : Int) + -1 - 1 = -problem.places - 2 by omega]; exact front_at

/-! The rules for subtraction, as they are. -/

/-- The marks that only a subtraction has. -/
def Own : Mark → Prop
  | minus | lent _ | left _ | nine | now _ => True
  | _ => False

/-- The squares of an attempt that belong to the subtraction. Those with the notes for comparing, the count and the mark in front don't. -/
def Region (problem : Problem) (site : Site) : Prop :=
  -problem.places - 2 ≤ site.1 ∧ (site.1 < 0 ∨ site = (0, 0)) ∧ -3 ≤ site.2 ∧ site.2 ≤ 3 ∧ site.2 ≠ 2 ∧ ¬ (site.1 = -problem.places - 2 ∧ site.2 = 1)

abbrev Taking (problem : Problem) := {turn : Nat // Made problem turn ∧ Takes_ problem turn}

/-- The subtraction of an attempt, as a piece of the page. -/
def piece (turn : Taking problem) : Piece Mark where
  corner := spot problem turn.val 0 0
  region := Region problem
  shown := (Subtracting.page (taking problem turn.val turn.property.2)).at
  final := Subtracting.finished (taking problem turn.val turn.property.2)
  needs _ _ := False

theorem corner_shift {turn : Nat} (x y : Int) : shift (spot problem turn 0 0) (x, y) = spot problem turn x y := by rw [shift_spot]; simp

theorem frame_region {turn : Nat} (takes : Takes_ problem turn) {x y : Int} (region : Region problem (x, y)) : frame problem turn x y = Subtracting.finished (taking problem turn takes) (x, y) := by
  obtain ⟨_, two, _, _, five, six⟩ := region
  simp only [Prod.mk.injEq] at *
  simp only [frame]
  rw [ite_eq_right (by omega), ite_eq_right six, ite_eq_right five, dite_eq_left takes]

theorem region_whole {turn : Nat} {takes : Takes_ problem turn} {site : Site} (there : Subtracting.finished (taking problem turn takes) site ≠ none) : Region problem site := by
  obtain ⟨x, y⟩ := site
  have size_ : Subtracting.size (taking problem turn takes) = problem.places + 1 := rfl
  simp only [Subtracting.finished, Subtracting.cell] at there
  simp only [Region, Prod.mk.injEq]
  repeat' split at there
  all_goals first | exact absurd rfl there | skip
  all_goals simp only [Prod.mk.injEq] at *; omega

theorem question_shown {turn : Nat} {takes : Takes_ problem turn} {x y : Int} (there : (Subtracting.page (taking problem turn takes)).at (x, y) ≠ none) :
    (x = 0 ∧ y = 0) ∨ (-problem.places - 2 < x ∧ x < 0 ∧ (y = 0 ∨ y = 1)) := by
  by_cases right : 0 ≤ x
  · rw [Subtracting.page_right _ _ _ right] at there
    simp only [Subtracting.finished] at there
    split at there
    · rename_i same; simp only [Prod.mk.injEq] at same; exact .inl same
    · exact absurd rfl there
  · rw [Subtracting.site_of (by omega) y, Subtracting.given_at] at there
    split at there
    · rename_i few; simp only [Subtracting.size, taking] at few; exact .inr ⟨by omega, by omega, few.2⟩
    · exact absurd rfl there

theorem subtraction_within (turn : Taking problem) : (piece turn).Within Own (shown problem) (finished problem) (needs problem) where
  alike := by
    rintro ⟨x, y⟩ region
    obtain ⟨turn, made, takes⟩ := turn
    simp only [piece, corner_shift]
    rw [finished_spot problem made region.2.2.1 region.2.2.2.1]; exact frame_region takes region
  whole _ := region_whole
  start site mark there := by
    obtain ⟨x, y⟩ := site
    exact (Subtracting.all_fill _).start _ _ there
  needed _ _ := False.elim
  started := by
    rintro now going_ ⟨x, y⟩ mark region here own ⟨x', y'⟩ there
    obtain ⟨turn, made, takes⟩ := turn
    simp only [piece, corner_shift] at here there ⊢
    obtain ⟨_, at_⟩ := at_spot going_ region.2.2.1 region.2.2.2.1 here
    have there := question_shown there
    have row : (x = 0 ∧ y = 0 ∧ mark = minus) ∨ x < 0 ∧ (y = -1 ∨ y = -2 ∨ y = -3) := by
      rw [frame_region takes region] at at_
      cases mark <;> simp only [Own] at own
      · have := Subtracting.of_minus at_; exact .inl ⟨this.1, this.2, rfl⟩
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_lent at_; right; omega
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_left at_; right; omega
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_nine at_; right; omega
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_now at_; right; omega
    rcases row with ⟨rfl, rfl, rfl⟩ | ⟨left_, row⟩
    · rcases there with ⟨rfl, rfl⟩ | ⟨one, two, row⟩
      · simp [here]
      · exact minus_digits going_ here one two row
    · refine need_there going_ (by simp [here]) (shown_spot (by omega) (by omega)) (.inl ⟨turn, x, y, rfl, by omega, by omega, made, .inr (.inr (.inr (.inr (.inr ⟨takes, left_, by omega, ?_⟩))))⟩)
      rcases there with ⟨rfl, rfl⟩ | ⟨one, two, row⟩
      · exact .inl rfl
      · exact .inr ⟨x', y', rfl, one, by omega, row⟩
  same := by
    rintro ⟨x, y⟩ region blank
    obtain ⟨turn, made, takes⟩ := turn
    simp only [piece, corner_shift] at blank ⊢
    obtain ⟨_, two, three, four, five, six⟩ := region
    simp only [Prod.mk.injEq] at *
    have inner : ∀ {x' y' : Int}, (x' = 0 ∧ y' = 0) ∨ (-problem.places - 2 < x' ∧ x' < 0 ∧ (y' = 0 ∨ y' = 1)) → (Subtracting.page (taking problem turn takes)).at (x', y') ≠ none := by
      rintro x' y' (⟨rfl, rfl⟩ | ⟨one, two, row⟩)
      · rw [Subtracting.page_right _ _ _ (Int.le_refl 0)]; simp [Subtracting.finished]
      · rw [Subtracting.site_of two y', Subtracting.given_at, ite_eq_left ⟨by simp only [Subtracting.size, taking]; omega, row⟩]
        simp only [Subtracting.cell, Subtracting.size, taking]
        rcases row with rfl | rfl
        · simp; omega
        · simp; omega
    refine ⟨⟨shown_spot ⟨three, four⟩ fun ⟨_, row, low, high⟩ => inner (.inr ⟨by omega, high, .inr row⟩) blank, fun _ => False.elim⟩, fun other need => ?_⟩
    have got := needs_spot problem three four need
    clear need
    have found : other = spot problem turn 0 0 ∨ Digits problem turn (-1) other := by
      rcases got with (⟨rfl, rfl, need⟩ | need | need | ⟨rfl, _⟩ | ⟨rfl, _, not_, _⟩ | ⟨_, _, _, need⟩) | ⟨_, rfl, rfl, _⟩
      · exact .inr need
      · omega
      · omega
      · exact absurd blank (inner (by omega))
      · exact absurd takes not_
      · exact need
      · exact absurd blank (inner (by omega))
    rcases found with rfl | ⟨x', y', rfl, one, two, row⟩
    · exact ⟨(0, 0), (corner_shift _ _).symm, .inr (inner (.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨(x', y'), (corner_shift _ _).symm, .inr (inner (.inr ⟨one, by omega, row⟩))⟩

theorem own_only {site : Site} {mark : Mark} (here : finished problem site = some mark) (own : Own mark) : ∃ (turn : Taking problem) (far : Site), site = shift (piece turn).corner far ∧ (piece turn).region far := by
  obtain ⟨turn, x, y, rfl, low, high, made, at_⟩ := of_inner problem here (by cases mark <;> first | exact own.elim | trivial)
  have takes : Takes_ problem turn := by
    refine Classical.byContradiction fun not_ => ?_
    simp only [frame] at at_
    repeat' split at at_
    all_goals first | cases at_ | contradiction | skip
    all_goals first | exact own | contradiction
  refine ⟨⟨turn, made, takes⟩, (x, y), (corner_shift _ _).symm, ?_⟩
  simp only [frame] at at_
  repeat' split at at_
  all_goals first | (cases at_; exact own.elim) | cases at_ | exact region_whole (takes := takes) (by simp [at_]) | contradiction

/-- Nothing about subtraction is proved again here. The rules only have to stay on their squares. -/
theorem subtracting_right {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (rule : Subtracting.Rule (see sees target mark)) : Right (problem := problem) sees target mark := by
  refine Belongs.inside (piece := piece) subtraction_within (fun _ _ => own_only) ?_ fun turn => .of_final fun place seen blank _ => ?_
  · have few : ∀ {turn : Taking problem} {place : Site} {mark : Mark}, (piece turn).final place = some mark → Own mark →
        place = (0, 0) ∧ mark = minus ∨ place.1 < 0 ∧ -problem.places - 2 ≤ place.1 ∧ (place.2 = -1 ∧ (∃ value, mark = lent value) ∨ place.2 = -2 ∧ -problem.places - 2 < place.1 ∧ (mark = nine ∨ ∃ value, mark = left value) ∨
          place.2 = -3 ∧ -problem.places - 2 < place.1 ∧ ∃ value, mark = now value) := by
      rintro turn ⟨x, y⟩ mark here own
      simp only [piece] at here
      have size_ : Subtracting.size (taking problem turn.val turn.property.2) = problem.places + 1 := rfl
      cases mark <;> simp only [Own] at own
      · obtain ⟨rfl, rfl⟩ := Subtracting.of_minus here; exact .inl ⟨rfl, rfl⟩
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_lent here; right; exact ⟨by simp only; omega, by simp only; omega, .inl ⟨rfl, _, rfl⟩⟩
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_left here; right; exact ⟨by simp only; omega, by simp only; omega, .inr (.inl ⟨rfl, by simp only; omega, .inr ⟨_, rfl⟩⟩)⟩
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_nine here; right; exact ⟨by simp only; omega, by simp only; omega, .inr (.inl ⟨rfl, by simp only; omega, .inl rfl⟩)⟩
      · obtain ⟨_, rfl, rfl, _⟩ := Subtracting.of_now here; right; exact ⟨by simp only; omega, by simp only; omega, .inr (.inr ⟨rfl, by simp only; omega, _, rfl⟩)⟩
    rcases rule with same | ⟨_, same⟩ | ⟨_, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ <;>
      obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;> clear same
    all_goals first
      | refine ⟨(0, 0), _, .head _, trivial, ?_⟩
      | refine ⟨(0, -1), _, .tail _ (.head _), trivial, ?_⟩
    all_goals
      rintro turn ⟨x, y⟩ region here
      have := few here trivial
      simp [shift, piece, Region] at this region ⊢
      omega
  · have some_ : ∀ look ∈ sees, look.2 ≠ none := by
      rcases rule with same | ⟨_, same⟩ | ⟨_, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ <;> obtain ⟨rfl, _, _⟩ := see_inj.mp same <;> simp
    refine (Subtracting.fit rule (place := place) fun look there => ?_).1
    obtain ⟨far, mark⟩ := look
    cases mark with
    | none => exact absurd rfl (some_ _ there)
    | some mark => exact seen _ _ there

/-! All the rules together. -/

/-- Where a rule for subtracting may be used is decided by the rules of long division, so nothing is added to them. -/
def all : List (Step Mark) := dividing ++ Subtracting.inSteps

include question in
theorem all_fit : ∀ step ∈ all, step.Fits page (finished problem) (needs problem) := by
  have use : ∀ {sees target mark}, Right (problem := problem) sees target mark → Rooted sees → (see sees target mark).Fits page (finished problem) (needs problem) :=
    fun right rooted => Belongs.fits (by rw [question]; exact right) rooted
  intro step member
  rcases List.mem_append.mp member with member | member
  · simp only [dividing, comparing, takingAway, bringingDown, finishingUp, beginning, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at member
    rcases member with (((⟨_, _, _, _, rfl | rfl | rfl | rfl⟩ | (⟨_, _, rfl | rfl | rfl⟩ | rfl | ⟨_, _, _, _, rfl | rfl⟩)) |
      (rfl | ⟨_, _, rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl | rfl⟩⟩)) | ⟨_, _, rfl | rfl | rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩)
    · exact use compareFirst_right ⟨_, .head _⟩
    · exact use compareNext_right ⟨_, .head _⟩
    · exact use compareNext_right ⟨_, .head _⟩
    · exact use compareNext_right ⟨_, .head _⟩
    · exact use (itFits_right (by decide)) ⟨_, .head _⟩
    · exact use (itFits_right (by decide)) ⟨_, .head _⟩
    · exact use oneMore_right ⟨_, .head _⟩
    · exact use sameFront_right ⟨_, .head _⟩
    · exact use difference_right ⟨_, .head _⟩
    · exact use sameDivisor_right ⟨_, .head _⟩
    · exact use moveFront_right ⟨_, .head _⟩
    · exact quotientDigit_fits question _
    · exact countAgain_fits question _
    · exact goOn_fits question _
    · exact use sweepGoing_right ⟨_, .head _⟩
    · exact use moveDivisor_right ⟨_, .head _⟩
    · exact bringDown_fits question _ _
    · exact use keepRest_right ⟨_, .head _⟩
    · exact finish_fits question _
    · exact use sweepFinishing_right ⟨_, .head _⟩
    · exact writeRest_fits question _
    · exact begin_fits question
    · exact use noDigit_right ⟨_, .head _⟩
    · exact use startLast_right ⟨_, .head _⟩
    · exact use closeTop_right ⟨_, .head _⟩
    · exact use closeBottom_right ⟨_, .head _⟩
    · exact use closeFront_right ⟨_, .head _⟩
    · exact use firstDigit_right ⟨_, .head _⟩
    · exact use firstCount_right ⟨_, .head _⟩
    · exact use startNext_right ⟨_, .head _⟩
  · have rule := Subtracting.inSteps_rule step member
    obtain ⟨_, _, _, rfl, rooted⟩ := Subtracting.seeing rule
    exact use (subtracting_right rule) rooted

end Fits

/-! The work never gets stuck. -/

section Goes

variable {problem : Problem} {page : Page Mark}

theorem known_dividing {step : Step Mark} (known : step ∈ dividing) : step ∈ all := List.mem_append_left _ known
theorem known_first {top bottom : Nat} (one : top < 10) (two : bottom < 10) : compareFirst top bottom ∈ all :=
  known_dividing (by simp only [dividing, List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨top, List.mem_range.mpr one, List.mem_flatMap.mpr ⟨bottom, List.mem_range.mpr two, .head _⟩⟩)))))
theorem known_next (which : Ordering) {top bottom : Nat} (one : top < 10) (two : bottom < 10) : compareNext which top bottom ∈ all :=
  known_dividing (by
    simp only [dividing, List.mem_append]
    refine .inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨top, List.mem_range.mpr one, List.mem_flatMap.mpr ⟨bottom, List.mem_range.mpr two, .tail _ ?_⟩⟩))))
    exact List.mem_map.mpr ⟨which, by cases which <;> simp, rfl⟩)
theorem known_taking {step : Step Mark} (known : step ∈ takingAway) : step ∈ all := known_dividing (by simp only [dividing, List.mem_append]; exact .inl (.inl (.inl (.inr known))))
theorem known_bringing {step : Step Mark} (known : step ∈ bringingDown) : step ∈ all := known_dividing (by simp only [dividing, List.mem_append]; exact .inl (.inl (.inr known)))
theorem known_finishing {step : Step Mark} (known : step ∈ finishingUp) : step ∈ all := known_dividing (by simp only [dividing, List.mem_append]; exact .inl (.inr known))
theorem known_beginning {step : Step Mark} (known : step ∈ beginning) : step ∈ all := known_dividing (by simp only [dividing, List.mem_append]; exact .inr known)
theorem known_count {step : Step Mark} {value : Nat} (few : value < 10) (known : step = itFits value .eq ∨ step = itFits value .gt ∨ step = oneMore value) : step ∈ all :=
  known_taking (List.mem_append_left _ (List.mem_flatMap.mpr ⟨value, List.mem_range.mpr few, by simpa using known⟩))
theorem known_now {step : Step Mark} {from_ value : Nat} (small : from_ < 20) (few : value < 10) (known : step = difference from_ value ∨ step = sameDivisor from_ value) : step ∈ all :=
  known_taking (List.mem_append_right _ (.tail _ (List.mem_flatMap.mpr ⟨from_, List.mem_range.mpr small, List.mem_flatMap.mpr ⟨value, List.mem_range.mpr few, by simpa using known⟩⟩)))
theorem known_value {step : Step Mark} {value : Nat} (few : value < 10)
    (known : step = quotientDigit value ∨ step = countAgain value ∨ step = goOn value ∨ step = sweep going value ∨ step = moveDivisor value) : step ∈ all :=
  known_bringing (.tail _ (List.mem_flatMap.mpr ⟨value, List.mem_range.mpr few, by rcases known with rfl | rfl | rfl | rfl | rfl <;> simp⟩))
theorem known_two {step : Step Mark} {value other : Nat} (few : value < 10) (few' : other < 10) (known : step = bringDown value other ∨ step = keepRest value other) : step ∈ all :=
  known_bringing (.tail _ (List.mem_flatMap.mpr ⟨value, List.mem_range.mpr few, by
    refine .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨other, List.mem_range.mpr few', ?_⟩))))); simpa using known⟩))
theorem known_last {step : Step Mark} {value : Nat} (few : value < 10) (known : step = finish value ∨ step = sweep finishing value ∨ step = writeRest value) : step ∈ all :=
  known_finishing (List.mem_flatMap.mpr ⟨value, List.mem_range.mpr few, by simpa using known⟩)
theorem known_note {step : Step Mark} {value : Nat} (few : value < 10) (known : step = firstDigit value ∨ step = firstCount value ∨ step = startNext value) : step ∈ all :=
  known_beginning (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨value, List.mem_range.mpr few, by simpa using known⟩)))))))

abbrev Can (problem : Problem) (page : Page Mark) : (Site → Prop) → Site → Prop := CanGo all page (finished problem) (needs problem)

/-- A mark that belongs in this square, and that is there. -/
def Has (problem : Problem) (there : Site → Prop) (site : Site) (mark : Mark) : Prop := finished problem site = some mark ∧ there site

theorem sees_can {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} {there : Site → Prop} {site : Site} (known : see sees target mark ∈ all) (place : Site)
    (at_ : shift place target = site) (rooted : Rooted sees) (looks_ : ∀ look ∈ sees, ∃ mark, look.2 = some mark ∧ Has problem there (shift place look.1) mark) : Can problem page there site :=
  Cue.canGo ⟨_, _, _, place, known, rooted, at_, fun look inside => by obtain ⟨mark, is_, here, there⟩ := looks_ look inside; exact ⟨here.trans is_.symm, fun _ => there⟩⟩

/-- The question, and the notes for the first attempt. -/
def Top (problem : Problem) (site : Site) : Prop := shown problem site ≠ none ∨ (site.2 = 1 ∧ finished problem site ≠ none)

/-- A square of an attempt, in a set of squares. -/
def Part (problem : Problem) (which : Nat → Int → Int → Prop) (site : Site) : Prop :=
  ∃ turn x y, site = spot problem turn x y ∧ -3 ≤ y ∧ y ≤ 3 ∧ Made problem turn ∧ frame problem turn x y ≠ none ∧ which turn x y

/-- Everything before this attempt, and its two numbers and count. -/
def Before (problem : Problem) (count : Nat) (site : Site) : Prop := Top problem site ∨ Part problem (fun turn x y => turn < count ∨ turn = count ∧ (y = 0 ∧ x < 0 ∨ y = 1)) site

/-- What is there once an attempt was compared. -/
def Compared (problem : Problem) (count : Nat) (site : Site) : Prop := Top problem site ∨ Part problem (fun turn x y => turn < count ∨ turn = count ∧ (y = 0 ∧ x < 0 ∨ y = 1 ∨ y = 2)) site

/-- Everything up to the end of this attempt. -/
def Through (problem : Problem) (count : Nat) (site : Site) : Prop := Top problem site ∨ Part problem (fun turn _ _ => turn ≤ count) site

theorem has_part {which : Nat → Int → Int → Prop} {there : Site → Prop} (all_ : ∀ site, Part problem which site → there site) {turn : Nat} {x y : Int} {mark : Mark}
    (made : Made problem turn) (low : -3 ≤ y) (high : y ≤ 3) (here : frame problem turn x y = some mark) (inside : which turn x y) : Has problem there (spot problem turn x y) mark :=
  ⟨(finished_spot problem made low high).trans here, all_ _ ⟨turn, x, y, rfl, low, high, made, by simp [here], inside⟩⟩

theorem row_top {turn : Nat} {x : Int} (here : frame problem turn x 0 ≠ none) (left_ : x < 0) : -problem.places - 2 < x := by
  refine Classical.byContradiction fun out => ?_
  by_cases far : x < -problem.places - 2
  · exact here (no_front far (.inl rfl))
  · obtain rfl : x = -problem.places - 2 := by omega
    simp only [frame] at here
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at here
    split at here
    · simp only [Subtracting.finished, Subtracting.cell, Subtracting.size, taking] at here
      have size_ : ¬ (-1 - (-(problem.places : Int) - 2)).toNat < problem.places + 1 := by omega
      simp [size_] at here; omega
    · rw [ite_eq_right (by omega)] at here; exact here rfl

theorem row_bottom {turn : Nat} {x : Int} (here : frame problem turn x 1 ≠ none) : x = 0 ∨ x = -problem.places - 2 ∨ -problem.places - 2 < x ∧ x < 0 := by
  by_cases right : 0 ≤ x
  · by_cases zero : x = 0
    · exact .inl zero
    · exfalso
      simp only [frame] at here
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at here
      split at here
      · simp [Subtracting.finished, right] at here
      · rw [ite_eq_right (by omega)] at here; exact here rfl
  · by_cases far : x < -problem.places - 2
    · exact absurd (no_front far (.inr rfl)) here
    · omega

/-- Some of the finished page's squares are in this list. -/
abbrev Every (problem : Problem) (every : List Site) : Prop := ∀ site, finished problem site ≠ none → site ∈ every

theorem part_some {which : Nat → Int → Int → Prop} {site : Site} (here : Part problem which site) : finished problem site ≠ none := by
  obtain ⟨turn, x, y, rfl, low, high, made, there, _⟩ := here
  rwa [finished_spot problem made low high]

theorem compare_leads {every : List Site} (whole_ : Every problem every) {turn : Nat} (made : Made problem turn) : Leads (Can problem page) (Before problem turn) (Compared problem turn) := by
  refine .of_rank (fun site => (site.1 - stage problem turn + problem.places + 5).toNat) every CanGo.more fun site here => ?_
  rcases here with here | here
  · exact .inl (.inl here)
  obtain ⟨turn', x, y, rfl, low, high, made', there, inside⟩ := id here
  rcases inside with inside | ⟨rfl, inside | inside | rfl⟩
  · exact .inl (.inr ⟨_, _, _, rfl, low, high, made', there, .inl inside⟩)
  · exact .inl (.inr ⟨_, _, _, rfl, low, high, made', there, .inr ⟨rfl, .inl inside⟩⟩)
  · exact .inl (.inr ⟨_, _, _, rfl, low, high, made', there, .inr ⟨rfl, .inr inside⟩⟩)
  refine .inr ⟨whole_ _ (part_some here), ?_⟩
  have range : -problem.places - 2 < x ∧ x < 0 := by
    obtain ⟨mark, there⟩ := Option.ne_none_iff_exists'.mp there
    simp only [frame] at there
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial] at there
    split at there
    · assumption
    · cases there
  let known : Site → Prop := fun other => Before problem turn' other ∨ Compared problem turn' other ∧ (other.1 - stage problem turn' + problem.places + 5).toNat < ((spot problem turn' x 2).1 - stage problem turn' + problem.places + 5).toNat
  have old : ∀ {x y mark}, -3 ≤ y → y ≤ 3 → frame problem turn' x y = some mark → (y = 0 ∧ x < 0 ∨ y = 1) → Has problem known (spot problem turn' x y) mark := fun low high here row =>
    has_part (fun _ here => .inl (.inr here)) made low high here (.inr ⟨rfl, row⟩)
  have ten := fun value place => digit_lt value place
  by_cases first : x = -problem.places - 1
  · refine sees_can (known_first (ten (now_ problem turn') (-1 - x).toNat) (ten problem.divisor (-1 - x).toNat)) (spot problem turn' (x - 1) 1) (by rw [shift_spot]; congr 1; omega) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot]
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩
    · exact old (by omega) (by omega) (by rw [show x - 1 + 0 = -problem.places - 2 by omega]; exact front_at) (.inr rfl)
    · exact old (by omega) (by omega) (by rw [show x - 1 + 1 = x by omega]; exact top_at range.1 range.2) (.inl ⟨rfl, by omega⟩)
    · exact old (by omega) (by omega) (by rw [show x - 1 + 1 = x by omega]; exact bottom_at range.1 range.2) (.inr rfl)
  · refine sees_can (known_next (compare (now_ problem turn' / 10 ^ (-1 - (x - 1)).toNat) (problem.divisor / 10 ^ (-1 - (x - 1)).toNat)) (ten (now_ problem turn') (-1 - x).toNat) (ten problem.divisor (-1 - x).toNat))
      (spot problem turn' (x - 1) 2) (by rw [shift_spot]; congr 1; omega) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot]
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩
    · have is_ := noted_at (problem := problem) (turn := turn') (x := x - 1) (by omega) (by omega)
      rw [show x - 1 + 0 = x - 1 by omega]
      refine ⟨(finished_spot problem made (by omega) (by omega)).trans is_, .inr ⟨.inr ⟨turn', x - 1, 2, rfl, by omega, by omega, made, by simp [is_], .inr ⟨rfl, .inr (.inr rfl)⟩⟩, ?_⟩⟩
      simp only [spot]; omega
    · exact old (by omega) (by omega) (by rw [show x - 1 + 1 = x by omega]; exact top_at range.1 range.2) (.inl ⟨rfl, by omega⟩)
    · exact old (by omega) (by omega) (by rw [show x - 1 + 1 = x by omega]; exact bottom_at range.1 range.2) (.inr rfl)

/-- The subtraction's own order, from its proof on a page of its own. -/
theorem subtraction_leads (sub : Subtracting.Problem) : Leads (Cue Subtracting.inSteps (Subtracting.finished sub)) ((Subtracting.page sub).at · ≠ none) (Subtracting.finished sub · ≠ none) := by
  refine .of_rank Subtracting.rank (Subtracting.blanks sub) (fun _ _ _ => Cue.more) fun site there => ?_
  by_cases blank : (Subtracting.page sub).at site = none
  · have listed := (Subtracting.all_fill sub).listed
    have due := (listed site).mpr ⟨blank, there⟩
    obtain ⟨place, sees, target, mark, same, at_, looks_⟩ := Subtracting.cue due
    have known := Subtracting.all_enough _ due
    rw [same] at known
    obtain ⟨_, _, _, is_, rooted⟩ := Subtracting.seeing (Subtracting.inSteps_rule _ known)
    obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp is_
    refine .inr ⟨due, sees, target, mark, place, known, rooted, at_, fun look inside => ⟨(looks_ look inside).1, fun wants => ?_⟩⟩
    obtain ⟨is_, given_ | ⟨due', less⟩⟩ := looks_ look inside
    · refine .inl ?_
      change (Subtracting.page sub).at _ ≠ none
      rw [Subtracting.page, Page.at_built, ite_eq_left given_, is_]; exact wants
    · exact .inr ⟨((listed _).mp due').2, less⟩
  · exact .inl blank

theorem all_some {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (known : see sees target mark ∈ Subtracting.inSteps) : ∀ look ∈ sees, look.2 ≠ none := by
  rcases Subtracting.inSteps_rule _ known with same | ⟨_, same⟩ | ⟨_, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ <;> obtain ⟨rfl, _, _⟩ := see_inj.mp same <;> simp

/-- If the divisor fits, the learner writes the minus sign, and then does the subtraction. -/
theorem takes_leads {every : List Site} (whole_ : Every problem every) {turn : Nat} (made : Made problem turn) (takes : Takes_ problem turn) : Leads (Can problem page) (Compared problem turn) (Through problem turn) := by
  let Ready : Site → Prop := fun site => Compared problem turn site ∨ site = spot problem turn 0 0
  have old : ∀ {x y mark}, -3 ≤ y → y ≤ 3 → frame problem turn x y = some mark → (y = 0 ∧ x < 0 ∨ y = 1 ∨ y = 2) → Has problem (Compared problem turn) (spot problem turn x y) mark := fun low high here row =>
    has_part (fun _ here => .inr here) made low high here (.inr ⟨rfl, row⟩)
  have minus_ : finished problem (spot problem turn 0 0) = some minus := (finished_spot problem made (by omega) (by omega)).trans (minus_at takes)
  refine Leads.trans (there' := Ready) CanGo.more (.at_once every CanGo.more fun site here => here.imp id ?_) ?_
  · rintro rfl
    refine ⟨whole_ _ (by simp [minus_]), ?_⟩
    have which := noted_at (problem := problem) (turn := turn) (x := -1) (by omega) (by omega)
    have known : see [((0, 0), some (count (taken problem turn))), ((-1, 1), some (noted (compare (now_ problem turn / 10 ^ (-1 - (-1 : Int)).toNat) (problem.divisor / 10 ^ (-1 - (-1 : Int)).toNat))))] (0, -1) minus ∈ all := by
      have : compare (now_ problem turn) problem.divisor = .eq ∨ compare (now_ problem turn) problem.divisor = .gt := by
        simp only [Takes_] at takes
        rcases Nat.lt_or_eq_of_le takes with less | same
        · exact .inr (Nat.compare_eq_gt.mpr less)
        · exact .inl (Nat.compare_eq_eq.mpr same.symm)
      rcases this with same | same
      · exact known_count (taken_lt problem turn) (.inl (by simp [itFits, same]))
      · exact known_count (taken_lt problem turn) (.inr (.inl (by simp [itFits, same])))
    refine sees_can known (spot problem turn 0 1) (by rw [shift_spot]; rfl) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot]
    exact ⟨⟨_, rfl, old (by omega) (by omega) count_at (.inr (.inl rfl))⟩, ⟨_, rfl, old (by omega) (by omega) which (.inr (.inr rfl))⟩⟩
  · obtain ⟨sites, order, covers⟩ := subtraction_leads (taking problem turn takes)
    have alike : ∀ site, Subtracting.finished (taking problem turn takes) site ≠ none → finished problem (shift (spot problem turn 0 0) site) = Subtracting.finished (taking problem turn takes) site := by
      rintro ⟨x, y⟩ there
      have region := region_whole there
      rw [corner_shift, finished_spot problem made region.2.2.1 region.2.2.2.1, frame_region takes region]
    have order := InOrder.inside (corner := spot problem turn 0 0) (there' := Ready) alike (fun _ _ _ known _ far blank => absurd rfl (all_some known _ blank)) order (by
      rintro ⟨x, y⟩ there
      rw [corner_shift]
      rcases question_shown there with ⟨rfl, rfl⟩ | ⟨one, two, rfl | rfl⟩
      · exact .inr rfl
      · exact .inl (old (by omega) (by omega) (top_at one two) (.inl ⟨rfl, two⟩)).2
      · exact .inl (old (by omega) (by omega) (bottom_at one two) (.inr (.inl rfl))).2)
    refine ⟨sites.map (shift (spot problem turn 0 0)), order.more (fun some_ some_' site more cue => ?_) (fun _ => id), ?_⟩
    · obtain ⟨sees, target, mark, place, known, rooted, at_, looks_⟩ := cue
      exact Cue.canGo ⟨sees, target, mark, place, List.mem_append_right _ known, rooted, at_, fun look inside => ⟨(looks_ look inside).1, fun wants => more _ ((looks_ look inside).2 wants)⟩⟩
    · rintro site (here | ⟨turn', x, y, rfl, low, high, made', there, less⟩)
      · exact .inl (.inl (.inl here))
      · rcases Nat.lt_or_eq_of_le less with less | rfl
        · exact .inl (.inl (.inr ⟨_, _, _, rfl, low, high, made', there, .inl less⟩))
        · by_cases row : y = 0 ∧ x < 0 ∨ y = 1 ∨ y = 2
          · exact .inl (.inl (.inr ⟨_, _, _, rfl, low, high, made', there, .inr ⟨rfl, row⟩⟩))
          · have some_ : Subtracting.finished (taking problem turn' takes) (x, y) ≠ none := by
              simp only [frame] at there
              rwa [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left takes] at there
            rcases covers (x, y) some_ with given_ | member
            · rcases question_shown given_ with ⟨rfl, rfl⟩ | ⟨one, two, row'⟩
              · exact .inl (.inr rfl)
              · omega
            · exact .inr (List.mem_map.mpr ⟨_, member, corner_shift _ _⟩)

theorem now_at {turn : Nat} {x : Int} (takes : Takes_ problem turn) (left_ : -problem.places - 2 < x) (right_ : x < 0) : ∃ from_ < 20, frame problem turn x (-3) = some (now from_) := by
  have := Subtracting.now_cell (problem := taking problem turn takes) (column := (-1 - x).toNat) (show (-1 - x).toNat < problem.places + 1 by omega)
  have same : Subtracting.site (-1 - x).toNat (-3) = (x, -3) := by ext <;> simp only [Subtracting.site]; omega
  rw [same] at this
  refine ⟨_, ?_, (by simp only [frame]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left takes]; exact this)⟩
  have := Subtracting.borrowed_le (taking problem turn takes) ((-1 - x).toNat + 1)
  have := digit_lt (now_ problem turn) (-1 - x).toNat
  simp only [Subtracting.taken, Subtracting.top, show (taking problem turn takes).first = now_ problem turn from rfl]; omega

theorem lent_at {turn : Nat} (takes : Takes_ problem turn) : frame problem turn (-problem.places - 2) (-1) = some (lent 0) := by
  have := Subtracting.lent_cell (problem := taking problem turn takes) (column := problem.places + 1) (Nat.le_refl _)
  have same : Subtracting.site (problem.places + 1) (-1) = (-(problem.places : Int) - 2, -1) := by ext <;> simp only [Subtracting.site]; omega
  rw [same, show problem.places + 1 = Subtracting.size (taking problem turn takes) from rfl, Subtracting.borrowed_last] at this
  simp only [frame]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left takes]; exact this

theorem has_through {turn : Nat} {x y : Int} {mark : Mark} (made : Made problem turn) (low : -3 ≤ y) (high : y ≤ 3) (here : frame problem turn x y = some mark) : Has problem (Through problem turn) (spot problem turn x y) mark :=
  has_part (fun _ here => .inr here) made low high here (Nat.le_refl _)

/-- What is new at the start of the next attempt. -/
theorem before_next {turn : Nat} {site : Site} (here : Before problem (turn + 1) site) : Through problem turn site ∨
    ∃ x y, site = spot problem (turn + 1) x y ∧ Made problem (turn + 1) ∧ frame problem (turn + 1) x y ≠ none ∧ (y = 0 ∧ -problem.places - 2 < x ∧ x < 0 ∨ y = 1 ∧ (x = 0 ∨ x = -problem.places - 2 ∨ -problem.places - 2 < x ∧ x < 0)) := by
  rcases here with here | ⟨turn', x, y, rfl, low, high, made', there, less | ⟨rfl, row⟩⟩
  · exact .inl (.inl here)
  · exact .inl (.inr ⟨_, _, _, rfl, low, high, made', there, by omega⟩)
  · refine .inr ⟨x, y, rfl, made', there, ?_⟩
    rcases row with ⟨rfl, left_⟩ | rfl
    · exact .inl ⟨rfl, row_top there left_, left_⟩
    · exact .inr ⟨rfl, row_bottom there⟩

/-- What is left becomes the number of the next attempt. -/
theorem copy_leads {every : List Site} (whole_ : Every problem every) {turn : Nat} (made : Made problem turn) (takes : Takes_ problem turn) : Leads (Can problem page) (Through problem turn) (Before problem (turn + 1)) := by
  refine .at_once every CanGo.more fun site here => ?_
  rcases before_next here with here | ⟨x, y, rfl, made', there, row⟩
  · exact .inl here
  refine .inr ⟨whole_ _ (by rwa [finished_spot problem made' (by omega) (by omega)]), ?_⟩
  have up_ : ∀ y, spot problem turn x (y + 7) = spot problem (turn + 1) x y := fun y => by rw [spot_takes problem takes]; congr 1; omega
  have ten := fun value place => digit_lt value place
  rcases row with ⟨rfl, left_, right_⟩ | ⟨rfl, rfl | rfl | ⟨left_, right_⟩⟩
  · obtain ⟨from_, small, at_⟩ := now_at takes left_ right_
    refine sees_can (known_now small (ten (now_ problem turn - problem.divisor) (-1 - x).toNat) (.inl rfl)) (spot problem turn x (-3)) (by rw [← up_, shift_spot]; simp) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
    exact ⟨⟨_, rfl, has_through made (by omega) (by omega) at_⟩, ⟨_, rfl, has_through made (by omega) (by omega) (answer_at takes left_ right_)⟩⟩
  · refine sees_can (known_count (taken_lt problem turn) (.inr (.inr rfl))) (spot problem turn 0 1) (by rw [← up_, shift_spot]; simp) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
    exact ⟨⟨_, rfl, has_through made (by omega) (by omega) count_at⟩, ⟨_, rfl, has_through made (by omega) (by omega) (minus_at takes)⟩⟩
  · refine sees_can (known_taking (List.mem_append_right _ (.head _))) (spot problem turn (-problem.places - 2) (-1)) (by rw [← up_, shift_spot]; simp) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
    exact ⟨⟨_, rfl, has_through made (by omega) (by omega) (lent_at takes)⟩, ⟨_, rfl, has_through made (by omega) (by omega) front_at⟩⟩
  · obtain ⟨from_, small, at_⟩ := now_at takes left_ right_
    refine sees_can (known_now small (ten problem.divisor (-1 - x).toNat) (.inr rfl)) (spot problem turn x (-3)) (by rw [← up_, shift_spot]; simp) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
    exact ⟨⟨_, rfl, has_through made (by omega) (by omega) at_⟩, ⟨_, rfl, has_through made (by omega) (by omega) (bottom_at left_ right_)⟩⟩

theorem along_can (question : page.at = shown problem) {sees : List (Path × Option Mark)} {target : Path} {mark first : Mark} {there : Site → Prop} {site : Site} (known : along sees target mark ∈ all)
    (rooted : ([], some first) ∈ sees) (each : ∀ now : Page Mark, Going problem now.at → (∀ other mark, Has problem there other mark → now.at other = some mark) → now.at site = none →
      ∃ place, (∀ look ∈ sees, look.1.mark now place = look.2) ∧ target.to now place = site) : Can problem page there site := by
  intro now going_ here blank
  rw [question] at going_
  obtain ⟨place, seen, at_⟩ := each now going_ (fun other mark has => by
    obtain ⟨mark', is_⟩ := Option.ne_none_iff_exists'.mp (here other has.2)
    rw [is_, ← going_.right _ _ is_]; exact has.1) blank
  exact ⟨_, known, List.ne_nil_of_mem ((along_acts rooted).mpr ⟨place, seen, by rwa [at_], rfl⟩)⟩

theorem shown_line {x : Int} (low : 0 ≤ x) (few : x < problem.places) : shown problem (x, -1) = some line := by
  unfold shown; rw [ite_eq_left (by omega), finished_head problem (by omega)]; simp [head, low, few]
theorem shown_next {x : Int} (low : 0 ≤ x) (few : x < problem.places) : shown problem (x, 0) = some (digit (next problem x.toNat)) := by
  unfold shown; rw [ite_eq_left (by omega), finished_head problem (by omega)]; simp [head, low, few]
theorem shown_rest : shown problem (problem.places, -1) = some Mark.rest := by
  unfold shown; rw [ite_eq_left (by omega), finished_head problem (by omega)]; simp [head]

/-- Nothing is above what is left. -/
theorem nothing_above {x y : Int} (high : y < -1) (there : finished problem (x, y) ≠ none) : (y = -2 ∨ y = -3) ∧ 0 ≤ x ∧ x < problem.places := by
  rw [finished_head problem (by omega)] at there
  unfold head at there
  repeat' split at there
  all_goals first | omega | exact absurd rfl there

theorem going_final {now : Page Mark} (going_ : Going problem now.at) {site : Site} (there : now.at site ≠ none) : finished problem site ≠ none := by
  obtain ⟨mark, there⟩ := Option.ne_none_iff_exists'.mp there
  simp [going_.right _ _ there]

/-- Looking up from below the dividend, the learner sees the line, as long as nothing is written over it. -/
theorem sees_line {now : Page Mark} (going_ : Going problem now.at) {x y : Int} (low : 0 ≤ x) (few : x < problem.places) (below_ : -1 < y) (blank : now.at (x, -2) = none) :
    (Goes.last .up).to now (x, y) = some (x, -1) := by
  refine up_last.mpr ⟨-1, below_, rfl, by simp [going_.kept _ _ (shown_line low few)], fun other less => ?_⟩
  refine Classical.byContradiction fun there => ?_
  obtain ⟨rfl | rfl, _⟩ := nothing_above less (going_final going_ there)
  · exact there blank
  · exact going_.after _ there (by unfold shown; exact ite_eq_right (by simp only; omega)) (x, -2) (.inr (.inr (.inl ⟨rfl, low, few, rfl⟩))) blank

theorem not_over {now : Page Mark} (going_ : Going problem now.at) {stage_ : Nat} (some_ : 0 < stage_) (few : stage_ < problem.places) {other : Site} (need : Brought problem stage_ other)
    (blank : now.at other = none) : now.at ((stage_ : Int), -2) = none := by
  refine Classical.byContradiction fun there => ?_
  exact going_.after _ there (by unfold shown; exact ite_eq_right (by simp only; omega)) other (.inr (.inl ⟨rfl, by simp only; omega, by simp only; omega, by simpa using need⟩)) blank

/-- What the learner sees when the divisor doesn't fit. -/
theorem has_no_fit {there : Site → Prop} {turn : Nat} (takes : ¬ Takes_ problem turn) (made : Made problem turn)
    (count_ : there (spot problem turn 0 1)) (note : there (spot problem turn (-1) 2)) :
    Has problem there (spot problem turn 0 1) (count (taken problem turn)) ∧ Has problem there (spot problem turn (-1) 2) (noted .lt) := by
  refine ⟨⟨(finished_spot problem made (by omega) (by omega)).trans count_at, count_⟩, ⟨(finished_spot problem made (by omega) (by omega)).trans ((noted_at (by omega) (by omega)).trans ?_), note⟩⟩
  have : compare (now_ problem turn) problem.divisor = .lt := Nat.compare_eq_lt.mpr (by simpa [Takes_] using takes)
  simp [this]

theorem note_mark {now : Page Mark} {turn : Nat} : noteAt.mark now (spot problem turn 0 1) = now.at (spot problem turn (-1) 2) :=
  congrArg now.at (shift_spot problem (turn := turn) (x := 0) (y := 1) (-1, 1))

theorem count_place (turn : Nat) : spot problem turn 0 1 = (((stage problem turn + 1 : Nat) : Int), 6 + 7 * (turn : Int)) := by simp only [spot, Prod.mk.injEq]; omega

theorem up_mark {now : Page Mark} {x y x' y' : Int} (found : (Goes.last .up).to now (x, y) = some (x', y')) : up.mark now (x, y) = now.at (x', y') ∧ (up ++ [below]).mark now (x, y) = now.at (x', y' + 1) := by
  constructor
  · simp only [Path.mark, found, Option.bind_some]
  · change Path.mark now (((Goes.last .up).to now (x, y)).getD (x, y)) [below] = _
    rw [found]; simp [Path.mark, Goes.to, Side.value]

/-- If the divisor doesn't fit, the learner writes the notes for going on. -/
theorem stops_leads (question : page.at = shown problem) {every : List Site} (whole_ : Every problem every) {turn : Nat} (made : Made problem turn) (takes : ¬ Takes_ problem turn) :
    Leads (Can problem page) (Compared problem turn) (Through problem turn) := by
  have old : ∀ {x y mark}, -3 ≤ y → y ≤ 3 → frame problem turn x y = some mark → (y = 0 ∧ x < 0 ∨ y = 1 ∨ y = 2) → Has problem (Compared problem turn) (spot problem turn x y) mark := fun low high here row =>
    has_part (fun _ here => .inr here) made low high here (.inr ⟨rfl, row⟩)
  refine .of_rank (fun site => (stage problem turn + 5 - site.1).toNat) every CanGo.more fun site here => ?_
  rcases here with here | here
  · exact .inl (.inl here)
  obtain ⟨turn', x, y, rfl, low, high, _, there, less⟩ := id here
  rcases Nat.lt_or_eq_of_le less with less | rfl
  · exact .inl (.inr ⟨_, _, _, rfl, low, high, by assumption, there, .inl less⟩)
  by_cases row : y = 0 ∧ x < 0 ∨ y = 1 ∨ y = 2
  · exact .inl (.inr ⟨_, _, _, rfl, low, high, by assumption, there, .inr ⟨rfl, row⟩⟩)
  have new : y = 3 ∧ -problem.places - 2 < x ∧ x < 0 := by
    simp only [frame] at there
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right takes] at there
    repeat' split at there
    all_goals first | omega | exact absurd rfl there
  obtain ⟨rfl, left_, right_⟩ := new
  refine .inr ⟨whole_ _ (part_some here), ?_⟩
  by_cases first : x = -1
  · subst first
    obtain ⟨one, two⟩ := has_no_fit takes made (old (by omega) (by omega) count_at (.inr (.inl rfl))).2 (old (by omega) (by omega) (noted_at (by omega) (by omega)) (.inr (.inr rfl))).2
    by_cases last : stage problem turn' + 1 = problem.places
    · refine along_can question (known_last (taken_lt problem turn') (.inl rfl)) (.head _) fun now going_ has blank => ⟨spot problem turn' 0 1, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, note_mark]
        refine ⟨has _ _ ⟨one.1, .inl one.2⟩, has _ _ ⟨two.1, .inl two.2⟩, ?_⟩
        rw [count_place, last]
        rw [(up_mark (up_last.mpr ⟨-1, by omega, rfl, by simp [going_.kept _ _ shown_rest], fun other less => ?_⟩)).1]
        · exact going_.kept _ _ shown_rest
        · refine Classical.byContradiction fun there => ?_
          have := nothing_above less (going_final going_ there); omega
      · rw [Path.to_far now (path := walk 2 (-1, 2)) (far := (-1, 2)) (walk_far rfl), shift_spot]; rfl
    · have few := more_left made last
      refine along_can question (known_value (taken_lt problem turn') (.inr (.inr (.inl rfl)))) (.head _) fun now going_ has blank => ⟨spot problem turn' 0 1, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, note_mark]
        refine ⟨has _ _ ⟨one.1, .inl one.2⟩, has _ _ ⟨two.1, .inl two.2⟩, ?_⟩
        rw [count_place, (up_mark (sees_line going_ (by omega) (by omega) (by omega) (not_over going_ (by omega) few ⟨turn', (next_brings problem takes).1, takes, .inl rfl⟩ blank))).1]
        exact going_.kept _ _ (shown_line (by omega) (by omega))
      · rw [Path.to_far now (path := walk 2 (-1, 2)) (far := (-1, 2)) (walk_far rfl), shift_spot]; rfl
  · let known : Site → Prop := fun other => Compared problem turn' other ∨ Through problem turn' other ∧ (stage problem turn' + 5 - other.1).toNat < (stage problem turn' + 5 - (spot problem turn' x 3).1).toNat
    have note := note_at (x := x + 1) takes (by omega) (by omega)
    have here : Has problem known (spot problem turn' (x + 1) 3) (if stage problem turn' + 1 = problem.places then finishing else going) :=
      ⟨(finished_spot problem made (by omega) (by omega)).trans note, .inr ⟨(has_through made (by omega) (by omega) note).2, by simp only [spot]; omega⟩⟩
    have digit_ : Has problem known (spot problem turn' x 0) (digit (digitOf (now_ problem turn') (-1 - x).toNat)) := by
      have := old (by omega) (by omega) (top_at (turn := turn') left_ right_) (.inl ⟨rfl, right_⟩)
      exact ⟨this.1, .inl this.2⟩
    have can : ∀ note, note = (if stage problem turn' + 1 = problem.places then finishing else going) → sweep note (digitOf (now_ problem turn') (-1 - x).toNat) ∈ all → Can problem page known (spot problem turn' x 3) := by
      rintro note rfl member
      refine sees_can member (spot problem turn' (x + 1) 3) (by rw [shift_spot]; congr 1; omega) ⟨_, .head _⟩ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
      exact ⟨⟨_, rfl, here⟩, ⟨_, rfl, by rw [show x + 1 + -1 = x by omega]; exact digit_⟩⟩
    by_cases last : stage problem turn' + 1 = problem.places
    · exact can finishing (by rw [ite_eq_left last]) (known_last (digit_lt _ _) (.inr (.inl rfl)))
    · exact can going (by rw [ite_eq_right last]) (known_value (digit_lt _ _) (.inr (.inr (.inr (.inl rfl)))))

theorem spot_next {turn : Nat} (takes : ¬ Takes_ problem turn) (x y : Int) : spot problem (turn + 1) x y = spot problem turn (x + 1) (y + 7) := by
  rw [spot_brings problem takes]; congr 1 <;> omega

/-- The learner brings down the next digit, and copies what is left and the divisor. -/
theorem bring_leads (question : page.at = shown problem) {every : List Site} (whole_ : Every problem every) {turn : Nat} (made : Made problem turn) (takes : ¬ Takes_ problem turn) :
    Leads (Can problem page) (Through problem turn) (Before problem (turn + 1)) := by
  refine .at_once every CanGo.more fun site here => ?_
  rcases before_next here with here | ⟨x, y, rfl, made', there, row⟩
  · exact .inl here
  refine .inr ⟨whole_ _ (by rwa [finished_spot problem made' (by omega) (by omega)]), ?_⟩
  have few : stage problem turn + 1 < problem.places := by simpa only [Made, (next_brings problem takes).1] using made'
  have note : ∀ {x : Int}, -problem.places - 2 < x → x < 0 → Has problem (Through problem turn) (spot problem turn x 3) going := fun left_ right_ =>
    has_through made (by omega) (by omega) ((note_at takes left_ right_).trans (by rw [ite_eq_right (by omega)]))
  obtain ⟨one, two⟩ := has_no_fit takes made (has_through made (by omega) (by omega) count_at).2 (has_through made (by omega) (by omega) (noted_at (by omega) (by omega))).2
  have open_ : ∀ {now : Page Mark}, Going problem now.at → ∀ {other : Site}, (other = spot problem (turn + 1) (-1) 0 ∨ other = spot problem (turn + 1) 0 1) → now.at other = none →
      (Goes.last .up).to now (spot problem turn 0 1) = some (((stage problem turn + 1 : Nat) : Int), -1) := fun going_ other which blank => by
    rw [count_place]
    exact sees_line going_ (by omega) (by omega) (by omega) (not_over going_ (by omega) few ⟨turn, (next_brings problem takes).1, takes, .inr which⟩ blank)
  rcases row with ⟨rfl, left_, right_⟩ | ⟨rfl, rfl | rfl | ⟨left_, right_⟩⟩
  · by_cases first : x = -1
    · subst first
      refine along_can question (known_two (taken_lt problem turn) (next_lt (problem := problem) (stage problem turn + 1)) (.inl rfl)) (.head _) fun now going_ has blank => ⟨spot problem turn 0 1, ?_, ?_⟩
      · have found := open_ going_ (.inl rfl) blank
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, note_mark]
        rw [show spot problem turn 0 1 = (_, _) from rfl] at found ⊢
        rw [(up_mark found).1, (up_mark found).2]
        exact ⟨has _ _ one, has _ _ two, going_.kept _ _ (shown_line (by omega) (by omega)), going_.kept _ _ (shown_next (by omega) (by omega))⟩
      · rw [Path.to_far now (path := walk 6 (0, 6)) (far := (0, 6)) (walk_far rfl), shift_spot, spot_next takes]; rfl
    · refine sees_can (known_two (digit_lt (now_ problem turn) (-1 - (x + 1)).toNat) (digit_lt (now_ problem turn) (-1 - x).toNat) (.inr rfl)) (spot problem turn (x + 1) 3) (by rw [shift_spot, spot_next takes]; simp) ⟨_, .head _⟩ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
      refine ⟨⟨_, rfl, note (by omega) (by omega)⟩, ⟨_, rfl, has_through made (by omega) (by omega) (top_at (by omega) (by omega))⟩, ⟨_, rfl, ?_⟩⟩
      rw [show x + 1 + -1 = x by omega]; exact has_through made (by omega) (by omega) (top_at (by omega) (by omega))
  · refine along_can question (known_value (taken_lt problem turn) (.inr (.inl rfl))) (.head _) fun now going_ has blank => ⟨spot problem turn 0 1, ?_, ?_⟩
    · have found := open_ going_ (.inr rfl) blank
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, note_mark]
      rw [show spot problem turn 0 1 = (_, _) from rfl] at found ⊢
      rw [(up_mark found).1]
      exact ⟨has _ _ one, has _ _ two, going_.kept _ _ (shown_line (by omega) (by omega))⟩
    · rw [Path.to_far now (path := walk 7 (1, 7)) (far := (1, 7)) (walk_far rfl), shift_spot, spot_next takes]
  · refine sees_can (known_bringing (.head _)) (spot problem turn (-problem.places - 1) 3) (by rw [shift_spot, spot_next takes]; ext <;> simp only [spot] <;> omega) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
    refine ⟨⟨_, rfl, note (by omega) (by omega)⟩, ⟨_, rfl, ?_⟩⟩
    rw [show -(problem.places : Int) - 1 + -1 = -problem.places - 2 by omega]; exact has_through made (by omega) (by omega) front_at
  · refine sees_can (known_value (digit_lt problem.divisor (-1 - x).toNat) (.inr (.inr (.inr (.inr rfl))))) (spot problem turn x 3) (by rw [shift_spot, spot_next takes]; rfl) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_spot, Int.add_zero]
    exact ⟨⟨_, rfl, note left_ right_⟩, ⟨_, rfl, has_through made (by omega) (by omega) (bottom_at left_ right_)⟩⟩

/-- The notes for the first attempt. -/
theorem notes_lead (question : page.at = shown problem) {every : List Site} (whole_ : Every problem every) : Leads (Can problem page) (page.at · ≠ none) (Top problem) := by
  have pos := places_pos problem
  refine .of_rank (fun site => (-site.1).toNat) every CanGo.more fun site here => ?_
  rcases here with here | ⟨row, there⟩
  · exact .inl (by rwa [question])
  obtain ⟨x, y⟩ := site
  obtain rfl : y = 1 := row
  refine .inr ⟨whole_ _ there, ?_⟩
  have which : (x = 0 ∨ -problem.places < x ∧ x < 0) ∨ x = -problem.places := by
    rw [finished_head problem (by omega)] at there
    unfold head at there
    repeat' split at there
    all_goals first | omega | exact absurd rfl there
  by_cases first : x = 0
  · subst first
    refine along_can question (known_beginning (.head _)) (.head _) fun now going_ has blank => ⟨((problem.places : Int), -1), ?_, ?_⟩
    all_goals
      have line_ := going_.kept _ _ (shown_line (Int.le_refl 0) (by omega))
      have found : (Goes.last .left).to now ((problem.places : Int), -1) = some (0, -1) := by
        cases found : (Goes.last .left).to now ((problem.places : Int), -1) with
        | none => exact absurd found (pick_some (site := (0, -1)) (far := problem.places) (listed.mpr (by simp [line_])) (by simp [Line.along]; omega))
        | some site =>
          obtain ⟨far, at_, most⟩ := last_far found
          have there := listed.mp (pick_last found).1
          obtain ⟨x, y⟩ := site
          have less := most (0, -1) (by simp [line_]) problem.places (by simp [Line.along]; omega)
          simp only [Line.along] at at_
          split at at_
          · simp only [Option.some.injEq] at at_
            obtain rfl : y = -1 := by omega
            have : 0 ≤ x := by
              have := going_final going_ there
              rw [finished_head problem (by omega)] at this
              unfold head at this
              repeat' split at this
              all_goals first | omega | exact absurd rfl this
            obtain rfl : x = 0 := by omega
            rfl
          · cases at_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨going_.kept _ _ shown_rest, by simp only [Path.mark, found, Option.bind_some, line_]⟩
    · rw [Path.to, found]; rfl
  · let known : Site → Prop := fun other => page.at other ≠ none ∨ Top problem other ∧ (-other.1).toNat < (-x).toNat
    have before_ : finished problem (x + 1, 1) = some starting := by
      rw [finished_head problem (by omega)]
      unfold head
      by_cases zero : x + 1 = 0
      · rw [zero]; simp [pos]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega, by omega⟩]
    have before__ : known (x + 1, 1) := .inr ⟨.inr ⟨rfl, by simp [before_]⟩, by simp only; omega⟩
    by_cases last : x = -problem.places
    · intro now going_ here blank
      rw [question] at going_
      subst last
      have seen : now.at (-(problem.places : Int) + 1, 1) = some starting := by
        obtain ⟨mark, there⟩ := Option.ne_none_iff_exists'.mp (here _ before__)
        rw [there, ← going_.right _ _ there]; exact before_
      have open_ : now.at (-(problem.places : Int), 6) = none := Classical.byContradiction fun there =>
        going_.after _ there (by unfold shown; exact ite_eq_right (by simp only; omega)) _ (.inr (.inr (.inr ⟨rfl, rfl⟩))) blank
      refine ⟨startLast, known_beginning (.tail _ (.tail _ (.head _))), List.ne_nil_of_mem ((see_acts ⟨_, .head _⟩).mpr ⟨(-(problem.places : Int) + 1, 1), ?_, ?_, rfl⟩)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero]
        rw [show -(problem.places : Int) + 1 + -1 = -problem.places by omega]
        exact ⟨seen, open_⟩
      · simp only [shift]; rw [show -(problem.places : Int) + 1 + -1 = -problem.places by omega]; exact blank
    · have at_ : finished problem (x, 6) = some (digit (digitOf problem.divisor (-1 - (x - 1)).toNat)) := by
        rw [spot_zero (problem := problem) x 6, finished_spot problem made_zero (by omega) (by omega)]; exact bottom_at (by omega) (by omega)
      refine sees_can (known_note (digit_lt problem.divisor (-1 - (x - 1)).toNat) (.inr (.inr rfl))) (x + 1, 1) (by simp [shift]; omega) ⟨_, .head _⟩ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero]
      refine ⟨⟨_, rfl, before_, before__⟩, ⟨_, rfl, ?_⟩⟩
      rw [show x + 1 + -1 = x by omega, show (1 : Int) + 5 = 6 from rfl]
      exact ⟨at_, .inl (by rw [question]; unfold shown; rw [ite_eq_left (.inr (.inr ⟨rfl, by simp only; omega, by simp only; omega⟩)), at_]; simp)⟩

/-- The first attempt. -/
theorem first_leads {every : List Site} (whole_ : Every problem every) : Leads (Can problem page) (Top problem) (Before problem 0) := by
  have pos := places_pos problem
  refine .at_once every CanGo.more fun site here => ?_
  rcases here with here | here
  · exact .inl here
  obtain ⟨turn, x, y, rfl, low, high, made, there, bad | ⟨rfl, row⟩⟩ := id here
  · exact absurd bad (Nat.not_lt_zero _)
  have stage_ : stage problem 0 = 0 := rfl
  have some_ := part_some here
  have note : ∀ {x : Int}, (x = 0 ∨ -problem.places < x ∧ x < 0) → Has problem (Top problem) (x, 1) starting := fun {x} inside => by
    refine ⟨?_, .inr ⟨rfl, ?_⟩⟩
    all_goals
      have : finished problem (x, 1) = some starting := by
        rw [finished_head problem (by omega)]
        unfold head
        rcases inside with rfl | inside
        · simp [pos]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega, by omega⟩]
      simp [this]
  have closing_ : Has problem (Top problem) (-(problem.places : Int), 1) closing := by
    have : finished problem (-(problem.places : Int), 1) = some closing := by
      rw [finished_head problem (by omega)]
      unfold head
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨this, .inr ⟨rfl, by simp [this]⟩⟩
  have digit_ : Has problem (Top problem) (0, 0) (digit (next problem 0)) := by
    have := shown_next (problem := problem) (Int.le_refl 0) (by omega)
    refine ⟨?_, .inl (by simp [this])⟩
    rw [finished_head problem (by omega)]; simp [head, pos]
  by_cases question_ : Top problem (spot problem 0 x y)
  · exact .inl question_
  refine .inr ⟨whole_ _ some_, ?_⟩
  have new : y = 0 ∧ -problem.places - 2 < x ∧ x < 0 ∨ y = 1 ∧ (x = 0 ∨ x = -problem.places - 2 ∨ x = -problem.places - 1) := by
    rcases row with ⟨rfl, left_⟩ | rfl
    · exact .inl ⟨rfl, row_top there left_, left_⟩
    · refine .inr ⟨rfl, ?_⟩
      rcases row_bottom there with zero | front_ | ⟨one, two⟩
      · exact .inl zero
      · exact .inr (.inl front_)
      · refine .inr (.inr (Classical.byContradiction fun more => question_ (.inl ?_)))
        unfold shown; rw [ite_eq_left (by simp only [spot, stage_]; omega)]; exact some_
  rcases new with ⟨rfl, left_, right_⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · by_cases first : x = -1
    · subst first
      refine sees_can (known_note (next_lt (problem := problem) 0) (.inl rfl)) (0, 1) rfl ⟨_, .head _⟩ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨_, rfl, note (.inl rfl)⟩, ⟨_, rfl, digit_⟩⟩
    · by_cases last : x = -problem.places - 1
      · subst last
        refine sees_can (known_beginning (.tail _ (.tail _ (.tail _ (.head _))))) (-(problem.places : Int), 1) (by simp only [shift, spot, stage_, Prod.mk.injEq]; omega) ⟨_, .head _⟩ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, shift, Int.add_zero]
        exact ⟨_, rfl, closing_⟩
      · refine Cue.canGo ⟨_, _, _, (x + 1, 1), known_beginning (.tail _ (.head _)), ⟨_, .head _⟩, by simp only [shift, spot, stage_, Prod.mk.injEq]; omega, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero]
        have := note (x := x + 1) (.inr ⟨by omega, by omega⟩)
        refine ⟨⟨this.1, fun _ => this.2⟩, ?_, fun bad => absurd rfl bad⟩
        rw [finished_head problem (by omega)]
        unfold head
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine sees_can (known_note (next_lt (problem := problem) 0) (.inr (.inl rfl))) (0, 1) rfl ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, rfl, note (.inl rfl)⟩, ⟨_, rfl, digit_⟩⟩
  · refine sees_can (known_beginning (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (-(problem.places : Int), 1) (by simp only [shift, spot, stage_, Prod.mk.injEq]; omega) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, shift, Int.add_zero]
    exact ⟨_, rfl, closing_⟩
  · refine sees_can (known_beginning (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (-(problem.places : Int), 1) (by simp only [shift, spot, stage_, Prod.mk.injEq]; omega) ⟨_, .head _⟩ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, shift, Int.add_zero]
    exact ⟨_, rfl, closing_⟩

/-- One attempt after another. -/
theorem attempts_lead (question : page.at = shown problem) {every : List Site} (whole_ : Every problem every) : ∀ turn, Leads (Can problem page) (page.at · ≠ none) (Before problem turn)
  | 0 => .trans CanGo.more (notes_lead question whole_) (first_leads whole_)
  | turn + 1 => by
    refine .trans CanGo.more (attempts_lead question whole_ turn) ?_
    by_cases made : Made problem turn
    · refine .trans CanGo.more (compare_leads whole_ made) ?_
      by_cases takes : Takes_ problem turn
      · exact .trans CanGo.more (takes_leads whole_ made takes) (copy_leads whole_ made takes)
      · exact .trans CanGo.more (stops_leads question whole_ made takes) (bring_leads question whole_ made takes)
    · refine .at_once every CanGo.more fun site here => .inl ?_
      have never : ∀ {later}, turn ≤ later → ¬ Made problem later := fun less made' => made (Nat.lt_of_le_of_lt (stage_mono problem less) made')
      rcases here with here | ⟨turn', x, y, same, low, high, made', there, less⟩
      · exact .inl here
      · refine .inr ⟨turn', x, y, same, low, high, made', there, .inl (Nat.lt_of_not_le fun more => never more made')⟩

/-- For every digit of the dividend there is an attempt where the divisor doesn't fit any more. -/
theorem stop_at {stage_ : Nat} : ∀ {turn}, stage_ < stage problem turn → ∃ before < turn, stage problem before = stage_ ∧ ¬ Takes_ problem before
  | 0, less => absurd less (Nat.not_lt_zero _)
  | turn + 1, less => by
    by_cases early : stage_ < stage problem turn
    · obtain ⟨before, less, rest⟩ := stop_at early; exact ⟨before, by omega, rest⟩
    · by_cases takes : Takes_ problem turn
      · rw [(next_takes problem takes).1] at less; exact absurd less early
      · rw [(next_brings problem takes).1] at less; exact ⟨turn, by omega, by omega, takes⟩

/-- Every digit of the quotient, and then what is left. -/
theorem answer_leads (question : page.at = shown problem) {every : List Site} (whole_ : Every problem every) :
    Leads (Can problem page) (Before problem (10 * problem.places)) (finished problem · ≠ none) := by
  have last_turn : ∀ {turn}, Made problem turn → turn < 10 * problem.places := fun {turn} made => by
    have := turn_lt problem turn; have := taken_lt problem turn; simp only [Made] at made; omega
  have old : ∀ {turn x y mark}, Made problem turn → -3 ≤ y → y ≤ 3 → frame problem turn x y = some mark → Has problem (Before problem (10 * problem.places)) (spot problem turn x y) mark := fun made low high here =>
    has_part (fun _ here => .inr here) made low high here (.inl (last_turn made))
  have stop : ∀ {stage_}, stage_ < problem.places → ∃ turn, stage problem turn = stage_ ∧ ¬ Takes_ problem turn ∧ Made problem turn := fun {stage_} few => by
    have := turn_lt problem (10 * problem.places); have := taken_lt problem (10 * problem.places)
    obtain ⟨turn, _, same, takes⟩ := stop_at (problem := problem) (stage_ := stage_) (turn := 10 * problem.places) (by omega)
    exact ⟨turn, same, takes, by simp only [Made]; omega⟩
  refine .trans (there' := fun site => Before problem (10 * problem.places) site ∨ finished problem site ≠ none ∧ site.2 = -2) CanGo.more (.at_once every CanGo.more fun site here => here.imp id fun ⟨there, row⟩ => ?_)
    (.at_once every CanGo.more fun site there => ?_)
  rotate_left
  · refine ⟨whole_ _ there, ?_⟩
    obtain ⟨x, y⟩ := site
    obtain rfl : y = -2 := row
    obtain ⟨_, low, few⟩ := nothing_above (by omega) there
    obtain ⟨turn, same, takes, made⟩ := stop (stage_ := x.toNat) (by omega)
    obtain ⟨one, two⟩ := has_no_fit takes made (old made (by omega) (by omega) count_at).2 (old made (by omega) (by omega) (noted_at (by omega) (by omega))).2
    refine along_can question (known_value (taken_lt problem turn) (.inl rfl)) (.head _) fun now going_ has blank => ⟨spot problem turn 0 1, ?_, ?_⟩
    all_goals
      have beside : ((Goes.beside Side.back Side.level).to now (spot problem turn 0 1)).getD (spot problem turn 0 1) = (x, 6 + 7 * (turn : Int)) := by
        simp only [Goes.to, Option.getD_some, spot, Side.value, Prod.mk.injEq]; omega
      have found := sees_line going_ low few (y := 6 + 7 * (turn : Int)) (by omega) blank
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, note_mark]
      refine ⟨has _ _ one, has _ _ two, ?_⟩
      change Path.mark now (((Goes.beside Side.back Side.level).to now (spot problem turn 0 1)).getD (spot problem turn 0 1)) up = _
      rw [beside, (up_mark found).1]; exact going_.kept _ _ (shown_line low few)
    · change Path.to now (((Goes.beside Side.back Side.level).to now (spot problem turn 0 1)).getD (spot problem turn 0 1)) (up ++ [above]) = _
      rw [beside, List.cons_append, Path.to, found]; simp [Path.to, Goes.to, Side.value]
  · obtain ⟨x, y⟩ := site
    by_cases high : y < 2
    · by_cases row : y = -2
      · exact .inl (.inr ⟨there, row⟩)
      by_cases note : y = 1
      · exact .inl (.inl (.inl (.inr ⟨note, there⟩)))
      by_cases rest_ : y = -3
      · subst rest_
        obtain ⟨_, low, few⟩ := nothing_above (by omega) there
        refine .inr ⟨whole_ _ there, ?_⟩
        obtain ⟨turn, same, takes, made⟩ := stop (stage_ := problem.places - 1) (by omega)
        have end_ := old made (by omega) (by omega) (note_at (x := x - problem.places) takes (by omega) (by omega))
        rw [ite_eq_left (by omega)] at end_
        have digit_ := old made (by omega) (by omega) (top_at (turn := turn) (x := x - problem.places) (by omega) (by omega))
        have over : Has problem (fun site => Before problem (10 * problem.places) site ∨ finished problem site ≠ none ∧ site.2 = -2) (x, -2) (digit (times problem x.toNat)) := by
          have : finished problem (x, -2) = some (digit (times problem x.toNat)) := by rw [finished_head problem (by omega)]; simp [head, low, few]
          exact ⟨this, .inr ⟨by simp [this], rfl⟩⟩
        refine along_can question (known_last (digit_lt (now_ problem turn) (-1 - (x - problem.places)).toNat) (.inr (.inr rfl))) (.head _) fun now going_ has blank => ⟨spot problem turn (x - problem.places) 3, ?_, ?_⟩
        all_goals
          have place : spot problem turn (x - problem.places) 3 = (x, 8 + 7 * (turn : Int)) := by simp only [spot, Prod.mk.injEq]; omega
          have found : (Goes.last .up).to now (x, 8 + 7 * (turn : Int)) = some (x, -2) := by
            refine up_last.mpr ⟨-2, by omega, rfl, by simp [has _ _ over], fun other less => ?_⟩
            refine Classical.byContradiction fun there => ?_
            obtain ⟨_ | rfl, _⟩ := nothing_above (by omega) (going_final going_ there)
            · omega
            · exact there blank
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨has _ _ ⟨end_.1, .inl end_.2⟩, ?_, ?_⟩
          · rw [Path.mark_far now (path := walk 3 (0, -3)) (far := (0, -3)) (walk_far rfl), shift_spot, Int.add_zero]; exact has _ _ ⟨digit_.1, .inl digit_.2⟩
          · rw [place, (up_mark found).2]; exact going_.kept _ _ (shown_line low few)
        · rw [place, List.cons_append, Path.to, found]; simp [Path.to, Goes.to, Side.value]
      · refine .inl (.inl (.inl (.inl ?_)))
        have at_ : (y = -1 ∧ 0 ≤ x ∧ x ≤ problem.places) ∨ (y = 0 ∧ 0 ≤ x ∧ x < problem.places) := by
          have there := there
          rw [finished_head problem high] at there
          unfold head at there
          repeat' split at there
          all_goals first | omega | exact absurd rfl there
        unfold shown; rw [ite_eq_left (by simp only; omega)]; exact there
    · obtain ⟨turn, x', y', same, low, high⟩ := spot_of problem (site := (x, y)) (by simpa using high)
      rw [same] at there ⊢
      have made := made_of problem low high there
      exact .inl (.inl (.inr ⟨turn, x', y', rfl, low, high, made, by rwa [finished_spot problem made low high] at there, .inl (last_turn made)⟩))

end Goes

/-- All the squares that anything is written in. -/
def squares (problem : Problem) : List Site :=
  (List.range (2 * problem.places + 1)).flatMap (fun x : Nat => (List.range 5).map fun y : Nat => ((x : Int) - problem.places, (y : Int) - 3)) ++
    (List.range (10 * problem.places)).flatMap fun turn => (List.range (problem.places + 3)).flatMap fun x : Nat => (List.range 7).map fun y : Nat => spot problem turn (-(x : Int)) ((y : Int) - 3)

theorem squares_every : Every problem (squares problem) := by
  rintro ⟨x, y⟩ there
  simp only [squares, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  by_cases high : y < 2
  · refine .inl ⟨(x + problem.places).toNat, ?_, (y + 3).toNat, ?_, ?_⟩
    all_goals
      rw [finished_head problem high] at there
      unfold head at there
      have : -3 ≤ y ∧ -problem.places ≤ x ∧ x ≤ problem.places := by
        repeat' split at there
        all_goals first | omega | exact absurd rfl there
    · omega
    · omega
    · simp only [Prod.mk.injEq]; omega
  · obtain ⟨turn, x', y', same, low, high⟩ := spot_of problem (site := (x, y)) (by simpa using high)
    rw [same] at there ⊢
    have made := made_of problem low high there
    rw [finished_spot problem made low high] at there
    have few : turn < 10 * problem.places := by
      have := turn_lt problem turn; have := taken_lt problem turn; simp only [Made] at made; omega
    have range : -problem.places - 2 ≤ x' ∧ x' ≤ 0 := by
      simp only [frame] at there
      split at there
      · omega
      split at there
      · omega
      split at there
      · split at there
        · omega
        · exact absurd rfl there
      split at there
      · have := region_whole there
        simp only [Region, Prod.mk.injEq] at this; omega
      · split at there
        · omega
        · exact absurd rfl there
    exact .inr ⟨turn, few, (-x').toNat, by omega, (y' + 3).toNat, by omega, by congr 1 <;> omega⟩

/-- Long division always ends with the finished page. -/
theorem settles {page : Page Mark} (question : page.at = shown problem) : Settles all page (finished problem) (needs problem) where
  start site mark here := by
    rw [question] at here
    unfold shown at here; split at here
    · exact here
    · cases here
  fits := all_fit question
  goes := by
    obtain ⟨sites, order, covers⟩ := (attempts_lead question (squares_every problem) (10 * problem.places)).trans CanGo.more (answer_leads question (squares_every problem))
    exact ⟨sites, covers, order⟩

/-! With everything known. -/

def questionSites (problem : Problem) : List Site :=
  (List.range (problem.places + 1)).map (fun x : Nat => ((x : Int), -1)) ++ (List.range problem.places).flatMap fun x : Nat => [((x : Int), 0), (-(x : Int), 6)]

/-- The dividend with a line over each digit, and the divisor below. -/
def page (problem : Problem) : Page Mark := (questionSites problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

theorem page_shown (problem : Problem) : (page problem).at = shown problem := by
  funext ⟨x, y⟩
  rw [page, Page.at_built]
  unfold shown
  have : (x, y) ∈ questionSites problem ↔ (y = -1 ∧ 0 ≤ x ∧ x ≤ problem.places) ∨ (y = 0 ∧ 0 ≤ x ∧ x < problem.places) ∨ (y = 6 ∧ -problem.places < x ∧ x ≤ 0) := by
    simp only [questionSites, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨_, _, rfl, rfl⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> omega
    · rintro (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩)
      · exact .inl ⟨x.toNat, by omega, by omega, rfl⟩
      · exact .inr ⟨x.toNat, by omega, .inl ⟨by omega, rfl⟩⟩
      · exact .inr ⟨(-x).toNat, by omega, .inr ⟨by omega, rfl⟩⟩
  simp only [this]

/-- A mark that never comes up in a long division. -/
def NotDividing : Mark → Prop
  | digit _ | minus | lent _ | left _ | nine | now _ | noted _ | count _ | front | Mark.rest | starting | closing | going | finishing | line => False
  | _ => True

instance : DecidablePred NotDividing := fun mark => by cases mark <;> simp only [NotDividing] <;> infer_instance

/-- Every rule for places, addition or multiplication looks for such a mark. -/
theorem others_look : ∀ step ∈ Together.extra ++ Multiplying.inSteps, Looks NotDividing step := Together.looks_of (by decide +kernel)

theorem dividing_only {site : Site} {mark : Mark} (here : finished problem site = some mark) : ¬ NotDividing mark := by
  obtain ⟨x, y⟩ := site
  by_cases high : y < 2
  · rw [finished_head problem high] at here
    unfold head at here
    repeat' split at here
    all_goals first | (cases here; exact id) | cases here
  · obtain ⟨turn, x, y, same, low, high⟩ := spot_of problem (site := (x, y)) (by simpa using high)
    rw [same] at here
    have made := made_of problem low high (x := x) (fun none_ => by rw [none_] at here; cases here)
    rw [finished_spot problem made low high] at here
    simp only [frame] at here
    repeat' split at here
    all_goals first | (cases here; first | exact id | (split <;> exact id)) | cases here | skip
    have := sub_only here
    cases mark <;> first | exact this.elim | exact id

/-- A row with one square for each digit of the dividend, from the units on. -/
def answerRow (places : Nat) (row : Int) (place : Nat) : Site := ((places : Int) - 1 - place, row)

open Classical in
/-- The quotient is over the dividend, and what is left is over the quotient. Both have as many digits as the dividend, so there can be zeros in front. -/
noncomputable def divided (problem : Problem) (page : Page Mark) : Bool :=
  decide (page.Shows (inRow digit (answerRow problem.places (-2)) problem.places (problem.number / problem.divisor)) ∧
    page.Shows (inRow digit (answerRow problem.places (-3)) problem.places (problem.number % problem.divisor)))

theorem divided_right {page : Page Mark} (ends : page.at = finished problem) : divided problem page := by
  simp only [divided, decide_eq_true_eq, shows_row, ends, answerRow]
  constructor
  all_goals
    intro place few
    rw [finished_head problem (by omega)]
    simp only [head]
    split
    · have inside : 0 ≤ (problem.places : Int) - 1 - place ∧ (problem.places : Int) - 1 - place < problem.places := by omega
      have back : problem.places - 1 - ((problem.places : Int) - 1 - place).toNat = place := by omega
      first
        | rw [ite_eq_right (by omega), ite_eq_left trivial, times_is problem (by omega), back, ite_eq_left (by omega)]
        | rw [ite_eq_left trivial, back, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A learner who can add, subtract, multiply and divide gets every long division right. -/
theorem division_right (problem : Problem) : ∃ count, EndsRight (steps (all ++ (Together.extra ++ Multiplying.inSteps))) (divided problem) count ⟨page problem, []⟩ :=
  ((settles problem (page_shown problem)).more fun step member => (others_look step member).fits fun _ _ => dividing_only problem).ends fun _ => divided_right problem

/-! How a division is asked. -/

/-- A number and what it is divided by, written with as many digits as the longer one has. -/
def ordinary (numbers : Nat × {divisor : Nat // 0 < divisor}) : Problem :=
  ⟨numbers.1, numbers.2.val, max (width numbers.1) (width numbers.2.val), numbers.2.property, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- The dividend and the divisor can be read from the page. -/
theorem shows_numbers (problem : Problem) : (page problem).Shows (inRow digit (answerRow problem.places 0) problem.places problem.number) ∧
    (page problem).Shows (inRow digit (fun place => (-(place : Int), 6)) problem.places problem.divisor) := by
  constructor <;> refine shows_row.mpr fun place few => ?_ <;> rw [page_shown]
  · unfold shown answerRow
    split
    · rw [ite_eq_left (by omega), finished_head problem (by omega)]
      simp only [head]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial, next, show problem.places - 1 - ((problem.places : Int) - 1 - place).toNat = place by omega]
    · exact (ite_eq_right (by omega)).symm
  · unfold shown
    split
    · rw [ite_eq_left (by omega), spot_zero (problem := problem), finished_spot problem (made_zero) (by omega) (by omega)]
      exact (bottom_at (by omega) (by omega)).trans (by rw [show (-1 - (-(place : Int) - 1)).toNat = place by omega])
    · exact (ite_eq_right (by omega)).symm

theorem places_shown {one other : Problem} (same : (page one).at = (page other).at) : one.places = other.places := by
  rw [page_shown, page_shown] at same
  have here := (congrFun same ((one.places : Int), -1)).symm.trans shown_rest
  unfold shown at here
  split at here
  · have := rest_at here
    simp only [Prod.mk.injEq] at this; omega
  · cases here

/-- A long division has a line over each digit of the dividend. The quotient goes on it, and what is left goes over the quotient. -/
def dividingNotation : Notation (Nat × {divisor : Nat // 0 < divisor}) (Nat × Nat) Mark where
  question numbers := page (ordinary numbers)
  words result := [number digit result.1, number digit result.2]
  pad := some (digit 0)
  line numbers index := answerRow (ordinary numbers).places (if index = 0 then -2 else -3)
  places numbers _ := (ordinary numbers).places
  questions_differ {one other} same := by
    have apart : ∀ {one other}, digit one = digit other → one = other := fun same => by injection same
    have first := shows_numbers (ordinary one)
    have second := shows_numbers (ordinary other)
    simp only [Page.Shows, same, places_shown same] at first
    refine Prod.ext (row_once (stop := none) apart (fun _ => nofun) ?_ (ordinary other).fits.1 first.1 second.1).1
      (Subtype.ext (row_once (stop := none) apart (fun _ => nofun) ?_ (ordinary other).fits.2 first.2 second.2).1)
    · rw [← places_shown same]; exact (ordinary one).fits.1
    · rw [← places_shown same]; exact (ordinary one).fits.2
  answers_differ {numbers one other page} first second := by
    simp only [Layout.answer, List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Page.Shows, List.mem_append, or_imp, forall_and] at first second
    exact Prod.ext (total_once (fun same => by injection same) first.1 second.1) (total_once (fun same => by injection same) first.2 second.2)

/-- What counts as right shows the quotient and what is left. -/
theorem divided_shows {numbers : Nat × {divisor : Nat // 0 < divisor}} {last : Page Mark} (right : divided (ordinary numbers) last = true) :
    last.Shows (dividingNotation.toLayout.answer numbers (numbers.1 / numbers.2.val, numbers.1 % numbers.2.val)) := by
  have small : ∀ {value}, value ≤ numbers.1 → max (ordinary numbers).places (width value) = (ordinary numbers).places := fun less =>
    Nat.max_eq_left (Nat.le_trans (width_le (width_pos _) (Nat.lt_of_le_of_lt less (lt_width _))) (ordinary numbers).fits.1)
  simp only [divided, decide_eq_true_eq] at right
  simp only [Layout.answer, List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Page.Shows, List.mem_append, or_imp, forall_and, dividingNotation]
  rw [write_total, write_total, small (Nat.div_le_self _ _), small (Nat.mod_le _ _)]
  exact right

end Ink.Dividing
