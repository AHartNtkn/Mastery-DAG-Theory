import Effort
import Filling

/-! Limiting a rule that is already known, so that a better method or an exception takes over. -/

set_option autoImplicit false

namespace Ink.Limits

/-! A slow method and a quick one. The learner gets from mark 100 to mark 99, one mark at a time, and then has a new rule to use. -/

/-- A way of so many moves. The marks in between are its own. -/
def way (own length : Nat) : List (Step Nat) :=
  [see [((0, 0), some 100), ((1, 0), none)] (1, 0) own] ++
    ((List.range (length - 2)).map fun next => see [((0, 0), some (own + next)), ((1, 0), none)] (1, 0) (own + next + 1)) ++
    [see [((0, 0), some (own + length - 2)), ((1, 0), none)] (1, 0) 99]

/-- Never start this way again. The rest of it then can't come up any more. -/
def drop (rules : List (Step Nat)) : List (Entry Nat) := (rules.take 1).map fun rule => .limit ⟨rule, []⟩

def slow : List (Step Nat) := way 200 12
def quick : List (Step Nat) := way 10 2
/-- The quick way three times more, with other marks. -/
def copies : List (Step Nat) := way 20 2 ++ way 30 2 ++ way 40 2
/-- Twenty ways of different lengths. -/
def twenty : List (List (Step Nat)) := (List.range 20).map fun each => way (300 + 20 * each) (2 + each % 5)

/-- What is learned next. -/
def next : List (Entry Nat) := steps [see [((0, 0), some 99)] (0, 1) 98]

def subject : Subject Nat Bool where
  page _ := [((0, 0), 100)]
  right last page := page.any (·.2 = if last then 98 else 99)

def numbers (known skill : List (Entry Nat)) (last : Bool) : Rat × Rat × Nat :=
  (learning subject known skill 14 [(last, 1)], use subject known skill 14 [(last, 1)], load subject known skill 14 [(last, 1)])

/-- Learning the quick way after the slow one costs 15 if the learner keeps both, and 21 if they also learn to drop the slow one. -/
theorem quick_after_slow : numbers (steps slow) (steps quick) false = (15, 8, 5) ∧ numbers (steps slow) (steps quick ++ drop slow) false = (21, 2, 5) := by
  decide +kernel

/-- Then the next rule costs 4 if the slow way was dropped, as if it had never been learned, and 9 if it was kept. -/
theorem next_costs : numbers (steps quick) next true = (4, 3, 2) ∧ numbers (steps slow) next true = (14, 13, 2) ∧
    numbers (steps slow ++ steps quick) next true = (9, 9, 3) ∧ numbers (steps slow ++ steps quick ++ drop slow) next true = (4, 3, 2) := by decide +kernel

theorem dropped_masters : Masters subject (steps slow) (steps quick ++ drop slow) 14 [(false, 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- Learning the quick way again with other marks makes a learner who kept the slow way use it less often. Dropping the slow way costs
less than that and does more. -/
theorem copies_do_less : numbers (steps slow ++ steps quick ++ steps copies) next true = (6, 9, 6) := by decide +kernel

/-- Twenty ways to choose from get in each other's way. If each one replaces the one before, they don't. -/
theorem twenty_ways : numbers (steps twenty.flatten) next true = (6, 24, 21) ∧
    numbers (steps twenty.flatten ++ (twenty.dropLast.flatMap drop)) next true = (8, 7, 2) := by decide +kernel

/-- Teaching a known rule again changes nothing. -/
theorem again : numbers (steps slow ++ steps quick ++ steps quick ++ steps quick) next true = numbers (steps slow ++ steps quick) next true := by
  decide +kernel

/-- Three ways, of which only one may be used. Saying so with limits is no easier than saying so in the cues: the other two have to be ruled out. -/
def byCue : List (Entry Nat) := steps <| (List.range 3).map fun each =>
  see (((0, 0), some 100) :: ((List.range 3).filter (· ≠ each)).map fun (other : Nat) => (((other : Int) + 1, 0), none)) ((each : Int) + 1, 0) 99
def bare (each : Nat) : Step Nat := see [((0, 0), some 100)] ((each : Int) + 1, 0) 99
def byLimit : List (Entry Nat) := steps ((List.range 3).map bare) ++ (List.range 3).flatMap fun each =>
  ((List.range 3).filter (· ≠ each)).map fun (other : Nat) => .limit ⟨bare each, [(((other : Int) + 1, 0), some (.mark 99))]⟩

/-- Rules that were replaced long ago don't change that either. -/
def replaced : List (Entry Nat) := steps ((List.range 3).map bare) ++ (List.range 3).map fun each => .limit ⟨bare each, []⟩

theorem only_one : numbers byCue next true = (3, 4, 4) ∧ numbers byLimit next true = (3, 4, 4) ∧
    numbers (replaced ++ byCue) next true = (3, 4, 4) := by decide +kernel

/-- When two new limits are noticed at once, it doesn't matter which is listed first. The second one also looks at the start. -/
theorem order :
    let short : Entry Nat := .limit ⟨bare 1, []⟩
    let long : Entry Nat := .limit ⟨bare 2, [((0, 0), some (.mark 100))]⟩
    numbers (steps quick ++ steps [bare 1, bare 2]) [short, long] false = numbers (steps quick ++ steps [bare 1, bare 2]) [long, short] false := by decide +kernel

/-! Stopping when the answer is there. A learner counts up from 0 to 10, writes 11 below, and then uses that. Or they know the answer for 0
at once. Whoever keeps both still counts to the end, although the answer is there. -/

def count : List (Step Nat) := (List.range 10).map fun value => see [((0, 0), some value)] (1, 0) (value + 1)
def ending : Step Nat := see [((0, 0), some 10)] (0, 2) 11
def known : Step Nat := see [((0, 0), some 0)] (0, 2) 11
def after : List (Entry Nat) := steps [see [((0, 0), some 11)] (0, 1) 12]
/-- Don't start to count at 0. -/
def noCount : List (Entry Nat) := (count.take 1).map fun rule => .limit ⟨rule, []⟩

/-- Both pages have an 11 to find. The short one starts at 10. -/
def pages : Subject Nat Bool where
  page long := [((0, 0), if long then 0 else 10)]
  right _ page := page.any (·.2 = 11)

def afterwards (known : List (Entry Nat)) : Rat × Rat := (learning pages known after 14 [(true, 1)], use pages known after 14 [(true, 1)])

theorem stopping : afterwards (steps count ++ steps [ending]) = (13, 12) ∧ afterwards (steps [known]) = (3, 2) ∧
    afterwards (steps count ++ steps [ending, known] ++ noCount) = (3, 2) := by decide +kernel

/-! A pointless edge. Knowing the answer for 0 doesn't make the last rule of counting any easier. It only takes away the question where the
rule has to wait. -/

def both : Weights Bool := [(false, 1), (true, 1)]

theorem looks_cheaper : learning pages (steps count ++ steps [known] ++ noCount) (steps [ending]) 14 both = 2 ∧ learning pages (steps count) (steps [ending]) 14 both = 7 := by
  decide +kernel

theorem not_cheaper : ¬ Cheaper pages (steps count) (steps [known] ++ noCount) (steps [ending]) both := by
  rintro ⟨many, masters', masters, _, same, _⟩
  have ends : EndsRight (steps count ++ steps [ending]) (pages.right true) 14 (pages.start true) := by decide +kernel
  have ends' : EndsRight (steps count ++ (steps [known] ++ noCount) ++ steps [ending]) (pages.right true) 14 (pages.start true) := by decide +kernel
  have := (same (.step ending) (by decide +kernel) (true, 1) (by simp [both])).mpr
  unfold waysWith at this
  rw [ways_same (masters.ends (true, 1) (by simp [both])) ends, ways_same (masters'.ends (true, 1) (by simp [both])) ends'] at this
  exact this (by decide +kernel) (by decide +kernel)

/-! Shortcuts that only work on a half-finished page. If the carry is always 0 on the pages, a learner can get by without looking at it.
That is cheaper at first. On whole additions the shortcut has to be limited, and then it has cost more. -/

/-- The 15 is in the middle, with the carry above it. -/
def adding : Subject Nat Nat where
  page carry := [((0, 0), 15), ((0, -1), 100 + carry)]
  right carry page := page.at (0, 1) = some (5 + carry)

def shortcut : Step Nat := see [((0, 0), some 15)] (0, 1) 5
def full (carry : Nat) : Step Nat := see [((0, 0), some 15), ((0, -1), some (100 + carry))] (0, 1) (5 + carry)
/-- Not when there is a carry of 1. -/
def notWithCarry : Entry Nat := .limit ⟨shortcut, [((0, -1), some (.mark 101))]⟩

theorem shortcut_costs :
    learning adding [] (steps [shortcut]) 2 [(0, 1)] = 2 ∧ learning adding [] (steps [full 0]) 2 [(0, 1)] = 5 ∧
      learning adding (steps [full 0]) (steps [full 1]) 2 [(0, 1), (1, 1)] = 5 ∧
      learning adding (steps [shortcut]) (steps [full 1] ++ [notWithCarry]) 2 [(0, 1), (1, 1)] = 15 := by decide +kernel

theorem shortcut_fails (count : Nat) : ¬ Masters adding (steps [shortcut]) (steps [full 1]) count [(0, 1), (1, 1)] :=
  not_masters adding (1, 1) (by simp) [0] (by decide +kernel) (by decide +kernel) count

theorem limited_masters : Masters adding (steps [shortcut]) (steps [full 1] ++ [notWithCarry]) 2 [(0, 1), (1, 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩

#print axioms next_costs
#print axioms not_cheaper
#print axioms shortcut_fails
end Ink.Limits
