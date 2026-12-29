import Comparing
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
instance : subject.Reads := ⟨fun _ _ _ alike => alike.page.any_eq⟩

def numbers (known skill : List (Entry Nat)) (last : Bool) : Rat × Rat × Nat :=
  (learning subject known skill 14 [(last, 1)], use subject known skill 14 [(last, 1)], load subject known skill 14 [(last, 1)])

/-- Learning the quick way after the slow one costs 5 if the learner keeps both, and 6 if they also learn to drop the slow one. -/
theorem quick_after_slow : numbers (steps slow) (steps quick) false = (5, 8, 5) ∧ numbers (steps slow) (steps quick ++ drop slow) false = (6, 2, 5) := by unfold numbers; work_out

/-- Then the next rule costs 3 if the slow way was dropped, as if it had never been learned, and 8 if it was kept. -/
theorem next_costs : numbers (steps quick) next true = (3, 3, 2) ∧ numbers (steps slow) next true = (13, 13, 2) ∧
    numbers (steps slow ++ steps quick) next true = (8, 9, 3) ∧ numbers (steps slow ++ steps quick ++ drop slow) next true = (3, 3, 2) := by unfold numbers; work_out

theorem dropped_masters : Masters subject (steps slow) (steps quick ++ drop slow) 14 [(false, 1)] := by decide +kernel

/-- Learning the quick way again with other marks makes a learner who kept the slow way use it less often. Dropping the slow way costs
less than that and does more. -/
theorem copies_do_less : numbers (steps slow ++ steps quick ++ steps copies) next true = (5, 9, 6) := by unfold numbers; work_out

/-- Twenty ways to choose from get in each other's way. If each one replaces the one before, they don't. -/
theorem twenty_ways : numbers (steps twenty.flatten) next true = (5, 24, 21) ∧
    numbers (steps twenty.flatten ++ (twenty.dropLast.flatMap drop)) next true = (7, 7, 2) := by unfold numbers; work_out

/-- Teaching a known rule again changes nothing. -/
theorem again : numbers (steps slow ++ steps quick ++ steps quick ++ steps quick) next true = numbers (steps slow ++ steps quick) next true := by unfold numbers; work_out

/-- Three ways, of which only one may be used. Saying so with limits is no easier than saying so in the cues: the other two have to be ruled out. -/
def byCue : List (Entry Nat) := steps <| (List.range 3).map fun each =>
  see (((0, 0), some 100) :: ((List.range 3).filter (· ≠ each)).map fun (other : Nat) => (((other : Int) + 1, 0), none)) ((each : Int) + 1, 0) 99
def bare (each : Nat) : Step Nat := see [((0, 0), some 100)] ((each : Int) + 1, 0) 99
def byLimit : List (Entry Nat) := steps ((List.range 3).map bare) ++ (List.range 3).flatMap fun each =>
  ((List.range 3).filter (· ≠ each)).map fun (other : Nat) => .limit ⟨bare each, [(((other : Int) + 1, 0), some (.mark 99))]⟩

/-- Rules that were replaced long ago don't change that either. -/
def replaced : List (Entry Nat) := steps ((List.range 3).map bare) ++ (List.range 3).map fun each => .limit ⟨bare each, []⟩

theorem only_one : numbers byCue next true = (2, 4, 4) ∧ numbers byLimit next true = (2, 4, 4) ∧
    numbers (replaced ++ byCue) next true = (2, 4, 4) := by unfold numbers; work_out

/-- When two new limits are noticed at once, it doesn't matter which is listed first. The second one also looks at the start. -/
theorem order :
    let short : Entry Nat := .limit ⟨bare 1, []⟩
    let long : Entry Nat := .limit ⟨bare 2, [((0, 0), some (.mark 100))]⟩
    numbers (steps quick ++ steps [bare 1, bare 2]) [short, long] false = numbers (steps quick ++ steps [bare 1, bare 2]) [long, short] false := by unfold numbers; work_out

/-! A rule with twenty exceptions. Each word has the mark 1, and above it 200 if it is regular or a mark of its own if it isn't. -/

def words : Subject Nat Nat where
  page word := [((0, 0), 1), ((0, -1), 200 + word)]
  right word page := page.at (0, 1) = some (if word = 0 then 50 else 100 + word)
instance : words.Reads := ⟨fun _ _ _ alike => by simp only [words, alike.seen]⟩

def regular : Step Nat := see [((0, 0), some 1)] (0, 1) 50
/-- What to write for this word, and not to use the rule there. -/
def exception (word : Nat) : List (Entry Nat) :=
  [.step (see [((0, 0), some 1), ((0, -1), some (200 + word))] (0, 1) (100 + word)), .limit ⟨regular, [((0, -1), some (.mark (200 + word)))]⟩]
def exceptions : List (Entry Nat) := (List.range 20).flatMap fun each => exception (each + 1)
/-- Whoever sees regular and irregular words as one kind each has no need for limits. -/
def apart : List (Entry Nat) := steps [see [((0, 0), some 1), ((0, -1), some 200)] (0, 1) 50] ++ exceptions.filter (· matches .step _)

def allWords : Weights Nat := (List.range 21).map (·, 1)

/-- Each exception costs 4 to learn, with a load of 5. Once they are mastered, every word takes 1, the regular ones too. That is the same as with
a rule that looks for regular words itself. Here that is possible, because all regular words show the same mark. Learned from the start, that way
is cheaper. -/
theorem exceptions_cost : Masters words (steps [regular]) exceptions 2 allWords ∧ learning words (steps [regular]) exceptions 2 allWords = 80 ∧
    load words (steps [regular]) exceptions 2 allWords = 5 ∧ learning words [] (steps [regular] ++ exceptions) 2 allWords = 81 ∧
    learning words [] apart 2 allWords = 42 ∧
    ∀ pair ∈ allWords, Answers words apart 2 [pair] ∧ use words [] (steps [regular] ++ exceptions) 2 [pair] = 1 ∧ use words [] apart 2 [pair] = 1 :=
  ⟨(by decide +kernel), by decide +kernel⟩

/-! Habits that don't get in each other's way. Each writes something of its own as soon as it sees its mark. -/

def notes (mark count : Nat) : List (Step Nat) := (List.range count).map fun each => see [((0, 0), some mark)] (Int.ofNat each + 2, 5) (each + 500)

/-- Each habit that fits adds a step, although it rules nothing out. A new rule also costs more to learn, because the learner may do these steps
while it waits. The load stays the same. Fifty habits that don't fit change nothing. -/
theorem habits : numbers (steps quick) next true = (3, 3, 2) ∧ numbers (steps quick ++ steps (notes 100 2)) next true = (19 / 4, 5, 2) ∧
    numbers (steps quick ++ steps (notes 100 4)) next true = (13 / 2, 7, 2) ∧ numbers (steps quick ++ steps (notes 900 50)) next true = (3, 3, 2) := by unfold numbers; work_out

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
instance : pages.Reads := ⟨fun _ _ _ alike => alike.page.any_eq⟩

def afterwards (known : List (Entry Nat)) : Rat × Rat := (learning pages known after 14 [(true, 1)], use pages known after 14 [(true, 1)])

theorem stopping : afterwards (steps count ++ steps [ending]) = (12, 12) ∧ afterwards (steps [known]) = (2, 2) ∧
    afterwards (steps count ++ steps [ending, known] ++ noCount) = (2, 2) := by unfold afterwards; work_out

/-! A pointless edge. Knowing the answer for 0 doesn't make the last rule of counting any easier. It only takes away the question where the
rule has to wait. -/

def both : Weights Bool := [(false, 1), (true, 1)]

theorem looks_cheaper : learning pages (steps count ++ steps [known] ++ noCount) (steps [ending]) 14 both = 1 ∧ learning pages (steps count) (steps [ending]) 14 both = 6 := by work_out

theorem pointless : ¬ Helps pages (steps count) (steps [known] ++ noCount) (steps [ending]) both :=
  mt (helps_iff pages (count := 14) (by decide +kernel) (by decide +kernel)).mp (by decide +kernel)

/-! Shortcuts that only work on a half-finished page. If the carry is always 0 on the pages, a learner can get by without looking at it.
That is cheaper at first. On whole additions the shortcut has to be limited, and then it has cost more. -/

/-- The 15 is in the middle, with the carry above it. -/
def adding : Subject Nat Nat where
  page carry := [((0, 0), 15), ((0, -1), 100 + carry)]
  right carry page := page.at (0, 1) = some (5 + carry)
instance : adding.Reads := ⟨fun _ _ _ alike => by simp only [adding, alike.seen]⟩

def shortcut : Step Nat := see [((0, 0), some 15)] (0, 1) 5
def full (carry : Nat) : Step Nat := see [((0, 0), some 15), ((0, -1), some (100 + carry))] (0, 1) (5 + carry)
/-- Not when there is a carry of 1. -/
def notWithCarry : Entry Nat := .limit ⟨shortcut, [((0, -1), some (.mark 101))]⟩

theorem shortcut_costs :
    learning adding [] (steps [shortcut]) 2 [(0, 1)] = 1 ∧ learning adding [] (steps [full 0]) 2 [(0, 1)] = 2 ∧
      learning adding (steps [full 0]) (steps [full 1]) 2 [(0, 1), (1, 1)] = 2 ∧
      learning adding (steps [shortcut]) (steps [full 1] ++ [notWithCarry]) 2 [(0, 1), (1, 1)] = 4 := by work_out

theorem shortcut_fails (count : Nat) : ¬ Masters adding (steps [shortcut]) (steps [full 1]) count [(0, 1), (1, 1)] :=
  not_masters adding (1, 1) (by simp) [0] (by decide +kernel) (by decide +kernel) count

theorem limited_masters : Masters adding (steps [shortcut]) (steps [full 1] ++ [notWithCarry]) 2 [(0, 1), (1, 1)] := by decide +kernel

/-! A false rule first, and then a skill that knows the answers and drops the false rule. Dropping it can only be practised by a learner who has
it, so this order is the right one for these two skills. Leaving the false rule out is better still. -/

/-- Can 21 and 11 be divided by 3? The digits are next to each other, and the answer goes below: 98 for yes and 99 for no. -/
def threes : Subject Nat Nat where
  page tens := [((0, 0), tens), ((1, 0), 1), ((2, 0), 50)]
  right tens page := page.at (1, 1) = some (if tens = 1 then 99 else 98)
instance : threes.Reads := ⟨fun _ _ _ alike => by simp only [threes, alike.seen]⟩

def endsInOne : Step Nat := see [((0, 0), some 1), ((1, 0), some 50)] (0, 1) 98
def answers : List (Entry Nat) := steps [see [((0, 0), some 2), ((1, 0), some 1)] (1, 1) 98, see [((0, 0), some 1), ((1, 0), some 1)] (1, 1) 99]
def unlearn : List (Entry Nat) := answers ++ [.limit ⟨endsInOne, []⟩]
def mixed : Weights Nat := [(2, 1), (1, 1)]

theorem unlearn_masters : Masters threes (steps [endsInOne]) unlearn 2 mixed := by decide +kernel

/-- The limit can't come up without the false rule, so the skill as it stands can't be mastered first. -/
theorem unlearn_first (count : Nat) : ¬ Masters threes [] unlearn count mixed := fun masters => by
  have ends : Answers threes unlearn 2 mixed := by decide +kernel
  obtain ⟨pair, there, up⟩ := masters.used (.limit ⟨endsInOne, []⟩) (by decide)
  unfold waysWith at up
  rw [ways_same (masters.ends pair there) (ends pair there)] at up
  revert up; revert pair; decide +kernel

theorem lie_first : Helps threes [] (steps [endsInOne]) unlearn mixed := .of_limit threes unlearn_masters (limit := ⟨endsInOne, []⟩) (by decide) (by decide)

/-- Here the false rule makes nothing easier but dropping it. -/
theorem only_dropping : ∀ pair ∈ mixed, ∀ entry ∈ answers, ¬ Eases threes [] (steps [endsInOne]) unlearn entry pair.1 := fun pair there entry member =>
  mt (eases_iff threes (count := 2) ((by decide +kernel : ∀ pair ∈ mixed, Over threes ([] ++ steps [endsInOne] ++ unlearn) 2 pair.1 ∧ Over threes ([] ++ unlearn) 2 pair.1) pair there)).mp
    ((by decide +kernel : ∀ pair ∈ mixed, ∀ entry ∈ answers, ¬ Easier threes [] (steps [endsInOne]) unlearn 2 entry pair.1) pair there entry member)

theorem lie_masters : Masters threes [] (steps [endsInOne]) 2 [(2, 1)] ∧ Masters threes [] answers 2 mixed :=
  ⟨(by decide +kernel), (by decide +kernel)⟩

/-- Learning the false rule and then dropping it costs more in all than learning the answers alone, and has a higher load. The work is the same
afterwards. -/
theorem without_lie : learning threes [] (steps [endsInOne]) 2 [(2, 1)] + learning threes (steps [endsInOne]) unlearn 2 mixed > learning threes [] answers 2 mixed ∧
    load threes (steps [endsInOne]) unlearn 2 mixed > load threes [] answers 2 mixed ∧
    use threes (steps [endsInOne]) unlearn 2 mixed = use threes [] answers 2 mixed := by work_out

/-! Forgetting something for good. The learner can add 7 and 8, and then learns what 7 times 8 is. The adding rule fits there too. -/

/-- 7 above 8, with 60 in front as a times sign or 61 as a plus sign. -/
def sums : Subject Nat Bool where
  page times := [((0, 0), 7), ((0, 1), 8), ((-1, 1), if times then 60 else 61)]
  right times page := page.at (0, 2) = some (if times then 56 else 15)
instance : sums.Reads := ⟨fun _ _ _ alike => by simp only [sums, alike.seen]⟩

def add : Step Nat := see [((0, 0), some 7), ((0, 1), some 8)] (0, 2) 15
def times : List (Entry Nat) := steps [see [((0, 0), some 7), ((0, 1), some 8), ((-1, 1), some 60)] (0, 2) 56]
def notWithTimes : Entry Nat := .limit ⟨add, [((-1, 1), some (.mark 60))]⟩
def never : Entry Nat := .limit ⟨add, []⟩

/-- “Never add again” is cheaper to learn than “don't add where there is a times sign”. With the first, the learner can't do sums any more. -/
theorem forgetting : learning sums (steps [add]) (times ++ [never]) 2 [(true, 1)] < learning sums (steps [add]) (times ++ [notWithTimes]) 2 [(true, 1)] ∧
    Answers sums (steps [add] ++ (times ++ [notWithTimes])) 2 [(false, 1)] := by work_out

theorem forgotten (count : Nat) : ¬ Answers sums (steps [add] ++ (times ++ [never])) count [(false, 1)] :=
  not_answers sums (false, 1) (by simp) [] (by decide +kernel) (by decide +kernel) count

/-- A slow way that was dropped for a quick one isn't lost in this sense. Its questions are answered the quick way. -/
theorem replaced_kept : Answers subject (steps slow ++ (steps quick ++ drop slow)) 14 [(false, 1)] := by decide +kernel

end Ink.Limits
