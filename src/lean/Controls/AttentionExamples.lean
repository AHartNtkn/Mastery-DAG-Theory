import Filling
import Learner

/-! Small cases, worked out from the definitions. Marks are numbers here. -/

set_option autoImplicit false

namespace Ink.AttentionExamples

abbrev Steps := List (Step Nat)

def write (sees : List (Site × Option Nat)) (place : Site) (mark : Nat) : Step Nat := see sees place mark

/-- The attention that this page takes once all the steps are automatic, when the work is over within this many steps. -/
def mastered (steps : Steps) (page : Page Nat) (mind : List Nat := []) (count := 24) : Rat :=
  average steps (fun _ => true) count ⟨page, mind⟩

/-- The attention that it takes while all the steps are new. -/
def learning (steps : Steps) (page : Page Nat) (count := 24) : Rat := average steps (fun _ => false) count ⟨page, []⟩

/-- All the pages that can be left when nothing fits any more. -/
def ends (steps : Steps) : Nat → Work Nat → List (Page Nat)
  | 0, work => if options steps work = [] then [work.page] else []
  | count + 1, work => if options steps work = [] then [work.page] else (options steps work).flatMap fun act => ends steps count (work.after act)

/-! Ticking ten boxes one after another, with nothing in mind and with three marks to remember. -/

def ticking : Steps := [write [((0, 0), some 100), ((1, 0), some 50)] (1, 1) 60, write [((0, 1), some 60), ((1, 0), some 50)] (1, 1) 60]
def boxes : Page Nat := ((0, 0), 100) :: (List.range 10).map fun (place : Nat) => (((place : Int) + 1, 0), 50)
#guard mastered ticking boxes = 10 ∧ mastered ticking boxes [1, 2, 3] = 40

/-! Choosing one of eight marks when nothing tells them apart, at once or by three either-or choices, and when each has its own
cue. -/

def eight : Steps := (List.range 8).map fun mark => write [((0, 0), some 100), ((1, 0), none)] (1, 0) mark
def halves : Steps :=
  [0, 1].map (fun mark => write [((0, 0), some 100), ((1, 0), none)] (1, 0) (10 + mark)) ++
  ([0, 1].flatMap fun first => [0, 1].map fun mark => write [((0, 0), some (10 + first)), ((1, 0), none)] (1, 0) (20 + 2 * first + mark)) ++
  ([0, 1, 2, 3].flatMap fun first => [0, 1].map fun mark => write [((0, 0), some (20 + first)), ((1, 0), none)] (1, 0) (30 + 2 * first + mark))
def cued : Steps := (List.range 8).map fun mark => write [((0, 0), some (200 + mark)), ((1, 0), none)] (1, 0) mark
#guard mastered eight [((0, 0), 100)] = 8 ∧ mastered halves [((0, 0), 100)] = 6 ∧ mastered cued [((0, 0), 203)] = 1

/-! Twenty ways to start on the same question. If each looks for the blank where the others start, choosing one of them rules out
the other nineteen. If none does, the learner ends up doing all twenty. -/

def noticing (count : Nat) : Steps := (List.range count).map fun way => write [((0, 0), some 100), ((1, 0), none)] (1, 0) way
def careless (count : Nat) : Steps := (List.range count).map fun (way : Nat) => write [((0, 0), some 100)] (1, (way : Int)) way
#guard mastered (noticing 1) [((0, 0), 100)] = 1 ∧ mastered (noticing 20) [((0, 0), 100)] = 20
#guard mastered (careless 3) [((0, 0), 100)] = 3 ∧ learning (careless 3) [((0, 0), 100)] = 10

/-! Two ways to finish the same question, in 2 marks and in 8. With nothing to tell them apart, the learner picks either. If the
short way looks for the mark 80, which shows that it applies, and the long way looks for its absence, the choice is gone. -/

def short (cue : List (Site × Option Nat)) : Steps := [write ([((0, 0), some 100), ((0, 1), none)] ++ cue) (0, 1) 1, write [((0, 0), some 1), ((1, 0), none)] (1, 0) 2]
def long (cue : List (Site × Option Nat)) : Steps := write ([((0, 0), some 100), ((0, 1), none)] ++ cue) (0, 1) 10 ::
  (List.range 7).map fun mark => write [((0, 0), some (10 + mark)), ((1, 0), none)] (1, 0) (11 + mark)
def easy : Page Nat := [((0, 0), 100), ((0, -1), 80)]
#guard mastered (long []) easy = 8 ∧ mastered (short [] ++ long []) easy = 6
#guard mastered (short [((0, -1), some 80)] ++ long [((0, -1), none)]) easy = 2

/-! The same two numbers with + above one pair and × above the other. Each table applies only under its own sign, so both can be
known at once. Worked modulo 3 to keep the tables small. -/

def table (sign : Nat) (result : Nat → Nat → Nat) : Steps :=
  (List.range 3).flatMap fun first => (List.range 3).map fun second =>
    write [((0, 0), some sign), ((0, 1), some first), ((0, 2), some second), ((0, 3), none)] (0, 3) (result first second % 3)
def signs : Page Nat := [((0, 0), 300), ((0, 1), 2), ((0, 2), 2), ((5, 0), 301), ((5, 1), 1), ((5, 2), 2)]
#guard mastered (table 300 (· + ·) ++ table 301 (· * ·)) signs = 2
#guard (ends (table 300 (· + ·) ++ table 301 (· * ·)) 4 ⟨signs, []⟩).all fun page => page.at (0, 3) = some 1 ∧ page.at (5, 3) = some 2

/-! Halving 6 by trying numbers in turn. A wrong guess stays on the page, crossed out by the mark 99 under it, and the answer is
the number with the mark 98 under it. -/

def trying : Steps :=
  write [((0, 0), some 206), ((1, 0), none)] (1, 0) 1 ::
  ((List.range 5).map fun guess => write [((0, 0), some (guess + 1)), ((0, 1), none)] (0, 1) (if 2 * (guess + 1) = 6 then 98 else 99)) ++
  (List.range 4).map fun guess => write [((0, 0), some (guess + 1)), ((0, 1), some 99), ((1, 0), none)] (1, 0) (guess + 2)
#guard mastered trying [((0, 0), 206)] = 6
#guard (ends trying 8 ⟨[((0, 0), 206)], []⟩).all fun page => page.at (3, 0) = some 3 ∧ page.at (3, 1) = some 98

/-! A guess may fail. This skill picks 1 or 2 as half of 4, and only one of its ends is right. -/

def guessing : Steps := [1, 2].map fun guess => write [((0, 0), some 204), ((1, 0), none)] (1, 0) guess
#guard ends guessing 2 ⟨[((0, 0), 204)], []⟩ = [[((1, 0), 1), ((0, 0), 204)], [((1, 0), 2), ((0, 0), 204)]]

/-! Copying the next mark to the right, however far away it is. The rule takes the same three looks at every distance. A rule that names the square
goes there square by square. -/

def copyNext : Step Nat := { sees := [([], some (.mark 100)), ([.next .right], some (.name 0))], does := .write [.beside .level .on] (.name 0) }
#guard copyNext.cue = 3 ∧ (write [((0, 0), some 100), ((7, 0), some 5)] (0, 1) 5).cue = 9
#guard [1, 7, 40].all fun distance => copyNext.acts ⟨[((0, 0), 100), ((distance, 0), 5), ((distance + 2, 0), 6)], []⟩ = [⟨[], .written (0, 1) 5⟩]

/-! A large sheet of work. With an a at the end of the row, the learner can write below every m in it. Writing a b behind the a ends all of that. It doesn't make that step
harder, however long the row is, because the learner isn't dealing with any m. Choosing between two marks for the same square does count. -/

def under : Step Nat := { sees := [([], some (.mark 1)), ([.last .right], some (.mark 2))], does := .write [.beside .level .on] (.mark 3) }
def behind (mark : Nat) : Step Nat := { sees := [([], some (.mark 2)), ([.beside .on .level], none)], does := .write [.beside .on .level] (.mark mark) }
def row (length : Nat) : Work Nat := ⟨((0, 0), 2) :: (List.range length).map fun (place : Nat) => ((-1 - (place : Int), 0), 1), []⟩
def thinking (rules : List (Step Nat)) (length : Nat) : List Nat :=
  ((choices (steps rules) (row length)).filter (·.step = behind 4)).map (busy (steps rules) (row length))
#guard [1, 5, 20].all fun length => (choices (steps [under, behind 4]) (row length)).length = length + 1 ∧ thinking [under, behind 4] length = [1]
#guard thinking [under, behind 4, behind 5] 5 = [2]

/-! It makes no difference at which mark a rule starts, if the learner has to look at the same squares. The first of these writes behind the a and the second below it, and each looks
whether the other's square is still blank. So the learner has to choose, also if the second starts at the mark beside the a. -/

def one : Step Nat := { sees := [([], some (.mark 2)), ([.beside .on .level], none), ([.beside .level .on], none)], does := .write [.beside .on .level] (.mark 4) }
def two (start : Path) : Step Nat := { sees := [([], some (.mark (if start = [] then 2 else 1))), (start, some (.mark 2)), (start ++ [.beside .on .level], none), (start ++ [.beside .level .on], none)], does := .write (start ++ [.beside .level .on]) (.mark 5) }
def choosing (start : Path) : List Nat := (choices (steps [one, two start]) (row 1)).map (busy (steps [one, two start]) (row 1))
#guard choosing [] = [2, 2] ∧ choosing [.beside .on .level] = [2, 2]

end Ink.AttentionExamples
