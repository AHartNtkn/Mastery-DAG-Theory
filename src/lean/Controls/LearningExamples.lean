import Better
import Filling

/-! Small cases for what something new takes. Marks are numbers here. -/

set_option autoImplicit false

namespace Ink.LearningExamples

def counts (rule : Step Nat) : Nat × Nat := ((Entry.step rule).time, (Entry.step rule).load)

/-! Getting past a mark counts as much as looking for it. Going to a square only to write there is something to look at, but nothing to go by. -/

/-- Go to the next mark in the row, look for a 5 there, and write two squares below it. -/
def looking : Step Nat := { sees := [([], some (.mark 1)), ([.next .right], some (.mark 5))], does := .write [.next .right, .beside .level .on, .beside .level .on] (.mark 6) }

/-- Go to the next mark in the row, whatever it is, and write there. The learner still needs a mark there. -/
def going : Step Nat := { sees := [([], some (.mark 1))], does := .write [.next .right, .beside .level .on, .beside .level .on] (.mark 6) }

/-- The same, and look for an 8 on the way. -/
def passing : Step Nat := going.checking [.next .right, .beside .level .on] (some (.mark 8))

#guard counts looking = (5, 3) ∧ counts going = (5, 3) ∧ counts passing = (5, 4)

/-! A distance takes time, but it is nothing more to think about at any one moment. -/

def far (squares : Nat) : Step Nat := { sees := [([], some (.mark 1))], does := .write (List.replicate squares (.beside .on .level)) (.mark 6) }

#guard counts (far 1) = (3, 2) ∧ counts (far 30) = (32, 2)

/-! A check that a square is blank gains nothing if the learner goes through that square anyway. -/

def after : Step Nat := { sees := [([], some (.mark 5))], does := .write [.beside .level .on, .beside .level .on] (.mark 6) }

#guard counts after = (4, 2) ∧ counts (after.checking [.beside .level .on] none) = (4, 2)

/-! Things that have nothing to do with each other. Reading notes, finding keys and clapping rhythms are twenty signs each, and no sign leads to another. All sixty in one skill take more than three
skills, and the load is the same. -/

def signs (kind : Nat) : List (Entry Nat) := steps ((List.range 20).map fun sign => see [((0, 0), some (100 * kind + sign))] (1, 0) sign)

#guard effort [] (signs 1) + effort (signs 1) (signs 2) + effort (signs 1 ++ signs 2) (signs 3) = 1500 ∧ effort [] (signs 1 ++ signs 2 ++ signs 3) = 3900
#guard load [] (signs 1) = 2 ∧ load [] (signs 1 ++ signs 2 ++ signs 3) = 2

/-! One general rule instead of ten narrow ones: "copy the digit" against "copy the 0", "copy the 1", and so on. -/

def copyOne (digit : Nat) : Step Nat := see [((0, 0), some digit)] (0, 1) digit
def copyAny : Step Nat := { sees := [([], some (.name 0))], does := .write [.beside .level .on] (.name 0) }

#guard effort [] (steps [copyAny]) = 6 ∧ effort [] (steps ((List.range 10).map copyOne)) = 150

end Ink.LearningExamples
