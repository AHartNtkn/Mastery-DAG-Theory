import Better
import Filling

/-! Getting past a mark takes as much as looking for it. Marks are numbers here. -/

set_option autoImplicit false

namespace Ink.LearningExamples

/-- See 1, 2, 3 and 4 in a column, and write 5 beside the 1. -/
def writer : Step Nat := see [((0, 0), some 1), ((0, 1), some 2), ((0, 2), some 3), ((0, 3), some 4)] (1, 0) 5

def under : Path := [.next .right, .beside .level .on]

/-- Look for the 5 as the next mark in the row, and write two squares below it. -/
def looking : Step Nat := { sees := [([], some (.mark 1)), ([.next .right], some (.mark 5))], does := .write (under ++ [.beside .level .on]) (.mark 6) }

/-- Go to the next mark in the row, whatever it is, and look for an 8 below it. The learner still needs the 5 to get there. -/
def passing : Step Nat := { sees := [([], some (.mark 1)), (under, some (.mark 8))], does := .write (under ++ [.beside .level .on]) (.mark 6) }

/-- Going there only to write. -/
def going : Step Nat := { sees := [([], some (.mark 1))], does := .write (under ++ [.beside .level .on]) (.mark 6) }

def hardest (rule : Step Nat) : Nat := (Entry.step rule).most (steps [writer, rule])

#guard hardest looking = 10 ∧ hardest passing = 10 ∧ hardest going = 10

end Ink.LearningExamples
