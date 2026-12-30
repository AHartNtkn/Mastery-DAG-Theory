import Better
import Filling

/-! Small cases for what a new rule takes. Marks are numbers here. -/

set_option autoImplicit false

namespace Ink.LearningExamples

/-! Getting past a mark takes as much as looking for it. -/

/-- See 1, 2, 3 and 4 in a column, and write 5 beside the 1. -/
def writer : Step Nat := see [((0, 0), some 1), ((0, 1), some 2), ((0, 2), some 3), ((0, 3), some 4)] (1, 0) 5

def under : Path := [.next .right, .beside .level .on]

/-- Look for the 5 as the next mark in the row, and write two squares below it. -/
def looking : Step Nat := { sees := [([], some (.mark 1)), ([.next .right], some (.mark 5))], does := .write (under ++ [.beside .level .on]) (.mark 6) }

/-- Go to the next mark in the row, whatever it is, and look for an 8 below it. The learner still needs the 5 to get there. -/
def passing : Step Nat := { sees := [([], some (.mark 1)), (under, some (.mark 8))], does := .write (under ++ [.beside .level .on]) (.mark 6) }

/-- Going there only to write. -/
def going : Step Nat := { sees := [([], some (.mark 1))], does := .write (under ++ [.beside .level .on]) (.mark 6) }

def takes (rule : Step Nat) : Nat := (Entry.step rule).takes (steps [writer, rule])

#guard takes looking = 10 ∧ takes passing = 10 ∧ takes going = 10

/-! A check that a square is blank gains nothing. The first rule sees a word 2, 3, 4, 4 in a row with a 9 two squares below its start, and writes a 5 in between. The second goes from the 5 past one
square and writes a 6. If that square has to be blank, the second rule never follows the first. It is still as much to learn. -/

def word : Step Nat := see [((0, 0), some 2), ((1, 0), some 3), ((2, 0), some 4), ((3, 0), some 4), ((0, 2), some 9)] (0, 1) 5
def after : Step Nat := { sees := [([], some (.mark 5))], does := .write [.beside .level .on, .beside .level .on] (.mark 6) }
def careful : Step Nat := after.checking [.beside .level .on] none

#guard (Entry.step after).takes (steps [word, after]) = 10 ∧ (Entry.step careful).takes (steps [word, careful]) = 10

/-! Saying which mark is meant can make a difference where a rule left it open, and so can going by a later mark. A third rule writes a 7 beside the 5, and the rule after it can go by either. -/

def open_ : Step Nat := { sees := [([], some (.mark 1)), ([.next .right], some (.name 0))], does := .write [.beside .level .on] (.mark 6) }
def named : Step Nat := { open_ with sees := [([], some (.mark 1)), ([.next .right], some (.mark 8))] }

#guard takes open_ = 9 ∧ takes named = 4

def beside : Step Nat := see [((0, 0), some 5)] (1, 0) 7
def early : Step Nat := see [((0, 0), some 5)] (0, 1) 6
def late : Step Nat := see [((0, 0), some 7)] (0, 1) 6

#guard (Entry.step early).takes (steps [writer, beside, early]) = 8 ∧ (Entry.step late).takes (steps [writer, beside, late]) = 5

end Ink.LearningExamples
