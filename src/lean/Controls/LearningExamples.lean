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

def hardest (rule : Step Nat) : Nat := (Entry.step rule).most (steps [writer, rule])

#guard hardest looking = 10 ∧ hardest passing = 10 ∧ hardest going = 10

/-! Learning to work in columns without the sums. The learner may note that a column is to be added only while the place for the sum is blank, and later goes by the note and the sum. Someone else
can fill in the sum in between, so this takes as much as it does for a learner who has mastered the sums. -/

def notes : Step Nat := see [((0, 0), some 1), ((0, 1), none)] (1, 0) 2
def answers : Step Nat := see [((0, 0), some 2), ((-1, 1), some 3)] (1, 0) 4
def sum : Step Nat := see [((0, 0), some 2)] (-1, 1) 3

def noting : Move Nat := ⟨notes, (0, 0), ⟨[], .written (1, 0) 2⟩⟩
def adding : Move Nat := ⟨sum, (1, 0), ⟨[], .written (0, 1) 3⟩⟩
def answering : Move Nat := ⟨answers, (1, 0), ⟨[], .written (2, 0) 4⟩⟩

theorem without_sums : (Entry.step answers).Takes (steps [notes, answers]) (fresh [] (steps [notes, answers])) 7 :=
  ⟨⟨[((0, 0), 1)], []⟩, [noting], _, _, .move (by decide +kernel) (.given ⟨[], .written (0, 1) 3⟩ (show Page.at _ _ = none by decide +kernel) .done),
    uses_move (move := answering) (by decide +kernel) rfl, by decide +kernel⟩

theorem with_sums : (Entry.step answers).Takes (steps [sum, notes, answers]) (fresh (steps [sum]) (steps [notes, answers])) 7 :=
  ⟨⟨[((0, 0), 1)], []⟩, [noting, adding], _, _, Way.proceeds (by decide +kernel), uses_move (move := answering) (by decide +kernel) rfl, by decide +kernel⟩

#guard (Entry.step answers).most (steps [notes, answers]) = 7

/-! The same in mind. The second rule takes a 2 into mind again, which it can only do once the 2 is gone. The rule that lets go of it may be mastered, or nobody may have taught it yet. -/

def three : Step Nat := { recalls := [(.mark 2, true)], does := .hold (.mark 3) }
def again : Step Nat := { recalls := [(.mark 3, true)], does := .hold (.mark 2) }

theorem without_letting_go : (Entry.step again).Takes (steps [three, again]) (fresh [] (steps [three, again])) 3 :=
  ⟨⟨[], [2]⟩, [⟨three, (0, 0), ⟨[], .held 3⟩⟩], ⟨[((0, 0), 1)], [3]⟩, _, .move (by decide +kernel) (.given ⟨[2], .written (0, 0) 1⟩ (show Page.at _ _ = none by decide +kernel) .done),
    ⟨⟨again, (0, 0), ⟨[], .held 2⟩⟩, ⟨by decide +kernel, rfl⟩, (fun _ => none, []), .head _, by decide +kernel, rfl⟩, by decide +kernel⟩

end Ink.LearningExamples
