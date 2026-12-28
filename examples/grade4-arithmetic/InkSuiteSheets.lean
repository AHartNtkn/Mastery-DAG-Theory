import InkSuiteQuestions
import InkSuiteAnswers

/-! The Grade 4 tasks, except listing all factors, on worksheets that anyone can read.

An answer has to be written out in one place, and the factors worksheet only marks each factor where
it turns up among the trial divisions.

No sheet prints a computed answer, but each sets its question out for a particular way of working,
and that is help. A decimal to be written as a fraction comes without its point, its digits already
in one row. A mixed number comes as a multiplication with the remainder carried in, and an improper
fraction as a division. Decimals to be compared are lined up. The first trial divisor of a primality
test is printed. An expression comes in postfix, with its order of operations settled. A sheet
that compares fractions has an equals sign printed where the verdicts start, so a learner who knows
that they are equal need only point to it. Anyone who compares organizations on these sheets has to
argue that a learner would really have this help. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal

/-- Every task except listing all factors. -/
abbrev Tag := {tag : Suite.Tag // tag ≠ .factors}

abbrev Input (tag : Tag) := Suite.Input tag.val
abbrev Answer (tag : Tag) := Suite.Answer tag.val
def tasks (tag : Tag) : Task (Input tag) (Answer tag) := Suite.tasks tag.val

/-- What the questions and answers are about. -/
def content : Content Input Answer where
  Kind := Kind
  Value := Value
  question tag := ask tag.val
  answer tag := reply tag.val

/-- The sheet of a task: its question in home notations, and its answer along straight tracks. -/
def sheet (tag : Tag) : Worksheet (tasks tag) (content.question tag) (content.answer tag) home home where
  question := (asked tag.val).layout
  answer := answers tag
  displays {input written} spelled := by
    cases spells_home.mp spelled
    exact (asked tag.val).displays input
  legible {first second one other} spelledFirst spelledSecond same := by
    cases spells_home.mp spelledFirst
    cases spells_home.mp spelledSecond
    exact Joint.display_injective tag.val
      (((asked tag.val).prints first).symm.trans (same.trans ((asked tag.val).prints second)))

/-- The boards of a sheet are exactly the printed worksheets of the suite. -/
theorem sets_iff (tag : Tag) (input : Input tag) (board : Board limits) :
    (sheet tag).Sets input board ↔ Joint.display tag.val input = board := by
  constructor
  · rintro ⟨written, spelled, rfl⟩
    cases spells_home.mp spelled
    exact ((asked tag.val).prints input).symm
  · rintro rfl
    exact ⟨_, spells_home.mpr rfl, (asked tag.val).prints input⟩

/-- The worksheets of every task except listing all factors, in one notation for each kind of value. -/
def presentation : Presentation limits tasks content :=
  .single home (fun _ {_ _ _} one other => Eq.trans one (Eq.symm other)) sheet

end Grade4.InkSuite
