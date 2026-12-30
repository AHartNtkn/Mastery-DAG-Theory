import Phases
import Programs

/-! The skills of the Grade 4 DAG, which of them come before which, and the rules that each one consists of.

Each skill is written in full (`rulesOf`). Column addition includes all digit sums, and long division includes the subtractions. If a skill before it teaches some of that, it isn't new any more, but it is
still a part of the skill.

Most rules belong to a phase, and to the skill of that phase (`ownRules`). There is one exception. A rule that goes on to a phase of a larger skill belongs to the larger skill.
Whoever has only learned to divide knows nothing about lowest terms, so "go on with the lowest terms" isn't a part of dividing. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Columns Columns.Mark Together SkillModel

def allSkills : List Skill :=
  [.digitSums, .columnAddition, .digitDifferences, .withoutBorrowing, .borrowing, .columnSubtraction, .timesTables, .oneDigit, .comparing, .placeValue, .lookingOver, .rounding, .longMultiplication,
    .longDivision, .gcd, .lcm, .textLine, .factors, .primes, .nextOperation, .expressions, .commonBottoms, .lowestTerms, .comparingFractions, .addingFractions, .subtractingFractions, .scaling,
    .mixedToImproper, .improperToMixed, .fractionToDecimal, .decimalToFraction, .comparingDecimals]

/-- The skills right before each skill. `DAG.md` gives the reasons. -/
def direct : Skill → List Skill
  | .digitSums | .comparing | .placeValue | .lookingOver => []
  | .columnAddition | .digitDifferences => [.digitSums]
  | .withoutBorrowing => [.columnAddition, .digitDifferences]
  | .borrowing => [.withoutBorrowing]
  | .columnSubtraction => [.borrowing]
  | .timesTables => [.columnAddition]
  | .oneDigit => [.timesTables]
  | .rounding => [.placeValue, .columnAddition, .lookingOver]
  | .longMultiplication => [.oneDigit, .comparing, .lookingOver]
  | .longDivision => [.columnSubtraction, .comparing, .lookingOver]
  | .gcd => [.longDivision]
  | .lcm => [.gcd, .longMultiplication]
  | .textLine => [.longDivision]
  | .factors => [.textLine]
  | .primes => [.factors]
  | .nextOperation => [.textLine]
  | .expressions => [.nextOperation, .longMultiplication]
  | .commonBottoms => [.longMultiplication]
  | .lowestTerms => [.gcd]
  | .comparingFractions => [.commonBottoms]
  | .addingFractions | .subtractingFractions => [.commonBottoms, .lowestTerms]
  | .scaling => [.longMultiplication, .lowestTerms]
  | .mixedToImproper => [.longMultiplication]
  | .improperToMixed => [.longDivision]
  | .fractionToDecimal => [.placeValue]
  | .decimalToFraction => [.placeValue, .lowestTerms]
  | .comparingDecimals => [.placeValue, .comparing]

/-- What each skill reaches by such a table, step by step. This is worked out in the order of the list, so the table may only lead to skills that are listed earlier. -/
def reached (table : Skill → List Skill) : List (Skill × List Skill) := allSkills.foldl (fun known skill =>
  (skill, ((table skill).flatMap fun other => other :: (known.lookup other).getD []).eraseDups) :: known) []

/-- Everything before a skill. -/
def earlier (skill : Skill) : List Skill := ((reached direct).lookup skill).getD []

/-- The skills that a calculation uses. -/
def kindSkills : Kind → List Skill
  | .adds => [.digitSums, .columnAddition]
  | .takes => [.digitDifferences, .withoutBorrowing, .borrowing, .columnSubtraction]
  | .times => [.timesTables, .oneDigit]

/-- The skills that a phase uses. -/
def requires (what : Phase) : List Skill :=
  (if what.next.any (·.1 == 1) then [.comparing] else []) ++ match what.op with
    | none => []
    | some (kind, _, _) => .lookingOver :: kindSkills kind

/-- The skills that each skill goes through, besides those that its own phases use for calculating and comparing. Writing in a line of text goes through a division because keeping the place
meanwhile is a part of it. -/
def uses : Skill → List Skill
  | .digitSums | .digitDifferences | .timesTables | .comparing | .placeValue | .lookingOver | .rounding | .longMultiplication | .longDivision | .fractionToDecimal => []
  | .columnAddition => [.digitSums]
  | .withoutBorrowing => [.digitDifferences]
  | .borrowing => [.withoutBorrowing]
  | .columnSubtraction => [.borrowing]
  | .oneDigit => [.timesTables]
  | .gcd | .textLine | .primes | .improperToMixed => [.longDivision]
  | .lcm => [.gcd, .longMultiplication]
  | .factors | .nextOperation => [.textLine]
  | .expressions => [.nextOperation, .longMultiplication]
  | .commonBottoms | .mixedToImproper => [.longMultiplication]
  | .lowestTerms => [.gcd]
  | .comparingFractions => [.commonBottoms, .comparing]
  | .addingFractions | .subtractingFractions => [.commonBottoms, .lowestTerms]
  | .scaling => [.longMultiplication, .lowestTerms]
  | .decimalToFraction => [.lowestTerms]
  | .comparingDecimals => [.comparing]

/-- The skills that a skill uses directly, with those for its own calculations. -/
def parts (skill : Skill) : List Skill := (uses skill ++ (phasesOf skill).flatMap fun entry => requires entry.2).filter (· ≠ skill)

/-- A skill and all the skills that are a part of it, with the parts of those. This doesn't depend on the edges. -/
def whole (skill : Skill) : List Skill := skill :: ((reached parts).lookup skill).getD []

/-- The rules for single digits and columns, which don't belong to a phase. -/
def plainRules : Skill → List (Step Mark)
  | .digitSums => sums
  | .columnAddition => columns
  | .digitDifferences => Subtracting.differences
  | .withoutBorrowing => Subtracting.withoutBorrowing
  | .borrowing => Subtracting.borrowing
  | .columnSubtraction => Subtracting.borrowingFromZero
  | .timesTables => OneDigit.timesTables
  | .oneDigit => OneDigit.columns
  | .comparing => Dividing.comparing
  | .lookingOver => goingOver
  | _ => []

/-- Work can also have a line of text that goes on while something else is done. This is the skill that has the rules for keeping the place in the text during the phases of another. Most phases never come up in such work. -/
def withText : Skill → Option Skill
  | .longDivision | .textLine => some .textLine
  | .factors => some .factors
  | .nextOperation => some .nextOperation
  | .longMultiplication | .expressions => some .expressions
  | _ => none

/-- The skill that has a phase with this name. -/
def skillOf (name : Nat) : Option Skill := allSkills.find? fun skill => (phasesOf skill).any (·.1 == name)

/-- The skill that a rule for the phases of this skill belongs to: one that this skill is a part of, if the rule goes on to that. -/
def teacher (skill : Skill) (step : Step Mark) : Skill := match (leads step).bind skillOf with
  | some next => if skill ∈ whole next then next else skill
  | none => skill

/-- The rules of a skill besides those of its parts. -/
def ownRules (skill : Skill) : List (Step Mark) := plainRules skill ++ allSkills.flatMap fun other => (phasesOf other).flatMap fun (name, what) =>
  (numberRules name what).filter (teacher other · = skill) ++ match withText other with
    | none => []
    | some keeper => (textRules name what).filter (teacher keeper · = skill)

/-- All the rules of a skill, with those of its parts. -/
def rulesOf (skill : Skill) : List (Step Mark) := (whole skill).flatMap ownRules

end Ink.Ledger
