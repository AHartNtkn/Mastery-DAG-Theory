import Phases
import Programs

/-! The skills of the Grade 4 DAG, which of them come before which, and the rules that each one teaches.

A rule that belongs to a phase is taught with the skill of that phase. There is one exception. A rule that goes on to a phase of a later skill is taught with the later skill.
Whoever has only learned to divide knows nothing about lowest terms, so "go on with the lowest terms" isn't taught with dividing. -/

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

/-- Each skill with everything before it, worked out in the order of the list. -/
def chains : List (Skill × List Skill) := allSkills.foldl (fun known skill =>
  (skill, ((direct skill).flatMap fun other => other :: (known.lookup other).getD []).eraseDups) :: known) []

def earlier (skill : Skill) : List Skill := (chains.lookup skill).getD []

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

/-- Work can also have a line of text that goes on while something else is done. This is the skill that teaches how to keep the place in the text during the phases of another. Most phases never come up in such work. -/
def withText : Skill → Option Skill
  | .longDivision | .textLine => some .textLine
  | .factors => some .factors
  | .nextOperation => some .nextOperation
  | .longMultiplication | .expressions => some .expressions
  | _ => none

/-- The skill that has a phase with this name. -/
def skillOf (name : Nat) : Option Skill := allSkills.find? fun skill => (phasesOf skill).any (·.1 == name)

/-- The skill that teaches a rule for the phases of this skill: a later one, if the rule goes on to that. -/
def teacher (skill : Skill) (step : Step Mark) : Skill := match (leads step).bind skillOf with
  | some next => if skill ∈ earlier next then next else skill
  | none => skill

def rulesOf (skill : Skill) : List (Step Mark) := plainRules skill ++ allSkills.flatMap fun other => (phasesOf other).flatMap fun (name, what) =>
  (numberRules name what).filter (teacher other · = skill) ++ match withText other with
    | none => []
    | some keeper => (textRules name what).filter (teacher keeper · = skill)

/-- What has to be mastered along with a skill for its phases to work. -/
def kindSkills : Kind → List Skill
  | .adds => [.digitSums, .columnAddition]
  | .takes => [.digitDifferences, .withoutBorrowing, .borrowing, .columnSubtraction]
  | .times => [.timesTables, .oneDigit]

def requires (what : Phase) : List Skill :=
  (if what.next.any (·.1 == 1) then [.comparing] else []) ++ match what.op with
    | none => []
    | some (kind, _, _) => .lookingOver :: kindSkills kind

end Ink.Ledger
