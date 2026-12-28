import InkSuiteContent
import InkAdditionWorksheet
import InkLcmWorksheet

/-! The answer side of each Grade 4 worksheet. Every number is read along one straight track. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal InkDecimalNotation

/-- One track for each number of the answer. -/
def tracks (list : List (Track limits)) : AnswerLayout limits := fun value => list[value]?

/-- A single word, from its first cell to the first blank. -/
def wordTrack (origin : Origin × Origin) (first second step : Site) : Track limits :=
  ⟨origin, first, second, step, none, false, none, none⟩

/-- A numerator and a denominator stand to the left of the cursor, the denominator on the cursor's
row and the numerator above it. -/
def fractionTracks : AnswerLayout limits :=
  tracks [digitTrack (.cursor, .cursor) (-1, 1) (-2, 1) (-1, 0) true,
    digitTrack (.cursor, .cursor) (-1, 0) (-2, 0) (-1, 0) true]

def quotientTrack : Track limits := digitTrack (.edge, .cursor) (-2, 1) (-3, 1) (-1, 0) false
def remainderTrack : Track limits := digitTrack (.edge, .cursor) (0, 0) (1, 0) (1, 0) false

/-- The verdict stands three rows below the units column, and the cell to its left is blank. -/
def verdictTrack : Track limits := wordTrack (.edge, .edge) (0, -3) (-1, -3) (-1, 0)

/-- The mark for yes or no stands three rows above the cursor, with a blank to its left. -/
def primeTracks : AnswerLayout limits := tracks [wordTrack (.edge, .cursor) (-1, 3) (-2, 3) (-1, 0)]

/-- The decimal places stand in one row from the edge, and the whole number in the row below them,
back from the cursor. If the two ran together in one row, the reader would have to
find the decimal point for the learner. -/
def decimalTracks : AnswerLayout limits :=
  tracks [digitTrack (.cursor, .edge) (-1, 7) (-2, 7) (-1, 0) true, wordTrack (.edge, .edge) (0, 8) (1, 8) (1, 0)]

/-- Where the answer to each task except listing all factors stands on the sheet. -/
def answers : {tag : Suite.Tag // tag ≠ .factors} → AnswerLayout limits
  | ⟨.add, _⟩ | ⟨.roundToPlace, _⟩ => tracks [digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true]
  | ⟨.subtract, _⟩ => tracks [digitTrack (.edge, .cursor) (0, -1) (1, -1) (1, 0) false]
  | ⟨.multiply, _⟩ => tracks [digitTrack (.edge, .cursor) (0, -3) (2, -3) (2, 0) false]
  | ⟨.divmod, _⟩ => tracks [quotientTrack, remainderTrack]
  | ⟨.compare, _⟩ | ⟨.compareDecimal, _⟩ => tracks [verdictTrack]
  | ⟨.evalExpr, _⟩ => tracks [digitTrack (.cursor, .edge) (-1, 2) (-2, 2) (-1, 0) true]
  | ⟨.gcd, _⟩ => tracks [digitTrack (.edge, .cursor) (-2, 0) (-3, 0) (-1, 0) true]
  | ⟨.lcm, _⟩ => InkLcmWorksheet.answer
  | ⟨.reduceFraction, _⟩ | ⟨.addFraction, _⟩ | ⟨.subtractFraction, _⟩ | ⟨.multiplyFractionWhole, _⟩
  | ⟨.decimalToFraction, _⟩ => fractionTracks
  | ⟨.compareFraction, _⟩ => tracks [wordTrack (.cursor, .cursor) (0, -2) (0, -3) (0, -1)]
  | ⟨.improperToMixed, _⟩ => tracks [quotientTrack, remainderTrack, digitTrack (.edge, .cursor) (0, -2) (1, -2) (1, 0) false]
  | ⟨.mixedToImproper, _⟩ => tracks [digitTrack (.edge, .cursor) (0, -3) (2, -3) (2, 0) false,
      digitTrack (.edge, .edge) (0, 0) (0, 7) (0, 7) false]
  | ⟨.placeValue, _⟩ => tracks [digitTrack (.edge, .edge) (0, 8) (1, 8) (1, 0) false]
  | ⟨.isPrime, _⟩ => primeTracks
  | ⟨.fractionToDecimal, _⟩ => decimalTracks
  | ⟨.factors, absent⟩ => absurd rfl absent

end Grade4.InkSuite
