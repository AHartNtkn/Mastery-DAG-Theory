import Steps

/-! The phases of all tasks that are made of several calculations.

The name of a phase is the number in its note. Some phases are steps that several tasks use: multiplying, dividing, finding the greatest common divisor, giving two fractions the same bottom, putting a
fraction in lowest terms, comparing two numbers, and writing a number in the text. Lowest terms and comparing always end a task. The others each have a table that says where to go on afterwards. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark

/-- Marks that aren't numbers. The first three say how the first number compares with the second. -/
abbrev isLess := 0
abbrev isSame := 1
abbrev isMore := 2
abbrev point := 3
abbrev yes := 4
abbrev no := 5

/-! The signs of the text. -/

abbrev comma := 6
abbrev colon := 7
abbrev plus := 8
abbrev minus := 9
abbrev times := 10
abbrev over := 11
abbrev open_ := 12
abbrev close := 13
abbrev equals := 14

abbrev answer := 41
abbrev lcmDivide := 45
abbrev lcmMultiply := 46
abbrev cmpLook := 51
abbrev tryBack := 186
abbrev commonSecond := 113
abbrev commonBottom := 114
abbrev commonDone := 115
abbrev lowest := 130
abbrev lowestTop := 134
abbrev lowestBottom := 135
abbrev lowestDone := 136
abbrev divmodAnswer := 148
abbrev scaleTop := 141
abbrev mixedAnswer := 144
abbrev improperAnswer := 146
abbrev partnerBack := 179
abbrev exFirst := 200
abbrev exSecond := 202
abbrev exResult := 245
abbrev exDivided := 246
abbrev exCopy := 260

def afterMultiplying : List (Nat × Nat) := [(0, answer), (2, commonSecond), (3, commonBottom), (4, commonDone), (5, scaleTop), (6, mixedAnswer), (7, exResult)]
def afterDividing : List (Nat × Nat) := [(0, gcdLoop), (1, lcmMultiply), (2, lowestBottom), (3, lowestDone), (4, improperAnswer), (5, tryBack), (6, divmodAnswer), (7, partnerBack), (8, exDivided)]
/-- Where to go on after writing a number in the text. -/
def afterWriting : List (Nat × Nat) := [(0, 176), (1, 183), (2, 253), (3, 254), (4, 255), (5, 256), (6, 257), (7, 258), (8, exCopy)]
def afterGcd : List (Nat × Nat) := [(0, answer), (1, lcmDivide), (2, lowestTop)]

/-- One answer goes in row 3. -/
def answering : List (Nat × Phase) := [(answer, { writes := [(3, .reg 0)] })]

def multiplyTask : List (Nat × Phase) := [(40, { next := keep [.form 2, .fixed 0, .form 1, .fixed 0, .fixed 0, .fixed 0], goes := .on mulCheck })]

def gcdTask : List (Nat × Phase) := [(42, { next := keep [.form 1, .fixed 0, .form 2, .fixed 0, .fixed 0], goes := .on gcdLoop })]

/-- The quotient goes in row 3, and what is left goes in row 4. -/
def divmodTask : List (Nat × Phase) := [
  (147, { next := keep [.form 1, .form 2, .fixed 0, .form 2, .fixed 6, .fixed 0], goes := .on divUp }),
  (divmodAnswer, { writes := [(3, .reg 4), (4, .reg 0)] })]

/-- Divide the first number by the greatest common divisor, and multiply by the second. -/
def lcmTask : List (Nat × Phase) := [
  (44, { next := keep [.form 1, .fixed 0, .form 2, .fixed 1, .fixed 0], goes := .on gcdLoop }),
  (lcmDivide, { next := keep [.form 1, .reg 0, .fixed 0, .reg 0, .fixed 1, .fixed 0], goes := .on divUp }),
  (lcmMultiply, { next := keep [.form 2, .fixed 0, .reg 4, .fixed 0, .fixed 0, .fixed 0], goes := .on mulCheck })]

/-- Compare the two numbers of a frame, and write down what comes out in row 13. -/
def comparingSteps : List (Nat × Phase) := [
  (cmpLook, { goes := .compared fun | .lt => 52 | .eq => 53 | .gt => 54 }),
  (52, { says := [(13, 0, isLess)] }), (53, { says := [(13, 0, isSame)] }), (54, { says := [(13, 0, isMore)] })]

def compareTask : List (Nat × Phase) := [(50, { next := keep [.form 1, .form 2], goes := .on cmpLook })]

/-- Look for a divisor of the number in row 1: divide by 2, 3, 4 and so on. If the quotient is smaller than the divisor, there is no other small one. Otherwise this is one if nothing is left.
The number that is kept says what to do then: 0 for a prime, and 1 for a list of factors. -/
def tryingSteps : List (Nat × Phase) := [
  (tryBack, { next := keep [.reg 4, .reg 2, .reg 3], goes := .compared fun | .eq => 188 | _ => 187 }),
  (187, { next := keep [.reg 1, .reg 2], goes := .compared fun | .lt => 189 | _ => 195 }),
  (188, { next := keep [.reg 1, .reg 2], goes := .compared fun | .lt => 189 | _ => 196 }),
  (189, { next := keep [.reg 0], goes := .back 1 afterTrying }),
  (195, { op := some (.adds, .reg 0, .fixed 1), next := keep [.form 1, .result, .fixed 0, .result, .fixed 5, .reg 1], goes := .on divUp }),
  (196, { next := keep [.reg 0], goes := .back 1 afterFinding })]
where
  afterTrying := [(0, 65), (1, 177)]
  afterFinding := [(0, 66), (1, 175)]

/-- A number is prime if it has no small divisor. -/
def primeTask : List (Nat × Phase) := [
  (60, { next := keep [.form 1, .fixed 2, .fixed 0, .fixed 2, .fixed 5, .fixed 0], goes := .on divUp }),
  (65, { says := [(13, 0, yes)] }), (66, { says := [(13, 0, no)] })]

/-- Rounding to tens, hundreds or thousands. The digit after that place decides. -/
def roundTo (zeros : Nat) : List (Nat × Phase) := [
  (70 + zeros, { next := keep [.form 1], goes := .on (74 + zeros) }),
  (74 + zeros, { next := keep [.reg 0], goes := .back 0 ((List.range 10).map fun value => (value, if value < 5 then 78 + zeros else 82 + zeros)) (zeros - 1) }),
  (78 + zeros, { writes := [(3, .above zeros 0)] }),
  (82 + zeros, { op := some (.adds, .above zeros 0, .power zeros), next := keep [.result], goes := .on answer })]

def roundTask : List (Nat × Phase) := roundTo 1 ++ roundTo 2 ++ roundTo 3

/-- What the digit at a place is worth. -/
def worthTask : List (Nat × Phase) := (List.range 6).flatMap fun zeros => [
  (88 + zeros, { next := keep [.form 1], goes := .on (94 + zeros) }),
  (94 + zeros, { writes := [(3, .worth zeros 0)] })]

/-- Two fractions, with the tops in rows 1 and 3 and the bottoms in rows 2 and 4. If the bottoms differ, multiply each fraction by the bottom of the other. The new tops go in rows 5 and 6, and their
bottom goes in row 7. -/
def commonSteps : List (Nat × Phase) := [
  (110, { next := keep [.reg 2], goes := .compared fun | .eq => 111 | _ => 112 }),
  (111, { writes := [(5, .form 1), (6, .form 3), (7, .form 2)], goes := .back 0 afterCommon }),
  (112, { next := keep [.form 4, .fixed 0, .form 1, .fixed 0, .fixed 2, .reg 0], goes := .on mulCheck }),
  (commonSecond, { writes := [(5, .reg 0)], next := keep [.form 2, .fixed 0, .form 3, .fixed 0, .fixed 3, .reg 1], goes := .on mulCheck }),
  (commonBottom, { writes := [(6, .reg 0)], next := keep [.form 4, .fixed 0, .form 2, .fixed 0, .fixed 4, .reg 1], goes := .on mulCheck }),
  (commonDone, { writes := [(7, .reg 0)], goes := .back 1 afterCommon })]
where
  afterCommon := [(0, 120), (1, 121), (2, 122)]

/-- The fraction in rows 8 and 9 in lowest terms, in rows 10 and 11. Divide the top and the bottom by their greatest common divisor. -/
def lowestSteps : List (Nat × Phase) := [
  (lowest, { next := keep [.form 8, .fixed 0, .form 9, .fixed 2, .fixed 0], goes := .on gcdLoop }),
  (lowestTop, { next := keep [.form 8, .reg 0, .fixed 0, .reg 0, .fixed 2, .reg 0], goes := .on divUp }),
  (lowestBottom, { writes := [(10, .reg 4)], next := keep [.form 9, .reg 3, .fixed 0, .reg 3, .fixed 3, .fixed 0], goes := .on divUp }),
  (lowestDone, { writes := [(11, .reg 4)] })]

def compareFractionTask : List (Nat × Phase) := [
  (100, { next := keep [.form 2, .form 4, .fixed 0], goes := .on 110 }),
  (120, { next := keep [.form 5, .form 6], goes := .on cmpLook })]

def addFractionTask : List (Nat × Phase) := [
  (101, { next := keep [.form 2, .form 4, .fixed 1], goes := .on 110 }),
  (121, { op := some (.adds, .form 5, .form 6), writes := [(8, .result), (9, .form 7)], goes := .on lowest })]

def subtractFractionTask : List (Nat × Phase) := [
  (102, { next := keep [.form 2, .form 4, .fixed 2], goes := .on 110 }),
  (122, { op := some (.takes, .form 5, .form 6), writes := [(8, .result), (9, .form 7)], goes := .on lowest })]

def reduceTask : List (Nat × Phase) := [(142, { writes := [(8, .form 1), (9, .form 2)], goes := .on lowest })]

/-- A fraction times a whole number. Only the top is multiplied. -/
def scaleTask : List (Nat × Phase) := [
  (140, { next := keep [.form 3, .fixed 0, .form 1, .fixed 0, .fixed 5, .fixed 0], goes := .on mulCheck }),
  (scaleTop, { writes := [(8, .reg 0), (9, .form 2)], goes := .on lowest })]

/-- The whole part times the bottom, added to the top. -/
def mixedTask : List (Nat × Phase) := [
  (143, { next := keep [.form 3, .fixed 0, .form 1, .form 2, .fixed 6, .fixed 0], goes := .on mulCheck }),
  (mixedAnswer, { writes := [(10, .reg 0), (11, .form 3)] })]

/-- The quotient is the whole part, and what is left is the top. -/
def improperTask : List (Nat × Phase) := [
  (145, { next := keep [.form 1, .form 2, .fixed 0, .form 2, .fixed 4, .fixed 0], goes := .on divUp }),
  (improperAnswer, { writes := [(10, .reg 4), (11, .reg 0), (12, .form 2)] })]

/-- A decimal stands in two rows: its digits, and under them the point, below the ones. -/
def toFractionTask : List (Nat × Phase) := [
  (150, { goes := .seen 2 point [(1, 151), (2, 152)] }),
  (151, { writes := [(8, .form 1), (9, .power 1)], goes := .on lowest }),
  (152, { writes := [(8, .form 1), (9, .power 2)], goes := .on lowest })]

def toDecimalTask : List (Nat × Phase) := [
  (153, { next := keep [.form 2], goes := .on 154 }),
  (154, { goes := .back 0 [(1, 155), (0, 156)] 1 }),
  (155, { writes := [(3, .form 1)], says := [(4, 1, point)] }),
  (156, { writes := [(3, .form 1)], says := [(4, 2, point)] })]

/-- Write a zero after a decimal that has only one digit after the point. Then compare them as if the points weren't there. -/
def compareDecimalTask : List (Nat × Phase) := [
  (160, { next := keep [.form 1, .form 2], goes := .seen 3 point [(1, 161), (2, 162)] }),
  (161, { next := keep [.tenfold 0, .reg 1], goes := .seen 4 point [(1, 163), (2, cmpLook)] }),
  (162, { next := keep [.reg 0, .reg 1], goes := .seen 4 point [(1, 163), (2, cmpLook)] }),
  (163, { next := keep [.reg 0, .tenfold 1], goes := .on cmpLook })]

/-- All factors of a number, in order. 1 always is one. Then look for divisors from 2 on, and write down each one. When there is no other small one, all the small factors are there.
Then go back down to 1. Each small factor has a partner, the quotient, and it is written down unless it is the same number. -/
def factorTask : List (Nat × Phase) := [
  (170, { puts := some (.letter (.digit 1)), next := keep [.form 1, .fixed 2, .fixed 0, .fixed 2, .fixed 5, .fixed 1], goes := .on divUp }),
  (175, { puts := some (.letter (.sign comma)), next := keep [.power 1, .reg 0, .fixed 1, .fixed 0, .reg 0], goes := .on wrRaise }),
  (176, { op := some (.adds, .reg 0, .fixed 1), next := keep [.form 1, .result, .fixed 0, .result, .fixed 5, .fixed 1], goes := .on divUp }),
  (177, { op := some (.takes, .reg 0, .fixed 1), next := keep [.result, .fixed 0], goes := .on 178 }),
  (178, { next := keep [.form 1, .reg 0, .fixed 0, .reg 0, .fixed 7, .fixed 0], goes := .compared fun | .eq => 184 | _ => divUp }),
  (partnerBack, { next := keep [.reg 4, .reg 2], goes := .compared fun | .eq => 180 | _ => 183 }),
  (180, { next := keep [.reg 0, .reg 1], goes := .compared fun | .eq => 183 | _ => 181 }),
  (181, { puts := some (.letter (.sign comma)), next := keep [.power 1, .reg 0, .fixed 1, .fixed 1, .reg 1], goes := .on wrRaise }),
  (183, { op := some (.takes, .reg 1, .fixed 1), next := keep [.result, .fixed 0], goes := .on 178 }),
  (184, {})]

/-! An expression is worked out from left to right, one operation at a time, and each time the learner writes the whole expression again behind an equals sign: 2+3×(6-4)=2+3×2=2+6=8=. The answer then goes under the line at the top.

They look for the first operation that has a number on both sides, but skip a plus or minus with × or ÷ after it. They write down what they pass. When they get to the operation, they write its result instead, without brackets around it, and copy
the rest. When only a number is left, it is the answer.

While they look for it, the frame has the number that they are reading, the number before the operation, whether there is a bracket that isn't written yet, and which operation it is. -/

/-- The digits, each with the phase that comes after reading it. -/
def readDigits (first : Nat) : List (Letter × Nat) := (List.range 10).map fun value => (.digit value, first + value)

/-- Finding the operation to do next. -/
def operationSteps : List (Nat × Phase) :=
  (List.range 10).map (fun value => (210 + value, { op := some (.adds, .tenfold 0, .fixed value), next := keep [.result, .reg 1], reads := true, goes := .on exFirst })) ++
  (List.range 10).map (fun value => (220 + value, { op := some (.adds, .tenfold 0, .fixed value), next := keep [.result, .reg 1, .reg 2, .reg 3], reads := true, goes := .on exSecond })) ++ [
  /- Up to the operation. -/
  (199, { next := keep [.fixed 0, .fixed 0], goes := .on exFirst }),
  (exFirst, { next := keep [.reg 0, .reg 1], goes := .read (readDigits 210 ++ [(.sign plus, 231), (.sign minus, 232), (.sign times, 233), (.sign over, 234), (.sign open_, 235), (.sign equals, 201)]) }),
  (231, { next := keep [.fixed 0, .reg 0, .reg 1, .fixed 1], reads := true, goes := .on exSecond }),
  (232, { next := keep [.fixed 0, .reg 0, .reg 1, .fixed 2], reads := true, goes := .on exSecond }),
  (233, { next := keep [.fixed 0, .reg 0, .reg 1, .fixed 3], reads := true, goes := .on exSecond }),
  (234, { next := keep [.fixed 0, .reg 0, .reg 1, .fixed 4], reads := true, goes := .on exSecond }),
  (235, { goes := .back 1 [(0, 236), (1, 237)] }),
  (236, { next := keep [.fixed 0, .fixed 1], reads := true, goes := .on exFirst }),
  (237, { puts := some (.letter (.sign open_)), next := keep [.fixed 0, .fixed 1], reads := true, goes := .on exFirst }),
  /- After the second number. -/
  (exSecond, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3], goes := .read (readDigits 220 ++ [(.sign open_, 203), (.sign times, 204), (.sign over, 204), (.sign plus, 205), (.sign minus, 205), (.sign close, 205), (.sign equals, 205)]) }),
  /- A bracket comes instead of a number. Write what was passed, and go on inside the bracket. -/
  (203, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3], goes := .back 2 [(0, 206), (1, 207)] }),
  (206, { op := some (.adds, .reg 3, .fixed 3), next := keep [.power 1, .reg 1, .fixed 1, .result, .fixed 0], goes := .on wrRaise }),
  (207, { op := some (.adds, .reg 3, .fixed 3), puts := some (.letter (.sign open_)), next := keep [.power 1, .reg 1, .fixed 1, .result, .fixed 0], goes := .on wrRaise }),
  (255, { puts := some (.letter (.sign plus)), next := keep [.fixed 0, .fixed 1], reads := true, goes := .on exFirst }),
  (256, { puts := some (.letter (.sign minus)), next := keep [.fixed 0, .fixed 1], reads := true, goes := .on exFirst }),
  (257, { puts := some (.letter (.sign times)), next := keep [.fixed 0, .fixed 1], reads := true, goes := .on exFirst }),
  (258, { puts := some (.letter (.sign over)), next := keep [.fixed 0, .fixed 1], reads := true, goes := .on exFirst }),
  /- × or ÷ comes next. After a plus or minus, write what was passed, and go on with the second number as the first. -/
  (204, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3], goes := .back 3 [(1, 208), (2, 208), (3, 205), (4, 205)] }),
  (208, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3], goes := .back 2 [(0, 238), (1, 239)] }),
  (238, { op := some (.adds, .reg 3, .fixed 1), next := keep [.power 1, .reg 1, .fixed 1, .result, .reg 0], goes := .on wrRaise }),
  (239, { op := some (.adds, .reg 3, .fixed 1), puts := some (.letter (.sign open_)), next := keep [.power 1, .reg 1, .fixed 1, .result, .reg 0], goes := .on wrRaise }),
  (253, { puts := some (.letter (.sign plus)), next := keep [.reg 1, .fixed 0], goes := .on exFirst }),
  (254, { puts := some (.letter (.sign minus)), next := keep [.reg 1, .fixed 0], goes := .on exFirst })]

/-- Working out that operation, and writing the expression again with its result. -/
def expressionTask : List (Nat × Phase) :=
  (List.range 10).map (fun value => (270 + value, { puts := some (.letter (.digit value)), reads := true, goes := .on exCopy })) ++
  (List.range 6).map (fun kind => (280 + kind, { puts := some (.letter (.sign (plus + kind))), reads := true, goes := .on exCopy })) ++ [
  (201, { writes := [(3, .reg 0)] }),
  /- This is the operation to do now. -/
  (205, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3], goes := .back 3 [(1, 241), (2, 242), (3, 243), (4, 244)] }),
  (241, { op := some (.adds, .reg 1, .reg 0), next := keep [.result, .reg 2], goes := .on exResult }),
  (242, { op := some (.takes, .reg 1, .reg 0), next := keep [.result, .reg 2], goes := .on exResult }),
  (243, { next := keep [.reg 0, .fixed 0, .reg 1, .fixed 0, .fixed 7, .reg 2], goes := .on mulCheck }),
  (244, { next := keep [.reg 1, .reg 0, .fixed 0, .reg 0, .fixed 8, .reg 2], goes := .on divUp }),
  (exDivided, { next := keep [.reg 4, .reg 3], goes := .on exResult }),
  /- The result, and whether there is a bracket before it. If it also has one behind it, leave out both. -/
  (exResult, { next := keep [.reg 0, .reg 1], goes := .read [(.sign close, 247), (.sign plus, 248), (.sign minus, 248), (.sign times, 248), (.sign over, 248), (.sign equals, 248)] }),
  (247, { next := keep [.reg 0, .reg 1], goes := .back 1 [(0, 250), (1, 251)] }),
  (248, { next := keep [.reg 0, .reg 1], goes := .back 1 [(0, 250), (1, 252)] }),
  (250, { next := keep [.power 1, .reg 0, .fixed 1, .fixed 8, .fixed 0], goes := .on wrRaise }),
  (251, { next := keep [.power 1, .reg 0, .fixed 1, .fixed 8, .fixed 0], reads := true, goes := .on wrRaise }),
  (252, { puts := some (.letter (.sign open_)), next := keep [.power 1, .reg 0, .fixed 1, .fixed 8, .fixed 0], goes := .on wrRaise }),
  /- Copy the rest. After the equals sign, begin again with what is written behind it. -/
  (exCopy, { goes := .read (readDigits 270 ++ (List.range 6).map (fun kind => (.sign (plus + kind), 280 + kind)) ++ [(.sign equals, 259)]) }),
  (259, { puts := some (.letter (.sign equals)), next := keep [.fixed 0, .fixed 0], reads := true, goes := .on exFirst })]

/-! The skills. Most have their own phases. The first few have none: their rules are those of the calculations. -/

inductive Skill where
  | addingOne | digitSums | columnAddition | digitDifferences | withoutBorrowing | borrowing | columnSubtraction | timesTables | oneDigit
  | comparing | placeValue | lookingOver | rounding | longMultiplication | longDivision
  | gcd | lcm | textLine | keepingPlace | tryingDivisors | factors | primes | nextOperation | expressions
  | commonBottoms | lowestTerms | comparingFractions | addingFractions | subtractingFractions | scaling | mixedToImproper | improperToMixed
  | fractionToDecimal | decimalToFraction | comparingDecimals
deriving DecidableEq

def phasesOf : Skill → List (Nat × Phase)
  | .addingOne | .digitSums | .columnAddition | .digitDifferences | .withoutBorrowing | .borrowing | .columnSubtraction | .timesTables | .oneDigit | .keepingPlace => []
  | .comparing => compareTask ++ comparingSteps
  | .placeValue => worthTask
  | .lookingOver => answering
  | .rounding => roundTask
  | .longMultiplication => multiplyTask ++ multiplying afterMultiplying
  | .longDivision => divmodTask ++ dividingSteps afterDividing
  | .gcd => gcdTask ++ gcdSteps afterGcd
  | .lcm => lcmTask
  | .textLine => writingSteps afterWriting
  | .tryingDivisors => tryingSteps
  | .factors => factorTask
  | .primes => primeTask
  | .nextOperation => operationSteps
  | .expressions => expressionTask
  | .commonBottoms => commonSteps
  | .lowestTerms => reduceTask ++ lowestSteps
  | .comparingFractions => compareFractionTask
  | .addingFractions => addFractionTask
  | .subtractingFractions => subtractFractionTask
  | .scaling => scaleTask
  | .mixedToImproper => mixedTask
  | .improperToMixed => improperTask
  | .fractionToDecimal => toDecimalTask
  | .decimalToFraction => toFractionTask
  | .comparingDecimals => compareDecimalTask

/-- The phases of these skills, each of which is in a list of phases. -/
class Taught (skill : Skill) (phases : List (Nat × Phase)) : Prop where
  all : ∀ entry ∈ phasesOf skill, entry ∈ phases

class Distinct (phases : List (Nat × Phase)) : Prop where
  named : Named phases

/-- The phases of these skills. -/
def work (skills : List Skill) : List (Nat × Phase) := skills.flatMap phasesOf

instance {skill : Skill} {others : List Skill} : Taught skill (work (skill :: others)) := ⟨fun _ member => List.mem_append_left _ member⟩
instance {skill other : Skill} {others : List Skill} [taught : Taught skill (work others)] : Taught skill (work (other :: others)) := ⟨fun _ member => List.mem_append_right _ (taught.all _ member)⟩

variable {phases : List (Nat × Phase)}

theorem named [distinct : Distinct phases] : Named phases := distinct.named

/-- The phase with this name, which belongs to this skill. -/
theorem phase_of (skill : Skill) [taught : Taught skill phases] {name : Nat} {what : Phase} (is_ : (phasesOf skill).lookup name = some what) : (name, what) ∈ phases := taught.all _ (mem_of_lookup is_)

theorem known_multiplying [taught : Taught .longMultiplication phases] : ∀ entry ∈ multiplying afterMultiplying, entry ∈ phases := fun _ member => taught.all _ (List.mem_append_right _ member)
theorem known_dividing [taught : Taught .longDivision phases] : ∀ entry ∈ dividingSteps afterDividing, entry ∈ phases := fun _ member => taught.all _ (List.mem_append_right _ member)
theorem known_gcd [taught : Taught .gcd phases] : ∀ entry ∈ gcdSteps afterGcd, entry ∈ phases := fun _ member => taught.all _ (List.mem_append_right _ member)

section Used

variable [Distinct phases] {places : Nat} {filled : List Nat} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)} {tape : Tape}

/-- Multiplying, as a step of these tasks. -/
theorem times_does [Taught .longMultiplication phases] {goal next kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterMultiplying) {first left total : Nat} (some_ : 0 < places) (kept_ : kept < 10 ^ places)
    (left_ : left < 10 ^ places) (fits : first * 10 ^ width left < 10 ^ places) (fits' : first * left + total < 10 ^ places)
    (rest : Does phases places next [first * left + total, kept] filled form verdict tape) : Does phases places mulCheck [left, 0, first, total, goal, kept] filled form verdict tape :=
  multiply_does named known_multiplying (by decide) few some_ kept_ goes (lt_width _) left_ fits fits' rest

theorem divided_does [Taught .longDivision phases] {goal next kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterDividing) {number divisor : Nat} (some_ : 0 < places) (kept_ : kept < 10 ^ places)
    (pos : 0 < divisor) (fits : 10 * number < 10 ^ places) (fits' : divisor < 10 ^ places)
    (rest : Does phases places next [number % divisor, 0, divisor, kept, number / divisor] filled form verdict tape) : Does phases places divUp [number, divisor, 0, divisor, goal, kept] filled form verdict tape :=
  divide_does named known_dividing (by decide) few some_ goes pos fits fits' kept_ rest

theorem common_does [Taught .gcd phases] [Taught .longDivision phases] {goal next extra : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterGcd) {first second : Nat} (some_ : 0 < places) (extra_ : extra < 10 ^ places)
    (fits : 10 * second < 10 ^ places) (fits' : 10 * first < 10 ^ places)
    (rest : Does phases places next [Nat.gcd first second] filled form verdict tape) : Does phases places gcdLoop [first, 0, second, goal, extra] filled form verdict tape :=
  gcd_does named known_gcd known_dividing (by decide) (by decide) few some_ goes (by decide) fits fits' extra_ rest

/-- Trying one divisor. What follows depends on the quotient and on what is left. -/
theorem tried_does [Taught .tryingDivisors phases] [Taught .longDivision phases] {code done found_ : Nat} (few : code < 10) (goes : (code, done) ∈ tryingSteps.afterTrying) (goes' : (code, found_) ∈ tryingSteps.afterFinding)
    {number divisor : Nat} (some_ : 0 < places) (fits : 10 * number < 10 ^ places) (pos : 0 < divisor) (small : divisor < 10 ^ places) {verdict : Nat → Option (Nat × Nat)}
    (over : number / divisor < divisor → Does phases places done [divisor] [1] (formOf [(1, number)]) verdict tape)
    (divides : divisor ≤ number / divisor → number % divisor = 0 → Does phases places found_ [divisor] [1] (formOf [(1, number)]) verdict tape)
    (later : divisor ≤ number / divisor → number % divisor ≠ 0 → Does phases places divUp [number, divisor + 1, 0, divisor + 1, 5, code] [1] (formOf [(1, number)]) verdict tape) :
    Does phases places divUp [number, divisor, 0, divisor, 5, code] [1] (formOf [(1, number)]) verdict tape := by
  have quotient := Nat.div_le_self number divisor
  have less := Nat.mod_lt number pos
  have ten : 10 ≤ 10 ^ places := Nat.pow_le_pow_right (n := 10) (i := 1) (by decide) some_
  refine divided_does (next := tryBack) (by decide) (by decide) some_ (by omega) pos (by omega) (by omega) ?_
  have ends : number / divisor < divisor → Does phases places 189 [divisor, code] [1] (formOf [(1, number)]) verdict tape := fun under =>
    .go (name' := done) (numbers' := [divisor]) (over under) named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, by rw [Run.digit_first few]; exact goes⟩ rfl rfl
  by_cases nothing : number % divisor = 0
  · refine .go (name' := 188) (numbers' := [number / divisor, divisor, code]) ?_ named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_eq nothing]⟩ rfl rfl
    by_cases under : number / divisor < divisor
    · exact .go (name' := 189) (numbers' := [divisor, code]) (ends under) named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_lt under]⟩ rfl rfl
    · have most := Nat.le_of_not_lt under
      refine .go (name' := 196) (numbers' := [divisor, code]) ?_ named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, (Nat.lt_or_eq_of_le most).elim (fun less => by rw [compare_gt less]) fun same => by rw [compare_eq same.symm]⟩ rfl rfl
      exact .go (name' := found_) (numbers' := [divisor]) (divides most nothing) named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, by rw [Run.digit_first few]; exact goes'⟩ rfl rfl
  · refine .go (name' := 187) (numbers' := [number / divisor, divisor, code]) ?_ named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_gt (Nat.pos_of_ne_zero nothing)]⟩ rfl rfl
    by_cases under : number / divisor < divisor
    · exact .go (name' := 189) (numbers' := [divisor, code]) (ends under) named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_lt under]⟩ rfl rfl
    · have most := Nat.le_of_not_lt under
      refine .go (name' := 195) (numbers' := [divisor, code]) ?_ named (phase_of .tryingDivisors rfl) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, (Nat.lt_or_eq_of_le most).elim (fun less => by rw [compare_gt less]) fun same => by rw [compare_eq same.symm]⟩ rfl rfl
      exact .go (later most nothing) named (phase_of .tryingDivisors rfl) (by room) (.add nofun nofun (first := divisor) (second := 1) find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl

/-- Writing a number at the end of the text. -/
theorem written_does [taught : Taught .textLine phases] {goal next number kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterWriting) (some_ : 0 < places) (kept_ : kept < 10 ^ places) (fits : 10 * number < 10 ^ places) (fits' : 10 < 10 ^ places)
    {past queue todo : List Letter} (started : past ≠ [] ∨ queue ≠ []) (rest : Does phases places next [number, kept] filled form verdict ⟨past, queue ++ spelled number, todo⟩) :
    Does phases places wrRaise [10, number, 1, goal, kept] filled form verdict ⟨past, queue, spelled number ++ todo⟩ :=
  write_does named taught.all (by decide) few some_ kept_ goes fits fits' started rest

end Used

end Ink.Ledger
