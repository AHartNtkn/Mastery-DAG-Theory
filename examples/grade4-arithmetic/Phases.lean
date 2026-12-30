import Steps

/-! The phases of all tasks that are made of several calculations.

The name of a phase is the number in its note. Some phases are steps that several tasks use: multiplying, dividing, finding the greatest common divisor, giving two fractions the same bottom, putting a
fraction in lowest terms, and comparing two numbers. The last two always end a task. The others each have a table that says where to go on afterwards. -/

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

abbrev answer := 41
abbrev lcmDivide := 45
abbrev lcmMultiply := 46
abbrev cmpLook := 51
abbrev primeBack := 61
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
abbrev factorBack := 172
abbrev partnerBack := 179

def afterMultiplying : List (Nat × Nat) := [(0, answer), (2, commonSecond), (3, commonBottom), (4, commonDone), (5, scaleTop), (6, mixedAnswer)]
def afterDividing : List (Nat × Nat) := [(0, gcdLoop), (1, lcmMultiply), (2, lowestBottom), (3, lowestDone), (4, improperAnswer), (5, primeBack), (6, divmodAnswer), (7, factorBack), (8, partnerBack)]
/-- Where to go on after writing a number in the text. -/
def afterWriting : List (Nat × Nat) := [(0, 176), (1, 183)]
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

/-- Divide by 2, 3, 4 and so on. If the quotient is smaller than the divisor, the number is prime. Otherwise it isn't if nothing is left. -/
def primeTask : List (Nat × Phase) := [
  (60, { next := keep [.form 1, .fixed 2, .fixed 0, .fixed 2, .fixed 5, .fixed 0], goes := .on divUp }),
  (primeBack, { next := keep [.reg 4, .reg 2, .reg 0], goes := .on 62 }),
  (62, { next := keep [.reg 2, .fixed 0, .reg 1], goes := .compared fun | .lt => 65 | _ => 63 }),
  (63, { next := keep [.reg 2], goes := .compared fun | .eq => 66 | _ => 64 }),
  (64, { op := some (.adds, .reg 0, .fixed 1), next := keep [.form 1, .result, .fixed 0, .result, .fixed 5, .fixed 0], goes := .on divUp }),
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

/-- Comparing, adding and subtracting fractions. -/
def fractionTasks : List (Nat × Phase) := [
  (100, { next := keep [.form 2, .form 4, .fixed 0], goes := .on 110 }),
  (101, { next := keep [.form 2, .form 4, .fixed 1], goes := .on 110 }),
  (102, { next := keep [.form 2, .form 4, .fixed 2], goes := .on 110 }),
  (120, { next := keep [.form 5, .form 6], goes := .on cmpLook }),
  (121, { op := some (.adds, .form 5, .form 6), writes := [(8, .result), (9, .form 7)], goes := .on lowest }),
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

/-- All factors of a number, in order. 1 always is one. Then divide by 2, 3, 4 and so on, and write down each number that leaves nothing over. When the quotient is smaller than the divisor, all the small factors are there.
Then go back down to 1. Each small factor has a partner, the quotient, and it is written down unless it is the same number. -/
def factorTask : List (Nat × Phase) := [
  (170, { puts := some (.letter (.digit 1)), next := keep [.fixed 2], goes := .on 171 }),
  (171, { next := keep [.form 1, .reg 0, .fixed 0, .reg 0, .fixed 7, .fixed 0], goes := .on divUp }),
  (factorBack, { next := keep [.reg 4, .reg 2, .reg 0], goes := .on 173 }),
  (173, { next := keep [.reg 2, .fixed 0, .reg 1], goes := .compared fun | .lt => 177 | _ => 174 }),
  (174, { next := keep [.reg 2], goes := .compared fun | .eq => 175 | _ => 176 }),
  (175, { puts := some (.letter (.sign comma)), next := keep [.power 1, .reg 0, .fixed 1, .fixed 0, .reg 0], goes := .on wrRaise }),
  (176, { op := some (.adds, .reg 0, .fixed 1), next := keep [.result], goes := .on 171 }),
  (177, { op := some (.takes, .reg 2, .fixed 1), next := keep [.result, .fixed 0], goes := .on 178 }),
  (178, { next := keep [.form 1, .reg 0, .fixed 0, .reg 0, .fixed 8, .fixed 0], goes := .compared fun | .eq => 184 | _ => divUp }),
  (partnerBack, { next := keep [.reg 4, .reg 2], goes := .compared fun | .eq => 180 | _ => 183 }),
  (180, { next := keep [.reg 0, .reg 1], goes := .compared fun | .eq => 183 | _ => 181 }),
  (181, { puts := some (.letter (.sign comma)), next := keep [.power 1, .reg 0, .fixed 1, .fixed 1, .reg 1], goes := .on wrRaise }),
  (183, { op := some (.takes, .reg 1, .fixed 1), next := keep [.result, .fixed 0], goes := .on 178 }),
  (184, {})]

def phases : List (Nat × Phase) := multiplying afterMultiplying ++ dividingSteps afterDividing ++ gcdSteps afterGcd ++ answering ++ multiplyTask ++ divmodTask ++ gcdTask ++ lcmTask ++ comparingSteps ++ compareTask ++ primeTask ++
  roundTask ++ worthTask ++ commonSteps ++ lowestSteps ++ fractionTasks ++ reduceTask ++ scaleTask ++ mixedTask ++ improperTask ++ toFractionTask ++ toDecimalTask ++ compareDecimalTask ++ writingSteps afterWriting ++ factorTask

theorem named : Named phases := by unfold Named; decide +kernel

theorem known_multiplying : ∀ entry ∈ multiplying afterMultiplying, entry ∈ phases := fun _ member => by simp only [phases, List.mem_append, member, true_or]
theorem known_dividing : ∀ entry ∈ dividingSteps afterDividing, entry ∈ phases := fun _ member => by simp only [phases, List.mem_append, member, true_or, or_true]
theorem known_gcd : ∀ entry ∈ gcdSteps afterGcd, entry ∈ phases := fun _ member => by simp only [phases, List.mem_append, member, true_or, or_true]

theorem known_writing : ∀ entry ∈ writingSteps afterWriting, entry ∈ phases := fun _ member => by simp only [phases, List.mem_append, member, true_or, or_true]

/-- The phase with this name. -/
theorem phase_of {name : Nat} {what : Phase} (is_ : phases.lookup name = some what) : (name, what) ∈ phases := mem_of_lookup is_

section Used

variable {places : Nat} {filled : List Nat} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)} {tape : Tape}

/-- Multiplying, as a step of these tasks. -/
theorem times_does {goal next kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterMultiplying) {first left total : Nat} (some_ : 0 < places) (kept_ : kept < 10 ^ places)
    (left_ : left < 10 ^ places) (fits : first * 10 ^ width left < 10 ^ places) (fits' : first * left + total < 10 ^ places)
    (rest : Does phases places next [first * left + total, kept] filled form verdict tape) : Does phases places mulCheck [left, 0, first, total, goal, kept] filled form verdict tape :=
  multiply_does named known_multiplying (by decide) few some_ kept_ goes (lt_width _) left_ fits fits' rest

theorem divided_does {goal next kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterDividing) {number divisor : Nat} (some_ : 0 < places) (kept_ : kept < 10 ^ places)
    (pos : 0 < divisor) (fits : 10 * number < 10 ^ places) (fits' : divisor < 10 ^ places)
    (rest : Does phases places next [number % divisor, 0, divisor, kept, number / divisor] filled form verdict tape) : Does phases places divUp [number, divisor, 0, divisor, goal, kept] filled form verdict tape :=
  divide_does named known_dividing (by decide) few some_ goes pos fits fits' kept_ rest

theorem common_does {goal next extra : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterGcd) {first second : Nat} (some_ : 0 < places) (extra_ : extra < 10 ^ places)
    (fits : 10 * second < 10 ^ places) (fits' : 10 * first < 10 ^ places)
    (rest : Does phases places next [Nat.gcd first second] filled form verdict tape) : Does phases places gcdLoop [first, 0, second, goal, extra] filled form verdict tape :=
  gcd_does named known_gcd known_dividing (by decide) (by decide) few some_ goes (by decide) fits fits' extra_ rest

/-- Writing a number at the end of the text. -/
theorem written_does {goal next number kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterWriting) (some_ : 0 < places) (kept_ : kept < 10 ^ places) (fits : 10 * number < 10 ^ places) (fits' : 10 < 10 ^ places)
    {past queue todo : List Letter} (started : past ≠ [] ∨ queue ≠ []) (rest : Does phases places next [number, kept] filled form verdict ⟨past, queue ++ spelled number, todo⟩) :
    Does phases places wrRaise [10, number, 1, goal, kept] filled form verdict ⟨past, queue, spelled number ++ todo⟩ :=
  write_does named known_writing (by decide) few some_ kept_ goes fits fits' started rest

end Used

end Ink.Ledger
