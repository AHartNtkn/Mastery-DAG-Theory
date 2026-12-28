import InkCompactDivide
import InkDividePreparation

/-! Cold preparation and reproducible trace measurements for the division experiment. -/

set_option autoImplicit false
set_option maxRecDepth 10000

open Ink Ink.Procedure Ink.Preparation SkillModel Grade4 Grade4.InkDecimal

theorem compactDivision_cold {mastered : Code limits → Prop} :
    Achievable weights mastered InkCompactDivide.program 495 109 := by
  refine ⟨InkCompactDivide.program, Equivalent.refl _, ?_⟩
  have charge : InkDivide.coldCharge InkCompactDivide.program = (495, 109) := by decide +kernel
  simpa only [charge] using InkDivide.derives_cold (mastered := mastered) InkCompactDivide.program _

/-- Cost of assembling a binding from raw rows, with no previously mastered facts. -/
private def rawDemand : Code limits → Nat
  | .inferAt table _ => max 1 table.items.length
  | _ => 1

private def isMove : Action limits → Bool
  | .move _ => true
  | _ => false

private def traceCosts (trace : Trace (Code limits)) (actions : List (Action limits)) : List Nat :=
  let ticks := (trace.map Moment.ticks).sum
  let demand := (trace.map fun moment => (moment.direct.map rawDemand).getD 0).sum
  let live := trace.foldl (fun peak moment =>
    max peak (moment.shared + (moment.attention.map fun frame => (frame.map rawDemand).sum).sum)) 0
  [ticks + demand, live, (trace.map Moment.marks).sum, ticks, actions.countP isMove]

private def runMeasured (program : Code limits) (board : Board limits) (expected : Nat × Nat) :
    Option (List Nat) := do
  let ((output, committed), actions, trace) ← evaluate 10000 program board
  guard (committed && InkDivide.readout output == some expected)
  return traceCosts trace actions

private def report (source : String) (a b : Nat) (board : Board limits) : IO Unit := do
  let expected := (a / b, a % b)
  match runMeasured InkDivide.program board expected, runMeasured InkCompactDivide.program board expected with
  | some baseline, some compact =>
    IO.println (String.intercalate "," ([source, toString a, toString b] ++
      (baseline ++ compact).map toString))
  | _, _ => throw (IO.userError s!"Division failed for {source} input {a} ÷ {b}")

private def publicCase (source : String) (a b : Nat) : IO Unit := do
  if positive : 0 < b then
    report source a b (InkDivide.display (a, ⟨b, positive⟩))
  else throw (IO.userError "The divisor must be positive")

/-- The five-column worksheet for 00095 ÷ 00187, measured separately from the public display. -/
private def paddedCase : Board limits :=
  let dividend : List Digit := [0, 0, 0, 9, 5]
  let divisor : List Digit := [7, 8, 1, 0, 0]
  ⟨fun (x,y) =>
    if x ≤ -2 ∧ y = 0 then dividend[(-x-2).toNat]?.map digitGlyph
    else if 0 ≤ x ∧ y = -2 then divisor[x.toNat]?.map digitGlyph
    else if 0 ≤ x ∧ x < 5 ∧ y = 0 then some (digitGlyph 0)
    else none, (0, 0)⟩

/-- Read frozen cases as split, dividend, divisor from standard input. -/
def main : IO Unit := do
  IO.println "source,a,b,baseline_work,baseline_live,baseline_marks,baseline_ticks,baseline_moves,compact_work,compact_live,compact_marks,compact_ticks,compact_moves"
  publicCase "public" 95 187
  report "padded" 95 187 paddedCase
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn "," with
    | [source, a, b] =>
      match a.toNat?, b.toNat? with
      | some dividend, some divisor => publicCase source dividend divisor
      | _, _ => throw (IO.userError s!"Invalid operands in {line}")
    | _ => throw (IO.userError s!"Expected split,dividend,divisor in {line}")
