import InkGcdTracks
import InkBand

/-! Euclid's algorithm with each remainder computed by the shared long division program. -/

set_option autoImplicit false

namespace Grade4.InkGcd
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

private abbrev divisorPort := offset 0 (-2)

def scanDivisor : Code limits :=
  .sweep (.isGlyph divisorPort (digitGlyph 0)) (.move east .stop) .stop

def rewindDivisor : Code limits :=
  .sweep (.occupied (offset (-1) (-2))) (.move west .stop) .stop

/-- The cursor is on the first nonzero divisor digit. The next Euclidean pair is
formed by dividing and copying the old divisor and the computed remainder. -/
def iteration : Code limits :=
  append rewindDivisor
    (append InkDivide.program (append handoff scanDivisor))

/-- The divisor scan stops on an occupied digit exactly when the divisor is positive. -/
def program : Code limits :=
  append scanDivisor (.sweep (.occupied divisorPort) iteration .stop)

/-- Write the two input operands with an extra high place for long division. -/
def displayOperands (a b : Nat) : Board limits :=
  let cols := decimalColumns a b ++ [(0,0)]
  let left := (cols.map Prod.fst).reverse
  ⟨fun (x,y) =>
    if x ≤ -2 ∧ y = 0 then left[(-x-2).toNat]?.map digitGlyph
    else if 0 ≤ x then
      if y = 0 then cols[x.toNat]?.map (fun _ => digitGlyph 0)
      else if y = -2 then cols[x.toNat]?.map (digitGlyph ∘ Prod.snd)
      else none
    else none, (0,0)⟩

def display (input : GcdLcmInput) : Board limits :=
  displayOperands input.1.val input.2.val

/-- Read a little-endian digit row of known length. -/
def readDigits (board : Board limits) (x y : Int) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let digit ← InkDecimal.read board x y
    guard (digit.val < 10)
    let rest ← readDigits board (x+1) y n
    pure (digit.val + 10 * rest)

/-- At halt the cursor is one column past the zero divisor. Decode the live
dividend, which occupies exactly that many cells ending at column -2. -/
def readDigitsResult (board : Board limits) : Option Nat := do
  let width := board.pos.1.toNat
  guard (0 < width)
  guard ((InkDecimal.read board (-(width : Int)-2) board.pos.2).isNone)
  readDigits board (-(width : Int)-1) board.pos.2 width

/-- Read a completed positive-input answer below the original worksheet. -/
def readout (board : Board limits) : Option Nat := do
  guard (board.pos.2 < 0)
  readDigitsResult board

end Grade4.InkGcd
