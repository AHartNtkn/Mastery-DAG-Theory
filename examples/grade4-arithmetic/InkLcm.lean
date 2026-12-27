import InkFractionOrder
import InkMultiplyLayout
import InkGcd

/-! List multiples in increasing order, advancing the lagging row. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkLcm
open Ink Ink.Procedure Ink.Preparation InkDecimal
open InkBand (east west)
open InkDivide (walkBy)
open InkGcd (seq scan)
open InkMultiply (width digitAt)

abbrev base := offset 0 (-4)
abbrev multiple := offset 0 (-3)
abbrev pair := offset 0 1
abbrev total := offset 1 1
abbrev carry := offset 0 2
abbrev nextCarry := offset 4 2
abbrev nextBase := offset 0 3
abbrev nextMultiple := offset 0 4
abbrev order := InkFractionOrder.currentOrder

def carrySeed : Table limits :=
  ⟨carry,[],by simp,by simp,by decide,[(carryGlyph 0,[])],by decide,by simp⟩

def compareSeed : Table limits :=
  ⟨order,[],by simp,by simp,by decide,[(digitGlyph 1,[])],by decide,by simp⟩

def copyBase : Table limits :=
  ⟨nextBase,[base],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) (fun d : Digit => d),by decide,by decide +kernel⟩

def copyMultiple : Table limits :=
  ⟨nextMultiple,[multiple],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) (fun d : Digit => d),by decide,by decide +kernel⟩

def pairFacts : Table limits := InkMultiply.placeTable pairTable pair [base,multiple]
  (by decide) (by decide) rfl

def totalFacts : Table limits :=
  ⟨total,[pair,carry],by decide,by decide,by decide,
    binaryRows (by decide) (by decide) (by decide) columnSum,by decide,by decide +kernel⟩

def digitFacts : Table limits :=
  ⟨nextMultiple,[total],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) lowDigit,by decide,by decide +kernel⟩

def carryFacts : Table limits :=
  ⟨nextCarry,[total],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) highCarry,by decide,by decide +kernel⟩

def retreat : Code limits := .sweep (.occupied (offset (-4) (-3))) (walkBy west 4) .stop

def copyColumn : Code limits :=
  .inferAt copyBase (.inferAt copyMultiple (walkBy east 4))

def addColumn : Code limits :=
  .inferAt pairFacts (.inferAt totalFacts (.inferAt digitFacts (.inferAt carryFacts
    (.inferAt copyBase (walkBy east 4)))))

/-- Each lane carries its own base forward. Only the chosen lane adds that
base to its current multiple. -/
def lane (advance : Bool) : Code limits :=
  if advance then .inferAt carrySeed (.sweep (.occupied multiple) addColumn retreat)
  else .sweep (.occupied multiple) copyColumn retreat

def update (advanceLeft : Bool) : Code limits :=
  seq [retreat, lane advanceLeft,walkBy east 2,lane (!advanceLeft),walkBy west 2,InkBand.climb 7]

def compareBand : Code limits := .inferAt compareSeed InkFractionOrder.compareRows

def band : Code limits := append compareBand
  (.sweep (.isGlyph order (digitGlyph 0)) (update true)
    (.sweep (.isGlyph order (digitGlyph 2)) (update false) .stop))

/-- At equality the cursor stays at the first blank column to the right of
the equal rows. An advance returns to the first column of a fresh band. -/
def program : Code limits := .sweep (.occupied base) band .stop

def worksheetWidth (a b : Nat) : Nat := width a + width b

/-- The two initial entries are the given bases. The same printed digits
identify each list's fixed increment. -/
def display (input : GcdLcmInput) : Board limits :=
  let a := input.1.val
  let b := input.2.val
  let w := worksheetWidth a b
  ⟨fun (x,y) =>
    if (y = -4 ∨ y = -3) ∧ 0 ≤ x ∧ x < 4*(w : Int) ∧ (x%4 = 0 ∨ x%4 = 2) then
      some (digitGlyph (digitAt (if x%4 = 0 then a else b) (x/4).toNat))
    else none,
    (0,0)⟩

def readDigits (board : Board limits) (x y : Int) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let d ← read board x y
    guard (d.val < 10)
    let higher ← readDigits board (x+4) y n
    some (d.val+10*higher)

def readout (board : Board limits) : Option Nat := do
  let (x,y) := board.pos
  guard (0 < x ∧ x%4 = 0 ∧ 0 ≤ y ∧ y%7 = 0)
  guard ((read board x (y-4)).isNone && (read board x (y-3)).isNone)
  guard (read board x (y-2) == some (digitGlyph 1))
  readDigits board 0 (y-3) (x/4).toNat

end Grade4.InkLcm
