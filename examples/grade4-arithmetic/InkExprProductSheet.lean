import InkExprProductOperands

/-! The loaded product cells coincide with the standalone multiplication worksheet. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink InkDecimal InkBand InkMultiply
open InkTranslate (translate)

private theorem indexOf (u k : Int) (lo : 0 ≤ u) (positive : 0 < k)
    (divisible : u % k = 0) : u = k * ((u/k).toNat : Int) := by
  have nonnegative : 0 ≤ u/k := Int.ediv_nonneg lo (Int.le_of_lt positive)
  have decomposition := Int.emod_add_mul_ediv u k
  rw [divisible, Int.zero_add] at decomposition
  rw [Int.toNat_of_nonneg nonnegative]
  omega

private theorem templateMultiplicand (left right width i : Nat) (hi : i < width) :
    (displayOperands left right 0 width width).ink (2*(i : Int),-4) = some (digitGlyph (digitAt left i)) ∧
    (displayOperands left right 0 width width).ink (2*(i : Int),-3) = some (digitGlyph 0) := by
  constructor
  · simp [displayOperands, hi, show 0 ≤ 2*(i : Int) by omega]
  · simp [displayOperands, hi, show 0 ≤ 2*(i : Int) by omega, digitAt, units]

private theorem templateMultiplier (left right width i : Nat) (hi : i < width) :
    (displayOperands left right 0 width width).ink (0, height i) = some (digitGlyph (digitAt right i)) ∧
    (displayOperands left right 0 width width).ink (0, height i-2) = some (digitGlyph 0) ∧
    (displayOperands left right 0 width width).ink (0, height i+3) = some (digitGlyph 0) := by
  have idx : (height i/7).toNat = i := by simp [height]
  have first : 0 ≤ height i := by unfold height; omega
  have inside : height i < height width := by unfold height; omega
  have span : height i+7 ≤ height width := by unfold height; omega
  have four : (height i+4)%7 ≠ 0 := by unfold height; omega
  have two : (height i+2)%7 ≠ 0 := by unfold height; omega
  have div : height i%7 = 0 := by unfold height; omega
  have shift : (height i+7)%7 = 0 := by unfold height; omega
  have no₁ : height i ≠ -4 ∧ height i ≠ -3 := by omega
  have no₂ : height i-2 ≠ -4 ∧ height i-2 ≠ -3 := by omega
  have no₃ : height i+3 ≠ -4 ∧ height i+3 ≠ -3 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [displayOperands, no₁, idx, first, inside, four, two, div]
  · have c₂ : height i-2+2 = height i := by omega
    have c₄ : height i-2+4 = height i+2 := by omega
    simp [displayOperands, no₂, c₂, c₄, two, div, first, inside]
  · have c₄ : height i+3+4 = height i+7 := by omega
    simp [displayOperands, no₃, c₄, show 0 ≤ height i+7 by omega, shift, span]

/-- These are exactly the product template's two operand rows and three header
cells per multiplier digit. The first multiplicand cell also supplies the
template's initial shift position. -/
theorem productWorksheet_of_load (input leftBoard : Board limits) (x : Int)
    (width rhs lhs left right : Nat) (positive : 0 < width)
    (rightLoaded : LoadedPrefix input width rhs (paddedDigits right width)
      (multiplierSites x) width leftBoard.ink)
    (board : Board limits)
    (leftLoaded : LoadedPrefix leftBoard width lhs (paddedDigits left width)
      (multiplicandSites x) width board.ink)
    (blank : ∀ u v : Int, x-2 ≤ u → 16 ≤ v →
      input.ink (u,v) = none) :
    OnWorksheet (translate (-x) (-20) board) (displayOperands left right 0 width width) width := by
  intro u v ulo vlo vhi
  let p : Site := (x+u,v+20)
  have atSite : (translate (-x) (-20) board).ink (u,v) = board.ink p := by
    simp [translate, p, Int.sub_eq_add_neg, Int.add_comm]
  have safeR : ¬ SourceMarks width rhs (paddedDigits right width).length p := by
    unfold SourceMarks
    rintro (bad | bad)
    · have eq := congrArg Prod.snd bad
      dsimp [p] at eq
      omega
    · dsimp [p] at bad
      omega
  have safeL : ¬ SourceMarks width lhs (paddedDigits left width).length p := by
    unfold SourceMarks
    rintro (bad | bad)
    · have eq := congrArg Prod.snd bad
      dsimp [p] at eq
      omega
    · dsimp [p] at bad
      omega
  have noCross (i j : Nat) (a b : Digit → Glyph limits)
      (ha : multiplicandSites x i p = some a) (hb : multiplierSites x j p = some b) : False := by
    have low := multiplicandSupport ha
    have high := multiplierSupport hb
    rcases low with low | low <;> rcases high with high | high | high <;>
      have eq := congrArg Prod.snd (low.symm.trans high) <;> dsimp [height] at eq <;> omega
  have mulLeft (i : Nat) (hi : i < width) (f : Digit → Glyph limits)
      (atLeft : multiplicandSites x i p = some f) :
      board.ink p = (displayOperands left right 0 width width).ink (u,v) := by
    have phys := leftLoaded.destination i (by simpa using hi) p f atLeft
    rw [ite_eq_left hi] at phys
    have hIndex : i < (paddedDigits left width).length := by simpa using hi
    have leftDigit : (paddedDigits left width)[i] = digitAt left i := by
      have look := paddedDigits_get left width i
      simpa [List.getElem?_eq_getElem (show i < (paddedDigits left width).length by simpa using hi),
        hi] using look
    rcases multiplicandSupport atLeft with atSeed | atDigit
    · have ux : u = 2*(i : Int) := by have eq := congrArg Prod.fst atSeed; dsimp [p] at eq; omega
      have vy : v = -3 := by have eq := congrArg Prod.snd atSeed; dsimp [p] at eq; omega
      have zero : f = fun _ => digitGlyph 0 := by simpa [atSeed, multiplicandSites] using atLeft.symm
      rw [phys, zero, ux, vy]
      exact (templateMultiplicand left right width i hi).2.symm
    · have ux : u = 2*(i : Int) := by have eq := congrArg Prod.fst atDigit; dsimp [p] at eq; omega
      have vy : v = -4 := by have eq := congrArg Prod.snd atDigit; dsimp [p] at eq; omega
      have decode : f = digitGlyph := by simpa [atDigit, multiplicandSites] using atLeft.symm
      rw [phys, decode, ux, vy, leftDigit]
      exact (templateMultiplicand left right width i hi).1.symm
  have mulRight (i : Nat) (hi : i < width) (f : Digit → Glyph limits)
      (atRight : multiplierSites x i p = some f) :
      board.ink p = (displayOperands left right 0 width width).ink (u,v) := by
    rw [leftLoaded.outside p safeL (fun j _ => by
      cases visible : multiplicandSites x j p with
      | none => rfl
      | some a => exact False.elim (noCross j i a f visible atRight))]
    have phys := rightLoaded.destination i (by simpa using hi) p f atRight
    rw [ite_eq_left hi] at phys
    have hIndex : i < (paddedDigits right width).length := by simpa using hi
    have rightDigit : (paddedDigits right width)[i] = digitAt right i := by
      have look := paddedDigits_get right width i
      simpa [List.getElem?_eq_getElem (show i < (paddedDigits right width).length by simpa using hi),
        hi] using look
    rcases multiplierSupport atRight with atShift | atCarry | atHeader
    · have ux : u = 0 := by have eq := congrArg Prod.fst atShift; dsimp [p] at eq; omega
      have vy : v = height i+3 := by have eq := congrArg Prod.snd atShift; dsimp [p] at eq; omega
      have zero : f = fun _ => digitGlyph 0 := by simpa [atShift, multiplierSites] using atRight.symm
      rw [phys, zero, ux, vy]
      exact (templateMultiplier left right width i hi).2.2.symm
    · have ux : u = 0 := by have eq := congrArg Prod.fst atCarry; dsimp [p] at eq; omega
      have vy : v = height i-2 := by have eq := congrArg Prod.snd atCarry; dsimp [p] at eq; omega
      have zero : f = fun _ => digitGlyph 0 := by simpa [atCarry, multiplierSites] using atRight.symm
      rw [phys, zero, ux, vy]
      exact (templateMultiplier left right width i hi).2.1.symm
    · have ux : u = 0 := by have eq := congrArg Prod.fst atHeader; dsimp [p] at eq; omega
      have vy : v = height i := by have eq := congrArg Prod.snd atHeader; dsimp [p] at eq; omega
      have decode : f = digitGlyph := by
        simpa [atHeader, multiplierSites, show 20+height i ≠ 23+height i by omega,
          show 20+height i ≠ 18+height i by omega] using atRight.symm
      rw [phys, decode, ux, vy, rightDigit]
      exact (templateMultiplier left right width i hi).1.symm
  change (translate (-x) (-20) board).ink (u,v) = (displayOperands left right 0 width width).ink (u,v)
  rw [atSite]
  by_cases hasLeft : ∃ i < width, ∃ f, multiplicandSites x i p = some f
  · obtain ⟨i,hi,f,seen⟩ := hasLeft
    exact mulLeft i hi f seen
  · by_cases hasRight : ∃ i < width, ∃ f, multiplierSites x i p = some f
    · obtain ⟨i,hi,f,seen⟩ := hasRight
      exact mulRight i hi f seen
    · have leftNone (i : Nat) (hi : i < width) : multiplicandSites x i p = none := by
        cases h : multiplicandSites x i p with
        | none => rfl
        | some f => exact False.elim (hasLeft ⟨i,hi,f,h⟩)
      have rightNone (i : Nat) (hi : i < width) : multiplierSites x i p = none := by
        cases h : multiplierSites x i p with
        | none => rfl
        | some f => exact False.elim (hasRight ⟨i,hi,f,h⟩)
      rw [leftLoaded.outside p safeL (fun i hi => leftNone i (by simpa using hi)),
        rightLoaded.outside p safeR (fun i hi => rightNone i (by simpa using hi)),
        blank _ _ (by omega) (by omega)]
      unfold displayOperands
      dsimp
      split
      · rename_i selected
        obtain ⟨rfl, up, even, within⟩ := selected
        let i := (u/2).toNat
        have index : u = 2*(i : Int) := indexOf u 2 up (by decide) even
        have inside : i < width := by omega
        refine False.elim (hasLeft ⟨i,inside,digitGlyph,?_⟩)
        simp [p, index, multiplicandSites]
      · split
        · rename_i selected
          obtain ⟨rfl, up, even, within⟩ := selected
          let i := (u/2).toNat
          have index : u = 2*(i : Int) := indexOf u 2 up (by decide) even
          have inside : i < width := by omega
          refine False.elim (hasLeft ⟨i,inside,(fun _ => digitGlyph 0),?_⟩)
          simp [p, index, multiplicandSites]
        · split
          · rename_i selected
            obtain ⟨rfl, up, bounded, aligned⟩ := selected
            let j := ((v+4)/7).toNat
            have index : v+4 = height j := indexOf (v+4) 7 up (by decide) aligned
            have upper : j ≤ width := by unfold height at *; omega
            by_cases zero : j = 0
            · have v0 : v = -4 := by simp [zero, height] at index; omega
              exact False.elim (hasLeft ⟨0,positive,digitGlyph,by simp [p, v0, multiplicandSites]⟩)
            · let i := j-1
              have inside : i < width := by dsimp [i]; omega
              have row : v+20 = 23+height i := by dsimp [height, i] at *; omega
              exact False.elim (hasRight ⟨i,inside,(fun _ => digitGlyph 0),by simp [p, row, multiplierSites]⟩)
          · split
            · rename_i selected
              obtain ⟨rfl, up, bounded, aligned⟩ := selected
              let i := ((v+2)/7).toNat
              have index : v+2 = height i := indexOf (v+2) 7 up (by decide) aligned
              have inside : i < width := by unfold height at *; omega
              have row : v+20 = 18+height i := by omega
              exact False.elim (hasRight ⟨i,inside,(fun _ => digitGlyph 0),by simp [p, row, multiplierSites]⟩)
            · split
              · rename_i selected
                obtain ⟨rfl, up, bounded, aligned⟩ := selected
                let i := (v/7).toNat
                have index : v = height i := indexOf v 7 up (by decide) aligned
                have inside : i < width := by unfold height at *; omega
                have row : v+20 = 20+height i := by omega
                exact False.elim (hasRight ⟨i,inside,digitGlyph,by
                  simp [p, row, multiplierSites, show 20+height i ≠ 23+height i by omega,
                    show 20+height i ≠ 18+height i by omega]⟩)
              · rfl
end Grade4.InkExpr
