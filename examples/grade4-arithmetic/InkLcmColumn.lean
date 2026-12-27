import InkLcm

/-! Local digit writes of the two LCM lane walks. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkLcm
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy_runs)

def writtenByColumn (x y u v : Int) : Prop :=
  (u,v) = (x,y+1) ∨ (u,v) = (x+1,y+1) ∨ (u,v) = (x+4,y+2) ∨
    (u,v) = (x,y+3) ∨ (u,v) = (x,y+4)

private theorem writtenSample (b : Board limits) (dst src : Offset limits) (g : Glyph limits) :
    sample (write b dst g) src = if src.val = dst.val then some g else sample b src := by
  have eq : shift b.pos src.val = shift b.pos dst.val ↔ src.val = dst.val := by
    simp [shift,Prod.mk.injEq]
    exact Prod.ext_iff.symm
  simp [sample,write,eq]

theorem copyColumn_runs (b : Board limits) (x y : Int) (a d : Digit)
    (cursor : b.pos = (x,y))
    (aCue : sample b base = some (digitGlyph a)) (dCue : sample b multiple = some (digitGlyph d))
    (aBlank : sample b nextBase = none) (dBlank : sample b nextMultiple = none) :
    ∃ out actions, Runs copyColumn b (out,true) actions ∧ out.pos = (x+4,y) ∧
      read out x (y+3) = some (digitGlyph a) ∧ read out x (y+4) = some (digitGlyph d) ∧
      (∀ u v, ¬ writtenByColumn x y u v → read out u v = read b u v) := by
  let first := write b nextBase (digitGlyph a)
  let done := write first nextMultiple (digitGlyph d)
  have markBase : fill copyBase b = some first :=
    unary_fill (apply := fun d : Digit => d) rfl aBlank
      (by simp [copyBase,List.mapM,List.mapM.loop,bind,Option.bind,pure,aCue])
  have markMultiple : fill copyMultiple first = some done :=
    unary_fill (apply := fun d : Digit => d) rfl
      (by simpa [copyMultiple,first,writtenSample] using dBlank)
      (by simp [copyMultiple,first,List.mapM,List.mapM.loop,bind,Option.bind,pure,writtenSample,dCue])
  obtain ⟨out,moves,walked,same,position⟩ := walkBy_runs east 4 done
  obtain ⟨actions,ran⟩ := runs_then ⟨_,standalone_lookup_runs markBase⟩
    (runs_then ⟨_,standalone_lookup_runs markMultiple⟩ ⟨moves,walked⟩)
  refine ⟨out,actions,ran,?_,?_,?_,?_⟩
  · simp [position,done,first,write,cursor,shift]
  · simp [InkDecimal.read,same,done,first,write,cursor,shift]
  · simp [InkDecimal.read,same,done,first,write,cursor,shift]
  · intro u v unused
    have nBase : (u,v) ≠ (x,y+3) := fun e => unused (.inr (.inr (.inr (.inl e))))
    have nMultiple : (u,v) ≠ (x,y+4) := fun e => unused (.inr (.inr (.inr (.inr e))))
    simp [InkDecimal.read,same,done,first,write,cursor,shift,nBase,nMultiple]

theorem addColumn_runs (b : Board limits) (x y : Int) (a d : Digit) (c : Carry)
    (cursor : b.pos = (x,y))
    (aCue : sample b base = some (digitGlyph a)) (dCue : sample b multiple = some (digitGlyph d))
    (cCue : sample b carry = some (carryGlyph c))
    (pBlank : sample b pair = none) (tBlank : sample b total = none)
    (dBlank : sample b nextMultiple = none) (cBlank : sample b nextCarry = none)
    (aBlank : sample b nextBase = none) :
    let s := columnSum (pairSum a d) c
    ∃ out actions, Runs addColumn b (out,true) actions ∧ out.pos = (x+4,y) ∧
      read out x (y+3) = some (digitGlyph a) ∧
      read out x (y+4) = some (digitGlyph (lowDigit s)) ∧
      read out (x+4) (y+2) = some (carryGlyph (highCarry s)) ∧
      (∀ u v, ¬ writtenByColumn x y u v → read out u v = read b u v) := by
  let p := pairSum a d
  let s := columnSum p c
  let paired := write b pair (glyph (by decide) p)
  let summed := write paired total (glyph (by decide) s)
  let digitWritten := write summed nextMultiple (digitGlyph (lowDigit s))
  let carried := write digitWritten nextCarry (carryGlyph (highCarry s))
  let done := write carried nextBase (digitGlyph a)
  have findPair : fill pairFacts b = some paired :=
    binary_fill (apply := pairSum) rfl pBlank
      (by simp [pairFacts,InkMultiply.placeTable,List.mapM,List.mapM.loop,bind,Option.bind,pure,aCue,dCue])
  have findTotal : fill totalFacts paired = some summed :=
    binary_fill (apply := columnSum) rfl
      (by simp [totalFacts,paired,writtenSample,tBlank])
      (by simp [totalFacts,paired,List.mapM,List.mapM.loop,bind,Option.bind,pure,writtenSample,cCue])
  have writeDigit : fill digitFacts summed = some digitWritten :=
    unary_fill (apply := lowDigit) rfl
      (by simp [digitFacts,summed,paired,writtenSample,dBlank])
      (by simp [digitFacts,summed,List.mapM,List.mapM.loop,bind,Option.bind,pure,writtenSample])
  have writeCarry : fill carryFacts digitWritten = some carried :=
    unary_fill (apply := highCarry) rfl
      (by simp [carryFacts,digitWritten,summed,paired,writtenSample,cBlank])
      (by simp [carryFacts,digitWritten,summed,List.mapM,List.mapM.loop,bind,Option.bind,pure,writtenSample])
  have writeBase : fill copyBase carried = some done :=
    unary_fill (apply := fun d : Digit => d) rfl
      (by simp [copyBase,carried,digitWritten,summed,paired,writtenSample,aBlank])
      (by simp [copyBase,carried,digitWritten,summed,paired,List.mapM,List.mapM.loop,bind,Option.bind,pure,writtenSample,aCue])
  obtain ⟨out,moves,walked,same,position⟩ := walkBy_runs east 4 done
  obtain ⟨actions,ran⟩ := runs_then ⟨_,standalone_lookup_runs findPair⟩
    (runs_then ⟨_,standalone_lookup_runs findTotal⟩
    (runs_then ⟨_,standalone_lookup_runs writeDigit⟩
    (runs_then ⟨_,standalone_lookup_runs writeCarry⟩
    (runs_then ⟨_,standalone_lookup_runs writeBase⟩ ⟨moves,walked⟩))))
  refine ⟨out,actions,ran,?_,?_,?_,?_,?_⟩
  · simp [position,done,carried,digitWritten,summed,paired,write,cursor,shift]
  · simp [InkDecimal.read,same,done,carried,digitWritten,summed,paired,write,cursor,shift]
  · simp [InkDecimal.read,same,done,carried,digitWritten,summed,paired,write,cursor,shift,p,s]
  · simp [InkDecimal.read,same,done,carried,digitWritten,summed,paired,write,cursor,shift,p,s]
  · intro u v unused
    have nPair : (u,v) ≠ (x,y+1) := fun e => unused (.inl e)
    have nTotal : (u,v) ≠ (x+1,y+1) := fun e => unused (.inr (.inl e))
    have nCarry : (u,v) ≠ (x+4,y+2) := fun e => unused (.inr (.inr (.inl e)))
    have nBase : (u,v) ≠ (x,y+3) := fun e => unused (.inr (.inr (.inr (.inl e))))
    have nMultiple : (u,v) ≠ (x,y+4) := fun e => unused (.inr (.inr (.inr (.inr e))))
    simp [InkDecimal.read,same,done,carried,digitWritten,summed,paired,write,cursor,shift,
      nPair,nTotal,nCarry,nBase,nMultiple]

end Grade4.InkLcm
