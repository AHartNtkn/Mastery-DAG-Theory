import InkExprPanelLoad
import InkExprDigits

/-! The two live operands at a binary expression token. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink InkDecimal InkBand

structure BinaryCue (input : Board limits) (width lhs rhs token : Nat)
    (tokens : List Token) (left right : Nat) : Prop where
  positions : lhs < rhs ∧ rhs < token ∧ token < tokens.length
  cursor : input.pos = (anchor width token,0)
  rightSource : Source input width rhs token tokens (paddedDigits right width) 0
  leftValue : ∀ i ≤ width,
    input.ink (anchor width lhs+(i : Int),2) = (paddedDigits left width)[i]?.map digitGlyph
  leftProgress : ∀ i ≤ width, input.ink (anchor width lhs+(i : Int),3) = none
  earlier : ∀ i, lhs ≤ i → i < rhs →
    (input.ink (anchor width i,-2)).isSome = decide (lhs < i)
  completed : ∀ i, lhs ≤ i → i ≤ token →
    (input.ink (anchor width i,-1)).isSome = decide (i < token)


theorem BinaryCue.leftAfterRight {input output : Board limits} {width lhs rhs token : Nat}
    {tokens : List Token} {left right : Nat} {sites : Destination}
    (cue : BinaryCue input width lhs rhs token tokens left right)
    (loaded : LoadedPrefix input width rhs (paddedDigits right width) sites width output.ink)
    (outsideRail : ∀ i (p : Site) f, sites i p = some f → p.2 < -2 ∨ 3 < p.2)
    (popped : ∀ i, rhs ≤ i → i < token → (output.ink (anchor width i,-2)).isSome) :
    Source output width lhs token tokens (paddedDigits left width) 0 := by
  obtain ⟨lhsBefore, rhsBefore, tokenWithin⟩ := cue.positions
  have widthPitch : (width : Int) < pitch width := by simp [pitch]; omega
  have nextLe : anchor width (lhs+1) ≤ anchor width rhs := by
    by_cases same : lhs+1 = rhs
    · rw [same]
      exact Int.le_refl _
    · exact Int.le_of_lt (anchor_strict width (by omega))
  rw [anchor_succ] at nextLe
  have same (p : Site) (lo : -2 ≤ p.2) (hi : p.2 ≤ 3)
      (pop : p ≠ (anchor width rhs,-2)) (progress : p.2 ≠ 3 ∨ p.1 < anchor width rhs) :
      output.ink p = input.ink p := by
    apply loaded.outside
    · rintro (h | h)
      · exact pop h
      · omega
    · intro i _
      cases visible : sites i p with
      | none => rfl
      | some f => have bad := outsideRail i p f visible; omega
  refine ⟨cue.rightSource.rail.congr (fun u => same (u,0) (by dsimp; omega)
      (by dsimp; omega) (by simp) (Or.inl (by dsimp; omega))), ?_, ?_, ?_, ?_⟩
  · intro i lo hi
    rw [same _ (by dsimp; omega) (by dsimp; omega) (by simp) (Or.inl (by dsimp; omega))]
    exact cue.completed i lo hi
  · intro i lo hi
    by_cases before : i < rhs
    · have distinct : anchor width i ≠ anchor width rhs := by
        have lt := anchor_strict width before
        omega
      rw [same _ (by dsimp; omega) (by dsimp; omega) (by simp [distinct]) (Or.inl (by dsimp; omega))]
      exact cue.earlier i lo before
    · simpa [show lhs < i by omega] using popped i (by omega) hi
  · intro i hi
    rw [same _ (by dsimp; omega) (by dsimp; omega) (by simp) (Or.inl (by dsimp; omega))]
    exact cue.leftValue i (by simpa using hi)
  · intro i hi
    have inside : i ≤ width := by simpa using hi
    rw [same _ (by dsimp; omega) (by dsimp; omega) (by simp) (Or.inr (by dsimp; omega)),
      cue.leftProgress i inside]
    simp

end Grade4.InkExpr
