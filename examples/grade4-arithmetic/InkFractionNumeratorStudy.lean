import InkFractionNumerator
import InkTriangle

/-! The numerator sum uses the same triangular addition facts as decimal
addition and the fraction comparator. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Grade4.InkFractionNumerator
open Ink Ink.Procedure Ink.Preparation InkDecimal

private def afterLookup (scope : Board limits → Prop) (table : Table limits) : Board limits → Prop :=
  fun board => ∃ prior, scope prior ∧ fill table prior = some board

private def columnScope (op : Operation) : Board limits → Prop :=
  fun board => SweepHead (afterLookup (Completed (combine op)) (seed op)) (.occupied left)
    (column op) board ∧ sees board (.occupied left) = true

private def sumScope (op : Operation) : Board limits → Prop :=
  match op with
  | .add => columnScope .add
  | .subtract => afterLookup (columnScope .subtract) InkFractionOrder.complementFacts

private theorem sample_after_seed (op : Operation) (b : Board limits) (y : Int)
    (cursor : b.pos = (0,y))
    (mark : read b 0 (y-2) = some (glyph (by decide) (1 : InkFractionOrder.OrderMark)))
    (blank : read b 0 (y+2) = none) :
    fill (seed op) b = some (write b carry (carryGlyph (initialCarry op))) := by
  have readMark : sample b InkFractionOrder.currentOrder =
      some (glyph (by decide) (1 : InkFractionOrder.OrderMark)) := by
    simpa [sample,shift,cursor,InkDecimal.read,Int.sub_eq_add_neg] using mark
  have readBlank : sample b carry = none := by simpa [sample,shift,cursor,InkDecimal.read] using blank
  cases op
  · exact unary_fill (a := (1 : InkFractionOrder.OrderMark)) (apply := fun _ : InkFractionOrder.OrderMark => (0 : Carry)) rfl readBlank
      (by simp [seed,List.mapM,List.mapM.loop,bind,Option.bind,pure,readMark])
  · exact unary_fill (a := (1 : InkFractionOrder.OrderMark)) (apply := fun _ : InkFractionOrder.OrderMark => (1 : Carry)) rfl readBlank
      (by simp [seed,List.mapM,List.mapM.loop,bind,Option.bind,pure,readMark])

private theorem sum_supported (op : Operation) : FullySupported (sumScope op) (pairFacts op) := by
  intro row member
  have member' : row ∈ pairTable.rows := by cases op <;> exact member
  obtain ⟨a,b,rfl⟩ := pair_mem.mp member'
  let rightValue := match op with
    | .add => b.val
    | .subtract => 9-b.val
  let input : FractionForm × FractionForm := (⟨10+a.val,1,by decide⟩,⟨rightValue,1,by decide⟩)
  let w := InkFractionCompare.columns input
  let y := InkMultiply.height (InkFractionCompare.bands input)
  obtain ⟨products,_,_,⟨cursor,_,leftDigits,rightDigits,mark,_,above,work⟩⟩ :=
    InkFractionCompare.pairedProducts_runs input
  have width : 0 < w := by
    have := InkMultiply.width_pos input.1.num
    unfold w InkFractionCompare.columns
    omega
  have nonnegative : op = .subtract → input.2.num*input.1.den ≤ input.1.num*input.2.den := by
    intro mode
    have := a.isLt
    have := b.isLt
    simp [input,rightValue,mode]
    omega
  simp only [InkMultiply.ColumnSpacing.stride,Int.zero_add] at leftDigits rightDigits work
  obtain ⟨out,actions,_,ran,_,_⟩ :=
    combine_runs op products y w (input.1.num*input.2.den) (input.2.num*input.1.den)
      cursor leftDigits rightDigits mark (fun j h => ⟨(work j h).1,(work j h).2.1⟩)
      above (InkFractionCompare.product_bound input false) (InkFractionCompare.product_bound input true)
      nonnegative
  have complete : Completed (combine op) products := ⟨(out,true),actions,ran⟩
  let seeded := write products carry (carryGlyph (initialCarry op))
  have blankSeed : read products 0 (y+2) = none := above 0 (y+2) (by omega) (by omega) (by omega) (by omega)
  have seedFill : fill (seed op) products = some seeded := sample_after_seed op products y cursor mark blankSeed
  have initScope : afterLookup (Completed (combine op)) (seed op) seeded := ⟨products,complete,seedFill⟩
  have view : seeded.pos = (0,y) := cursor
  have leftView : sample seeded left = some (digitGlyph a) := by
    have seen := leftDigits 0 (by omega)
    have aVal : units (10+a.val) = a := by
      apply Fin.ext
      simp [units,Nat.add_mod,Nat.mod_eq_of_lt a.isLt]
    simpa [seeded,write,sample,shift,cursor,InkDecimal.read,y,w,input,show 0 < InkFractionCompare.columns input from width,
      InkMultiply.digitAt_zero,aVal,Int.sub_eq_add_neg] using seen
  have rightView : sample seeded right = some (digitGlyph (units rightValue)) := by
    have seen := rightDigits 0 width
    simpa [seeded,write,sample,shift,cursor,InkDecimal.read,y,input,InkMultiply.digitAt_zero,Int.sub_eq_add_neg] using seen
  have emptyPair : sample seeded pair = none := by
    have blank := (work 0 width).1
    simpa [seeded,write,sample,shift,cursor,InkDecimal.read,y,Int.sub_eq_add_neg] using blank
  have emptyComplement : sample seeded complement = none := by
    have blank := (work 0 width).2.1
    simpa [seeded,write,sample,shift,cursor,InkDecimal.read,y,Int.sub_eq_add_neg] using blank
  have entered : columnScope op seeded := ⟨.entry initScope,by simp [sees,leftView]⟩
  cases op
  · have rightDigit : units rightValue = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    rw [rightDigit] at rightView
    let marked := write seeded pair (glyph (by decide) (pairSum a b))
    have cues : (pairFacts .add).inputs.mapM (sample seeded) = some [digitGlyph a,digitGlyph b] := by
      simp [pairFacts,InkMultiply.placeTable,List.mapM,List.mapM.loop,bind,Option.bind,pure,leftView,rightView]
    have fillResult : fill (pairFacts .add) seeded = some marked := binary_fill rfl emptyPair cues
    refine ⟨seeded,marked,entered,cues,fillResult,?_⟩
    simp [marked,pairFacts,InkMultiply.placeTable,write,sample]
  · have rightDigit : units rightValue = InkFractionOrder.complementDigit b := by
      apply Fin.ext
      have := b.isLt
      simp [rightValue,InkFractionOrder.complementDigit,units,Nat.mod_eq_of_lt (show 9-b.val < 10 by omega)]
    rw [rightDigit] at rightView
    have restores : InkFractionOrder.complementDigit (InkFractionOrder.complementDigit b) = b := by
      apply Fin.ext
      have := b.isLt
      simp [InkFractionOrder.complementDigit]
      omega
    let complemented := write seeded complement (digitGlyph b)
    have complementFill : fill InkFractionOrder.complementFacts seeded = some complemented := by
      have ran := unary_fill (apply := InkFractionOrder.complementDigit)
        (a := InkFractionOrder.complementDigit b) (table := InkFractionOrder.complementFacts) (board := seeded) rfl
        (by simpa [InkFractionOrder.complementFacts] using emptyComplement)
        (by simp [InkFractionOrder.complementFacts,List.mapM,List.mapM.loop,bind,Option.bind,pure,rightView])
      simpa [InkFractionOrder.complementFacts,restores,complemented] using ran
    have left' : sample complemented left = some (digitGlyph a) := by
      simpa [complemented,write,sample,shift,view] using leftView
    have right' : sample complemented complement = some (digitGlyph b) := by
      simp [complemented,write,sample]
    have empty' : sample complemented pair = none := by
      simpa [complemented,write,sample,shift,view] using emptyPair
    have cues : (pairFacts .subtract).inputs.mapM (sample complemented) = some [digitGlyph a,digitGlyph b] := by
      simp [pairFacts,InkMultiply.placeTable,List.mapM,List.mapM.loop,bind,Option.bind,pure,left',right']
    let marked := write complemented pair (glyph (by decide) (pairSum a b))
    have fillResult : fill (pairFacts .subtract) complemented = some marked := binary_fill rfl empty' cues
    exact ⟨complemented,marked,⟨seeded,entered,complementFill⟩,cues,fillResult,
      by simp [marked,pairFacts,InkMultiply.placeTable,write,sample]⟩


/-- The numerator variants reuse the earlier unordered addition facts. All
carry, projection and movement bindings stay charged. -/
theorem combine_from_addition {mastered : Code limits → Prop}
    (known : mastered InkTriangle.unorderedFacts) (op : Operation) :
    Achievable weights mastered (combine op) (match op with | .add => 113 | .subtract => 126) 43 := by
  have assembled : Assembly (TrainedLookup mastered) 2 pairTable.rows 2 := by
    apply Ink.transfer InkTriangle.assemble_ordered
    intro table size fact
    obtain ⟨other,same,nonempty,full,source,learned,equivalent⟩ := fact
    rcases learned with impossible | learned
    · exact impossible.elim
    · exact .trained table size ⟨other,same,nonempty,full,source,learned ▸ known,equivalent⟩
  cases op
  · refine ⟨_,.refl _,?_⟩
    exact .lookup (Or.inl rfl) (.sweep
      (.lookup (Or.inr ⟨sum_supported .add,assembled⟩)
        (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
          (.move (.move (.move (.move .stop))))))))
      (.lookup (Or.inl rfl) .stop))
  · refine ⟨_,.refl _,?_⟩
    exact .lookup (Or.inl rfl) (.sweep
      (.lookup (Or.inl rfl) (.lookup (Or.inr ⟨sum_supported .subtract,assembled⟩)
        (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
          (.move (.move (.move (.move .stop)))))))))
      (.lookup (Or.inl rfl) .stop))

end Grade4.InkFractionNumerator
