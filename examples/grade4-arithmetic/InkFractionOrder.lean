import InkMultiply

/-! Compare two equal-width, aligned rows of visible product digits. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionOrder
open Ink Ink.Procedure InkBand InkDecimal
open InkMultiply (digitAt)

private abbrev col := InkMultiply.columnXFor .interleaved

abbrev OrderMark := Fin 3
abbrev leftDigit := offset 0 (-3)
abbrev rightDigit := offset 2 (-3)
abbrev currentOrder := offset 0 (-2)
abbrev nextOrder := offset 4 (-2)
abbrev complementPort := offset 1 (-1)
abbrev sumPort := offset 0 (-1)
abbrev digitOrder := offset 1 (-2)

def compareDigit (left right : Digit) : OrderMark :=
  if left.val < right.val then 0 else if left.val = right.val then 1 else 2

def significant (earlier newest : OrderMark) : OrderMark :=
  if newest = 1 then earlier else newest

def complementDigit (digit : Digit) : Digit := ⟨9-digit.val, by omega⟩

def classify (total : Fin 19) : OrderMark :=
  if total.val < 9 then 0 else if total.val = 9 then 1 else 2

theorem classify_pair (a b : Digit) : classify (pairSum a (complementDigit b)) = compareDigit a b := by
  have hb := b.isLt
  unfold classify compareDigit
  simp only [pairSum, complementDigit]
  by_cases less : a.val < b.val
  · simp [less, show a.val + (9-b.val) < 9 by omega]
  · by_cases equal : a.val = b.val
    · simp [less, equal, show b.val + (9-b.val) = 9 by omega]
    · simp [less, equal, show ¬ a.val + (9-b.val) < 9 by omega,
        show a.val + (9-b.val) ≠ 9 by omega]

def complementFacts : Recollection limits :=
  ⟨complementPort,[rightDigit],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) complementDigit, by decide +kernel⟩

def sumFacts : Recollection limits :=
  InkMultiply.placeTable pairTable sumPort [leftDigit,complementPort] (by decide) (by decide) rfl

def classifyFacts : Recollection limits :=
  ⟨digitOrder,[sumPort],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) classify, by decide +kernel⟩

def mostSignificantFacts : Recollection limits :=
  ⟨nextOrder,[currentOrder,digitOrder],by decide,by decide,by decide,
    binaryRows (by decide) (by decide) (by decide) significant, by decide +kernel⟩

def compareColumn : Code limits :=
  .inferAt complementFacts (.inferAt sumFacts (.inferAt classifyFacts
    (.inferAt mostSignificantFacts (.move east (.move east (.move east (.move east .stop)))))))

/-- A non-equal higher digit supersedes the order from lower places. -/
def compareRows : Code limits := .sweep (.occupied leftDigit) compareColumn .stop

def decode (mark : OrderMark) : Ordering :=
  if mark = 0 then .lt else if mark = 1 then .eq else .gt

theorem compare_decimal_step (left right : Digit) (a b : Nat)
    (previous : OrderMark)
    (result : decode previous = compare a b)
    (weight : Nat) (leftBound : a < weight) (rightBound : b < weight) :
    decode (significant previous (compareDigit left right)) =
      compare (left.val*weight+a) (right.val*weight+b) := by
  rcases Nat.lt_trichotomy left.val right.val with less | equal | greater
  · have weighted := Nat.mul_le_mul_right weight (show left.val+1 ≤ right.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at weighted
    rw [Nat.compare_eq_lt.mpr (by omega)]
    simp [significant, compareDigit, less, decode]
  · have transport : compare (left.val*weight+a) (right.val*weight+b) = compare a b := by
      rw [equal]
      rcases Nat.lt_trichotomy a b with h | h | h
      · rw [Nat.compare_eq_lt.mpr (by omega), Nat.compare_eq_lt.mpr h]
      · rw [h]
        simp
      · rw [Nat.compare_eq_gt.mpr (by omega), Nat.compare_eq_gt.mpr h]
    rw [transport, ← result]
    simp [significant, compareDigit, equal]
  · have weighted := Nat.mul_le_mul_right weight (show right.val+1 ≤ left.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at weighted
    rw [Nat.compare_eq_gt.mpr (by omega)]
    have notLess : ¬ left.val < right.val := by omega
    have notEqual : left.val ≠ right.val := by omega
    simp [significant, compareDigit, notLess, notEqual, decode]

private theorem column_runs (board : Board limits) (x y : Int) (a b : Digit) (order : OrderMark)
    (cursor : board.pos = (x,y))
    (left : read board x (y-3) = some (digitGlyph a))
    (right : read board (x+2) (y-3) = some (digitGlyph b))
    (prior : read board x (y-2) = some (glyph (by decide) order))
    (empty : read board x (y-1) = none)
    (freshComplement : read board (x+1) (y-1) = none)
    (freshClass : read board (x+1) (y-2) = none) (fresh : read board (x+4) (y-2) = none) :
    ∃ out actions, Runs compareColumn board (out,true) actions ∧ out.pos = (x+4,y) ∧
      read out (x+4) (y-2) = some (glyph (by decide) (significant order (compareDigit a b))) ∧
      ∀ u v : Int, (u,v) ≠ (x,y-1) → (u,v) ≠ (x+1,y-1) → (u,v) ≠ (x+1,y-2) → (u,v) ≠ (x+4,y-2) → read out u v = read board u v := by
  let comp := write board complementPort (digitGlyph (complementDigit b))
  let summed := write comp sumPort (glyph (by decide) (pairSum a (complementDigit b)))
  let first := write summed digitOrder (glyph (by decide) (compareDigit a b))
  let result := write first nextOrder (glyph (by decide) (significant order (compareDigit a b)))
  have complemented : fill complementFacts board = some comp := by
    apply unary_fill (apply := complementDigit) (a := b) rfl
    · simpa [complementFacts, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using freshComplement
    · have visible : sample board rightDigit = some (digitGlyph b) := by
        simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using right
      simp [complementFacts, List.mapM, List.mapM.loop, visible, bind, Option.bind, pure]
  have added : fill sumFacts comp = some summed := by
    apply binary_fill (apply := pairSum) (a := a) (b := complementDigit b) rfl
    · simpa [sumFacts, InkMultiply.placeTable, comp, write, sample, shift, cursor,
        InkDecimal.read, Int.sub_eq_add_neg, show x ≠ x+1 by omega] using empty
    · have l : sample comp leftDigit = some (digitGlyph a) := by
        simpa [comp, write, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using left
      have r : sample comp complementPort = some (digitGlyph (complementDigit b)) := by
        simp [comp, write, sample]
      simp [sumFacts, InkMultiply.placeTable, List.mapM, List.mapM.loop, l, r, bind, Option.bind, pure]
  have compared : fill classifyFacts summed = some first := by
    have ran := unary_fill (apply := classify) (table := classifyFacts) (board := summed)
      (a := pairSum a (complementDigit b)) rfl
      (by simpa [classifyFacts, summed, comp, write, sample, shift, cursor, InkDecimal.read,
        Int.sub_eq_add_neg] using freshClass)
      (by simp [classifyFacts, summed, write, sample, List.mapM, List.mapM.loop, bind, Option.bind, pure])
    simpa [first, classifyFacts, classify_pair] using ran
  have combined : fill mostSignificantFacts first = some result := by
    apply binary_fill (apply := significant) (a := order) (b := compareDigit a b) rfl
    · simpa [mostSignificantFacts, first, summed, comp, write, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using fresh
    · have sampledPrior : sample first currentOrder = some (glyph (by decide) order) := by
        simpa [first, summed, comp, write, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg, show x ≠ x+1 by omega] using prior
      have sampledNew : sample first digitOrder = some (glyph (by decide) (compareDigit a b)) := by
        simp [first, summed, comp, write, sample, shift, cursor]
      simp [mostSignificantFacts, List.mapM, List.mapM.loop, sampledPrior, sampledNew, bind, Option.bind, pure]
  let out := moveBy east (moveBy east (moveBy east (moveBy east result)))
  refine ⟨out, [.lookup complementPort [rightDigit] (sample comp complementPort),
    .lookup sumPort [leftDigit,complementPort] (sample summed sumPort),
    .lookup digitOrder [sumPort] (sample first digitOrder),
    .lookup nextOrder [currentOrder,digitOrder] (sample result nextOrder), .move east, .move east, .move east, .move east],
    ⟨9,[lookup complementFacts,lookup sumFacts,lookup classifyFacts,lookup mostSignificantFacts,walk,walk,walk,walk],?_⟩, ?_, ?_, ?_⟩
  · simp only [compareColumn, evaluate, complemented, added, compared, combined, bind, Option.bind, pure, out, moveBy]
    rfl
  · simp [out, moveBy, result, first, summed, comp, write, shift, cursor, Int.add_assoc]
  · simp [out, moveBy, result, first, summed, comp, write, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg]
  · intro u v offFirst offComp offClass offSecond
    simp only [Int.sub_eq_add_neg] at offFirst offComp offClass offSecond
    simp [out, moveBy, result, first, summed, comp, write, shift, cursor, InkDecimal.read, offFirst, offComp, offClass, offSecond]

private theorem split_place (value i : Nat) :
    value % 10^(i+1) = (digitAt value i).val*10^i + value % 10^i := by
  rw [Nat.pow_succ, Nat.mod_mul]
  simp [digitAt, units, Nat.mul_comm, Nat.add_comm]

/-- The comparison traverses the product digits from least to most significant and writes
an order mark at the right boundary. -/
theorem compareRows_to_sentinel (input : Board limits) (x y : Int) (w a b : Nat)
    (cursor : input.pos = (x,y))
    (left : ∀ i : Nat, i ≤ w → read input (col x i) (y-3) =
      if i < w then some (digitGlyph (digitAt a i)) else none)
    (right : ∀ i : Nat, i < w → read input (col x i+2) (y-3) =
      some (digitGlyph (digitAt b i)))
    (same : read input x (y-2) = some (glyph (by decide) (1 : OrderMark)))
    (work : ∀ i : Nat, i < w →
      read input (col x i) (y-1) = none ∧
      read input (col x i+1) (y-1) = none ∧
      read input (col x i+1) (y-2) = none ∧
      read input (col x (i+1)) (y-2) = none) :
    ∃ out actions order, Runs compareRows input (out,true) actions ∧
      out.pos = (col x w,y) ∧
      read out (col x w) (y-2) = some (glyph (by decide) order) ∧
      decode order = compare (a % 10^w) (b % 10^w) ∧
      (∀ u v, v ≠ y-1 → v ≠ y-2 → read out u v = read input u v) := by
  let inv (i : Nat) (board : Board limits) :=
    ∃ order, board.pos = (col x i,y) ∧
      read board (col x i) (y-2) = some (glyph (by decide) order) ∧
      decode order = compare (a % 10^i) (b % 10^i) ∧
      ∀ u v : Int, (v ≠ y-1 ∨ col x i ≤ u) → (v ≠ y-2 ∨ col x i < u) →
        read board u v = read input u v
  have colNext (i : Nat) : col x (i+1) = col x i+4 := by dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride]; omega
  have step (i : Nat) (inside : i < w) (board : Board limits) (valid : inv i board) :
      sees board (.occupied leftDigit) = true ∧
        ∃ out actions, Runs compareColumn board (out,true) actions ∧ inv (i+1) out := by
    obtain ⟨order, position, prior, ordered, frame⟩ := valid
    have sourceLeft : read board (col x i) (y-3) = some (digitGlyph (digitAt a i)) := by
      rw [frame _ _ (.inl (by omega)) (.inl (by omega))]
      simpa [inside] using left i (by omega)
    have sourceRight : read board (col x i+2) (y-3) = some (digitGlyph (digitAt b i)) := by
      rw [frame _ _ (.inl (by omega)) (.inl (by omega))]
      exact right i inside
    have empty : read board (col x i) (y-1) = none := by
      rw [frame _ _ (.inr (Int.le_refl _)) (.inl (by omega))]
      exact (work i inside).1
    have fresh : read board (col x i+4) (y-2) = none := by
      rw [frame _ _ (.inl (by omega)) (.inr (by omega)), ← colNext]
      exact (work i inside).2.2.2
    have freshComp : read board (col x i+1) (y-1) = none := by
      rw [frame _ _ (.inr (by omega)) (.inl (by omega))]
      exact (work i inside).2.1
    have freshClass : read board (col x i+1) (y-2) = none := by
      rw [frame _ _ (.inl (by omega)) (.inr (by omega))]
      exact (work i inside).2.2.1
    have visible : sample board leftDigit = some (digitGlyph (digitAt a i)) := by
      simpa [sample, shift, position, InkDecimal.read, Int.sub_eq_add_neg] using sourceLeft
    obtain ⟨out, actions, ran, atNext, marked, unchanged⟩ :=
      column_runs board (col x i) y _ _ order position sourceLeft sourceRight prior empty freshComp freshClass fresh
    refine ⟨by simp [sees, visible], out, actions, ran, _, by simpa [colNext] using atNext,
      by simpa [colNext] using marked, ?_, ?_⟩
    · rw [split_place a i, split_place b i]
      exact compare_decimal_step _ _ _ _ _ ordered _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    · intro u v aAway bAway
      rw [colNext] at aAway bAway
      rw [unchanged _ _ (by simp [Prod.mk.injEq]; omega) (by simp [Prod.mk.injEq]; omega)
        (by simp [Prod.mk.injEq]; omega) (by simp [Prod.mk.injEq]; omega)]
      exact frame _ _ (by omega) (by omega)
  have halt (board : Board limits) (valid : inv w board) : sees board (.occupied leftDigit) = false := by
    obtain ⟨order, position, prior, ordered, frame⟩ := valid
    have blank : read board (col x w) (y-3) = none := by
      rw [frame _ _ (.inl (by omega)) (.inl (by omega))]
      simpa using left w (by omega)
    have sampleBlank : sample board leftDigit = none := by
      simpa [sample, shift, position, InkDecimal.read, Int.sub_eq_add_neg] using blank
    simp [sees, sampleBlank]
  have start : inv 0 input :=
    ⟨1, by simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] using cursor,
      by simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] using same,
      by simp [decode, Nat.mod_one], fun _ _ _ _ => rfl⟩
  obtain ⟨out, actions, ran, order, pos, written, result, frame⟩ :=
    sweep_runs (.occupied leftDigit) compareColumn inv w step halt input start
  exact ⟨out, actions, order, ran, pos, written, result,
    fun u v noDigit noState => frame u v (.inl noDigit) (.inl noState)⟩

/-- Whole-row version of the comparison lemma. -/
theorem compareRows_runs (input : Board limits) (x y : Int) (w a b : Nat)
    (cursor : input.pos = (x,y))
    (left : ∀ i : Nat, read input (col x i) (y-3) =
      if i < w then some (digitGlyph (digitAt a i)) else none)
    (right : ∀ i : Nat, i < w → read input (col x i+2) (y-3) =
      some (digitGlyph (digitAt b i)))
    (same : read input x (y-2) = some (glyph (by decide) (1 : OrderMark)))
    (work : ∀ i : Nat, i < w →
      read input (col x i) (y-1) = none ∧
      read input (col x i+1) (y-1) = none ∧
      read input (col x i+1) (y-2) = none ∧
      read input (col x (i+1)) (y-2) = none) :
    ∃ out actions order, Runs compareRows input (out,true) actions ∧
      out.pos = (col x w,y) ∧
      read out (col x w) (y-2) = some (glyph (by decide) order) ∧
      decode order = compare (a % 10^w) (b % 10^w) ∧
      (∀ u v, v ≠ y-1 → v ≠ y-2 → read out u v = read input u v) :=
  compareRows_to_sentinel input x y w a b cursor (fun i _ => left i) right same work

end Grade4.InkFractionOrder
