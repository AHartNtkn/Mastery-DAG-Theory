import InkFractionCompare

/-! Combine the two written cross-products with decimal addition or complement subtraction. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionNumerator
open Ink Ink.Preparation InkBand InkDecimal

inductive Operation where
  | add
  | subtract

abbrev left := offset 0 (-3)
abbrev right := offset 2 (-3)
abbrev complement := offset 1 (-1)
abbrev pair := offset 0 (-1)
abbrev total := offset 0 1
abbrev carry := offset 0 2
abbrev digit := offset 0 3
abbrev nextCarry := offset 4 2

def seed (operation : Operation) : Table limits :=
  match operation with
  | .add =>
    ⟨carry,[InkFractionOrder.currentOrder],by decide,by decide,by decide,
      unaryRows (by decide) (by decide) (fun _ : InkFractionOrder.OrderMark => (0 : Carry)),
      by decide,by decide +kernel⟩
  | .subtract =>
    ⟨carry,[InkFractionOrder.currentOrder],by decide,by decide,by decide,
      unaryRows (by decide) (by decide) (fun _ : InkFractionOrder.OrderMark => (1 : Carry)),
      by decide,by decide +kernel⟩

def pairFacts (operation : Operation) : Table limits :=
  match operation with
  | .add => InkMultiply.placeTable pairTable pair [left,right] (by decide) (by decide) rfl
  | .subtract => InkMultiply.placeTable pairTable pair [left,complement] (by decide) (by decide) rfl

def totalFacts : Table limits :=
  ⟨total,[pair,carry],by decide,by decide,by decide,
    binaryRows (by decide) (by decide) (by decide) columnSum,by decide,by decide +kernel⟩

def digitFacts : Table limits :=
  ⟨digit,[total],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) lowDigit,by decide,by decide +kernel⟩

def carryFacts : Table limits :=
  ⟨nextCarry,[total],by decide,by decide,by decide,
    unaryRows (by decide) (by decide) highCarry,by decide,by decide +kernel⟩

def column (operation : Operation) : Code limits :=
  let add := .inferAt (pairFacts operation) (.inferAt totalFacts (.inferAt digitFacts
    (.inferAt carryFacts (.move east (.move east (.move east (.move east .stop)))))))
  match operation with
  | .add => add
  | .subtract => .inferAt InkFractionOrder.complementFacts add

private def highDigit (operation : Operation) (c : Carry) : Digit :=
  match operation with
  | .add => ⟨c.val, by have := c.isLt; omega⟩
  | .subtract => 0

def finish (operation : Operation) : Table limits :=
  match operation with
  | .add =>
    ⟨digit,[carry],by decide,by decide,by decide,
      unaryRows (by decide) (by decide) (highDigit .add),by decide,by decide +kernel⟩
  | .subtract =>
    ⟨digit,[carry],by decide,by decide,by decide,
      unaryRows (by decide) (by decide) (highDigit .subtract),by decide,by decide +kernel⟩

/-- Read the interleaved product lanes, leaving the result above them at stride four. -/
def combine (operation : Operation) : Code limits :=
  .inferAt (seed operation) (.sweep (.occupied left) (column operation) (.inferAt (finish operation) .stop))

/-- This prefix leaves an unreduced numerator on the worksheet. -/
def numeratorProgram (operation : Operation) : Code limits :=
  append InkFractionCompare.pairedProducts (combine operation)

/-- Positional identity for the two arithmetic variants of an interleaved column. -/
theorem column_value (operation : Operation) (a b : Digit) (c : Carry) :
    let other := match operation with
      | .add => b
      | .subtract => InkFractionOrder.complementDigit b
    let sum := columnSum (pairSum a other) c
    (lowDigit sum).val + 10 * (highCarry sum).val = a.val + other.val + c.val := by
  simp only [columnSum, pairSum, lowDigit, highCarry]
  exact Nat.mod_add_div _ _

/-- A complement-subtraction column conserves the difference with a radix offset. -/
theorem complement_column_value (a b : Digit) (c : Carry) :
    let sum := columnSum (pairSum a (InkFractionOrder.complementDigit b)) c
    b.val + 1 + (lowDigit sum).val + 10 * (highCarry sum).val = a.val + c.val + 10 := by
  have placed := column_value .subtract a b c
  simp only [InkFractionOrder.complementDigit] at placed ⊢
  have := b.isLt
  omega

open Ink.Procedure

private def effective (operation : Operation) (b : Digit) : Digit :=
  match operation with
  | .add => b
  | .subtract => InkFractionOrder.complementDigit b

def initialCarry : Operation → Carry
  | .add => 0
  | .subtract => 1

private def march : Code limits := .move east (.move east (.move east (.move east .stop)))

private theorem column_runs (op : Operation) (board : Board limits) (x y : Int) (a b : Digit) (c : Carry)
    (cursor : board.pos = (x,y))
    (aRead : read board x (y-3) = some (digitGlyph a))
    (bRead : read board (x+2) (y-3) = some (digitGlyph b))
    (cRead : read board x (y+2) = some (carryGlyph c))
    (compBlank : read board (x+1) (y-1) = none)
    (pairBlank : read board x (y-1) = none) (totalBlank : read board x (y+1) = none)
    (digitBlank : read board x (y+3) = none) (carryBlank : read board (x+4) (y+2) = none) :
    let sum := columnSum (pairSum a (effective op b)) c
    ∃ out acts, Runs (column op) board (out,true) acts ∧ out.pos = (x+4,y) ∧
      read out x (y+3) = some (digitGlyph (lowDigit sum)) ∧
      read out (x+4) (y+2) = some (carryGlyph (highCarry sum)) ∧
      ∀ u v : Int, ((u,v) ≠ (x+1,y-1)) → ((u,v) ≠ (x,y-1)) →
        ((u,v) ≠ (x,y+1)) → ((u,v) ≠ (x,y+3)) → ((u,v) ≠ (x+4,y+2)) →
        read out u v = read board u v := by
  let adjusted := match op with
    | .add => board
    | .subtract => write board complement (digitGlyph (effective op b))
  let p := pairSum a (effective op b)
  let s := columnSum p c
  let paired := write adjusted pair (glyph (by decide) p)
  let tallied := write paired total (glyph (by decide) s)
  let low := write tallied digit (digitGlyph (lowDigit s))
  let filled := write low nextCarry (carryGlyph (highCarry s))
  have sameCursor : adjusted.pos = (x,y) := by cases op <;> simpa [adjusted, write] using cursor
  have distinctX : x ≠ x+1 := by omega
  have distinctX' : x+4 ≠ x+1 := by omega
  have eqRead (u v : Int) (away : (u,v) ≠ (x+1,y-1)) : read adjusted u v = read board u v := by
    cases op <;> simp [adjusted, InkDecimal.read, write, shift, cursor, ← Int.sub_eq_add_neg, away]
  have compFill : fill InkFractionOrder.complementFacts board =
      some (write board complement (digitGlyph (effective .subtract b))) := by
    apply unary_fill (apply := InkFractionOrder.complementDigit) (a := b) rfl
    · simpa [InkFractionOrder.complementFacts, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using compBlank
    · have visible : sample board right = some (digitGlyph b) := by
        simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using bRead
      simp [InkFractionOrder.complementFacts, List.mapM, List.mapM.loop, visible, bind, Option.bind, pure]
  have pairedRan : fill (pairFacts op) adjusted = some paired := by
    have empty : sample adjusted pair = none := by
      rw [show sample adjusted pair = read adjusted x (y-1) by
        simp [sample, shift, sameCursor, InkDecimal.read, Int.sub_eq_add_neg]]
      exact (eqRead _ _ (by simp [distinctX])).trans pairBlank
    have aSeen : sample adjusted left = some (digitGlyph a) := by
      rw [show sample adjusted left = read adjusted x (y-3) by
        simp [sample, shift, sameCursor, InkDecimal.read, Int.sub_eq_add_neg]]
      exact (eqRead _ _ (by simp [distinctX])).trans aRead
    cases op
    · apply binary_fill (apply := pairSum) (a := a) (b := b) rfl empty
      have bSeen : sample board right = some (digitGlyph b) := by
        simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using bRead
      simp [pairFacts, InkMultiply.placeTable, adjusted, List.mapM, List.mapM.loop, aSeen,
        bSeen, bind, Option.bind, pure] at *
    · apply binary_fill (apply := pairSum) (a := a) (b := effective .subtract b) rfl empty
      have bSeen : sample adjusted complement = some (digitGlyph (effective .subtract b)) := by
        simp [adjusted, write, sample]
      simp [pairFacts, InkMultiply.placeTable, List.mapM, List.mapM.loop, aSeen, bSeen,
        bind, Option.bind, pure]
  have talliedRan : fill totalFacts paired = some tallied := by
    apply binary_fill (apply := columnSum) (a := p) (b := c) rfl
    · have absent := (eqRead x (y+1) (by simp [distinctX])).trans totalBlank
      simpa [totalFacts, paired, write, sample, shift, sameCursor, InkDecimal.read] using absent
    · have pc : sample paired pair = some (glyph (by decide) p) := by simp [paired, sample, write]
      have preserved := (eqRead x (y+2) (by simp [distinctX])).trans cRead
      have cc : sample paired carry = some (carryGlyph c) := by
        simpa [paired, write, sample, shift, sameCursor, InkDecimal.read] using preserved
      simp [totalFacts, List.mapM, List.mapM.loop, pc, cc, bind, Option.bind, pure]
  have digitRan : fill digitFacts tallied = some low := by
    apply unary_fill (apply := lowDigit) (a := s) rfl
    · have absent := (eqRead x (y+3) (by simp [distinctX])).trans digitBlank
      simpa [digitFacts, tallied, paired, write, sample, shift, sameCursor, InkDecimal.read] using absent
    · have sc : sample tallied total = some (glyph (by decide) s) := by
        simp [tallied, sample, write]
      simp [digitFacts, List.mapM, List.mapM.loop, sc, bind, Option.bind, pure]
  have carryRan : fill carryFacts low = some filled := by
    apply unary_fill (apply := highCarry) (a := s) rfl
    · have absent := (eqRead (x+4) (y+2) (by simp [distinctX'])).trans carryBlank
      simpa [carryFacts, low, tallied, paired, write, sample, shift, sameCursor, InkDecimal.read] using absent
    · have sc : sample low total = some (glyph (by decide) s) := by
        simp [low, tallied, sample, write, shift]
      simp [carryFacts, List.mapM, List.mapM.loop, sc, bind, Option.bind, pure]
  let out := moveBy east (moveBy east (moveBy east (moveBy east filled)))
  have ran : ∃ acts, Runs (column op) board (out,true) acts := by
    let fuel := match op with | .add => 9 | .subtract => 10
    have stepped : eval fuel (column op) board = some ((out,true),outline (column op)) := by
      cases op <;> simp only [fuel, column, eval, bind, Option.bind, pure, outline]
      · change fill (pairFacts .add) adjusted >>= _ = _
        rw [pairedRan]
        simp [talliedRan, digitRan, carryRan, out, moveBy]
      · rw [compFill]
        have second : fill (pairFacts .subtract) (write board complement (digitGlyph (effective .subtract b))) = some paired := pairedRan
        dsimp only
        rw [second]
        simp [talliedRan, digitRan, carryRan, out, moveBy]
    obtain ⟨acts, exec⟩ := eval_iff_exists_actions.mp stepped
    exact ⟨acts, fuel, _, exec⟩
  obtain ⟨acts,worked⟩ := ran
  refine ⟨out,acts,worked,?_,?_,?_,?_⟩
  · simp [out, moveBy, filled, low, tallied, paired, write, shift, sameCursor, Int.add_assoc]
  · simp [out, moveBy, filled, low, tallied, paired, write, shift, sameCursor, InkDecimal.read, s, p]
  · simp [out, moveBy, filled, low, tallied, paired, write, shift, sameCursor, InkDecimal.read, s, p]
  · intro u v e0 e1 e2 e3 e4
    rw [← eqRead _ _ e0]
    simp [out, moveBy, filled, low, tallied, paired, write, shift, sameCursor, InkDecimal.read,
      ← Int.sub_eq_add_neg, e1, e2, e3, e4]

private abbrev xAt (i : Nat) : Int := 4*(i : Int)
open InkMultiply (digitAt)

def digitsValue : List Digit → Nat
  | [] => 0
  | d :: ds => d.val + 10*digitsValue ds

private theorem digitsValue_snoc (ds : List Digit) (d : Digit) :
    digitsValue (ds ++ [d]) = digitsValue ds + 10^ds.length*d.val := by
  induction ds with
  | nil => simp [digitsValue]
  | cons head rest ih =>
    simp only [List.cons_append, digitsValue, ih, List.length_cons, Nat.pow_succ',
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem digitsValue_bound (ds : List Digit) : digitsValue ds < 10^ds.length := by
  induction ds with
  | nil => decide
  | cons head rest ih =>
    have bound := head.isLt
    simp only [List.length_cons, Nat.pow_succ', digitsValue]
    omega

/-- The numeric conservation law on the low places processed so far. -/
private def Conserves (op : Operation) (weight a b value : Nat) (c : Carry) : Prop :=
  match op with
  | .add => value + weight*c.val = a+b
  | .subtract => value + weight*c.val + b = a+weight

private theorem mod_step (n i : Nat) :
    n % 10^(i+1) = n % 10^i + 10^i*(digitAt n i).val := by
  rw [Nat.pow_succ, Nat.mod_mul]
  rfl

private theorem conserve_step (op : Operation) (a b i value : Nat) (c : Carry)
    (prior : Conserves op (10^i) (a % 10^i) (b % 10^i) value c) :
    let s := columnSum (pairSum (digitAt a i) (effective op (digitAt b i))) c
    Conserves op (10^(i+1)) (a % 10^(i+1)) (b % 10^(i+1))
      (value + 10^i*(lowDigit s).val) (highCarry s) := by
  dsimp only
  rw [mod_step a i, mod_step b i, Nat.pow_succ]
  have arithmetic := column_value op (digitAt a i) (digitAt b i) c
  have offsetArithmetic := complement_column_value (digitAt a i) (digitAt b i) c
  cases op
  · simp only [Conserves, effective] at prior ⊢
    have scaled := congrArg (10^i * ·) arithmetic
    simp only [Nat.mul_add, Nat.mul_assoc] at scaled ⊢
    omega
  · simp only [Conserves, effective] at prior ⊢
    have scaled := congrArg (10^i * ·) offsetArithmetic
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at scaled ⊢
    omega

/-- A full stripe of result digits, including its written high digit. -/
structure ResultRow (out : Board limits) (y : Int) (w value : Nat) (digits : List Digit) : Prop where
  cursor : out.pos = (xAt w,y)
  size : digits.length = w+1
  written : ∀ i : Nat, i ≤ w → read out (xAt i) (y+3) = digits[i]?.map digitGlyph
  value_eq : digitsValue digits = value

private theorem seed_runs (op : Operation) (input : Board limits) (y : Int)
    (cursor : input.pos = (0,y))
    (mark : read input 0 (y-2) = some (glyph (by decide) (1 : InkFractionOrder.OrderMark)))
    (blank : read input 0 (y+2) = none) :
    Runs (.inferAt (seed op) .stop) input
      (write input carry (carryGlyph (initialCarry op)),true)
      [.lookup carry [InkFractionOrder.currentOrder]
        (sample (write input carry (carryGlyph (initialCarry op))) carry)] := by
  have seen : sample input InkFractionOrder.currentOrder =
      some (glyph (by decide) (1 : InkFractionOrder.OrderMark)) := by
    simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using mark
  have fresh : sample input carry = none := by
    simpa [sample, shift, cursor, InkDecimal.read] using blank
  have filled : fill (seed op) input = some (write input carry (carryGlyph (initialCarry op))) := by
    cases op
    · apply unary_fill (apply := fun _ : InkFractionOrder.OrderMark => (0 : Carry))
        (a := (1 : InkFractionOrder.OrderMark)) rfl fresh
      simp [seed, List.mapM, List.mapM.loop, bind, Option.bind, pure, seen]
    · apply unary_fill (apply := fun _ : InkFractionOrder.OrderMark => (1 : Carry))
        (a := (1 : InkFractionOrder.OrderMark)) rfl fresh
      simp [seed, List.mapM, List.mapM.loop, bind, Option.bind, pure, seen]
  cases op <;> exact standalone_lookup_runs filled

private theorem finish_runs (op : Operation) (input : Board limits) (x y : Int) (c : Carry)
    (cursor : input.pos = (x,y)) (visible : read input x (y+2) = some (carryGlyph c))
    (blank : read input x (y+3) = none) :
    Runs (.inferAt (finish op) .stop) input
      (write input digit (digitGlyph (highDigit op c)),true)
      [.lookup digit [carry] (sample (write input digit (digitGlyph (highDigit op c))) digit)] := by
  have seen : sample input carry = some (carryGlyph c) := by
    simpa [sample, shift, cursor, InkDecimal.read] using visible
  have fresh : sample input digit = none := by
    simpa [sample, shift, cursor, InkDecimal.read] using blank
  have filled : fill (finish op) input = some (write input digit (digitGlyph (highDigit op c))) := by
    cases op <;> apply unary_fill (a := c) rfl fresh <;>
      simp [finish, List.mapM, List.mapM.loop, bind, Option.bind, pure, seen]
  cases op <;> exact standalone_lookup_runs filled

abbrev sumValue (op : Operation) (a b : Nat) :=
  match op with
  | .add => a+b
  | .subtract => a-b

/-- Compute the full numerator, including a possible carry above the product
width. Subtraction uses a complement carry on inputs with ordered products. -/
theorem combine_runs (op : Operation) (input : Board limits) (y : Int) (w a b : Nat)
    (cursor : input.pos = (0,y))
    (leftRow : ∀ i : Nat, i ≤ w → read input (xAt i) (y-3) =
      if i < w then some (digitGlyph (digitAt a i)) else none)
    (rightRow : ∀ i : Nat, i < w → read input (xAt i+2) (y-3) = some (digitGlyph (digitAt b i)))
    (mark : read input 0 (y-2) = some (glyph (by decide) (1 : InkFractionOrder.OrderMark)))
    (pairSpace : ∀ i : Nat, i < w → read input (xAt i) (y-1) = none ∧
      read input (xAt i+1) (y-1) = none)
    (above : ∀ u v : Int, 0 ≤ u → u ≤ xAt w → y < v → v ≤ y+3 → read input u v = none)
    (aBound : a < 10^w) (bBound : b < 10^w)
    (nonnegative : op = .subtract → b ≤ a) :
    ∃ out actions digits, Runs (combine op) input (out,true) actions ∧
      ResultRow out y w (sumValue op a b) digits ∧
      ∀ u v : Int, (u < 0 ∨ xAt w < u ∨ (v = y+3 ∧ u%4 = 1) ∨ (v ≠ y-1 ∧ v ≠ y+1 ∧ v ≠ y+2 ∧ v ≠ y+3)) →
        read out u v = read input u v := by
  let seedBoard := write input carry (carryGlyph (initialCarry op))
  have seeded := seed_runs op input y cursor mark (above _ _ (by omega) (by unfold xAt; omega) (by omega) (by omega))
  have initialRead (u v : Int) (off : (u,v) ≠ (0,y+2)) :
      read seedBoard u v = read input u v := by simp [seedBoard, InkDecimal.read, write, shift, cursor, off]
  let inv (i : Nat) (board : Board limits) :=
    ∃ (c : Carry) (ds : List Digit), board.pos = (xAt i,y) ∧
      read board (xAt i) (y+2) = some (carryGlyph c) ∧ ds.length = i ∧
      (∀ j : Nat, j < i → read board (xAt j) (y+3) = ds[j]?.map digitGlyph) ∧
      Conserves op (10^i) (a%10^i) (b%10^i) (digitsValue ds) c ∧
      ∀ u v : Int, ((v = y-1 ∨ v = y+1 ∨ v = y+3) → u < 0 ∨ xAt i ≤ u ∨ (v = y+3 ∧ u%4 = 1)) →
        (v = y+2 → u < 0 ∨ xAt i < u) → read board u v = read input u v
  have start : inv 0 seedBoard := by
    refine ⟨initialCarry op,[],?_,?_,rfl,by omega,?_,?_⟩
    · exact cursor
    · simp [seedBoard, InkDecimal.read, write, shift, cursor]
    · cases op <;> simp [Conserves, initialCarry, digitsValue, Nat.mod_one]
    · intro u v _ later
      apply initialRead
      intro same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have := later rfl
      dsimp [xAt] at this
      omega
  have step (i : Nat) (inside : i < w) (board : Board limits) (state : inv i board) :
      sees board (.occupied left) = true ∧
        ∃ out acts, Runs (column op) board (out,true) acts ∧ inv (i+1) out := by
    obtain ⟨c,ds,pos,cRead,len,written,conserved,frame⟩ := state
    have aRead : read board (xAt i) (y-3) = some (digitGlyph (digitAt a i)) := by
      rw [frame _ _ (by omega) (by omega)]
      simpa [inside] using leftRow i (by omega)
    have bRead : read board (xAt i+2) (y-3) = some (digitGlyph (digitAt b i)) := by
      rw [frame _ _ (by omega) (by omega)]
      exact rightRow i inside
    have emptyComp : read board (xAt i+1) (y-1) = none := by
      rw [frame _ _ (by omega) (by omega)]
      exact (pairSpace i inside).2
    have emptyPair : read board (xAt i) (y-1) = none := by
      rw [frame _ _ (by omega) (by omega)]
      exact (pairSpace i inside).1
    have blankAbove (u v : Int) (beyond : xAt i ≤ u) (aboveY : y < v)
        (notCarry : v = y+2 → xAt i < u) (inWidth : u ≤ xAt w)
        (inHeight : v ≤ y+3) : read board u v = none := by
      rw [frame _ _ (fun _ => .inr (.inl beyond)) (fun eq => .inr (notCarry eq))]
      exact above u v (by unfold xAt at beyond; omega) inWidth aboveY inHeight
    let s := columnSum (pairSum (digitAt a i) (effective op (digitAt b i))) c
    obtain ⟨out,acts,ran,atNext,digitWritten,carryWritten,unchanged⟩ :=
      column_runs op board (xAt i) y _ _ c pos aRead bRead cRead emptyComp emptyPair
        (blankAbove _ _ (by omega) (by omega) (by omega) (by unfold xAt; omega) (by omega))
        (blankAbove _ _ (by omega) (by omega) (by omega) (by unfold xAt; omega) (by omega))
        (blankAbove _ _ (by omega) (by omega) (by omega) (by unfold xAt; omega) (by omega))
    have seenA : sample board left = some (digitGlyph (digitAt a i)) := by
      simpa [sample, shift, pos, InkDecimal.read, Int.sub_eq_add_neg] using aRead
    have nextX : xAt (i+1) = xAt i+4 := by dsimp [xAt]; omega
    refine ⟨by simp [sees, seenA],out,acts,ran,highCarry s,ds ++ [lowDigit s],
      by simpa [nextX] using atNext, by simpa [nextX,s] using carryWritten, by simp [len],?_ ,?_ ,?_⟩
    · intro j small
      by_cases eq : j = i
      · subst j
        have atLast : (ds ++ [lowDigit s])[i]? = some (lowDigit s) := by
          rw [show i = ds.length from len.symm]
          simp
        simpa [atLast,s] using digitWritten
      · have earlier : j < i := by omega
        rw [unchanged _ _ (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
          (by simp [Prod.mk.injEq] <;> omega)
          (by simp [Prod.mk.injEq]; dsimp [xAt]; omega) (by simp [Prod.mk.injEq] <;> omega), written j earlier]
        rw [List.getElem?_append_left (by omega)]
    · rw [digitsValue_snoc, len]
      exact conserve_step op a b i (digitsValue ds) c conserved
    · intro u v afterDigits afterCarry
      have never : u ≠ xAt i ∨ v ≠ y-1 := by
        have h (eq : v = y-1) := afterDigits (.inl eq)
        dsimp [xAt] at *
        omega
      rw [unchanged _ _
        (by intro h; obtain ⟨hx,hy⟩ := Prod.mk.inj h; have := afterDigits (.inl hy); dsimp [xAt] at *; omega)
        (by intro h; obtain ⟨hx,hy⟩ := Prod.mk.inj h; have := afterDigits (.inl hy); dsimp [xAt] at *; omega)
        (by intro h; obtain ⟨hx,hy⟩ := Prod.mk.inj h; have := afterDigits (.inr (.inl hy)); dsimp [xAt] at *; omega)
        (by intro h; obtain ⟨hx,hy⟩ := Prod.mk.inj h; have := afterDigits (.inr (.inr hy)); dsimp [xAt] at *; omega)
        (by intro h; obtain ⟨hx,hy⟩ := Prod.mk.inj h; have := afterCarry hy; dsimp [xAt] at *; omega)]
      apply frame
      · intro h
        have := afterDigits h
        dsimp [xAt] at *
        omega
      · intro h
        have := afterCarry h
        dsimp [xAt] at *
        omega
  have halt (board : Board limits) (state : inv w board) : sees board (.occupied left) = false := by
    obtain ⟨c,ds,pos,cRead,len,written,conserved,frame⟩ := state
    have blank : read board (xAt w) (y-3) = none := by
      rw [frame _ _ (by omega) (by omega)]
      simpa using leftRow w (by omega)
    have visible : sample board left = none := by
      simpa [sample, shift, pos, InkDecimal.read, Int.sub_eq_add_neg] using blank
    simp [sees, visible]
  obtain ⟨mid,acts,scanned,c,ds,pos,cRead,len,written,conserved,frame⟩ :=
    sweep_runs (.occupied left) (column op) inv w step halt seedBoard start
  have blank : read mid (xAt w) (y+3) = none := by
    rw [frame _ _ (by omega) (by omega)]
    exact above _ _ (by unfold xAt; omega) (by omega) (by omega) (by omega)
  have last := finish_runs op mid (xAt w) y c pos cRead blank
  obtain ⟨front,frontRan⟩ := runs_then ⟨_,seeded⟩ ⟨acts,scanned⟩
  obtain ⟨actions,ran⟩ := runs_then ⟨front,frontRan⟩ ⟨_,last⟩
  refine ⟨write mid digit (digitGlyph (highDigit op c)),actions,ds ++ [highDigit op c],ran,⟨pos,
    by simp [len],?_,?_⟩,?_⟩
  · intro i within
    by_cases final : i = w
    · subst i
      simp [write, shift, pos, InkDecimal.read, show w = ds.length from len.symm]
    · have early : i < w := by omega
      have different : xAt i ≠ xAt w := by dsimp [xAt]; omega
      rw [List.getElem?_append_left (by omega)]
      simpa [write, shift, pos, InkDecimal.read, different] using written i early
  · rw [digitsValue_snoc, len]
    rw [Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound] at conserved
    cases op
    · exact conserved
    · have valid := nonnegative rfl
      have low := digitsValue_bound ds
      rw [len] at low
      have carryBound := c.isLt
      change digitsValue ds + 10^w*c.val + b = a + 10^w at conserved
      have carryOne : c.val = 1 := by
        by_cases one : c.val = 1
        · exact one
        · have zero : c.val = 0 := by omega
          simp [zero] at conserved
          omega
      simp [highDigit, sumValue]
      rw [carryOne, Nat.mul_one] at conserved
      omega

  · intro u v outside
    have notWritten : (u,v) ≠ (xAt w,y+3) := by simp [Prod.mk.injEq]; unfold xAt at *; omega
    simpa [write,sample,shift,pos,InkDecimal.read,notWritten] using
      frame u v (by omega) (by omega)

/-- Both cross-products and their combination fit a bounded worksheet region.
The frame records the untouched sites around that region for later routing. -/
theorem numerator_on_worksheet (op : Operation) (input : FractionForm × FractionForm)
    (original : Board limits) (cursor : original.pos = (0,0))
    (sheet : InkFractionCompare.OnWorksheet input original)
    (nonnegative : op = .subtract → input.2.num*input.1.den ≤ input.1.num*input.2.den) :
    ∃ out actions digits,
      Runs (numeratorProgram op) original (out,true) actions ∧
      ResultRow out (InkMultiply.height (InkFractionCompare.bands input))
        (InkFractionCompare.columns input) (sumValue op (input.1.num*input.2.den) (input.2.num*input.1.den))
        digits ∧
      (∀ u v : Int, let y := InkMultiply.height (InkFractionCompare.bands input)
        (u < 0 ∨ xAt (InkFractionCompare.columns input) < u ∨
          (v = y+3 ∧ u%4 = 1) ∨ (v ≠ y-1 ∧ v ≠ y+1 ∧ v ≠ y+2 ∧ v ≠ y+3)) →
        (∀ j < InkFractionCompare.bands input,
          ¬ InkFractionCompare.bandWrites (InkMultiply.height j) (InkFractionCompare.columns input) u v) →
        read out u v = read original u v) ∧
      (∀ x, x < 0 ∨ xAt (InkFractionCompare.columns input) < x ∨ x%4 = 1 →
        read out x (InkMultiply.height (InkFractionCompare.bands input)+3) =
          read original x (InkMultiply.height (InkFractionCompare.bands input)+3)) := by
  obtain ⟨products,front,ran,⟨atRows,_,left,right,initial,_,above,work⟩,unchanged⟩ :=
    InkFractionCompare.pairedProducts_on_worksheet input original cursor sheet
  simp only [InkMultiply.ColumnSpacing.stride, Int.zero_add] at left right work
  obtain ⟨out,tail,digits,combined,result,preserved⟩ :=
    combine_runs op products _ (InkFractionCompare.columns input)
      (input.1.num*input.2.den) (input.2.num*input.1.den) atRows
      (fun i inside => left i inside) (fun i inside => right i inside) initial
      (fun i inside => ⟨(work i inside).1,(work i inside).2.1⟩) above
      (InkFractionCompare.product_bound input false) (InkFractionCompare.product_bound input true)
      nonnegative
  obtain ⟨actions,finished⟩ := runs_then ⟨front,ran⟩ ⟨tail,combined⟩
  refine ⟨out,actions,digits,finished,result,?_,?_⟩
  · intro u v boundary outside safe
    exact (preserved u v outside).trans (unchanged u v safe)
  · intro u outside
    refine (preserved _ _ (outside.imp id (fun h => h.imp id (fun odd => .inl ⟨rfl,odd⟩)))).trans (unchanged _ _ ?_)
    intro j prior written
    have top := InkFractionCompare.bandWrite_top written
    unfold InkMultiply.height at top
    omega

theorem numeratorProgram_runs (op : Operation) (input : FractionForm × FractionForm)
    (nonnegative : op = .subtract → input.2.num*input.1.den ≤ input.1.num*input.2.den) :
    ∃ out actions digits,
      Runs (numeratorProgram op) (InkFractionCompare.display input) (out,true) actions ∧
      ResultRow out (InkMultiply.height (InkFractionCompare.bands input))
        (InkFractionCompare.columns input) (sumValue op (input.1.num*input.2.den) (input.2.num*input.1.den))
        digits ∧
      ∀ side j, j < InkFractionCompare.bands input →
        read out (InkFractionCompare.lane side) (InkMultiply.height j) =
          some (digitGlyph (digitAt (InkFractionCompare.denominator input side) j)) := by
  obtain ⟨products,front,ran,cursor,_,left,right,initial,header,above,work⟩ :=
    InkFractionCompare.pairedProducts_runs input
  simp only [InkMultiply.ColumnSpacing.stride, Int.zero_add] at left right work
  obtain ⟨out,tail,digits,combined,result,preserved⟩ :=
    combine_runs op products _ (InkFractionCompare.columns input)
      (input.1.num*input.2.den) (input.2.num*input.1.den) cursor
      (fun i inside => left i inside) (fun i inside => right i inside) initial
      (fun i inside => ⟨(work i inside).1,(work i inside).2.1⟩) above
      (InkFractionCompare.product_bound input false) (InkFractionCompare.product_bound input true)
      nonnegative
  obtain ⟨actions,finished⟩ := runs_then ⟨front,ran⟩ ⟨tail,combined⟩
  refine ⟨out,actions,digits,finished,result,?_⟩
  intro side j within
  rw [preserved _ _ (.inr (.inr (.inr (by unfold InkMultiply.height; omega))))]
  exact header side j within

/-- The per-column execution difference is exactly the extra unary complement
lookup. This counts only the arithmetic body, with its four cursor moves. -/
theorem columnPhysicalWork :
    physicalWork weights (column .add) = 18 ∧
      physicalWork weights (column .subtract) = 21 := by decide +kernel

end Grade4.InkFractionNumerator
