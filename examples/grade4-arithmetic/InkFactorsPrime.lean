import InkFactorsArithmetic

/-! Verified primality search over the shared long-division trials. -/

set_option autoImplicit false

namespace Grade4.InkFactors
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkDivide

private theorem divides_iff_zero (n trial quotient remainder : Nat)
    (eq : n = quotient * trial + remainder) (bound : remainder < trial) :
    trial ∣ n ↔ remainder = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero, eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt bound]

private def onlyTrivialFactors (n : Nat) : Prop :=
  ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

private theorem no_more (n trial quotient remainder : Nat)
    (nPositive : 0 < n) (trialPositive : 0 < trial)
    (eq : n = quotient*trial+remainder) (bound : remainder < trial) (below : quotient < trial)
    (earlier : ∀ d, 2 ≤ d → d < trial → ¬ d ∣ n) : onlyTrivialFactors n := by
  intro d dvd
  by_cases trivial : d = 1 ∨ d = n
  · exact trivial
  · obtain ⟨e, product⟩ := dvd
    have dPos : 2 ≤ d := by
      have notZero : d ≠ 0 := by intro h; simp [h] at product; omega
      omega
    have ePos : 2 ≤ e := by
      have notZero : e ≠ 0 := by intro h; simp [h] at product; omega
      have notOne : e ≠ 1 := by intro h; simp [h] at product; exact trivial (.inr product.symm)
      omega
    by_cases smaller : d < trial
    · exact False.elim (earlier d dPos smaller ⟨e,product⟩)
    · by_cases other : e < trial
      · exact False.elim (earlier e ePos other ⟨d,by rw [product, Nat.mul_comm]⟩)
      · exact False.elim (no_later_pair n trial quotient remainder trialPositive eq bound below
          ⟨d,e,by omega,by omega,product⟩)

private theorem has_factor (n trial quotient : Nat) (trialMin : 2 ≤ trial) (qlarge : trial ≤ quotient)
    (eq : n = quotient*trial) : ¬ onlyTrivialFactors n := by
  intro says
  have nLarge : trial + trial ≤ n := by
    rw [eq]
    have bound := Nat.mul_le_mul_right trial (show 2 ≤ quotient by omega)
    omega
  have found := says trial ⟨quotient, by rw [eq, Nat.mul_comm]⟩
  omega

/-- With the original dividend loaded, the remaining primality trials either
find a written nontrivial factor or certify that no pair remains. -/
theorem prime_search_runs (input : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (ready : Band input y columns digits [] false)
    (above : InkDecimal.read input 0 (y+7) = none)
    (fullWidth : digits.length = columns.length)
    (nMin : 2 ≤ digitValue digits.reverse)
    (trialMin : 2 ≤ inputValue Prod.snd columns)
    (padded : 10*(digitValue digits.reverse+1) ≤ 10^columns.length)
    (trialFits : inputValue Prod.snd columns ≤ digitValue digits.reverse+1)
    (emptyRem : inputValue Prod.fst columns = 0)
    (earlier : ∀ d, 2 ≤ d → d < inputValue Prod.snd columns → ¬ d ∣ digitValue digits.reverse) :
    ∃ (output : Board limits) (actions : List (Action limits)) (answer : Bool), Runs primeProgram input (output,true) actions ∧
      (y ≤ 0 → readPrime output = some answer) ∧
      (answer = true ↔ onlyTrivialFactors (digitValue digits.reverse)) := by
  let n := digitValue digits.reverse
  let trial := inputValue Prod.snd columns
  obtain ⟨output, first, level, quo, rem, stepRan, _, below, equation, remBound, recorded, branch, _, _, _⟩ :=
    searchStep_runs true input y columns digits ready above fullWidth (by omega)
      padded trialFits emptyRem
  have active : sees input (.occupied unread) = true := by
    rw [ready.sees_unread]
    cases digits with
    | nil => simp [digitValue] at nMin
    | cons d ds => rfl
  by_cases small : quo < trial
  · have outcomeStop : arithmeticOutcome quo trial rem = 0 := by simp [arithmeticOutcome, small]
    have terminal : output.pos = (0,level) ∧ InkDecimal.read output (-2) level = none := by
      simpa [← show trial = inputValue Prod.snd columns from rfl, outcomeStop, continues, continuePrime] using branch
    have off : sees output (.occupied unread) = false := by
      have blank : sample output unread = none := by
        simpa [sample, shift, terminal.1, InkDecimal.read] using terminal.2
      simp [sees, blank]
    obtain ⟨actions, total⟩ := repeat_step (.occupied unread) (searchStep true) active ⟨first,stepRan⟩
      (repeat_stop (.occupied unread) (searchStep true) output off)
    have yes := no_more n trial quo rem (by omega) (by omega) equation remBound small earlier
    refine ⟨output, actions, true, total, ?_, by simp [yes, n]⟩
    intro notHigh
    have mark : InkDecimal.read output (-1) (level+3) = some (outcomeGlyph 0) := by
      simpa [← show trial = inputValue Prod.snd columns from rfl, outcomeStop] using recorded
    simp [readPrime, terminal.1, mark, show level < 0 by omega, guard, bind, Option.bind, pure]
  · by_cases exactFactor : rem = 0
    · let mark := if quo = trial then (2 : Fin 4) else 3
      have outcomeStop : arithmeticOutcome quo trial rem = mark := by simp [arithmeticOutcome, small, exactFactor, mark]
      have terminal : output.pos = (0,level) ∧ InkDecimal.read output (-2) level = none := by
        have turn : continues true mark ≠ 1 := by
          by_cases h : quo = trial <;> simp only [mark, h, ite_true, ite_false] <;> decide
        simpa [← show trial = inputValue Prod.snd columns from rfl, outcomeStop, turn] using branch
      have off : sees output (.occupied unread) = false := by
        have blank : sample output unread = none := by
          simpa [sample, shift, terminal.1, InkDecimal.read] using terminal.2
        simp [sees, blank]
      obtain ⟨actions, total⟩ := repeat_step (.occupied unread) (searchStep true) active ⟨first,stepRan⟩
        (repeat_stop (.occupied unread) (searchStep true) output off)
      have no := has_factor n trial quo trialMin (by omega) (by simpa [exactFactor] using equation)
      refine ⟨output, actions, false, total, ?_, by simp [no, n]⟩
      intro notHigh
      have record : InkDecimal.read output (-1) (level+3) = some (outcomeGlyph mark) := by
        simpa [← show trial = inputValue Prod.snd columns from rfl, outcomeStop] using recorded
      by_cases equal : quo = trial <;>
        simp [readPrime, terminal.1, record, mark, equal, outcomeGlyph, show level < 0 by omega,
          guard, bind, Option.bind, pure] <;> exact (by decide : outcomeGlyph 3 ≠ (14 : Glyph limits))
    · have outcomeContinue : arithmeticOutcome quo trial rem = 1 := by simp [arithmeticOutcome, small, exactFactor]
      obtain ⟨fresh, nextY, _, lower, nextBand, gap, sameWidth, nextRem, nextTrial⟩ :=
        (by simpa [← show trial = inputValue Prod.snd columns from rfl, outcomeContinue, continues, continuePrime]
          using branch :
          ∃ (fresh : Columns) (nextY : Int), nextY+7 < level ∧ nextY < y ∧ Band output nextY fresh digits [] false ∧
            InkDecimal.read output 0 (nextY+7) = none ∧ fresh.length = columns.length ∧
            inputValue Prod.fst fresh = 0 ∧ inputValue Prod.snd fresh = trial+1)
      have trialNotDivides : ¬ trial ∣ n := by
        rw [divides_iff_zero n trial quo rem equation remBound]
        exact exactFactor
      have nextEarlier (d : Nat) (minimum : 2 ≤ d) (before : d < inputValue Prod.snd fresh) : ¬ d ∣ n := by
        by_cases current : d = trial
        · simpa [current] using trialNotDivides
        · exact earlier d minimum (by omega)
      have stays : inputValue Prod.snd fresh ≤ n+1 := by
        have qPos : 1 ≤ quo := by omega
        have multiply := Nat.mul_le_mul_right trial qPos
        rw [Nat.one_mul] at multiply
        change n = quo * trial + rem at equation
        omega
      obtain ⟨last, tail, answer, ran, read, correctness⟩ :=
        prime_search_runs output nextY fresh digits nextBand gap (by simpa [sameWidth] using fullWidth)
          nMin (by omega) (by simpa [sameWidth] using padded) stays nextRem nextEarlier
      obtain ⟨actions, total⟩ := repeat_step (.occupied unread) (searchStep true) active ⟨first,stepRan⟩ ⟨tail,ran⟩
      exact ⟨last, actions, answer, total, fun nonpos => read (by omega), correctness⟩
termination_by digitValue digits.reverse + 2 - inputValue Prod.snd columns
decreasing_by omega


private theorem value_pad (select : Digit × Digit → Digit)
    (cols : Columns) (zero : select (0,0) = 0) :
    inputValue select (cols ++ [(0,0)]) = inputValue select cols := by
  induction cols with
  | nil => simp [inputValue, zero]
  | cons head tail ih => simp [inputValue, ih]

/-- Load the original dividend and the first trial, with one extra high place. -/
theorem display_initialSearch (a b : Nat) :
    ∃ columns digits, Band (InkGcd.displayOperands a b) 0 columns digits [] false ∧
      InkDecimal.read (InkGcd.displayOperands a b) 0 7 = none ∧
      digits.length = columns.length ∧ digitValue digits.reverse = a ∧
      inputValue Prod.snd columns = b ∧ inputValue Prod.fst columns = 0 ∧
      10 * (a+1) ≤ 10 ^ columns.length := by
  let base := decimalColumns a b
  let padded := base ++ [(0,0)]
  let columns : Columns := padded.map (fun pair => (0,pair.2))
  let digits := (padded.map Prod.fst).reverse
  have loaded : Band (InkGcd.displayOperands a b) 0 columns digits [] false := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change (InkGcd.displayOperands a b).ink ((i : Int),0) = _
      have negative : ¬ (i : Int) ≤ -2 := by omega
      simp only [InkGcd.displayOperands, columns, padded, base, negative, false_and, ite_false,
        Int.natCast_nonneg, Int.toNat_natCast, ite_true, List.getElem?_map, Option.map_map,
        Function.comp_def]

    · intro i
      change (InkGcd.displayOperands a b).ink ((i : Int),-2) = _
      simp only [InkGcd.displayOperands, columns, padded, base, show ¬ (-2 : Int) = 0 by decide,
        and_false, ite_false, Int.natCast_nonneg, Int.toNat_natCast, ite_true, List.getElem?_map,
        Option.map_map, Function.comp_def]
    · intro i
      have left : -2-(i : Int) ≤ -2 := by omega
      have addr : (-(-2-(i : Int))-2).toNat = i := by omega
      change (InkGcd.displayOperands a b).ink (-2-(i : Int),0) = _
      simp [InkGcd.displayOperands, digits, padded, base, left, addr]
    · intro i
      change (InkGcd.displayOperands a b).ink (-2-(i : Int),1) = none
      simp [InkGcd.displayOperands]
    · rfl
    · intro u v _ outside
      simp only [BandSlots, columns, List.length_map] at outside
      change (InkGcd.displayOperands a b).ink (u,v) = none
      by_cases nonnegative : 0 ≤ u
      · by_cases rem : v = 0
        · subst v
          have past : padded.length ≤ u.toNat := by omega
          simp [InkGcd.displayOperands, padded, base, nonnegative,
            show ¬ u ≤ -2 by omega, List.getElem?_eq_none past]
        · by_cases div : v = -2
          · subst v
            have past : padded.length ≤ u.toNat := by omega
            simp [InkGcd.displayOperands, padded, base, nonnegative, List.getElem?_eq_none past]
          · simp [InkGcd.displayOperands, nonnegative, rem, div]
      · simp [InkGcd.displayOperands, nonnegative, show ¬ (u ≤ -2 ∧ v = 0) by omega]
  have initialZero (cs : Columns) : inputValue Prod.fst (cs.map (fun pair => (0,pair.2))) = 0 := by
    induction cs <;> simp_all [inputValue]
  have leftValue : digitValue digits.reverse = a := by
    rw [show digits.reverse = padded.map Prod.fst by simp [digits], ← inputValue_map,
      show padded = base ++ [(0,0)] by rfl, value_pad _ _ rfl]
    exact (decimalColumns_values a b).1
  have rightValue : inputValue Prod.snd columns = b := by
    rw [inputValue_map, show columns.map Prod.snd = padded.map Prod.snd by
      simp [columns, List.map_map, Function.comp_def], ← inputValue_map, value_pad _ _ rfl]
    exact (decimalColumns_values a b).2
  have paddedLimit : 10 * (a+1) ≤ 10^columns.length := by
    have small := InkSubtract.digitValue_lt (base.map Prod.fst)
    rw [← inputValue_map, show inputValue Prod.fst base = a from (decimalColumns_values a b).1,
      List.length_map] at small
    have length : columns.length = base.length+1 := by simp [columns,padded]
    rw [length, Nat.pow_succ, Nat.mul_comm _ 10]
    exact Nat.mul_le_mul_left 10 (by omega)
  exact ⟨columns, digits, loaded, rfl, by simp [columns,digits], leftValue, rightValue, initialZero _, paddedLimit⟩

/-- The frozen primality contract is decided by the visible trial search. -/
theorem solves_is_prime_on_worksheet (input : PrimeInput) (original : Board limits)
    (cursor : original.pos = (0,0))
    (workspace : ∀ u v : Int, v ≤ 4 ∨ (u,v) = (0,7) →
      InkDecimal.read original u v = InkDecimal.read (displayPrime input) u v) :
    ∃ output actions answer, Runs primeProgram original (output,true) actions ∧
      readPrime output = some answer ∧ isPrimeCorrect input answer := by
  obtain ⟨cols, digits, loaded, blank, width, left, right, zero, padded⟩ :=
    display_initialSearch input.val 2
  have loadedOriginal := loaded.on_worksheet (original := original) cursor
    (fun u v low => workspace u v (.inl (by omega)))
  have blankOriginal : InkDecimal.read original 0 7 = none :=
    (workspace 0 7 (.inr rfl)).trans blank
  obtain ⟨output, actions, answer, ran, read, correct⟩ :=
    prime_search_runs original 0 cols digits loadedOriginal blankOriginal width
      (by simpa [left] using input.property) (by simp [right]) (by simpa [left] using padded)
      (by have := input.property; rw [left,right]; omega) zero
      (fun d hd before => by simp [right] at before; omega)
  exact ⟨output, actions, answer, ran, read (by decide), by
    change answer = true ↔ onlyTrivialFactors input.val
    simpa [left] using correct⟩

theorem solves_is_prime (input : PrimeInput) :
    ∃ output actions answer, Runs primeProgram (displayPrime input) (output,true) actions ∧
      readPrime output = some answer ∧ isPrimeCorrect input answer := by
  exact solves_is_prime_on_worksheet input (displayPrime input) rfl (fun _ _ _ => rfl)

end Grade4.InkFactors
