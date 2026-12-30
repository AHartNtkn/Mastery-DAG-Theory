import WholeNumbers

/-! Listing all factors of a number. The learner writes them behind the question, from left to right, with commas. The list can have any length. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

variable {phases : List (Nat × Phase)} [Distinct phases]

open Decimal Columns Columns.Mark Grade4

/-- The partners of the numbers from this one down to 1, if they are factors and not their own partners. -/
def partnersFrom (number : Nat) : Nat → List Nat
  | 0 => []
  | small + 1 => (if number % (small + 1) = 0 ∧ number / (small + 1) ≠ small + 1 then [number / (small + 1)] else []) ++ partnersFrom number small

/-- The factors from this number on: small ones until the quotient is smaller than the divisor, and then their partners. -/
def factorsFrom (number : Nat) : Nat → Nat → List Nat
  | 0, small => partnersFrom number (small - 1)
  | more + 1, small => if number / small < small then partnersFrom number (small - 1) else
      (if number % small = 0 then [small] else []) ++ factorsFrom number more (small + 1)

def factorsOf (number : Nat) : List Nat := 1 :: factorsFrom number number 2

/-- The numbers of a list, with a comma before each. -/
def commas (numbers : List Nat) : List Letter := numbers.flatMap fun number => .sign comma :: spelled number

/-- A list as it is written in the text, such as 1,2,3. -/
def listed : List Nat → List Letter
  | [] => []
  | number :: later => spelled number ++ commas later

theorem partners_mem {number : Nat} (pos : 0 < number) {factor : Nat} : ∀ {small : Nat}, factor ∈ partnersFrom number small ↔ ∃ other, 0 < other ∧ other ≤ small ∧ other * factor = number ∧ factor ≠ other
  | 0 => by simp only [partnersFrom, List.not_mem_nil, false_iff]; rintro ⟨_, _, _, _⟩; omega
  | small + 1 => by
    rw [partnersFrom, List.mem_append, partners_mem pos]
    constructor
    · rintro (member | ⟨other, pos', less, rest⟩)
      · split at member
        · rename_i both
          cases List.mem_singleton.mp member
          exact ⟨small + 1, by omega, Nat.le_refl _, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero both.1), both.2⟩
        · cases member
      · exact ⟨other, pos', by omega, rest⟩
    · rintro ⟨other, pos', less, rfl, off⟩
      by_cases same : other = small + 1
      · subst same
        rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ pos', ite_eq_left ⟨rfl, off⟩]
        exact .inl (.head _)
      · exact .inr ⟨other, pos', by omega, rfl, off⟩

theorem partners_sorted {number : Nat} (pos : 0 < number) : ∀ small, (partnersFrom number small).Pairwise (· < ·)
  | 0 => .nil
  | small + 1 => by
    rw [partnersFrom]
    refine List.pairwise_append.mpr ⟨by split <;> simp, partners_sorted pos small, fun one first other second => ?_⟩
    split at first
    · rename_i both
      cases List.mem_singleton.mp first
      obtain ⟨partner, pos', less, is_, _⟩ := (partners_mem pos).mp second
      refine Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_ne ?_ ?_)
      · rw [← is_]; exact Nat.mul_le_mul_right _ (by omega)
      · intro same
        have : 0 < other := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have : partner * other = (small + 1) * other := is_.trans same
        have := Nat.eq_of_mul_eq_mul_right (by assumption) this
        omega
    · cases first

/-- With all smaller numbers tried, these are the factors that are left. -/
theorem factors_from {number : Nat} (pos : 0 < number) : ∀ {more small : Nat}, 0 < small → number < small + more → (∀ other, 0 < other → other < small → other ≤ number / other) →
    (factorsFrom number more small).Pairwise (· < ·) ∧ ∀ factor, factor ∈ factorsFrom number more small ↔ small ≤ factor ∧ factor ∣ number := by
  have turn : ∀ {small : Nat}, 0 < small → number / small < small → (∀ other, 0 < other → other < small → other ≤ number / other) →
      (partnersFrom number (small - 1)).Pairwise (· < ·) ∧ ∀ factor, factor ∈ partnersFrom number (small - 1) ↔ small ≤ factor ∧ factor ∣ number := by
    intro small some_ over tried
    refine ⟨partners_sorted pos _, fun factor => (partners_mem pos).trans ⟨?_, ?_⟩⟩
    · rintro ⟨other, pos', less, is_, off⟩
      refine ⟨Nat.le_of_not_lt fun under => off ?_, ⟨other, by rw [← is_, Nat.mul_comm]⟩⟩
      have pos'' : 0 < factor := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have one := tried factor pos'' under
      have two := tried other pos' (by omega)
      rw [← is_, Nat.mul_div_cancel _ pos''] at one
      rw [← is_, Nat.mul_div_cancel_left _ pos'] at two
      omega
    · rintro ⟨least, other, is_⟩
      have pos' : 0 < other := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have less : other < small := by
        refine Nat.lt_of_le_of_lt ((Nat.le_div_iff_mul_le some_).mpr ?_) over
        rw [is_, Nat.mul_comm]; exact Nat.mul_le_mul_right _ least
      exact ⟨other, pos', by omega, by rw [is_, Nat.mul_comm], by omega⟩
  intro more
  induction more with
  | zero => intro small some_ enough tried; exact turn some_ (by rw [Nat.div_eq_of_lt (by omega)]; exact some_) tried
  | succ more ih =>
    intro small some_ enough tried
    rw [factorsFrom]
    split
    · exact turn some_ (by assumption) tried
    · rename_i under
      obtain ⟨sorted, every⟩ := ih (small := small + 1) (by omega) (by omega) fun other pos' less => by
        by_cases same : other = small
        · subst same; omega
        · exact tried other pos' (by omega)
      refine ⟨List.pairwise_append.mpr ⟨by split <;> simp, sorted, fun one first other second => ?_⟩, fun factor => ?_⟩
      · have := ((every other).mp second).1
        split at first
        · cases List.mem_singleton.mp first; omega
        · cases first
      · rw [List.mem_append, every]
        constructor
        · rintro (member | ⟨least, divides⟩)
          · split at member
            · cases List.mem_singleton.mp member; exact ⟨Nat.le_refl _, Nat.dvd_of_mod_eq_zero (by assumption)⟩
            · cases member
          · exact ⟨by omega, divides⟩
        · rintro ⟨least, divides⟩
          by_cases same : factor = small
          · subst same; rw [ite_eq_left (Nat.mod_eq_zero_of_dvd divides)]; exact .inl (.head _)
          · exact .inr ⟨by omega, divides⟩

theorem factorsOf_correct (input : FactorsInput) : factorsCorrect input (factorsOf input.val) := by
  obtain ⟨number, pos⟩ := input
  obtain ⟨sorted, every⟩ := factors_from pos (more := number) (small := 2) (by omega) (by omega) fun other pos' less => by
    obtain rfl : other = 1 := by omega
    simpa using Nat.succ_le_of_lt pos
  refine ⟨List.pairwise_cons.mpr ⟨fun factor member => ((every factor).mp member).1, sorted⟩, fun factor => ?_⟩
  rw [factorsOf, List.mem_cons, every]
  constructor
  · rintro (rfl | ⟨least, divides⟩)
    · exact ⟨by omega, Nat.one_dvd _⟩
    · exact ⟨by omega, divides⟩
  · rintro ⟨pos', divides⟩
    by_cases one : factor = 1
    · exact .inl one
    · exact .inr ⟨by omega, divides⟩

/-! Reading numbers in the text. -/

def NoDigit : List Letter → Prop
  | .digit _ :: _ => False
  | _ => True

theorem spelledTo_append (number : Nat) : ∀ places, spelledTo number places = ((List.range places).map fun place => Letter.digit (digitOf number place)).reverse
  | 0 => rfl
  | places + 1 => by rw [spelledTo, spelledTo_append number places, List.range_succ, List.map_append, List.reverse_append]; rfl

theorem spelled_digits (number : Nat) : spelled number = ((digits number).map Letter.digit).reverse := by
  rw [spelled, spelledTo_append, digits, List.map_map]; rfl

/-- A number in the text ends where the digits end. -/
theorem spelled_once {one other : Nat} {rest rest' : List Letter} (ends : NoDigit rest) (ends' : NoDigit rest') (same : spelled one ++ rest = spelled other ++ rest') : one = other ∧ rest = rest' := by
  have split_ : ∀ {digits digits' : List Nat} {rest rest' : List Letter}, NoDigit rest → NoDigit rest' → digits.map Letter.digit ++ rest = digits'.map Letter.digit ++ rest' → digits = digits' ∧ rest = rest' := by
    intro digits
    induction digits with
    | nil =>
      intro digits' rest rest' ends ends' same
      cases digits' with
      | nil => exact ⟨rfl, same⟩
      | cons => simp only [List.map_nil, List.nil_append] at same; subst same; exact ends.elim
    | cons digit digits ih =>
      intro digits' rest rest' ends ends' same
      cases digits' with
      | nil => simp only [List.map_nil, List.nil_append] at same; subst same; exact ends'.elim
      | cons digit' digits' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Letter.digit.injEq] at same
        obtain ⟨rfl, rfl⟩ := ih ends ends' same.2
        exact ⟨by rw [same.1], rfl⟩
  rw [spelled_digits, spelled_digits, ← List.map_reverse, ← List.map_reverse] at same
  obtain ⟨digits_, rest_⟩ := split_ ends ends' same
  refine ⟨?_, rest_⟩
  have := congrArg (fun digits => value digits.reverse) digits_
  simpa only [List.reverse_reverse, value_digits] using this

theorem spelled_some (number : Nat) : ∃ value rest, spelled number = .digit value :: rest := by
  obtain ⟨more, is_⟩ : ∃ more, width number = more + 1 := ⟨width number - 1, by have := width_pos number; omega⟩
  exact ⟨_, _, by rw [spelled, is_, spelledTo]⟩

theorem commas_end : ∀ numbers, NoDigit (commas numbers)
  | [] => trivial
  | _ :: _ => trivial

theorem commas_once : ∀ {one other : List Nat}, commas one = commas other → one = other
  | [], [], _ => rfl
  | [], _ :: _, same => by cases same
  | _ :: _, [], same => by cases same
  | first :: one, first' :: other, same => by
    have same : Letter.sign comma :: (spelled first ++ commas one) = .sign comma :: (spelled first' ++ commas other) := same
    obtain ⟨rfl, others⟩ := spelled_once (commas_end one) (commas_end other) (List.cons.inj same).2
    rw [commas_once others]

theorem listed_once : ∀ {one other : List Nat}, listed one = listed other → one = other
  | [], [], _ => rfl
  | [], first :: _, same => by obtain ⟨_, _, is_⟩ := spelled_some first; rw [listed, listed, is_] at same; cases same
  | first :: _, [], same => by obtain ⟨_, _, is_⟩ := spelled_some first; rw [listed, listed, is_] at same; cases same
  | first :: one, first' :: other, same => by
    have same : spelled first ++ commas one = spelled first' ++ commas other := same
    obtain ⟨rfl, others⟩ := spelled_once (commas_end one) (commas_end other) same
    rw [commas_once others]

/-! The work. -/

section Work

variable {places number : Nat} (some_ : 0 < places) (fits : 10 * (number + 1) < 10 ^ places)
include some_ fits

theorem partners_do [Taught .factors phases] [Taught .longDivision phases] [Taught .textLine phases] : ∀ {small : Nat}, small ≤ number → ∀ {queue : List Letter}, queue ≠ [] →
    Does phases places 178 [small, 0] [1] (formOf [(1, number)]) (formOf []) ⟨[], queue, commas (partnersFrom number small)⟩ := by
  intro small
  induction small with
  | zero =>
    intro _ queue _
    refine .go (name' := 184) (numbers' := [number, 0, 0, 0, 8, 0]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, rfl⟩ rfl rfl
    exact .finish named (phase_of .factors rfl) some_ (by room) (by room) rfl rfl rfl nofun nofun (by simp) nofun
  | succ small ih =>
    intro less queue started
    have quotient := Nat.div_le_self number (small + 1)
    have over : number % (small + 1) < small + 1 := Nat.mod_lt number (Nat.succ_pos small)
    have next : ∀ {queue : List Letter} {first : Nat}, first < 10 ^ places → queue ≠ [] → Does phases places 183 [first, small + 1] [1] (formOf [(1, number)]) (formOf []) ⟨[], queue, commas (partnersFrom number small)⟩ :=
      fun first_ started => .go (name' := 178) (numbers' := [small + 1 - 1, 0]) (ih (by omega) started) named (phase_of .factors rfl) (by room) (.take nofun nofun find find (by omega)) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
    refine .go (name' := divUp) (numbers' := [number, small + 1, 0, small + 1, 8, 0]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_gt (Nat.succ_pos small)]⟩ rfl rfl
    refine divided_does (next := partnerBack) (by decide) (by decide) some_ (by omega) (Nat.succ_pos small) (by omega) (by omega) ?_
    rw [partnersFrom]
    by_cases divides : number % (small + 1) = 0
    · refine .go (name' := 180) (numbers' := [number / (small + 1), small + 1]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_eq divides]⟩ rfl rfl
      by_cases same : number / (small + 1) = small + 1
      · rw [ite_eq_right fun both => both.2 same]
        exact .go (name' := 183) (numbers' := [number / (small + 1), small + 1]) (next (by omega) started) named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_eq same]⟩ rfl rfl
      · rw [ite_eq_left ⟨divides, same⟩]
        refine .go (name' := 181) (numbers' := [number / (small + 1), small + 1]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found)
          ⟨_, _, rfl, rfl, by rcases Nat.lt_or_gt_of_ne same with less | more; · rw [compare_lt less]
                              · rw [compare_gt more]⟩ rfl rfl
        refine .tell (name' := wrRaise) (numbers' := [10, number / (small + 1), 1, 1, small + 1]) (tape' := ⟨[], queue ++ [.sign comma], spelled (number / (small + 1)) ++ commas (partnersFrom number small)⟩) ?_ named (phase_of .factors rfl) (by room)
          .nothing nofun rfl (by decide) (by found) rfl rfl rfl (.put (.inr started) rfl)
        exact written_does (by decide) (next := 183) (by decide) some_ (by omega) (by omega) (by omega) (.inr (by simp)) (next (by omega) (by simp))
    · rw [ite_eq_right fun both => divides both.1]
      exact .go (name' := 183) (numbers' := [number / (small + 1), small + 1]) (next (by omega) started) named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rw [compare_gt (Nat.pos_of_ne_zero divides)]⟩ rfl rfl

theorem factors_do [Taught .factors phases] [Taught .longDivision phases] [Taught .textLine phases] : ∀ {more small : Nat}, 0 < small → small ≤ number + 1 → number < small + more → ∀ {queue : List Letter}, queue ≠ [] →
    Does phases places 171 [small] [1] (formOf [(1, number)]) (formOf []) ⟨[], queue, commas (factorsFrom number more small)⟩ := by
  /- Up to the point where the quotient is known. -/
  have divided : ∀ {small : Nat} {tape : Tape}, 0 < small → small ≤ number + 1 → Does phases places 173 [number / small, small, number % small] [1] (formOf [(1, number)]) (formOf []) tape →
      Does phases places 171 [small] [1] (formOf [(1, number)]) (formOf []) tape := by
    intro small tape pos less rest
    have quotient := Nat.div_le_self number small
    have over := Nat.mod_lt number pos
    refine .go (name' := divUp) (numbers' := [number, small, 0, small, 7, 0]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
    refine divided_does (next := factorBack) (by decide) (by decide) some_ (by omega) pos (by omega) (by omega) ?_
    exact .go (name' := 173) (numbers' := [number / small, small, number % small]) rest named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  have turn : ∀ {small : Nat}, 0 < small → small ≤ number + 1 → number / small < small → ∀ {queue : List Letter}, queue ≠ [] →
      Does phases places 171 [small] [1] (formOf [(1, number)]) (formOf []) ⟨[], queue, commas (partnersFrom number (small - 1))⟩ := by
    intro small pos less under queue started
    have quotient := Nat.div_le_self number small
    have over := Nat.mod_lt number pos
    refine divided pos less ?_
    refine .go (name' := 177) (numbers' := [number % small, 0, small]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_lt under]⟩ rfl rfl
    exact .go (name' := 178) (numbers' := [small - 1, 0]) (partners_do some_ fits (by omega) started) named (phase_of .factors rfl) (by room) (.take nofun nofun find find (by omega)) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
  intro more
  induction more with
  | zero => intro small pos less enough queue started; exact turn pos less (by rw [Nat.div_eq_of_lt (by omega)]; exact pos) started
  | succ more ih =>
    intro small pos less enough queue started
    rw [factorsFrom]
    split
    · exact turn pos less (by assumption) started
    · rename_i under
      have quotient := Nat.div_le_self number small
      have over := Nat.mod_lt number pos
      have next : ∀ {queue : List Letter} {numbers : List Nat}, (∀ other ∈ small :: numbers, other < 10 ^ places) → queue ≠ [] → Does phases places 176 (small :: numbers) [1] (formOf [(1, number)]) (formOf []) ⟨[], queue, commas (factorsFrom number more (small + 1))⟩ :=
        fun small_ started => .go (name' := 171) (numbers' := [small + 1]) (ih (by omega) (by omega) (by omega) started) named (phase_of .factors rfl) small_ (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
      refine divided pos less ?_
      refine .go (name' := 174) (numbers' := [number % small, 0, small]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt under) with less | same; · rw [compare_gt less]
                            · rw [compare_eq same.symm]⟩ rfl rfl
      by_cases divides : number % small = 0
      · rw [ite_eq_left divides]
        refine .go (name' := 175) (numbers' := [small]) ?_ named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_eq divides]⟩ rfl rfl
        refine .tell (name' := wrRaise) (numbers' := [10, small, 1, 0, small]) (tape' := ⟨[], queue ++ [.sign comma], spelled small ++ commas (factorsFrom number more (small + 1))⟩) ?_ named (phase_of .factors rfl) (by room)
          .nothing nofun rfl (by decide) (by found) rfl rfl rfl (.put (.inr started) rfl)
        exact written_does (by decide) (next := 176) (by decide) some_ (by omega) (by omega) (by omega) (.inr (by simp)) (next (by room) (by simp))
      · rw [ite_eq_right divides]
        exact .go (name' := 176) (numbers' := [small]) (next (by room) started) named (phase_of .factors rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_gt (Nat.pos_of_ne_zero divides)]⟩ rfl rfl

end Work

def factorsQuestion : Question FactorsInput where
  name _ := 170
  inputs input := [input.val]
  text _ := [.sign colon]
  places input := width (input.val + 1) + 1
  count := 1
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    have := lt_width (input.val + 1)
    simp only [List.mem_singleton, forall_eq, Nat.pow_succ]; omega
  same_ one other same _ := Subtype.ext (by simpa using same)

/-- The number stands under the line. The list goes on after a colon, with commas. -/
def factorsNotation : Notation FactorsInput (List Nat) Mark := factorsQuestion.written listed fun _ _ => listed_once

theorem factors_right [Taught .factors phases] [Taught .longDivision phases] [Taught .textLine phases] (input : FactorsInput) : ComesTo phases factorsNotation input (factorsOf input.val) := by
  obtain ⟨number, pos⟩ := input
  have fits : 10 * (number + 1) < 10 ^ (width (number + 1) + 1) := by have := lt_width (number + 1); rw [Nat.pow_succ]; omega
  have some_ : 0 < width (number + 1) + 1 := Nat.succ_pos _
  refine .written (form := formOf [(1, number)]) (verdict := formOf []) ?_ (fun row value is_ => ?_) nofun
  · show Does phases (width (number + 1) + 1) 170 [] [1] _ _ ⟨[], [.sign colon], listed (factorsOf number)⟩
    have one : listed (factorsOf number) = .digit 1 :: commas (factorsFrom number number 2) := by
      rw [factorsOf, listed, show spelled 1 = [.digit 1] by simp [spelled, width, spelledTo, digitOf]]; rfl
    rw [one]
    refine .tell (name' := 171) (numbers' := [2]) (tape' := ⟨[], [.sign colon, .digit 1], commas (factorsFrom number number 2)⟩) (factors_do some_ fits (by decide) (by omega) (by omega) (by simp)) named (phase_of .factors rfl) (by room)
      .nothing nofun rfl (by decide) (by found) rfl rfl rfl ?_
    exact .put (letter := .digit 1) (queue := [.sign colon]) (.inr (by simp)) (show Put.Says _ _ (.letter (.digit 1)) _ from rfl)
  · match row with
    | 0 => cases is_
    | 1 => exact is_
    | _ + 2 => cases is_

end Ink.Ledger
