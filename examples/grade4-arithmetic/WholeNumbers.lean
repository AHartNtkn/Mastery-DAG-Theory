import Phases
import Suite

/-! Tasks with whole numbers that are made of several calculations: multiplying, dividing, the greatest common divisor, the least common multiple, comparing, primes, rounding and place value. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

variable {phases : List (Nat × Phase)} [Distinct phases]

open Decimal Columns Columns.Mark Grade4
open Run (digit_first)

/-- Everything about the rows of a finished form that only needs their list. -/
macro "rows" : tactic => `(tactic| simp [formOf, List.lookup, keep])

/-- There are no marks in the question. -/
theorem no_marks {marks : Nat → Option (Nat × Nat)} : ∀ row mark, formOf ([] : List (Nat × Nat × Nat)) row = some mark → marks row = some mark := fun _ _ => nofun

theorem ten_le {places : Nat} (some_ : 0 < places) : 10 ≤ 10 ^ places := Nat.pow_le_pow_right (n := 10) (i := 1) (by decide) some_

theorem ten_room {number places : Nat} (fits : number < 10 ^ places) : 10 * number < 10 ^ (places + 1) := by rw [Nat.pow_succ]; omega

/-- One question number is at the top. -/
theorem one_asked {one : Nat} {rest : List (Nat × Nat)} : ∀ row number, atTop [one] row = some number → formOf ((1, one) :: rest) row = some number
  | 0, _, is_ | _ + 2, _, is_ => by cases is_
  | 1, _, is_ => by cases is_; rfl

theorem two_asked {one other : Nat} {rest : List (Nat × Nat)} : ∀ row number, atTop [one, other] row = some number → formOf ((1, one) :: (2, other) :: rest) row = some number
  | 0, _, is_ | _ + 3, _, is_ => by cases is_
  | 1, _, is_ | 2, _, is_ => by cases is_; rfl

/-- The one answer is in this row. -/
theorem one_answer {answer places row : Nat} {form : Nat → Option Nat} (there : form row = some answer) (small : answer < 10 ^ places) : ∀ index number, [answer][index]? = some number →
    form (row + index) = some number ∧ number < 10 ^ places
  | 0, _, is_ => by cases is_; exact ⟨there, small⟩
  | _ + 1, _, is_ => by cases is_

section Answer

variable {places : Nat}

/-- One answer goes under two numbers. -/
theorem answer_two [Taught .lookingOver phases] {one other result : Nat} {more : List Nat} (some_ : 0 < places) (small : ∀ number ∈ [one, other, result], number < 10 ^ places) (more_ : ∀ number ∈ more, number < 10 ^ places) :
    Does phases places answer (result :: more) [1, 2] (formOf [(1, one), (2, other), (3, result)]) (formOf []) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at small
  refine .finish named (phase_of .lookingOver rfl) some_ (by simpa using ⟨small.2.2, more_⟩) (by simpa using small) rfl rfl rfl ?_ nofun (by rows) nofun
  simp only [List.forall_mem_singleton]
  exact ⟨by decide, by decide, by decide, result, rfl, rfl, (by decide : 0 < 7), small.2.2⟩

/-- One answer goes under one number, with a row left free. -/
theorem answer_one [Taught .lookingOver phases] {one result : Nat} (some_ : 0 < places) (small : one < 10 ^ places) (small' : result < 10 ^ places) :
    Does phases places answer [result] [1] (formOf [(1, one), (3, result)]) (formOf []) := by
  refine .finish named (phase_of .lookingOver rfl) some_ (by simpa using small') (by simpa using ⟨small, small'⟩) rfl rfl rfl ?_ nofun (by rows) nofun
  simp only [List.forall_mem_singleton]
  exact ⟨by decide, by decide, by decide, result, rfl, rfl, (by decide : 0 < 7), small'⟩

end Answer

/-! Multiplying. -/

def multiplyQuestion : Question (Nat × Nat) where
  name _ := 40
  inputs input := [input.1, input.2]
  places input := width input.1 + width input.2
  count := 2
  length_ _ := rfl
  few := by decide
  some_ input := by have := width_pos input.1; omega
  fits input := by
    have := Nat.lt_of_lt_of_le (lt_width input.1) (Nat.pow_le_pow_right (n := 10) (by decide) (Nat.le_add_right (width input.1) (width input.2)))
    have := Nat.lt_of_lt_of_le (lt_width input.2) (Nat.pow_le_pow_right (n := 10) (by decide) (Nat.le_add_left (width input.2) (width input.1)))
    simp; omega
  same_ _ _ same _ := by simpa [Prod.ext_iff] using same

theorem product_room (one other : Nat) : one * 10 ^ width other < 10 ^ (width one + width other) := by
  rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right (lt_width _) (Nat.pow_pos (by decide))

theorem product_small (one other : Nat) : one * other < 10 ^ (width one + width other) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (lt_width other))) (product_room one other)

def multiplyNotation : Notation (Nat × Nat) Nat Mark := multiplyQuestion.numbers 3 (answers := 1) (fun result => [result]) (fun _ => rfl) (fun _ _ same => by simpa using same)

theorem multiply_right [Taught .longMultiplication phases] [Taught .lookingOver phases] (input : Nat × Nat) : ComesTo phases multiplyNotation input (input.1 * input.2) := by
  obtain ⟨one, other⟩ := input
  have some_ := multiplyQuestion.some_ (one, other)
  have fits := multiplyQuestion.fits (one, other)
  simp only [multiplyQuestion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at some_ fits
  have ten := ten_le some_
  have small := product_small one other
  refine .numbers (form := formOf [(1, one), (2, other), (3, one * other)]) (verdict := formOf []) ?_ two_asked no_marks (one_answer rfl small)
  change Does phases (width one + width other) 40 [] [1, 2] _ _
  refine .go (numbers' := [other, 0, one, 0, 0, 0]) ?_ named (phase_of .longMultiplication rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  exact times_does (next := answer) (by decide) (by decide) some_ (by omega) fits.2 (product_room _ _) small (answer_two some_ (by simpa using ⟨fits.1, fits.2, small⟩) (by simp; omega))

/-! Dividing. -/

def divmodQuestion : Question DivmodInput where
  name _ := 147
  inputs input := [input.1, input.2.val]
  places input := width (max input.1 input.2.val) + 1
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    have := ten_room (lt_width (max input.1 input.2.val))
    simp; omega
  same_ _ _ same _ := by
    simp only [List.cons.injEq, and_true] at same
    exact Prod.ext same.1 (Subtype.ext same.2)

def divmodNotation : Notation DivmodInput (Nat × Nat) Mark := divmodQuestion.numbers 3 (answers := 2) (fun result => [result.1, result.2]) (fun _ => rfl) (fun _ _ same => by simpa [Prod.ext_iff] using same)

theorem divmod_correct (input : DivmodInput) : divmodCorrect input (input.1 / input.2.val, input.1 % input.2.val) := ⟨(Nat.div_add_mod' _ _).symm, Nat.mod_lt _ input.2.property⟩

theorem divmod_right [Taught .longDivision phases] (input : DivmodInput) : ComesTo phases divmodNotation input (input.1 / input.2.val, input.1 % input.2.val) := by
  obtain ⟨number, divisor, pos⟩ := input
  have some_ : 0 < width (max number divisor) + 1 := Nat.succ_pos _
  have fits := ten_room (lt_width (max number divisor))
  have ten := ten_le some_
  have less := Nat.mod_lt number pos
  have quotient := Nat.div_le_self number divisor
  refine .numbers (form := formOf [(1, number), (2, divisor), (3, number / divisor), (4, number % divisor)]) (verdict := formOf []) ?_ two_asked no_marks fun index result is_ => ?_
  · change Does phases (width (max number divisor) + 1) 147 [] [1, 2] _ _
    refine .go (numbers' := [number, divisor, 0, divisor, 6, 0]) ?_ named (phase_of .longDivision rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
    refine divided_does (next := divmodAnswer) (by decide) (by decide) some_ (by omega) pos (by omega) (by omega) ?_
    refine .finish named (phase_of .longDivision rfl) some_ (by room) (by simp; omega) rfl rfl rfl ?_ nofun (by rows) nofun
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, (by decide : 4 < 7), by omega⟩, by decide, by decide, by decide, _, rfl, rfl, (by decide : 0 < 7), by omega⟩
  · change _ ∧ _ < 10 ^ (width (max number divisor) + 1)
    match index with
    | 0 => cases is_; exact ⟨rfl, show number / divisor < _ by omega⟩
    | 1 => cases is_; exact ⟨rfl, show number % divisor < _ by omega⟩
    | _ + 2 => cases is_

/-! The greatest common divisor and the least common multiple. -/

theorem positive_same {one other : GcdLcmInput} (same : [one.1.val, one.2.val] = [other.1.val, other.2.val]) : one = other := by
  simp only [List.cons.injEq, and_true] at same
  exact Prod.ext (Subtype.ext same.1) (Subtype.ext same.2)

/-- There is one place more than the larger number needs. -/
def gcdQuestion : Question GcdLcmInput where
  name _ := 42
  inputs input := [input.1.val, input.2.val]
  places input := width (max input.1.val input.2.val) + 1
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    have := ten_room (lt_width (max input.1.val input.2.val))
    simp; omega
  same_ _ _ same _ := positive_same same

def gcdNotation : Notation GcdLcmInput Nat Mark := gcdQuestion.numbers 3 (answers := 1) (fun result => [result]) (fun _ => rfl) (fun _ _ same => by simpa using same)

theorem gcd_right [Taught .gcd phases] [Taught .longDivision phases] [Taught .lookingOver phases] (input : GcdLcmInput) : ComesTo phases gcdNotation input (Nat.gcd input.1.val input.2.val) := by
  obtain ⟨⟨one, pos⟩, other, pos'⟩ := input
  have some_ : 0 < width (max one other) + 1 := Nat.succ_pos _
  have room_ := ten_room (lt_width (max one other))
  have ten := ten_le some_
  have most := Nat.gcd_le_left other pos
  refine .numbers (form := formOf [(1, one), (2, other), (3, Nat.gcd one other)]) (verdict := formOf []) ?_ two_asked no_marks (one_answer rfl (Nat.lt_of_le_of_lt most (by change one < 10 ^ (width (max one other) + 1); omega)))
  change Does phases (width (max one other) + 1) 42 [] [1, 2] _ _
  refine .go (numbers' := [one, 0, other, 0, 0]) ?_ named (phase_of .gcd rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  exact common_does (next := answer) (by decide) (by decide) some_ (by omega) (by omega) (by omega) (answer_two some_ (by simp; omega) nofun)

/-- There is room for the product. The least common multiple is never larger. -/
def lcmQuestion : Question GcdLcmInput where
  name _ := 44
  inputs input := [input.1.val, input.2.val]
  places input := width input.1.val + width input.2.val
  count := 2
  length_ _ := rfl
  few := by decide
  some_ input := multiplyQuestion.some_ (input.1.val, input.2.val)
  fits input := multiplyQuestion.fits (input.1.val, input.2.val)
  same_ _ _ same _ := positive_same same

def lcmNotation : Notation GcdLcmInput Nat Mark := lcmQuestion.numbers 3 (answers := 1) (fun result => [result]) (fun _ => rfl) (fun _ _ same => by simpa using same)

theorem lcm_right [Taught .lcm phases] [Taught .gcd phases] [Taught .longDivision phases] [Taught .longMultiplication phases] [Taught .lookingOver phases] (input : GcdLcmInput) : ComesTo phases lcmNotation input (Nat.lcm input.1.val input.2.val) := by
  obtain ⟨⟨one, pos⟩, other, pos'⟩ := input
  have some_ := multiplyQuestion.some_ (one, other)
  have fits := multiplyQuestion.fits (one, other)
  simp only [multiplyQuestion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at some_ fits
  have ten := ten_le some_
  have some_one := width_pos one
  have some_other := width_pos other
  have small := product_small one other
  have room_ : 10 * one < 10 ^ (width one + width other) := Nat.lt_of_lt_of_le (ten_room (lt_width one)) (Nat.pow_le_pow_right (by decide) (by omega))
  have room_' : 10 * other < 10 ^ (width one + width other) := Nat.lt_of_lt_of_le (ten_room (lt_width other)) (Nat.pow_le_pow_right (by decide) (by omega))
  have pos_ : 0 < Nat.gcd one other := Nat.gcd_pos_of_pos_left _ pos
  have most := Nat.gcd_le_left other pos
  have less := Nat.mod_lt one pos_
  have quotient := Nat.div_le_self one (Nat.gcd one other)
  have is_ : one / Nat.gcd one other * other = Nat.lcm one other := by
    rw [Nat.lcm]; exact (Nat.div_mul_right_comm (Nat.gcd_dvd_left one other) other).symm ▸ rfl
  have most' : one / Nat.gcd one other * other ≤ one * other := Nat.mul_le_mul_right _ quotient
  have most'' : one / Nat.gcd one other * 10 ^ width other ≤ one * 10 ^ width other := Nat.mul_le_mul_right _ quotient
  have := product_room one other
  refine .numbers (form := formOf [(1, one), (2, other), (3, Nat.lcm one other)]) (verdict := formOf []) ?_ two_asked no_marks (one_answer rfl (is_ ▸ Nat.lt_of_le_of_lt most' small))
  change Does phases (width one + width other) 44 [] [1, 2] _ _
  refine .go (numbers' := [one, 0, other, 1, 0]) ?_ named (phase_of .lcm rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  refine common_does (next := lcmDivide) (by decide) (by decide) some_ (by omega) (by omega) (by omega) ?_
  refine .go (numbers' := [one, Nat.gcd one other, 0, Nat.gcd one other, 1, 0]) ?_ named (phase_of .lcm rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  refine divided_does (next := lcmMultiply) (by decide) (by decide) some_ (by omega) pos_ (by omega) (by omega) ?_
  refine .go (numbers' := [other, 0, one / Nat.gcd one other, 0, 0, 0]) ?_ named (phase_of .lcm rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  refine times_does (next := answer) (by decide) (by decide) some_ (by omega) (by omega) (by omega) (by omega) ?_
  rw [Nat.add_zero, is_]
  rw [is_] at most'
  exact answer_two some_ (by simp; omega) (by simp; omega)

/-! Comparing. -/

/-- The mark for how two numbers compare. -/
def codeOf : Ordering → Nat | .lt => isLess | .eq => isSame | .gt => isMore

theorem codeOf_same (one other : Ordering) (same : codeOf one = codeOf other) : one = other := by cases one <;> cases other <;> first | rfl | cases same

/-- Both numbers are in the frame. The learner looks at the last note and writes down how they compare. -/
theorem compare_does [Taught .comparing phases] {places first second : Nat} {more filled : List Nat} {rows : List (Nat × Nat)} {marks : List (Nat × Nat × Nat)} (some_ : 0 < places) (first_ : first < 10 ^ places) (second_ : second < 10 ^ places) (more_ : ∀ number ∈ more, number < 10 ^ places)
    (small : ∀ item ∈ rows, item.2 < 10 ^ places) (every : ∀ row ∈ rows.map (·.1), 0 < row ∧ row < 16 ∧ row ∈ filled) (free : formOf rows 13 = none)
    (every' : ∀ item ∈ marks, 0 < item.1 ∧ item.1 < 16 ∧ formOf rows item.1 = none ∧ item.2.1 < places ∧ item.1 ∈ filled) :
    Does phases places cmpLook (first :: second :: more) filled (formOf rows) (formOf ((13, 0, codeOf (compare first second)) :: marks)) := by
  have say : ∀ name value, (phasesOf .comparing).lookup name = some { says := [(13, 0, value)] } → Does phases places name [] filled (formOf rows) (formOf ((13, 0, value) :: marks)) := by
    intro name value is_
    refine .finish named (phase_of .comparing is_) some_ nofun small rfl rfl rfl nofun ?_ (by simpa using every) ?_
    · simp only [List.forall_mem_singleton]; exact ⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl⟩
    · refine List.forall_mem_cons.mpr ⟨⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, free, some_, .inr (.head _)⟩, fun item member => ?_⟩
      obtain ⟨low, high, none_, fits, there⟩ := every' item member
      exact ⟨low, high, none_, fits, .inl there⟩
  have held_ : ∀ number ∈ first :: second :: more, number < 10 ^ places := List.forall_mem_cons.mpr ⟨first_, List.forall_mem_cons.mpr ⟨second_, more_⟩⟩
  refine .go (numbers' := []) (name' := match compare first second with | .lt => 52 | .eq => 53 | .gt => 54) ?_ named (phase_of .comparing rfl) held_ .nothing nofun rfl (by decide) .nil ⟨_, _, rfl, rfl, rfl⟩ rfl rfl
  cases compare first second
  · exact say 52 isLess rfl
  · exact say 53 isSame rfl
  · exact say 54 isMore rfl

theorem compare_correct (one other : Nat) : compareCorrect (one, other) (compare one other) := by
  rcases Nat.lt_trichotomy one other with less | rfl | more
  · rw [compare_lt less]; exact less
  · rw [compare_eq rfl]; exact rfl
  · rw [compare_gt more]; exact more

def compareQuestion : Question (Nat × Nat) where
  name _ := 50
  inputs input := [input.1, input.2]
  places input := width (max input.1 input.2)
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := width_pos _
  fits input := by
    have := lt_width (max input.1 input.2)
    simp; omega
  same_ _ _ same _ := by simpa [Prod.ext_iff] using same

def compareNotation : Notation (Nat × Nat) Ordering Mark := compareQuestion.word 13 codeOf codeOf_same

theorem compare_right [Taught .comparing phases] (input : Nat × Nat) : ComesTo phases compareNotation input (compare input.1 input.2) := by
  obtain ⟨one, other⟩ := input
  have some_ := compareQuestion.some_ (one, other)
  have fits := compareQuestion.fits (one, other)
  simp only [compareQuestion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at some_ fits
  refine .word (form := formOf [(1, one), (2, other)]) (verdict := formOf [(13, 0, codeOf (compare one other))]) ?_ two_asked no_marks rfl
  change Does phases (width (max one other)) 50 [] [1, 2] _ _
  refine .go (numbers' := [one, other]) ?_ named (phase_of .comparing rfl) nofun .nothing nofun rfl (by decide) (.cons ⟨rfl, .head _, fits.1⟩ (.cons ⟨rfl, .tail _ (.head _), fits.2⟩ .nil)) rfl rfl rfl
  exact compare_does some_ fits.1 fits.2 nofun (by simpa using fits) (by simp) rfl nofun

/-! Primes. -/

def primeQuestion : Question PrimeInput where
  name _ := 60
  inputs input := [input.val]
  places input := width input.val + 1
  count := 1
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    have := ten_room (lt_width input.val)
    simp; omega
  same_ _ _ same _ := Subtype.ext (by simpa using same)

def primeNotation : Notation PrimeInput Bool Mark := primeQuestion.word 13 (fun result => if result then yes else no) (by decide)

theorem prime_loop [Taught .primes phases] [Taught .longDivision phases] {number places : Nat} (two : 2 ≤ number) (some_ : 0 < places) (fits : 10 * number < 10 ^ places) : ∀ {left divisor : Nat}, number - divisor = left → 2 ≤ divisor → divisor ≤ number →
    (∀ other, 2 ≤ other → other < divisor → ¬ other ∣ number) → ∃ result : Bool, isPrimeCorrect ⟨number, two⟩ result ∧
      Does phases places divUp [number, divisor, 0, divisor, 5, 0] [1] (formOf [(1, number)]) (formOf [(13, 0, if result then yes else no)]) := by
  have ten := ten_le some_
  have say : ∀ name value numbers, (∀ item ∈ numbers, item < 10 ^ places) → (phasesOf .primes).lookup name = some { says := [(13, 0, value)] } → Does phases places name numbers [1] (formOf [(1, number)]) (formOf [(13, 0, value)]) := by
    intro name value numbers held_ is_
    refine .finish named (phase_of .primes is_) some_ held_ (by simp; omega) rfl rfl rfl nofun ?_ (by simp) ?_
    · simp only [List.forall_mem_singleton]; exact ⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl⟩
    · simp only [List.forall_mem_singleton]; exact ⟨by decide, by decide, rfl, some_, .inr (.head _)⟩
  intro left
  induction left using Nat.strongRecOn with
  | ind left ih =>
  intro divisor is_ low high none_
  have pos : 0 < divisor := by omega
  have less := Nat.mod_lt number pos
  have quotient := Nat.div_le_self number divisor
  have split := Nat.div_add_mod number divisor
  /- From the end of the division on. -/
  suffices ∃ result : Bool, isPrimeCorrect ⟨number, two⟩ result ∧ Does phases places 62 [number / divisor, divisor, number % divisor] [1] (formOf [(1, number)]) (formOf [(13, 0, if result then yes else no)]) by
    obtain ⟨result, correct, does⟩ := this
    refine ⟨result, correct, divided_does (next := primeBack) (by decide) (by decide) some_ (by omega) pos fits (by omega) ?_⟩
    exact .go does named (phase_of .primes rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  by_cases small : number / divisor < divisor
  · refine ⟨true, ⟨fun _ other divides => ?_, fun _ => rfl⟩, ?_⟩
    · obtain ⟨times, same⟩ := divides
      simp only at same
      by_cases one : other = 1
      · exact .inl one
      by_cases once : times = 1
      · subst once; exact .inr (by simpa using same.symm)
      have some_other : other ≠ 0 := by rintro rfl; omega
      have some_times : times ≠ 0 := by rintro rfl; omega
      have large : divisor ≤ other := Nat.le_of_not_lt fun small => none_ other (by omega) small ⟨times, same⟩
      have large' : divisor ≤ times := Nat.le_of_not_lt fun small => none_ times (by omega) small ⟨other, by rw [same, Nat.mul_comm]⟩
      have := Nat.mul_le_mul large large'
      have := (Nat.div_lt_iff_lt_mul pos).mp small
      omega
    · refine .go (numbers' := [number % divisor, 0, divisor]) (name' := 65) ?_ named (phase_of .primes rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_lt small]⟩ rfl rfl
      exact say 65 yes _ (by room) rfl
  · have large := Nat.le_of_not_lt small
    have more : divisor * 2 ≤ divisor * (number / divisor) := Nat.mul_le_mul_left _ (by omega)
    have to63 : ∀ {marks}, Does phases places 63 [number % divisor, 0, divisor] [1] (formOf [(1, number)]) marks → Does phases places 62 [number / divisor, divisor, number % divisor] [1] (formOf [(1, number)]) marks := fun rest =>
      .go rest named (phase_of .primes rfl) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rcases Nat.lt_or_eq_of_le large with more | same; rw [compare_gt more]; rw [compare_eq same.symm]⟩ rfl rfl
    by_cases over : number % divisor = 0
    · refine ⟨false, ⟨nofun, fun only => ?_⟩, to63 ?_⟩
      · rcases only divisor (Nat.dvd_of_mod_eq_zero over) with same | same
        · omega
        · simp only at same; omega
      · refine .go (numbers' := [divisor]) (name' := 66) ?_ named (phase_of .primes rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [over]; rfl⟩ rfl rfl
        exact say 66 no _ (by room) rfl
    · obtain ⟨result, correct, does⟩ := ih (number - (divisor + 1)) (by omega) rfl (by omega) (by omega) fun other low' less' divides => by
        by_cases same : other = divisor
        · subst same; exact over (Nat.mod_eq_zero_of_dvd divides)
        · exact none_ other low' (by omega) divides
      refine ⟨result, correct, to63 ?_⟩
      refine .go (numbers' := [divisor]) (name' := 64) ?_ named (phase_of .primes rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_gt (Nat.pos_of_ne_zero over)]⟩ rfl rfl
      exact .go does named (phase_of .primes rfl) (by room) (.add nofun nofun (first := divisor) (second := 1) find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl

theorem prime_right [Taught .primes phases] [Taught .longDivision phases] (input : PrimeInput) : ∃ result, isPrimeCorrect input result ∧ ComesTo phases primeNotation input result := by
  obtain ⟨number, two⟩ := input
  have some_ : 0 < width number + 1 := Nat.succ_pos _
  have fits := ten_room (lt_width number)
  have ten := ten_le some_
  obtain ⟨result, correct, does⟩ := prime_loop (phases := phases) two some_ fits rfl (Nat.le_refl 2) two fun other low high => by omega
  refine ⟨result, correct, .word (form := formOf [(1, number)]) (verdict := formOf [(13, 0, if result then yes else no)]) ?_ one_asked no_marks rfl⟩
  change Does phases (width number + 1) 60 [] [1] _ _
  exact .go does named (phase_of .primes rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl

/-! Rounding. -/

def zerosOf : RoundPlace → Nat | .tens => 1 | .hundreds => 2 | .thousands => 3

/-- The note at the start says which place to round to. -/
def roundQuestion : Question RoundToPlaceInput where
  name input := 70 + zerosOf input.2
  inputs input := [input.1]
  places input := max (width input.1) 3 + 1
  count := 1
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_singleton]
    exact Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega))
  same_ one other same page := by
    refine Prod.ext (by simpa using same) ?_
    have := sheet_name page
    revert this; cases one.2 <;> cases other.2 <;> simp [zerosOf]

def roundNotation : Notation RoundToPlaceInput Nat Mark := roundQuestion.numbers 3 (answers := 1) (fun result => [result]) (fun _ => rfl) (fun _ _ same => by simpa using same)

def rounded (number zeros : Nat) : Nat := if digitOf number (zeros - 1) < 5 then number / 10 ^ zeros * 10 ^ zeros else number / 10 ^ zeros * 10 ^ zeros + 1 * 10 ^ zeros

theorem round_does [Taught .lookingOver phases] {number zeros places : Nat} (some_ : 0 < places) (fits : 10 * number < 10 ^ places) (room_ : zeros + 1 ≤ places) (pos : 0 < zeros)
    (known : ∀ entry ∈ roundTo zeros, entry ∈ phases) : Does phases places (70 + zeros) [] [1] (formOf [(1, number), (3, rounded number zeros)]) (formOf []) := by
  have power : 10 * 10 ^ zeros ≤ 10 ^ places := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) room_
  have down := Nat.div_mul_le_self number (10 ^ zeros)
  have small : rounded number zeros < 10 ^ places := by unfold rounded; split <;> omega
  have place : zeros - 1 < places := by omega
  refine .go (numbers' := [number]) ?_ named (known _ (.head _)) nofun .nothing nofun rfl (by decide) (.cons ⟨rfl, .head _, by omega⟩ .nil) rfl rfl rfl
  refine .go (numbers' := [number]) (name' := if digitOf number (zeros - 1) < 5 then 78 + zeros else 82 + zeros) ?_ named (known _ (.tail _ (.head _))) (by simp; omega) .nothing nofun rfl (by decide)
    (.cons ⟨rfl, (by decide : 0 < 7), by omega⟩ .nil) ⟨(by decide : 0 < 7), place, by simp only [List.map_map]; exact (by decide : ((List.range 10).map id).Nodup), number, rfl, List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt _ _), rfl⟩⟩ rfl rfl
  split
  · rename_i low
    have is_ : rounded number zeros = number / 10 ^ zeros * 10 ^ zeros := ite_eq_left low
    refine .finish named (known _ (.tail _ (.tail _ (.head _)))) some_ (by simp; omega) (by simp; omega) rfl rfl rfl ?_ nofun (by rows) nofun
    simp only [List.forall_mem_singleton]
    exact ⟨by decide, by decide, by decide, _, rfl, by rw [is_]; rfl, (by decide : 0 < 7), small⟩
  · rename_i high
    have is_ : rounded number zeros = number / 10 ^ zeros * 10 ^ zeros + 1 * 10 ^ zeros := ite_eq_right high
    refine .go (numbers' := [rounded number zeros]) (answer_one some_ (by omega) small) named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp; omega)
      (.add nofun nofun (first := number / 10 ^ zeros * 10 ^ zeros) (second := 1 * 10 ^ zeros) ⟨rfl, (by decide : 0 < 7), by omega⟩ ⟨rfl, trivial, by omega⟩) (by rintro _ ⟨⟩; omega) rfl (by decide)
      (.cons ⟨by rw [is_]; rfl, trivial, small⟩ .nil) rfl rfl rfl

omit [Distinct phases] in
theorem known_round [taught : Taught .rounding phases] : ∀ zeros ∈ [1, 2, 3], ∀ entry ∈ roundTo zeros, entry ∈ phases := by
  intro zeros listed entry member
  have : entry ∈ roundTask := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    simp only [roundTask, List.mem_append]
    rcases listed with rfl | rfl | rfl
    · exact .inl (.inl member)
    · exact .inl (.inr member)
    · exact .inr member
  exact taught.all _ this

theorem round_right [Taught .rounding phases] [Taught .lookingOver phases] (input : RoundToPlaceInput) : ∃ result, roundToPlaceCorrect input result ∧ ComesTo phases roundNotation input result := by
  obtain ⟨number, place⟩ := input
  have some_ : 0 < max (width number) 3 + 1 := Nat.succ_pos _
  have fits : 10 * number < 10 ^ (max (width number) 3 + 1) := ten_room (Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨rounded number (zerosOf place), ?_, .numbers (form := formOf [(1, number), (3, rounded number (zerosOf place))]) (verdict := formOf []) ?_ one_asked no_marks (one_answer rfl ?_)⟩
  · have same : ∀ {down up : Prop} [Decidable down] [Decidable up] {kept unit : Nat}, (down ↔ ¬ up) →
        (if down then kept * unit else kept * unit + 1 * unit) = (kept + if up then 1 else 0) * unit := by
      intro down up _ _ kept unit either
      by_cases down_ : down
      · rw [ite_eq_left down_, ite_eq_right (either.mp down_)]; rfl
      · rw [ite_eq_right down_, ite_eq_left (Classical.not_not.mp fun off => down_ (either.mpr off)), Nat.add_mul]
    cases place
    · exact same (show number / 1 % 10 < 5 ↔ ¬ 10 ≤ 2 * (number % 10) by omega)
    · exact same (show number / 10 % 10 < 5 ↔ ¬ 100 ≤ 2 * (number % 100) by omega)
    · exact same (show number / 100 % 10 < 5 ↔ ¬ 1000 ≤ 2 * (number % 1000) by omega)
  · have both : zerosOf place ∈ [1, 2, 3] := by cases place <;> decide
    have : 0 < zerosOf place ∧ zerosOf place ≤ 3 := by cases place <;> decide
    exact round_does (places := max (width number) 3 + 1) some_ fits (show zerosOf place + 1 ≤ max (width number) 3 + 1 by omega) this.1 (known_round _ both)
  · change rounded number (zerosOf place) < 10 ^ (max (width number) 3 + 1)
    have power : 10 * 10 ^ zerosOf place ≤ 10 ^ (max (width number) 3 + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by cases place <;> simp [zerosOf] <;> omega)
    have pos := Nat.pow_pos (n := zerosOf place) (show 0 < 10 by decide)
    have down := Nat.div_mul_le_self number (10 ^ zerosOf place)
    unfold rounded; split <;> omega

/-! What a digit is worth. -/

def placeOf : Grade4.Place → Nat | .ones => 0 | .tens => 1 | .hundreds => 2 | .thousands => 3 | .tenThousands => 4 | .hundredThousands => 5

theorem place_value (place : Grade4.Place) : place.value = 10 ^ placeOf place := by cases place <;> rfl

/-- The note at the start says which place is asked for. -/
def worthQuestion : Question PlaceValueInput where
  name input := 88 + placeOf input.2
  inputs input := [input.1]
  places input := width input.1
  count := 1
  length_ _ := rfl
  few := by decide
  some_ _ := width_pos _
  fits input := by simpa using lt_width _
  same_ one other same page := by
    refine Prod.ext (by simpa using same) ?_
    have := sheet_name page
    revert this; cases one.2 <;> cases other.2 <;> simp [placeOf]

def worthNotation : Notation PlaceValueInput Nat Mark := worthQuestion.numbers 3 (answers := 1) (fun result => [result]) (fun _ => rfl) (fun _ _ same => by simpa using same)

theorem worth_right [taught : Taught .placeValue phases] (input : PlaceValueInput) : ComesTo phases worthNotation input (digitOf input.1 (placeOf input.2) * 10 ^ placeOf input.2) := by
  obtain ⟨number, place⟩ := input
  have some_ := width_pos number
  have fits := lt_width number
  have small : digitOf number (placeOf place) * 10 ^ placeOf place < 10 ^ width number := by
    refine Nat.lt_of_le_of_lt ?_ fits
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)
  have known : ∀ entry ∈ worthTask, entry ∈ phases := taught.all
  have less : placeOf place < 6 := by cases place <;> decide
  refine .numbers (form := formOf [(1, number), (3, digitOf number (placeOf place) * 10 ^ placeOf place)]) (verdict := formOf []) ?_ one_asked no_marks (one_answer rfl small)
  change Does phases (width number) (88 + placeOf place) [] [1] _ _
  refine .go (numbers' := [number]) ?_ named (known _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr less, .head _⟩)) nofun .nothing nofun rfl (by decide) (.cons ⟨rfl, .head _, fits⟩ .nil) rfl rfl rfl
  refine .finish named (known _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr less, .tail _ (.head _)⟩)) some_ (by simpa using fits) (by simpa using ⟨fits, small⟩) rfl rfl rfl ?_ nofun (by rows) nofun
  simp only [List.forall_mem_singleton]
  exact ⟨by decide, by decide, by decide, _, rfl, rfl, (by decide : 0 < 7), small⟩

theorem worth_correct (input : PlaceValueInput) : placeValueCorrect input (digitOf input.1 (placeOf input.2) * 10 ^ placeOf input.2) := by
  obtain ⟨number, place⟩ := input
  simp only [placeValueCorrect, place_value, digitOf]

end Ink.Ledger
