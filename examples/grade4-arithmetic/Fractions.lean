import WholeNumbers

/-! Tasks with fractions. A fraction stands in two rows, with the top above the bottom.

Two fractions with different bottoms are first given the same bottom. An answer that has to be in lowest terms is found by dividing the top and the bottom by their greatest common divisor. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

variable {phases : List (Nat × Phase)} [Distinct phases]

open Decimal Columns Columns.Mark Grade4

/-! Lowest terms. -/

/-- A fraction in lowest terms. The bottom isn't 0. -/
def reduced (top bottom : Nat) (pos : 0 < bottom) : FractionForm :=
  ⟨top / Nat.gcd top bottom, bottom / Nat.gcd top bottom, Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ pos)⟩

/-- It is equal to every fraction that the one before was equal to. -/
theorem reduced_right {top bottom : Nat} (pos : 0 < bottom) {top' bottom' : Nat} (same : top * bottom' = top' * bottom) : (reduced top bottom pos).ReducedValue top' bottom' := by
  have pos_ : 0 < Nat.gcd top bottom := Nat.gcd_pos_of_pos_right _ pos
  have one : top / Nat.gcd top bottom * Nat.gcd top bottom = top := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have other : bottom / Nat.gcd top bottom * Nat.gcd top bottom = bottom := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨?_, ?_⟩
  · have both := Nat.gcd_mul_right (top / Nat.gcd top bottom) (Nat.gcd top bottom) (bottom / Nat.gcd top bottom)
    rw [one, other] at both
    exact Nat.eq_of_mul_eq_mul_right pos_ (by rw [Nat.one_mul]; exact both.symm)
  · refine Nat.eq_of_mul_eq_mul_right pos_ ?_
    change top / Nat.gcd top bottom * bottom' * Nat.gcd top bottom = top' * (bottom / Nat.gcd top bottom) * Nat.gcd top bottom
    rw [Nat.mul_right_comm, one, Nat.mul_assoc, other]; exact same

section Steps

variable {places : Nat} {rows : List (Nat × Nat)} {marks : List (Nat × Nat × Nat)} {filled : List Nat}

/-- The fraction in rows 8 and 9 goes into rows 10 and 11 in lowest terms, and that ends the task. -/
theorem lowest_does [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] {top bottom : Nat} (some_ : 0 < places) (pos : 0 < bottom) (fits : 10 * top < 10 ^ places) (fits' : 10 * bottom < 10 ^ places) (small : ∀ item ∈ rows, item.2 < 10 ^ places)
    (top_ : formOf rows 8 = some top) (bottom_ : formOf rows 9 = some bottom) (first : formOf rows 10 = some (top / Nat.gcd top bottom)) (second : formOf rows 11 = some (bottom / Nat.gcd top bottom))
    (at_ : 8 ∈ filled) (at_' : 9 ∈ filled) (new : 10 ∉ filled) (new' : 11 ∉ filled) (every : ∀ row ∈ rows.map (·.1), 0 < row ∧ row < 16 ∧ (row ∈ filled ∨ row = 10 ∨ row = 11))
    (every' : ∀ item ∈ marks, 0 < item.1 ∧ item.1 < 16 ∧ formOf rows item.1 = none ∧ item.2.1 < places ∧ item.1 ∈ filled) :
    Does phases places lowest [] filled (formOf rows) (formOf marks) := by
  have ten := ten_le some_
  have pos_ : 0 < Nat.gcd top bottom := Nat.gcd_pos_of_pos_right _ pos
  have most := Nat.gcd_le_right top pos
  have less := Nat.mod_lt top pos_
  have less' := Nat.mod_lt bottom pos_
  have quotient := Nat.div_le_self top (Nat.gcd top bottom)
  have quotient' := Nat.div_le_self bottom (Nat.gcd top bottom)
  refine .go (numbers' := [top, 0, bottom, 2, 0]) ?_ named (phase_of .lowestTerms rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  refine common_does (next := lowestTop) (by decide) (by decide) some_ (by omega) (by omega) (by omega) ?_
  refine .go (numbers' := [top, Nat.gcd top bottom, 0, Nat.gcd top bottom, 2, Nat.gcd top bottom]) ?_ named (phase_of .lowestTerms rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  refine divided_does (next := lowestBottom) (by decide) (by decide) some_ (by omega) pos_ (by omega) (by omega) ?_
  refine .on (numbers' := [bottom, Nat.gcd top bottom, 0, Nat.gcd top bottom, 3, 0]) ?_ named (phase_of .lowestTerms rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl ?_ rfl
  · refine divided_does (next := lowestDone) (by decide) (by decide) some_ (by omega) pos_ (by omega) (by omega) ?_
    refine .finish named (phase_of .lowestTerms rfl) some_ (by room) small rfl rfl rfl ?_ nofun (fun row member => ?_) fun item member => ?_
    · simp only [List.forall_mem_singleton]
      exact ⟨by decide, by decide, by simp [new'], _, second, rfl, (by decide : 4 < 7), by omega⟩
    · obtain ⟨low, high, there⟩ := every row member
      refine ⟨low, high, ?_⟩
      simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
      rcases there with there | there | there
      · exact .inl (.inl there)
      · exact .inl (.inr there)
      · exact .inr there
    · obtain ⟨low, high, none_, fits, there⟩ := every' item member
      exact ⟨low, high, none_, fits, .inl (List.mem_append_left _ there)⟩
  · simp only [List.forall_mem_singleton]
    exact ⟨by decide, by decide, new, _, first, rfl, (by decide : 4 < 7), by omega⟩

/-- The two tops and the bottom of these fractions, when they are given the same bottom. -/
def commonOf (a b c d : Nat) : Nat × Nat × Nat := if b = d then (a, c, b) else (a * d, c * b, b * d)

/-- The fractions in rows 1 to 4 get the same bottom, and then the work goes on with one of the tasks that need this. -/
theorem bottoms_do [Taught .commonBottoms phases] [Taught .longMultiplication phases] {a b c d goal next : Nat} (few : goal < 10) (goes : (goal, next) ∈ commonSteps.afterCommon) (some_ : 0 < places) (one : 10 ^ (width a + width b + width c + width d) < 10 ^ places)
    {verdict : Nat → Option (Nat × Nat)} (a_ : formOf rows 1 = some a) (b_ : formOf rows 2 = some b) (c_ : formOf rows 3 = some c) (d_ : formOf rows 4 = some d)
    (first : formOf rows 5 = some (commonOf a b c d).1) (second : formOf rows 6 = some (commonOf a b c d).2.1) (bottom : formOf rows 7 = some (commonOf a b c d).2.2)
    (rest : Does phases places next [] [1, 2, 3, 4, 5, 6, 7] (formOf rows) verdict) : Does phases places 110 [b, d, goal] [1, 2, 3, 4] (formOf rows) verdict := by
  have ten := ten_le some_
  have power : ∀ {digits number : Nat}, digits ≤ width a + width b + width c + width d → number < 10 ^ digits → number < 10 ^ places := fun {_ _} less small =>
    Nat.lt_trans (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) less)) one
  have a_small := power (by omega) (lt_width a)
  have b_small := power (by omega) (lt_width b)
  have c_small := power (by omega) (lt_width c)
  have d_small := power (by omega) (lt_width d)
  have few_ : goal < 10 ^ places := by omega
  by_cases same : b = d
  · rw [commonOf, ite_eq_left same] at first second bottom
    refine .go (numbers' := [goal]) (name' := 111) ?_ named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_eq same]⟩ rfl rfl
    refine .step (numbers' := []) (sources := []) rest named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) .nil ⟨by decide, some_, by decide, _, rfl, by rw [Run.digit_first few]; exact goes⟩ ?_ rfl .stay
    intro row source member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, _, first, a_, (by simp : 1 ∈ [1, 2, 3, 4]), a_small⟩
    · exact ⟨by decide, by decide, by decide, _, second, c_, (by simp : 3 ∈ [1, 2, 3, 4]), c_small⟩
    · exact ⟨by decide, by decide, by decide, _, bottom, b_, (by simp : 2 ∈ [1, 2, 3, 4]), b_small⟩
  · rw [commonOf, ite_eq_right same] at first second bottom
    simp only at first second bottom
    have room₁ := power (by omega) (product_room a d)
    have room₂ := power (by omega) (product_room c b)
    have room₃ := power (by omega) (product_room b d)
    have small₁ := power (by omega) (product_small a d)
    have small₂ := power (by omega) (product_small c b)
    have small₃ := power (by omega) (product_small b d)
    refine .go (numbers' := [goal]) (name' := 112) ?_ named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) (by found)
      ⟨_, _, rfl, rfl, by rcases Nat.lt_or_gt_of_ne same with less | more; rw [compare_lt less]; rw [compare_gt more]⟩ rfl rfl
    refine .go (numbers' := [d, 0, a, 0, 2, goal]) ?_ named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
    refine times_does (next := commonSecond) (by decide) (by decide) some_ few_ d_small room₁ small₁ ?_
    refine .on (numbers' := [b, 0, c, 0, 3, goal]) ?_ named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl ?_ rfl
    rotate_left
    · simp only [List.forall_mem_singleton]
      exact ⟨by decide, by decide, by decide, _, first, rfl, (by decide : 0 < 7), small₁⟩
    refine times_does (next := commonBottom) (by decide) (by decide) some_ few_ b_small room₂ small₂ ?_
    refine .on (numbers' := [d, 0, b, 0, 4, goal]) ?_ named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) (by found) rfl ?_ rfl
    rotate_left
    · simp only [List.forall_mem_singleton]
      exact ⟨by decide, by decide, by decide, _, second, rfl, (by decide : 0 < 7), small₂⟩
    refine times_does (next := commonDone) (by decide) (by decide) some_ few_ d_small room₃ small₃ ?_
    refine .step (numbers' := []) (sources := []) rest named (phase_of .commonBottoms rfl) (by room) .nothing nofun rfl (by decide) .nil ⟨by decide, some_, by decide, _, rfl, by rw [Run.digit_first few]; exact goes⟩ ?_ rfl .stay
    intro row source member
    cases List.mem_singleton.mp member
    exact ⟨by decide, by decide, by decide, _, bottom, rfl, (by decide : 0 < 7), small₃⟩

end Steps

theorem common_pos {a b c d : Nat} (pos : 0 < b) (pos' : 0 < d) : 0 < (commonOf a b c d).2.2 := by
  unfold commonOf; split
  · exact pos
  · exact Nat.mul_pos pos pos'

/-- The new fractions are equal to the old ones. -/
theorem common_same (a b c d : Nat) : (commonOf a b c d).1 * b = a * (commonOf a b c d).2.2 ∧ (commonOf a b c d).2.1 * d = c * (commonOf a b c d).2.2 := by
  unfold commonOf; split
  · rename_i same; subst same; exact ⟨rfl, rfl⟩
  · exact ⟨by simp only; ac_rfl, by simp only; ac_rfl⟩

theorem common_cross (a b c d : Nat) : (commonOf a b c d).1 * (b * d) = a * d * (commonOf a b c d).2.2 ∧ (commonOf a b c d).2.1 * (b * d) = c * b * (commonOf a b c d).2.2 := by
  obtain ⟨first, second⟩ := common_same a b c d
  constructor
  · rw [← Nat.mul_assoc, first]; ac_rfl
  · rw [Nat.mul_comm b d, ← Nat.mul_assoc, second]; ac_rfl

/-- There is room for the products, and for ten times the sum of two of them. -/
theorem common_small (a b c d : Nat) : 10 * ((commonOf a b c d).1 + (commonOf a b c d).2.1) < 10 ^ (width a + width b + width c + width d + 2) ∧
    (commonOf a b c d).1 < 10 ^ (width a + width b + width c + width d) ∧ (commonOf a b c d).2.1 < 10 ^ (width a + width b + width c + width d) ∧ (commonOf a b c d).2.2 < 10 ^ (width a + width b + width c + width d) := by
  have power : ∀ {digits number : Nat}, digits ≤ width a + width b + width c + width d → number < 10 ^ digits → number < 10 ^ (width a + width b + width c + width d) := fun {_ _} less small =>
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) less)
  have all : (commonOf a b c d).1 < 10 ^ (width a + width b + width c + width d) ∧ (commonOf a b c d).2.1 < 10 ^ (width a + width b + width c + width d) ∧
      (commonOf a b c d).2.2 < 10 ^ (width a + width b + width c + width d) := by
    unfold commonOf; split
    · exact ⟨power (by omega) (lt_width a), power (by omega) (lt_width c), power (by omega) (lt_width b)⟩
    · exact ⟨power (by omega) (product_small a d), power (by omega) (product_small c b), power (by omega) (product_small b d)⟩
  refine ⟨?_, all⟩
  rw [Nat.pow_add _ _ 2]; omega

/-! Two fractions. -/

theorem fraction_same : ∀ {one other : FractionForm}, one.num = other.num → one.den = other.den → one = other
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

/-- The tops go in rows 1 and 3, and the bottoms in rows 2 and 4. -/
def pairQuestion {Input : Type} (name : Nat) (pair : Input → FractionForm × FractionForm) (apart : ∀ one other, pair one = pair other → one = other) : Question Input where
  name _ := name
  inputs input := [(pair input).1.num, (pair input).1.den, (pair input).2.num, (pair input).2.den]
  places input := width (pair input).1.num + width (pair input).1.den + width (pair input).2.num + width (pair input).2.den + 2
  count := 4
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega))
  same_ one other same _ := by
    simp only [List.cons.injEq, and_true] at same
    exact apart _ _ (Prod.ext (fraction_same same.1 same.2.1) (fraction_same same.2.2.1 same.2.2.2))

theorem four_asked {one two three four : Nat} {rest : List (Nat × Nat)} : ∀ row number, atTop [one, two, three, four] row = some number → formOf ((1, one) :: (2, two) :: (3, three) :: (4, four) :: rest) row = some number
  | 0, _, is_ | _ + 5, _, is_ => by cases is_
  | 1, _, is_ | 2, _, is_ | 3, _, is_ | 4, _, is_ => by cases is_; rfl

/-- The top and the bottom of the answer go in rows 10 and 11. -/
def fractionAnswer {Input : Type} (question : Question Input) : Notation Input FractionForm Mark :=
  question.numbers 10 (answers := 2) (fun result => [result.num, result.den]) (fun _ => rfl) (fun _ _ same => by
    simp only [List.cons.injEq, and_true] at same; exact fraction_same same.1 same.2)

omit [Distinct phases] in
/-- The top and the bottom in the finished form are the answer. -/
theorem ComesTo.fraction {Input : Type} {question : Question Input} {input : Input} {result : FractionForm} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)}
    (does : Does phases (question.places input) (question.name input) [] (question.filled input) form verdict ⟨[], question.text input, []⟩) (asked : ∀ row number, atTop (question.inputs input) row = some number → form row = some number)
    (asked' : ∀ row mark, formOf (question.marks input) row = some mark → verdict row = some mark) (top : form 10 = some result.num) (bottom : form 11 = some result.den)
    (small : result.num < 10 ^ question.places input) (small' : result.den < 10 ^ question.places input) : ComesTo phases (fractionAnswer question) input result :=
  .numbers does asked asked' fun index number is_ => by
    match index with
    | 0 => cases is_; exact ⟨top, small⟩
    | 1 => cases is_; exact ⟨bottom, small'⟩
    | _ + 2 => cases is_

theorem compare_scaled (one other : Nat) {times : Nat} (pos : 0 < times) : compare (one * times) (other * times) = compare one other := by
  rcases Nat.lt_trichotomy one other with less | rfl | more
  · rw [compare_lt less, compare_lt (Nat.mul_lt_mul_of_pos_right less pos)]
  · rw [compare_eq rfl, compare_eq rfl]
  · rw [compare_gt more, compare_gt (Nat.mul_lt_mul_of_pos_right more pos)]

/-! Comparing. -/

def compareFractionNotation : Notation (FractionForm × FractionForm) Ordering Mark := (pairQuestion 100 id fun _ _ same => same).word 13 codeOf codeOf_same

theorem compareFraction_right [Taught .comparingFractions phases] [Taught .commonBottoms phases] [Taught .longMultiplication phases] [Taught .comparing phases] (input : FractionForm × FractionForm) : ComesTo phases compareFractionNotation input (compare (input.1.num * input.2.den) (input.2.num * input.1.den)) := by
  obtain ⟨⟨a, b, b_pos⟩, c, d, d_pos⟩ := input
  have some_ : 0 < width a + width b + width c + width d + 2 := Nat.succ_pos _
  have fits := (pairQuestion 100 id fun _ _ same => same).fits (⟨a, b, b_pos⟩, ⟨c, d, d_pos⟩)
  simp only [pairQuestion, id, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at fits
  have small := common_small a b c d
  have less : 10 ^ (width a + width b + width c + width d) < 10 ^ (width a + width b + width c + width d + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have ten := ten_le some_
  have cross := common_cross a b c d
  have same : compare (commonOf a b c d).1 (commonOf a b c d).2.1 = compare (a * d) (c * b) := by
    rw [← compare_scaled _ _ (Nat.mul_pos b_pos d_pos), cross.1, cross.2, compare_scaled _ _ (common_pos b_pos d_pos)]
  change ComesTo phases compareFractionNotation _ (compare (a * d) (c * b))
  rw [← same]
  refine .word (form := formOf [(1, a), (2, b), (3, c), (4, d), (5, (commonOf a b c d).1), (6, (commonOf a b c d).2.1), (7, (commonOf a b c d).2.2)])
    (verdict := formOf [(13, 0, codeOf (compare (commonOf a b c d).1 (commonOf a b c d).2.1))]) ?_ four_asked no_marks rfl
  change Does phases (width a + width b + width c + width d + 2) 100 [] [1, 2, 3, 4] _ _
  refine .go (numbers' := [b, d, 0]) ?_ named (phase_of .comparingFractions rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  refine bottoms_do (next := 120) (by decide) (by decide) some_ less rfl rfl rfl rfl rfl rfl rfl ?_
  refine .go (numbers' := [(commonOf a b c d).1, (commonOf a b c d).2.1]) ?_ named (phase_of .comparingFractions rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  exact compare_does some_ (by omega) (by omega) nofun (by simp; omega) (by simp) rfl nofun

/-! Adding and subtracting. -/

/-- Everything at the top when two fractions are added or subtracted. -/
abbrev combined (a b c d total : Nat) : List (Nat × Nat) := [(1, a), (2, b), (3, c), (4, d), (5, (commonOf a b c d).1), (6, (commonOf a b c d).2.1), (7, (commonOf a b c d).2.2), (8, total), (9, (commonOf a b c d).2.2),
  (10, total / Nat.gcd total (commonOf a b c d).2.2), (11, (commonOf a b c d).2.2 / Nat.gcd total (commonOf a b c d).2.2)]

/-- The new top goes over the bottom that both fractions have now, and the result is put in lowest terms. -/
theorem combine_does {skill : Skill} [Taught skill phases] [Taught .commonBottoms phases] [Taught .longMultiplication phases] [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] {places a b c d total : Nat} (some_ : 0 < places) (one : 10 ^ (width a + width b + width c + width d) < 10 ^ places) (pos : 0 < b) (pos' : 0 < d) {name goal next : Nat} {kind : Kind}
    (few : goal < 10) (goes : (goal, next) ∈ commonSteps.afterCommon) (known : (phasesOf skill).lookup name = some { next := keep [.form 2, .form 4, .fixed goal], goes := .on 110 })
    (known' : (phasesOf skill).lookup next = some { op := some (kind, .form 5, .form 6), writes := [(8, .result), (9, .form 7)], goes := .on lowest })
    (fits : 10 * total < 10 ^ places) (fits' : 10 * (commonOf a b c d).2.2 < 10 ^ places) (small : ∀ number ∈ [a, b, c, d, (commonOf a b c d).1, (commonOf a b c d).2.1], number < 10 ^ places)
    (works : ∀ finds : Source → Nat → Prop, finds (.form 5) (commonOf a b c d).1 → finds (.form 6) (commonOf a b c d).2.1 → Works finds (some (kind, .form 5, .form 6)) (some total)) :
    Does phases places name [] [1, 2, 3, 4] (formOf (combined a b c d total)) (formOf []) := by
  have ten := ten_le some_
  have quotient := Nat.div_le_self total (Nat.gcd total (commonOf a b c d).2.2)
  have quotient' := Nat.div_le_self (commonOf a b c d).2.2 (Nat.gcd total (commonOf a b c d).2.2)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at small
  refine .go (numbers' := [b, d, goal]) ?_ named (phase_of skill known) nofun .nothing nofun rfl (Nat.le_of_ble_eq_true rfl) (by found) rfl rfl rfl
  refine bottoms_do few goes some_ one rfl rfl rfl rfl rfl rfl rfl ?_
  refine .on (numbers' := []) (sources := []) ?_ named (phase_of skill known') nofun (works _ find find) (by rintro _ ⟨⟩; omega) rfl (Nat.zero_le _) .nil rfl ?_ rfl
  · change Does phases places lowest [] [1, 2, 3, 4, 5, 6, 7, 8, 9] _ _
    exact lowest_does some_ (common_pos pos pos') fits fits' (by simp; omega) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by simp) nofun
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, trivial, by omega⟩, by decide, by decide, by decide, _, rfl, rfl, (by simp : 7 ∈ [1, 2, 3, 4, 5, 6, 7]), by omega⟩

def addFractionNotation : Notation (FractionForm × FractionForm) FractionForm Mark := fractionAnswer (pairQuestion 101 id fun _ _ same => same)

theorem addFraction_right [Taught .addingFractions phases] [Taught .commonBottoms phases] [Taught .longMultiplication phases] [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] (input : FractionForm × FractionForm) : ∃ result, addFractionCorrect input result ∧ ComesTo phases addFractionNotation input result := by
  obtain ⟨⟨a, b, b_pos⟩, c, d, d_pos⟩ := input
  have some_ : 0 < width a + width b + width c + width d + 2 := Nat.succ_pos _
  have fits := (pairQuestion 101 id fun _ _ same => same).fits (⟨a, b, b_pos⟩, ⟨c, d, d_pos⟩)
  simp only [pairQuestion, id, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at fits
  have small := common_small a b c d
  have less : 10 ^ (width a + width b + width c + width d) < 10 ^ (width a + width b + width c + width d + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have ten' : 10 * 10 ^ (width a + width b + width c + width d) ≤ 10 ^ (width a + width b + width c + width d + 2) := by rw [Nat.pow_add _ _ 2]; omega
  have cross := common_cross a b c d
  have quotient := Nat.div_le_self ((commonOf a b c d).1 + (commonOf a b c d).2.1) (Nat.gcd ((commonOf a b c d).1 + (commonOf a b c d).2.1) (commonOf a b c d).2.2)
  have quotient' := Nat.div_le_self (commonOf a b c d).2.2 (Nat.gcd ((commonOf a b c d).1 + (commonOf a b c d).2.1) (commonOf a b c d).2.2)
  refine ⟨reduced ((commonOf a b c d).1 + (commonOf a b c d).2.1) (commonOf a b c d).2.2 (common_pos b_pos d_pos), reduced_right _ ?_, .fraction (form := formOf (combined a b c d ((commonOf a b c d).1 + (commonOf a b c d).2.1))) (verdict := formOf []) ?_ four_asked no_marks rfl rfl ?_ ?_⟩
  · simp only [Nat.add_mul, cross.1, cross.2]
  · exact combine_does (skill := .addingFractions) some_ less b_pos d_pos (goal := 1) (next := 121) (kind := .adds) (by decide) (by decide) rfl rfl small.1 (by omega) (by simp; omega) fun _ one other => .add nofun nofun one other
  · exact Nat.lt_of_le_of_lt quotient (show _ < 10 ^ (width a + width b + width c + width d + 2) by omega)
  · exact Nat.lt_of_le_of_lt quotient' (show _ < 10 ^ (width a + width b + width c + width d + 2) by omega)

def subtractFractionNotation : Notation SubtractFractionInput FractionForm Mark := fractionAnswer (pairQuestion 102 Subtype.val fun _ _ => Subtype.ext)

theorem subtractFraction_right [Taught .subtractingFractions phases] [Taught .commonBottoms phases] [Taught .longMultiplication phases] [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] (input : SubtractFractionInput) : ∃ result, subtractFractionCorrect input result ∧ ComesTo phases subtractFractionNotation input result := by
  obtain ⟨⟨⟨a, b, b_pos⟩, c, d, d_pos⟩, order⟩ := input
  have some_ : 0 < width a + width b + width c + width d + 2 := Nat.succ_pos _
  have fits := (pairQuestion 102 id fun _ _ same => same).fits (⟨a, b, b_pos⟩, ⟨c, d, d_pos⟩)
  simp only [pairQuestion, id, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at fits
  have small := common_small a b c d
  have less : 10 ^ (width a + width b + width c + width d) < 10 ^ (width a + width b + width c + width d + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have ten' : 10 * 10 ^ (width a + width b + width c + width d) ≤ 10 ^ (width a + width b + width c + width d + 2) := by rw [Nat.pow_add _ _ 2]; omega
  have cross := common_cross a b c d
  have order_ : (commonOf a b c d).2.1 ≤ (commonOf a b c d).1 := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos b_pos d_pos)
    rw [cross.1, cross.2]; exact Nat.mul_le_mul_right _ order
  have quotient := Nat.div_le_self ((commonOf a b c d).1 - (commonOf a b c d).2.1) (Nat.gcd ((commonOf a b c d).1 - (commonOf a b c d).2.1) (commonOf a b c d).2.2)
  have quotient' := Nat.div_le_self (commonOf a b c d).2.2 (Nat.gcd ((commonOf a b c d).1 - (commonOf a b c d).2.1) (commonOf a b c d).2.2)
  refine ⟨reduced ((commonOf a b c d).1 - (commonOf a b c d).2.1) (commonOf a b c d).2.2 (common_pos b_pos d_pos), reduced_right _ ?_, .fraction (form := formOf (combined a b c d ((commonOf a b c d).1 - (commonOf a b c d).2.1))) (verdict := formOf []) ?_ four_asked no_marks rfl rfl ?_ ?_⟩
  · simp only [Nat.sub_mul, cross.1, cross.2]
  · exact combine_does (skill := .subtractingFractions) some_ less b_pos d_pos (goal := 2) (next := 122) (kind := .takes) (by decide) (by decide) rfl rfl (by omega) (by omega) (by simp; omega) fun _ one other => .take nofun nofun one other order_
  · exact Nat.lt_of_le_of_lt quotient (show _ < 10 ^ (width a + width b + width c + width d + 2) by omega)
  · exact Nat.lt_of_le_of_lt quotient' (show _ < 10 ^ (width a + width b + width c + width d + 2) by omega)

/-! One fraction. -/

theorem scaled_room {number digits places : Nat} (less : digits < places) (small : number < 10 ^ digits) : 10 * number < 10 ^ places :=
  Nat.lt_of_lt_of_le (ten_room small) (Nat.pow_le_pow_right (by decide) less)

def reduceQuestion : Question FractionForm where
  name _ := 142
  inputs input := [input.num, input.den]
  places input := width input.num + width input.den + 1
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega)), Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  same_ _ _ same _ := by simp only [List.cons.injEq, and_true] at same; exact fraction_same same.1 same.2

def reduceNotation : Notation FractionForm FractionForm Mark := fractionAnswer reduceQuestion

theorem reduce_right [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] (input : FractionForm) : ComesTo phases reduceNotation input (reduced input.num input.den input.den_pos) := by
  obtain ⟨a, b, pos⟩ := input
  have some_ : 0 < width a + width b + 1 := Nat.succ_pos _
  have one : 10 * a < 10 ^ (width a + width b + 1) := scaled_room (by omega) (lt_width a)
  have other : 10 * b < 10 ^ (width a + width b + 1) := scaled_room (by omega) (lt_width b)
  have quotient := Nat.div_le_self a (Nat.gcd a b)
  have quotient' := Nat.div_le_self b (Nat.gcd a b)
  refine .fraction (form := formOf [(1, a), (2, b), (8, a), (9, b), (10, a / Nat.gcd a b), (11, b / Nat.gcd a b)]) (verdict := formOf []) ?_ two_asked no_marks rfl rfl ?_ ?_
  · change Does phases (width a + width b + 1) 142 [] [1, 2] _ _
    refine .on (numbers' := []) (sources := []) ?_ named (phase_of .lowestTerms rfl) nofun .nothing nofun rfl (by decide) .nil rfl ?_ rfl
    · change Does phases _ lowest [] [1, 2, 8, 9] _ _
      exact lowest_does some_ pos one other (by simp; omega) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by simp) nofun
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, (by simp : 1 ∈ [1, 2]), by omega⟩, by decide, by decide, by decide, _, rfl, rfl, (by simp : 2 ∈ [1, 2]), by omega⟩
  · exact Nat.lt_of_le_of_lt quotient (show _ < 10 ^ (width a + width b + 1) by omega)
  · exact Nat.lt_of_le_of_lt quotient' (show _ < 10 ^ (width a + width b + 1) by omega)

theorem reduce_correct (input : FractionForm) : reduceFractionCorrect input (reduced input.num input.den input.den_pos) := reduced_right _ rfl

/-- The whole number goes in row 3. -/
def scaleQuestion : Question (FractionForm × Nat) where
  name _ := 140
  inputs input := [input.1.num, input.1.den, input.2]
  places input := width input.1.num + width input.1.den + width input.2 + 1
  count := 3
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> exact Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega))
  same_ _ _ same _ := by simp only [List.cons.injEq, and_true] at same; exact Prod.ext (fraction_same same.1 same.2.1) same.2.2

theorem three_asked {one two three : Nat} {rest : List (Nat × Nat)} : ∀ row number, atTop [one, two, three] row = some number → formOf ((1, one) :: (2, two) :: (3, three) :: rest) row = some number
  | 0, _, is_ | _ + 4, _, is_ => by cases is_
  | 1, _, is_ | 2, _, is_ | 3, _, is_ => by cases is_; rfl

def scaleNotation : Notation (FractionForm × Nat) FractionForm Mark := fractionAnswer scaleQuestion

theorem scale_right [Taught .scaling phases] [Taught .longMultiplication phases] [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] (input : FractionForm × Nat) : ComesTo phases scaleNotation input (reduced (input.1.num * input.2) input.1.den input.1.den_pos) := by
  obtain ⟨⟨a, b, pos⟩, w⟩ := input
  have some_ : 0 < width a + width b + width w + 1 := Nat.succ_pos _
  have ten := ten_le some_
  have fits := scaleQuestion.fits (⟨a, b, pos⟩, w)
  simp only [scaleQuestion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at fits
  have one : 10 * (a * w) < 10 ^ (width a + width b + width w + 1) := scaled_room (digits := width a + width w) (by omega) (product_small a w)
  have other : 10 * b < 10 ^ (width a + width b + width w + 1) := scaled_room (by omega) (lt_width b)
  have room_ : 10 * (a * 10 ^ width w) < 10 ^ (width a + width b + width w + 1) := scaled_room (digits := width a + width w) (by omega) (product_room a w)
  have quotient := Nat.div_le_self (a * w) (Nat.gcd (a * w) b)
  have quotient' := Nat.div_le_self b (Nat.gcd (a * w) b)
  refine .fraction (form := formOf [(1, a), (2, b), (3, w), (8, a * w), (9, b), (10, a * w / Nat.gcd (a * w) b), (11, b / Nat.gcd (a * w) b)]) (verdict := formOf []) ?_ three_asked no_marks rfl rfl ?_ ?_
  · change Does phases (width a + width b + width w + 1) 140 [] [1, 2, 3] _ _
    refine .go (numbers' := [w, 0, a, 0, 5, 0]) ?_ named (phase_of .scaling rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
    refine times_does (next := scaleTop) (by decide) (by decide) some_ (by omega) fits.2.2 (by omega) (by omega) ?_
    refine .on (numbers' := []) (sources := []) ?_ named (phase_of .scaling rfl) (by room) .nothing nofun rfl (by decide) .nil rfl ?_ rfl
    · change Does phases _ lowest [] [1, 2, 3, 8, 9] _ _
      exact lowest_does some_ pos one other (by simp; omega) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by simp) nofun
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, (by decide : 0 < 7), by omega⟩, by decide, by decide, by decide, _, rfl, rfl, (by simp : 2 ∈ [1, 2, 3]), by omega⟩
  · exact Nat.lt_of_le_of_lt quotient (show _ < 10 ^ (width a + width b + width w + 1) by omega)
  · exact Nat.lt_of_le_of_lt quotient' (show _ < 10 ^ (width a + width b + width w + 1) by omega)

theorem scale_correct (input : FractionForm × Nat) : multiplyFractionWholeCorrect input (reduced (input.1.num * input.2) input.1.den input.1.den_pos) := reduced_right _ rfl

/-! Mixed numbers. The whole part goes in the first row, and then the top and the bottom. -/

theorem mixed_same : ∀ {one other : MixedForm}, one.whole = other.whole → one.rem = other.rem → one.den = other.den → one = other
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl => rfl

def mixedQuestion : Question MixedForm where
  name _ := 143
  inputs input := [input.whole, input.rem, input.den]
  places input := width input.whole + width input.den + 1
  count := 3
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have small : input.den < 10 ^ (width input.whole + width input.den + 1) := Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega)), Nat.lt_trans input.rem_lt small, small⟩
  same_ _ _ same _ := by simp only [List.cons.injEq, and_true] at same; exact mixed_same same.1 same.2.1 same.2.2

def mixedNotation : Notation MixedForm FractionForm Mark := fractionAnswer mixedQuestion

def improper (input : MixedForm) : FractionForm := ⟨input.whole * input.den + input.rem, input.den, by have := input.den_ge; omega⟩

theorem improper_correct (input : MixedForm) : mixedToImproperCorrect input (improper input) := ⟨rfl, rfl⟩

theorem mixed_right [Taught .mixedToImproper phases] [Taught .longMultiplication phases] (input : MixedForm) : ComesTo phases mixedNotation input (improper input) := by
  have fits := mixedQuestion.fits input
  obtain ⟨w, r, d, w_pos, d_ge, less⟩ := input
  have some_ : 0 < width w + width d + 1 := Nat.succ_pos _
  have ten := ten_le some_
  simp only [mixedQuestion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at fits
  have product : 10 * (w * d) < 10 ^ (width w + width d + 1) := scaled_room (Nat.lt_succ_self _) (product_small w d)
  have room_ : 10 * (w * 10 ^ width d) < 10 ^ (width w + width d + 1) := scaled_room (Nat.lt_succ_self _) (product_room w d)
  have most : d ≤ w * d := Nat.le_mul_of_pos_left _ w_pos
  refine .fraction (form := formOf [(1, w), (2, r), (3, d), (10, w * d + r), (11, d)]) (verdict := formOf []) ?_ three_asked no_marks rfl rfl ?_ ?_
  · change Does phases (width w + width d + 1) 143 [] [1, 2, 3] _ _
    refine .go (numbers' := [d, 0, w, r, 6, 0]) ?_ named (phase_of .mixedToImproper rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
    refine times_does (next := mixedAnswer) (by decide) (by decide) some_ (by omega) fits.2.2 (by omega) (by omega) ?_
    refine .finish named (phase_of .mixedToImproper rfl) some_ (by room) (by simp; omega) rfl rfl rfl ?_ nofun (by rows) nofun
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, (by decide : 0 < 7), by omega⟩, by decide, by decide, by decide, _, rfl, rfl, (by simp : 3 ∈ [1, 2, 3]), by omega⟩
  · change w * d + r < 10 ^ (width w + width d + 1); omega
  · change d < 10 ^ (width w + width d + 1); omega

def improperQuestion : Question ImproperInput where
  name _ := 145
  inputs input := [input.val.num, input.val.den]
  places input := width input.val.num + 1
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have small : input.val.num < 10 ^ (width input.val.num + 1) := Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨small, Nat.lt_of_le_of_lt input.property.2 small⟩
  same_ _ _ same _ := by simp only [List.cons.injEq, and_true] at same; exact Subtype.ext (fraction_same same.1 same.2)

/-- The whole part, the top and the bottom go in rows 10 to 12. -/
def improperNotation : Notation ImproperInput MixedForm Mark :=
  improperQuestion.numbers 10 (answers := 3) (fun result => [result.whole, result.rem, result.den]) (fun _ => rfl) (fun _ _ same => by
    simp only [List.cons.injEq, and_true] at same; exact mixed_same same.1 same.2.1 same.2.2)

def mixedOf (input : ImproperInput) : MixedForm where
  whole := input.val.num / input.val.den
  rem := input.val.num % input.val.den
  den := input.val.den
  whole_pos := Nat.div_pos input.property.2 input.val.den_pos
  den_ge := input.property.1
  rem_lt := Nat.mod_lt _ input.val.den_pos

theorem mixedOf_correct (input : ImproperInput) : improperToMixedCorrect input (mixedOf input) := ⟨rfl, (Nat.div_add_mod' _ _).symm⟩

theorem improper_right [Taught .improperToMixed phases] [Taught .longDivision phases] (input : ImproperInput) : ComesTo phases improperNotation input (mixedOf input) := by
  obtain ⟨⟨a, b, pos⟩, two, order⟩ := input
  simp only at two order
  have some_ : 0 < width a + 1 := Nat.succ_pos _
  have ten := ten_le some_
  have fits := ten_room (lt_width a)
  have less := Nat.mod_lt a pos
  have quotient := Nat.div_le_self a b
  refine .numbers (form := formOf [(1, a), (2, b), (10, a / b), (11, a % b), (12, b)]) (verdict := formOf []) ?_ two_asked no_marks ?_
  · change Does phases (width a + 1) 145 [] [1, 2] _ _
    refine .go (numbers' := [a, b, 0, b, 4, 0]) ?_ named (phase_of .improperToMixed rfl) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl
    refine divided_does (next := improperAnswer) (by decide) (by decide) some_ (by omega) pos fits (by omega) ?_
    refine .finish named (phase_of .improperToMixed rfl) some_ (by room) (by simp; omega) rfl rfl rfl ?_ nofun (by rows) nofun
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, (by decide : 4 < 7), by omega⟩, ⟨by decide, by decide, by decide, _, rfl, rfl, (by decide : 0 < 7), by omega⟩,
      by decide, by decide, by decide, _, rfl, rfl, (by simp : 2 ∈ [1, 2]), by omega⟩
  · change ∀ index number, [a / b, a % b, b][index]? = some number → formOf _ (10 + index) = some number ∧ number < 10 ^ (width a + 1)
    intro index number is_
    match index with
    | 0 => cases is_; exact ⟨rfl, by omega⟩
    | 1 => cases is_; exact ⟨rfl, by omega⟩
    | 2 => cases is_; exact ⟨rfl, by omega⟩
    | _ + 3 => cases is_

end Ink.Ledger
