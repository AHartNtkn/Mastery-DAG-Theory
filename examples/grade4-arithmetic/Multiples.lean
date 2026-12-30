import Doing

/-! The greatest common divisor and the least common multiple, with additions and subtractions in columns.

For the greatest common divisor, the learner takes the smaller number from the larger one until both are the same. For the least common multiple, the learner
keeps a multiple of each number and raises the smaller one until both are the same. Each time, both numbers go to a new frame, and the learner compares them there. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark

/-- Take the smaller number from the larger one until they are the same. -/
def gcdPhases : List (Nat × Phase) := [
  (1, { next := keep [.form 1, .form 2], goes := .on 2 }),
  (2, { next := keep [.reg 0, .reg 1], goes := .compared fun | .lt => 3 | .gt => 4 | .eq => 5 }),
  (3, { op := some (false, .reg 1, .reg 0), next := keep [.reg 0, .result], goes := .on 2 }),
  (4, { op := some (false, .reg 0, .reg 1), next := keep [.result, .reg 1], goes := .on 2 }),
  (5, { writes := [(3, .reg 0)] })]

/-- Raise the smaller multiple until they are the same. -/
def lcmPhases : List (Nat × Phase) := [
  (6, { next := keep [.form 1, .form 2], goes := .on 7 }),
  (7, { next := keep [.reg 0, .reg 1], goes := .compared fun | .lt => 8 | .gt => 9 | .eq => 10 }),
  (8, { op := some (true, .reg 0, .form 1), next := keep [.result, .reg 1], goes := .on 7 }),
  (9, { op := some (true, .reg 1, .form 2), next := keep [.reg 0, .result], goes := .on 7 }),
  (10, { writes := [(3, .reg 0)] })]

section Two

variable {phases : List (Nat × Phase)} {places : Nat}

/-- These numbers are given. -/
abbrev Filled (inputs : List Nat) (row : Nat) : Prop := atTop inputs row ≠ none

/-- Nothing but numbers is written at the top. -/
abbrev noWords : Nat → Option Nat := fun _ => none

theorem compare_lt {one other : Nat} (less : one < other) : compare one other = .lt := Nat.compare_eq_lt.mpr less
theorem compare_gt {one other : Nat} (more : other < one) : compare one other = .gt := Nat.compare_eq_gt.mpr more
theorem compare_eq {one other : Nat} (same : one = other) : compare one other = .eq := Nat.compare_eq_eq.mpr same

/-- One answer is written in the row after the numbers of the question, and nothing is left to do. -/
theorem Does.answer {name first second answer : Nat} {numbers : List Nat} (named : Named phases) (known : (name, { writes := [(3, .reg 0)] }) ∈ phases) (some_ : 0 < places)
    (small : ∀ number ∈ [first, second, answer], number < 10 ^ places) (held_ : ∀ number ∈ numbers, number < 10 ^ places) (is_ : numbers[0]? = some answer) :
    Does phases places name numbers (Filled [first, second]) (atTop [first, second, answer]) noWords := by
  refine .stop named known some_ held_ (fun row number is_ => ?_) .nothing nofun rfl rfl ?_ nofun ?_ nofun
  · cases row with
    | zero => cases is_
    | succ row => exact small _ (List.mem_of_getElem? is_)
  · intro row source member
    cases List.mem_singleton.mp member
    exact ⟨by decide, by decide, by simp [Filled, atTop], answer, rfl, is_, (by decide : 0 < 5), small _ (by simp)⟩
  · intro row there
    match row with
    | 0 => exact absurd rfl there
    | 1 => exact ⟨by decide, by decide, .inl (by simp [Filled, atTop])⟩
    | 2 => exact ⟨by decide, by decide, .inl (by simp [Filled, atTop])⟩
    | 3 => exact ⟨by decide, by decide, .inr ⟨_, .head _⟩⟩
    | row + 4 => exact absurd rfl there

theorem gcd_loop (named : Named phases) (known : ∀ entry ∈ gcdPhases, entry ∈ phases) (some_ : 0 < places) {first second answer : Nat} (small : ∀ number ∈ [first, second, answer], number < 10 ^ places) :
    ∀ {total one other : Nat}, one + other = total → 0 < one → 0 < other → one < 10 ^ places → other < 10 ^ places → Nat.gcd one other = answer →
      Does phases places 2 [one, other] (Filled [first, second]) (atTop [first, second, answer]) noWords := by
  intro total
  induction total using Nat.strongRecOn with
  | ind total ih =>
  intro one other is_ pos pos' fits fits' same
  have both : ∀ number ∈ [one, other], number < 10 ^ places := by simp [fits, fits']
  have one_ : Finds places (Filled [first, second]) (atTop [first, second, answer]) [one, other] none (.reg 0) one := ⟨rfl, (by decide : 0 < 5), fits⟩
  have other_ : Finds places (Filled [first, second]) (atTop [first, second, answer]) [one, other] none (.reg 1) other := ⟨rfl, (by decide : 1 < 5), fits'⟩
  rcases Nat.lt_trichotomy one other with less | rfl | more
  · refine .go ?_ named (known _ (.tail _ (.head _))) both .nothing nofun rfl (by decide) (.cons one_ (.cons other_ .nil)) ⟨_, _, rfl, rfl, by rw [compare_lt less]⟩ rfl rfl
    have fits_ : other - one < 10 ^ places := by omega
    refine .go (ih (one + (other - one)) (by omega) rfl pos (by omega) fits fits_ ?_) named (known _ (.tail _ (.tail _ (.head _)))) both (.take nofun nofun other_ one_ (Nat.le_of_lt less))
      (by rintro _ ⟨⟩; exact fits_) rfl (by decide) (.cons (one_.any nofun) (.cons ⟨rfl, trivial, fits_⟩ .nil)) rfl rfl rfl
    rw [← same]; exact Nat.gcd_sub_self_right (Nat.le_of_lt less)
  · refine .go ?_ named (known _ (.tail _ (.head _))) both .nothing nofun rfl (by decide) (.cons one_ (.cons other_ .nil)) ⟨_, _, rfl, rfl, by rw [compare_eq rfl]⟩ rfl rfl
    exact .answer named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) some_ small both (by rw [← same, Nat.gcd_self]; rfl)
  · refine .go ?_ named (known _ (.tail _ (.head _))) both .nothing nofun rfl (by decide) (.cons one_ (.cons other_ .nil)) ⟨_, _, rfl, rfl, by rw [compare_gt more]⟩ rfl rfl
    have fits_ : one - other < 10 ^ places := by omega
    refine .go (ih (one - other + other) (by omega) rfl (by omega) pos' fits_ fits' ?_) named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) both (.take nofun nofun one_ other_ (Nat.le_of_lt more))
      (by rintro _ ⟨⟩; exact fits_) rfl (by decide) (.cons ⟨rfl, trivial, fits_⟩ (.cons (other_.any nofun) .nil)) rfl rfl rfl
    rw [← same]; exact Nat.gcd_sub_self_left (Nat.le_of_lt more)

/-- From the question, the learner gets to the greatest common divisor. -/
theorem gcd_does (named : Named phases) (known : ∀ entry ∈ gcdPhases, entry ∈ phases) (some_ : 0 < places) {first second : Nat} (pos : 0 < first) (pos' : 0 < second)
    (fits : first < 10 ^ places) (fits' : second < 10 ^ places) : Does phases places 1 [] (Filled [first, second]) (atTop [first, second, Nat.gcd first second]) noWords :=
  .go (gcd_loop named known some_ (by simpa using ⟨fits, fits', Nat.lt_of_le_of_lt (Nat.gcd_le_left _ pos) fits⟩) rfl pos pos' fits fits' rfl) named (known _ (.head _)) nofun .nothing nofun rfl (by decide)
    (.cons ⟨rfl, nofun, fits⟩ (.cons ⟨rfl, nofun, fits'⟩ .nil)) rfl rfl rfl

theorem lcm_loop (named : Named phases) (known : ∀ entry ∈ lcmPhases, entry ∈ phases) (some_ : 0 < places) {first second : Nat} (pos : 0 < first) (pos' : 0 < second)
    (fits : Nat.lcm first second < 10 ^ places) : ∀ {left one other : Nat}, (Nat.lcm first second - one) + (Nat.lcm first second - other) = left → first ∣ one → second ∣ other →
      0 < one → 0 < other → one ≤ Nat.lcm first second → other ≤ Nat.lcm first second →
      Does phases places 7 [one, other] (Filled [first, second]) (atTop [first, second, Nat.lcm first second]) noWords := by
  intro left
  have pos_ : 0 < Nat.lcm first second := Nat.lcm_pos pos pos'
  have first_ : first < 10 ^ places := Nat.lt_of_le_of_lt (Nat.le_of_dvd pos_ (Nat.dvd_lcm_left _ _)) fits
  have second_ : second < 10 ^ places := Nat.lt_of_le_of_lt (Nat.le_of_dvd pos_ (Nat.dvd_lcm_right _ _)) fits
  /- The next multiple isn't too large. -/
  have next : ∀ {number multiple : Nat}, number ∣ multiple → number ∣ Nat.lcm first second → multiple < Nat.lcm first second → multiple + number ≤ Nat.lcm first second := by
    intro number multiple divides divides' less
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub divides' divides)
    omega
  induction left using Nat.strongRecOn with
  | ind left ih =>
  intro one other is_ divides divides' some_one some_other most most'
  have both : ∀ number ∈ [one, other], number < 10 ^ places := by simp; omega
  have one_ : Finds places (Filled [first, second]) (atTop [first, second, Nat.lcm first second]) [one, other] none (.reg 0) one := ⟨rfl, (by decide : 0 < 5), by omega⟩
  have other_ : Finds places (Filled [first, second]) (atTop [first, second, Nat.lcm first second]) [one, other] none (.reg 1) other := ⟨rfl, (by decide : 1 < 5), by omega⟩
  rcases Nat.lt_trichotomy one other with less | rfl | more
  · refine .go ?_ named (known _ (.tail _ (.head _))) both .nothing nofun rfl (by decide) (.cons one_ (.cons other_ .nil)) ⟨_, _, rfl, rfl, by rw [compare_lt less]⟩ rfl rfl
    have few := next divides (Nat.dvd_lcm_left _ _) (by omega)
    exact .go (ih _ (by omega) rfl (Nat.dvd_add divides (Nat.dvd_refl _)) divides' (by omega) some_other few most') named (known _ (.tail _ (.tail _ (.head _)))) both
      (.add nofun nofun one_ ⟨rfl, nofun, first_⟩) (by rintro _ ⟨⟩; omega) rfl (by decide) (.cons ⟨rfl, trivial, by omega⟩ (.cons (other_.any nofun) .nil)) rfl rfl rfl
  · refine .go ?_ named (known _ (.tail _ (.head _))) both .nothing nofun rfl (by decide) (.cons one_ (.cons other_ .nil)) ⟨_, _, rfl, rfl, by rw [compare_eq rfl]⟩ rfl rfl
    refine .answer named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) some_ (by simpa using ⟨first_, second_, fits⟩) both ?_
    rw [Nat.le_antisymm (Nat.le_of_dvd some_one (Nat.lcm_dvd divides divides')) most]; rfl
  · refine .go ?_ named (known _ (.tail _ (.head _))) both .nothing nofun rfl (by decide) (.cons one_ (.cons other_ .nil)) ⟨_, _, rfl, rfl, by rw [compare_gt more]⟩ rfl rfl
    have few := next divides' (Nat.dvd_lcm_right _ _) (by omega)
    exact .go (ih _ (by omega) rfl divides (Nat.dvd_add divides' (Nat.dvd_refl _)) some_one (by omega) most few) named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) both
      (.add nofun nofun other_ ⟨rfl, nofun, second_⟩) (by rintro _ ⟨⟩; omega) rfl (by decide) (.cons (one_.any nofun) (.cons ⟨rfl, trivial, by omega⟩ .nil)) rfl rfl rfl

/-- From the question, the learner gets to the least common multiple. -/
theorem lcm_does (named : Named phases) (known : ∀ entry ∈ lcmPhases, entry ∈ phases) (some_ : 0 < places) {first second : Nat} (pos : 0 < first) (pos' : 0 < second)
    (fits : Nat.lcm first second < 10 ^ places) : Does phases places 6 [] (Filled [first, second]) (atTop [first, second, Nat.lcm first second]) noWords :=
  have pos_ : 0 < Nat.lcm first second := Nat.lcm_pos pos pos'
  have first_ := Nat.le_of_dvd pos_ (Nat.dvd_lcm_left first second)
  have second_ := Nat.le_of_dvd pos_ (Nat.dvd_lcm_right first second)
  .go (lcm_loop named known some_ pos pos' fits rfl (Nat.dvd_refl _) (Nat.dvd_refl _) pos pos' first_ second_) named (known _ (.head _)) nofun .nothing nofun rfl (by decide)
    (.cons ⟨rfl, nofun, by omega⟩ (.cons ⟨rfl, nofun, by omega⟩ .nil)) rfl rfl rfl

end Two

/-! The tasks. -/

/-- Two positive numbers. -/
abbrev Positive := {number : Nat // 0 < number} × {number : Nat // 0 < number}

def Positive.list (input : Positive) : List Nat := [input.1.val, input.2.val]

theorem Positive.same {one other : Positive} (same : one.list = other.list) : one = other := by
  simp only [Positive.list, List.cons.injEq, and_true] at same
  exact Prod.ext (Subtype.ext same.1) (Subtype.ext same.2)

/-- The numbers go under each other below the line, and the answer goes in the next row. There is room for the product, which is always enough. -/
def multiplesNotation (name : Nat) : Notation Positive Nat Mark :=
  sheetNotation name Positive.list (fun input => width (input.1.val * input.2.val)) (count := 2) (answers := 1) (fun result => [result]) (fun _ => rfl) (by decide) (fun _ _ => Positive.same)
    (fun input => ⟨width_pos _, fun number member => by
      have := lt_width (input.1.val * input.2.val)
      have one := Nat.le_mul_of_pos_right input.1.val input.2.property
      have other := Nat.le_mul_of_pos_left input.2.val input.1.property
      simp only [Positive.list, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> omega⟩)
    (fun _ => rfl) (fun _ _ same => by simpa using same)

theorem three {first second answer : Nat} : ∀ row number, atTop [first, second] row = some number → atTop [first, second, answer] row = some number
  | 0, _, is_ | 1, _, is_ | 2, _, is_ | _ + 3, _, is_ => by simp_all [atTop]

theorem last_of {first second answer places : Nat} (small : answer < 10 ^ places) : ∀ index number, [answer][index]? = some number →
    atTop [first, second, answer] (2 + index + 1) = some number ∧ number < 10 ^ places
  | 0, _, is_ => by cases is_; exact ⟨rfl, small⟩
  | _ + 1, _, is_ => by cases is_

theorem gcd_right (phases : List (Nat × Phase)) (named : Named phases) (known : ∀ entry ∈ gcdPhases, entry ∈ phases) (input : Positive) :
    ComesTo phases (multiplesNotation 1) input (Nat.gcd input.1.val input.2.val) :=
  .numbers (gcd_does named known (width_pos _) input.1.property input.2.property
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ input.2.property) (lt_width _)) (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ input.1.property) (lt_width _)))
    three (last_of (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.gcd_le_left _ input.1.property) (Nat.le_mul_of_pos_right _ input.2.property)) (lt_width _)))

theorem lcm_right (phases : List (Nat × Phase)) (named : Named phases) (known : ∀ entry ∈ lcmPhases, entry ∈ phases) (input : Positive) :
    ComesTo phases (multiplesNotation 6) input (Nat.lcm input.1.val input.2.val) :=
  .numbers (lcm_does named known (width_pos _) input.1.property input.2.property
    (Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos input.1.property input.2.property) (Nat.lcm_dvd_mul _ _)) (lt_width _)))
    three (last_of (Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos input.1.property input.2.property) (Nat.lcm_dvd_mul _ _)) (lt_width _)))

end Ink.Ledger
