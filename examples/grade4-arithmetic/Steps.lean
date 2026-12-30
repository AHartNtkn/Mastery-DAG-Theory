import Doing

/-! Tasks that are steps of other tasks: multiplying, dividing, and finding the greatest common divisor.

Before such a step, the learner writes down a number that says where to go on afterwards. The table of a step says which phase each of these numbers stands for. So the same rules serve every task that
uses the step. A theorem here says: if the work comes out right after the step, with its result in the frame, then it comes out right from the start of the step. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark
open Run (digit_first)

theorem compare_lt {one other : Nat} (less : one < other) : compare one other = .lt := Nat.compare_eq_lt.mpr less
theorem compare_gt {one other : Nat} (more : other < one) : compare one other = .gt := Nat.compare_eq_gt.mpr more
theorem compare_eq {one other : Nat} (same : one = other) : compare one other = .eq := Nat.compare_eq_eq.mpr same

/-- Every number has room. -/
macro "room" : tactic => `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; repeat' first | assumption | omega | apply And.intro))

/-- Every number that is copied can be found and has room. -/
macro "found" : tactic => `(tactic| repeat' first
  | exact Each.nil
  | refine Each.cons ⟨by first | rfl | assumption, by first | trivial | assumption | (show _ < _; decide) | (show _ ∈ _; decide) | (show _ ∈ _; simp), by first | assumption | omega⟩ ?_)

/-- One number that is used in a calculation. -/
macro "find" : term => `(⟨by first | rfl | assumption, by first | trivial | assumption | (show _ < _; decide) | (show _ ∈ _; decide) | (show _ ∈ _; simp), by first | assumption | omega⟩)

/-! Multiplying. The frame has what is left of the second number, 0 to compare it with, the first number with a zero more each time, the total so far, where to go on, and one more number to keep for later. -/

abbrev mulCheck := 10
abbrev mulDigit := 11
abbrev mulAdd := 12
abbrev mulDone := 13

def multiplying (table : List (Nat × Nat)) : List (Nat × Phase) := [
  (mulCheck, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5], goes := .compared fun | .eq => mulDone | _ => mulDigit }),
  (mulDigit, { op := some (.times, .reg 2, .ones 0), next := keep [.tenth 0, .result, .tenfold 2, .reg 3, .reg 4, .reg 5], goes := .on mulAdd }),
  (mulAdd, { op := some (.adds, .reg 3, .reg 1), next := keep [.reg 0, .fixed 0, .reg 2, .result, .reg 4, .reg 5], goes := .on mulCheck }),
  (mulDone, { next := keep [.reg 3, .reg 5], goes := .back 4 table })]

section Steps

variable {phases : List (Nat × Phase)} {places : Nat} {filled : List Nat} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)} {tape : Tape} {table : List (Nat × Nat)}

theorem multiply_does (named : Named phases) (known : ∀ entry ∈ multiplying table, entry ∈ phases) (once : (table.map (·.1)).Nodup) {goal next kept : Nat} (few : goal < 10) (some_ : 0 < places) (kept_ : kept < 10 ^ places) (goes : (goal, next) ∈ table) :
    ∀ {long left first total : Nat}, left < 10 ^ long → left < 10 ^ places → first * 10 ^ long < 10 ^ places → first * left + total < 10 ^ places →
      Does phases places next [first * left + total, kept] filled form verdict tape → Does phases places mulCheck [left, 0, first, total, goal, kept] filled form verdict tape := by
  have ten : 10 ≤ 10 ^ places := Nat.pow_le_pow_right (n := 10) (i := 1) (by decide) some_
  have done : ∀ {first total : Nat}, first < 10 ^ places → total < 10 ^ places → Does phases places next [total, kept] filled form verdict tape → Does phases places mulCheck [0, 0, first, total, goal, kept] filled form verdict tape := by
    intro first total fits fits' rest
    refine .go (name' := mulDone) (numbers' := [0, 0, first, total, goal, kept]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, rfl⟩ rfl rfl
    exact .go rest named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, once, _, rfl, by rw [digit_first few]; exact goes⟩ rfl rfl
  intro long
  induction long with
  | zero =>
    intro left first total less _ fits fits' rest
    obtain rfl : left = 0 := by simpa using less
    simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add] at fits fits' rest
    exact done fits fits' rest
  | succ long ih =>
    intro left first total less left_ fits fits' rest
    have least : first ≤ first * 10 ^ (long + 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    by_cases over : left = 0
    · subst over
      simp only [Nat.mul_zero, Nat.zero_add] at fits' rest
      exact done (by omega) fits' rest
    · have power : 10 ^ (long + 1) = 10 * 10 ^ long := by rw [Nat.pow_succ, Nat.mul_comm]
      have split : first * left = 10 * first * (left / 10) + first * (left % 10) := by
        conv => lhs; rw [← Nat.div_add_mod left 10, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm first 10]
      have fits_ : 10 * first * 10 ^ long < 10 ^ places := by rw [power, ← Nat.mul_assoc, Nat.mul_comm first 10] at fits; exact fits
      have most : 10 * first ≤ 10 * first * 10 ^ long := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have last : left % 10 < 10 := Nat.mod_lt _ (by decide)
      refine .go (name' := mulDigit) (numbers' := [left, 0, first, total, goal, kept]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rw [compare_gt (Nat.pos_of_ne_zero over)]⟩ rfl rfl
      refine .go (name' := mulAdd) (numbers' := [left / 10, first * (left % 10), 10 * first, total, goal, kept]) ?_ named (known _ (.tail _ (.head _))) (by room)
        (.times nofun nofun (first := first) (second := left % 10) find find last) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
      refine .go (name' := mulCheck) (numbers' := [left / 10, 0, 10 * first, total + first * (left % 10), goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.head _)))) (by room)
        (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
      have total_ : 10 * first * (left / 10) + (total + first * (left % 10)) = first * left + total := by omega
      exact ih (by omega) (by omega) fits_ (by omega) (by rw [total_]; exact rest)

/-! Dividing. The frame has what is left, a multiple of the divisor by 10, 100 and so on, the quotient so far, the divisor, where to go on, and one more number to keep for later. The learner writes zeros after the divisor
until it is too large. Then they take the zeros away again one by one, and each time take the divisor away as often as it fits. -/

abbrev divUp := 20
abbrev divRaise := 21
abbrev divTurn := 22
abbrev divDown := 23
abbrev divLower := 24
abbrev divTry := 25
abbrev divTake := 26
abbrev divCount := 27
abbrev divDone := 28

def dividingSteps (table : List (Nat × Nat)) : List (Nat × Phase) := [
  (divUp, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5], goes := .compared fun | .lt => divTurn | _ => divRaise }),
  (divRaise, { next := keep [.reg 0, .tenfold 1, .reg 2, .reg 3, .reg 4, .reg 5], goes := .on divUp }),
  (divTurn, { next := keep [.reg 1, .reg 3, .reg 2, .reg 0, .reg 4, .reg 5], goes := .on divDown }),
  (divDown, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5], goes := .compared fun | .eq => divDone | _ => divLower }),
  (divLower, { next := keep [.reg 3, .tenth 0, .tenfold 2, .reg 1, .reg 4, .reg 5], goes := .on divTry }),
  (divTry, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5], goes := .compared fun | .lt => divTurn | _ => divTake }),
  (divTake, { op := some (.takes, .reg 0, .reg 1), next := keep [.result, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5], goes := .on divCount }),
  (divCount, { op := some (.adds, .reg 2, .fixed 1), next := keep [.reg 0, .reg 1, .result, .reg 3, .reg 4, .reg 5], goes := .on divTry }),
  (divDone, { next := keep [.reg 3, .fixed 0, .reg 1, .reg 5, .reg 2], goes := .back 4 table })]

theorem divide_does (named : Named phases) (known : ∀ entry ∈ dividingSteps table, entry ∈ phases) (once : (table.map (·.1)).Nodup) {goal next : Nat} (few : goal < 10) (some_ : 0 < places) (goes : (goal, next) ∈ table)
    {number divisor kept : Nat} (pos : 0 < divisor) (fits : 10 * number < 10 ^ places) (fits' : divisor < 10 ^ places) (kept_ : kept < 10 ^ places)
    (rest : Does phases places next [number % divisor, 0, divisor, kept, number / divisor] filled form verdict tape) : Does phases places divUp [number, divisor, 0, divisor, goal, kept] filled form verdict tape := by
  have ten : 10 ≤ 10 ^ places := Nat.pow_le_pow_right (n := 10) (i := 1) (by decide) some_
  /- From the point where the divisor with its zeros doesn't fit any more. -/
  have down : ∀ {zeros count left : Nat}, left < divisor * 10 ^ zeros → divisor * 10 ^ zeros < 10 ^ places → count * (divisor * 10 ^ zeros) + left = number →
      Does phases places divTurn [left, divisor * 10 ^ zeros, count, divisor, goal, kept] filled form verdict tape := by
    intro zeros
    induction zeros with
    | zero =>
      intro count left less small is_
      rw [Nat.pow_zero, Nat.mul_one] at less small is_ ⊢
      have most : count ≤ count * divisor := Nat.le_mul_of_pos_right _ pos
      have quotient : number / divisor = count := by rw [← is_, Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt less, Nat.add_zero]
      have remainder : number % divisor = left := by rw [← is_, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
      rw [quotient, remainder] at rest
      refine .go (name' := divDown) (numbers' := [divisor, divisor, count, left, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.head _)))) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
      refine .go (name' := divDone) (numbers' := [divisor, divisor, count, left, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rw [compare_eq rfl]⟩ rfl rfl
      exact .go rest named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨by decide, some_, once, _, rfl, by rw [digit_first few]; exact goes⟩ rfl rfl
    | succ zeros ih =>
      intro count left less small is_
      have power : divisor * 10 ^ (zeros + 1) = 10 * (divisor * 10 ^ zeros) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
      have least : divisor ≤ divisor * 10 ^ zeros := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      rw [power] at less small is_ ⊢
      generalize divisor * 10 ^ zeros = size at *
      have shifted : 10 * count * size + left = number := by rw [← is_, Nat.mul_comm 10 count, Nat.mul_assoc]
      have most : 10 * count ≤ 10 * count * size := Nat.le_mul_of_pos_right _ (by omega)
      refine .go (name' := divDown) (numbers' := [10 * size, divisor, count, left, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.head _)))) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
      refine .go (name' := divLower) (numbers' := [10 * size, divisor, count, left, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rw [compare_gt (show divisor < 10 * size by omega)]⟩ rfl rfl
      refine .go (name' := divTry) (numbers' := [left, 10 * size / 10, 10 * count, divisor, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
      rw [Nat.mul_div_cancel_left size (by decide)]
      /- Take it away as often as it fits. -/
      have away : ∀ {left count : Nat}, count * size + left = number → Does phases places divTry [left, size, count, divisor, goal, kept] filled form verdict tape := by
        intro left
        induction left using Nat.strongRecOn with
        | ind left again =>
        intro count is_
        have most : count ≤ count * size := Nat.le_mul_of_pos_right _ (by omega)
        by_cases less : left < size
        · refine .go (name' := divTurn) (numbers' := [left, size, count, divisor, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by room) .nothing nofun rfl (by decide) (by found)
            ⟨_, _, rfl, rfl, by rw [compare_lt less]⟩ rfl rfl
          exact ih less (by omega) is_
        · have more : (count + 1) * size = count * size + size := Nat.succ_mul _ _
          have most' : count + 1 ≤ (count + 1) * size := Nat.le_mul_of_pos_right _ (by omega)
          refine .go (name' := divTake) (numbers' := [left, size, count, divisor, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by room) .nothing nofun rfl (by decide) (by found)
            ⟨_, _, rfl, rfl, by rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt less) with more | same; rw [compare_gt more]; rw [compare_eq same.symm]⟩ rfl rfl
          refine .go (name' := divCount) (numbers' := [left - size, size, count, divisor, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by room)
            (.take nofun nofun find find (by omega)) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
          exact .go (name' := divTry) (numbers' := [left - size, size, count + 1, divisor, goal, kept]) (again _ (by omega) (by omega)) named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (by room)
            (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl
      exact away shifted
  /- Write zeros after the divisor until it doesn't fit. -/
  have up : ∀ {far zeros : Nat}, number + 1 - divisor * 10 ^ zeros = far → divisor * 10 ^ zeros < 10 ^ places → Does phases places divUp [number, divisor * 10 ^ zeros, 0, divisor, goal, kept] filled form verdict tape := by
    intro far
    induction far using Nat.strongRecOn with
    | ind far ih =>
    intro zeros far_ small
    have least : divisor ≤ divisor * 10 ^ zeros := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have power : divisor * 10 ^ (zeros + 1) = 10 * (divisor * 10 ^ zeros) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    by_cases less : number < divisor * 10 ^ zeros
    · refine .go (name' := divTurn) (down (count := 0) less small (by omega)) named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_lt less]⟩ rfl rfl
    · refine .go (name' := divRaise) (numbers' := [number, divisor * 10 ^ zeros, 0, divisor, goal, kept]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt less) with more | same; rw [compare_gt more]; rw [compare_eq same.symm]⟩ rfl rfl
      have := ih (number + 1 - divisor * 10 ^ (zeros + 1)) (by omega) rfl (by omega)
      rw [power] at this
      exact .go this named (known _ (.tail _ (.head _))) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
  have := up (zeros := 0) rfl (by simpa using fits')
  simpa using this

/-! The greatest common divisor. The frame has both numbers, with 0 between them to compare the first one with, and where to go on. The learner divides the second by the first, and goes on with the first and what is left. In the table for dividing, 0 stands for going on with this. -/

abbrev gcdLoop := 30
abbrev gcdDivide := 31
abbrev gcdDone := 32

def gcdSteps (table : List (Nat × Nat)) : List (Nat × Phase) := [
  (gcdLoop, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3], goes := .compared fun | .eq => gcdDone | _ => gcdDivide }),
  (gcdDivide, { next := keep [.reg 2, .reg 0, .fixed 0, .reg 0, .fixed 0, .reg 3], goes := .on divUp }),
  (gcdDone, { next := keep [.reg 2], goes := .back 3 table })]

theorem gcd_does {tableDiv : List (Nat × Nat)} (named : Named phases) (known : ∀ entry ∈ gcdSteps table, entry ∈ phases) (known' : ∀ entry ∈ dividingSteps tableDiv, entry ∈ phases)
    (once : (table.map (·.1)).Nodup) (once' : (tableDiv.map (·.1)).Nodup) {goal next : Nat} (few : goal < 10) (some_ : 0 < places) (goes : (goal, next) ∈ table) (goes' : (0, gcdLoop) ∈ tableDiv) :
    ∀ {first second extra : Nat}, 10 * second < 10 ^ places → 10 * first < 10 ^ places → extra < 10 ^ places → Does phases places next [Nat.gcd first second] filled form verdict tape →
      Does phases places gcdLoop [first, 0, second, goal, extra] filled form verdict tape := by
  have ten : 10 ≤ 10 ^ places := Nat.pow_le_pow_right (n := 10) (i := 1) (by decide) some_
  intro first
  induction first using Nat.strongRecOn with
  | ind first ih =>
  intro second extra fits fits' extra_ rest
  by_cases over : first = 0
  · subst over
    rw [Nat.gcd_zero_left] at rest
    refine .go (name' := gcdDone) (numbers' := [0, 0, second, goal]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, rfl⟩ rfl rfl
    exact .go rest named (known _ (.tail _ (.tail _ (.head _)))) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, once, _, rfl, by rw [digit_first few]; exact goes⟩ rfl rfl
  · have pos := Nat.pos_of_ne_zero over
    have less := Nat.mod_lt second pos
    have most := Nat.div_le_self second first
    rw [Nat.gcd_rec] at rest
    refine .go (name' := gcdDivide) (numbers' := [first, 0, second, goal]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_gt pos]⟩ rfl rfl
    refine .go (name' := divUp) (numbers' := [second, first, 0, first, 0, goal]) ?_ named (known _ (.tail _ (.head _))) (by room) .nothing nofun rfl (Nat.le_of_ble_eq_true rfl) (by found) rfl rfl rfl
    exact divide_does named known' once' (by decide) some_ goes' pos fits (by omega) (by omega) (ih _ less (by omega) (by omega) (by omega) rest)

/-! Writing a number at the end of the text, from the left. The frame has ten times the marker, the number, the marker, where to go on, and one more number to keep for later. The learner makes the marker larger until its 1 is over
the first digit of the number. Then the marker goes to the right, and each time they write the digit under its 1. -/

abbrev wrRaise := 190
abbrev wrMore := 191
abbrev wrTurn := 192
abbrev wrDigit := 193
abbrev wrDone := 194

def writingSteps (table : List (Nat × Nat)) : List (Nat × Phase) := [
  (wrRaise, { next := keep [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4], goes := .compared fun | .gt => wrTurn | _ => wrMore }),
  (wrMore, { next := keep [.tenfold 0, .reg 1, .reg 0, .reg 3, .reg 4], goes := .on wrRaise }),
  (wrTurn, { next := keep [.reg 2, .fixed 1, .reg 1, .reg 3, .reg 4], goes := .on wrDigit }),
  (wrDigit, { puts := some (.digit 0 2), next := keep [.tenth 0, .fixed 1, .reg 2, .reg 3, .reg 4], goes := .compared fun | .eq => wrDone | _ => wrDigit }),
  (wrDone, { next := keep [.reg 2, .reg 4], goes := .back 3 table })]

/-- The digits of a number up to this place, from the left. -/
def spelledTo (number : Nat) : Nat → List Letter
  | 0 => []
  | places + 1 => .digit (digitOf number places) :: spelledTo number places

/-- A number as it is written in the text. -/
def spelled (number : Nat) : List Letter := spelledTo number (width number)

theorem write_does (named : Named phases) (known : ∀ entry ∈ writingSteps table, entry ∈ phases) (once : (table.map (·.1)).Nodup) {goal next number kept : Nat} (few : goal < 10) (some_ : 0 < places) (kept_ : kept < 10 ^ places)
    (goes : (goal, next) ∈ table) (fits : 10 * number < 10 ^ places) (fits' : 10 < 10 ^ places) {past queue todo : List Letter} (started : past ≠ [] ∨ queue ≠ [])
    (rest : Does phases places next [number, kept] filled form verdict ⟨past, queue ++ spelled number, todo⟩) :
    Does phases places wrRaise [10, number, 1, goal, kept] filled form verdict ⟨past, queue, spelled number ++ todo⟩ := by
  /- Writing the digits below a place. -/
  have digits_ : ∀ {place : Nat} {queue : List Letter}, (past ≠ [] ∨ queue ≠ []) → 10 ^ place < 10 ^ places → Does phases places next [number, kept] filled form verdict ⟨past, queue ++ spelledTo number (place + 1), todo⟩ →
      Does phases places wrDigit [10 ^ place, 1, number, goal, kept] filled form verdict ⟨past, queue, spelledTo number (place + 1) ++ todo⟩ := by
    intro place
    induction place with
    | zero =>
      intro queue started power rest
      refine .tell (name' := wrDone) (numbers' := [0, 1, number, goal, kept]) (tape' := ⟨past, queue ++ spelledTo number 1, todo⟩) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.head _))))) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, by rw [compare_eq (by simp)]⟩ rfl rfl (.put started ⟨by decide, by decide, 0, number, some_, rfl, rfl, rfl⟩)
      exact .go rest named (known _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, once, _, rfl, by rw [digit_first few]; exact goes⟩ rfl rfl
    | succ place ih =>
      intro queue started power rest
      have ten : 10 ^ (place + 1) = 10 * 10 ^ place := by rw [Nat.pow_succ, Nat.mul_comm]
      have pos : 0 < 10 ^ place := Nat.pow_pos (by decide)
      have room_ : place + 1 < places := (Nat.pow_lt_pow_iff_right (by decide)).mp power
      refine .tell (name' := wrDigit) (numbers' := [10 ^ place, 1, number, goal, kept]) (tape' := ⟨past, queue ++ [.digit (digitOf number (place + 1))], spelledTo number (place + 1) ++ todo⟩) ?_ named (known _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (by room) .nothing nofun rfl (by decide) ?_ ⟨_, _, rfl, rfl, by rw [compare_gt (by omega)]⟩ rfl rfl (.put started ⟨by decide, by decide, place + 1, number, room_, rfl, rfl, rfl⟩)
      · refine ih (.inr (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))) (by omega) ?_
        rw [List.append_assoc]; exact rest
      · refine .cons ⟨?_, show 0 < 7 by decide, by omega⟩ (by found)
        show some (10 ^ (place + 1) / 10) = _
        rw [ten, Nat.mul_div_cancel_left _ (by decide)]
  /- Making the marker larger. -/
  have raise : ∀ {more place : Nat}, place + more + 1 = width number → Does phases places wrRaise [10 * 10 ^ place, number, 10 ^ place, goal, kept] filled form verdict ⟨past, queue, spelled number ++ todo⟩ := by
    intro more
    induction more with
    | zero =>
      intro place is_
      have over : number < 10 * 10 ^ place := by rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show place + 1 = width number by omega]; exact lt_width number
      have small : 10 * 10 ^ place < 10 ^ places := by
        by_cases zero : place = 0
        · subst zero; simpa using fits'
        · have := (lt_width_iff (number := number) (place := place)).mp (by omega)
          have : 10 ^ place ≤ number := Nat.le_of_not_lt fun less => this.elim zero fun no => no (Nat.div_eq_of_lt less)
          omega
      refine .go (name' := wrTurn) (numbers' := [10 * 10 ^ place, number, 10 ^ place, goal, kept]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found) ⟨_, _, rfl, rfl, by rw [compare_gt over]⟩ rfl rfl
      refine .go (name' := wrDigit) (numbers' := [10 ^ place, 1, number, goal, kept]) ?_ named (known _ (.tail _ (.tail _ (.head _)))) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
      rw [spelled, ← is_] at rest ⊢
      exact digits_ started (by omega) rest
    | succ more ih =>
      intro place is_
      have least : 10 * 10 ^ place ≤ number := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
        have := (lt_width_iff (number := number) (place := place + 1)).mp (by omega)
        exact Nat.le_of_not_lt fun less => this.elim (by omega) fun no => no (Nat.div_eq_of_lt less)
      refine .go (name' := wrMore) (numbers' := [10 * 10 ^ place, number, 10 ^ place, goal, kept]) ?_ named (known _ (.head _)) (by room) .nothing nofun rfl (by decide) (by found)
        ⟨_, _, rfl, rfl, (Nat.lt_or_eq_of_le least).elim (fun less => by rw [compare_lt less]) fun same => by rw [compare_eq same]⟩ rfl rfl
      refine .go (name' := wrRaise) (numbers' := [10 * (10 * 10 ^ place), number, 10 * 10 ^ place, goal, kept]) ?_ named (known _ (.tail _ (.head _))) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl
      have := ih (place := place + 1) (by omega)
      rw [show 10 ^ (place + 1) = 10 * 10 ^ place by rw [Nat.pow_succ, Nat.mul_comm]] at this
      exact this
  have pos := width_pos number
  exact raise (more := width number - 1) (place := 0) (by omega)

end Steps

end Ink.Ledger
