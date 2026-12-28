import InkSuiteContent
import InkLcmWorksheet
import InkAdditionWorksheet
import InkDecimalSplit

/-! The answer side of each Grade 4 worksheet. Every number is read along one straight track. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal InkDecimalNotation

/-! ### Digits along a line of cells -/

/-- The cells hold the digits of a number, lowest first. -/
def Upward (board : Board limits) (cells : Nat → Site) (size total : Nat) : Prop :=
  total < 10 ^ size ∧ ∀ i < size, board.ink (cells i) = some (digitGlyph (InkMultiply.digitAt total i))

/-- The cells hold the digits of a number, highest first. -/
def Downward (board : Board limits) (cells : Nat → Site) (size total : Nat) : Prop :=
  total < 10 ^ size ∧
    ∀ i < size, board.ink (cells i) = some (digitGlyph (InkMultiply.digitAt total (size - 1 - i)))

theorem Upward.nil (board : Board limits) (cells : Nat → Site) : Upward board cells 0 0 :=
  ⟨by decide, fun _ less => absurd less (Nat.not_lt_zero _)⟩

theorem Downward.nil (board : Board limits) (cells : Nat → Site) : Downward board cells 0 0 :=
  ⟨by decide, fun _ less => absurd less (Nat.not_lt_zero _)⟩

theorem Upward.cons {board : Board limits} {cells : Nat → Site} {size rest : Nat} {digit : Glyph limits}
    (first : board.ink (cells 0) = some digit) (small : digit.val < 10)
    (others : Upward board (fun i => cells (i + 1)) size rest) :
    Upward board cells (size + 1) (digit.val + 10 * rest) := by
  refine ⟨by have := others.1; rw [Nat.pow_succ]; omega, fun i less => ?_⟩
  match i with
  | 0 =>
    rw [first]
    refine congrArg some (Fin.ext ?_)
    simp [InkMultiply.digitAt, units, glyph]
    omega
  | i + 1 => rw [digitAt_add _ small]; exact others.2 i (by omega)

theorem Downward.cons {board : Board limits} {cells : Nat → Site} {size rest : Nat} {digit : Glyph limits}
    (first : board.ink (cells 0) = some digit) (small : digit.val < 10)
    (others : Downward board (fun i => cells (i + 1)) size rest) :
    Downward board cells (size + 1) (digit.val * 10 ^ size + rest) := by
  have bound := others.1
  have positive : 0 < 10 ^ size := Nat.pow_pos (by decide)
  have less : digit.val * 10 ^ size + rest < 10 ^ (size + 1) := by
    have := Nat.mul_le_mul_right (10 ^ size) (Nat.le_of_lt_succ small)
    rw [Nat.pow_succ]; omega
  refine ⟨less, fun i inside => ?_⟩
  match i with
  | 0 =>
    rw [first]
    refine congrArg some (Fin.ext ?_)
    have top : (digit.val * 10 ^ size + rest) / 10 ^ size = digit.val := by
      rw [Nat.mul_comm, Nat.mul_add_div positive, Nat.div_eq_of_lt bound, Nat.add_zero]
    simp [InkMultiply.digitAt, units, glyph, top]
    omega
  | i + 1 =>
    refine (others.2 i (by omega)).trans ?_
    rw [show size + 1 - 1 - (i + 1) = size - 1 - i by omega]
    have split : 10 ^ size = 10 ^ (size - 1 - i) * (10 * 10 ^ i) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have lower : (digit.val * 10 ^ size + rest) / 10 ^ (size - 1 - i) =
        digit.val * 10 ^ i * 10 + rest / 10 ^ (size - 1 - i) := by
      rw [split, show digit.val * (10 ^ (size - 1 - i) * (10 * 10 ^ i)) =
        10 ^ (size - 1 - i) * (digit.val * 10 ^ i * 10) by ac_rfl, Nat.mul_add_div (Nat.pow_pos (by decide))]
    refine congrArg (fun digit => some (digitGlyph digit)) (Fin.ext ?_)
    simp only [InkMultiply.digitAt, units, lower]
    omega

theorem Upward.along {board : Board limits} {cells other : Nat → Site} {size total : Nat}
    (digits : Upward board cells size total) (same : ∀ i, other i = cells i) : Upward board other size total :=
  ⟨digits.1, fun i less => by rw [same]; exact digits.2 i less⟩

theorem Downward.along {board : Board limits} {cells other : Nat → Site} {size total : Nat}
    (digits : Downward board cells size total) (same : ∀ i, other i = cells i) : Downward board other size total :=
  ⟨digits.1, fun i less => by rw [same]; exact digits.2 i less⟩

theorem Upward.turn {board : Board limits} {cells other : Nat → Site} {size total : Nat}
    (digits : Upward board cells size total) (same : ∀ i < size, other i = cells (size - 1 - i)) :
    Downward board other size total :=
  ⟨digits.1, fun i less => by rw [same i less]; exact digits.2 _ (by omega)⟩

/-! ### Tracks that show one number -/

/-- The track shows this number and no other. -/
def Only (board : Board limits) (track : Track limits) (total : Nat) : Prop :=
  ∀ n, track.Shows board [decimal n] ↔ n = total

theorem only_of_text {origin first second step backward} {board : Board limits} {total size : Nat}
    (positive : 0 < size) (bound : total < 10 ^ size)
    (spells : (digitTrack origin first second step backward).Text board 0
      (if backward then (digitsOf total size).reverse else digitsOf total size)) :
    Only board (digitTrack origin first second step backward) total := by
  intro n
  refine Iff.trans ⟨fun shows => ?_, fun shows => shows 0 (Nat.zero_le _)⟩ (shows_iff positive bound spells n)
  intro value inside
  match value with
  | 0 => exact shows
  | 1 => rfl
  | _ + 2 => exact absurd inside (by simp)

theorem Upward.only {origin first second step} {board : Board limits} {cells : Nat → Site} {total size : Nat}
    (digits : Upward board cells size total) (positive : 0 < size) (blank : board.ink (cells size) = none)
    (sites : ∀ i, (digitTrack origin first second step false).site board.pos 0 i = cells i) :
    Only board (digitTrack origin first second step false) total := by
  refine only_of_text positive digits.1 fun i within => ?_
  rw [sites]
  simp only [digitsOf, Bool.false_eq_true, ite_false, List.length_map, List.length_range] at within ⊢
  by_cases less : i < size
  · rw [digits.2 i less]; simp [less]
  · obtain rfl : i = size := by omega
    rw [blank]; simp

theorem Downward.only {origin first second step} {board : Board limits} {cells : Nat → Site} {total size : Nat}
    (digits : Downward board cells size total) (positive : 0 < size) (blank : board.ink (cells size) = none)
    (sites : ∀ i, (digitTrack origin first second step true).site board.pos 0 i = cells i) :
    Only board (digitTrack origin first second step true) total := by
  refine only_of_text positive digits.1 fun i within => ?_
  rw [sites]
  simp only [digitsOf, ite_true, List.length_reverse, List.length_map, List.length_range] at within ⊢
  by_cases less : i < size
  · rw [digits.2 i less, List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    rfl
  · obtain rfl : i = size := by omega
    rw [blank]; simp

/-- One track for each number of the answer. -/
def tracks (list : List (Track limits)) : AnswerLayout limits := fun value => list[value]?

/-- The board shows this answer of a task and no other. -/
def Shown (tag : Suite.Tag) (layout : AnswerLayout limits) (board : Board limits) (answer : Suite.Answer tag) :
    Prop :=
  ∀ other, layout.Shows ((reply tag other).map write) board ↔ other = answer

/-- The numbers of an answer, when it is made of numbers. -/
structure Numbers (tag : Suite.Tag) where
  list : Suite.Answer tag → List Nat
  count : Nat
  counted : ∀ answer, (list answer).length = count
  replies : ∀ answer, reply tag answer = (list answer).map number
  determines : ∀ {first second}, list first = list second → first = second

/-- An answer of several numbers is shown when each number is the only one on its track. -/
theorem Numbers.shown {tag : Suite.Tag} (numbers : Numbers tag) {list : List (Track limits)}
    {board : Board limits} {answer : Suite.Answer tag} (count : list.length = numbers.count)
    (each : ∀ (value : Nat) (track : Track limits) (n : Nat), list[value]? = some track → (numbers.list answer)[value]? = some n →
      Only board track n) : Shown tag (tracks list) board answer := by
  intro other
  have lengths := numbers.counted other
  have length := numbers.counted answer
  rw [numbers.replies]
  constructor
  · intro shows
    refine numbers.determines (List.ext_getElem? fun value => ?_)
    by_cases inside : value < numbers.count
    · have here := shows value (by simp; omega)
      have track := List.getElem?_eq_getElem (l := list) (i := value) (by omega)
      have written := List.getElem?_eq_getElem (l := numbers.list other) (i := value) (by omega)
      have wanted := List.getElem?_eq_getElem (l := numbers.list answer) (i := value) (by omega)
      simp only [tracks, track, List.getD_eq_getElem?_getD, List.getElem?_map, written, Option.map_some,
        Option.getD_some] at here
      rw [written, wanted, (each _ _ _ track wanted _).mp here]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl value inside
    simp only [List.length_map] at inside
    by_cases less : value < numbers.count
    · have track := List.getElem?_eq_getElem (l := list) (i := value) (by omega)
      have wanted := List.getElem?_eq_getElem (l := numbers.list other) (i := value) (by omega)
      simp only [tracks, track, List.getD_eq_getElem?_getD, List.getElem?_map, wanted, Option.map_some,
        Option.getD_some]
      exact (each _ _ _ track wanted _).mpr rfl
    · simp only [tracks, List.getElem?_eq_none (show list.length ≤ value by omega), List.length_map]
      omega

/-! ### Notations of the answers -/

/-- The trial search leaves one of two marks when it finds a divisor, and both say no. -/
def workedTruth : Notation limits Bool where
  writes value words := match value with
    | true => words = [[InkFactors.outcomeGlyph 0]]
    | false => words = [[InkFactors.outcomeGlyph 2]] ∨ words = [[InkFactors.outcomeGlyph 3]]
  writable value := match value with
    | true => ⟨_, rfl⟩
    | false => ⟨_, .inl rfl⟩
  readable {first second words} one other := by
    cases first <;> cases second <;> first
      | rfl
      | (rcases one with rfl | rfl <;> exact absurd other (by decide))
      | (rcases other with rfl | rfl <;> exact absurd one (by decide))

/-- Truth has a second notation, and every other kind has only its home notation. -/
def Style : Kind → Type
  | .truth => Bool
  | _ => Unit

def homeStyle : (kind : Kind) → Style kind
  | .truth => false
  | .number | .places | .order | .expression => ()

def style : (kind : Kind) → Style kind → Notation limits (Value kind)
  | .truth, true => workedTruth
  | .truth, false => home .truth
  | .number, _ => home .number
  | .places, _ => home .places
  | .order, _ => home .order
  | .expression, _ => home .expression

theorem style_home (kind : Kind) : style kind (homeStyle kind) = home kind := by cases kind <;> rfl

/-- Primality is answered with the search's own marks, and everything else at home. -/
def answered : Suite.Tag → (kind : Kind) → Style kind
  | .isPrime, .truth => true
  | _, kind => homeStyle kind

/-- The program that does a task, how its answer is read, and that it always leaves a correct answer
there and no other. -/
structure Answered (tag : Suite.Tag) where
  program : Code limits
  layout : AnswerLayout limits
  solves : ∀ input, ∃ output trace answer,
    (machine limits).run program (Joint.display tag input) (output, true) trace ∧
      (Suite.tasks tag).accepts input answer ∧
      (∃ written, Spells (fun kind => style kind (answered tag kind)) (reply tag answer) written ∧
        layout.Shows written output) ∧
      ∀ other written, Spells (fun kind => style kind (answered tag kind)) (reply tag other) written →
        layout.Shows written output → other = answer

/-- What is shown in the home notations. -/
theorem Shown.gives {tag : Suite.Tag} {layout : AnswerLayout limits} {output : Board limits}
    {answer : Suite.Answer tag} (athome : answered tag = homeStyle) (shown : Shown tag layout output answer) :
    (∃ written, Spells (fun kind => style kind (answered tag kind)) (reply tag answer) written ∧
        layout.Shows written output) ∧
      ∀ other written, Spells (fun kind => style kind (answered tag kind)) (reply tag other) written →
        layout.Shows written output → other = answer := by
  have same : (fun kind => style kind (answered tag kind)) = home := by
    rw [athome]; exact funext style_home
  rw [same]
  refine ⟨⟨_, spells_home.mpr rfl, (shown answer).mpr rfl⟩, fun other written spelled shows => ?_⟩
  cases spells_home.mp spelled
  exact (shown other).mp shows

/-- The written procedure of the suite, when its checked reader finds only what is on the track. -/
def Answered.reading (tag : Suite.Tag) (athome : answered tag = homeStyle) (layout : AnswerLayout limits)
    (shows : ∀ {output answer}, Joint.readout tag output = some answer → Shown tag layout output answer) :
    Answered tag where
  program := Joint.program tag
  layout := layout
  solves input := by
    obtain ⟨output, trace, ran, answer, found, correct⟩ := Joint.program_runs tag input
    exact ⟨output, trace, answer, ran, correct, (shows found).gives athome⟩

def single (tag : Suite.Tag) (number : Suite.Answer tag → Nat)
    (replies : ∀ answer, reply tag answer = [number answer].map InkSuite.number)
    (determines : ∀ {first second}, number first = number second → first = second) : Numbers tag where
  list answer := [number answer]
  count := 1
  counted _ := rfl
  replies := replies
  determines same := determines (List.cons.inj same).1

theorem single_shown {tag : Suite.Tag} {number : Suite.Answer tag → Nat}
    {replies : ∀ answer, reply tag answer = [number answer].map InkSuite.number}
    {determines : ∀ {first second}, number first = number second → first = second} {track : Track limits} {board : Board limits}
    {answer : Suite.Answer tag} (only : Only board track (number answer)) :
    Shown tag (tracks [track]) board answer :=
  (single tag number replies determines).shown rfl fun value _ _ here wanted => by
    match value with
    | 0 => cases here; cases wanted; exact only
    | _ + 1 => cases here

/-! ### Readers that go up from the units -/

theorem guard_some {condition : Prop} [Decidable condition] {value : Unit}
    (passed : (guard condition : Option Unit) = some value) : condition := by
  simp only [guard] at passed
  split at passed
  · assumption
  · cases passed

theorem sheet_digits (board : Board limits) (row : Int) (last : Option (Glyph limits) → Option Nat)
    (zero : ∀ mark total, last mark = some total → total = 0) (width : Nat) :
    ∀ (x : Int) (total : Nat), outputValueWith row last board x width = some total →
      Upward board (fun i => (x + (i : Int), -1)) width total ∧
        board.ink (x + (width : Int), -1) = none := by
  induction width with
  | zero =>
    intro x total found
    unfold outputValueWith at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, _, clear, found⟩ := found
    obtain rfl := zero _ _ found
    have clear := guard_some clear
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at clear
    exact ⟨.nil _ _, by simpa [InkDecimal.read] using clear.2⟩
  | succ width ih =>
    intro x total found
    unfold outputValueWith at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, _, _, _, _, digit, digitRead, _, valid, higher, rest, same⟩ := found
    obtain ⟨digits, blank⟩ := ih (x + 1) higher rest
    have small : digit.val < 10 := by have := guard_some valid; simp at this; omega
    obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
    refine ⟨.cons (by simpa [InkDecimal.read] using digitRead) small
      (digits.along fun i => Prod.ext (by simp only []; omega) rfl), ?_⟩
    rw [← blank, show x + ((width + 1 : Nat) : Int) = x + 1 + (width : Int) by omega]

def subtract : Answered .subtract :=
  .reading .subtract (funext fun kind => by cases kind <;> rfl)
    (tracks [digitTrack (.edge, .cursor) (0, -1) (1, -1) (1, 0) false]) fun {output answer} => by
    revert answer
    suffices ∀ answer : Nat, InkSubtract.readout output = some answer → Shown .subtract _ output answer from fun {answer} => this answer
    intro answer found
    unfold InkSubtract.readout at found
    by_cases exited : output.pos.2 = 0 ∧ 0 < output.pos.1
    case neg => rw [ite_eq_right exited] at found; cases found
    rw [ite_eq_left exited] at found
    obtain ⟨digits, blank⟩ := sheet_digits output (-2) InkSubtract.terminal (fun _ _ same => (Option.some.inj same).symm)
      _ 0 _ found
    refine single_shown (number := id) (replies := fun _ => rfl) (determines := id)
      (digits.only (by omega) blank fun i => ?_)
    cases i <;> simp [Track.site, digitTrack, Origin.start, exited.1] <;> omega

def placeValue : Answered .placeValue :=
  .reading .placeValue (funext fun kind => by cases kind <;> rfl)
    (tracks [digitTrack (.edge, .edge) (0, 8) (1, 8) (1, 0) false]) fun {output answer} => by
    revert answer
    suffices ∀ answer : Nat, InkPlaces.readPlace output = some answer → Shown .placeValue _ output answer from fun {answer} => this answer
    intro answer found
    unfold InkPlaces.readPlace InkPlaces.readDigits at found
    by_cases exited : output.pos.2 = 4 ∧ 0 < output.pos.1 ∧ read output (-1) 8 = none
    case neg => rw [ite_eq_right exited] at found; cases found
    rw [ite_eq_left exited] at found
    split at found
    case isFalse => cases found
    next blank =>
    have spans (width : Nat) : ∀ (x : Int) (total : Nat), InkPlaces.readSpan output 8 x width = some total →
        Upward output (fun i => (x + (i : Int), 8)) width total := by
      induction width with
      | zero => intro x total found; cases found; exact .nil _ _
      | succ width ih =>
        intro x total found
        unfold InkPlaces.readSpan at found
        simp only [bind, Option.bind_eq_some_iff] at found
        obtain ⟨digit, digitRead, _, valid, higher, rest, same⟩ := found
        obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
        exact .cons (by simpa [InkDecimal.read] using digitRead) (guard_some valid)
          ((ih _ _ rest).along fun i => Prod.ext (by simp only []; omega) rfl)
    refine single_shown (number := id) (replies := fun _ => rfl) (determines := id)
      ((spans _ 0 _ found).only (by omega) blank fun i => ?_)
    cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

def gcd : Answered .gcd :=
  .reading .gcd (funext fun kind => by cases kind <;> rfl)
    (tracks [digitTrack (.edge, .cursor) (-2, 0) (-3, 0) (-1, 0) true]) fun {output answer} => by
    revert answer
    suffices ∀ answer : Nat, InkGcd.readout output = some answer → Shown .gcd _ output answer from fun {answer} => this answer
    intro answer found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    unfold InkGcd.readDigitsResult at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨_, positive, _, blank, found⟩ := found
    have positive := guard_some positive
    have blank := guard_some blank
    simp only [Option.isNone_iff_eq_none] at blank
    have rows (width : Nat) : ∀ (x : Int) (total : Nat),
        InkGcd.readDigits output x output.pos.2 width = some total →
        Upward output (fun i => (x + (i : Int), output.pos.2)) width total := by
      induction width with
      | zero => intro x total found; cases found; exact .nil _ _
      | succ width ih =>
        intro x total found
        unfold InkGcd.readDigits at found
        simp only [bind, Option.bind_eq_some_iff] at found
        obtain ⟨digit, digitRead, _, valid, higher, rest, same⟩ := found
        obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
        exact .cons (by simpa [InkDecimal.read] using digitRead) (guard_some valid)
          ((ih _ _ rest).along fun i => Prod.ext (by simp only []; omega) rfl)
    have turned := (rows _ _ _ found).turn (other := fun i => (-2 - (i : Int), output.pos.2))
      fun i less => Prod.ext (by simp only []; omega) rfl
    refine single_shown (number := id) (replies := fun _ => rfl) (determines := id)
      (turned.only positive ?_ fun i => ?_)
    · rw [show -2 - (output.pos.1.toNat : Int) = -(output.pos.1.toNat : Int) - 2 by omega]; exact blank
    · cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

def lcm : Answered .lcm :=
  .reading .lcm (funext fun kind => by cases kind <;> rfl)
    (InkLcmWorksheet.answer) fun {output answer} found => by
    have gives := InkLcmWorksheet.gives_of_readout (board := output) (total := answer) found
    intro other
    constructor
    · exact gives.2 other [[decimal other]] ⟨rfl, trivial⟩
    · rintro rfl
      obtain ⟨written, spelled, shows⟩ := gives.1
      cases spelled_single spelled
      exact shows

theorem multiply_digits {board : Board limits} {total : Nat} (found : InkMultiply.readout board = some total) :
    Only board (digitTrack (.edge, .cursor) (0, -3) (2, -3) (2, 0) false) total ∧
      0 < board.pos.2 ∧ board.pos.2 % 7 = 0 := by
  unfold InkMultiply.readout at found
  split at found
  case isFalse => cases found
  next exited =>
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, _, _, _, found⟩ := found
  have rows (width : Nat) : ∀ (x : Int) (total : Nat),
      InkMultiply.readDigits board (board.pos.2 - 3) x width = some total →
      Upward board (fun i => (x + 2 * (i : Int), board.pos.2 - 3)) width total ∧
        board.ink (x + 2 * (width : Int), board.pos.2 - 3) = none := by
    induction width with
    | zero =>
      intro x total found
      unfold InkMultiply.readDigits at found
      split at found
      · next blank => cases found; exact ⟨.nil _ _, by simpa [InkDecimal.read] using blank⟩
      · cases found
    | succ width ih =>
      intro x total found
      unfold InkMultiply.readDigits at found
      simp only [bind, Option.bind_eq_some_iff] at found
      obtain ⟨digit, digitRead, _, valid, higher, rest, same⟩ := found
      obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
      obtain ⟨digits, blank⟩ := ih _ _ rest
      refine ⟨.cons (by simpa [InkDecimal.read] using digitRead) (guard_some valid)
        (digits.along fun i => Prod.ext (by simp only []; omega) rfl), ?_⟩
      rw [← blank, show x + 2 * ((width + 1 : Nat) : Int) = x + 2 + 2 * (width : Int) by omega]
  obtain ⟨digits, blank⟩ := rows _ _ _ found
  refine ⟨digits.only (by omega) blank fun i => ?_, exited.2.2.1, exited.2.2.2.1⟩
  cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

def multiply : Answered .multiply :=
  .reading .multiply (funext fun kind => by cases kind <;> rfl)
    (tracks [digitTrack (.edge, .cursor) (0, -3) (2, -3) (2, 0) false]) fun found => single_shown (number := id) (replies := fun _ => rfl) (determines := id) (multiply_digits found).1

/-- A fraction answer is its numerator and its denominator. -/
theorem fraction_determined {first second : FractionForm}
    (same : [first.num, first.den] = [second.num, second.den]) : first = second := by
  cases first; cases second
  cases (List.cons.inj same).1
  cases (List.cons.inj (List.cons.inj same).2).1
  rfl

theorem pair_only {board : Board limits} {first second : Track limits} {a b : Nat}
    (one : Only board first a) (two : Only board second b) (value : Nat) (track : Track limits) (n : Nat)
    (here : [first, second][value]? = some track) (wanted : [a, b][value]? = some n) : Only board track n := by
  match value with
  | 0 => cases here; cases wanted; exact one
  | 1 => cases here; cases wanted; exact two
  | _ + 2 => simp at here

def mixedToImproper : Answered .mixedToImproper :=
  .reading .mixedToImproper (funext fun kind => by cases kind <;> rfl)
    (tracks [digitTrack (.edge, .cursor) (0, -3) (2, -3) (2, 0) false,
    digitTrack (.edge, .edge) (0, 0) (0, 7) (0, 7) false]) fun {output answer} => by
    revert answer
    suffices ∀ answer : FractionForm, InkMixed.readout output = some answer → Shown .mixedToImproper _ output answer from fun {answer} => this answer
    intro answer found
    unfold InkMixed.readout at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨num, numRead, den, denRead, found⟩ := found
    split at found
    case isFalse => cases found
    cases found
    obtain ⟨numerator, high, grid⟩ := multiply_digits numRead
    have rows (count : Nat) : ∀ (j : Nat) (total : Nat), InkMixed.readHeader output j count = some total →
        Upward output (fun i => (0, 7 * ((j + i : Nat) : Int))) count total ∧
          output.ink (0, 7 * ((j + count : Nat) : Int)) = none := by
      induction count with
      | zero =>
        intro j total found
        unfold InkMixed.readHeader at found
        split at found
        · next blank => cases found; exact ⟨.nil _ _, blank⟩
        · cases found
      | succ count ih =>
        intro j total found
        unfold InkMixed.readHeader at found
        simp only [bind, Option.bind_eq_some_iff] at found
        obtain ⟨digit, digitRead, _, valid, higher, rest, same⟩ := found
        obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
        obtain ⟨digits, blank⟩ := ih _ _ rest
        refine ⟨.cons digitRead (guard_some valid) (digits.along fun i => Prod.ext rfl (by simp only []; omega)), ?_⟩
        rw [← blank, show j + (count + 1) = j + 1 + count by omega]
    obtain ⟨digits, blank⟩ := rows _ _ _ denRead
    refine Numbers.shown (tag := .mixedToImproper) ⟨fun answer => [answer.num, answer.den], 2, fun _ => rfl,
      fun _ => rfl, fraction_determined⟩ rfl (pair_only numerator (digits.only (by omega) blank fun i => ?_))
    cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

/-! ### Readers that go down from the highest digit -/

theorem rows_down {board : Board limits} (fuel : Nat) : ∀ (x y : Int) (upper lower : Nat) (result : Nat × Nat),
    InkReduction.parseRows board x y upper lower fuel = some result →
    ∃ size top bottom, Downward board (fun i => (x - (i : Int), y + 1)) size top ∧
      Downward board (fun i => (x - (i : Int), y)) size bottom ∧
      board.ink (x - (size : Int), y + 1) = none ∧ board.ink (x - (size : Int), y) = none ∧
      result = (upper * 10 ^ size + top, lower * 10 ^ size + bottom) := by
  induction fuel with
  | zero => intro x y upper lower result found; cases found
  | succ fuel ih =>
    intro x y upper lower result found
    unfold InkReduction.parseRows at found
    split at found
    · next one two =>
      cases found
      exact ⟨0, 0, 0, .nil _ _, .nil _ _, by simpa [InkDecimal.read] using one,
        by simpa [InkDecimal.read] using two, by simp⟩
    · next a b one two =>
      split at found
      case isFalse => cases found
      next small =>
      obtain ⟨size, top, bottom, high, low, blank, blankLow, rfl⟩ := ih _ _ _ _ _ found
      refine ⟨size + 1, _, _, .cons (by simpa [InkDecimal.read] using one) small.1
          (high.along fun i => Prod.ext (by simp only []; omega) rfl),
        .cons (by simpa [InkDecimal.read] using two) small.2
          (low.along fun i => Prod.ext (by simp only []; omega) rfl), ?_, ?_, ?_⟩
      · rw [← blank, show x - ((size + 1 : Nat) : Int) = x - 1 - (size : Int) by omega]
      · rw [← blankLow, show x - ((size + 1 : Nat) : Int) = x - 1 - (size : Int) by omega]
      · refine Prod.ext ?_ ?_ <;> simp only [Nat.pow_succ, Nat.add_mul] <;> grind
    · cases found

/-- A reduced fraction stands to the left of the cursor, the denominator on the cursor's row and
the numerator above it. -/
def fractionTracks : AnswerLayout limits :=
  tracks [digitTrack (.cursor, .cursor) (-1, 1) (-2, 1) (-1, 0) true,
    digitTrack (.cursor, .cursor) (-1, 0) (-2, 0) (-1, 0) true]

theorem fraction_only {board : Board limits} {answer : FractionForm}
    (found : InkReduction.readReduced board = some answer) (value : Nat) (track : Track limits) (n : Nat)
    (here : [digitTrack (.cursor, .cursor) (-1, 1) (-2, 1) (-1, 0) true,
      digitTrack (.cursor, .cursor) (-1, 0) (-2, 0) (-1, 0) true][value]? = some track)
    (wanted : [answer.num, answer.den][value]? = some n) : Only board track n := by
  unfold InkReduction.readReduced at found
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, _, ⟨upper, lower⟩, rows, found⟩ := found
  split at found
  case isFalse => cases found
  next nonzero =>
  cases found
  replace rows : InkReduction.parseRows board (board.pos.1 - 1) board.pos.2 0 0 _ = some (upper, lower) := rows
  obtain ⟨size, top, bottom, high, low, blank, blankLow, same⟩ := rows_down _ _ _ _ _ _ rows
  simp only [Nat.zero_mul, Nat.zero_add] at same
  cases same
  have positive : 0 < size := by
    rcases size with _ | size
    · have := low.1; simp only [Nat.pow_zero] at this; omega
    · omega
  refine pair_only (high.only positive blank fun i => ?_) (low.only positive blankLow fun i => ?_) _ _ _ here wanted
  all_goals cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

def reduceFraction : Answered .reduceFraction :=
  .reading .reduceFraction (funext fun kind => by cases kind <;> rfl)
    (fractionTracks) fun found => Numbers.shown (tag := .reduceFraction) ⟨fun answer => [answer.num, answer.den], 2, fun _ => rfl,
    fun _ => rfl, fraction_determined⟩ rfl (fraction_only found)

def decimalToFraction : Answered .decimalToFraction :=
  .reading .decimalToFraction (funext fun kind => by cases kind <;> rfl)
    (fractionTracks) fun found => Numbers.shown (tag := .decimalToFraction) ⟨fun answer => [answer.num, answer.den], 2,
    fun _ => rfl, fun _ => rfl, fraction_determined⟩ rfl (fraction_only found)

def addFraction : Answered .addFraction :=
  .reading .addFraction (funext fun kind => by cases kind <;> rfl)
    (fractionTracks) fun found => Numbers.shown (tag := .addFraction) ⟨fun answer => [answer.num, answer.den], 2, fun _ => rfl,
    fun _ => rfl, fraction_determined⟩ rfl (fraction_only found)

def subtractFraction : Answered .subtractFraction :=
  .reading .subtractFraction (funext fun kind => by cases kind <;> rfl)
    (fractionTracks) fun found => Numbers.shown (tag := .subtractFraction) ⟨fun answer => [answer.num, answer.den], 2,
    fun _ => rfl, fun _ => rfl, fraction_determined⟩ rfl (fraction_only found)

def multiplyFractionWhole : Answered .multiplyFractionWhole :=
  .reading .multiplyFractionWhole (funext fun kind => by cases kind <;> rfl)
    (fractionTracks) fun found => Numbers.shown (tag := .multiplyFractionWhole) ⟨fun answer => [answer.num, answer.den], 2,
    fun _ => rfl, fun _ => rfl, fraction_determined⟩ rfl (fraction_only found)

def evalExpr : Answered .evalExpr :=
  .reading .evalExpr (funext fun kind => by cases kind <;> rfl)
    (tracks [digitTrack (.cursor, .edge) (-1, 2) (-2, 2) (-1, 0) true]) fun {output answer} => by
    revert answer
    suffices ∀ answer : Nat, InkExpr.readout output = some answer → Shown .evalExpr _ output answer from fun {answer} => this answer
    intro answer found
    unfold InkExpr.readout at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, _, _, _, seen, found⟩ := found
    have seen := guard_some seen
    have rows (fuel : Nat) : ∀ (x : Int) (acc result : Nat), InkExpr.readBackward output x acc fuel = some result →
        ∃ size total, Downward output (fun i => (x - (i : Int), 2)) size total ∧
          output.ink (x - (size : Int), 2) = none ∧ result = acc * 10 ^ size + total := by
      induction fuel with
      | zero => intro x acc result found; cases found
      | succ fuel ih =>
        intro x acc result found
        unfold InkExpr.readBackward at found
        split at found
        · next blank => cases found; exact ⟨0, 0, .nil _ _, by simpa using blank, by simp⟩
        · next digit digitRead =>
          split at found
          case isFalse => cases found
          next small =>
          obtain ⟨size, total, digits, blank, rfl⟩ := ih _ _ _ found
          refine ⟨size + 1, _, .cons (by simpa using digitRead) small
            (digits.along fun i => Prod.ext (by simp only []; omega) rfl), ?_, ?_⟩
          · rw [← blank, show x - ((size + 1 : Nat) : Int) = x - 1 - (size : Int) by omega]
          · simp only [Nat.pow_succ, Nat.add_mul]; grind
    obtain ⟨size, total, digits, blank, rfl⟩ := rows _ _ _ _ found
    have positive : 0 < size := by
      rcases size with _ | size
      · rw [show output.pos.1 - 1 - ((0 : Nat) : Int) = output.pos.1 - 1 by omega] at blank
        rw [blank] at seen; cases seen
      · omega
    refine single_shown (number := id) (replies := fun _ => rfl) (determines := id) ?_
    simp only [id, Nat.zero_mul, Nat.zero_add]
    refine digits.only positive blank fun i => ?_
    cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

/-! ### Division -/

theorem division_row {board : Board limits} (exact : Bool) (y direction : Int) (fuel : Nat) :
    ∀ (x : Int) (total : Nat), InkDivide.readRow exact board x y direction fuel = some total →
    ∃ size, Upward board (fun i => (x + (i : Int) * direction, y)) size total ∧
      board.ink (x + (size : Int) * direction, y) = none := by
  induction fuel with
  | zero =>
    intro x total found
    unfold InkDivide.readRow at found
    split at found
    · next blank => cases found; exact ⟨0, .nil _ _, by simpa [InkDecimal.read] using blank⟩
    · cases found
  | succ fuel ih =>
    intro x total found
    unfold InkDivide.readRow at found
    split at found
    · next blank =>
      split at found
      · cases found
      · cases found; exact ⟨0, .nil _ _, by simpa [InkDecimal.read] using blank⟩
    · next digit digitRead =>
      split at found
      case isFalse => cases found
      next small =>
      obtain ⟨higher, rest, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨size, digits, blank⟩ := ih _ _ rest
      refine ⟨size + 1, .cons (by simpa [InkDecimal.read] using digitRead) small
        (digits.along fun i => Prod.ext (by simp only [Int.natCast_add, Int.add_mul]; omega) rfl), ?_⟩
      rw [← blank]
      refine congrArg board.ink (Prod.ext ?_ rfl)
      simp only [Int.natCast_add, Int.add_mul]; omega

theorem Upward.present {board : Board limits} {cells : Nat → Site} {size : Nat}
    (blank : board.ink (cells size) = none) (seen : (board.ink (cells 0)).isSome) : 0 < size := by
  rcases size with _ | size
  · rw [blank] at seen; cases seen
  · omega

def quotientTrack : Track limits := digitTrack (.edge, .cursor) (-2, 1) (-3, 1) (-1, 0) false
def remainderTrack : Track limits := digitTrack (.edge, .cursor) (0, 0) (1, 0) (1, 0) false

theorem division_only {board : Board limits} {quotient remainder : Nat}
    (found : InkDivide.readout board = some (quotient, remainder)) :
    Only board quotientTrack quotient ∧ Only board remainderTrack remainder := by
  unfold InkDivide.readout at found
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, _, _, seenQ, _, seenR, q, qRead, r, rRead, same⟩ := found
  cases same
  have seenQ := guard_some seenQ
  have seenR := guard_some seenR
  obtain ⟨size, digits, blank⟩ := division_row _ _ _ _ _ _ qRead
  obtain ⟨sizeR, digitsR, blankR⟩ := division_row _ _ _ _ _ _ rRead
  constructor
  · refine digits.only (Upward.present (cells := fun i => (-2 + (i : Int) * -1, board.pos.2 + 1)) blank
      (by simpa [InkDecimal.read] using seenQ)) blank fun i => ?_
    cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega
  · refine digitsR.only (Upward.present (cells := fun i => (0 + (i : Int) * 1, board.pos.2)) blankR
      (by simpa [InkDecimal.read] using seenR)) blankR fun i => ?_
    cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega

def divmod : Answered .divmod :=
  .reading .divmod (funext fun kind => by cases kind <;> rfl)
    (tracks [quotientTrack, remainderTrack]) fun {output answer} found => by
    obtain ⟨quotient, remainder⟩ := answer
    obtain ⟨one, two⟩ := division_only (board := output) (quotient := quotient) (remainder := remainder) found
    exact Numbers.shown (tag := .divmod) ⟨fun answer => [answer.1, answer.2], 2, fun _ => rfl, fun _ => rfl,
      fun same => Prod.ext (List.cons.inj same).1 (List.cons.inj (List.cons.inj same).2).1⟩ rfl (pair_only one two)

def improperToMixed : Answered .improperToMixed :=
  .reading .improperToMixed (funext fun kind => by cases kind <;> rfl)
    (tracks [quotientTrack, remainderTrack, digitTrack (.edge, .cursor) (0, -2) (1, -2) (1, 0) false]) fun {output answer} => by
    revert answer
    suffices ∀ answer : MixedForm, InkDivide.readoutMixed output = some answer → Shown .improperToMixed _ output answer from fun {answer} => this answer
    intro answer found
    unfold InkDivide.readoutMixed at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨⟨whole, rem⟩, divided, den, denRead, found⟩ := found
    split at found
    case isFalse => cases found
    next valid =>
    cases found
    obtain ⟨one, two⟩ := division_only divided
    obtain ⟨size, digits, blank⟩ := division_row _ _ _ _ _ _ denRead
    have positive : 0 < size := by
      rcases size with _ | size
      · have := digits.1; simp only [Nat.pow_zero] at this; omega
      · omega
    have three : Only output (digitTrack (.edge, .cursor) (0, -2) (1, -2) (1, 0) false) den := by
      refine digits.only positive blank fun i => ?_
      cases i <;> simp [Track.site, digitTrack, Origin.start] <;> omega
    refine Numbers.shown (tag := .improperToMixed) ⟨fun answer => [answer.whole, answer.rem, answer.den], 3,
      fun _ => rfl, fun _ => rfl, ?_⟩ rfl fun value track n here wanted => ?_
    · intro first second same
      cases first; cases second
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      rfl
    · match value with
      | 0 => cases here; cases wanted; exact one
      | 1 => cases here; cases wanted; exact two
      | 2 => cases here; cases wanted; exact three
      | _ + 3 => simp at here

/-! ### Answers that are not all numbers -/

/-- A single word, from its first cell to the first blank. -/
def wordTrack (origin : Origin × Origin) (first second step : Site) : Track limits :=
  ⟨origin, first, second, step, none, false, none, none⟩

theorem word_shows {origin first second step} {board : Board limits} {text : List (Glyph limits)}
    (along : (wordTrack origin first second step).Text board 0 text) (word : List (Glyph limits)) :
    (wordTrack origin first second step).Shows board [word] ↔ word = text := by
  refine Track.shows_single.trans ⟨?_, ?_⟩
  · rintro ⟨⟨other, read, _, _, padded⟩, _⟩
    cases read.unique along
    simpa [wordTrack, padding] using padded.symm
  · rintro rfl
    exact ⟨⟨_, along, 0, 0, by simp [wordTrack, padding]⟩, fun impossible => absurd rfl impossible⟩

theorem mark_shows {origin first second step} {board : Board limits} {mark : Glyph limits}
    (written : board.ink ((wordTrack origin first second step).site board.pos 0 0) = some mark)
    (blank : board.ink ((wordTrack origin first second step).site board.pos 0 1) = none) (word : List (Glyph limits)) :
    (wordTrack origin first second step).Shows board [word] ↔ word = [mark] := by
  refine word_shows (fun place within => ?_) word
  match place with
  | 0 => exact written
  | 1 => exact blank
  | _ + 2 => simp at within

theorem order_shown {tag : Suite.Tag} {origin first second step} {board : Board limits}
    {answer : Suite.Answer tag} (order : Suite.Answer tag → Ordering)
    (replies : ∀ answer, reply tag answer = [⟨.order, order answer⟩])
    (determines : ∀ {first second}, order first = order second → first = second)
    (written : board.ink ((wordTrack origin first second step).site board.pos 0 0) = some (orderMark (order answer)))
    (blank : board.ink ((wordTrack origin first second step).site board.pos 0 1) = none) :
    Shown tag (tracks [wordTrack origin first second step]) board answer := by
  intro other
  rw [replies]
  have marks := mark_shows written blank [orderMark (order other)]
  constructor
  · intro shows
    have same := marks.mp (shows 0 (Nat.zero_le _))
    exact determines (write_injective .order (first := order other) (second := order answer)
      (congrArg (fun word => [word]) same))
  · rintro rfl value inside
    match value with
    | 0 => exact marks.mpr rfl
    | 1 => rfl
    | _ + 2 => exact absurd inside (by simp)

theorem add_track {board : Board limits} {total : Nat} (found : InkDecimal.readout board = some total)
    (margin : InkDecimal.read board (-1) (-1) = none) (other : Nat) :
    (tracks [digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true]).Shows [[decimal other]] board ↔
      other = total := by
  have gives := InkAdditionWorksheet.gives_of_readout () found margin
  have same : (tracks [digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true] : AnswerLayout limits) =
      InkAdditionWorksheet.answer := by
    funext value
    match value with
    | 0 => rfl
    | _ + 1 => rfl
  rw [same]
  constructor
  · exact gives.2 other [[decimal other]] ⟨rfl, trivial⟩
  · rintro rfl
    obtain ⟨written, spelled, shows⟩ := gives.1
    cases spelled_single spelled
    exact shows

def add : Answered .add where
  program := Joint.program .add
  layout := tracks [digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true]
  solves input := by
    obtain ⟨output, trace, ran, found, margin⟩ := addition_keeps_margin input
    refine ⟨output, trace, input.1 + input.2, ⟨_, ran⟩, rfl, Shown.gives (funext fun kind => by cases kind <;> rfl) ?_⟩
    exact add_track found (margin _)

def roundToPlace : Answered .roundToPlace where
  program := Joint.program .roundToPlace
  layout := tracks [digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true]
  solves input := by
    obtain ⟨output, actions, answer, ran, found, correct, margin⟩ := InkRound.rounding_keeps_margin input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    refine ⟨output, trace, answer, ⟨fuel, ?_⟩, correct, Shown.gives (funext fun kind => by cases kind <;> rfl) ?_⟩
    · exact (Procedure.evaluate_forget ..).symm.trans (by rw [show Joint.program .roundToPlace = InkRound.roundProgram from rfl,
        show Joint.display .roundToPlace input = InkRound.displayRound input from rfl, evaluated]; rfl)
    · exact add_track found margin

theorem mark_order (order : Ordering) : some (glyph (by decide) (match order with
      | .lt => (0 : Fin 3)
      | .eq => 1
      | .gt => 2)) = some (orderMark order) := by cases order <;> rfl

/-- The verdict stands three rows below the units column, and the cell to its left is blank. -/
def verdictTrack : Track limits := wordTrack (.edge, .edge) (0, -3) (-1, -3) (-1, 0)

def compare : Answered .compare where
  program := Joint.program .compare
  layout := tracks [verdictTrack]
  solves input := by
    obtain ⟨ready, west, clear⟩ := InkSubtract.display_operands_ready input
    obtain ⟨output, actions, ⟨fuel, trace, evaluated⟩, found, margin⟩ := InkCompare.compare_rows_margin _ _ ready west clear
    have operands := decimalColumns_values input.1 input.2
    rw [operands.1, operands.2] at found
    refine ⟨output, trace, Ord.compare input.1 input.2, ⟨fuel, ?_⟩, ?_,
      Shown.gives (funext fun kind => by cases kind <;> rfl) ?_⟩
    · exact (Procedure.evaluate_forget ..).symm.trans (by rw [show Joint.program .compare = InkCompare.program from rfl,
        show Joint.display .compare input = InkSubtract.displayOperands input from rfl, evaluated]; rfl)
    · change compareCorrect input (if input.1 < input.2 then .lt else if input.1 = input.2 then .eq else .gt)
      by_cases less : input.1 < input.2
      · simp [less, compareCorrect]
      · by_cases equal : input.1 = input.2
        · simp [equal, compareCorrect]
        · simp only [less, equal, ite_false, compareCorrect]; omega
    · exact order_shown (tag := .compare) id (fun _ => rfl) id (((InkCompare.readout_mark found).trans (mark_order _))) margin

def compareDecimal : Answered .compareDecimal where
  program := Joint.program .compareDecimal
  layout := tracks [verdictTrack]
  solves input := by
    obtain ⟨output, actions, answer, ⟨fuel, trace, evaluated⟩, found, correct, margin⟩ :=
      InkCompareDecimal.solves_compareDecimal_with_margin input (Joint.display .compareDecimal input) rfl
        (fun _ _ => rfl)
    refine ⟨output, trace, answer, ⟨fuel, ?_⟩, correct, Shown.gives (funext fun kind => by cases kind <;> rfl) ?_⟩
    · exact (Procedure.evaluate_forget ..).symm.trans (by rw [show Joint.program .compareDecimal = InkCompareDecimal.program from rfl, evaluated]; rfl)
    · exact order_shown (tag := .compareDecimal) id (fun _ => rfl) id (((InkCompare.readout_mark found).trans (mark_order _))) margin

/-- A finished sweep and what follows it: the work after the sweep began where its cue was gone. -/
theorem sweep_ends {sensor : Sensor limits} {body rest : Code limits} (fuel : Nat) :
    ∀ {input output : Board limits} {trace},
      eval fuel (.sweep sensor body rest) input = some ((output, true), trace) →
      ∃ fuel middle tail, sees middle sensor = false ∧ eval fuel rest middle = some ((output, true), tail) := by
  induction fuel with
  | zero => intro _ _ _ ran; cases ran
  | succ fuel ih =>
    intro input output trace ran
    rw [eval] at ran
    split at ran
    · obtain ⟨⟨⟨middle, passed⟩, front⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases passed with
      | true =>
        obtain ⟨⟨last, tail⟩, following, same⟩ := Option.bind_eq_some_iff.mp ran
        cases same
        exact ih following
      | false => cases ran
    · next unseen =>
      simp only [bind, Option.bind_eq_some_iff] at ran
      obtain ⟨⟨last, tail⟩, following, same⟩ := ran
      cases same
      exact ⟨fuel, input, tail, by simpa using unseen, following⟩

theorem stopped {fuel : Nat} {middle output : Board limits} {trace}
    (ran : eval fuel .stop middle = some ((output, true), trace)) : middle = output := by
  cases fuel with
  | zero => cases ran
  | succ => cases ran; rfl

theorem fraction_mark {board : Board limits} {order : Ordering}
    (found : InkFractionCompare.readout board = some order) :
    sample board InkFractionOrder.currentOrder = some (orderMark order) := by
  unfold InkFractionCompare.readout at found
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, _, _, _, ⟨value, bound⟩, seen, found⟩ := found
  split at found
  case isFalse => cases found
  next valid =>
  rw [seen]
  have cases : value = 0 ∨ value = 1 ∨ value = 2 := by simp only at valid; omega
  rcases cases with rfl | rfl | rfl <;> cases found <;> rfl

def compareFraction : Answered .compareFraction where
  program := Joint.program .compareFraction
  layout := tracks [wordTrack (.cursor, .cursor) (0, -2) (0, -3) (0, -1)]
  solves input := by
    obtain ⟨output, trace, ran, answer, found, correct⟩ := Joint.program_runs .compareFraction input
    refine ⟨output, trace, answer, ran, correct, Shown.gives (funext fun kind => by cases kind <;> rfl) ?_⟩
    obtain ⟨fuel, evaluated⟩ := ran
    obtain ⟨_, _, _, _, compared⟩ := sweep_ends _ evaluated
    obtain ⟨_, _, _, unseen, over⟩ := sweep_ends _ compared
    cases stopped over
    refine order_shown (tag := .compareFraction) id (fun _ => rfl) id ?_ ?_
    · refine Eq.trans ?_ (fraction_mark found)
      simp [wordTrack, Track.site, Origin.start, sample, shift]
    · have blank : sample output InkFractionOrder.leftDigit = none := by simpa [sees] using unseen
      simpa [wordTrack, Track.site, Origin.start, sample, shift] using blank

theorem prime_mark {board : Board limits} {answer : Bool} (found : InkFactors.readPrime board = some answer) :
    ∃ mark, board.pos.1 = 0 ∧ InkDecimal.read board (-1) (board.pos.2 + 3) = some mark ∧
      workedTruth.writes answer [[mark]] := by
  unfold InkFactors.readPrime at found
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, left, mark, seen, found⟩ := found
  refine ⟨mark, (guard_some left).1, seen, ?_⟩
  split at found
  · next yes => cases found; rw [yes]; exact rfl
  · split at found
    · next no =>
      cases found
      rcases no with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · cases found

def isPrime : Answered .isPrime where
  program := Joint.program .isPrime
  layout := tracks [wordTrack (.edge, .cursor) (-1, 3) (-2, 0) (0, 0)]
  solves input := by
    obtain ⟨output, trace, ran, answer, found, correct⟩ := Joint.program_runs .isPrime input
    refine ⟨output, trace, answer, ran, correct, ?_⟩
    obtain ⟨fuel, evaluated⟩ := ran
    obtain ⟨_, _, _, unseen, over⟩ := sweep_ends _ evaluated
    cases stopped over
    obtain ⟨mark, left, seen, writes⟩ := prime_mark found
    have shows := mark_shows (origin := (.edge, .cursor)) (first := (-1, 3)) (second := (-2, 0)) (step := (0, 0))
      (board := output) (mark := mark)
      (by simpa [wordTrack, Track.site, Origin.start, InkDecimal.read] using seen)
      (by
        have blank : sample output InkDivide.unread = none := by simpa [sees] using unseen
        simpa [wordTrack, Track.site, Origin.start, sample, shift, left] using blank)
    have layout (word : List (Glyph limits)) : AnswerLayout.Shows (tracks [wordTrack (.edge, .cursor) (-1, 3) (-2, 0) (0, 0)])
        [[word]] output ↔ word = [mark] := by
      refine ⟨fun every => (shows word).mp (every 0 (Nat.zero_le _)), fun same value inside => ?_⟩
      match value with
      | 0 => exact (shows word).mpr same
      | 1 => rfl
      | _ + 2 => exact absurd inside (by simp)
    refine ⟨⟨[[[mark]]], ⟨writes, trivial⟩, (layout _).mpr rfl⟩, fun other written spelled given => ?_⟩
    match written, spelled with
    | [words], ⟨spelled, _⟩ =>
      have words_one : ∃ word, words = [word] := by
        cases other with
        | true => exact ⟨_, spelled⟩
        | false => rcases spelled with same | same <;> exact ⟨_, same⟩
      obtain ⟨word, rfl⟩ := words_one
      cases (layout word).mp given
      exact workedTruth.readable spelled writes

theorem digit_above (n e i : Nat) : InkMultiply.digitAt (n / 10 ^ e) i = InkMultiply.digitAt n (e + i) := by
  simp only [InkMultiply.digitAt, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem digit_below (n : Nat) {e i : Nat} (less : i < e) :
    InkMultiply.digitAt (n % 10 ^ e) i = InkMultiply.digitAt n i := by
  refine Fin.ext ?_
  have split : 10 ^ e = 10 ^ i * (10 * 10 ^ (e - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  simp only [InkMultiply.digitAt, units]
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

def fractionToDecimal : Answered .fractionToDecimal where
  program := InkDecimalSplit.program
  layout := tracks [digitTrack (.cursor, .edge) (-1, 7) (-2, 7) (-1, 0) true, wordTrack (.edge, .edge) (0, 8) (1, 8) (1, 0)]
  solves input := by
    obtain ⟨n, scale⟩ := input
    have power : scale.value = 10 ^ InkReduction.fractionalWidth scale := by cases scale <;> rfl
    have positive : 0 < InkReduction.fractionalWidth scale := by cases scale <;> decide
    generalize same : InkReduction.fractionalWidth scale = e at power positive
    obtain ⟨output, actions, ⟨fuel, trace, evaluated⟩, fits, pos, low, lowEnd, high, highEnd⟩ :=
      InkDecimalSplit.split_runs n e
    have bound : n % scale.value < scale.value := Nat.mod_lt _ (by rw [power]; exact Nat.pow_pos (by decide))
    refine ⟨output, trace, ⟨n / scale.value, scale, ⟨n % scale.value, bound⟩⟩, ⟨fuel, ?_⟩, ⟨rfl, ?_⟩,
      Shown.gives (funext fun kind => by cases kind <;> rfl) ?_⟩
    · refine (Procedure.evaluate_forget ..).symm.trans ?_
      rw [show Joint.display .fractionToDecimal (n, scale) = InkPlaces.displayColumns (decimalColumns n scale.value)
        from rfl, power, evaluated]
      rfl
    · exact Nat.div_add_mod' n scale.value
    · let length := (decimalColumns n (10 ^ e)).length
      change e < length at fits
      have small : n < 10 ^ length := by
        refine Nat.lt_of_lt_of_le (InkMultiply.width_bound n) (Nat.pow_le_pow_right (by decide) ?_)
        change _ ≤ (decimalColumns n (10 ^ e)).length
        rw [length_max]
        exact Nat.le_max_left _ _
      have whole : Only output (digitTrack (.cursor, .edge) (-1, 7) (-2, 7) (-1, 0) true) (n / scale.value) := by
        have digits : Downward output (fun i => ((length : Int) - 1 - (i : Int), 7)) (length - e) (n / scale.value) := by
          rw [power]
          refine ⟨Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show e + (length - e) = length by omega]; exact small),
            fun i less => ?_⟩
          have here := high (length - 1 - i) (by omega) (by change _ < length; omega)
          rw [show ((length - 1 - i : Nat) : Int) = (length : Int) - 1 - (i : Int) by omega] at here
          rw [here, digit_above, show e + (length - e - 1 - i) = length - 1 - i by omega]
        refine digits.only (by omega) ?_ fun i => ?_
        · rw [show (length : Int) - 1 - ((length - e : Nat) : Int) = (e : Int) - 1 by omega]
          exact highEnd
        · have at_ : output.pos.1 = (length : Int) := by rw [pos]
          cases i <;> simp [Track.site, digitTrack, Origin.start, at_] <;> omega
      have part (word : List (Glyph limits)) : (wordTrack (.edge, .edge) (0, 8) (1, 8) (1, 0)).Shows output [word] ↔
          word = placeDigits ⟨scale, ⟨n % scale.value, bound⟩⟩ := by
        refine word_shows (fun place within => ?_) word
        have count : (placeDigits ⟨scale, ⟨n % scale.value, bound⟩⟩).length = e := by simp [placeDigits, same]
        rw [count] at within
        have site : (wordTrack (.edge, .edge) (0, 8) (1, 8) (1, 0)).site output.pos 0 place = ((place : Int), 8) := by
          cases place <;> simp [Track.site, wordTrack, Origin.start] <;> omega
        rw [site]
        by_cases less : place < e
        · rw [low place less]
          simp [placeDigits, same, less, power, digit_below n less]
        · obtain rfl : place = e := by omega
          rw [lowEnd, List.getElem?_eq_none (by omega)]
      intro other
      constructor
      · intro shows
        obtain ⟨number, other, fractional⟩ := other
        have one := (whole _).mp (shows 0 (Nat.zero_le _))
        have two := (part _).mp (shows 1 (by decide : 1 ≤ 2))
        cases one
        cases placeDigits_injective (first := ⟨other, fractional⟩) two
        rfl
      · rintro rfl value inside
        match value with
        | 0 => exact (whole _).mpr rfl
        | 1 => exact (part _).mpr rfl
        | 2 => rfl
        | _ + 3 => exact absurd inside (by simp [reply, decimalParts])

end Grade4.InkSuite
