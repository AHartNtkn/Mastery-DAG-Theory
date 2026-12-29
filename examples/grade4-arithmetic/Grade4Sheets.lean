import Suite
import Sheets
import Decimal

/-! How the 22 tasks can be asked on a page, with ordinary digits and signs.

An expression is listed the way it is usually written: its numbers, signs and brackets from left to right. So the question doesn't say which
operation comes first, and no notation can show it. A mixed number is listed as its three numbers, so nothing says that two of them are
multiplied. In general every value is only copied to its place.

These sheets are plain. They show that asking on such sheets shuts out none of the tasks. A DAG can use better ones. -/

set_option autoImplicit false

namespace Grade4.Sheets

open Ink Ink.Decimal Suite

inductive Symbol where
  | plus | minus | times | divide | open_ | close | less | same | greater | yes | no
deriving DecidableEq

inductive Kind where
  | number | decimal | symbol
deriving DecidableEq

def Value : Kind → Type
  | .number => Nat
  | .decimal => DecimalForm
  | .symbol => Symbol

def number (value : Nat) : Sigma Value := ⟨.number, value⟩
def decimal (value : DecimalForm) : Sigma Value := ⟨.decimal, value⟩
def symbol (value : Symbol) : Sigma Value := ⟨.symbol, value⟩
def fraction (value : FractionForm) : List (Sigma Value) := [number value.num, number value.den]

def bracket (needed : Bool) (inside : List (Sigma Value)) : List (Sigma Value) := if needed then symbol .open_ :: inside ++ [symbol .close] else inside

/-- An expression from left to right, with brackets only where they are needed. The level is 0 where anything can stand without brackets, 1 where
sums and differences need them, and 2 where only a number doesn't. -/
def line : Nat → Expr → List (Sigma Value)
  | _, .literal value => [number value]
  | level, .add left right => bracket (0 < level) (line 0 left ++ symbol .plus :: line 1 right)
  | level, .subtract left right => bracket (0 < level) (line 0 left ++ symbol .minus :: line 1 right)
  | level, .multiply left right => bracket (1 < level) (line 1 left ++ symbol .times :: line 2 right)
  | level, .divide left right => bracket (1 < level) (line 1 left ++ symbol .divide :: line 2 right)

/-- 2 + 3 × 4 and (2 + 3) × 4. -/
example : line 0 (.add (.literal 2) (.multiply (.literal 3) (.literal 4))) = [number 2, symbol .plus, number 3, symbol .times, number 4] ∧
    line 0 (.multiply (.add (.literal 2) (.literal 3)) (.literal 4)) =
      [symbol .open_, number 2, symbol .plus, number 3, symbol .close, symbol .times, number 4] := ⟨rfl, rfl⟩

def relation : Ordering → Sigma Value
  | .lt => symbol .less
  | .eq => symbol .same
  | .gt => symbol .greater

def question : ∀ tag, Input tag → List (Sigma Value)
  | .add, numbers | .multiply, numbers | .compare, numbers => [number numbers.1, number numbers.2]
  | .subtract, numbers => [number numbers.val.1, number numbers.val.2]
  | .divmod, numbers => [number numbers.1, number numbers.2.val]
  | .roundToPlace, (value, place) => [number value, number place.value]
  | .evalExpr, expression => line 0 expression.val
  | .isPrime, value | .factors, value => [number value.val]
  | .gcd, numbers | .lcm, numbers => [number numbers.1.val, number numbers.2.val]
  | .reduceFraction, value => fraction value
  | .compareFraction, values | .addFraction, values => fraction values.1 ++ fraction values.2
  | .subtractFraction, values => fraction values.val.1 ++ fraction values.val.2
  | .multiplyFractionWhole, (value, times) => fraction value ++ [number times]
  | .improperToMixed, value => fraction value.val
  | .mixedToImproper, value => [number value.whole, number value.rem, number value.den]
  | .fractionToDecimal, (top, scale) => [number top, number scale.value]
  | .decimalToFraction, value => [decimal value]
  | .compareDecimal, values => [decimal values.1, decimal values.2]
  | .placeValue, (value, place) => [number value, number place.value]

def answer : ∀ tag, Answer tag → List (Sigma Value)
  | .add, value | .subtract, value | .multiply, value | .roundToPlace, value | .evalExpr, value | .gcd, value | .lcm, value | .placeValue, value => [number value]
  | .divmod, values => [number values.1, number values.2]
  | .compare, which | .compareFraction, which | .compareDecimal, which => [relation which]
  | .isPrime, prime => [symbol (bif prime then .yes else .no)]
  | .reduceFraction, value | .addFraction, value | .subtractFraction, value | .multiplyFractionWhole, value | .mixedToImproper, value
  | .decimalToFraction, value => fraction value
  | .improperToMixed, value => [number value.whole, number value.rem, number value.den]
  | .fractionToDecimal, value => [decimal value]
  | .factors, values => values.map number

def content : Content Input Answer := ⟨Kind, Value, question, answer⟩

instance : DecidableEq content.Kind := inferInstanceAs (DecidableEq Kind)

/-! The notation. -/

inductive Mark where
  | digit (value : Nat)
  | point
  | symbol (value : Symbol)
  /-- What is asked. -/
  | task (tag : Tag)
deriving DecidableEq

def after (value : DecimalForm) : List Mark := match value.scale with
  | .tenths => [.digit value.fractional.val]
  | .hundredths => [.digit (value.fractional.val % 10), .digit (value.fractional.val / 10)]

/-- From right to left, like the numbers. -/
def decimalWord (value : DecimalForm) : List Mark := after value ++ .point :: (digits value.whole).map .digit

theorem decimal_apart (one other : DecimalForm) (same : decimalWord one = decimalWord other) : one = other := by
  obtain ⟨whole, scale, part⟩ := one
  obtain ⟨whole', scale', part'⟩ := other
  cases scale <;> cases scale' <;> simp only [decimalWord, after, List.cons_append, List.nil_append, List.cons.injEq, Mark.digit.injEq, true_and, reduceCtorEq, false_and, and_false] at same
  · obtain rfl := word_apart Mark.digit (fun same => by injection same) _ _ same.2
    rw [Fin.ext same.1]
  · obtain rfl := word_apart Mark.digit (fun same => by injection same) _ _ same.2.2
    rw [show part = part' from Fin.ext (by omega)]

def style : ∀ kind, Notation Mark (Value kind)
  | .number => .plain (fun value => (digits value).map .digit) (word_apart Mark.digit fun same => by injection same)
  | .decimal => .plain decimalWord decimal_apart
  | .symbol => .plain (fun value => [.symbol value]) fun _ _ same => by injection List.singleton_inj.mp same

/-! The sheets. -/

/-- The task is named at the start. The given values follow in one line, each in as many squares as the room and one more, and the answers go in the
line below. -/
def sheet (tag : Tag) : Sheet Mark where
  sign := some ({ first := (0, 0) }, .task tag)
  value index := { first := (index + 1, 0), grow := (index + 1, 0), step := (-1, 0) }
  answer index := { first := (index + 1, 1), grow := (index + 1, 0), step := (-1, 0) }

theorem along (tag : Tag) (room index place : Nat) : ((sheet tag).value index).at room place = ((((index + 1) * (room + 1) : Nat) : Int) - place, 0) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; grind

theorem at_draw (tag : Tag) (room : Nat) (index : Nat) (word : List Mark) (x y : Int) : ((sheet tag).draw room index word).at (x, y) =
    if y = 0 ∧ x ≤ ((index + 1) * (room + 1) : Nat) then word[(((index + 1) * (room + 1) : Nat) - x).toNat]? else none :=
  Sheet.at_draw (sheet := sheet tag) (index := index) (along tag room index) rfl word x y

theorem enough {values : List (Sigma Value)} {room : Nat} (fits : Fits (Kind := content.Kind) style room values) {index : Nat} {word : List Mark}
    (here : (write (Kind := content.Kind) style room values)[index]? = some word) : word.length ≤ room := by
  obtain ⟨⟨kind, value⟩, there, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? here)
  have := fits _ there
  cases kind <;> simp only [style, Notation.writes, Notation.least, Notation.plain, fill, Option.map_none, Option.getD_none, List.append_nil] at this ⊢ <;> exact this

/-- Each value has a stretch of the line to itself. -/
theorem alone (tag : Tag) {room one other : Nat} {word : List Mark} (few : word.length ≤ room) (different : other ≠ one) {x : Int}
    (_after : ((one * (room + 1) : Nat) : Int) ≤ x) (before : x ≤ ((one + 1) * (room + 1) : Nat)) (gap : other < one → ((one * (room + 1) : Nat) : Int) < x) (y : Int) :
    ((sheet tag).draw room other word).at (x, y) = none := by
  rw [at_draw]
  split
  · refine List.getElem?_eq_none ?_
    rcases Nat.lt_or_gt_of_ne different with less | more
    · have := Nat.mul_le_mul_right (room + 1) (show other + 1 ≤ one by omega)
      have := gap less
      omega
    · have := Nat.mul_le_mul_right (room + 1) (show one + 1 + 1 ≤ other + 1 by omega)
      rw [Nat.succ_mul (one + 1)] at this
      omega
  · rfl

theorem apart (tag : Tag) (input : Input tag) (room : Nat) (fits : Fits (Kind := content.Kind) style room (content.question tag input)) :
    (sheet tag).Apart room (write (Kind := content.Kind) style room (content.question tag input)) := by
  intro one other first second ⟨x, y⟩ here there less
  have mine := enough fits here
  have step : (one + 1) * (room + 1) = one * (room + 1) + (room + 1) := Nat.succ_mul _ _
  by_cases inside : ((one * (room + 1) : Nat) : Int) < x ∧ x ≤ ((one + 1) * (room + 1) : Nat)
  · exact .inr (alone tag (enough fits there) (by omega) (by omega) inside.2 (fun _ => inside.1) y)
  · left
    rw [at_draw]
    split
    · exact List.getElem?_eq_none (by omega)
    · rfl

/-- The answers go in a line of their own, which starts blank. -/
theorem blank (tag : Tag) (room : Nat) (words : List (List Mark)) (index place : Nat) : ((sheet tag).page room words).at (((sheet tag).answer index).at room place) = none := by
  have low : ((sheet tag).answer index).at room place = ((((sheet tag).answer index).at room place).1, 1) := by simp [sheet, Track.at, Place.site]
  rw [low]
  generalize (((sheet tag).answer index).at room place).1 = x
  have all : ∀ (words : List (List Mark)) (start : Nat), Page.at ((words.zipIdx start).flatMap fun (word, index) => (sheet tag).draw room index word) (x, 1) = none := by
    intro words
    induction words with
    | nil => intro _; rfl
    | cons word rest ih => intro start; rw [List.zipIdx_cons, List.flatMap_cons, Page.at_append, ih, at_draw]; simp
  rw [Sheet.page, Page.at_append, all words 0]
  simp [Sheet.printed, sheet, Place.site, Page.at]

/-- All 22 tasks can be asked in this way. -/
noncomputable def asks := Asks.any tasks content style sheet apart

/-- Every given value can be read in its place. The learner sees all of the question, and no two values run into each other. -/
theorem legible (tag : Tag) (input : Input tag) (room : Nat) (fits : Fits (Kind := content.Kind) style room (content.question tag input)) (index : Nat)
    (value : Sigma Value) (here : (content.question tag input)[index]? = some value) :
    ((sheet tag).value index).Reads room ((sheet tag).page room (write (Kind := content.Kind) style room (content.question tag input))) ((style value.1).writes room value.2) := by
  intro place few
  have written : (write (Kind := content.Kind) style room (content.question tag input))[index]? = some ((style value.1).writes room value.2) :=
    List.getElem?_map.trans (congrArg _ here)
  have mine := enough fits written
  have step : (index + 1) * (room + 1) = index * (room + 1) + (room + 1) := Nat.succ_mul _ _
  rw [along, Sheet.at_page (index := index) (word := (style value.1).writes room value.2)]
  · rw [at_draw, ite_eq_left (by omega), show (((((index + 1) * (room + 1) : Nat) : Int) - (((index + 1) * (room + 1) : Nat) - place : Int)).toNat) = place by omega]
  · exact written
  · rw [show (sheet tag).printed room = [((0, 0), .task tag)] by simp [Sheet.printed, sheet, Place.site]]
    simp only [Page.at, List.find?]
    split
    · rename_i same; simp only [decide_eq_true_eq, Prod.mk.injEq] at same; omega
    · rfl
  · intro other word there different
    exact alone tag (enough fits there) different (by omega) (by omega) (by omega) _

end Grade4.Sheets
