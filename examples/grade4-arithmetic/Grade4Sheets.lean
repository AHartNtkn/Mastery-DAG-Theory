import Suite
import Sheets
import Filling
import Decimal

/-! One notation for all 22 tasks, with ordinary digits and signs.

A question is a mark for the task and then one line of text. The answer is a line of text below it. An expression is written as usual, with
brackets only where they are needed. This shows that every task can be asked. A DAG can bring other notations, such as numbers in columns. -/

set_option autoImplicit false

namespace Grade4.Sheets

open Ink Ink.Decimal Suite

inductive Symbol where
  | plus | minus | times | divide | open_ | close | over | comma | less | same | greater | yes | no
deriving DecidableEq

inductive Token where
  | number (value : Nat)
  | decimal (value : DecimalForm)
  | symbol (value : Symbol)

inductive Mark where
  | digit (value : Nat)
  | point
  | symbol (value : Symbol)
  /-- What is asked. -/
  | task (tag : Tag)
deriving DecidableEq

open Token (number decimal symbol)

/-! Each question and answer as numbers and signs, from left to right. -/

def two (one other : Nat) : List Token := [number one, symbol .comma, number other]
def fraction (value : FractionForm) : List Token := [number value.num, symbol .over, number value.den]
def fractions (one other : FractionForm) : List Token := fraction one ++ symbol .comma :: fraction other

def bracket (needed : Bool) (inside : List Token) : List Token := if needed then symbol .open_ :: (inside ++ [symbol .close]) else inside

/-- An expression, with brackets only where they are needed. The level is 0 where anything can stand without brackets, 1 where sums and
differences need them, and 2 where only a number doesn't. -/
def line : Nat → Expr → List Token
  | _, .literal value => [number value]
  | level, .add left right => bracket (0 < level) (line 0 left ++ symbol .plus :: line 1 right)
  | level, .subtract left right => bracket (0 < level) (line 0 left ++ symbol .minus :: line 1 right)
  | level, .multiply left right => bracket (1 < level) (line 1 left ++ symbol .times :: line 2 right)
  | level, .divide left right => bracket (1 < level) (line 1 left ++ symbol .divide :: line 2 right)

/-- 2 + 3 × 4 and (2 + 3) × 4. -/
example : line 0 (.add (.literal 2) (.multiply (.literal 3) (.literal 4))) = [number 2, symbol .plus, number 3, symbol .times, number 4] ∧
    line 0 (.multiply (.add (.literal 2) (.literal 3)) (.literal 4)) =
      [symbol .open_, number 2, symbol .plus, number 3, symbol .close, symbol .times, number 4] := ⟨rfl, rfl⟩

def relation : Ordering → Symbol
  | .lt => .less
  | .eq => .same
  | .gt => .greater

def commas : List Nat → List Token
  | [] => []
  | [value] => [number value]
  | value :: next :: rest => number value :: symbol .comma :: commas (next :: rest)

def question : ∀ tag, Input tag → List Token
  | .add, numbers | .multiply, numbers | .compare, numbers => two numbers.1 numbers.2
  | .subtract, numbers => two numbers.val.1 numbers.val.2
  | .divmod, numbers => two numbers.1 numbers.2.val
  | .roundToPlace, asked => two asked.1 asked.2.value
  | .evalExpr, expression => line 0 expression.val
  | .isPrime, value | .factors, value => [number value.val]
  | .gcd, numbers | .lcm, numbers => two numbers.1.val numbers.2.val
  | .reduceFraction, value => fraction value
  | .compareFraction, values | .addFraction, values => fractions values.1 values.2
  | .subtractFraction, values => fractions values.val.1 values.val.2
  | .multiplyFractionWhole, values => fraction values.1 ++ [symbol .comma, number values.2]
  | .improperToMixed, value => fraction value.val
  | .mixedToImproper, value => number value.whole :: symbol .comma :: two value.rem value.den
  | .fractionToDecimal, value => two value.1 value.2.value
  | .decimalToFraction, value => [decimal value]
  | .compareDecimal, values => [decimal values.1, symbol .comma, decimal values.2]
  | .placeValue, asked => two asked.1 asked.2.value

def answer : ∀ tag, Answer tag → List Token
  | .add, value | .subtract, value | .multiply, value | .roundToPlace, value | .evalExpr, value | .gcd, value | .lcm, value | .placeValue, value => [number value]
  | .divmod, values => two values.1 values.2
  | .compare, which | .compareFraction, which | .compareDecimal, which => [symbol (relation which)]
  | .isPrime, prime => [symbol (bif prime then .yes else .no)]
  | .reduceFraction, value | .addFraction, value | .subtractFraction, value | .multiplyFractionWhole, value | .mixedToImproper, value
  | .decimalToFraction, value => fraction value
  | .improperToMixed, value => number value.whole :: symbol .comma :: two value.rem value.den
  | .fractionToDecimal, value => [decimal value]
  | .factors, values => commas values

/-! These say which values they are for. -/

theorem fraction_eq {one other : FractionForm} (top : one.num = other.num) (bottom : one.den = other.den) : one = other := by
  cases one; cases other; cases top; cases bottom; rfl

theorem mixed_eq {one other : MixedForm} (whole : one.whole = other.whole) (rest : one.rem = other.rem) (bottom : one.den = other.den) : one = other := by
  cases one; cases other; cases whole; cases rest; cases bottom; rfl

theorem commas_differ : ∀ {one other : List Nat}, commas one = commas other → one = other
  | [], [], _ => rfl
  | [], [_], same | [], _ :: _ :: _, same | [_], [], same | _ :: _ :: _, [], same => by simp [commas] at same
  | [_], [_], same => by simpa [commas] using same
  | [_], _ :: _ :: _, same | _ :: _ :: _, [_], same => by simp [commas] at same
  | _ :: _ :: _, _ :: _ :: _, same => by
    simp only [commas, List.cons.injEq, Token.number.injEq, true_and] at same
    rw [same.1, commas_differ same.2]

/-! An expression can be read back from its line. -/

/-- What has been read so far inside the innermost brackets: a sum that waits for its next term, a product that waits for its next factor, and a factor. -/
structure Frame where
  sum : Option (Expr × Bool) := none
  product : Option (Expr × Bool) := none
  factor : Option Expr := none

def Frame.term (frame : Frame) : Option Expr := match frame.product with
  | none => frame.factor
  | some (left, true) => frame.factor.map (.multiply left)
  | some (left, false) => frame.factor.map (.divide left)

def Frame.all (frame : Frame) : Option Expr := match frame.sum with
  | none => frame.term
  | some (left, true) => frame.term.map (.add left)
  | some (left, false) => frame.term.map (.subtract left)

def read : Frame → List Frame → List Token → Option Expr
  | frame, _, [] => frame.all
  | frame, outer, .number value :: rest => read { frame with factor := some (.literal value) } outer rest
  | frame, outer, .symbol .plus :: rest => read { sum := frame.all.map (·, true) } outer rest
  | frame, outer, .symbol .minus :: rest => read { sum := frame.all.map (·, false) } outer rest
  | frame, outer, .symbol .times :: rest => read { sum := frame.sum, product := frame.term.map (·, true) } outer rest
  | frame, outer, .symbol .divide :: rest => read { sum := frame.sum, product := frame.term.map (·, false) } outer rest
  | frame, outer, .symbol .open_ :: rest => read {} (frame :: outer) rest
  | frame, next :: outer, .symbol .close :: rest => read { next with factor := frame.all } outer rest
  | _, _, _ => none

/-- Reading an expression at each level leaves it as a whole, as a term or as a factor. -/
theorem read_line (expression : Expr) :
    (∀ frame outer rest, frame.sum = none → frame.product = none → ∃ next, read frame outer (line 0 expression ++ rest) = read next outer rest ∧ next.all = some expression) ∧
    (∀ frame outer rest, frame.product = none → ∃ next, read frame outer (line 1 expression ++ rest) = read next outer rest ∧ next.sum = frame.sum ∧ next.term = some expression) ∧
    ∀ frame outer rest, read frame outer (line 2 expression ++ rest) = read { frame with factor := some expression } outer rest := by
  /- In brackets, the whole expression becomes a factor. -/
  have inside : ∀ {expression : Expr} {tokens : List Token},
      (∀ frame outer rest, frame.sum = none → frame.product = none → ∃ next, read frame outer (tokens ++ rest) = read next outer rest ∧ next.all = some expression) →
      ∀ frame outer rest, read frame outer (bracket true tokens ++ rest) = read { frame with factor := some expression } outer rest := by
    intro expression tokens whole frame outer rest
    obtain ⟨next, reads, all⟩ := whole {} (frame :: outer) (symbol .close :: rest) rfl rfl
    simp only [bracket, ite_true, List.cons_append, List.append_assoc, List.nil_append, read, reads, all]
  have factor : ∀ {expression : Expr} {tokens : List Token}, (∀ frame outer rest, read frame outer (tokens ++ rest) = read { frame with factor := some expression } outer rest) →
      ∀ frame outer rest, frame.product = none → ∃ next, read frame outer (tokens ++ rest) = read next outer rest ∧ next.sum = frame.sum ∧ next.term = some expression :=
    fun reads frame outer rest none_ => ⟨_, reads frame outer rest, rfl, by simp [Frame.term, none_]⟩
  have term : ∀ {expression : Expr} {tokens : List Token},
      (∀ frame outer rest, frame.product = none → ∃ next, read frame outer (tokens ++ rest) = read next outer rest ∧ next.sum = frame.sum ∧ next.term = some expression) →
      ∀ frame outer rest, frame.sum = none → frame.product = none → ∃ next, read frame outer (tokens ++ rest) = read next outer rest ∧ next.all = some expression :=
    fun reads frame outer rest none_ none' => by
      obtain ⟨next, reads, sum, term⟩ := reads frame outer rest none'
      exact ⟨next, reads, by simp [Frame.all, sum, none_, term]⟩
  induction expression with
  | literal value =>
    have reads : ∀ frame outer rest, read frame outer ([number value] ++ rest) = read { frame with factor := some (.literal value) } outer rest := fun _ _ _ => rfl
    exact ⟨term (factor reads), factor reads, reads⟩
  | add left right first second =>
    refine (fun whole => ⟨whole, factor (inside whole), inside whole⟩) fun frame outer rest none_ none' => ?_
    obtain ⟨next, reads, all⟩ := first.1 frame outer (symbol .plus :: (line 1 right ++ rest)) none_ none'
    obtain ⟨last, reads', sum, term⟩ := second.2.1 { sum := some (left, true) } outer rest rfl
    refine ⟨last, ?_, by simp only [Frame.all, sum, term]; rfl⟩
    simp only [line, bracket, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append]
    refine reads.trans ?_
    simp only [read, all, Option.map_some]
    exact reads'
  | subtract left right first second =>
    refine (fun whole => ⟨whole, factor (inside whole), inside whole⟩) fun frame outer rest none_ none' => ?_
    obtain ⟨next, reads, all⟩ := first.1 frame outer (symbol .minus :: (line 1 right ++ rest)) none_ none'
    obtain ⟨last, reads', sum, term⟩ := second.2.1 { sum := some (left, false) } outer rest rfl
    refine ⟨last, ?_, by simp only [Frame.all, sum, term]; rfl⟩
    simp only [line, bracket, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append]
    refine reads.trans ?_
    simp only [read, all, Option.map_some]
    exact reads'
  | multiply left right first second =>
    refine (fun reads => ⟨term reads, reads, inside (term reads)⟩) fun frame outer rest none_ => ?_
    obtain ⟨next, reads, sum, term⟩ := first.2.1 frame outer (symbol .times :: (line 2 right ++ rest)) none_
    refine ⟨{ sum := next.sum, product := some (left, true), factor := some right }, ?_, sum, rfl⟩
    refine (congrArg (read frame outer) (List.append_assoc (line 1 left) (symbol .times :: line 2 right) rest)).trans ?_
    refine reads.trans ?_
    simp only [read, term, Option.map_some]
    exact second.2.2 _ _ _
  | divide left right first second =>
    refine (fun reads => ⟨term reads, reads, inside (term reads)⟩) fun frame outer rest none_ => ?_
    obtain ⟨next, reads, sum, term⟩ := first.2.1 frame outer (symbol .divide :: (line 2 right ++ rest)) none_
    refine ⟨{ sum := next.sum, product := some (left, false), factor := some right }, ?_, sum, rfl⟩
    refine (congrArg (read frame outer) (List.append_assoc (line 1 left) (symbol .divide :: line 2 right) rest)).trans ?_
    refine reads.trans ?_
    simp only [read, term, Option.map_some]
    exact second.2.2 _ _ _

theorem lines_differ {one other : Expr} (same : line 0 one = line 0 other) : one = other := by
  have reads : ∀ expression, read {} [] (line 0 expression) = some expression := fun expression => by
    obtain ⟨next, reads, all⟩ := (read_line expression).1 {} [] [] rfl rfl
    rw [List.append_nil] at reads
    exact reads.trans all
  exact Option.some.inj ((reads one).symm.trans ((congrArg _ same).trans (reads other)))

theorem questions_differ : ∀ tag {one other : Input tag}, question tag one = question tag other → one = other := by
  have place : ∀ {one other : RoundPlace}, one.value = other.value → one = other := by intro one other; cases one <;> cases other <;> decide
  have worth : ∀ {one other : Place}, one.value = other.value → one = other := by intro one other; cases one <;> cases other <;> decide
  have scale : ∀ {one other : DecimalScale}, one.value = other.value → one = other := by intro one other; cases one <;> cases other <;> decide
  intro tag one other same
  cases tag <;> simp only [question, two, fraction, fractions, List.cons_append, List.nil_append, List.cons.injEq, Token.number.injEq, Token.decimal.injEq, true_and, and_true] at same
  all_goals first
    | exact Prod.ext same.1 same.2
    | exact Subtype.ext (Prod.ext same.1 same.2)
    | exact Prod.ext same.1 (Subtype.ext same.2)
    | exact Prod.ext (Subtype.ext same.1) (Subtype.ext same.2)
    | exact Subtype.ext same
    | exact Prod.ext same.1 (place same.2)
    | exact Prod.ext same.1 (scale same.2)
    | exact Prod.ext same.1 (worth same.2)
    | exact Token.decimal.inj same
    | exact Prod.ext (Token.decimal.inj same.1) (Token.decimal.inj same.2)
    | exact same
    | exact fraction_eq same.1 same.2
    | exact Subtype.ext (fraction_eq same.1 same.2)
    | exact mixed_eq same.1 same.2.1 same.2.2
    | exact Prod.ext (fraction_eq same.1 same.2.1) (fraction_eq same.2.2.1 same.2.2.2)
    | exact Subtype.ext (Prod.ext (fraction_eq same.1 same.2.1) (fraction_eq same.2.2.1 same.2.2.2))
    | exact Prod.ext (fraction_eq same.1 same.2.1) same.2.2
    | exact Subtype.ext (lines_differ same)

theorem answers_differ : ∀ tag {one other : Answer tag}, answer tag one = answer tag other → one = other := by
  have which : ∀ {one other : Ordering}, relation one = relation other → one = other := by intro one other; cases one <;> cases other <;> decide
  intro tag one other same
  cases tag <;> simp only [answer, two, fraction, List.cons.injEq, Token.number.injEq, Token.symbol.injEq, true_and, and_true] at same
  all_goals first
    | exact same
    | exact Token.number.inj same
    | exact Token.decimal.inj same
    | exact Prod.ext same.1 same.2
    | exact which same
    | exact fraction_eq same.1 same.2
    | exact mixed_eq same.1 same.2.1 same.2.2
    | exact commas_differ same
    | (cases one <;> cases other <;> first | rfl | cases same)

/-! As marks. -/

def leftToRight (value : Nat) : List Nat := (digits value).reverse

def behindPoint (value : DecimalForm) : List Nat := match value.scale with
  | .tenths => [value.fractional.val]
  | .hundredths => [value.fractional.val / 10, value.fractional.val % 10]

def word : Token → List Mark
  | .number value => (leftToRight value).map .digit
  | .decimal value => (leftToRight value.whole).map .digit ++ .point :: (behindPoint value).map .digit
  | .symbol value => [.symbol value]

def text (tokens : List Token) : List Mark := tokens.flatMap word

/-- After a number comes a sign, or nothing. -/
def Starts : List Token → Prop
  | [] | .symbol _ :: _ => True
  | _ => False

def Spaced : List Token → Prop
  | [] => True
  | .symbol _ :: rest => Spaced rest
  | _ :: rest => Starts rest ∧ Spaced rest

theorem leftToRight_differ {one other : Nat} (same : leftToRight one = leftToRight other) : one = other := by
  rw [← value_digits one, List.reverse_inj.mp same, value_digits]

theorem leftToRight_some (value : Nat) : ∃ first rest, leftToRight value = first :: rest := by
  refine List.exists_cons_of_ne_nil fun none_ => ?_
  have := congrArg List.length none_
  simp [leftToRight, digits] at this
  exact absurd this (Nat.ne_of_gt (width_pos _))

theorem decimal_eq {one other : DecimalForm} (whole : one.whole = other.whole) (behind : behindPoint one = behindPoint other) : one = other := by
  obtain ⟨whole, scale, part⟩ := one
  obtain ⟨whole', scale', part'⟩ := other
  cases whole
  cases scale <;> cases scale' <;> simp only [behindPoint, List.cons.injEq, and_true, reduceCtorEq, and_false] at behind
  · rw [Fin.ext behind]
  · rw [show part = part' from Fin.ext (by omega)]

/-- The marks don't go on with a digit. -/
def NoDigit (marks : List Mark) : Prop := ∀ value rest, marks ≠ .digit value :: rest

theorem starts_text {tokens : List Token} (starts : Starts tokens) : NoDigit (text tokens) ∧ ∀ rest, text tokens ≠ .point :: rest := by
  match tokens with
  | [] => exact ⟨nofun, nofun⟩
  | .symbol _ :: _ => simp [NoDigit, text, word]

theorem run : ∀ {one other : List Nat} {rest rest' : List Mark}, NoDigit rest → NoDigit rest' → one.map Mark.digit ++ rest = other.map Mark.digit ++ rest' → one = other ∧ rest = rest'
  | [], [], _, _, _, _, same => ⟨rfl, same⟩
  | [], _ :: _, _, _, ends, _, same => absurd same (ends _ _)
  | _ :: _, [], _, _, _, ends, same => absurd same.symm (ends _ _)
  | _ :: _, _ :: _, _, _, ends, ends', same => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Mark.digit.injEq] at same
    have := run ends ends' same.2
    exact ⟨by rw [same.1, this.1], this.2⟩

/-- A line of marks can be read in only one way. -/
theorem texts_differ : ∀ {one other : List Token}, Spaced one → Spaced other → text one = text other → one = other := by
  have cons : ∀ token rest, text (token :: rest) = word token ++ text rest := fun _ _ => List.flatMap_cons
  have point : ∀ rest, NoDigit (Mark.point :: rest) := fun _ => nofun
  have some_ : ∀ token rest, text (token :: rest) ≠ [] := fun token rest none_ => by
    rw [cons] at none_
    cases token with
    | number value => obtain ⟨_, _, is⟩ := leftToRight_some value; simp [word, is] at none_
    | decimal value => simp [word] at none_
    | symbol _ => simp [word] at none_
  have digit : ∀ value rest, (∃ number more, (text (Token.number value :: rest)) = .digit number :: more) := fun value rest => by
    obtain ⟨_, _, is⟩ := leftToRight_some value; simp [cons, word, is]
  have digit' : ∀ value rest, (∃ number more, (text (Token.decimal value :: rest)) = .digit number :: more) := fun value rest => by
    obtain ⟨_, _, is⟩ := leftToRight_some value.whole; simp [cons, word, is]
  intro one
  induction one with
  | nil =>
    intro other _ _ same
    cases other with
    | nil => rfl
    | cons token rest => exact absurd same.symm (some_ _ _)
  | cons token rest ih =>
    intro other spaced spaced' same
    cases other with
    | nil => exact absurd same (some_ _ _)
    | cons token' rest' =>
      cases token with
      | symbol value => cases token' with
        | symbol value' =>
          simp only [cons, word, List.cons_append, List.nil_append, List.cons.injEq, Mark.symbol.injEq] at same
          rw [same.1, ih (other := rest') spaced spaced' same.2]
        | number value' => obtain ⟨_, _, is⟩ := digit value' rest'; rw [is] at same; simp [cons, word] at same
        | decimal value' => obtain ⟨_, _, is⟩ := digit' value' rest'; rw [is] at same; simp [cons, word] at same
      | number value =>
        have ends := starts_text spaced.1
        cases token' with
        | symbol value' => obtain ⟨_, _, is⟩ := digit value rest; rw [is] at same; simp [cons, word] at same
        | number value' =>
          simp only [cons, word] at same
          have both := run ends.1 (starts_text spaced'.1).1 same
          rw [leftToRight_differ both.1, ih spaced.2 spaced'.2 both.2]
        | decimal value' =>
          simp only [cons, word, List.append_assoc, List.cons_append] at same
          exact absurd (run ends.1 (point _) same).2 (ends.2 _)
      | decimal value =>
        have ends := starts_text spaced.1
        cases token' with
        | symbol value' => obtain ⟨_, _, is⟩ := digit' value rest; rw [is] at same; simp [cons, word] at same
        | number value' =>
          simp only [cons, word, List.append_assoc, List.cons_append] at same
          exact absurd (run (point _) (starts_text spaced'.1).1 same).2.symm ((starts_text spaced'.1).2 _)
        | decimal value' =>
          simp only [cons, word, List.append_assoc, List.cons_append] at same
          have whole := run (point _) (point _) same
          have part := run ends.1 (starts_text spaced'.1).1 (List.cons.inj whole.2).2
          rw [decimal_eq (leftToRight_differ whole.1) part.1, ih spaced.2 spaced'.2 part.2]

theorem spaced_line (expression : Expr) : ∀ level rest, Starts rest → Spaced rest → Spaced (line level expression ++ rest) := by
  have inside : ∀ {tokens : List Token} (needed : Bool), (∀ rest, Starts rest → Spaced rest → Spaced (tokens ++ rest)) → ∀ rest, Starts rest → Spaced rest → Spaced (bracket needed tokens ++ rest) := by
    intro tokens needed fine rest starts spaced
    cases needed with
    | false => exact fine rest starts spaced
    | true =>
      simp only [bracket, ite_true, List.cons_append, List.append_assoc, List.nil_append]
      exact fine _ trivial spaced
  induction expression with
  | literal value => exact fun _ _ starts spaced => ⟨starts, spaced⟩
  | add _ _ first second | subtract _ _ first second | multiply _ _ first second | divide _ _ first second =>
    intro level rest starts spaced
    refine inside _ (fun rest starts spaced => ?_) rest starts spaced
    rw [List.append_assoc]
    exact first _ _ trivial (second _ _ starts spaced)

theorem spaced_question (tag : Tag) (input : Input tag) : Spaced (question tag input) := by
  cases tag
  case evalExpr => simpa [question] using spaced_line input.val 0 [] trivial trivial
  all_goals simp [question, two, fraction, fractions, Spaced, Starts]

theorem spaced_commas : ∀ values, Spaced (commas values)
  | [] => trivial
  | [_] => ⟨trivial, trivial⟩
  | _ :: next :: rest => ⟨trivial, spaced_commas (next :: rest)⟩

theorem spaced_answer (tag : Tag) (output : Answer tag) : Spaced (answer tag output) := by
  cases tag
  case factors => exact spaced_commas output
  all_goals simp [answer, two, fraction, Spaced, Starts]

/-! On the page. -/

/-- The task is named at the start, and the question follows in the same row. -/
def page (tag : Tag) (input : Input tag) : Page Mark :=
  (List.range ((text (question tag input)).length + 1)).filterMap fun (place : Nat) => ((Mark.task tag :: text (question tag input))[place]?).map fun mark => (((place : Int), 0), mark)

theorem shows_page (tag : Tag) (input : Input tag) : (page tag input).Shows (write (fun place => ((place : Int), 0)) (.task tag :: text (question tag input))) := by
  refine shows_write.mpr fun place _ => ?_
  have built := Page.at_built (fun site : Site => (Mark.task tag :: text (question tag input))[site.1.toNat]?)
    ((List.range ((text (question tag input)).length + 1)).map fun (place : Nat) => ((place : Int), (0 : Int))) (place, 0)
  simp only [List.filterMap_map, Function.comp_def, Int.toNat_natCast, List.mem_map, List.mem_range, Prod.mk.injEq, and_true, Int.natCast_inj, exists_eq_right] at built
  refine built.trans ?_
  split
  · rfl
  · exact (List.getElem?_eq_none (by simp; omega)).symm

/-- The answer goes in the row below. -/
def notations (tag : Tag) : Notation (Input tag) (Answer tag) Mark where
  question := page tag
  words output := [text (answer tag output)]
  line _ _ place := (place, 1)
  questions_differ {one other} same := by
    have first := shows_page tag one
    simp only [Page.Shows, same] at first
    exact questions_differ tag (texts_differ (spaced_question _ _) (spaced_question _ _) (List.cons.inj (write_once first (shows_page tag other))).2)
  answers_differ {_ one other _} first second := by
    have := write_once (Layout.reads_one first rfl) (Layout.reads_one second rfl)
    simp only [fill, Option.map_none, Option.getD_none, List.append_nil] at this
    exact answers_differ tag (texts_differ (spaced_answer _ _) (spaced_answer _ _) this)

/-- All 22 tasks can be asked in this way. -/
noncomputable def asks := Asks.of tasks notations

end Grade4.Sheets
