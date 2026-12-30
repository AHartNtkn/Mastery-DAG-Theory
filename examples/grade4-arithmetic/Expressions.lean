import WholeNumbers
import Factors
import Grade4Sheets

/-! Evaluating an expression, one operation at a time. The learner writes the whole expression again after each operation, behind an equals sign, so the line can have any length. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark Grade4

/-! Expressions. -/

inductive Op where
  | add | sub | mul | div
deriving DecidableEq

namespace Op

def make : Op → Expr → Expr → Expr
  | add => .add | sub => .subtract | mul => .multiply | div => .divide

def sign : Op → Nat
  | add => plus | sub => minus | mul => times | div => over

def code : Op → Nat
  | add => 1 | sub => 2 | mul => 3 | div => 4

/-- 0 for sums and differences, and 1 for products and quotients. -/
def level : Op → Nat
  | add | sub => 0
  | mul | div => 1

def apply : Op → Nat → Nat → Nat
  | add, one, other => one + other
  | sub, one, other => one - other
  | mul, one, other => one * other
  | div, one, other => one / other

def Fine : Op → Nat → Nat → Prop
  | sub, one, other => other ≤ one
  | div, _, other => 0 < other
  | _, _, _ => True

end Op

/-- A number has level 2, since it never needs brackets. -/
def level : Expr → Nat
  | .literal _ => 2
  | .add .. | .subtract .. => 0
  | .multiply .. | .divide .. => 1

theorem level_make (op : Op) (one_ other_ : Expr) : level (op.make one_ other_) = op.level := by cases op <;> rfl

/-- One operation is worked out. -/
inductive WorksOut : Expr → Expr → Prop
  | here (op : Op) (one other : Nat) : op.Fine one other → WorksOut (op.make (.literal one) (.literal other)) (.literal (op.apply one other))
  | left (op : Op) {expression next : Expr} (other_ : Expr) : WorksOut expression next → WorksOut (op.make expression other_) (op.make next other_)
  | right (op : Op) (one : Nat) {expression next : Expr} : WorksOut expression next → WorksOut (op.make (.literal one) expression) (op.make (.literal one) next)

def size : Expr → Nat
  | .literal _ => 0
  | .add one_ other_ | .subtract one_ other_ | .multiply one_ other_ | .divide one_ other_ => size one_ + size other_ + 1

/-- An expression that isn't a number has a first operation to do, and its value stays the same. -/
theorem steps_on {expression : Expr} {value : Nat} (is_ : expression.Evaluates value) : expression = .literal value ∨ ∃ next, WorksOut expression next ∧ next.Evaluates value ∧ size next < size expression := by
  have both : ∀ (op : Op) {one_ other_ : Expr} {one other value : Nat}, one_.Evaluates one → other_.Evaluates other → op.Fine one other → op.apply one other = value →
      (∀ {one_ other_ : Expr}, one_.Evaluates one → other_.Evaluates other → (op.make one_ other_).Evaluates value) →
      (one_ = .literal one ∨ ∃ next, WorksOut one_ next ∧ next.Evaluates one ∧ size next < size one_) → (other_ = .literal other ∨ ∃ next, WorksOut other_ next ∧ next.Evaluates other ∧ size next < size other_) →
      ∃ next, WorksOut (op.make one_ other_) next ∧ next.Evaluates value ∧ size next < size (op.make one_ other_) := by
    intro op one_ other_ one other value left_ right_ fine is_ make first second
    have size_ : ∀ one_ other_, size (op.make one_ other_) = size one_ + size other_ + 1 := fun _ _ => by cases op <;> rfl
    rcases first with rfl | ⟨next, steps, same, less⟩
    · rcases second with rfl | ⟨next, steps, same, less⟩
      · exact ⟨_, .here op one other fine, is_ ▸ .literal _, by rw [size_]; exact Nat.succ_pos _⟩
      · exact ⟨_, .right op one steps, make (.literal _) same, by rw [size_, size_]; omega⟩
    · exact ⟨_, .left op other_ steps, make same right_, by rw [size_, size_]; omega⟩
  induction is_ with
  | literal => exact .inl rfl
  | add one_ other_ first second => exact .inr (both .add one_ other_ trivial rfl .add first second)
  | subtract one_ other_ less first second => exact .inr (both .sub one_ other_ less rfl (fun one_ other_ => .subtract one_ other_ less) first second)
  | multiply one_ other_ first second => exact .inr (both .mul one_ other_ trivial rfl .multiply first second)
  | divide one_ other_ pos same first second => exact .inr (both .div one_ other_ pos (by rw [Op.apply, same, Nat.mul_div_cancel _ pos]) (fun one_ other_ => .divide one_ other_ pos same) first second)

/-- A number that is larger than all numbers that come up. -/
def bound : Expr → Nat
  | .literal value => value + 2
  | .add one_ other_ | .subtract one_ other_ | .multiply one_ other_ | .divide one_ other_ => bound one_ * bound other_

theorem bound_make (op : Op) (one_ other_ : Expr) : bound (op.make one_ other_) = bound one_ * bound other_ := by cases op <;> rfl

theorem two_le_bound : ∀ expression, 2 ≤ bound expression
  | .literal value => Nat.le_add_left _ _
  | .add one_ other_ | .subtract one_ other_ | .multiply one_ other_ | .divide one_ other_ => by
    have := Nat.mul_le_mul (two_le_bound one_) (two_le_bound other_); rw [bound]; omega

theorem apply_bound (op : Op) (one other : Nat) : op.apply one other + 2 ≤ (one + 2) * (other + 2) := by
  have : (one + 2) * (other + 2) = one * other + 2 * one + 2 * other + 4 := by grind
  have := Nat.div_le_self one other
  cases op <;> simp only [Op.apply] <;> omega

theorem steps_bound {expression next : Expr} (steps : WorksOut expression next) : bound next ≤ bound expression := by
  induction steps with
  | here op one other _ => rw [bound_make]; exact apply_bound op one other
  | left op other_ _ ih => rw [bound_make, bound_make]; exact Nat.mul_le_mul_right _ ih
  | right op one _ ih => rw [bound_make, bound_make]; exact Nat.mul_le_mul_left _ ih

theorem steps_level {expression next : Expr} (steps : WorksOut expression next) : level expression < 2 ∧ (level next = level expression ∨ ∃ value, next = .literal value) := by
  cases steps with
  | here op => rw [level_make]; exact ⟨by cases op <;> decide, .inr ⟨_, rfl⟩⟩
  | left op => rw [level_make, level_make]; exact ⟨by cases op <;> decide, .inl rfl⟩
  | right op => rw [level_make, level_make]; exact ⟨by cases op <;> decide, .inl rfl⟩

/-! An expression in the text. -/

def symbolSign : Sheets.Symbol → Nat
  | .plus => plus | .minus => minus | .times => times | .divide => over | .open_ => open_ | .close => close | _ => equals

def lettersOf : Sheets.Token → List Letter
  | .number value => spelled value
  | .decimal _ => []
  | .symbol sign => [.sign (symbolSign sign)]

/-- An expression as it is written in the text, with brackets where this level needs them. -/
def printed_ (level : Nat) (expression : Expr) : List Letter := (Sheets.line level expression).flatMap lettersOf

theorem print_literal (at_ value : Nat) : printed_ at_ (.literal value) = spelled value := by simp [printed_, Sheets.line, lettersOf]

theorem print_make (op : Op) (left right : Expr) : printed_ 0 (op.make left right) = printed_ op.level left ++ .sign op.sign :: printed_ (op.level + 1) right := by
  cases op <;> simp [printed_, Op.make, Sheets.line, Sheets.bracket, Op.level, Op.sign, lettersOf, symbolSign]

/-- Brackets are needed where the level is too low. -/
theorem print_in {at_ : Nat} {expression : Expr} (less : level expression < at_) (few : at_ ≤ 2) : printed_ at_ expression = .sign open_ :: (printed_ 0 expression ++ [.sign close]) := by
  cases expression <;> simp only [level] at less <;> first
    | omega
    | simp [printed_, Sheets.line, Sheets.bracket, lettersOf, symbolSign, less]

theorem print_plain {at_ : Nat} {expression : Expr} (enough : at_ ≤ level expression) : printed_ at_ expression = printed_ 0 expression := by
  cases expression <;> simp only [level] at enough
  case literal => rfl
  case add | subtract => rw [Nat.le_zero.mp enough]
  all_goals simp only [printed_, Sheets.line, Sheets.bracket, decide_eq_false (show ¬ 1 < at_ by omega)]; rfl

/-- A letter that is copied as it is. -/
def Plain : Letter → Prop
  | .digit value => value < 10
  | .sign value => plus ≤ value ∧ value ≤ close

theorem spelled_plain (number : Nat) : ∀ letter ∈ spelled number, Plain letter := by
  intro letter member
  rw [spelled, spelledTo_append, List.mem_reverse, List.mem_map] at member
  obtain ⟨place, _, rfl⟩ := member
  exact Nat.mod_lt _ (by decide)

theorem print_plain_letters : ∀ (expression : Expr) (at_ : Nat), ∀ letter ∈ printed_ at_ expression, Plain letter := by
  have signs : Plain (.sign open_) ∧ Plain (.sign close) := ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  have whole : ∀ (op : Op) {left right : Expr}, (∀ at_, ∀ letter ∈ printed_ at_ left, Plain letter) → (∀ at_, ∀ letter ∈ printed_ at_ right, Plain letter) → ∀ at_, ∀ letter ∈ printed_ at_ (op.make left right), Plain letter := by
    intro op left right first second at_ letter member
    have inside : ∀ letter ∈ printed_ 0 (op.make left right), Plain letter := by
      intro letter member
      rw [print_make, List.mem_append, List.mem_cons] at member
      rcases member with member | rfl | member
      · exact first _ _ member
      · cases op <;> exact ⟨by decide, by decide⟩
      · exact second _ _ member
    have either : printed_ at_ (op.make left right) = printed_ 0 (op.make left right) ∨ printed_ at_ (op.make left right) = .sign open_ :: (printed_ 0 (op.make left right) ++ [.sign close]) := by
      cases op <;> simp only [printed_, Op.make, Sheets.line, Sheets.bracket] <;> split <;> simp [lettersOf, symbolSign]
    rcases either with same | same
    · exact inside _ (same ▸ member)
    · rw [same, List.mem_cons, List.mem_append, List.mem_singleton] at member
      rcases member with rfl | member | rfl
      · exact signs.1
      · exact inside _ member
      · exact signs.2
  intro expression
  induction expression with
  | literal value => intro at_; rw [print_literal]; exact spelled_plain value
  | add _ _ first second => exact whole .add first second
  | subtract _ _ first second => exact whole .sub first second
  | multiply _ _ first second => exact whole .mul first second
  | divide _ _ first second => exact whole .div first second

/-- A number is an expression with nothing left to do. -/
def Single (expression : Expr) : Prop := level expression = 2

instance (expression : Expr) : Decidable (Single expression) := inferInstanceAs (Decidable (_ = _))

theorem single_print {expression : Expr} (single : Single expression) (at_ : Nat) : printed_ at_ expression = printed_ 0 expression := by
  cases expression <;> first | cases single; done | rfl

theorem not_single (op : Op) (one other : Expr) : ¬ Single (op.make one other) := by rw [Single, level_make]; cases op <;> decide

/-! The work. `Leads` says that this phase gets to the answer from here, with these numbers and with this text still to read. -/

section Work

variable {phases : List (Nat × Phase)} [Distinct phases]

variable {places answer_ : Nat}

def Leads (phases : List (Nat × Phase)) (places answer_ name : Nat) (numbers : List Nat) (queue : List Letter) : Prop :=
  ∀ past, ∃ todo, Does phases places name numbers [] (formOf [(3, answer_)]) (formOf []) ⟨past, queue, todo⟩

/-- Where a phase goes. -/
def Then.Goes (places : Nat) (numbers : List Nat) (letter : Letter) (name' : Nat) : Then → Prop
  | .on next => name' = next
  | .back index table place => index < 7 ∧ place < places ∧ (table.map (·.1)).Nodup ∧ ∃ number, numbers[index]? = some number ∧ (digitOf number place, name') ∈ table
  | .read table => (table.map (·.1)).Nodup ∧ (letter, name') ∈ table
  | _ => False

/-- One phase. The letter to read stays there or not, and maybe there is one more letter at the end. -/
theorem Leads.on {name name' : Nat} {what : Phase} {sources : List Source} {numbers numbers' : List Nat} {result : Option Nat} {letter : Letter} {queue : List Letter} (known : (name, what) ∈ phases) (out : Option Letter)
    (held_ : ∀ number ∈ numbers, number < 10 ^ places)
    (works : Works (Finds places [] (formOf [(3, answer_)]) numbers none) what.op result) (fits : ∀ number, result = some number → number < 10 ^ places)
    (next : what.next = keep sources) (few : sources.length ≤ 7) (found : Each (Finds places [] (formOf [(3, answer_)]) numbers result) sources numbers')
    (goes : what.goes.Goes places numbers letter name') (writes : what.writes = []) (says : what.says = []) (puts : what.puts = out.map .letter)
    (rest : Leads phases places answer_ name' numbers' ((if what.reads then queue else letter :: queue) ++ out.toList)) : Leads phases places answer_ name numbers (letter :: queue) := by
  intro past
  obtain ⟨todo, rest⟩ := rest (if what.reads then past ++ [letter] else past)
  refine ⟨out.toList ++ todo, .tell rest named known held_ works fits next few found ?_ writes says ?_⟩
  · revert goes
    cases what.goes <;> simp only [Then.Goes] <;> first | exact False.elim | exact id | skip
    exact fun both => ⟨both.1, _, _, rfl, both.2⟩
  · rw [puts]
    cases out <;> cases what.reads <;> simp only [Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, List.append_nil, List.nil_append, ite_true, Bool.false_eq_true, ite_false, List.cons_append]
    · exact .stay
    · exact .read
    · exact .put (.inr (List.cons_ne_nil _ _)) (show Put.Says _ _ (.letter _) _ from rfl)
    · exact .both (show Put.Says _ _ (.letter _) _ from rfl)

theorem Leads.writes [Taught .textLine phases] {goal next number kept : Nat} (few : goal < 10) (goes : (goal, next) ∈ afterWriting) (some_ : 0 < places) (kept_ : kept < 10 ^ places) (fits : 10 * number < 10 ^ places) (fits' : 10 < 10 ^ places) {letter : Letter} {queue : List Letter}
    (rest : Leads phases places answer_ next [number, kept] (letter :: queue ++ spelled number)) : Leads phases places answer_ wrRaise [10, number, 1, goal, kept] (letter :: queue) := fun past =>
  let ⟨todo, rest⟩ := rest past
  ⟨spelled number ++ todo, written_does few goes some_ kept_ fits fits' (.inr (List.cons_ne_nil _ _)) rest⟩

omit [Distinct phases] in
/-- Reading a number, digit by digit. -/
theorem reads_number {name : Nat} {others : List Nat} (digits_ : ∀ {digit number : Nat} {queue : List Letter}, digit < 10 → 10 * number + digit < 10 ^ places → Leads phases places answer_ name ((10 * number + digit) :: others) queue → Leads phases places answer_ name (number :: others) (.digit digit :: queue))
    {number : Nat} (small : number < 10 ^ places) {queue : List Letter} (rest : Leads phases places answer_ name (number :: others) queue) : Leads phases places answer_ name (0 :: others) (spelled number ++ queue) := by
  have all : ∀ count, Leads phases places answer_ name (number / 10 ^ count :: others) (spelledTo number count ++ queue) := by
    intro count
    induction count with
    | zero => simpa [spelledTo] using rest
    | succ count ih =>
      have same : 10 * (number / 10 ^ (count + 1)) + digitOf number count = number / 10 ^ count := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_add_mod _ _
      have less := Nat.div_le_self number (10 ^ count)
      rw [spelledTo, List.cons_append]
      exact digits_ (Nat.mod_lt _ (by decide)) (by omega) (by rw [same]; exact ih)
  have := all (width number)
  rwa [Nat.div_eq_of_lt (lt_width number)] at this

/-! Copying. -/

/-- The learner is copying, and this is still to be read. -/
def Copying (phases : List (Nat × Phase)) (places answer_ : Nat) (queue : List Letter) : Prop := ∀ numbers : List Nat, (∀ number ∈ numbers, number < 10 ^ places) → Leads phases places answer_ exCopy numbers queue

theorem copy_one [taught : Taught .expressions phases] {letter : Letter} (plain : Plain letter) {queue : List Letter} (rest : Copying phases places answer_ (queue ++ [letter])) : Copying phases places answer_ (letter :: queue) := by
  intro numbers small
  cases letter with
  | digit value =>
    refine .on (phase_of .expressions rfl) none (name' := 270 + value) (numbers' := []) (sources := []) small .nothing nofun rfl (by decide) (by found) ⟨by decide, ?_⟩ rfl rfl rfl ?_
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨value, List.mem_range.mpr plain, rfl⟩))
    refine .on (what := { puts := some (.letter (.digit value)), reads := true, goes := .on exCopy }) (taught.all _ ?_) (some (.digit value)) (numbers' := []) (sources := [])
      nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using rest [] nofun)
    simp only [phasesOf, expressionTask, List.mem_append]
    exact .inl (.inl (List.mem_map.mpr ⟨value, List.mem_range.mpr plain, rfl⟩))
  | sign value =>
    obtain ⟨more, rfl⟩ : ∃ more, value = plus + more := ⟨value - plus, by have := plain.1; omega⟩
    have few : more < 6 := by have := plain.2; simp only [plus, close] at this; omega
    refine .on (phase_of .expressions rfl) none (name' := 280 + more) (numbers' := []) (sources := []) small .nothing nofun rfl (by decide) (by found) ⟨by decide, ?_⟩ rfl rfl rfl ?_
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨more, List.mem_range.mpr few, rfl⟩))
    refine .on (what := { puts := some (.letter (.sign (plus + more))), reads := true, goes := .on exCopy }) (taught.all _ ?_) (some (.sign (plus + more))) (numbers' := []) (sources := [])
      nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using rest [] nofun)
    simp only [phasesOf, expressionTask, List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨more, List.mem_range.mpr few, rfl⟩))

theorem copies [Taught .expressions phases] : ∀ {letters : List Letter}, (∀ letter ∈ letters, Plain letter) → ∀ {queue : List Letter}, Copying phases places answer_ (queue ++ letters) → Copying phases places answer_ (letters ++ queue)
  | [], _, _, more => by simpa using more
  | letter :: letters, plain, queue, more => by
    refine copy_one (queue := letters ++ queue) (plain _ (.head _)) ?_
    rw [List.append_assoc]
    exact copies (fun _ member => plain _ (.tail _ member)) (by simpa using more)

/-- The bracket that isn't written yet. -/
def opening (bracket : Bool) : List Letter := if bracket then [.sign open_] else []

theorem close_plain : Plain (.sign close) := ⟨by decide, by decide⟩

/-- What is there to read after the result is written. Brackets around it are left out. -/
def after_ (bracket : Bool) (next : Nat) (queue result : List Letter) (single : Prop) [Decidable single] : List Letter :=
  if bracket = true ∧ next = close ∧ single then queue ++ result else .sign next :: (queue ++ (opening bracket ++ result))

theorem after_open {next : Nat} {queue result : List Letter} {single : Prop} [Decidable single] (no : ¬ single) (bracket : Bool) : after_ bracket next queue result single = .sign next :: (queue ++ (opening bracket ++ result)) :=
  ite_eq_right fun all => no all.2.2

variable (ten : 20 ≤ 10 ^ places)
include ten

theorem first_digit [taught : Taught .nextOperation phases] {bracket digit number : Nat} {queue : List Letter} (bracket_ : bracket < 2) (few : digit < 10) (small : 10 * number + digit < 10 ^ places) (rest : Leads phases places answer_ exFirst [10 * number + digit, bracket] queue) :
    Leads phases places answer_ exFirst [number, bracket] (.digit digit :: queue) := by
  refine .on (phase_of .nextOperation rfl) none (name' := 210 + digit) (numbers' := [number, bracket]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, ?_⟩ rfl rfl rfl ?_
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨digit, List.mem_range.mpr few, rfl⟩)
  refine .on (what := { op := some (.adds, .tenfold 0, .fixed digit), next := keep [.result, .reg 1], reads := true, goes := .on exFirst }) (taught.all _ ?_) none (numbers' := [10 * number + digit, bracket])
    (by room) (.add (first := 10 * number) nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using rest)
  simp only [phasesOf, operationSteps, List.mem_append]
  exact .inl (.inl (List.mem_map.mpr ⟨digit, List.mem_range.mpr few, rfl⟩))

theorem second_digit [taught : Taught .nextOperation phases] {one bracket code digit number : Nat} {queue : List Letter} (one_ : one < 10 ^ places) (bracket_ : bracket < 2) (code_ : code < 5) (few : digit < 10) (small : 10 * number + digit < 10 ^ places)
    (rest : Leads phases places answer_ exSecond [10 * number + digit, one, bracket, code] queue) : Leads phases places answer_ exSecond [number, one, bracket, code] (.digit digit :: queue) := by
  refine .on (phase_of .nextOperation rfl) none (name' := 220 + digit) (numbers' := [number, one, bracket, code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, ?_⟩ rfl rfl rfl ?_
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨digit, List.mem_range.mpr few, rfl⟩)
  refine .on (what := { op := some (.adds, .tenfold 0, .fixed digit), next := keep [.result, .reg 1, .reg 2, .reg 3], reads := true, goes := .on exSecond }) (taught.all _ ?_) none (numbers' := [10 * number + digit, one, bracket, code])
    (by room) (.add (first := 10 * number) nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using rest)
  simp only [phasesOf, operationSteps, List.mem_append]
  exact .inl (.inr (List.mem_map.mpr ⟨digit, List.mem_range.mpr few, rfl⟩))

theorem to_operation [Taught .nextOperation phases] {op : Op} {one : Nat} {bracket : Bool} (one_ : one < 10 ^ places) {queue : List Letter} (rest : Leads phases places answer_ exSecond [0, one, bracket.toNat, op.code] queue) : Leads phases places answer_ exFirst [one, bracket.toNat] (.sign op.sign :: queue) := by
  have := Bool.toNat_lt bracket
  refine .on (phase_of .nextOperation rfl) none (name' := 230 + op.code) (numbers' := [one, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, by cases op <;> decide⟩ rfl rfl rfl ?_
  cases op <;> exact .on (phase_of .nextOperation rfl) none (numbers' := [0, one, bracket.toNat, _]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [Op.code] using rest)

variable (some_ : 0 < places)
include some_

/-! Around an operation. -/

/-- What can come after an expression. -/
def Ends (sign : Nat) : Prop := sign ∈ [plus, minus, times, over, close, equals]

/-- A bracket at the beginning. -/
theorem to_bracket [Taught .nextOperation phases] {bracket : Bool} {queue : List Letter} (rest : Leads phases places answer_ exFirst [0, 1] (queue ++ opening bracket)) : Leads phases places answer_ exFirst [0, bracket.toNat] (.sign open_ :: queue) := by
  have := Bool.toNat_lt bracket
  refine .on (phase_of .nextOperation rfl) none (name' := 235) (numbers' := [0, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, by decide⟩ rfl rfl rfl ?_
  cases bracket
  · refine .on (phase_of .nextOperation rfl) none (name' := 236) (numbers' := []) (sources := []) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .head _⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) none (numbers' := [0, 1]) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using rest)
  · refine .on (phase_of .nextOperation rfl) none (name' := 237) (numbers' := []) (sources := []) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .tail _ (.head _)⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) (some (.sign open_)) (numbers' := [0, 1]) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using rest)

/-- A bracket after the operation. What was passed is written. -/
theorem second_bracket [Taught .textLine phases] [Taught .nextOperation phases] {op : Op} {one : Nat} {bracket : Bool} (one_ : 10 * one < 10 ^ places) {queue : List Letter} (rest : Leads phases places answer_ exFirst [0, 1] (queue ++ (opening bracket ++ (spelled one ++ [.sign op.sign])))) :
    Leads phases places answer_ exSecond [0, one, bracket.toNat, op.code] (.sign open_ :: queue) := by
  have := Bool.toNat_lt bracket
  have code_ : op.code < 5 := by cases op <;> decide
  have written : Leads phases places answer_ wrRaise [10, one, 1, op.code + 3, 0] (.sign open_ :: (queue ++ opening bracket)) := by
    refine .writes (next := 254 + op.code) (by omega) (by cases op <;> decide) some_ (by omega) one_ (by omega) ?_
    cases op <;> exact .on (phase_of .nextOperation rfl) (some (.sign _)) (numbers' := [0, 1]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [Op.sign] using rest)
  refine .on (phase_of .nextOperation rfl) none (name' := 203) (numbers' := [0, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, by decide⟩ rfl rfl rfl ?_
  cases bracket
  · refine .on (phase_of .nextOperation rfl) none (name' := 206) (numbers' := [0, one, 0, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .head _⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) none (numbers' := [10, one, 1, op.code + 3, 0]) (by room) (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using written)
  · refine .on (phase_of .nextOperation rfl) none (name' := 207) (numbers' := [0, one, 1, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .tail _ (.head _)⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) (some (.sign open_)) (numbers' := [10, one, 1, op.code + 3, 0]) (by room) (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using written)

/-- After a plus or minus, × or ÷ has to wait for nothing, so it comes first. -/
theorem pass_sum [Taught .textLine phases] [Taught .nextOperation phases] {op : Op} (sum : op.level = 0) {next one other : Nat} (next_ : next = times ∨ next = over) {bracket : Bool} (one_ : 10 * one < 10 ^ places) (other_ : other < 10 ^ places) {queue : List Letter}
    (rest : Leads phases places answer_ exFirst [other, 0] (.sign next :: (queue ++ (opening bracket ++ (spelled one ++ [.sign op.sign]))))) : Leads phases places answer_ exSecond [other, one, bracket.toNat, op.code] (.sign next :: queue) := by
  have := Bool.toNat_lt bracket
  have code_ : op.code < 5 := by cases op <;> decide
  have written : Leads phases places answer_ wrRaise [10, one, 1, op.code + 1, other] (.sign next :: (queue ++ opening bracket)) := by
    refine .writes (next := 252 + op.code) (by omega) (by cases op <;> decide) some_ other_ one_ (by omega) ?_
    cases op <;> first | cases sum; done | skip
    all_goals exact .on (phase_of .nextOperation rfl) (some (.sign _)) (numbers' := [other, 0]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [Op.sign] using rest)
  refine .on (phase_of .nextOperation rfl) none (name' := 204) (numbers' := [other, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, by rcases next_ with rfl | rfl <;> decide⟩ rfl rfl rfl ?_
  refine .on (phase_of .nextOperation rfl) none (name' := 208) (numbers' := [other, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, by cases op <;> first | cases sum; done | decide⟩ rfl rfl rfl ?_
  cases bracket
  · refine .on (phase_of .nextOperation rfl) none (name' := 238) (numbers' := [other, one, 0, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .head _⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) none (numbers' := [10, one, 1, op.code + 1, other]) (by room) (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using written)
  · refine .on (phase_of .nextOperation rfl) none (name' := 239) (numbers' := [other, one, 1, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .tail _ (.head _)⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) (some (.sign open_)) (numbers' := [10, one, 1, op.code + 1, other]) (by room) (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using written)

theorem result_written [Taught .textLine phases] [Taught .expressions phases] {result next : Nat} (next_ : Ends next) {bracket : Bool} (result_ : 10 * result < 10 ^ places) {queue : List Letter} (some_queue : next = close → queue ≠ [])
    (rest : Copying phases places answer_ (after_ bracket next queue (spelled result) True)) : Leads phases places answer_ exResult [result, bracket.toNat] (.sign next :: queue) := by
  have := Bool.toNat_lt bracket
  have writes : ∀ {letter : Letter} {queue : List Letter}, Copying phases places answer_ (letter :: queue ++ spelled result) → Leads phases places answer_ wrRaise [10, result, 1, 8, 0] (letter :: queue) := fun rest =>
    .writes (next := exCopy) (by decide) (by decide) some_ (by omega) result_ (by omega) (rest _ (by room))
  have plain : Copying phases places answer_ (.sign next :: (queue ++ spelled result)) → Leads phases places answer_ 250 [result, 0] (.sign next :: queue) := fun rest =>
    .on (phase_of .expressions rfl) none (numbers' := [10, result, 1, 8, 0]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using writes rest)
  by_cases closes : next = close
  · subst closes
    refine .on (phase_of .expressions rfl) none (name' := 247) (numbers' := [result, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, by decide⟩ rfl rfl rfl ?_
    cases bracket
    · refine .on (phase_of .expressions rfl) none (name' := 250) (numbers' := [result, 0]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .head _⟩ rfl rfl rfl ?_
      simpa using plain (by simpa [after_, opening] using rest)
    · refine .on (phase_of .expressions rfl) none (name' := 251) (numbers' := [result, 1]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .tail _ (.head _)⟩ rfl rfl rfl ?_
      obtain ⟨letter, queue, rfl⟩ := List.exists_cons_of_ne_nil (some_queue rfl)
      exact .on (phase_of .expressions rfl) none (numbers' := [10, result, 1, 8, 0]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using writes (by simpa [after_] using rest))
  · refine .on (phase_of .expressions rfl) none (name' := 248) (numbers' := [result, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, ?_⟩ rfl rfl rfl ?_
    · simp only [Ends, List.mem_cons, List.not_mem_nil, or_false] at next_
      rcases next_ with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl closes
    cases bracket
    · refine .on (phase_of .expressions rfl) none (name' := 250) (numbers' := [result, 0]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .head _⟩ rfl rfl rfl ?_
      simpa using plain (by simpa [after_, opening] using rest)
    · refine .on (phase_of .expressions rfl) none (name' := 252) (numbers' := [result, 1]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, .tail _ (.head _)⟩ rfl rfl rfl ?_
      exact .on (phase_of .expressions rfl) (some (.sign open_)) (numbers' := [10, result, 1, 8, 0]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa using writes (by simpa [after_, opening, closes] using rest))

/-- The operation is worked out. -/
theorem worked_out [Taught .textLine phases] [Taught .nextOperation phases] [Taught .longMultiplication phases] [Taught .longDivision phases] [Taught .expressions phases] {op : Op} {one other next : Nat} (fine : op.Fine one other) (next_ : Ends next) (first : op.level = 0 → next ≠ times ∧ next ≠ over) {bracket : Bool} (fits : 10 * ((one + 2) * (other + 2)) < 10 ^ places) {queue : List Letter}
    (rest : Leads phases places answer_ exResult [op.apply one other, bracket.toNat] (.sign next :: queue)) : Leads phases places answer_ exSecond [other, one, bracket.toNat, op.code] (.sign next :: queue) := by
  have := Bool.toNat_lt bracket
  have code_ : op.code < 5 := by cases op <;> decide
  have product : (one + 2) * (other + 2) = one * other + 2 * one + 2 * other + 4 := by grind
  have now_ : Leads phases places answer_ 205 [other, one, bracket.toNat, op.code] (.sign next :: queue) := by
    refine .on (phase_of .expressions rfl) none (name' := 240 + op.code) (numbers' := [other, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, by cases op <;> decide⟩ rfl rfl rfl ?_
    cases op with
    | add => exact .on (phase_of .expressions rfl) none (numbers' := [one + other, bracket.toNat]) (by room) (.add nofun nofun find find) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [Op.apply] using rest)
    | sub => exact .on (phase_of .expressions rfl) none (numbers' := [one - other, bracket.toNat]) (by room) (.take nofun nofun find find fine) (by rintro _ ⟨⟩; omega) rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [Op.apply] using rest)
    | mul =>
      refine .on (phase_of .expressions rfl) none (name' := mulCheck) (numbers' := [other, 0, one, 0, 7, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl ?_
      intro past
      obtain ⟨todo, rest⟩ := rest past
      refine ⟨todo, times_does (next := exResult) (by decide) (by decide) some_ (by omega) (by omega) ?_ (by omega) (by simpa [Op.apply] using rest)⟩
      have wide : 10 ^ width other ≤ 10 * (other + 1) := by
        obtain ⟨more, is_⟩ : ∃ more, width other = more + 1 := ⟨width other - 1, by have := width_pos other; omega⟩
        have := (lt_width_iff (number := other) (place := more)).mp (by omega)
        rw [is_, Nat.pow_succ, Nat.mul_comm]
        refine Nat.mul_le_mul_left _ ?_
        rcases this with rfl | some_more
        · simp
        · exact Nat.le_succ_of_le (Nat.le_of_not_lt fun less => some_more (Nat.div_eq_of_lt less))
      have := Nat.mul_le_mul_left one wide
      have : one * (10 * (other + 1)) = 10 * (one * other) + 10 * one := by grind
      omega
    | div =>
      have quotient := Nat.div_le_self one other
      have less := Nat.mod_lt one (show 0 < other from fine)
      refine .on (phase_of .expressions rfl) none (name' := divUp) (numbers' := [one, other, 0, other, 8, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl ?_
      have back : Leads phases places answer_ exDivided [one % other, 0, other, bracket.toNat, one / other] (.sign next :: queue) :=
        .on (phase_of .expressions rfl) none (numbers' := [one / other, bracket.toNat]) (by room) .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [Op.apply] using rest)
      intro past
      obtain ⟨todo, back⟩ := back past
      exact ⟨todo, divided_does (next := exDivided) (by decide) (by decide) some_ (by omega) fine (by omega) (by omega) (by simpa using back)⟩
  by_cases late : next = times ∨ next = over
  · have high : op = .mul ∨ op = .div := by
      cases op <;> first | exact .inl rfl | exact .inr rfl | exact absurd late (not_or.mpr (first rfl))
    refine .on (phase_of .nextOperation rfl) none (name' := 204) (numbers' := [other, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, by rcases late with rfl | rfl <;> decide⟩ rfl rfl rfl ?_
    exact .on (phase_of .nextOperation rfl) none (name' := 205) (numbers' := [other, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, some_, by decide, _, rfl, by rcases high with rfl | rfl <;> decide⟩ rfl rfl rfl (by simpa using now_)
  · refine .on (phase_of .nextOperation rfl) none (name' := 205) (numbers' := [other, one, bracket.toNat, op.code]) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, ?_⟩ rfl rfl rfl (by simpa using now_)
    simp only [Ends, List.mem_cons, List.not_mem_nil, or_false] at next_
    rcases next_ with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd (.inl rfl) late | exact absurd (.inr rfl) late

/-! The whole expression. -/

/-- The number at the beginning of an expression is read, or its first bracket is waiting. After the number comes the next operation, and at the beginning of a product or quotient that is × or ÷. -/
def Begins (phases : List (Nat × Phase)) (places answer_ : Nat) (expression : Expr) (bracket : Bool) (behind : List Letter) : Prop :=
  (∃ inside, printed_ 0 expression = .sign open_ :: inside ∧ Leads phases places answer_ exFirst [0, 1] (inside ++ (behind ++ opening bracket))) ∨
  ∃ number sign inside, number < 10 ^ places ∧ printed_ 0 expression = spelled number ++ .sign sign :: inside ∧ (level expression = 1 → sign = times ∨ sign = over) ∧
    Leads phases places answer_ exFirst [number, bracket.toNat] (.sign sign :: (inside ++ behind))

theorem Begins.good [Taught .nextOperation phases] {expression : Expr} {bracket : Bool} {behind : List Letter} (begins : Begins phases places answer_ expression bracket behind) : Leads phases places answer_ exFirst [0, bracket.toNat] (printed_ 0 expression ++ behind) := by
  rcases begins with ⟨inside, is_, good⟩ | ⟨number, sign, inside, small, is_, _, good⟩
  · rw [is_]; exact to_bracket ten some_ (by simpa using good)
  · rw [is_, List.append_assoc]
    exact reads_number (fun few small rest => first_digit ten (Bool.toNat_lt bracket) few small rest) small (by simpa using good)

/-- One pass over the line. If the learner gets to the answer from the line with one operation less, then they get there from this line. -/
theorem pass [Taught .textLine phases] [Taught .nextOperation phases] [Taught .longMultiplication phases] [Taught .longDivision phases] [Taught .expressions phases] {expression next : Expr} (steps : WorksOut expression next) : 10 * bound expression < 10 ^ places → ∀ {bracket : Bool} {sign : Nat} {queue : List Letter}, Ends sign → (level expression = 0 → sign ≠ times ∧ sign ≠ over) → (sign = close → queue ≠ []) →
    Copying phases places answer_ (after_ bracket sign queue (printed_ 0 next) (Single next)) → Begins phases places answer_ expression bracket (.sign sign :: queue) := by
  have opens : ∀ bracket : Bool, ∀ letter ∈ opening bracket, Plain letter := by
    intro bracket letter member
    cases bracket <;> cases member
    · exact ⟨by decide, by decide⟩
    · rename_i member; cases member
  have signs : ∀ op : Op, Plain (.sign op.sign) ∧ Ends op.sign ∧ op.sign ≠ close := by
    intro op; cases op <;> exact ⟨⟨by decide, by decide⟩, by simp [Ends, Op.sign], by decide⟩
  induction steps with
  | here op one other fine =>
    intro fits bracket sign queue ends first some_queue rest
    rw [bound_make, bound, bound] at fits
    have small : one + 2 ≤ (one + 2) * (other + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have small' : other + 2 ≤ (one + 2) * (other + 2) := Nat.le_mul_of_pos_left _ (by omega)
    have result_ := apply_bound op one other
    rw [level_make] at first
    refine .inr ⟨one, op.sign, printed_ (op.level + 1) (.literal other), by omega, by rw [print_make, print_literal], ?_, to_operation ten (by omega) ?_⟩
    · rw [level_make]; cases op <;> simp [Op.level, Op.sign]
    · rw [print_literal]
      refine reads_number (fun few small rest => second_digit ten (by omega) (Bool.toNat_lt bracket) (by cases op <;> decide) few small rest) (by omega) ?_
      exact worked_out ten some_ fine ends first fits (result_written ten some_ ends (by omega) some_queue (by simpa [print_literal, Single, level, after_] using rest))
  | @left op expression next other steps ih =>
    intro fits bracket sign queue ends first some_queue rest
    rw [after_open (not_single _ _ _), print_make] at rest
    have least := two_le_bound other
    have fits : 10 * bound expression < 10 ^ places := by
      rw [bound_make] at fits
      have := Nat.le_mul_of_pos_right (bound expression) (show 0 < bound other by omega); omega
    have levels := steps_level steps
    obtain ⟨plain, ends', off⟩ := signs op
    by_cases needs : level expression < op.level
    · /- The first part is in brackets. -/
      have few : op.level ≤ 2 := by cases op <;> decide
      refine .inl ⟨printed_ 0 expression ++ .sign close :: .sign op.sign :: printed_ (op.level + 1) other, by rw [print_make, print_in needs few]; simp, ?_⟩
      have := (ih fits (bracket := true) (sign := close) (queue := .sign op.sign :: (printed_ (op.level + 1) other ++ (.sign sign :: queue ++ opening bracket))) (by simp [Ends]) (fun _ => ⟨by decide, by decide⟩) nofun ?_).good ten some_
      · simpa using this
      · have copied : Copying phases places answer_ (.sign op.sign :: (printed_ (op.level + 1) other ++ (.sign sign :: queue ++ opening bracket ++ printed_ op.level next))) := by
          refine copies (letters := .sign op.sign :: printed_ (op.level + 1) other) ?_ (by simpa using rest)
          rintro _ (_ | ⟨_, member⟩)
          · exact plain
          · exact print_plain_letters _ _ _ member
        by_cases single : Single next
        · rw [after_, ite_eq_left ⟨rfl, rfl, single⟩]
          rw [single_print single] at copied
          simpa using copied
        · have same : level next = level expression := levels.2.resolve_right (by rintro ⟨_, rfl⟩; exact single rfl)
          rw [after_open single]
          refine copy_one close_plain ?_
          rw [print_in (by omega) few] at copied
          simpa [opening] using copied
    · have same : printed_ op.level next = printed_ 0 next := by
        rcases levels.2 with same | ⟨_, rfl⟩
        · exact print_plain (by omega)
        · exact single_print (show Single (.literal _) from rfl) _
      rw [same] at rest
      have begins := ih fits (bracket := bracket) (sign := op.sign) (queue := printed_ (op.level + 1) other ++ .sign sign :: queue) ends' (fun low => by
        have : op.level = 0 := by omega
        cases op <;> first | cases this; done | exact ⟨by decide, by decide⟩) (fun is_ => absurd is_ off) (by
        rw [after_, ite_eq_right fun all => off all.2.1]
        refine copies (letters := .sign op.sign :: printed_ (op.level + 1) other) ?_ (queue := .sign sign :: queue ++ (opening bracket ++ printed_ 0 next)) (by simpa using rest) |> fun this => by simpa using this
        rintro _ (_ | ⟨_, member⟩)
        · exact plain
        · exact print_plain_letters _ _ _ member)
      rcases begins with ⟨inside, is_, good⟩ | ⟨number, sign', inside, small, is_, product, good⟩
      · exact .inl ⟨inside ++ .sign op.sign :: printed_ (op.level + 1) other, by rw [print_make, print_plain (by omega), is_]; rfl, by simpa using good⟩
      · refine .inr ⟨number, sign', inside ++ .sign op.sign :: printed_ (op.level + 1) other, small, by rw [print_make, print_plain (by omega), is_]; simp, fun high => product ?_, by simpa using good⟩
        rw [level_make] at high; omega
  | @right op one expression next steps ih =>
    intro fits bracket sign queue ends first some_queue rest
    rw [after_open (not_single _ _ _), print_make, print_literal] at rest
    rw [level_make] at first
    rw [bound_make, bound] at fits
    have least := two_le_bound expression
    have one_ : one + 2 ≤ (one + 2) * bound expression := Nat.le_mul_of_pos_right _ (by omega)
    have fits : 10 * bound expression < 10 ^ places := by
      have := Nat.le_mul_of_pos_left (bound expression) (show 0 < one + 2 by omega); omega
    have levels := steps_level steps
    have few : op.level + 1 ≤ 2 := by cases op <;> decide
    refine .inr ⟨one, op.sign, printed_ (op.level + 1) expression, by omega, by rw [print_make, print_literal], ?_, to_operation ten (by omega) ?_⟩
    · rw [level_make]; cases op <;> simp [Op.level, Op.sign]
    by_cases needs : level expression < op.level + 1
    · /- The second part is in brackets. -/
      rw [print_in needs few]
      have := (ih fits (bracket := true) (sign := close) (queue := .sign sign :: queue ++ (opening bracket ++ (spelled one ++ [.sign op.sign]))) (by simp [Ends]) (fun _ => ⟨by decide, by decide⟩) nofun ?_).good ten some_
      · exact second_bracket ten some_ (op := op) (one := one) (bracket := bracket) (queue := printed_ 0 expression ++ [.sign close] ++ .sign sign :: queue) (by omega) (by simpa using this)
      · by_cases single : Single next
        · rw [after_, ite_eq_left ⟨rfl, rfl, single⟩]
          rw [single_print single] at rest
          simpa using rest
        · have same : level next = level expression := levels.2.resolve_right (by rintro ⟨_, rfl⟩; exact single rfl)
          rw [after_open single]
          refine copy_one close_plain ?_
          rw [print_in (by omega) few] at rest
          simpa [opening] using rest
    · /- The second part is a product or quotient after a plus or minus. -/
      have sum : op.level = 0 := by omega
      have high : level expression = 1 := by omega
      have same : printed_ (op.level + 1) next = printed_ 0 next := by
        rcases levels.2 with same | ⟨_, rfl⟩
        · exact print_plain (by omega)
        · exact single_print (show Single (.literal _) from rfl) _
      rw [same] at rest
      rw [print_plain (by omega)]
      have begins := ih fits (bracket := false) (sign := sign) (queue := queue ++ (opening bracket ++ (spelled one ++ [.sign op.sign]))) ends (fun low => by omega) (fun is_ => by simp) (by
        rw [after_, ite_eq_right (by simp)]
        simpa [opening] using rest)
      rcases begins with ⟨inside, is_, good⟩ | ⟨number, sign', inside, small, is_, product, good⟩
      · rw [is_]
        exact second_bracket ten some_ (op := op) (one := one) (bracket := bracket) (queue := inside ++ .sign sign :: queue) (by omega) (by simpa [opening] using good)
      · rw [is_, List.append_assoc]
        refine reads_number (fun few small rest => second_digit ten (by omega) (Bool.toNat_lt bracket) (by cases op <;> decide) few small rest) small ?_
        exact pass_sum ten some_ sum (product high) (queue := inside ++ .sign sign :: queue) (by omega) small (by simpa using good)

/-- The learner gets to the value of an expression. -/
theorem expression_does [Taught .textLine phases] [Taught .nextOperation phases] [Taught .longMultiplication phases] [Taught .longDivision phases] [Taught .expressions phases] : ∀ {steps : Nat} {expression : Expr}, size expression ≤ steps → expression.Evaluates answer_ → 10 * bound expression < 10 ^ places → Leads phases places answer_ exFirst [0, 0] (printed_ 0 expression ++ [.sign equals]) := by
  intro steps
  induction steps with
  | zero =>
    intro expression small is_ fits
    rcases steps_on is_ with rfl | ⟨_, _, _, less⟩
    · rw [bound] at fits
      rw [print_literal]
      refine reads_number (fun few small rest => first_digit ten (by decide) few small rest) (by omega) fun past => ?_
      refine ⟨[], .go (name' := 201) (numbers' := [answer_, 0]) ?_ named (phase_of .nextOperation rfl) (by room) .nothing nofun rfl (by decide) (by found) ⟨by decide, _, _, rfl, by decide⟩ rfl rfl⟩
      refine .finish named (phase_of .expressions rfl) some_ (by room) (by simp; omega) rfl rfl rfl ?_ nofun (by simp) nofun
      simp only [List.forall_mem_singleton]; exact ⟨by decide, by decide, by decide, _, rfl, find⟩
    · omega
  | succ steps ih =>
    intro expression small is_ fits
    by_cases few : size expression ≤ steps
    · exact ih few is_ fits
    rcases steps_on is_ with rfl | ⟨next, steps_, same, less⟩
    · exact absurd (Nat.zero_le _) few
    have rest := ih (by omega) same (by have := steps_bound steps_; omega)
    refine (pass ten some_ steps_ fits (bracket := false) (sign := equals) (queue := []) (by simp [Ends]) (fun _ => ⟨by decide, by decide⟩) nofun ?_).good ten some_
    rw [after_, ite_eq_right (by simp)]
    intro numbers small
    refine .on (phase_of .expressions rfl) none (name' := 259) (numbers' := []) (sources := []) small .nothing nofun rfl (by decide) (by found) ⟨by decide, by decide⟩ rfl rfl rfl ?_
    exact .on (phase_of .expressions rfl) (some (.sign equals)) (numbers' := [0, 0]) nofun .nothing nofun rfl (by decide) (by found) rfl rfl rfl rfl (by simpa [opening] using rest)

end Work

/-! The text says which expression it is. -/

/-- These are numbers and signs of expressions, and no number follows directly after another. -/
def Apart : List Sheets.Token → Prop
  | [] => True
  | .number _ :: others => NoDigit (others.flatMap lettersOf) ∧ Apart others
  | .symbol sign :: others => symbolSign sign ≠ equals ∧ Apart others
  | .decimal _ :: _ => False

theorem line_apart : ∀ (expression : Expr) (at_ : Nat) {others : List Sheets.Token}, Apart others → NoDigit (others.flatMap lettersOf) → Apart (Sheets.line at_ expression ++ others) := by
  have within : ∀ (needed : Bool) {inside : List Sheets.Token}, (∀ {others : List Sheets.Token}, Apart others → NoDigit (others.flatMap lettersOf) → Apart (inside ++ others)) →
      ∀ {others : List Sheets.Token}, Apart others → NoDigit (others.flatMap lettersOf) → Apart (Sheets.bracket needed inside ++ others) := by
    intro needed inside all others apart ends
    cases needed
    · exact all apart ends
    · simp only [Sheets.bracket, ite_true, List.cons_append, List.append_assoc]
      exact ⟨by decide, all ⟨by decide, apart⟩ trivial⟩
  intro expression
  induction expression with
  | literal value => exact fun _ _ apart ends => ⟨ends, apart⟩
  | add _ _ first second | subtract _ _ first second | multiply _ _ first second | divide _ _ first second =>
    intro at_
    rw [Sheets.line]
    refine within _ fun apart ends => ?_
    rw [List.append_assoc]
    exact first _ ⟨by decide, second _ apart ends⟩ trivial

theorem apart_once : ∀ {one other : List Sheets.Token}, Apart one → Apart other → one.flatMap lettersOf = other.flatMap lettersOf → one = other := by
  intro one
  induction one with
  | nil =>
    intro other _ apart same
    cases other with
    | nil => rfl
    | cons token others =>
      cases token with
      | decimal => exact apart.elim
      | symbol => cases same
      | number value => obtain ⟨_, _, is_⟩ := spelled_some value; simp only [List.flatMap_cons, lettersOf, is_] at same; cases same
  | cons token tokens ih =>
    intro other apart apart' same
    cases token with
    | decimal => exact apart.elim
    | number value =>
      obtain ⟨_, _, is_⟩ := spelled_some value
      cases other with
      | nil => simp only [List.flatMap_cons, lettersOf, is_] at same; cases same
      | cons token' others =>
        cases token' with
        | decimal => exact apart'.elim
        | symbol => simp only [List.flatMap_cons, lettersOf, is_] at same; cases same
        | number value' =>
          simp only [List.flatMap_cons, lettersOf] at same
          obtain ⟨rfl, others_⟩ := spelled_once apart.1 apart'.1 same
          rw [ih apart.2 apart'.2 others_]
    | symbol sign =>
      cases other with
      | nil => cases same
      | cons token' others =>
        cases token' with
        | decimal => exact apart'.elim
        | number value => obtain ⟨_, _, is_⟩ := spelled_some value; simp only [List.flatMap_cons, lettersOf, is_] at same; cases same
        | symbol sign' =>
          simp only [List.flatMap_cons, lettersOf, List.singleton_append, List.cons.injEq, Letter.sign.injEq] at same
          have : sign = sign' := by
            have := apart.1; have := apart'.1; have := same.1
            cases sign <;> cases sign' <;> first | rfl | contradiction
          rw [this, ih apart.2 apart'.2 same.2]

theorem print_once {one other : Expr} (same : printed_ 0 one = printed_ 0 other) : one = other := by
  have apart : ∀ expression, Apart (Sheets.line 0 expression) := fun expression => by simpa using line_apart expression 0 (others := []) trivial trivial
  exact Sheets.lines_differ (apart_once (apart one) (apart other) same)

def expressionQuestion : Question EvalExprInput where
  name _ := 199
  inputs _ := []
  text input := printed_ 0 input.val ++ [.sign equals]
  places input := width (bound input.val) + 1
  count := 0
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits _ := nofun
  same_ _ _ _ same := Subtype.ext (print_once (List.append_cancel_right (sheet_text same)))

/-- The expression is written in the text, with an equals sign after it. The answer goes in row 3. -/
def expressionNotation : Notation EvalExprInput Nat Mark := expressionQuestion.numbers 3 (answers := 1) (fun result => [result]) (fun _ => rfl) (by simp)

variable {phases : List (Nat × Phase)} [Distinct phases]

theorem expression_right [Taught .textLine phases] [Taught .nextOperation phases] [Taught .longMultiplication phases] [Taught .longDivision phases] [Taught .expressions phases] (input : EvalExprInput) {value : Nat} (is_ : input.val.Evaluates value) : ComesTo phases expressionNotation input value := by
  have least := two_le_bound input.val
  have some_ : 0 < width (bound input.val) + 1 := Nat.succ_pos _
  have fits : 10 * bound input.val < 10 ^ (width (bound input.val) + 1) := by have := lt_width (bound input.val); rw [Nat.pow_succ]; omega
  have below : ∀ {steps : Nat} {expression : Expr}, size expression ≤ steps → expression.Evaluates value → value + 2 ≤ bound expression := by
    intro steps
    induction steps with
    | zero =>
      intro expression small is_
      rcases steps_on is_ with rfl | ⟨_, _, _, less⟩
      · exact Nat.le_refl _
      · omega
    | succ steps ih =>
      intro expression small is_
      rcases steps_on is_ with rfl | ⟨_, steps_, same, less⟩
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) same) (steps_bound steps_)
  have value_ := below (Nat.le_refl _) is_
  obtain ⟨todo, does⟩ := expression_does (phases := phases) (by omega) some_ (Nat.le_refl _) is_ fits []
  have small : value < 10 ^ (width (bound input.val) + 1) := by omega
  refine .numbers_after (form := formOf [(3, value)]) (verdict := formOf []) (todo := todo) ?_ (fun row number is' => ?_) nofun fun index number is' => ?_
  · exact .go (name' := exFirst) (numbers' := [0, 0]) does named (phase_of .nextOperation rfl) nofun .nothing nofun rfl (by decide)
      (.cons ⟨rfl, Nat.succ_pos _, Nat.pow_pos (by decide)⟩ (.cons ⟨rfl, Nat.succ_pos _, Nat.pow_pos (by decide)⟩ .nil)) rfl rfl rfl
  · cases row <;> cases is'
  · cases index with
    | zero => cases is'; exact ⟨rfl, small⟩
    | succ index => cases is'

end Ink.Ledger
