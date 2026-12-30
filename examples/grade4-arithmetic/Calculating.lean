import Adding
import Subtracting
import OneDigit
import Blocks

/-! The calculations that can be steps of a longer one: adding, taking away, and multiplying by one digit. They all stand in the same rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark Together

/-- What to do with two numbers. -/
inductive Kind where | adds | takes | times
deriving DecidableEq

def signOf : Kind → Mark | .adds => plus | .takes => minus | .times => cross

/-- The rules for adding, for taking away and for multiplying by one digit, as they are known. -/
def calculating : List (Step Mark) := (sums ++ columns) ++ Subtracting.inSteps ++ OneDigit.all

/-- The rules for one of these kinds. -/
def kindRules : Kind → List (Step Mark) | .adds => sums ++ columns | .takes => Subtracting.inSteps | .times => OneDigit.all

theorem kind_calculating (kind : Kind) : ∀ step ∈ kindRules kind, step ∈ calculating := fun step member => by
  cases kind <;> simp only [kindRules, calculating, List.mem_append] at member ⊢ <;> simp only [member, true_or, or_true]

/-! The calculation in a frame. -/

inductive Calculation where
  | add (problem : ColumnAddition.Problem)
  | take (problem : Subtracting.Problem)
  | scale (problem : OneDigit.Problem)

namespace Calculation

def first : Calculation → Nat | .add problem => problem.first | .take problem => problem.first | .scale problem => problem.first
def second : Calculation → Nat | .add problem => problem.second | .take problem => problem.second | .scale problem => problem.second
def places : Calculation → Nat | .add problem => problem.places | .take problem => problem.places | .scale problem => problem.places
def kind : Calculation → Kind | .add _ => .adds | .take _ => .takes | .scale _ => .times
def result : Calculation → Nat | .add problem => problem.first + problem.second | .take problem => problem.first - problem.second | .scale problem => problem.first * problem.second
def page : Calculation → Page Mark | .add problem => Adding.page problem | .take problem => Subtracting.page problem | .scale problem => OneDigit.page problem
def final : Calculation → Site → Option Mark | .add problem => Adding.finished problem | .take problem => Subtracting.finished problem | .scale problem => OneDigit.finished problem

/-- The rows of the marks that belong only to a calculation. -/
def own : Mark → Option Int
  | plus | minus | cross => some 0
  | adding | left _ | nine | times _ => some (-2)
  | both _ | product _ => some 2
  | lent _ => some (-1)
  | now _ => some (-3)
  | _ => none

theorem only {calculation : Calculation} {site : Site} {mark : Mark} (here : calculation.final site = some mark) :
    match mark with | digit _ | plus | carry _ | adding | both _ | minus | lent _ | left _ | nine | now _ | cross | times _ | product _ => True | _ => False := by
  cases calculation <;> simp only [final, Adding.finished, Adding.cell, Subtracting.finished, Subtracting.cell, OneDigit.finished, OneDigit.cell] at here
  all_goals
    repeat' split at here
    all_goals first | (cases here; trivial) | cases here

theorem inside {calculation : Calculation} {x y : Int} (some_ : calculation.final (x, y) ≠ none) : -calculation.places - 1 ≤ x ∧ x ≤ 0 ∧ InBlock y := by
  cases calculation <;> simp only [final, places, Adding.finished, Adding.cell, Subtracting.finished, Subtracting.cell, OneDigit.finished, OneDigit.cell, ColumnAddition.size, Subtracting.size] at some_ ⊢
  all_goals grind (splits := 20)

theorem own_row {calculation : Calculation} {x y : Int} {mark : Mark} {row : Int} (here : calculation.final (x, y) = some mark) (known : own mark = some row) : y = row := by
  have zero : ∀ {x y : Int}, (x, y) = ((0, 0) : Int × Int) → y = 0 := fun same => congrArg Prod.snd same
  cases calculation <;> simp only [final, Adding.finished, Adding.cell, Subtracting.finished, Subtracting.cell, OneDigit.finished, OneDigit.cell] at here
  all_goals
    repeat' split at here
    all_goals cases here
    all_goals cases known
    all_goals first | assumption | exact zero (by assumption)

def block (calculation : Calculation) : Block calculating own where
  page := calculation.page
  final := calculation.final
  settles := match calculation with
    | .add problem => (Adding.settles problem).wider (fun step => fun member => List.mem_append_left _ (List.mem_append_left _ member)) fun step member => by
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · exact (Adding.settles problem).fits step member
        · exact (looks_of (strange := Adding.NotAdding) (all := Subtracting.inSteps) (by decide +kernel) step member).fits (Adding.adding_only problem)
      · exact (looks_of (strange := Adding.NotAdding) (all := OneDigit.all) (by decide +kernel) step member).fits (Adding.adding_only problem)
    | .take problem => by
      have settles := (Subtracting.all_fill problem).settles
      have others : ∀ {all : List (Step Mark)}, (∀ step ∈ all, Looks NotSubtracting step) → ∀ step ∈ all, step.StaysRight (Subtracting.page problem) (Subtracting.finished problem) fun _ _ => False :=
        fun looks step member => (looks step member).fits fun site mark here => by
          simp only [Subtracting.finished, Subtracting.cell] at here
          repeat' split at here
          all_goals first | (cases here; exact id) | cases here
      refine settles.wider (fun step member => List.mem_append_left _ (List.mem_append_right _ member)) fun step member => ?_
      rcases List.mem_append.mp member with member | member
      · exact (List.mem_append.mp member).elim (others (looks_of (by decide +kernel)) step) (settles.fits step)
      · exact others (looks_of (by decide +kernel)) step member
    | .scale problem => by
      refine (OneDigit.settles problem).wider (fun step => List.mem_append_right _) fun step member => (List.mem_append.mp member).elim (fun member => ?_) ((OneDigit.settles problem).fits step)
      exact (looks_of (strange := OneDigit.Strange) (all := (sums ++ columns) ++ Subtracting.inSteps) (by decide +kernel) step member).fits (OneDigit.only problem)
  high := fun ⟨_, _⟩ there => (inside there).2.2
  row := fun ⟨_, _⟩ _ _ => own_row
  stays := by decide +kernel
  seeing := by
    intro step member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · rcases Adding.mem_below.mp member with ⟨_, _, _, _, rfl⟩ | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩ <;> exact ⟨_, _, _, rfl, _, .head _⟩
      · exact Subtracting.seeing (Subtracting.inSteps_rule step member)
    · rcases OneDigit.mem_all.mp member with ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl | rfl⟩ <;> exact ⟨_, _, _, rfl, _, .head _⟩

/-- A calculation with only some of the rules, if these are enough for it. -/
def with_ (calculation : Calculation) {rules : List (Step Mark)} (known : ∀ step ∈ rules, step ∈ calculating) (settles : Settles rules calculation.page calculation.final fun _ _ => False) : Block rules own where
  page := calculation.page
  final := calculation.final
  settles := settles
  high := calculation.block.high
  row := calculation.block.row
  stays := fun step member => calculation.block.stays step (known step member)
  seeing := fun step member => calculation.block.seeing step (known step member)

/-- The rules for its own kind are enough for a calculation. -/
theorem alone (calculation : Calculation) : Settles (kindRules calculation.kind) calculation.page calculation.final fun _ _ => False := match calculation with
  | .add problem => Adding.settles problem
  | .take problem => (Subtracting.all_fill problem).settles
  | .scale problem => OneDigit.settles problem

theorem answer (calculation : Calculation) {x : Int} (left_ : -calculation.places ≤ x) (right_ : x < 0) :
    calculation.final (x, 3) = some (digit (digitOf calculation.result (-1 - x).toNat)) := by
  have few : (-1 - x).toNat < calculation.places := by omega
  cases calculation with
  | add problem =>
    simp only [final, places, result, Adding.finished, Adding.cell, ColumnAddition.size] at few ⊢
    rw [ite_eq_right (by omega), ← Adding.digit_is]
    simp [few]
  | take problem =>
    have := Subtracting.answer_right problem (column := (-1 - x).toNat) few
    rwa [show Subtracting.site (-1 - x).toNat 3 = (x, 3) by simp only [Subtracting.site, Prod.mk.injEq, and_true]; omega] at this
  | scale problem =>
    simp only [final, places, result, OneDigit.finished, OneDigit.cell] at few ⊢
    rw [ite_eq_right (by omega), ← OneDigit.digit_is]
    simp [few]

/-- What is there before the calculation starts: the sign and both numbers. -/
theorem page_there {calculation : Calculation} {x y : Int} (there : calculation.page.at (x, y) ≠ none) :
    (x = 0 ∧ y = 0) ∨ (-calculation.places ≤ x ∧ x < 0 ∧ (y = 0 ∨ y = 1)) := by
  cases calculation with
  | add problem =>
    simp only [page, places] at there ⊢
    rw [Adding.given_at] at there
    by_cases given : Adding.Given problem (x, y)
    · simp only [Adding.Given, ColumnAddition.size, Prod.mk.injEq] at given; omega
    · rw [ite_eq_right given] at there; exact absurd rfl there
  | take problem =>
    simp only [page, places] at there ⊢
    rw [Subtracting.page, Page.at_built] at there
    split at there
    · rename_i given
      simp only [Subtracting.givenSites, Subtracting.site, Subtracting.size, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false] at given
      rcases given with given | ⟨_, _, given | given⟩ <;> omega
    · exact absurd rfl there
  | scale problem =>
    simp only [page, places] at there ⊢
    rw [OneDigit.given_at] at there
    by_cases given : OneDigit.Given problem (x, y)
    · simp only [OneDigit.Given, Prod.mk.injEq] at given; omega
    · rw [ite_eq_right given] at there; exact absurd rfl there

theorem sign_at (calculation : Calculation) : calculation.final (0, 0) = some (signOf calculation.kind) := by
  cases calculation <;> simp [final, kind, signOf, Adding.finished, Subtracting.finished, OneDigit.finished]

theorem first_at (calculation : Calculation) {x : Int} (left_ : -calculation.places ≤ x) (right_ : x < 0) :
    calculation.final (x, 0) = some (digit (digitOf calculation.first (-1 - x).toNat)) := by
  have few : (-1 - x).toNat < calculation.places := by omega
  cases calculation <;> simp only [final, places, first, Adding.finished, Adding.cell, Subtracting.finished, Subtracting.cell, OneDigit.finished, OneDigit.cell, ColumnAddition.size, Subtracting.size, Subtracting.top] at few ⊢ <;>
    grind

theorem second_at (calculation : Calculation) {x : Int} (left_ : -calculation.places ≤ x) (right_ : x < 0) :
    calculation.final (x, 1) = some (digit (digitOf calculation.second (-1 - x).toNat)) := by
  have few : (-1 - x).toNat < calculation.places := by omega
  cases calculation <;> simp only [final, places, second, Adding.finished, Adding.cell, Subtracting.finished, Subtracting.cell, OneDigit.finished, OneDigit.cell, ColumnAddition.size, Subtracting.size, Subtracting.bottom] at few ⊢ <;>
    grind

end Calculation

end Ink.Ledger
