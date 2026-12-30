import Sheets
import Filling

/-! Two DAGs with different notations for the same task: say how many there are when one more comes. One writes the amounts as digits and learns
each answer by heart. The other makes a stroke for each thing.

Both cover the task for amounts up to 3. A question looks different in each, and so does a right answer, but the task that they cover is the same. -/

set_option autoImplicit false

namespace Ink.Tallies

open Mastery

/-- From 1 up to this many. -/
def Amount (most : Nat) : Type := {amount : Nat // amount ∈ (List.range most).map (· + 1)}

def oneMore (most : Nat) (some_ : 1 ∈ (List.range most).map (· + 1)) (_ : Unit) : Contracts.Task (Amount most) Nat :=
  ⟨⟨⟨1, some_⟩⟩, fun amount after => after = amount.val + 1, fun _ => ⟨_, rfl⟩⟩

def alone : SkillModel.MasteryDAG Unit where
  vertices := [()]
  nodup := by decide
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp

def tasks (most : Nat) : Unit → Nat → Prop := fun _ amount => amount ∈ (List.range most).map (· + 1)

/-! Digits. The answer goes below, in another colour. -/

inductive Digit where | before (value : Nat) | after (value : Nat)
deriving DecidableEq

def digits : Subject Digit Nat where
  page amount := [((0, 0), .before amount)]
  right amount page := page.at (0, 1) = some (.after (amount + 1)) ∧ page.at (0, 2) = none

def facts (most : Nat) : List (Entry Digit) := steps ((List.range most).map fun amount => see [((0, 0), some (.before (amount + 1)))] (0, 1) (.after (amount + 2)))

/-! Strokes, from left to right. Under each stroke goes another one, and one more to the right of that. -/

inductive Stroke where | before | after
deriving DecidableEq

def strokes : Subject Stroke Nat where
  page amount := (List.range amount).map fun (place : Nat) => ((place, 0), .before)
  right amount page := (List.range (amount + 2)).all fun (place : Nat) => page.at (place, 1) = if place < amount + 1 then some .after else none

def copying : List (Entry Stroke) := steps [see [((0, 0), some .before)] (0, 1) .after, see [((0, 0), some .before)] (1, 1) .after]

/-! How each DAG asks the task. -/

theorem asks_same {most : Nat} (question : Nat) : tasks most () question ↔ ∃ input : Amount most, question = input.val :=
  ⟨fun here => ⟨⟨_, here⟩, rfl⟩, fun ⟨input, same⟩ => same ▸ input.property⟩

/-- One sign for each number. -/
def digitNotation (most : Nat) : Notation (Amount most) Nat Digit where
  question amount := digits.page amount.val
  words after := [[.after after]]
  line _ _ place := (0, 1 + place)
  questions_differ same := Subtype.ext (Digit.before.inj (Option.some.inj (congrFun same (0, 0))))
  answers_differ first second := Digit.after.inj (List.singleton_inj.mp (write_once (Layout.reads_one first rfl) (Layout.reads_one second rfl)))

def withDigits (most : Nat) (some_) : Asks (oneMore most some_) digits (tasks most) where
  notations _ := digitNotation most
  ask _ amount := amount.val
  every _ := asks_same
  drawn _ _ := rfl
  right _ amount last fine := by
    simp only [digits, decide_eq_true_eq] at fine
    refine ⟨_, rfl, Layout.shows_one rfl <| shows_write.mpr fun place few => ?_⟩
    match place with
    | 0 => exact fine.1
    | 1 => exact fine.2

theorem strokes_at (amount place : Nat) : (strokes.page amount).at (place, 0) = if place < amount then some .before else none := by
  have built := Page.at_built (fun _ : Site => some Stroke.before) ((List.range amount).map fun (place : Nat) => ((place : Int), (0 : Int))) (place, 0)
  simp only [List.filterMap_map, Function.comp_def, Option.map_some, List.filterMap_eq_map', List.mem_map, List.mem_range, Prod.mk.injEq, and_true, Int.natCast_inj, exists_eq_right] at built
  exact built

/-- A stroke for each thing, and a blank after the last. -/
def strokeNotation (most : Nat) : Notation (Amount most) Nat Stroke where
  question amount := strokes.page amount.val
  words after := [List.replicate after .after]
  line _ _ place := (place, 1)
  questions_differ {one other} same := Subtype.ext (by
    have first := (strokes_at one.val one.val).symm.trans ((congrFun same _).trans (strokes_at other.val one.val))
    have second := (strokes_at one.val other.val).symm.trans ((congrFun same _).trans (strokes_at other.val other.val))
    simp at first second; omega)
  answers_differ {_ one other _} first second := by
    have := congrArg List.length (write_once (Layout.reads_one first rfl) (Layout.reads_one second rfl))
    simpa [fill] using this

def withStrokes (most : Nat) (some_) : Asks (oneMore most some_) strokes (tasks most) where
  notations _ := strokeNotation most
  ask _ amount := amount.val
  every _ := asks_same
  drawn _ _ := rfl
  right _ amount last fine := by
    simp only [strokes, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fine
    refine ⟨_, rfl, Layout.shows_one rfl <| shows_write.mpr fun place few => ?_⟩
    have few : place ≤ amount.val + 1 := by simpa [fill, strokeNotation] using few
    exact (fine place (Nat.lt_succ_of_le few)).trans (by simp [fill, strokeNotation, List.getElem?_replicate])

/-! Both cover the task. -/

/-- A DAG with a single skill. -/
def one {Mark : Type} [DecidableEq Mark] (subject : Subject Mark Nat) (most : Nat) (rules : List (Entry Mark)) : Course (learner subject (tasks most)) Unit :=
  ⟨⟨alone, fun _ => rules⟩, fun _ => (), fun _ => List.mem_singleton.mpr rfl⟩

/-- It covers the task if every question ends right. -/
theorem one_valid {Mark : Type} [DecidableEq Mark] {subject : Subject Mark Nat} {most count : Nat} {rules : List (Entry Mark)}
    (ends : ∀ amount ∈ (List.range most).map (· + 1), EndsRight rules (subject.right amount) count (subject.start amount)) : (one subject most rules).Valid := fun tag => by
  refine ⟨?_, ?_⟩ <;> rintro ⟨amount, member⟩ <;>
    refine ⟨rules, count, fun entry => ⟨fun member => ⟨(), ?_, member⟩, fun ⟨_, _, member⟩ => member⟩, ends _ member⟩
  · exact .inl rfl
  · simp [Course.all, one, alone]

def digits_cover (some_) : Covers (oneMore 3 some_) (one digits 3 (facts 3)) := ⟨withDigits 3 some_, one_valid (count := 4) (by decide +kernel)⟩
def strokes_cover (some_) : Covers (oneMore 3 some_) (one strokes 3 copying) := ⟨withStrokes 3 some_, one_valid (count := 4) (by decide +kernel)⟩

end Ink.Tallies
