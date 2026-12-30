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

inductive Kind where | before | after

def content (most : Nat) : Content (fun _ : Unit => Amount most) (fun _ => Nat) where
  Kind := Kind
  Value _ := Nat
  question _ amount := [⟨.before, amount.val⟩]
  answer _ after := [⟨.after, after⟩]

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
  right amount page := page.at (0, 2) = none ∧ page.at (-1, 1) = none ∧ (List.range (amount + 2)).all fun (place : Nat) => page.at (place, 1) = if place < amount + 1 then some .after else none

def copying : List (Entry Stroke) := steps [see [((0, 0), some .before)] (0, 1) .after, see [((0, 0), some .before)] (1, 1) .after]

/-! How each DAG asks the task. -/

theorem asks_same {most : Nat} (question : Nat) : tasks most () question ↔ ∃ input : Amount most, question = input.val :=
  ⟨fun here => ⟨⟨_, here⟩, rfl⟩, fun ⟨input, same⟩ => same ▸ input.property⟩

def withDigits (most : Nat) (some_) : Asks (oneMore most some_) (content most) digits (tasks most) :=
  .plain (fun | .before, value => [.before value] | .after, value => [.after value])
    (fun kind _ _ same => by cases kind <;> exact by injection List.singleton_inj.mp same)
    (fun _ => { value := fun _ => { first := (0, 0), step := (0, 1) }, answer := fun index => { first := (0, 1 + index), step := (0, 1) } })
    (fun _ => ⟨fun _ same => (by cases same), fun _ => ⟨rfl, rfl⟩⟩)
    (fun _ input => input.val) (fun _ => asks_same) (fun _ _ _ => rfl) (fun _ _ => Sheet.apart_one) (by
      intro _ input page fine
      simp only [digits, decide_eq_true_eq] at fine
      refine ⟨_, rfl, fun index value here => ?_, Sheet.separate_one, fine.2⟩
      match index with
      | 0 => 
        cases here
        refine ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place few => ?_, by decide, fun given => (by simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Track.front, Place.site, Page.at] at given)⟩
        · match place with | 0 => exact fine.1 | 1 => exact fine.2
        · match place with | 0 | 1 => simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, Page.at]
      | _ + 1 => cases here)

theorem row {mark : Stroke} (value : Nat) : ((List.replicate value mark).zipIdx.flatMap fun (mark, place) => [(((place : Int), (0 : Int)), mark)]) =
    (List.range value).map fun (place : Nat) => (((place : Int), (0 : Int)), mark) := by
  have all : ∀ start, ((List.replicate value mark).zipIdx start).flatMap (fun (mark, place) => [(((place : Int), (0 : Int)), mark)]) =
      (List.range' start value).map fun (place : Nat) => (((place : Int), (0 : Int)), mark) := by
    induction value with
    | zero => intro start; rfl
    | succ value ih => intro start; rw [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons, ih, List.range'_succ]; rfl
  rw [all 0, List.range_eq_range']

def withStrokes (most : Nat) (some_) : Asks (oneMore most some_) (content most) strokes (tasks most) :=
  .plain (fun | .before, value => List.replicate value .before | .after, value => List.replicate value .after)
    (fun kind _ _ same => by cases kind <;> exact List.length_replicate.symm.trans ((congrArg List.length same).trans List.length_replicate))
    (fun _ => { value := fun _ => { first := (0, 0), step := (1, 0) }, answer := fun index => { first := (0, 1 + index), step := (1, 0) } })
    (fun _ => ⟨fun _ same => (by cases same), fun _ => ⟨rfl, rfl⟩⟩)
    (fun _ input => input.val) (fun _ => asks_same) (fun _ input site => by
      have := row (mark := .before) input.val
      simp [strokes, content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, ← this]) (fun _ _ => Sheet.apart_one) (by
      intro _ input page fine
      simp only [strokes, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fine
      refine ⟨_, rfl, fun index value here => ?_, Sheet.separate_one, fine.1⟩
      match index with
      | 0 =>
        cases here
        refine ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place _ => ?_, by decide, fun _ mark here => absurd (here.symm.trans fine.2.1) nofun⟩
        rotate_left
        · have := row (mark := .before) input.val
          simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, Page.at]
        simp only [List.length_replicate] at few
        have := fine.2.2 place (by omega)
        simp only [Track.at, Place.site, Int.mul_one, Int.zero_add, Int.mul_zero, Int.add_zero, Int.natCast_zero]
        rw [this, List.getElem?_replicate]
      | _ + 1 => cases here)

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

def digits_cover (some_) : Covers (oneMore 3 some_) (content 3) (one digits 3 (facts 3)) := ⟨withDigits 3 some_, one_valid (count := 4) (by decide +kernel)⟩
def strokes_cover (some_) : Covers (oneMore 3 some_) (content 3) (one strokes 3 copying) := ⟨withStrokes 3 some_, one_valid (count := 4) (by decide +kernel)⟩

end Ink.Tallies
