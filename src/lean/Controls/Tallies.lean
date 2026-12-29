import Comparing
import Filling

/-! Two DAGs with different notations for the same task: say how many there are when one more comes. One writes the amounts as digits and learns each
answer by heart. The other makes a stroke for each thing.

Up to 2 things, both cost the same to learn, and digits are better. Up to 3, strokes cost less to learn, but there is more to think about and more to
do. So neither DAG is better. -/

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
def all (most : Nat) : Unit → Weights Nat := fun _ => (List.range most).map fun amount => (amount + 1, 1)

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




/-! A DAG with a single skill. -/

section One

variable {Mark : Type} [DecidableEq Mark] {subject : Subject Mark Nat} {most count : Nat} {rules : List (Entry Mark)}

def one (subject : Subject Mark Nat) (most : Nat) (rules : List (Entry Mark)) : Course (learner subject (tasks most)) Unit :=
  ⟨⟨alone, fun _ => rules⟩, fun _ => (), fun _ => List.mem_singleton.mpr rfl⟩

instance (first second : Unit) : Decidable ((one subject most rules).dag.before first second) := inferInstanceAs (Decidable False)

theorem all_mem {amount : Nat} : amount ∈ (List.range most).map (· + 1) ↔ (amount, 1) ∈ all most () := by simp [all]

theorem all_tasks {pair : Nat × Rat} (member : pair ∈ all most ()) : tasks most () pair.1 := by
  obtain ⟨amount, few, rfl⟩ := List.mem_map.mp member; exact List.mem_map.mpr ⟨amount, few, rfl⟩

theorem one_works (masters : Masters subject [] rules count (all most ()))
    (used : ∀ entry ∈ rules, ∃ pair ∈ all most (), waysWith subject rules entry count pair.1 ≠ []) : Works (one subject most rules) (all most) count where
  covers := fun tag => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨amount, member⟩ <;>
      refine ⟨rules, count, fun entry => ⟨fun member => ⟨(), ?_, member⟩, fun ⟨_, _, member⟩ => member⟩, masters.ends _ (all_mem.mp member)⟩
    · exact .inl rfl
    · simp [Course.all, one, alone]
  mastered := fun _ _ => masters
  anchored := fun _ => ⟨masters, fun pair member => ⟨pair.1, all_tasks member, rfl⟩, fun _ _ _ _ entry member _ => used entry member⟩

theorem one_everything : everything (one subject most rules) = rules := by simp [everything, one, alone]

theorem one_load : maxLoad (one subject most rules) (all most) count = load subject [] rules count (all most ()) := by
  rw [taught_only count fun _ _ => newAgain_first (by simp [one, alone])]
  simp [loadOfTaught, one, alone, highest, known]

theorem one_learning : totalLearning (one subject most rules) = learning [] rules := by
  simp [totalLearning, one, alone, known]

variable (mix : Mix (tasks most))
include mix

theorem asked {pair : Nat × Rat} (member : pair ∈ mix.problems ()) : (pair.1, 1) ∈ all most () := all_mem.mp (mix.fair () pair member).1

theorem one_enough (masters : Masters subject [] rules count (all most ())) : EnoughMoves (one subject most rules) mix count := fun _ _ member => by
  rw [one_everything]; exact masters.ends (_, 1) (asked mix member)

theorem one_tags : mix.tags = [()] := by
  have here := mix.every (); have once := mix.once
  match tags : mix.tags with
  | [] => rw [tags] at here; cases here
  | [()] => rfl
  | () :: () :: _ => rw [tags] at once; simp at once

theorem one_work : taskWork (one subject most rules) mix count = use subject [] rules count (mix.problems ()) := by
  rw [taskWork, one_tags mix, one_everything]; simp [Rat.add_zero]

end One

theorem weighted_least {weights : Weights Nat} (fair : ∀ pair ∈ weights, 0 < pair.2) (some_ : weights ≠ []) {value : Nat → Rat} {least : Rat}
    (each : ∀ pair ∈ weights, least ≤ value pair.1) : least ≤ weighted weights value := by
  rw [← weighted_const fair some_ least]
  have sums : ∀ weights : Weights Nat, (∀ pair ∈ weights, 0 < pair.2) → (∀ pair ∈ weights, least ≤ value pair.1) →
      (weights.map fun pair => pair.2 * least).sum ≤ (weights.map fun pair => pair.2 * value pair.1).sum := by
    intro weights
    induction weights with
    | nil => intro _ _; exact Rat.le_refl
    | cons first rest ih =>
      intro fair each
      simp only [List.map_cons, List.sum_cons]
      have here := Rat.mul_le_mul_of_nonneg_left (each _ (.head _)) (Rat.le_of_lt (fair _ (.head _)))
      have later := ih (fun pair member => fair pair (.tail _ member)) fun pair member => each pair (.tail _ member)
      grind
  unfold weighted
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (sums weights fair each) (Rat.le_of_lt (Rat.inv_pos.mpr (total_pos fair some_)))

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

/-! The comparison. -/

theorem digits_master_2 : Masters digits [] (facts 2) 4 (all 2 ()) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem digits_master_3 : Masters digits [] (facts 3) 4 (all 3 ()) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem strokes_master_2 : Masters strokes [] copying 4 (all 2 ()) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem strokes_master_3 : Masters strokes [] copying 4 (all 3 ()) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

abbrev byHeart (most : Nat) : Course (learner digits (tasks most)) Unit := one digits most (facts most)
abbrev byCopying (most : Nat) : Course (learner strokes (tasks most)) Unit := one strokes most copying

theorem byHeart_2 : Works (byHeart 2) (all 2) 4 := one_works digits_master_2 (by decide +kernel)
theorem byHeart_3 : Works (byHeart 3) (all 3) 4 := one_works digits_master_3 (by decide +kernel)
theorem byCopying_2 : Works (byCopying 2) (all 2) 4 := one_works strokes_master_2 (by decide +kernel)
theorem byCopying_3 : Works (byCopying 3) (all 3) 4 := one_works strokes_master_3 (by decide +kernel)

theorem numbers_2 : totalLearning (byHeart 2) = 4 ∧ maxLoad (byHeart 2) (all 2) 4 = 3 ∧ totalLearning (byCopying 2) = 4 ∧ maxLoad (byCopying 2) (all 2) 4 = 4 := by
  rw [one_learning, one_learning, one_load, one_load]; decide +kernel

theorem numbers_3 : totalLearning (byHeart 3) = 6 ∧ maxLoad (byHeart 3) (all 3) 4 = 3 ∧ totalLearning (byCopying 3) = 4 ∧ maxLoad (byCopying 3) (all 3) 4 = 4 := by
  rw [one_learning, one_learning, one_load, one_load]; decide +kernel

/-- With digits every answer is one step. With strokes there is a step for each stroke of the answer. -/
theorem work_2 : ∀ pair ∈ all 2 (), weighted (ways (facts 2) 4 (digits.start pair.1)) (fun way =>
      ((((timeline (facts 2) [] (digits.start pair.1) way).map (·.busy)).sum : Nat) : Rat)) = 1 ∧
    1 ≤ weighted (ways copying 4 (strokes.start pair.1)) fun way =>
      ((((timeline copying [] (strokes.start pair.1) way).map (·.busy)).sum : Nat) : Rat) := by decide +kernel

theorem digits_enough (mix : Mix (tasks 2)) : PractisedEnough (byHeart 2) (all 2) mix := by
  have ready : Ready digits 4 (everything (byHeart 2)) ((byHeart 2).dag.vertices.map (practiceOf (byHeart 2) (all 2))) [1, 2] :=
    ready_of_one (one := practiceOf (byHeart 2) (all 2) ()) (by decide +kernel) (List.mem_map.mpr ⟨_, by decide, rfl⟩) (by decide +kernel) (by decide +kernel)
  refine ⟨4, fun more tag => (ready.always (by decide +kernel) (by decide +kernel) (by decide +kernel) more).only fun question member => ?_⟩
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  exact (mix.fair tag pair there).1

theorem strokes_enough (mix : Mix (tasks 2)) : PractisedEnough (byCopying 2) (all 2) mix := by
  have ready : Ready strokes 4 (everything (byCopying 2)) ((byCopying 2).dag.vertices.map (practiceOf (byCopying 2) (all 2))) [1, 2] :=
    ready_of_one (one := practiceOf (byCopying 2) (all 2) ()) (by decide +kernel) (List.mem_map.mpr ⟨_, by decide, rfl⟩) (by decide +kernel) (by decide +kernel)
  refine ⟨4, fun more tag => (ready.always (by decide +kernel) (by decide +kernel) (by decide +kernel) more).only fun question member => ?_⟩
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  exact (mix.fair tag pair there).1

/-- Up to 2 things, digits are better, however often each amount comes up. -/
theorem digits_better (some_) (problems : Problems fun _ : Unit => Amount 2) :
    Better problems (withDigits 2 some_) (withStrokes 2 some_) (byHeart 2) (byCopying 2) (all 2) (all 2) := by
  let ours := (withDigits 2 some_).mix problems
  let theirs := (withStrokes 2 some_).mix problems
  have less : taskWork (byHeart 2) ours 4 ≤ taskWork (byCopying 2) theirs 4 := by
    rw [one_work, one_work]
    have knows : use digits [] (facts 2) 4 (ours.problems ()) = 1 :=
      Eq.trans (weighted_congr (other := fun _ => 1) fun pair member => (work_2 _ (asked ours member)).1) (weighted_const (fun pair member => (ours.fair () pair member).2) (ours.some_ ()) _)
    rw [knows]
    exact weighted_least (fun pair member => (theirs.fair () pair member).2) (theirs.some_ ()) fun pair member => (work_2 _ (asked theirs member)).2
  refine ⟨⟨digits_enough _, strokes_enough _⟩, 4, ⟨byHeart_2, one_enough _ digits_master_2⟩, ⟨byCopying_2, one_enough _ strokes_master_2⟩, ⟨?_, ?_, less⟩, .inr (.inl ?_)⟩
  · rw [numbers_2.1, numbers_2.2.2.1]; decide
  · rw [numbers_2.2.1, numbers_2.2.2.2]; decide
  · rw [numbers_2.2.1, numbers_2.2.2.2]; decide

/-- Up to 3, strokes cost less to learn and digits have a lower load. So neither DAG is better. -/
theorem neither (some_) (problems : Problems fun _ : Unit => Amount 3) :
    ¬ Better problems (withDigits 3 some_) (withStrokes 3 some_) (byHeart 3) (byCopying 3) (all 3) (all 3) ∧
      ¬ Better problems (withStrokes 3 some_) (withDigits 3 some_) (byCopying 3) (byHeart 3) (all 3) (all 3) := by
  refine ⟨fun ⟨_, count, _, _, ⟨total, _⟩, _⟩ => ?_, fun ⟨_, count, ours, theirs, ⟨_, less, _⟩, _⟩ => ?_⟩
  · rw [numbers_3.1, numbers_3.2.2.1] at total; exact absurd total (by decide)
  · rw [ours.1.same byCopying_3, theirs.1.same byHeart_3, numbers_3.2.1, numbers_3.2.2.2] at less; exact absurd less (by decide)

end Ink.Tallies
