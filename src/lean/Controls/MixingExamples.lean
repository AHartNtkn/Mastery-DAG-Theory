import Comparing
import Filling

/-! Two ways to learn two sums that share a number: 7 + 8 and 7 + 3. The task is a page with both. One DAG gives each sum a lesson of its own. The other
practises both sums in one skill, still one on each page. Both cost the same to learn. But in a lesson of its own a sum can be answered from the 7 alone, so
both sums are new again on the page with both, and there the learner has more to think about. -/

set_option autoImplicit false

namespace Ink.MixingExamples

open Mastery

inductive Question where
  | eight | three | both
deriving DecidableEq

def subject : Subject Nat Question where
  page
    | .eight => [((0, 0), 7), ((0, 1), 8)]
    | .three => [((5, 0), 7), ((5, 1), 3)]
    | .both => [((0, 0), 7), ((0, 1), 8), ((5, 0), 7), ((5, 1), 3)]
  right question page := page.at (0, 2) = (if question = .three then none else some 15) && (page.at (5, 2) = if question = .eight then none else some 10) &&
    page.at (0, 3) = none && page.at (5, 3) = none

/-- The only task is to do the page with both sums. -/
def tasks : Unit → Question → Prop := fun _ question => question = .both

/-- The task gives the four numbers, and wants the sum of the first two and the sum of the other two. -/
def pairs (_ : Unit) : Contracts.Task Unit (Nat × Nat) := ⟨⟨()⟩, fun _ sums => sums = (7 + 8, 7 + 3), fun _ => ⟨_, rfl⟩⟩

def content : Content (fun _ : Unit => Unit) (fun _ => Nat × Nat) where
  Kind := Unit
  Value _ := Nat
  question _ _ := [⟨(), 7⟩, ⟨(), 8⟩, ⟨(), 7⟩, ⟨(), 3⟩]
  answer _ sums := [⟨(), sums.1⟩, ⟨(), sums.2⟩]

/-- Both DAGs ask it on the page with both sums. Every number is one mark. -/
def asks : Asks pairs content subject tasks := .plain (fun _ number => [number]) (fun _ _ _ => List.singleton_inj.mp)
  (fun _ => { value := fun index => { first := ([(0, 0), (0, 1), (5, 0)] : List Site).getD index (5, 1), step := (0, 1) }, answer := fun index => { first := ([(0, 2), (5, 2)] : List Site).getD index (0, 3), step := (0, 1) } })
  (fun _ => ⟨fun _ same => (by cases same), fun _ => ⟨rfl, rfl⟩⟩)
  (fun _ _ => .both) (fun _ _ => ⟨fun here => ⟨(), here⟩, fun ⟨_, here⟩ => here⟩) (fun _ _ _ => rfl) (fun _ _ => Sheet.apart_marks (marks := [7, 8, 7, 3]) (fun _ => rfl) fun one other less inside => by
    match one, other with
    | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => decide
    | _, _ + 4 => simp at inside; omega
    | _ + 1, 1 | _ + 2, 2 | _ + 3, 3 => omega) (by
    intro _ _ page fine
    simp [subject] at fine
    refine ⟨_, rfl, fun index value here => ?_, fun one other first second here there less place few place' few' => ?_, fine.1.2⟩
    rotate_left
    · match one, other with
      | 0, 1 =>
        cases here; cases there
        obtain rfl : place = 0 := Nat.lt_one_iff.mp few
        obtain rfl : place' = 0 := Nat.lt_one_iff.mp few'
        decide
      | _ + 1, 1 | _, 0 => omega
      | _, _ + 2 => cases there
    match index with
    | 0 =>
      cases here
      refine ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place few => ?_, by decide, fun given => (by simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Track.front, Place.site, Page.at] at given)⟩
      · match place with | 0 => exact fine.1.1.1 | 1 => exact fine.1.2
      · match place with | 0 | 1 => simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, Page.at]
    | 1 =>
      cases here
      refine ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place few => ?_, by decide, fun given => (by simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Track.front, Place.site, Page.at] at given)⟩
      · match place with | 0 => exact fine.1.1.2 | 1 => exact fine.2
      · match place with | 0 | 1 => simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, Page.at]
    | _ + 2 => cases here)

def fifteen : List (Entry Nat) := steps [see [((0, 0), some 7), ((0, 1), some 8)] (0, 2) 15]
def ten : List (Entry Nat) := steps [see [((0, 0), some 7), ((0, 1), some 3)] (0, 2) 10]

inductive Skill where
  | fifteen | ten | page
deriving DecidableEq

/-- A lesson for each sum, and then the page with both. The last skill teaches nothing new. -/
def apart : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.fifteen, .ten, .page]
    nodup := by decide
    before := fun first second => first ≠ .page ∧ second = .page
    ends := by rintro (_ | _ | _) (_ | _ | _) <;> simp
    irrefl := by rintro _ ⟨one, two⟩; exact one two
    trans := by rintro _ _ _ ⟨_, two⟩ ⟨three, _⟩; exact absurd two three }
  part := fun | .fifteen => fifteen | .ten => ten | .page => []
  anchor _ := .page
  taught _ := by decide

/-- Both sums in one skill (`false`), and then the page with both (`true`). -/
def mixed : Course (learner subject tasks) Bool where
  dag := {
    vertices := [false, true]
    nodup := by decide
    before := fun first second => first = false ∧ second = true
    ends := by rintro (_ | _) (_ | _) <;> simp
    irrefl := by rintro _ ⟨one, two⟩; rw [one] at two; cases two
    trans := by rintro _ _ _ ⟨_, two⟩ ⟨three, _⟩; rw [two] at three; cases three }
  part := fun page => if page then [] else fifteen ++ ten
  anchor _ := true
  taught _ := by decide

instance (first second : Skill) : Decidable (apart.dag.before first second) := inferInstanceAs (Decidable (_ ∧ _))
instance (first second : Bool) : Decidable (mixed.dag.before first second) := inferInstanceAs (Decidable (_ ∧ _))

def lessons : Skill → Weights Question
  | .fifteen => [(.eight, 1)]
  | .ten => [(.three, 1)]
  | .page => [(.both, 1)]
def pages : Bool → Weights Question := fun page => if page then [(.both, 1)] else [(.eight, 1), (.three, 1)]

theorem all_used : ∀ step ∈ fifteen ++ ten, waysWith subject (fifteen ++ ten) step 3 .both ≠ [] := by decide +kernel
theorem all_right : EndsRight (fifteen ++ ten) (subject.right .both) 3 (subject.start .both) := by decide +kernel

theorem page_masters : Masters subject (known apart .page) (apart.part .page) 3 [(.both, 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem both_masters : Masters subject (known mixed true) (mixed.part true) 3 [(.both, 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem apart_same (skills : Skill → Prop) (one : skills .fifteen) (two : skills .ten) (entry : Entry Nat) : entry ∈ fifteen ++ ten ↔ apart.parts skills entry := by
  rw [List.mem_append]
  constructor
  · rintro (member | member)
    · exact ⟨.fifteen, one, member⟩
    · exact ⟨.ten, two, member⟩
  · rintro ⟨_ | _ | _, _, member⟩
    · exact .inl member
    · exact .inr member
    · cases member

theorem mixed_same (skills : Bool → Prop) (one : skills false) (entry : Entry Nat) : entry ∈ fifteen ++ ten ↔ mixed.parts skills entry := by
  constructor
  · exact fun member => ⟨false, one, member⟩
  · rintro ⟨_ | _, _, member⟩
    · exact member
    · cases member

theorem apart_works : Works apart lessons 3 where
  covers := fun _ => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨_, rfl⟩ <;> refine ⟨fifteen ++ ten, 3, apart_same _ ?_ ?_, all_right⟩
    · exact .inr (by simp [apart])
    · exact .inr (by simp [apart])
    · simp [Course.all, apart]
    · simp [Course.all, apart]
  mastered := by
    rintro (_ | _ | _) _
    · exact ⟨by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide, by decide +kernel, by decide +kernel⟩
    · exact page_masters
  anchored := fun _ => ⟨page_masters, by simp [lessons, apart, tasks],
    fun _ _ _ _ entry member _ => ⟨(.both, 1), by simp [lessons, apart], all_used entry member⟩⟩

theorem mixed_works : Works mixed pages 3 where
  covers := fun _ => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨_, rfl⟩ <;> refine ⟨fifteen ++ ten, 3, mixed_same _ ?_, all_right⟩
    · exact .inr (by simp [mixed])
    · simp [Course.all, mixed]
  mastered := by
    rintro (_ | _) _
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact both_masters
  anchored := fun _ => ⟨both_masters, by simp [pages, mixed, tasks],
    fun _ _ _ _ entry member _ => ⟨(.both, 1), by simp [pages, mixed], all_used entry member⟩⟩

/-- After a lesson each, both sums are new again on the page with both. -/
theorem again : newAgain apart lessons .page = fifteen ++ ten := by
  rw [newAgain_is (count := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- After practising both in one skill, neither is. -/
theorem never_again : ∀ skill ∈ mixed.dag.vertices, newAgain mixed pages skill = [] := by
  rintro (_ | _) _
  · exact newAgain_first (by simp [mixed])
  · rw [newAgain_is (count := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- Both ways cost 6. The load is 5 with a lesson for each sum, and 4 with both in one skill. -/
theorem numbers : totalLearning apart = 6 ∧ maxLoad apart lessons 3 = 5 ∧ totalLearning mixed = 6 ∧ maxLoad mixed pages 3 = 4 := by
  have one : newAgain apart lessons .fifteen = [] := newAgain_first (by simp [apart])
  have two : newAgain apart lessons .ten = [] := newAgain_first (by simp [apart])
  rw [taught_only 3 never_again]
  simp only [maxLoad, show apart.dag.vertices = [.fifteen, .ten, .page] from rfl, List.map_cons, List.map_nil, skillLoad, one, two, again]
  decide +kernel

/-- In both DAGs the page with both sums is enough by itself. -/
theorem both_enough (mix : Mix tasks) : PractisedEnough mixed pages mix ∧ PractisedEnough apart lessons mix := by
  have only : ∀ tag, ∀ question ∈ (mix.problems tag).map (·.1), question ∈ [Question.both] := fun tag question member => by
    obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
    exact List.mem_singleton.mpr (mix.fair tag pair there).1
  have one : Ready subject 3 (everything mixed) (mixed.dag.vertices.map (practiceOf mixed pages)) [.both] :=
    ready_of_one (one := practiceOf mixed pages true) (by decide +kernel) (List.mem_map.mpr ⟨_, by decide, rfl⟩) (by decide +kernel) (by decide +kernel)
  have two : Ready subject 3 (everything apart) (apart.dag.vertices.map (practiceOf apart lessons)) [.both] :=
    ready_of_one (one := practiceOf apart lessons .page) (by decide +kernel) (List.mem_map.mpr ⟨_, by decide, rfl⟩) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨3, fun more tag => (one.always (by decide +kernel) (by decide +kernel) (by decide +kernel) more).only (only tag)⟩,
    ⟨3, fun more tag => (two.always (by decide +kernel) (by decide +kernel) (by decide +kernel) more).only (only tag)⟩⟩

/-- So practising both sums in one skill is better, however often each page is asked for. -/
theorem mixing_better (problems : Problems fun _ : Unit => Unit) : Better problems asks asks mixed apart pages lessons := by
  refine better_of_same asks mixed_works apart_works (fun entry => ?_) ?_ ?_ (.inr ?_) problems (both_enough _)
  · rw [show everything mixed = everything apart by decide +kernel]
  · rw [numbers.1, numbers.2.2.1]; decide
  · rw [numbers.2.1, numbers.2.2.2]; decide
  · rw [numbers.2.1, numbers.2.2.2]; decide

end Ink.MixingExamples
