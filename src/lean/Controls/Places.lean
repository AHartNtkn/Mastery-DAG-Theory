import Comparing
import Filling

/-! A fact that is put into a place far away is harder to learn, and it takes more work to use.

“7 above 8: write 56 below” takes three looks. “See 8, write 56 in the seventeenth square below” takes eighteen, because the learner
sees no distances and has to go there square by square.

`facts` has six products. `recite` writes out the list for 6 (42 and 48), for 7 and for 8 as soon as that digit is seen, and `readOff`
copies the entry whose place belongs to the top digit. The lists cost more to learn, with a higher load, and each product takes more
work. -/

set_option autoImplicit false

namespace Ink.Places
open Mastery

inductive Mark where | top (n : Nat) | low (n : Nat) | product (n : Nat)
deriving DecidableEq
open Mark

inductive Question where
  | ask (first second : Nat)   -- first × second
  | gap (first second : Nat)   -- the list for `second`, with one entry missing
  | read (first second : Nat)  -- the first digit, and one entry of the list
deriving DecidableEq

def entry (first : Nat) : Int := 10 + first
def other (first : Nat) : Nat := 15 - first

def subject : Subject Mark Question where
  page
    | .ask a b => [((0, 0), top a), ((0, 1), low b)]
    | .gap a b => [((0, 1), low b), ((0, entry (other a)), product (other a * b))]
    | .read a b => [((0, 0), top a), ((0, entry a), product (a * b))]
  right
    | .ask a b, page | .read a b, page => page.at (0, 2) = some (product (a * b))
    | .gap a b, page => page.at (0, entry a) = some (product (a * b))

def asks : List Question := [7, 8].flatMap fun a => [6, 7, 8].map fun b => .ask a b
def tasks : Unit → Question → Prop := fun _ question => question ∈ asks

def facts : List (Entry Mark) := steps ([7, 8].flatMap fun a => [6, 7, 8].map fun b => see [((0, 0), some (top a)), ((0, 1), some (low b))] (0, 2) (product (a * b)))
def recite : List (Entry Mark) := steps ([7, 8].flatMap fun a => [6, 7, 8].map fun b => see [((0, 0), some (low b))] (0, entry a - 1) (product (a * b)))
def readOff : List (Entry Mark) := [7, 8].map fun a => 
  let cue : List (Site × Option (Sign Mark)) := [((0, 0), some (.mark (top a))), ((0, entry a), some (.name 0))]
  .step { sees := near cue, does := .write (nearTo cue (0, 2)) (.name 0) }

def direct : Course (learner subject tasks) Unit where
  dag := { vertices := [()], nodup := by decide, before := fun _ _ => False, ends := by simp, irrefl := by simp, trans := by simp }
  part _ := facts
  anchor _ := ()
  taught _ := by decide
  writing := ()

inductive Skill where | recite | read | whole
deriving DecidableEq

def rank : Skill → Nat | .recite => 0 | .read => 1 | .whole => 2

def table : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.recite, .read, .whole]
    nodup := by decide
    before := fun first second => rank first < rank second
    ends := by rintro (_ | _ | _) (_ | _ | _) <;> simp
    irrefl := fun _ => Nat.lt_irrefl _
    trans := fun _ _ _ => Nat.lt_trans }
  part := fun | .recite => recite | .read => readOff | .whole => []
  anchor _ := .whole
  taught _ := by decide
  writing := ()

instance (first second : Unit) : Decidable (direct.dag.before first second) := inferInstanceAs (Decidable False)
instance (first second : Skill) : Decidable (table.dag.before first second) := inferInstanceAs (Decidable (_ < _))

def all (kind : Nat → Nat → Question) : Weights Question := [7, 8].flatMap fun a => [6, 7, 8].map fun b => (kind a b, 1)
def theirs : Unit → Weights Question := fun _ => all .ask
def questions : Skill → Weights Question | .recite => all .gap | .read => all .read | .whole => all .ask

theorem ask_mem {question : Question} (member : question ∈ asks) : (question, 1) ∈ all .ask := by
  simp only [asks, List.mem_flatMap, List.mem_map] at member
  obtain ⟨a, there, b, here, rfl⟩ := member
  exact List.mem_flatMap.mpr ⟨a, there, List.mem_map.mpr ⟨b, here, rfl⟩⟩

theorem from_asks : ∀ pair ∈ all .ask, pair.1 ∈ asks := by decide +kernel

theorem anchors {known skill : List (Entry Mark)} (masters : Masters subject known skill 3 (all .ask))
    (used : ∀ entry ∈ known ++ skill, ∃ pair ∈ all .ask, waysWith subject (known ++ skill) entry 3 pair.1 ≠ []) (tag : Unit) :
    Anchors subject known skill 3 (all .ask) fun page => ∃ question, tasks tag question ∧ page = subject.page question :=
  ⟨masters, fun pair member => ⟨pair.1, from_asks pair member, rfl⟩, fun _ _ _ _ entry member _ => used entry member⟩

theorem direct_masters : Masters subject (known direct ()) (direct.part ()) 3 (theirs ()) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem whole_masters : Masters subject (known table .whole) (table.part .whole) 3 (questions .whole) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem direct_all : ∀ entry ∈ known direct () ++ direct.part (), ∃ pair ∈ theirs (), waysWith subject (known direct () ++ direct.part ()) entry 3 pair.1 ≠ [] := by
  decide +kernel
theorem whole_used : ∀ entry ∈ known table .whole ++ table.part .whole, ∃ pair ∈ questions .whole, waysWith subject (known table .whole ++ table.part .whole) entry 3 pair.1 ≠ [] := by
  decide +kernel

theorem solves_of {Any : Type} (course : Course (learner subject tasks) Any) (skills : Any → Prop) (all : List (Entry Mark))
    (same : ∀ entry, entry ∈ all ↔ course.parts skills entry) (ends : ∀ question ∈ asks, EndsRight all (subject.right question) 3 (subject.start question)) (tag : Unit) :
    course.Solves skills tag := fun problem => ⟨all, 3, same, ends problem.1 problem.2⟩

theorem ends_of {known skill : List (Entry Mark)} (masters : Masters subject known skill 3 (all .ask)) (question : Question) (member : question ∈ asks) :
    EndsRight (known ++ skill) (subject.right question) 3 (subject.start question) := masters.ends (question, 1) (ask_mem member)

theorem direct_same (skills : Unit → Prop) (here : skills ()) (entry : Entry Mark) : entry ∈ known direct () ++ direct.part () ↔ direct.parts skills entry := by
  rw [program_known (course := direct)]
  exact ⟨fun ⟨_, _, member⟩ => ⟨(), here, member⟩, fun ⟨_, _, member⟩ => ⟨(), .inl rfl, member⟩⟩

theorem table_program (skill : Skill) : table.program .whole skill := by cases skill <;> simp [Course.program, table, rank]
theorem table_all (skill : Skill) : table.all skill := by cases skill <;> simp [Course.all, table]
theorem table_same (skills : Skill → Prop) (here : ∀ skill, skills skill) (entry : Entry Mark) : entry ∈ known table .whole ++ table.part .whole ↔ table.parts skills entry := by
  rw [program_known (course := table)]
  exact ⟨fun ⟨skill, _, member⟩ => ⟨skill, here skill, member⟩, fun ⟨skill, _, member⟩ => ⟨skill, table_program skill, member⟩⟩

theorem direct_covers : direct.Valid := fun tag =>
  ⟨solves_of _ _ _ (direct_same _ (.inl rfl)) (ends_of direct_masters) tag, solves_of _ _ _ (direct_same _ (direct.taught ())) (ends_of direct_masters) tag⟩
theorem table_covers : table.Valid := fun tag =>
  ⟨solves_of _ _ _ (table_same _ table_program) (ends_of whole_masters) tag, solves_of _ _ _ (table_same _ table_all) (ends_of whole_masters) tag⟩

theorem recite_masters : Masters subject (known table .recite) (table.part .recite) 3 (questions .recite) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem read_masters : Masters subject (known table .read) (table.part .read) 3 (questions .read) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem direct_works : Works direct theirs 3 := ⟨direct_covers, fun _ _ => direct_masters, anchors direct_masters direct_all⟩
theorem table_works : Works table questions 3 := ⟨table_covers, fun | .recite, _ => recite_masters | .read, _ => read_masters | .whole, _ => whole_masters, anchors whole_masters whole_used⟩

theorem numbers : 142 ≤ totalLearning table questions 3 ∧ 20 ≤ maxLoad table questions 3 ∧ totalLearning direct theirs 3 = 18 ∧ maxLoad direct theirs 3 = 4 := by
  have lists := taught_le (course := table) (questions := questions) 3
  have facts_ := taught_only (course := direct) (questions := theirs) 3 fun _ _ => newAgain_first (by simp [direct])
  rw [facts_.1, facts_.2]
  exact ⟨Rat.le_trans (by decide +kernel) lists.1, Nat.le_trans (by decide +kernel) lists.2, by decide +kernel, by decide +kernel⟩

/-- Each product also takes more work with the lists: 3 with the lists, and 1 for a learner who knows it. -/
theorem work : ∀ question ∈ asks, weighted (ways (everything table) 3 (subject.start question)) (fun way =>
      ((((timeline (everything table) [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)) = 3 ∧
    weighted (ways (everything direct) 3 (subject.start question)) (fun way =>
      ((((timeline (everything direct) [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)) = 1 ∧
    EndsRight (everything table) (subject.right question) 3 (subject.start question) ∧ EndsRight (everything direct) (subject.right question) 3 (subject.start question) := by
  decide +kernel

/-- So knowing the products is better than the lists, however often each product is asked for. That the practice is enough in both DAGs is only
calculated: no habit of leaving something out survives it. Checking that here takes too much memory. -/
theorem facts_better (mix : Mix tasks) (practised : PractisedEnough direct theirs mix ∧ PractisedEnough table questions mix) : Better mix direct table theirs questions := by
  have tags : mix.tags = [()] := by
    have here := mix.every (); have once := mix.once
    match tags : mix.tags with
    | [] => rw [tags] at here; cases here
    | [()] => rfl
    | () :: () :: _ => rw [tags] at once; simp at once
  have asked : ∀ pair ∈ mix.problems (), pair.1 ∈ asks := fun pair member => (mix.fair () pair member).1
  have fair : ∀ pair ∈ mix.problems (), 0 < pair.2 := fun pair member => (mix.fair () pair member).2
  have lists : taskWork table mix 3 = 3 := by
    simp only [taskWork, tags, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero, use, List.nil_append]
    refine Eq.trans (weighted_congr fun pair member => ?_) (weighted_const fair (mix.some_ ()) _)
    exact (work _ (asked pair member)).1
  have knows : taskWork direct mix 3 = 1 := by
    simp only [taskWork, tags, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero, use, List.nil_append]
    refine Eq.trans (weighted_congr fun pair member => ?_) (weighted_const fair (mix.some_ ()) _)
    exact (work _ (asked pair member)).2.1
  refine ⟨practised, 3, ⟨direct_works, fun _ pair member => (work _ (asked pair member)).2.2.2⟩, ⟨table_works, fun _ pair member => (work _ (asked pair member)).2.2.1⟩, ?_, .inl ?_⟩
  · rw [numbers.2.2.1, numbers.2.2.2, lists, knows]
    exact ⟨Rat.le_trans (by decide) numbers.1, Nat.le_trans (by decide) numbers.2.1, by decide⟩
  · rw [numbers.2.2.1]; have := numbers.1; grind

#print axioms facts_better
end Ink.Places
