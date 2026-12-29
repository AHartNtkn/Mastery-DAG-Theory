import Comparing
import Filling

/-! Why rules that only a place tells apart cost something.

“7 and 8 make 56” looks at two marks. “See 8, write 56 in the seventh place of a list” looks at one, so it costs less to learn by itself.
The learner memorizes the same products either way. What was left out of the cue has gone into the place.

`facts` has six products. `recite` writes out the list for 6 (42 and 48), for 7 and for 8 as soon as that digit is seen, and `readOff`
copies the entry whose place belongs to the top digit. -/

set_option autoImplicit false

namespace Ink.TellingApart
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
def readOff : List (Entry Mark) := [7, 8].map fun a => .step { sees := [((0, 0), some (.mark (top a))), ((0, entry a), some (.name 0))], does := .write (0, 2) (.name 0) }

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

/-- Without what it costs to tell rules apart, the lists would be cheaper: 22 against 30. -/
theorem alone : ([Skill.recite, .read, .whole].map fun skill => learning subject (known table skill) (table.part skill) 3 (questions skill)).sum = 22 ∧
    learning subject (known direct ()) (direct.part ()) 3 (theirs ()) = 30 := by decide +kernel

/-- The two entries that a digit brings to mind can only be told apart by their places. The products have nothing to be told apart. -/
theorem numbers : totalLearning table questions 3 = 40 ∧ maxLoad table questions 3 = 3 ∧ totalLearning direct theirs 3 = 30 ∧ maxLoad direct theirs 3 = 3 := by
  decide +kernel

/-- So knowing the products is better than writing out these lists and reading them. A list in which each entry goes by the one before it is
another matter: 7, 49, 56 has nothing that clashes. Saying a table in order can cost less than knowing its products one by one. -/
theorem facts_better : Better direct table theirs questions :=
  ⟨3, direct_works, table_works, by rw [numbers.1, numbers.2.2.1]; decide, by rw [numbers.2.1, numbers.2.2.2]; decide, .inl (by rw [numbers.1, numbers.2.2.1]; decide)⟩

/-! It doesn't matter from which place an author counts the others. Here all the rules put a tick, and what they say is only where. Both
versions of each rule do the same thing on every page. -/

def tick (place : Int) : Step Mark := { sees := [((0, 0), some (.mark (low 8)))], does := .write (0, place) (.mark (top 0)) }
def tickFrom (place : Int) : Step Mark := { sees := [((0, -place), some (.mark (low 8)))], does := .write (0, 0) (.mark (top 0)) }

theorem ticks_clash : (clashes [tick 1, tick 2, tick 3]).length = 6 ∧ (clashes [tickFrom 1, tickFrom 2, tickFrom 3]).length = 6 ∧
    clashes [tick 1, tickFrom 1] = [] := by decide +kernel

/-! Hiding part of a cue in places doesn't pay, as long as the rules still go by the same marks. This is only about the numbers. It takes the
cost of a rule from `clashCost_is`, with nothing else on the learner's mind. -/

/-- Suppose that a cue has `parts + 1` parts, that `alike` rules share it, and that one of its parts, with `choices` possible marks, goes
into places instead. Then each rule costs one part less to learn, and has fewer others to be told from at a higher price. But it has more
rules to be told from in all, and that costs at least as much as was saved. The rules that read the places come on top. -/
theorem hiding_costs (parts alike choices : Nat) (some_ : 1 ≤ alike) (several : 2 ≤ choices) :
    (parts + 2) + (alike - 1) * (parts + 3) ≤ (choices * alike - 1) * (parts + 2) := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le some_
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le several
  have one : 1 + more - 1 = more := by omega
  have many : (2 + rest) * (1 + more) - 1 = 1 + 2 * more + rest * (1 + more) := by
    rw [Nat.add_mul]; omega
  rw [one, many, Nat.add_mul, Nat.add_mul, Nat.mul_add more parts 3, Nat.mul_add (2 * more) parts 2, Nat.mul_assoc 2 more parts]
  omega

#print axioms facts_better
#print axioms ticks_clash
#print axioms hiding_costs
end Ink.TellingApart
