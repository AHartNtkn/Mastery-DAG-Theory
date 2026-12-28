import Filling
import Effort

/-! Questions such as 7 + 8 and 7 × 8, for any two digits.

One plan teaches two tables, and a skill that says which table applies next to which sign. The other teaches everything as
one skill, where every step has to look at the sign. The first is better. -/

set_option autoImplicit false

namespace Ink.MixedTables

inductive Mark where
  | plus
  | times
  | number (value : Nat)
deriving DecidableEq

open Mark

inductive Part where
  | sums
  | products
  | both
deriving DecidableEq

structure Problem where
  sign : Bool
  first : Nat
  second : Nat
  small : first < 10 ∧ second < 10

/-- The first sign stands for plus. -/
def mark (sign : Bool) : Mark := if sign then plus else times

def result (sign : Bool) (first second : Nat) : Nat := if sign then first + second else first * second

def tasks : Tasks where
  Tag := Unit
  Problem _ := Problem
  Answer _ := Nat
  task _ := ⟨⟨⟨true, 0, 0, by decide⟩⟩, fun problem answer => answer = result problem.sign problem.first problem.second, fun _ => ⟨_, rfl⟩⟩

/-- The sign, the two digits and the result are written next to each other. -/
def page (problem : Problem) : Page Mark :=
  [((0, 0), mark problem.sign), ((1, 0), number problem.first), ((2, 0), number problem.second)]

def finished (problem : Problem) (place : Site) : Option Mark :=
  Page.at (((3, 0), number (result problem.sign problem.first problem.second)) :: page problem) place

def answer (marks : Site → Option Mark) : Option Nat := match marks (3, 0) with
  | some (number value) => some value
  | _ => none

variable {Name : Type}

/-- Two digits next to each other. -/
def digits (first second : Nat) : List (Site × Option Mark) := [((1, 0), some (number first)), ((2, 0), some (number second))]

/-- See these signs, if any, and two digits, and write the result. -/
def table (sign : Bool) (sees : List (Site × Option Mark)) : List (Step Mark Name) :=
  (List.range 10).flatMap fun first => (List.range 10).map fun second =>
    see (sees ++ digits first second) (3, 0) (number (result sign first second))

def next (sign : Bool) : List (Site × Option Mark) := [((0, 0), mark sign)]

theorem mem_table {sign : Bool} {sees : List (Site × Option Mark)} {step : Step Mark Name} : step ∈ table sign sees ↔
    ∃ first < 10, ∃ second < 10,
      step = see (sees ++ digits first second) (3, 0) (number (result sign first second)) := by
  simp [table, List.mem_flatMap, List.mem_map, eq_comm]

/-- These routes amount to both tables, with a look at the sign in every step. -/
structure Together (all : List (Route Mark Name)) : Prop where
  each : ∀ route ∈ all, ∃ sign first second, Amounts route (next sign ++ digits first second) (3, 0)
    (number (result sign first second))
  every : ∀ sign, ∀ first < 10, ∀ second < 10, ∃ route ∈ all,
    Amounts route (next sign ++ digits first second) (3, 0) (number (result sign first second))

theorem of_sign {problem : Problem} {place : Site} {sign : Bool} (here : finished problem place = some (mark sign)) :
    place = (0, 0) ∧ sign = problem.sign := by
  simp only [finished, page, Page.at_cons, Page.at_nil] at here
  repeat' split at here
  all_goals cases sign <;> cases same : problem.sign <;> simp_all [mark]

theorem fills {all : List (Route Mark Name)} (together : Together all) (problem : Problem) :
    Completes all (page problem) (finished problem) [(3, 0)] := by
  have start : (page problem).Becomes (finished problem) := by
    intro place seen here
    rw [finished, Page.at_cons, ite_eq_right]
    · exact here
    · rintro rfl; simp [page, Page.at_cons] at here
  refine ⟨⟨?_, ?_, start⟩, by simp, ?_, ?_⟩
  · intro route member
    obtain ⟨_, _, _, amounts⟩ := together.each route member
    exact amounts.plain
  · intro route member now midway place act here
    obtain ⟨sign, first, second, amounts⟩ := together.each route member
    obtain ⟨seen, blank, rfl⟩ := amounts.here.mp here
    simp only [next, digits, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at seen
    obtain ⟨one, two, three⟩ := seen
    obtain ⟨origin, rfl⟩ := of_sign (midway.right _ _ one)
    obtain rfl : place = (0, 0) := by simpa [shift, Prod.ext_iff] using origin
    have two := midway.right _ _ two
    have three := midway.right _ _ three
    simp [finished, page, Page.at_cons, shift] at two three
    subst two three
    refine ⟨⟨_, _, rfl, by simp [finished, Page.at_cons, shift]⟩, fun part inside far none_ => ?_⟩
    have : (far, none) ∈ route.flatMap (·.2.sees) := List.mem_flatMap.mpr ⟨part, inside, none_⟩
    rw [amounts.looks] at this
    simp [next, digits] at this
  · intro site
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; simp [page, finished, Page.at_cons]
    · rintro ⟨empty, some_⟩
      rw [finished, Page.at_cons] at some_
      split at some_
      · exact Eq.symm (by assumption)
      · exact absurd empty some_
  · rintro now midway ⟨site, member, empty⟩
    obtain rfl : site = (3, 0) := by simpa using member
    obtain ⟨route, belongs, amounts⟩ := together.every problem.sign _ problem.small.1 _ problem.small.2
    refine amounts.opens (rest := digits problem.first problem.second) belongs (0, 0) ?_ (by simpa [shift] using empty)
    simp only [digits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨midway.kept _ _ ?_, midway.kept _ _ ?_, midway.kept _ _ ?_⟩ <;> simp [page, Page.at_cons, shift]

section General

variable {course : Course tasks Mark Name}

theorem solves (together : Together (course.steps ())) (shows : course.shows = fun _ => page) (reads : course.reads = fun _ => answer) :
    course.Solves := by
  intro _ problem
  have filled := fills together problem
  simp only [Course.start, shows, reads]
  refine ⟨⟨_, (filled.does _).mpr Rat.le_refl⟩, fun last reaches over => ⟨_, ?_, rfl⟩⟩
  rw [filled.ends reaches over]; simp only [answer, finished, Page.at_cons, ite_true]; rfl

theorem does (together : Together (course.steps ())) (shows : course.shows = fun _ => page) (problem : Problem) (effort : Rat) :
    Does (course.steps ()) (fun _ => true) (course.start () problem) effort ↔ ((1 : Nat) : Rat) ≤ effort := by
  simp only [Course.start, shows]
  exact (fills together problem).does effort

theorem learns (together : Together (course.steps ())) (shows : course.shows = fun _ => page) {mastered : List Name} {name : Name}
    (own : ∀ step ∈ course.skills name, step.uses = [])
    (known : ∀ step ∈ course.skills name, ∀ other, step.does = .use other → course.skills.Mastered mastered other)
    {effort : Nat} (enough : course.size name ≤ effort) : course.Learns mastered name effort :=
  Course.learns_filling _ (fun _ problem => by rw [shows]; exact ⟨_, (fills together problem).toFills⟩) own known enough

end General

def parts : Library Mark Part
  | .sums => table true []
  | .products => table false []
  | .both => [useAt (next true) .sums, useAt (next false) .products]

theorem table_does {sign : Bool} {sees : List (Site × Option Mark)} {step : Step Mark Name} (member : step ∈ table sign sees)
    (other : Name) : step.does ≠ .use other ∧ step.uses = [] := by
  obtain ⟨_, _, _, _, rfl⟩ := mem_table.mp member
  simp [see]

theorem parts_together : Together (routes parts 3 .both) where
  each route member := by
    obtain ⟨step, belongs, ⟨writes, rfl⟩ | ⟨fewer, other, _, does, rest, inside, rfl⟩⟩ := mem_routes.mp member
    · simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl
      · exact absurd rfl (writes .sums)
      · exact absurd rfl (writes .products)
    · simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl <;> cases does <;>
        obtain ⟨step, belongs, ⟨_, rfl⟩ | ⟨_, other, _, does, _⟩⟩ := mem_routes.mp inside
      · obtain ⟨first, _, second, _, rfl⟩ := mem_table.mp belongs; exact ⟨true, first, second, .use .step⟩
      · exact absurd does (table_does belongs other).1
      · obtain ⟨first, _, second, _, rfl⟩ := mem_table.mp belongs; exact ⟨false, first, second, .use .step⟩
      · exact absurd does (table_does belongs other).1
  every sign first one second two := by
    cases sign
    · have belongs := mem_table (Name := Part) (sign := false) (sees := []) |>.mpr ⟨first, one, second, two, rfl⟩
      exact ⟨_, mem_routes.mpr ⟨useAt (next false) .products, by simp [parts], .inr ⟨2, .products, rfl, rfl, _,
        mem_routes.mpr ⟨_, belongs, .inl ⟨fun other => (table_does belongs other).1, rfl⟩⟩, rfl⟩⟩, .use .step⟩
    · have belongs := mem_table (Name := Part) (sign := true) (sees := []) |>.mpr ⟨first, one, second, two, rfl⟩
      exact ⟨_, mem_routes.mpr ⟨useAt (next true) .sums, by simp [parts], .inr ⟨2, .sums, rfl, rfl, _,
        mem_routes.mpr ⟨_, belongs, .inl ⟨fun other => (table_does belongs other).1, rfl⟩⟩, rfl⟩⟩, .use .step⟩

def whole : List (Step Mark Unit) := table true (next true) ++ table false (next false)

theorem whole_together : Together (routes (fun _ => whole) 1 ()) where
  each route member := by
    obtain ⟨step, belongs, ⟨_, rfl⟩ | ⟨_, other, _, does, _⟩⟩ := mem_routes.mp member <;>
      rcases List.mem_append.mp belongs with part | part
    · obtain ⟨first, _, second, _, rfl⟩ := mem_table.mp part; exact ⟨true, first, second, .step⟩
    · obtain ⟨first, _, second, _, rfl⟩ := mem_table.mp part; exact ⟨false, first, second, .step⟩
    · exact absurd does (table_does part other).1
    · exact absurd does (table_does part other).1
  every sign first one second two := by
    cases sign
    · have belongs := mem_table (Name := Unit) (sign := false) (sees := next false) |>.mpr ⟨first, one, second, two, rfl⟩
      exact ⟨_, mem_routes.mpr ⟨_, List.mem_append_right _ belongs, .inl ⟨fun other => (table_does belongs other).1, rfl⟩⟩, .step⟩
    · have belongs := mem_table (Name := Unit) (sign := true) (sees := next true) |>.mpr ⟨first, one, second, two, rfl⟩
      exact ⟨_, mem_routes.mpr ⟨_, List.mem_append_left _ belongs, .inl ⟨fun other => (table_does belongs other).1, rfl⟩⟩, .step⟩

/-- Two tables, and then which one applies. -/
noncomputable def twoTables : Course tasks Mark Part where
  skills := parts
  solver _ := .both
  taught _ := by simp
  within _ _ _ _ other _ := by cases other <;> simp
  shows _ := page
  reads _ := answer
  dag := {
    vertices := [.sums, .products, .both]
    nodup := by simp
    before := fun first second => first ≠ .both ∧ second = .both
    ends := by rintro first _ ⟨_, rfl⟩; cases first <;> simp
    irrefl := by rintro _ ⟨no, same⟩; exact no same
    trans := by rintro _ _ _ ⟨no, _⟩ ⟨_, same⟩; exact ⟨no, same⟩ }

/-- Everything in one skill. -/
noncomputable def oneSkill : Course tasks Mark Unit where
  skills _ := whole
  solver _ := ()
  taught _ := by simp
  within _ _ _ _ _ _ := by simp
  shows _ := page
  reads _ := answer
  dag := {
    vertices := [()]
    nodup := by simp
    before := fun _ _ => False
    ends := by simp
    irrefl := by simp
    trans := by simp }

theorem size_parts : twoTables.size .sums = 300 ∧ twoTables.size .products = 300 ∧ twoTables.size .both = 4 := by
  change ((parts .sums).map Step.size).sum = 300 ∧ ((parts .products).map Step.size).sum = 300 ∧ ((parts .both).map Step.size).sum = 4
  decide +kernel

theorem size_whole : oneSkill.size () = 800 := by change (whole.map Step.size).sum = 800; decide +kernel

theorem parts_learns (name : Part) {effort : Nat} (enough : twoTables.size name ≤ effort) :
    twoTables.Learns (twoTables.before name) name effort := by
  refine learns (course := twoTables) parts_together rfl (fun step member => ?_) (fun step member other uses => ?_) enough
  · change step ∈ parts name at member
    cases name
    · exact (table_does member .sums).2
    · exact (table_does member .sums).2
    · simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl
  · change step ∈ parts name at member
    cases name
    · exact absurd uses (table_does member other).1
    · exact absurd uses (table_does member other).1
    · refine ⟨other, (Course.mem_before _).mpr ⟨?_, rfl⟩, .refl⟩
      simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> cases uses <;> simp

theorem oneSkill_each {effort : Nat} (each : oneSkill.LearnsEach effort) : 800 ≤ effort := by
  have := (each () (by simp [oneSkill])).size_le _ (parts := [()]) (by simp) (fun _ _ => .self)
  simpa [size_whole] using this

theorem oneSkill_all {effort : Nat} (all : oneSkill.LearnsAll effort) : 800 ≤ effort := by
  have := all.size_le _ (parts := [()]) (by simp) (by simp [oneSkill])
  simpa [size_whole] using this

theorem twoTables_all : twoTables.LearnsAll 604 :=
  ⟨twoTables.size, fun name _ => parts_learns name (Nat.le_refl _), by
    have := size_parts
    change twoTables.size .sums + (twoTables.size .products + (twoTables.size .both + 0)) ≤ 604
    omega⟩

theorem twoTables_each : twoTables.LearnsEach 300 := fun name _ => parts_learns name (by
  have := size_parts; cases name <;> omega)

/-- Learning takes 604 instead of 800, and 300 instead of 800 for the hardest skill. Doing takes the same. -/
theorem tables_better : twoTables.Better oneSkill := by
  refine ⟨solves parts_together rfl rfl, solves whole_together rfl rfl, ⟨fun effort all => ?_, fun effort each => ?_, fun _ problem effort done => ?_⟩, fun back => ?_⟩
  · exact twoTables_all.more _ (by have := oneSkill_all all; omega)
  · exact fun name member => (twoTables_each name member).more _ (by have := oneSkill_each each; omega)
  · exact (does (course := twoTables) parts_together rfl problem effort).mpr ((does (course := oneSkill) whole_together rfl problem effort).mp done)
  · have := oneSkill_all (back.1 604 twoTables_all)
    omega

#print axioms tables_better
end Ink.MixedTables
