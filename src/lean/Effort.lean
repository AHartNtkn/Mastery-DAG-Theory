import Machine
import SkillModel
import TaskContract

/-! Mastery DAGs of skills on paper and in mind, and how they compare.

Each task has one skill in the DAG that solves it, using its own steps and the skills that those steps use. The order
says which skills are mastered before another is learned. -/

set_option autoImplicit false

namespace Ink

open Contracts SkillModel

variable {Mark Name : Type} [DecidableEq Mark] [DecidableEq Name]

/-- The skill is the first one, or is used by it, directly or not. -/
inductive Library.Within (skills : Library Mark Name) (part : Name) : Name → Prop where
  | refl : Within skills part part
  | used {whole step next} (member : step ∈ skills whole) (uses : step.does = .use next)
      (within : Within skills part next) : Within skills part whole

/-- Whoever has mastered a skill has mastered the skills it uses. -/
def Library.Mastered (skills : Library Mark Name) (known : List Name) (name : Name) : Prop :=
  ∃ whole ∈ known, skills.Within name whole

/-- What has to be learned for a skill: the skill itself, and the skills it uses that aren't mastered yet. -/
inductive Library.Needs (skills : Library Mark Name) (known : List Name) (whole : Name) : Name → Prop where
  | self : Needs skills known whole whole
  | used {user step name} (user_ : Needs skills known whole user) (member : step ∈ skills user) (uses : step.does = .use name)
      (new : ¬ skills.Mastered known name) : Needs skills known whole name

/-- Tasks, each with its own problems and answers. A problem is one input of a task, such as 47 + 58. -/
structure Tasks where
  Tag : Type
  Problem : Tag → Type
  Answer : Tag → Type
  task : ∀ tag, Task (Problem tag) (Answer tag)

/-- A mastery DAG: its skills and their order, the skill that solves each task, and the way it writes problems and reads
answers. -/
structure Course (tasks : Tasks) (Mark Name : Type) where
  skills : Library Mark Name
  dag : MasteryDAG Name
  solver : tasks.Tag → Name
  taught : ∀ tag, solver tag ∈ dag.vertices
  shows : ∀ tag, tasks.Problem tag → Page Mark
  reads : ∀ tag, (Site → Option Mark) → Option (tasks.Answer tag)

namespace Course

variable {tasks : Tasks} (course : Course tasks Mark Name)

/-- Work on one problem, before anything has been done. -/
def start (tag : tasks.Tag) (problem : tasks.Problem tag) : Work Mark Name :=
  ⟨course.shows tag problem, [], [course.solver tag]⟩

/-- The DAG solves all its tasks: on every problem the average effort is finite, and whenever the work is over, the
answer on the page is right. -/
def Solves : Prop := ∀ tag problem, (∃ effort, Does course.skills (fun _ => true) (course.start tag problem) effort) ∧
  ∀ last, Reaches course.skills (course.start tag problem) last → options course.skills last = [] →
    ∃ answer, course.reads tag last.page.at = some answer ∧ (tasks.task tag).accepts problem answer

/-- Where the learner starts using a skill: on the problems of the tasks that it solves, and wherever the work on some
problem takes it up. -/
inductive Meets (name : Name) : Work Mark Name → Prop where
  | problem {tag problem} (solves : course.solver tag = name) : Meets name (course.start tag problem)
  | taken {tag problem work act} (reaches : Reaches course.skills (course.start tag problem) work)
      (can : act ∈ options course.skills work) (starts : act.done = .started name) :
      Meets name { work.after act with inUse := [name] }

open Classical in
/-- Which skills someone has mastered who has mastered these. -/
noncomputable def known (mastered : List Name) (name : Name) : Bool := course.skills.Mastered mastered name

/-- The skill can be learned with this effort by someone who has mastered these others. Each new step counts once, at
the most attention it takes when the learner works with the skill where the DAG has a use for it. -/
def Learns (mastered : List Name) (name : Name) (effort : Nat) : Prop :=
  ∃ (new : List Name) (cost : Name → Step Mark Name → Nat), new.Nodup ∧ (∀ part, course.skills.Needs mastered name part → part ∈ new) ∧
    (∀ part ∈ new, ∀ step ∈ course.skills part, Costs course.skills (course.known mastered) (course.Meets name) part step (cost part step)) ∧
    (new.map fun part => ((course.skills part).map (cost part)).sum).sum ≤ effort

open Classical in
/-- The prerequisites of a skill. -/
noncomputable def before (name : Name) : List Name := course.dag.vertices.filter fun prior => course.dag.before prior name

omit [DecidableEq Mark] [DecidableEq Name] in
theorem mem_before {prior name : Name} : prior ∈ course.before name ↔ course.dag.before prior name := by
  simp only [before, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun earlier => ⟨(course.dag.ends _ _ earlier).1, earlier⟩⟩

/-- All the skills together can be learned with this effort. -/
def LearnsAll (effort : Nat) : Prop := ∃ share : Name → Nat,
  (∀ name ∈ course.dag.vertices, course.Learns (course.before name) name (share name)) ∧
    (course.dag.vertices.map share).sum ≤ effort

/-- Each skill can be learned with this effort. -/
def LearnsEach (effort : Nat) : Prop := ∀ name ∈ course.dag.vertices, course.Learns (course.before name) name effort

open Classical in
/-- An edge helps when the second skill takes less effort to learn with the first one mastered than without it. -/
def Helps (first second : Name) : Prop := ∃ effort, course.Learns (course.before second) second effort ∧
  ¬ course.Learns ((course.before second).filter (· ≠ first)) second effort

/-- Every edge helps. -/
def Useful : Prop := ∀ first second, Cover course.dag first second → course.Helps first second

variable {Other Third OtherName ThirdName : Type} [DecidableEq Other] [DecidableEq Third] [DecidableEq OtherName] [DecidableEq ThirdName]

/-- No worse at learning, in total and for the hardest skill, and no worse at doing any problem once everything is
mastered. The two may use different marks and different skills. -/
def NoWorse (one : Course tasks Mark Name) (other : Course tasks Other OtherName) : Prop :=
  (∀ effort, other.LearnsAll effort → one.LearnsAll effort) ∧
  (∀ effort, other.LearnsEach effort → one.LearnsEach effort) ∧
  ∀ tag problem effort, Does other.skills (fun _ => true) (other.start tag problem) effort →
    Does one.skills (fun _ => true) (one.start tag problem) effort

/-- Better at something and no worse at anything. If the two are equal, better is the one where every edge helps. -/
def Better (one : Course tasks Mark Name) (other : Course tasks Other OtherName) : Prop :=
  one.Solves ∧ other.Solves ∧ one.NoWorse other ∧ (other.NoWorse one → one.Useful ∧ ¬ other.Useful)

omit [DecidableEq Third] [DecidableEq ThirdName] in
theorem NoWorse.refl : course.NoWorse course := ⟨fun _ => id, fun _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans {one : Course tasks Mark Name} {other : Course tasks Other OtherName} {third : Course tasks Third ThirdName}
    (first : one.NoWorse other) (second : other.NoWorse third) : one.NoWorse third :=
  ⟨fun effort all => first.1 _ (second.1 effort all), fun effort each => first.2.1 _ (second.2.1 effort each),
    fun tag problem effort does => first.2.2 tag problem _ (second.2.2 tag problem effort does)⟩

theorem Better.trans {one : Course tasks Mark Name} {other : Course tasks Other OtherName} {third : Course tasks Third ThirdName}
    (first : one.Better other) (second : other.Better third) : one.Better third :=
  ⟨first.1, second.2.1, first.2.2.1.trans second.2.2.1, fun back =>
    ⟨(first.2.2.2 (second.2.2.1.trans back)).1, (second.2.2.2 (back.trans first.2.2.1)).2⟩⟩

/-- Two DAGs can't each be better than the other. -/
theorem Better.asymm {one : Course tasks Mark Name} {other : Course tasks Other OtherName} (first : one.Better other) :
    ¬ other.Better one := fun second =>
  (first.2.2.2 second.2.2.1).2 (second.2.2.2 first.2.2.1).1

/-- The sizes of the steps of a skill, added up. -/
def size (name : Name) : Nat := ((course.skills name).map (·.size)).sum

theorem sum_le {Item : Type} {few : Item → Nat} {many : Item → Nat} : ∀ {parts all : List Item}, parts.Nodup → (∀ part ∈ parts, part ∈ all) →
    (∀ part ∈ parts, few part ≤ many part) → (parts.map few).sum ≤ (all.map many).sum
  | [], _, _, _, _ => by simp
  | part :: parts, all, distinct, within, each => by
    obtain ⟨front, back, rfl⟩ := List.append_of_mem (within part (by simp))
    have rest := sum_le (all := front ++ back) (List.nodup_cons.mp distinct).2 (fun other member => by
      have := within other (by simp [member])
      have different : other ≠ part := by rintro rfl; exact (List.nodup_cons.mp distinct).1 member
      simp_all) fun other member => each other (by simp [member])
    have now := each part (by simp)
    simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at rest ⊢
    omega

/-- Learning a skill takes at least the sizes of all the new steps, in the skill and in the skills it uses that aren't mastered. -/
theorem Learns.size_le {mastered : List Name} {name : Name} {effort : Nat} (learns : course.Learns mastered name effort)
    {parts : List Name} (distinct : parts.Nodup) (needed : ∀ part ∈ parts, course.skills.Needs mastered name part) :
    (parts.map course.size).sum ≤ effort := by
  obtain ⟨new, cost, _, all, enough, sum⟩ := learns
  refine Nat.le_trans (sum_le distinct (fun part member => all part (needed part member)) fun part member => ?_) sum
  have more : ∀ list : List (Step Mark Name), (∀ step ∈ list, step.size ≤ cost part step) →
      (list.map (·.size)).sum ≤ (list.map (cost part)).sum := by
    intro list; induction list with
    | nil => simp
    | cons first rest ih => intro all; simp at all ⊢; have := ih all.2; omega
  exact more _ fun step belongs => (enough part (all part (needed part member)) step belongs).1

/-- All the skills together take at least the sizes of their steps. -/
theorem LearnsAll.size_le {effort : Nat} (all : course.LearnsAll effort) {parts : List Name} (distinct : parts.Nodup)
    (taught : ∀ part ∈ parts, part ∈ course.dag.vertices) : (parts.map course.size).sum ≤ effort := by
  obtain ⟨share, learns, sum⟩ := all
  refine Nat.le_trans (sum_le distinct taught fun part member => ?_) sum
  simpa using (learns part (taught part member)).size_le course (parts := [part]) (by simp) (by simpa using .self)

end Course
end Ink
