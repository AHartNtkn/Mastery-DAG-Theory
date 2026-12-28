import Filling
import SkillModel
import TaskContract

/-! Mastery DAGs of skills on paper and in mind, and how they compare.

Each task has one skill in the DAG that solves it, using its own steps and the skills that it uses. The order
says which skills are mastered before another is learned. -/

set_option autoImplicit false

namespace Ink

open Contracts SkillModel

variable {Mark Name : Type} [DecidableEq Mark]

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
  /-- Whatever a skill in the DAG uses is in the DAG too. -/
  within : ∀ name ∈ dag.vertices, ∀ step ∈ skills name, ∀ other, step.does = .use other → other ∈ dag.vertices
  shows : ∀ tag, tasks.Problem tag → Page Mark
  reads : ∀ tag, (Site → Option Mark) → Option (tasks.Answer tag)

namespace Course

variable {tasks : Tasks} (course : Course tasks Mark Name)

/-- Work on one problem, before anything has been done. -/
def start (tag : tasks.Tag) (problem : tasks.Problem tag) : Work Mark := ⟨course.shows tag problem, []⟩

/-- Every step that the DAG brings to a task: those of the skill that solves it, and of the skills that it uses. -/
def steps (tag : tasks.Tag) : List (Route Mark Name) := routes course.skills course.dag.vertices.length (course.solver tag)

/-- The DAG solves all its tasks: on every problem the average effort is finite, and whenever the work is over, the
answer on the page is right. -/
def Solves : Prop := ∀ tag problem, (∃ effort, Does (course.steps tag) (fun _ => true) (course.start tag problem) effort) ∧
  ∀ last, Reaches (course.steps tag) (course.start tag problem) last → options (course.steps tag) last = [] →
    ∃ answer, course.reads tag last.page.at = some answer ∧ (tasks.task tag).accepts problem answer

open Classical in
/-- The steps that come from this skill, wherever it applies. -/
noncomputable def through (tag : tasks.Tag) (name : Name) : List (Route Mark Name) :=
  (course.steps tag).filter fun route => ∃ part ∈ route, part.1 = name

/-- What a learner of this skill practices on: any work that comes about on some problem of the task, carried on with only
the steps that come from this skill. -/
def Practice (tag : tasks.Tag) (name : Name) (work : Work Mark) : Prop := ∃ problem first,
  Reaches (course.steps tag) (course.start tag problem) first ∧ Reaches (course.through tag name) first work

/-- While someone learns the skill `name`, this part of it, or of a skill that it uses, takes at most this much attention
whenever a step is taken by way of that part. If that never happens, only its size counts. -/
def Costs (name part : Name) (step : Step Mark Name) (effort : Nat) : Prop := step.size ≤ effort ∧
  ∀ tag work act, course.Practice tag name work → act ∈ options (course.through tag name) work →
    (∃ route ∈ course.through tag name, (part, step) ∈ route ∧ act ∈ route.acts work) →
      load (course.through tag name) work act + step.cue ≤ effort

/-- The skill can be learned with this effort by someone who has mastered these others. Each new part counts once. -/
def Learns (mastered : List Name) (name : Name) (effort : Nat) : Prop :=
  ∃ (new : List Name) (cost : Name → Step Mark Name → Nat), new.Nodup ∧ (∀ part, course.skills.Needs mastered name part → part ∈ new) ∧
    (∀ part ∈ new, ∀ step ∈ course.skills part, course.Costs name part step (cost part step)) ∧
    (new.map fun part => ((course.skills part).map (cost part)).sum).sum ≤ effort

open Classical in
/-- The prerequisites of a skill. -/
noncomputable def before (name : Name) : List Name := course.dag.vertices.filter fun prior => course.dag.before prior name

omit [DecidableEq Mark] in
theorem mem_before {prior name : Name} : prior ∈ course.before name ↔ course.dag.before prior name := by
  simp only [before, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun earlier => ⟨(course.dag.ends _ _ earlier).1, earlier⟩⟩

/-- All the skills together can be learned with this effort. -/
def LearnsAll (effort : Nat) : Prop := ∃ share : Name → Nat,
  (∀ name ∈ course.dag.vertices, course.Learns (course.before name) name (share name)) ∧
    (course.dag.vertices.map share).sum ≤ effort

/-- Each skill can be learned with this effort. -/
def LearnsEach (effort : Nat) : Prop := ∀ name ∈ course.dag.vertices, course.Learns (course.before name) name effort

/-- On some problem, a step of the first skill is taken by way of the second. -/
def Uses (second first : Name) : Prop := ∃ tag problem work, Reaches (course.steps tag) (course.start tag problem) work ∧
  ∃ act ∈ options (course.steps tag) work, ∃ route ∈ course.steps tag, act ∈ route.acts work ∧ [second, first].Sublist (route.map (·.1))

open Classical in
/-- An edge helps when the second skill uses the first, and takes less effort to learn with it mastered than without. -/
def Helps (first second : Name) : Prop := course.Uses second first ∧ ∃ effort, course.Learns (course.before second) second effort ∧
  ¬ course.Learns ((course.before second).filter (· ≠ first)) second effort

/-- Every edge helps. -/
def Useful : Prop := ∀ first second, Cover course.dag first second → course.Helps first second

variable {Other Third OtherName ThirdName : Type} [DecidableEq Other] [DecidableEq Third]

/-- No worse at learning, in total and for the hardest skill, and no worse at doing any problem once everything is
mastered. The two may use different marks and different skills. -/
def NoWorse (one : Course tasks Mark Name) (other : Course tasks Other OtherName) : Prop :=
  (∀ effort, other.LearnsAll effort → one.LearnsAll effort) ∧
  (∀ effort, other.LearnsEach effort → one.LearnsEach effort) ∧
  ∀ tag problem effort, Does (other.steps tag) (fun _ => true) (other.start tag problem) effort →
    Does (one.steps tag) (fun _ => true) (one.start tag problem) effort

/-- Better at something and no worse at anything. If the two are equal, better is the one where every edge helps. -/
def Better (one : Course tasks Mark Name) (other : Course tasks Other OtherName) : Prop :=
  one.Solves ∧ other.Solves ∧ one.NoWorse other ∧ (other.NoWorse one → one.Useful ∧ ¬ other.Useful)

omit [DecidableEq Third] in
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

theorem Learns.more {mastered : List Name} {name : Name} {effort more : Nat} (learns : course.Learns mastered name effort)
    (enough : effort ≤ more) : course.Learns mastered name more := by
  obtain ⟨new, cost, a, b, c, sum⟩ := learns
  exact ⟨new, cost, a, b, c, Nat.le_trans sum enough⟩

theorem LearnsAll.more {effort more : Nat} (all : course.LearnsAll effort) (enough : effort ≤ more) : course.LearnsAll more := by
  obtain ⟨share, learns, sum⟩ := all
  exact ⟨share, learns, Nat.le_trans sum enough⟩

/-- Suppose that every step on every problem writes a mark that belongs. With whatever it uses already mastered, learning a
skill takes only the sizes of its own parts. -/
theorem learns_filling (filled : ∀ tag problem, ∃ finished, Fills (course.steps tag) (course.shows tag problem) finished)
    {mastered : List Name} {name : Name} (own : ∀ step ∈ course.skills name, step.uses = [])
    (known : ∀ step ∈ course.skills name, ∀ other, step.does = .use other → course.skills.Mastered mastered other)
    {effort : Nat} (enough : course.size name ≤ effort) : course.Learns mastered name effort := by
  refine ⟨[name], fun _ => Step.size, by simp, ?_, ?_, by simpa [size] using enough⟩
  · intro part needs
    have : part = name := by
      induction needs with
      | self => rfl
      | used _ member uses new ih => subst ih; exact absurd (known _ member _ uses) new
    simp [this]
  · intro part here step member
    obtain rfl : part = name := by simpa using here
    refine ⟨Nat.le_refl _, ?_⟩
    rintro tag work act ⟨problem, first, before, after⟩ can _
    obtain ⟨finished, filled⟩ := filled tag problem
    have midway := filled.reaches before ⟨_, filled.begin, rfl⟩
    have some_ := filled.some (part := course.through tag part) fun route member => (List.mem_filter.mp member).1
    obtain ⟨now, midway, rfl⟩ := some_.reaches after midway
    rw [some_.load midway can]
    simp [Step.size, own step member]

end Course
end Ink
