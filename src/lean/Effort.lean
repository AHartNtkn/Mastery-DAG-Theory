import Machine
import SkillModel
import TaskContract

/-! Mastery DAGs of skills on paper and in mind, and how they compare.

A skill is a set of steps. While a learner works, every step of every mastered skill is available, wherever its
situation comes up. The order says which skills are automatic before another is learned. -/

set_option autoImplicit false

namespace Ink

open Contracts SkillModel

variable {Mark : Type} [DecidableEq Mark]

abbrev Skill (Mark : Type) := List (Step Mark)

/-- The steps of a skill that are still new to someone who has mastered these others. A shared part is not new if it
is a mastered skill of its own. -/
def Skill.new (skill : Skill Mark) (mastered : List (Skill Mark)) : List (Step Mark) :=
  skill.filter fun step => ¬ ∃ part ∈ mastered, step ∈ part ∧ part ⊆ skill

theorem Skill.mem_new {skill : Skill Mark} {mastered : List (Skill Mark)} {step : Step Mark} :
    step ∈ skill.new mastered ↔ step ∈ skill ∧ ¬ ∃ part ∈ mastered, step ∈ part ∧ part ⊆ skill := by
  simp [Skill.new]

/-- Tasks, each with its own problems and answers. A problem is one input of a task, such as 47 + 58. -/
structure Tasks where
  Tag : Type
  Problem : Tag → Type
  Answer : Tag → Type
  task : ∀ tag, Task (Problem tag) (Answer tag)

/-- A mastery DAG, along with the way it writes problems and reads answers. -/
structure Course (tasks : Tasks) (Mark : Type) where
  shows : ∀ tag, tasks.Problem tag → Page Mark
  reads : ∀ tag, (Site → Option Mark) → Option (tasks.Answer tag)
  dag : MasteryDAG (Skill Mark)

namespace Course

variable {tasks : Tasks} (course : Course tasks Mark)

/-- Everything a learner can do who has mastered the DAG. -/
def steps : List (Step Mark) := course.dag.vertices.flatten

def Shown (page : Page Mark) : Prop := ∃ tag problem, page = course.shows tag problem

/-- Work on one problem, before anything has been done. -/
def start (tag : tasks.Tag) (problem : tasks.Problem tag) : Work Mark := ⟨course.shows tag problem, []⟩

/-- The DAG solves all its tasks: on every problem the average effort is finite, and whenever the work is over, the
answer on the page is right. -/
def Solves : Prop := ∀ tag problem, (∃ effort, Does course.steps (course.start tag problem) effort) ∧
  ∀ last, Reaches course.steps (course.start tag problem) last → options course.steps last = [] →
    ∃ answer, course.reads tag last.page.at = some answer ∧ (tasks.task tag).accepts problem answer

/-- The skill can be learned with this effort by someone who has mastered these others. -/
def Learns (mastered : List (Skill Mark)) (skill : Skill Mark) (effort : Nat) : Prop :=
  ∃ cost : Step Mark → Nat, (∀ step ∈ skill.new mastered, Costs course.steps course.Shown step (cost step)) ∧
    ((skill.new mastered).eraseDups.map cost).sum ≤ effort

open Classical in
noncomputable def before (skill : Skill Mark) : List (Skill Mark) :=
  course.dag.vertices.filter fun prior => course.dag.before prior skill

omit [DecidableEq Mark] in
theorem mem_before {prior skill : Skill Mark} : prior ∈ course.before skill ↔ course.dag.before prior skill := by
  simp only [before, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun earlier => ⟨(course.dag.ends _ _ earlier).1, earlier⟩⟩

/-- All the skills together can be learned with this effort. -/
def LearnsAll (effort : Nat) : Prop := ∃ share : Skill Mark → Nat,
  (∀ skill ∈ course.dag.vertices, course.Learns (course.before skill) skill (share skill)) ∧
    (course.dag.vertices.map share).sum ≤ effort

/-- Each skill can be learned with this effort. -/
def LearnsEach (effort : Nat) : Prop := ∀ skill ∈ course.dag.vertices, course.Learns (course.before skill) skill effort

/-- An edge helps when some steps that the first skill makes automatic would otherwise be new in the second, and
come up in the same work as the rest of the second. -/
def Helps (first second : Skill Mark) : Prop := first ⊆ second ∧
  ∃ shared ∈ first, ∃ own ∈ second, own ∉ first ∧
    (¬ ∃ part ∈ course.before second, part ≠ first ∧ shared ∈ part ∧ part ⊆ second) ∧
    ∃ tag problem, ComesUp shared (course.start tag problem) ∧ ComesUp own (course.start tag problem)
where
  ComesUp (step : Step Mark) (work : Work Mark) : Prop :=
    ∃ last act, Reaches course.steps work last ∧ act ∈ options course.steps last ∧ act ∈ step.ways last

/-- Every edge helps. -/
def Useful : Prop := ∀ first second, Cover course.dag first second → course.Helps first second

/-- No worse at learning, in total and for the hardest skill, and no worse at doing, on every problem. The two may
use different marks. -/
def NoWorse {Other : Type} [DecidableEq Other] (one : Course tasks Mark) (other : Course tasks Other) : Prop :=
  (∀ effort, other.LearnsAll effort → one.LearnsAll effort) ∧
  (∀ effort, other.LearnsEach effort → one.LearnsEach effort) ∧
  ∀ tag problem effort, Does other.steps (other.start tag problem) effort → Does one.steps (one.start tag problem) effort

def Better {Other : Type} [DecidableEq Other] (one : Course tasks Mark) (other : Course tasks Other) : Prop :=
  one.Solves ∧ other.Solves ∧ one.NoWorse other ∧ ¬ other.NoWorse one

theorem NoWorse.refl : course.NoWorse course := ⟨fun _ => id, fun _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans {Other Third : Type} [DecidableEq Other] [DecidableEq Third] {one : Course tasks Mark}
    {other : Course tasks Other} {third : Course tasks Third} (first : one.NoWorse other) (second : other.NoWorse third) :
    one.NoWorse third :=
  ⟨fun effort all => first.1 _ (second.1 effort all), fun effort each => first.2.1 _ (second.2.1 effort each),
    fun tag problem effort does => first.2.2 tag problem _ (second.2.2 tag problem effort does)⟩

theorem Better.trans {Other Third : Type} [DecidableEq Other] [DecidableEq Third] {one : Course tasks Mark}
    {other : Course tasks Other} {third : Course tasks Third} (first : one.Better other) (second : other.Better third) :
    one.Better third :=
  ⟨first.1, second.2.1, first.2.2.1.trans second.2.2.1, fun back => first.2.2.2 (second.2.2.1.trans back)⟩

end Course

/-- The least effort of learning, once each step has its cost. -/
def total (cost : Step Mark → Nat) (steps : List (Step Mark)) : Nat := (steps.eraseDups.map cost).sum

theorem nodup_eraseDups {Item : Type} [DecidableEq Item] (items : List Item) : items.eraseDups.Nodup := by
  generalize size : items.length = count
  induction count using Nat.strongRecOn generalizing items with
  | ind count ih =>
    cases items with
    | nil => simp
    | cons item items =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun other => !other == item) items
      simp at size; omega

theorem sum_eq {Item : Type} [DecidableEq Item] (cost : Item → Nat) {one other : List Item} (first : one.Nodup)
    (second : other.Nodup) (same : ∀ item, item ∈ one ↔ item ∈ other) : (one.map cost).sum = (other.map cost).sum :=
  (((List.perm_ext_iff_of_nodup first second).mpr same).map cost).sum_nat

/-- Mastering a part first takes exactly that part's effort off what is left, whatever the rest of the skill is. Dividing a
skill into a part and the rest leaves the total as it was. -/
theorem part_saves (cost : Step Mark → Nat) {part whole : Skill Mark} (within : part ⊆ whole) :
    total cost whole = total cost part + total cost (whole.new [part]) := by
  unfold total
  rw [← List.sum_append_nat, ← List.map_append]
  refine sum_eq cost (nodup_eraseDups _) (List.nodup_append.mpr ⟨(nodup_eraseDups _), (nodup_eraseDups _), ?_⟩) fun step => ?_
  · rintro step first _ second rfl
    simp only [List.mem_eraseDups, Skill.mem_new] at first second
    exact second.2 ⟨part, by simp, first, within⟩
  · simp only [List.mem_eraseDups, List.mem_append, Skill.mem_new]
    constructor
    · intro member
      by_cases first : step ∈ part
      · exact .inl first
      · exact .inr ⟨member, fun ⟨other, same, inside, _⟩ => first (List.mem_singleton.mp same ▸ inside)⟩
    · rintro (first | second)
      · exact within first
      · exact second.1

/-- Mastering more never makes a skill harder to learn. -/
theorem new_mono {skill : Skill Mark} {fewer more : List (Skill Mark)} (included : fewer ⊆ more) :
    skill.new more ⊆ skill.new fewer := fun step member => by
  rw [Skill.mem_new] at member ⊢
  exact ⟨member.1, fun ⟨part, known, rest⟩ => member.2 ⟨part, included known, rest⟩⟩

end Ink
