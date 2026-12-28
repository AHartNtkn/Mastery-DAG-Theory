import SkillModel

/-! What a mastery DAG says, and when one is better than another, whatever the model of what a learner does.

Each skill contributes something to a program. Learning a skill changes the program that the learner runs: it consists of what
the skill contributes and what everything before it in the DAG contributes. A model says what a contribution is, how much there
is to learn in it, when it comes up, and how much attention a problem takes with a program. The attention depends on what is
automatic. A contribution becomes automatic by being used: everything in it has to come up on the problems, with a program that
the learner has learned. When a task is done, everything in the DAG is automatic.

Nothing here says how a program works. -/

set_option autoImplicit false

namespace Mastery

open SkillModel

universe u

/-- What a model supplies. A program is a set of contributions, so their order doesn't matter, and nothing counts twice. Two DAGs
are compared within one model, so that both count in the same way. They may still write the same problems differently. -/
structure Model {Tag : Type} (Problem : Tag → Type) (Part : Type) where
  /-- The ways of writing the problems and their answers. -/
  Writing : Type u
  /-- How much there is to learn in what a skill contributes. -/
  content : Part → Nat
  /-- With this program, everything in this contribution comes up on some problem of the tasks. -/
  comesUp : Writing → (Part → Prop) → Part → Prop
  /-- With this program, whatever comes out for the problem is a right answer. -/
  right : Writing → (Part → Prop) → ∀ tag, Problem tag → Prop
  /-- When these contributions are automatic, working on the problem with this program takes at most this much attention. -/
  attention : Writing → (Part → Prop) → (Part → Prop) → ∀ tag, Problem tag → Rat → Prop
  /-- Being automatic never makes anything take more attention. -/
  easier : ∀ {writing fewer more program tag problem most}, (∀ part, fewer part → more part) →
    attention writing fewer program tag problem most → attention writing more program tag problem most

variable {Tag Part : Type} {Problem : Tag → Type}

/-- A mastery DAG for some tasks, with what each skill contributes and how the problems are written. -/
structure Course (model : Model.{u} Problem Part) (Skill : Type) where
  dag : MasteryDAG Skill
  part : Skill → Part
  /-- The skill that each task is about. -/
  anchor : Tag → Skill
  taught : ∀ tag, anchor tag ∈ dag.vertices
  writing : model.Writing

namespace Course

variable {model : Model.{u} Problem Part} {Skill Skill' Skill'' : Type}

section One

variable (course : Course model Skill)

/-- The skills that make up the program of a learner who has just learned this one: the skill, and everything before it. -/
def program (skill : Skill) : Skill → Prop := fun other => other = skill ∨ course.dag.before other skill

/-- Everything in the DAG. Tasks are done with all of it mastered, so skills can get in each other's way. -/
def all : Skill → Prop := (· ∈ course.dag.vertices)

/-- What these skills contribute. -/
def parts (skills : Skill → Prop) : Part → Prop := fun part => ∃ skill, skills skill ∧ course.part skill = part

/-- What is automatic for a learner who has learned these skills: whatever has come up in full with the program of one of them. -/
def automatic (learned : Skill → Prop) : Part → Prop := fun part =>
  ∃ skill, learned skill ∧ course.parts (course.program skill) part ∧ model.comesUp course.writing (course.parts (course.program skill)) part

/-- The attention that a problem takes with this program, for a learner who has learned these skills before. -/
def Takes (learned program : Skill → Prop) (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  model.attention course.writing (course.automatic learned) (course.parts program) tag problem most

/-- The attention that a problem takes at most while this skill is being learned, after everything before it. -/
def Learning (skill : Skill) (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  course.Takes (course.dag.before · skill) (course.program skill) tag problem most

/-! When an edge helps. -/

/-- The program always gives right answers in this task. -/
def Solves (program : Skill → Prop) (tag : Tag) : Prop := ∀ problem, model.right course.writing (course.parts program) tag problem

/-- One situation of the learner is better than another for a task: with what was learned before and the program at hand, the
task is solved if it was, no problem takes more attention, and some problem takes less. -/
def Beats (one other : (Skill → Prop) × (Skill → Prop)) (tag : Tag) : Prop :=
  course.Solves one.2 tag ∧ course.Solves other.2 tag ∧
    (∀ problem most, course.Takes other.1 other.2 tag problem most → course.Takes one.1 one.2 tag problem most) ∧
    ∃ problem most, course.Takes one.1 one.2 tag problem most ∧ ¬ course.Takes other.1 other.2 tag problem most

/-- What the learner of `second` has before learning it, and with it, if the edge from `first` is taken away. -/
def without (first second : Skill) : (Skill → Prop) × (Skill → Prop) :=
  (fun other => course.dag.before other second ∧ other ≠ first, fun other => course.program second other ∧ other ≠ first)

def withAll (second : Skill) : (Skill → Prop) × (Skill → Prop) := (fun other => course.dag.before other second, course.program second)

/-- Some of the second skill never comes up while it is being learned, unless the first one is there. -/
def Needed (first second : Skill) : Prop :=
  model.comesUp course.writing (course.parts (course.program second)) (course.part second) ∧
    ¬ model.comesUp course.writing (course.parts (course.without first second).2) (course.part second)

/-- The second skill solves a task, and learning it takes less attention with the first one before it. What the second skill adds
has to matter for that task: what comes before it doesn't already do as well. -/
def Eases (first second : Skill) : Prop := ∃ tag, course.Beats (course.withAll second) (course.without first second) tag ∧
  ¬ (course.Solves (course.dag.before · second) tag ∧ ∀ problem most, course.Learning second tag problem most →
    course.Takes (course.dag.before · second) (course.dag.before · second) tag problem most)

/-- What the author of a DAG proves to justify an edge. The first skill can be mastered before the second one, so what it
contributes is automatic by then. And learning the second one goes better with the edge than without it. -/
def Helps (first second : Skill) : Prop :=
  course.dag.before first second ∧ course.automatic (course.dag.before · second) (course.part first) ∧
    (course.Needed first second ∨ course.Eases first second)

/-- Every edge helps. An edge that follows from others isn't drawn, so it needs no reason of its own. -/
def Justified : Prop := ∀ first second, Cover course.dag first second → course.Helps first second

/-! The whole DAG. -/

/-- The problem takes at most this much attention once everything is mastered. -/
def WhenMastered (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  model.attention course.writing (course.parts course.all) (course.parts course.all) tag problem most

/-- Every task is solved by the program of its own skill, and still solved with everything mastered. The work always ends. -/
def Valid : Prop := ∀ tag, course.Solves (course.program (course.anchor tag)) tag ∧ course.Solves course.all tag ∧
  ∀ problem, (∃ most, course.Learning (course.anchor tag) tag problem most) ∧ ∃ most, course.WhenMastered tag problem most

/-- How much there is to learn, in all the skills together. -/
def total : Nat := (course.dag.vertices.map fun skill => model.content (course.part skill)).sum

/-- How much there is to learn in the skill that has the most. -/
def hardest : Nat := course.dag.vertices.foldr (fun skill most => max (model.content (course.part skill)) most) 0

/-- At every skill on the way to the one that the task is about, the problem takes at most this much attention while that skill is
being learned. -/
def WhileLearning (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  ∀ skill, course.program (course.anchor tag) skill → course.Learning skill tag problem most

/-- The skills can be mastered one after another in a chain of this many prerequisites. -/
inductive Chain : Skill → Nat → Prop where
  | single {skill} (known : skill ∈ course.dag.vertices) : Chain skill 1
  | step {first second length} (chain : Chain first length) (before : course.dag.before first second) : Chain second (length + 1)

/-- The number of skills on a longest chain. This and the number of skills show how finely a DAG is cut up. They decide
nothing. -/
def HasDepth (depth : Nat) : Prop :=
  (depth = 0 ∨ ∃ skill, course.Chain skill depth) ∧ ∀ skill length, course.Chain skill length → length ≤ depth

variable {course}

/-- What is automatic doesn't get lost when more is learned. -/
theorem automatic_mono {fewer more : Skill → Prop} (grows : ∀ skill, fewer skill → more skill) (part : Part) :
    course.automatic fewer part → course.automatic more part := fun ⟨skill, learned, rest⟩ => ⟨skill, grows skill learned, rest⟩

theorem automatic_none : course.automatic (fun _ => False) = fun _ => False := by funext part; simp [automatic]

theorem without_parts {first second copied : Skill} (different : copied ≠ first) (known : course.program second copied)
    (same : course.part first = course.part copied) :
    course.parts (course.without first second).2 = course.parts (course.program second) := by
  funext part
  refine propext ⟨fun ⟨skill, taken, is⟩ => ⟨skill, taken.1, is⟩, fun ⟨skill, taken, is⟩ => ?_⟩
  by_cases it : skill = first
  · subst it; exact ⟨copied, ⟨known, different⟩, same.symm.trans is⟩
  · exact ⟨skill, ⟨taken, it⟩, is⟩

/-- An edge from a copy of another skill doesn't help, if learning the copy makes nothing automatic that wasn't already. -/
theorem copy_not_helps {first copied second : Skill} (different : copied ≠ first) (known : course.program second copied)
    (same : course.part first = course.part copied)
    (nothing : ∀ part, course.automatic (· = first) part → course.automatic (course.without first second).1 part) :
    ¬ course.Helps first second := by
  have parts_same := without_parts different known same
  rintro ⟨_, _, ⟨yes, no⟩ | ⟨tag, ⟨_, _, _, problem, most, less, not⟩, _⟩⟩
  · exact no (parts_same ▸ yes)
  · refine not ?_
    unfold Takes at less ⊢
    rw [parts_same]
    refine model.easier ?_ less
    rintro part ⟨skill, before, rest⟩
    by_cases it : skill = first
    · exact nothing part ⟨skill, it, rest⟩
    · exact ⟨skill, ⟨before, it⟩, rest⟩

/-- An edge from a copy of the skill being learned doesn't help. The copy already does everything. -/
theorem copy_of_itself_not_helps {first second : Skill} (same : course.part first = course.part second) : ¬ course.Helps first second := by
  rintro ⟨before, _, ⟨yes, no⟩ | ⟨tag, ⟨solves, _⟩, idle⟩⟩
  · have apart : second ≠ first := by rintro rfl; exact course.dag.irrefl _ before
    exact no (without_parts apart (.inl rfl) same ▸ yes)
  · have parts_same : course.parts (course.dag.before · second) = course.parts (course.program second) := by
      funext part
      refine propext ⟨fun ⟨skill, taken, is⟩ => ⟨skill, .inr taken, is⟩, ?_⟩
      rintro ⟨skill, rfl | taken, is⟩
      · exact ⟨first, before, same.trans is⟩
      · exact ⟨skill, taken, is⟩
    refine idle ⟨fun problem => ?_, fun problem most takes => ?_⟩
    · rw [parts_same]; exact solves problem
    · unfold Takes; rw [parts_same]; exact takes

/-- Without edges, each task has to be solved by what one skill contributes. -/
theorem Valid.alone (valid : course.Valid) (none_ : ∀ first second, ¬ course.dag.before first second) (tag : Tag) :
    course.Solves (· = course.anchor tag) tag := by
  have : course.program (course.anchor tag) = (· = course.anchor tag) := by funext other; simp [program, none_]
  exact this ▸ (valid tag).1

end One

/-! Comparing two DAGs for the same tasks, within one model. They may differ in everything else, including how things are written. -/

section Two

/-- No more to learn, in total and in the hardest skill, and no more attention on any problem, while its skills are being
learned and once everything is mastered. -/
structure NoWorse (one : Course model Skill) (other : Course model Skill') : Prop where
  total : one.total ≤ other.total
  hardest : one.hardest ≤ other.hardest
  learning : ∀ tag problem most, other.WhileLearning tag problem most → one.WhileLearning tag problem most
  mastered : ∀ tag problem most, other.WhenMastered tag problem most → one.WhenMastered tag problem most

/-- Better at something and no worse at anything. -/
def Better (one : Course model Skill) (other : Course model Skill') : Prop :=
  one.Valid ∧ other.Valid ∧ NoWorse one other ∧ ¬ NoWorse other one

/-- Each is better at something. Nothing weighs the two against each other. -/
def TradesOff (one : Course model Skill) (other : Course model Skill') : Prop :=
  one.Valid ∧ other.Valid ∧ ¬ NoWorse one other ∧ ¬ NoWorse other one

/-- Once everything is mastered, the lead over the other DAG grows past any bound: for each lead, all but finitely many problems
take at least that much less attention. -/
def Outpaces (one : Course model Skill) (other : Course model Skill') : Prop :=
  one.Valid ∧ other.Valid ∧ (∀ few : List (Sigma Problem), ∃ problem, problem ∉ few) ∧
  ∀ lead : Rat, ∃ few : List (Sigma Problem), ∀ tag problem, ⟨tag, problem⟩ ∉ few → ∀ most,
    other.WhenMastered tag problem most → one.WhenMastered tag problem (most - lead)

variable {one : Course model Skill} {other : Course model Skill'} {third : Course model Skill''}

theorem NoWorse.refl : NoWorse one one := ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans (first : NoWorse one other) (second : NoWorse other third) : NoWorse one third :=
  ⟨Nat.le_trans first.total second.total, Nat.le_trans first.hardest second.hardest,
    fun tag problem most => first.learning tag problem most ∘ second.learning tag problem most,
    fun tag problem most => first.mastered tag problem most ∘ second.mastered tag problem most⟩

theorem Better.trans (first : Better one other) (second : Better other third) : Better one third :=
  ⟨first.1, second.2.1, first.2.2.1.trans second.2.2.1, fun back => first.2.2.2 (second.2.2.1.trans back)⟩

/-- Two DAGs can't each be better than the other. -/
theorem Better.asymm (first : Better one other) : ¬ Better other one := fun second => first.2.2.2 second.2.2.1

/-- However much a unit of learning is worth beside a unit of attention, what is saved on any one of all but finitely many
problems repays any extra learning. -/
theorem Outpaces.repays (outpaces : Outpaces one other) (extra : Rat) :
    ∃ few : List (Sigma Problem), ∀ tag problem, ⟨tag, problem⟩ ∉ few → ∀ most,
      other.WhenMastered tag problem most → ∃ less, one.WhenMastered tag problem less ∧ extra + less < most := by
  obtain ⟨few, saves⟩ := outpaces.2.2.2 (extra + 1)
  exact ⟨few, fun tag problem large most does => ⟨_, saves tag problem large most does, by grind⟩⟩

end Two
end Course

#print axioms Course.copy_not_helps
#print axioms Course.copy_of_itself_not_helps
#print axioms Course.Better.asymm
end Mastery
