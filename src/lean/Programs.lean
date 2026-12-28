import Judging

/-! What a mastery DAG says, and when one is better than another, whatever the model of what a learner does.

Each skill contributes some entries to a program. An entry is whatever can be learned by itself in the model at hand. Learning a
skill changes the program that the learner runs: it consists of what the skill contributes and what everything before it in the
DAG contributes. A model says what an entry is, how much there is to learn in it, when it comes up, and how much attention a
problem takes with a program. The attention depends on what is automatic. An entry becomes automatic by being used: it has to
come up on some problem, with a program that the learner has learned. When a task is done, everything in the DAG is automatic.

Nothing here says how a program works. -/

set_option autoImplicit false

namespace Mastery

open SkillModel

universe u

/-- What a model supplies. A program is a set of entries, so their order doesn't matter, and nothing counts twice. Two DAGs
are compared within one model, so that both count in the same way. They may still write the same problems differently. -/
structure Model {Tag : Type} (Problem : Tag → Type) (Entry : Type) where
  /-- The ways of writing the problems and their answers. -/
  Writing : Type u
  /-- How much there is to learn in an entry. -/
  content : Entry → Nat
  /-- With this program, the entry comes up on some problem of the tasks. -/
  comesUp : Writing → (Entry → Prop) → Entry → Prop
  /-- With this program, whatever comes out for the problem is a right answer. -/
  right : Writing → (Entry → Prop) → ∀ tag, Problem tag → Prop
  /-- When these entries are automatic, working on the problem with this program takes at most this much attention. -/
  attention : Writing → (Entry → Prop) → (Entry → Prop) → ∀ tag, Problem tag → Rat → Prop
  /-- Being automatic never makes anything take more attention. -/
  easier : ∀ {writing fewer more program tag problem most}, (∀ entry, fewer entry → more entry) →
    attention writing fewer program tag problem most → attention writing more program tag problem most

variable {Tag Entry : Type} {Problem : Tag → Type}

/-- A mastery DAG for some tasks, with what each skill contributes and how the problems are written. -/
structure Course (model : Model.{u} Problem Entry) (Skill : Type) extends SkillDAG (List Entry) Skill where
  /-- The skill that each task is about. -/
  anchor : Tag → Skill
  taught : ∀ tag, anchor tag ∈ dag.vertices
  writing : model.Writing

namespace Course

variable {model : Model.{u} Problem Entry} {Skill Skill' Skill'' : Type}

section One

variable (course : Course model Skill)

/-- The skills that make up the program of a learner who has just learned this one: the skill, and everything before it. -/
def program (skill : Skill) : Skill → Prop := fun other => other = skill ∨ course.dag.before other skill

/-- Everything in the DAG. Tasks are done with all of it mastered, so skills can get in each other's way. -/
def all : Skill → Prop := (· ∈ course.dag.vertices)

/-- What these skills contribute. -/
def parts (skills : Skill → Prop) : Entry → Prop := fun entry => ∃ skill, skills skill ∧ entry ∈ course.part skill

/-- What is automatic for a learner who has learned these skills: whatever has come up with the program of one of them.
What comes up depends on the tasks, so attention while learning isn't a `Local` judgment. -/
def automatic (learned : Skill → Prop) : Entry → Prop := fun entry =>
  ∃ skill, learned skill ∧ course.parts (course.program skill) entry ∧ model.comesUp course.writing (course.parts (course.program skill)) entry

/-- The attention that a problem takes with this program, for a learner who has learned these skills before. -/
def Takes (learned program : Skill → Prop) (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  model.attention course.writing (course.automatic learned) (course.parts program) tag problem most

/-- The attention that a problem takes at most while this skill is being learned, after everything before it. -/
def Learning (skill : Skill) (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  course.Takes (course.dag.before · skill) (course.program skill) tag problem most

/-- The program always gives right answers in this task. -/
def Solves (program : Skill → Prop) (tag : Tag) : Prop := ∀ problem, model.right course.writing (course.parts program) tag problem

/-! The whole DAG. -/

/-- The problem takes at most this much attention once everything is mastered. -/
def WhenMastered (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  model.attention course.writing (course.parts course.all) (course.parts course.all) tag problem most

/-- Every task is solved by the program of its own skill, and still solved with everything mastered. The work always ends. -/
def Valid : Prop := ∀ tag, course.Solves (course.program (course.anchor tag)) tag ∧ course.Solves course.all tag ∧
  ∀ problem, (∃ most, course.Learning (course.anchor tag) tag problem most) ∧ ∃ most, course.WhenMastered tag problem most

/-- How much there is to learn, in all the skills together. -/
def total : Nat := (course.dag.vertices.map fun skill => ((course.part skill).map model.content).sum).sum

/-- How much there is to learn in the skill that has the most. -/
def hardest : Nat := course.dag.vertices.foldr (fun skill most => max ((course.part skill).map model.content).sum most) 0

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

/-- While a skill is being learned, later and unrelated skills make no difference. The tasks do, through what comes up. -/
theorem Learning.alike {one other : Course model Skill} (writing : one.writing = other.writing) {skill : Skill}
    (alike : SkillDAG.AlikeUpTo skill one.toSkillDAG other.toSkillDAG) {tag : Tag} {problem : Problem tag} {most : Rat} :
    one.Learning skill tag problem most ↔ other.Learning skill tag problem most := by
  have programs : ∀ second, one.program skill second → one.program second = other.program second := fun second upTo =>
    funext fun first => propext (or_congr Iff.rfl (alike.before first second upTo))
  have parts : ∀ second, one.program skill second → one.parts (one.program second) = other.parts (other.program second) := by
    intro second upTo
    funext entry
    refine propext (exists_congr fun first => ?_)
    rw [← programs second upTo]
    refine and_congr_right fun inside => ?_
    rw [alike.part first (by
      rcases inside with rfl | before
      · exact upTo
      · exact upTo.elim (fun it => .inr (it ▸ before)) fun after => .inr (one.dag.trans _ _ _ before after))]
  have known : one.automatic (one.dag.before · skill) = other.automatic (other.dag.before · skill) := by
    funext entry
    refine propext (exists_congr fun earlier => ?_)
    refine (and_congr_right fun (before : one.dag.before earlier skill) => ?_).trans (and_congr_left' (alike.before earlier skill (.inl rfl)))
    rw [parts earlier (.inr before), writing]
  unfold Learning Takes
  rw [known, parts skill (.inl rfl), writing]

/-- Without edges, each task has to be solved by what one skill contributes. -/
theorem Valid.alone (valid : course.Valid) (none_ : ∀ first second, ¬ course.dag.before first second) (tag : Tag) :
    course.Solves (· = course.anchor tag) tag := by
  have : course.program (course.anchor tag) = (· = course.anchor tag) := by funext other; simp [program, none_]
  exact this ▸ (valid tag).1

end One

/-! Comparing two DAGs for the same tasks, within one model. They may differ in everything else, including how things are written.

The two axes for judging a DAG are the total effort of learning its skills and the effort of the hardest one. What is compared here
is something else: content, and the attention that the tasks' problems take. So none of it settles which DAG is better. -/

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

#print axioms Course.Learning.alike
#print axioms Course.Valid.alone
#print axioms Course.Better.asymm
end Mastery
