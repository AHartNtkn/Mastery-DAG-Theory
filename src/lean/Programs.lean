import Judging

/-! What a mastery DAG says, and what it takes to cover some tasks, whatever the model of what a learner does.

Each skill contributes some entries to a program. An entry is whatever can be learned by itself in the model at hand. Learning a
skill changes the program that the learner runs: it consists of what the skill contributes and what everything before it in the
DAG contributes. A model says what an entry is, and when a program solves a problem.

Tasks are here for one purpose, which is to say whether a DAG covers what it has to. They play no part in judging a skill or an
edge.

Nothing here says how a program works. -/

set_option autoImplicit false

namespace Mastery

open SkillModel

universe u

/-- What a model supplies. A program is a set of entries, so their order doesn't matter, and nothing counts twice. -/
structure Model {Tag : Type} (Problem : Tag → Type) (Entry : Type) where
  /-- The ways of writing the problems and their answers. -/
  Writing : Type u
  /-- With this program, the work on the problem ends with a right answer, whatever the learner chooses along the way. -/
  solves : Writing → (Entry → Prop) → ∀ tag, Problem tag → Prop

variable {Tag Entry : Type} {Problem : Tag → Type}

/-- A mastery DAG for some tasks, with what each skill contributes and how the problems are written. -/
structure Course (model : Model.{u} Problem Entry) (Skill : Type) extends SkillDAG (List Entry) Skill where
  /-- The skill that each task is about. It is only used to say whether the DAG covers the task. -/
  anchor : Tag → Skill
  taught : ∀ tag, anchor tag ∈ dag.vertices
  writing : model.Writing

namespace Course

variable {model : Model.{u} Problem Entry} {Skill : Type} (course : Course model Skill)

/-- The skills that make up the program of a learner who has just learned this one: the skill, and everything before it. -/
def program (skill : Skill) : Skill → Prop := fun other => other = skill ∨ course.dag.before other skill

/-- Everything in the DAG. Tasks are done with all of it mastered, so skills can get in each other's way. -/
def all : Skill → Prop := (· ∈ course.dag.vertices)

/-- What these skills contribute. -/
def parts (skills : Skill → Prop) : Entry → Prop := fun entry => ∃ skill, skills skill ∧ entry ∈ course.part skill

/-- With these skills mastered, every problem of this task is solved. -/
def Solves (skills : Skill → Prop) (tag : Tag) : Prop := ∀ problem, model.solves course.writing (course.parts skills) tag problem

/-- The DAG covers the tasks. Every task is solved by the program of its own skill, and still solved with everything mastered. -/
def Valid : Prop := ∀ tag, course.Solves (course.program (course.anchor tag)) tag ∧ course.Solves course.all tag

/-- The skills can be mastered one after another in a chain of this many prerequisites. -/
inductive Chain : Skill → Nat → Prop where
  | single {skill} (known : skill ∈ course.dag.vertices) : Chain skill 1
  | step {first second length} (chain : Chain first length) (before : course.dag.before first second) : Chain second (length + 1)

/-- The number of skills on a longest chain. This and the number of skills show how finely a DAG is cut up. They are a matter of
taste. -/
def HasDepth (depth : Nat) : Prop :=
  (depth = 0 ∨ ∃ skill, course.Chain skill depth) ∧ ∀ skill length, course.Chain skill length → length ≤ depth

variable {course}

/-- Without edges, each task has to be solved by what one skill contributes. -/
theorem Valid.alone (valid : course.Valid) (none_ : ∀ first second, ¬ course.dag.before first second) (tag : Tag) :
    course.Solves (· = course.anchor tag) tag := by
  have : course.program (course.anchor tag) = (· = course.anchor tag) := by funext other; simp [program, none_]
  exact this ▸ (valid tag).1

end Course

#print axioms Course.Valid.alone
end Mastery
