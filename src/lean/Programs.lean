import SkillModel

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
structure Course (model : Model.{u} Problem Entry) (Skill : Type) where
  dag : MasteryDAG Skill
  part : Skill → List Entry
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

/-- What is automatic for a learner who has learned these skills: whatever has come up with the program of one of them. -/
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

/-! When an edge helps. -/

/-- The same DAG without this edge: the first skill is no longer before the second one, and everything else that was before
something still is. -/
def without {first second : Skill} (edge : Cover course.dag first second) : Course model Skill :=
  { course with dag := { course.dag with
      before := fun one other => course.dag.before one other ∧ ¬ (one = first ∧ other = second)
      ends := fun one other before => course.dag.ends one other before.1
      irrefl := fun skill before => course.dag.irrefl skill before.1
      trans := fun one middle other before after => ⟨course.dag.trans one middle other before.1 after.1, by
        rintro ⟨rfl, rfl⟩; exact edge.2 ⟨middle, before.1, after.1⟩⟩ } }

/-- The edge helps with this problem: with the edge, the skill that the task is about solves the task. Without it, the problem
doesn't always get a right answer, or it takes more attention to learn that skill. -/
def HelpsWith {first second : Skill} (edge : Cover course.dag first second) (tag : Tag) (problem : Problem tag) : Prop :=
  let other := course.without edge
  course.Solves (course.program (course.anchor tag)) tag ∧
    (model.right other.writing (other.parts (other.program (course.anchor tag))) tag problem →
      ∃ most, course.Learning (course.anchor tag) tag problem most ∧ ¬ other.Learning (course.anchor tag) tag problem most)

/-- What the author of a DAG proves to justify an edge: it helps with some problem, and no task is left unsolved because of it.
This only says that the edge is better than no edge, for the problems that the author names. -/
def Helps {first second : Skill} (edge : Cover course.dag first second) : Prop :=
  (∀ tag, (course.without edge).Solves ((course.without edge).program (course.anchor tag)) tag → course.Solves (course.program (course.anchor tag)) tag) ∧
    ∃ tag problem, course.HelpsWith edge tag problem

/-- Every edge helps. If a skill lies between two others, there is no edge between those two. -/
def Justified : Prop := ∀ first second, (edge : Cover course.dag first second) → course.Helps edge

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
theorem automatic_mono {fewer more : Skill → Prop} (grows : ∀ skill, fewer skill → more skill) (entry : Entry) :
    course.automatic fewer entry → course.automatic more entry := fun ⟨skill, learned, rest⟩ => ⟨skill, grows skill learned, rest⟩

theorem automatic_none : course.automatic (fun _ => False) = fun _ => False := by funext entry; simp [automatic]

/-- An edge doesn't help if, without it, the skills that the tasks are about have the same programs, and as much is automatic
when they are learned. -/
theorem no_change_not_helps {first second : Skill} {edge : Cover course.dag first second}
    (parts : ∀ tag, (course.without edge).parts ((course.without edge).program (course.anchor tag)) = course.parts (course.program (course.anchor tag)))
    (known : ∀ tag entry, course.automatic (course.dag.before · (course.anchor tag)) entry →
      (course.without edge).automatic ((course.without edge).dag.before · (course.anchor tag)) entry) : ¬ course.Helps edge := by
  rintro ⟨_, tag, problem, solves, less⟩
  obtain ⟨most, takes, not⟩ := less (by rw [parts tag]; exact solves problem)
  refine not ?_
  unfold Learning Takes at takes ⊢
  rw [parts tag]
  exact model.easier (known tag) takes

/-- An edge doesn't help if no task is about the second skill, or about a skill after it. -/
theorem aside_not_helps {first second : Skill} {edge : Cover course.dag first second}
    (aside : ∀ tag, ¬ course.program (course.anchor tag) second) : ¬ course.Helps edge := by
  have same : ∀ tag skill, course.program (course.anchor tag) skill → (course.without edge).program skill = course.program skill := by
    intro tag skill inside
    funext other
    refine propext (or_congr_right ⟨(·.1), fun before => ⟨before, ?_⟩⟩)
    rintro ⟨_, rfl⟩; exact aside tag inside
  refine no_change_not_helps (fun tag => ?_) fun tag entry => ?_
  · rw [same tag _ (.inl rfl)]; rfl
  · rintro ⟨skill, before, rest⟩
    refine ⟨skill, ⟨before, fun it => aside tag (.inl it.2.symm)⟩, ?_⟩
    rw [same tag skill (.inr before)]; exact rest

/-- An edge from a copy of an earlier skill doesn't help, if nothing comes before the copy except that skill and what comes
before it. -/
theorem copy_not_helps {first copied second : Skill} {edge : Cover course.dag first second} (same : course.part first = course.part copied)
    (before : course.dag.before copied first) (next : ∀ skill, course.dag.before skill first → skill = copied ∨ course.dag.before skill copied) :
    ¬ course.Helps edge := by
  have apart : copied ≠ first := by rintro rfl; exact course.dag.irrefl _ before
  have parts : ∀ skill, (course.without edge).parts ((course.without edge).program skill) = course.parts (course.program skill) := by
    intro skill
    funext entry
    refine propext ⟨fun ⟨other, taken, member⟩ => ⟨other, taken.imp_right (·.1), member⟩, fun ⟨other, taken, member⟩ => ?_⟩
    rcases taken with rfl | taken
    · exact ⟨other, .inl rfl, member⟩
    · by_cases it : other = first ∧ skill = second
      · obtain ⟨rfl, rfl⟩ := it
        exact ⟨copied, .inr ⟨course.dag.trans _ _ _ before taken, fun it => apart it.1⟩, same ▸ member⟩
      · exact ⟨other, .inr ⟨taken, it⟩, member⟩
  have programs : course.parts (course.program first) = course.parts (course.program copied) := by
    funext entry
    refine propext ⟨fun ⟨other, taken, member⟩ => ?_, fun ⟨other, taken, member⟩ => ?_⟩
    · rcases taken with rfl | taken
      · exact ⟨copied, .inl rfl, same ▸ member⟩
      · exact ⟨other, next other taken, member⟩
    · rcases taken with rfl | taken
      · exact ⟨other, .inr before, member⟩
      · exact ⟨other, .inr (course.dag.trans _ _ _ taken before), member⟩
  refine no_change_not_helps (fun tag => parts _) fun tag entry => ?_
  rintro ⟨skill, earlier, rest⟩
  by_cases it : skill = first ∧ course.anchor tag = second
  · obtain ⟨rfl, here⟩ := it
    refine ⟨copied, ⟨course.dag.trans _ _ _ before earlier, fun it => apart it.1⟩, ?_⟩
    rw [parts, ← programs]; exact rest
  · refine ⟨skill, ⟨earlier, it⟩, ?_⟩
    rw [parts]; exact rest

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

#print axioms Course.aside_not_helps
#print axioms Course.copy_not_helps
#print axioms Course.Valid.alone
#print axioms Course.Better.asymm
end Mastery
