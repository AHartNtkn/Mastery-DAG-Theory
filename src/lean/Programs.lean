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

/-! When an edge helps. -/

/-- The program always gives right answers in this task. -/
def Solves (program : Skill → Prop) (tag : Tag) : Prop := ∀ problem, model.right course.writing (course.parts program) tag problem

open Classical in
/-- The same DAG, with one skill contributing only this. -/
noncomputable def giving (skill : Skill) (entries : List Entry) : Course model Skill :=
  { course with part := fun other => if other = skill then entries else course.part other }

open Classical in
/-- What the learner of a skill gets to use: the entries of it that come up with its program. -/
noncomputable def practised (skill : Skill) : List Entry :=
  (course.part skill).filter fun entry => decide (model.comesUp course.writing (course.parts (course.program skill)) entry)

/-- In this DAG, learning the skill goes at least as well for a task as in another one: the task is solved, and no problem takes
more attention. -/
def AsGood (one other : Course model Skill) (skill : Skill) (tag : Tag) : Prop :=
  one.Solves (one.program skill) tag ∧ ∀ problem most, other.Learning skill tag problem most → one.Learning skill tag problem most

/-- Something in the skill comes up while it is being learned in this DAG, and doesn't in another one. -/
def MeetsMore (one other : Course model Skill) (skill : Skill) : Prop := ∃ entry ∈ one.part skill,
  model.comesUp one.writing (one.parts (one.program skill)) entry ∧ ¬ model.comesUp other.writing (other.parts (other.program skill)) entry

/-- Both DAGs solve some task with the skill, and learning it takes less attention in this one than in another. What the skill
contributes has to matter for that task: if it contributed nothing, things wouldn't go as well. -/
def Eases (one other : Course model Skill) (skill : Skill) : Prop := ∃ tag,
  one.AsGood other skill tag ∧ other.Solves (other.program skill) tag ∧ ¬ other.AsGood one skill tag ∧ ¬ (one.giving skill []).AsGood one skill tag

/-- What the author of a DAG proves to justify an edge. Learning the second skill goes better if the first one contributes what
its learner has practised than if it contributes nothing. Nothing else about the DAG changes, so the edge gets credit only for
what the first skill teaches, and only for what is automatic by the time the second one is learned. -/
def Helps (first second : Skill) : Prop :=
  course.dag.before first second ∧
    let one := course.giving first (course.practised first)
    let other := course.giving first []
    one.MeetsMore other second ∨ one.Eases other second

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

/-- What is automatic doesn't get lost when more is learned. -/
theorem automatic_mono {fewer more : Skill → Prop} (grows : ∀ skill, fewer skill → more skill) (entry : Entry) :
    course.automatic fewer entry → course.automatic more entry := fun ⟨skill, learned, rest⟩ => ⟨skill, grows skill learned, rest⟩

theorem automatic_none : course.automatic (fun _ => False) = fun _ => False := by funext entry; simp [automatic]

theorem mem_giving {skill other : Skill} {entries : List Entry} {entry : Entry} :
    entry ∈ (course.giving skill entries).part other ↔ (other = skill ∧ entry ∈ entries) ∨ (other ≠ skill ∧ entry ∈ course.part other) := by
  by_cases same : other = skill <;> simp [giving, same]

open Classical in
/-- If everything in the skill comes up with its program, its learner has practised all of it. -/
theorem practised_all {skill : Skill} (all : ∀ entry ∈ course.part skill, model.comesUp course.writing (course.parts (course.program skill)) entry) :
    course.giving skill (course.practised skill) = course := by
  have same : course.practised skill = course.part skill := List.filter_eq_self.mpr fun entry member => decide_eq_true (all entry member)
  have parts_ : (fun other => if other = skill then course.part skill else course.part other) = course.part := by
    funext other; split
    · rename_i it; rw [it]
    · rfl
  unfold giving
  rw [same, parts_]

/-- A skill that contributes nothing might as well not be there. -/
theorem parts_none (skill : Skill) (skills : Skill → Prop) :
    (course.giving skill []).parts skills = course.parts (fun other => skills other ∧ other ≠ skill) := by
  funext entry
  refine propext ⟨fun ⟨other, taken, member⟩ => ?_, fun ⟨other, taken, member⟩ => ⟨other, taken.1, mem_giving.mpr (.inr ⟨taken.2, member⟩)⟩⟩
  rcases mem_giving.mp member with ⟨_, never⟩ | ⟨apart, member⟩
  · cases never
  · exact ⟨other, ⟨taken, apart⟩, member⟩

/-- One way to justify an edge: everything in the first skill is practised, and something in the second one comes up only with
the first. -/
theorem helps_of_meets {first second : Skill} (before : course.dag.before first second)
    (all : ∀ entry ∈ course.part first, model.comesUp course.writing (course.parts (course.program first)) entry)
    {entry : Entry} (member : entry ∈ course.part second) (yes : model.comesUp course.writing (course.parts (course.program second)) entry)
    (no : ¬ model.comesUp course.writing (course.parts fun other => course.program second other ∧ other ≠ first) entry) : course.Helps first second := by
  refine ⟨before, .inl ?_⟩
  rw [practised_all all]
  refine ⟨entry, member, yes, fun up => no ?_⟩
  exact parts_none first (course.program second) ▸ up

/-- Two versions of a DAG with the same programs before a skill and at it have the same learning there. -/
theorem learning_same {one other : Course model Skill} {skill : Skill} (dag : one.dag = other.dag) (writing : one.writing = other.writing)
    (same : ∀ earlier, one.program skill earlier → one.parts (one.program earlier) = other.parts (other.program earlier)) :
    one.Learning skill = other.Learning skill := by
  have known : one.automatic (one.dag.before · skill) = other.automatic (other.dag.before · skill) := by
    funext entry
    refine propext (exists_congr fun earlier => ?_)
    rw [← dag, ← writing]
    exact and_congr_right fun before => by rw [same earlier (.inr before)]
  funext tag problem most
  unfold Learning Takes
  rw [known, same skill (.inl rfl), writing]

/-- An edge from a skill doesn't help if the skills before it already contribute everything that it does. This includes an
exact copy of an earlier skill, and a skill that contributes nothing. -/
theorem nothing_new_not_helps {first second : Skill}
    (old : ∀ entry ∈ course.part first, ∃ skill, course.dag.before skill first ∧ entry ∈ course.part skill) : ¬ course.Helps first second := by
  have same : ∀ skill, (course.giving first (course.practised first)).parts (course.program skill) =
      (course.giving first []).parts (course.program skill) := by
    intro skill
    funext entry
    refine propext ⟨fun ⟨other, taken, member⟩ => ?_, fun ⟨other, taken, member⟩ => ?_⟩
    · rcases mem_giving.mp member with ⟨rfl, inside⟩ | ⟨apart, inside⟩
      · obtain ⟨earlier, before, here⟩ := old entry (List.mem_filter.mp inside).1
        refine ⟨earlier, ?_, mem_giving.mpr (.inr ⟨by rintro rfl; exact course.dag.irrefl _ before, here⟩)⟩
        rcases taken with rfl | taken
        · exact .inr before
        · exact .inr (course.dag.trans _ _ _ before taken)
      · exact ⟨other, taken, mem_giving.mpr (.inr ⟨apart, inside⟩)⟩
    · rcases mem_giving.mp member with ⟨_, never⟩ | inside
      · cases never
      · exact ⟨other, taken, mem_giving.mpr (.inr inside)⟩
  rintro ⟨_, ⟨entry, _, yes, no⟩ | ⟨tag, ⟨_, _⟩, solves, not, _⟩⟩
  · exact no (same second ▸ yes)
  · refine not ⟨solves, fun problem most takes => ?_⟩
    rw [← learning_same (one := course.giving first (course.practised first)) (other := course.giving first []) rfl rfl fun skill _ => same skill]
    exact takes

/-- An edge from a copy of the skill being learned doesn't help either, once the copy is practised. The copy already does
everything. -/
theorem copy_of_itself_not_helps {first second : Skill} (same : course.part first = course.part second)
    (all : ∀ entry ∈ course.part first, model.comesUp course.writing (course.parts (course.program first)) entry) : ¬ course.Helps first second := by
  rintro ⟨before, rest⟩
  have apart : second ≠ first := by rintro rfl; exact course.dag.irrefl _ before
  simp only [practised_all all] at rest
  rcases rest with ⟨entry, _, yes, no⟩ | ⟨tag, ⟨solves, _⟩, _, _, idle⟩
  · refine no ?_
    have : (course.giving first []).parts (course.program second) = course.parts (course.program second) := by
      rw [parts_none]
      funext entry
      refine propext ⟨fun ⟨skill, taken, member⟩ => ⟨skill, taken.1, member⟩, fun ⟨skill, taken, member⟩ => ?_⟩
      by_cases it : skill = first
      · subst it; exact ⟨second, ⟨.inl rfl, apart⟩, same ▸ member⟩
      · exact ⟨skill, ⟨taken, it⟩, member⟩
    exact this.symm ▸ yes
  · have parts_same : ∀ earlier, course.program second earlier →
        (course.giving second []).parts (course.program earlier) = course.parts (course.program earlier) := by
      intro earlier taken
      rw [parts_none]
      funext entry
      refine propext ⟨fun ⟨skill, taken, member⟩ => ⟨skill, taken.1, member⟩, fun ⟨skill, inside, member⟩ => ?_⟩
      by_cases it : skill = second
      · subst it
        have here : earlier = skill := by
          rcases taken with rfl | taken
          · rfl
          · rcases inside with rfl | inside
            · rfl
            · exact absurd (course.dag.trans _ _ _ inside taken) (course.dag.irrefl _)
        subst here
        exact ⟨first, ⟨.inr before, apart.symm⟩, same.symm ▸ member⟩
      · exact ⟨skill, ⟨inside, it⟩, member⟩
    refine idle ⟨fun problem => ?_, fun problem most takes => ?_⟩
    · have := parts_same second (.inl rfl)
      exact (show model.right course.writing ((course.giving second []).parts (course.program second)) tag problem from this.symm ▸ solves problem)
    · rw [learning_same (one := course.giving second []) (other := course) rfl rfl parts_same]; exact takes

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

#print axioms Course.nothing_new_not_helps
#print axioms Course.copy_of_itself_not_helps
#print axioms Course.Better.asymm
end Mastery
