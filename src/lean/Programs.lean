import SkillModel

/-! What a mastery DAG says, whatever the model of computation.

Each skill contributes something to a program. Learning a skill changes the program that the learner runs: it consists of what
the skill contributes and what everything before it in the DAG contributes. A model of computation says what a contribution is,
and what effort a program takes on each problem. Nothing here says how a program works. -/

set_option autoImplicit false

namespace Mastery

open SkillModel

/-- What a model of computation supplies. A program is a set of contributions, so their order doesn't matter, and nothing counts
twice. -/
structure Model {Tag : Type} (Problem : Tag → Type) (Part Effort : Type) where
  /-- With this program, the problem always gets a right answer, for at most this effort. -/
  does : (Part → Prop) → ∀ tag, Problem tag → Effort → Prop

/-- A mastery DAG for some tasks, with what each skill contributes. -/
structure Course (Tag Part Skill : Type) where
  dag : MasteryDAG Skill
  part : Skill → Part
  /-- The skill that each task is about. -/
  anchor : Tag → Skill
  taught : ∀ tag, anchor tag ∈ dag.vertices

namespace Course

variable {Tag Part Skill Effort : Type} {Problem : Tag → Type}
variable (model : Model Problem Part Effort) (course : Course Tag Part Skill)

/-- The skills that make up the program of a learner who has just learned this one: the skill, and everything before it. -/
def program (skill : Skill) : Skill → Prop := fun other => other = skill ∨ course.dag.before other skill

/-- What these skills contribute. -/
def parts (skills : Skill → Prop) : Part → Prop := fun part => ∃ skill, skills skill ∧ course.part skill = part

def Does (skills : Skill → Prop) (tag : Tag) (problem : Problem tag) (effort : Effort) : Prop :=
  model.does (course.parts skills) tag problem effort

def Solves (skills : Skill → Prop) (tag : Tag) : Prop := ∀ problem, ∃ effort, course.Does model skills tag problem effort

/-- Everything in the DAG. Tasks are done with all of it mastered, so skills can get in each other's way. -/
def all : Skill → Prop := (· ∈ course.dag.vertices)

/-- Every task is solved by the program of its own skill, and still solved with everything mastered. -/
def Valid : Prop := ∀ tag, course.Solves model (course.program (course.anchor tag)) tag ∧ course.Solves model course.all tag

/-- What a learner of this skill can work with: its program, or what is left of it when some skills are ignored. -/
def Way (skill : Skill) (skills : Skill → Prop) : Prop := ∀ other, skills other → course.program skill other

/-- No more effort on any problem, and less on some problem. -/
def Beats (one other : Skill → Prop) (tag : Tag) : Prop :=
  (∀ problem effort, course.Does model other tag problem effort → course.Does model one tag problem effort) ∧
    ∃ problem effort, course.Does model one tag problem effort ∧ ¬ course.Does model other tag problem effort

/-- A skill earns its place in the program of `last` for some task: the task can be solved, and every way of solving it without
that skill is beaten by another way. If there is no way without it, the skill is needed. -/
def Earns (last skill : Skill) (tag : Tag) : Prop :=
  (∃ way, course.Way last way ∧ course.Solves model way tag) ∧
    ∀ way, course.Way last way → ¬ way skill → course.Solves model way tag → ∃ better, course.Way last better ∧ course.Beats model better way tag

/-- What the author of a DAG proves to justify an edge. For some task, both skills earn their place in the second one's program. -/
def Helps (first second : Skill) : Prop :=
  course.dag.before first second ∧ ∃ tag, course.Earns model second first tag ∧ course.Earns model second second tag

variable {model course}

/-- Without edges, each task has to be solved by what one skill contributes. -/
theorem Valid.alone (valid : course.Valid model) (none_ : ∀ first second, ¬ course.dag.before first second) (tag : Tag) :
    course.Solves model (· = course.anchor tag) tag := by
  have : course.program (course.anchor tag) = (· = course.anchor tag) := by funext other; simp [program, none_]
  exact this ▸ (valid tag).1

theorem Beats.irrefl {way : Skill → Prop} {tag : Tag} : ¬ course.Beats model way way tag := fun beats => by
  obtain ⟨_, _, does, no⟩ := beats.2; exact no does

theorem Beats.trans {one two three : Skill → Prop} {tag : Tag} (first : course.Beats model one two tag)
    (second : course.Beats model two three tag) : course.Beats model one three tag := by
  obtain ⟨problem, effort, does, no⟩ := second.2
  exact ⟨fun problem effort => first.1 problem effort ∘ second.1 problem effort, problem, effort, first.1 _ _ does, no⟩

theorem Beats.solves {one other : Skill → Prop} {tag : Tag} (beats : course.Beats model one other tag)
    (solves : course.Solves model other tag) : course.Solves model one tag := fun problem => by
  obtain ⟨effort, does⟩ := solves problem; exact ⟨effort, beats.1 _ _ does⟩

/-- Among finitely many ways, some way isn't beaten by any other. -/
theorem unbeaten (tag : Tag) (ways : List (Skill → Prop)) (some_ : ways ≠ []) :
    ∃ way ∈ ways, ∀ other ∈ ways, ¬ course.Beats model other way tag := by
  classical
  induction ways with
  | nil => exact absurd rfl some_
  | cons first rest ih =>
    by_cases empty : rest = []
    · subst empty; exact ⟨first, by simp, by simpa using Beats.irrefl⟩
    · obtain ⟨way, member, best⟩ := ih empty
      by_cases beaten : course.Beats model first way tag
      · refine ⟨first, by simp, fun other belongs beats => ?_⟩
        rcases List.mem_cons.mp belongs with rfl | belongs
        · exact Beats.irrefl beats
        · exact best other belongs (beats.trans beaten)
      · refine ⟨way, List.mem_cons_of_mem _ member, fun other belongs => ?_⟩
        rcases List.mem_cons.mp belongs with rfl | belongs
        · exact beaten
        · exact best other belongs

/-- All the ways of choosing among these skills. -/
def choices : List Skill → List (Skill → Prop)
  | [] => [fun _ => False]
  | skill :: rest => choices rest ++ (choices rest).map fun way other => other = skill ∨ way other

theorem mem_choices : ∀ {skills : List Skill} {way : Skill → Prop}, (∀ skill, way skill → skill ∈ skills) → way ∈ choices skills
  | [], way, within => by
    have : way = fun _ => False := by funext skill; simpa using within skill
    simp [choices, this]
  | skill :: rest, way, within => by
    simp only [choices, List.mem_append, List.mem_map]
    by_cases taken : way skill
    · by_cases again : skill ∈ rest
      · exact .inl (mem_choices fun other has => by rcases List.mem_cons.mp (within other has) with rfl | inside <;> assumption)
      · refine .inr ⟨fun other => way other ∧ other ≠ skill, mem_choices fun other has => ?_, ?_⟩
        · exact (List.mem_cons.mp (within other has.1)).resolve_left has.2
        · funext other; by_cases same : other = skill <;> simp [same, taken]
    · exact .inl (mem_choices fun other has => (List.mem_cons.mp (within other has)).resolve_left fun same => taken (same ▸ has))

theorem Way.taught {skill : Skill} {way : Skill → Prop} (within : course.Way skill way) (member : skill ∈ course.dag.vertices) :
    ∀ other, way other → other ∈ course.dag.vertices := fun other has => by
  rcases within other has with rfl | before
  · exact member
  · exact (course.dag.ends _ _ before).1

/-- If whatever can be done with a skill can be done as well without it, the skill doesn't earn its place. -/
theorem not_earns {last skill : Skill} {tag : Tag} (member : last ∈ course.dag.vertices)
    (without : ∀ way, course.Way last way → ∃ other, course.Way last other ∧ ¬ other skill ∧
      ∀ problem effort, course.Does model way tag problem effort → course.Does model other tag problem effort) :
    ¬ course.Earns model last skill tag := by
  classical
  rintro ⟨⟨way, within, solves⟩, beaten⟩
  let good : (Skill → Prop) → Prop := fun way => course.Way last way ∧ ¬ way skill ∧ course.Solves model way tag
  have listed : ∀ way, good way → way ∈ (choices course.dag.vertices).filter fun way => good way := fun way holds =>
    List.mem_filter.mpr ⟨mem_choices (holds.1.taught member), by simpa using holds⟩
  have replace : ∀ way, course.Way last way → course.Solves model way tag → ∃ other, good other ∧
      ∀ problem effort, course.Does model way tag problem effort → course.Does model other tag problem effort := by
    intro way within solves
    obtain ⟨other, inside, no, as⟩ := without way within
    exact ⟨other, ⟨inside, no, fun problem => (solves problem).imp fun effort => as problem effort⟩, as⟩
  obtain ⟨other, holds, _⟩ := replace way within solves
  obtain ⟨best, belongs, unbeaten⟩ := unbeaten (model := model) (course := course) tag _ (List.ne_nil_of_mem (listed other holds))
  have fine : good best := by simpa using (List.mem_filter.mp belongs).2
  obtain ⟨better, inside, beats⟩ := beaten best fine.1 fine.2.1 fine.2.2
  obtain ⟨last_, holds, as⟩ := replace better inside (beats.solves fine.2.2)
  refine unbeaten last_ (listed last_ holds) ⟨fun problem effort => as problem effort ∘ beats.1 problem effort, ?_⟩
  obtain ⟨problem, effort, does, no⟩ := beats.2
  exact ⟨problem, effort, as _ _ does, no⟩

/-- An edge from a copy of another skill in the program doesn't help. -/
theorem copy_not_helps {first copied second : Skill} (different : copied ≠ first) (within : course.program second copied)
    (same : course.part first = course.part copied) : ¬ course.Helps model first second := by
  classical
  rintro ⟨before, tag, earns, _⟩
  refine not_earns (course.dag.ends _ _ before).2 (fun way inside => ?_) earns
  by_cases has : way first
  · refine ⟨fun other => other ≠ first ∧ (way other ∨ other = copied), ?_, by simp, ?_⟩
    · rintro other ⟨_, taken | rfl⟩
      · exact inside other taken
      · exact within
    · have : course.parts way = course.parts fun other => other ≠ first ∧ (way other ∨ other = copied) := by
        funext part
        apply propext
        constructor
        · rintro ⟨other, taken, rfl⟩
          by_cases it : other = first
          · subst it; exact ⟨copied, ⟨different, .inr rfl⟩, same.symm⟩
          · exact ⟨other, ⟨it, .inl taken⟩, rfl⟩
        · rintro ⟨other, ⟨_, taken | rfl⟩, rfl⟩
          · exact ⟨other, taken, rfl⟩
          · exact ⟨first, has, same⟩
      simp [Does, this]
  · exact ⟨way, inside, has, fun _ _ => id⟩

/-- An edge from a skill that never makes a difference doesn't help. -/
theorem idle_not_helps {first second : Skill}
    (idle : ∀ way, course.Way second way → ∀ tag problem effort, course.Does model way tag problem effort →
      course.Does model (fun other => way other ∧ other ≠ first) tag problem effort) : ¬ course.Helps model first second := by
  rintro ⟨before, tag, earns, _⟩
  exact not_earns (course.dag.ends _ _ before).2
    (fun way inside => ⟨_, fun other taken => inside other taken.1, by simp, idle way inside tag⟩) earns

/-- An edge helps if the second skill's program solves a task, and no longer does when either of the two skills is ignored. -/
theorem helps_of_needed {first second : Skill} {tag : Tag} (before : course.dag.before first second)
    (solves : course.Solves model (course.program second) tag)
    (needed : ∀ way, course.Way second way → course.Solves model way tag → way first ∧ way second) : course.Helps model first second :=
  have whole : ∃ way, course.Way second way ∧ course.Solves model way tag := ⟨_, fun _ => id, solves⟩
  ⟨before, tag, ⟨whole, fun way within no solves => absurd (needed way within solves).1 no⟩,
    whole, fun way within no solves => absurd (needed way within solves).2 no⟩

end Course

#print axioms Course.copy_not_helps
#print axioms Course.idle_not_helps
#print axioms Course.helps_of_needed
end Mastery
