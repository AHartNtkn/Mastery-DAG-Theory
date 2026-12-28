import SkillModel

/-! What a mastery DAG says, and when one is better than another, whatever the model of computation.

Each skill contributes something to a program. Learning a skill changes the program that the learner runs: it consists of what
the skill contributes and what everything before it in the DAG contributes. A model of computation says what a contribution
is, how much there is to learn in it, and how much attention a problem takes with a program. The attention depends on what is
automatic. While a skill is being learned, only what comes before it is. When a task is done, everything is.

Nothing here says how a program works. -/

set_option autoImplicit false

namespace Mastery

open SkillModel

/-- What a model of computation supplies. A program is a set of contributions, so their order doesn't matter, and nothing counts
twice. -/
structure Model {Tag : Type} (Problem : Tag → Type) (Part : Type) where
  /-- How much there is to learn in what a skill contributes. -/
  content : Part → Nat
  /-- With this program, whatever comes out for the problem is a right answer. -/
  right : (Part → Prop) → ∀ tag, Problem tag → Prop
  /-- When these contributions are automatic, working on the problem with this program takes at most this much attention. -/
  attention : (Part → Prop) → (Part → Prop) → ∀ tag, Problem tag → Rat → Prop
  /-- Being automatic never makes anything take more attention. -/
  easier : ∀ {fewer more program tag problem most}, (∀ part, fewer part → more part) →
    attention fewer program tag problem most → attention more program tag problem most

/-- A mastery DAG for some tasks, with what each skill contributes. -/
structure Course (Tag Part Skill : Type) where
  dag : MasteryDAG Skill
  part : Skill → Part
  /-- The skill that each task is about. -/
  anchor : Tag → Skill
  taught : ∀ tag, anchor tag ∈ dag.vertices

namespace Course

section One

variable {Tag Part Skill : Type} {Problem : Tag → Type}
variable (model : Model Problem Part) (course : Course Tag Part Skill)

/-- The skills that make up the program of a learner who has just learned this one: the skill, and everything before it. -/
def program (skill : Skill) : Skill → Prop := fun other => other = skill ∨ course.dag.before other skill

/-- Everything in the DAG. Tasks are done with all of it mastered, so skills can get in each other's way. -/
def all : Skill → Prop := (· ∈ course.dag.vertices)

/-- What these skills contribute. -/
def parts (skills : Skill → Prop) : Part → Prop := fun part => ∃ skill, skills skill ∧ course.part skill = part

/-- With these skills the problem always gets a right answer, for at most this much attention, when these ones are automatic. -/
def Does (automatic skills : Skill → Prop) (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  model.right (course.parts skills) tag problem ∧ model.attention (course.parts automatic) (course.parts skills) tag problem most

/-! While a skill is being learned. -/

/-- What a learner of this skill can work with: its program, or what is left of it when some skills are ignored. -/
def Way (skill : Skill) (skills : Skill → Prop) : Prop := ∀ other, skills other → course.program skill other

/-- What a learner of `last` can do this way. The other skills are automatic, and `last` isn't yet. -/
def Learning (last : Skill) (way : Skill → Prop) : ∀ tag, Problem tag → Rat → Prop :=
  course.Does model (fun other => way other ∧ other ≠ last) way

def Solves (last : Skill) (way : Skill → Prop) (tag : Tag) : Prop := ∀ problem, ∃ most, course.Learning model last way tag problem most

/-- No more attention on any problem, and less on some problem. -/
def Beats (last : Skill) (one other : Skill → Prop) (tag : Tag) : Prop :=
  (∀ problem most, course.Learning model last other tag problem most → course.Learning model last one tag problem most) ∧
    ∃ problem most, course.Learning model last one tag problem most ∧ ¬ course.Learning model last other tag problem most

/-- A skill earns its place in the program of `last` for some task: the task can be solved, and every way of solving it without
that skill is beaten by another way. If there is no way without it, the skill is needed. -/
def Earns (last skill : Skill) (tag : Tag) : Prop :=
  (∃ way, course.Way last way ∧ course.Solves model last way tag) ∧
    ∀ way, course.Way last way → ¬ way skill → course.Solves model last way tag →
      ∃ better, course.Way last better ∧ course.Beats model last better way tag

/-- What the author of a DAG proves to justify an edge. For some task, both skills earn their place in the second one's program. -/
def Helps (first second : Skill) : Prop :=
  course.dag.before first second ∧ ∃ tag, course.Earns model second first tag ∧ course.Earns model second second tag

/-- Every edge helps. An edge that follows from others isn't drawn, so it needs no reason of its own. -/
def Justified : Prop := ∀ first second, Cover course.dag first second → course.Helps model first second

/-! The whole DAG. -/

/-- Every task is solved by the program of its own skill, and still solved with everything mastered. -/
def Valid : Prop := ∀ tag problem,
  (∃ most, course.Learning model (course.anchor tag) (course.program (course.anchor tag)) tag problem most) ∧
    ∃ most, course.Does model course.all course.all tag problem most

/-- How much there is to learn, in all the skills together. -/
def total : Nat := (course.dag.vertices.map fun skill => model.content (course.part skill)).sum

/-- How much there is to learn in the skill that has the most. -/
def hardest : Nat := course.dag.vertices.foldr (fun skill most => max (model.content (course.part skill)) most) 0

/-- At every skill on the way to the one that the task is about, the problem takes at most this much attention with that
skill's program, while only what comes before the skill is automatic. -/
def WhileLearning (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  ∀ skill, course.program (course.anchor tag) skill →
    model.attention (course.parts (course.dag.before · skill)) (course.parts (course.program skill)) tag problem most

/-- The problem takes at most this much attention once everything is mastered. -/
def WhenMastered (tag : Tag) (problem : Problem tag) (most : Rat) : Prop :=
  model.attention (course.parts course.all) (course.parts course.all) tag problem most

/-- The skills can be mastered one after another in a chain of this many prerequisites. -/
inductive Chain : Skill → Nat → Prop where
  | single {skill} (known : skill ∈ course.dag.vertices) : Chain skill 1
  | step {first second length} (chain : Chain first length) (before : course.dag.before first second) : Chain second (length + 1)

/-- The number of skills on a longest chain. This and the number of skills show how finely a DAG is cut up. They decide
nothing. -/
def HasDepth (depth : Nat) : Prop :=
  (depth = 0 ∨ ∃ skill, course.Chain skill depth) ∧ ∀ skill length, course.Chain skill length → length ≤ depth

variable {model course}

theorem Beats.irrefl {last : Skill} {way : Skill → Prop} {tag : Tag} : ¬ course.Beats model last way way tag := fun beats => by
  obtain ⟨_, _, does, no⟩ := beats.2; exact no does

theorem Beats.trans {last : Skill} {one two three : Skill → Prop} {tag : Tag} (first : course.Beats model last one two tag)
    (second : course.Beats model last two three tag) : course.Beats model last one three tag := by
  obtain ⟨problem, effort, does, no⟩ := second.2
  exact ⟨fun problem effort => first.1 problem effort ∘ second.1 problem effort, problem, effort, first.1 _ _ does, no⟩

theorem Beats.solves {last : Skill} {one other : Skill → Prop} {tag : Tag} (beats : course.Beats model last one other tag)
    (solves : course.Solves model last other tag) : course.Solves model last one tag := fun problem => by
  obtain ⟨effort, does⟩ := solves problem; exact ⟨effort, beats.1 _ _ does⟩

/-- Among finitely many ways, some way isn't beaten by any other. -/
theorem unbeaten (last : Skill) (tag : Tag) (ways : List (Skill → Prop)) (some_ : ways ≠ []) :
    ∃ way ∈ ways, ∀ other ∈ ways, ¬ course.Beats model last other way tag := by
  classical
  induction ways with
  | nil => exact absurd rfl some_
  | cons first rest ih =>
    by_cases empty : rest = []
    · subst empty; exact ⟨first, by simp, by simpa using Beats.irrefl⟩
    · obtain ⟨way, member, best⟩ := ih empty
      by_cases beaten : course.Beats model last first way tag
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
      ∀ problem most, course.Learning model last way tag problem most → course.Learning model last other tag problem most) :
    ¬ course.Earns model last skill tag := by
  classical
  rintro ⟨⟨way, within, solves⟩, beaten⟩
  let good : (Skill → Prop) → Prop := fun way => course.Way last way ∧ ¬ way skill ∧ course.Solves model last way tag
  have listed : ∀ way, good way → way ∈ (choices course.dag.vertices).filter fun way => good way := fun way holds =>
    List.mem_filter.mpr ⟨mem_choices (holds.1.taught member), by simpa using holds⟩
  have replace : ∀ way, course.Way last way → course.Solves model last way tag → ∃ other, good other ∧
      ∀ problem most, course.Learning model last way tag problem most → course.Learning model last other tag problem most := by
    intro way within solves
    obtain ⟨other, inside, no, as⟩ := without way within
    exact ⟨other, ⟨inside, no, fun problem => (solves problem).imp fun most => as problem most⟩, as⟩
  obtain ⟨other, holds, _⟩ := replace way within solves
  obtain ⟨best, belongs, unbeaten⟩ := unbeaten (model := model) (course := course) last tag _ (List.ne_nil_of_mem (listed other holds))
  have fine : good best := by simpa using (List.mem_filter.mp belongs).2
  obtain ⟨better, inside, beats⟩ := beaten best fine.1 fine.2.1 fine.2.2
  obtain ⟨last_, holds, as⟩ := replace better inside (beats.solves fine.2.2)
  refine unbeaten last_ (listed last_ holds) ⟨fun problem most => as problem most ∘ beats.1 problem most, ?_⟩
  obtain ⟨problem, most, does, no⟩ := beats.2
  exact ⟨problem, most, as _ _ does, no⟩

/-- Of two skills that contribute the same, the one that isn't being learned makes the other unnecessary. -/
theorem same_not_earns {last kept spare : Skill} {tag : Tag} (member : last ∈ course.dag.vertices) (within : course.program last kept)
    (apart : kept ≠ spare) (known : kept ≠ last) (same : course.part spare = course.part kept) :
    ¬ course.Earns model last spare tag := by
  classical
  refine not_earns member fun way inside => ?_
  by_cases has : way spare
  · refine ⟨fun other => other ≠ spare ∧ (way other ∨ other = kept), ?_, by simp, fun problem most does => ?_⟩
    · rintro other ⟨_, taken | rfl⟩
      · exact inside other taken
      · exact within
    · have swapped : course.parts way = course.parts fun other => other ≠ spare ∧ (way other ∨ other = kept) := by
        funext part
        apply propext
        constructor
        · rintro ⟨other, taken, rfl⟩
          by_cases it : other = spare
          · subst it; exact ⟨kept, ⟨apart, .inr rfl⟩, same.symm⟩
          · exact ⟨other, ⟨it, .inl taken⟩, rfl⟩
        · rintro ⟨other, ⟨_, taken | rfl⟩, rfl⟩
          · exact ⟨other, taken, rfl⟩
          · exact ⟨spare, has, same⟩
      unfold Learning Does at does ⊢
      rw [← swapped]
      refine ⟨does.1, model.easier ?_ does.2⟩
      rintro part ⟨other, ⟨taken, new⟩, rfl⟩
      by_cases it : other = spare
      · subst it; exact ⟨kept, ⟨⟨apart, .inr rfl⟩, known⟩, same.symm⟩
      · exact ⟨other, ⟨⟨it, .inl taken⟩, new⟩, rfl⟩
  · exact ⟨way, inside, has, fun _ _ => id⟩

/-- An edge from a copy of another skill in the program doesn't help, even if it is a copy of the skill being learned. -/
theorem copy_not_helps {first copied second : Skill} (different : copied ≠ first) (within : course.program second copied)
    (same : course.part first = course.part copied) : ¬ course.Helps model first second := by
  rintro ⟨before, tag, one, other⟩
  have member := (course.dag.ends _ _ before).2
  have apart : first ≠ second := by rintro rfl; exact course.dag.irrefl _ before
  by_cases itself : copied = second
  · subst itself; exact same_not_earns member (.inr before) apart apart same.symm other
  · exact same_not_earns member within different itself same one

/-- An edge from a skill that never makes a difference doesn't help. -/
theorem idle_not_helps {first second : Skill}
    (idle : ∀ way, course.Way second way → ∀ tag problem most, course.Learning model second way tag problem most →
      course.Learning model second (fun other => way other ∧ other ≠ first) tag problem most) : ¬ course.Helps model first second := by
  rintro ⟨before, tag, earns, _⟩
  exact not_earns (course.dag.ends _ _ before).2
    (fun way inside => ⟨_, fun other taken => inside other taken.1, by simp, idle way inside tag⟩) earns

/-- A skill that every way of solving a task includes earns its place. -/
theorem earns_of_needed {last skill : Skill} {tag : Tag} (solves : ∃ way, course.Way last way ∧ course.Solves model last way tag)
    (needed : ∀ way, course.Way last way → course.Solves model last way tag → way skill) : course.Earns model last skill tag :=
  ⟨solves, fun way within no solves => absurd (needed way within solves) no⟩

theorem program_split (skill : Skill) : (fun other => course.program skill other ∧ other ≠ skill) = (course.dag.before · skill) := by
  funext other
  refine propext ⟨fun both => both.1.resolve_left both.2, fun before => ⟨.inr before, ?_⟩⟩
  rintro rfl; exact course.dag.irrefl _ before

/-- Without edges, each task has to be solved by what one skill contributes. -/
theorem Valid.alone (valid : course.Valid model) (none_ : ∀ first second, ¬ course.dag.before first second) (tag : Tag) :
    course.Solves model (course.anchor tag) (· = course.anchor tag) tag := by
  have : course.program (course.anchor tag) = (· = course.anchor tag) := by funext other; simp [program, none_]
  exact this ▸ fun problem => (valid tag problem).1

end One

/-! Comparing two DAGs for the same tasks. They may differ in everything else, including how things are written and the model
of computation. -/

section Two

variable {Tag Part Skill Part' Skill' Part'' Skill'' : Type} {Problem : Tag → Type}

/-- A DAG, and the model of computation that its skills are written for. -/
structure Plan (Problem : Tag → Type) (Part Skill : Type) where
  model : Model Problem Part
  course : Course Tag Part Skill

/-- No more to learn, in total and in the hardest skill, and no more attention on any problem, while its skills are being
learned and once everything is mastered. -/
structure NoWorse (one : Plan Problem Part Skill) (other : Plan Problem Part' Skill') : Prop where
  total : one.course.total one.model ≤ other.course.total other.model
  hardest : one.course.hardest one.model ≤ other.course.hardest other.model
  learning : ∀ tag problem most, other.course.WhileLearning other.model tag problem most → one.course.WhileLearning one.model tag problem most
  mastered : ∀ tag problem most, other.course.WhenMastered other.model tag problem most → one.course.WhenMastered one.model tag problem most

def Plan.Valid (plan : Plan Problem Part Skill) : Prop := plan.course.Valid plan.model

/-- Better at something and no worse at anything. -/
def Better (one : Plan Problem Part Skill) (other : Plan Problem Part' Skill') : Prop :=
  one.Valid ∧ other.Valid ∧ NoWorse one other ∧ ¬ NoWorse other one

/-- Each is better at something. Nothing weighs the two against each other. -/
def TradesOff (one : Plan Problem Part Skill) (other : Plan Problem Part' Skill') : Prop :=
  one.Valid ∧ other.Valid ∧ ¬ NoWorse one other ∧ ¬ NoWorse other one

/-- Once everything is mastered, the lead over the other DAG grows past any bound: for each lead, all but finitely many problems
take at least that much less attention. -/
def Outpaces (one : Plan Problem Part Skill) (other : Plan Problem Part' Skill') : Prop :=
  one.Valid ∧ other.Valid ∧ (∀ few : List (Sigma Problem), ∃ problem, problem ∉ few) ∧
  ∀ lead : Rat, ∃ few : List (Sigma Problem), ∀ tag problem, ⟨tag, problem⟩ ∉ few → ∀ most,
    other.course.WhenMastered other.model tag problem most → one.course.WhenMastered one.model tag problem (most - lead)

variable {one : Plan Problem Part Skill} {other : Plan Problem Part' Skill'} {third : Plan Problem Part'' Skill''}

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
      other.course.WhenMastered other.model tag problem most →
        ∃ less, one.course.WhenMastered one.model tag problem less ∧ extra + less < most := by
  obtain ⟨few, saves⟩ := outpaces.2.2.2 (extra + 1)
  exact ⟨few, fun tag problem large most does => ⟨_, saves tag problem large most does, by grind⟩⟩

end Two
end Course

#print axioms Course.copy_not_helps
#print axioms Course.idle_not_helps
#print axioms Course.Better.asymm
end Mastery
