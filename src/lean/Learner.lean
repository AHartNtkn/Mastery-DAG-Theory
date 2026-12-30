import Effort
import Programs

/-! Draft: a learner who works in the way described in `Effort.lean`, as a model for a mastery DAG.

Nobody says what the learner knows before a skill. It is worked out from the DAG: exactly what the skills before it contribute, both rules and
limits. A limit only reaches the skills that come after the one that teaches it. Before the first skill the learner knows no rules at all. They can see marks, act on a rule and keep marks in mind. If learners are to know
anything else at the start, it has to be a skill in the DAG. -/

set_option autoImplicit false

namespace Ink

open Mastery

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}

/-- A learner who works in the way described in `Effort.lean`. Each task has some of the subject's questions as its problems. With a
program, the learner solves a problem when the work always ends with a right answer. -/
def learner (subject : Subject Mark Question) (tasks : Tag → Question → Prop) : Model (fun tag => {question // tasks tag question}) (Entry Mark) where
  solves program _ problem := ∃ all count, (∀ entry, entry ∈ all ↔ program entry) ∧ EndsRight all (subject.right problem.1) count (subject.start problem.1)

section Known

variable (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What the learner knows before a skill: what every skill before it in the DAG contributes, and nothing else. -/
def known (skill : Skill) : List (Entry Mark) := (course.dag.vertices.filter fun other => course.dag.before other skill).flatMap course.part

variable {course}

/-- So the learner of a skill works with the skill's program in the DAG. -/
theorem program_known (skill : Skill) (entry : Entry Mark) : entry ∈ known course skill ++ course.part skill ↔ course.parts (course.program skill) entry := by
  simp only [known, List.mem_append, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Course.parts, Course.program]
  constructor
  · rintro (⟨other, ⟨_, before⟩, member⟩ | member)
    · exact ⟨other, .inr before, member⟩
    · exact ⟨skill, .inl rfl, member⟩
  · rintro ⟨other, rfl | before, member⟩
    · exact .inr member
    · exact .inl ⟨other, ⟨(course.dag.ends _ _ before).1, before⟩, member⟩

/-- Nothing is known before a skill that has no prerequisites. -/
theorem known_first {skill : Skill} (first : ∀ other, ¬ course.dag.before other skill) : known course skill = [] := by simp [known, first]

end Known

section Everything

variable (course : Course (learner subject tasks) Skill)

/-- Everything that the DAG teaches. -/
def everything : List (Entry Mark) := course.dag.vertices.flatMap course.part

end Everything

section SameRules

/-! DAGs that teach the same rules and limits take the same work, in whatever order and in however many skills they teach them. -/

variable {one other : List (Entry Mark)} (same : ∀ entry, entry ∈ one ↔ entry ∈ other)
include same

theorem mem_moves_same (work : Work Mark) (move : Move Mark) : move ∈ moves (rules one) work ↔ move ∈ moves (rules other) work := by
  simp only [moves, List.mem_flatMap, mem_rules, same]

omit [DecidableEq Mark] in
theorem any_limits_same (test : Limit Mark → Bool) : (limits one).any test = (limits other).any test := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, mem_limits, same]

theorem choices_perm (work : Work Mark) : (choices one work).Perm (choices other work) := by
  refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).mpr fun move => ?_
  simp only [List.mem_eraseDups, List.mem_filter, mem_moves_same same, any_limits_same same]

theorem none_same {work : Work Mark} (none_ : choices one work = []) : choices other work = [] := by
  have perm := (choices_perm same work).symm
  rw [none_] at perm; exact perm.eq_nil

omit same in
theorem endsRight_same {one other : List (Entry Mark)} (same : ∀ entry, entry ∈ one ↔ entry ∈ other) {right : Page Mark → Bool} :
    ∀ {count : Nat} {work : Work Mark}, EndsRight one right count work → EndsRight other right count work
  | 0, _, ends => ⟨none_same same ends.1, ends.2⟩
  | _ + 1, work, ends => ⟨fun none_ => ends.1 (none_same (fun entry => (same entry).symm) none_),
      fun move member => endsRight_same same (ends.2 move ((choices_perm same work).mem_iff.mpr member))⟩

theorem busy_same (work : Work Mark) (move : Move Mark) : busy one work move = busy other work move := by
  have options_ := options_perm (one := rules one) (other := rules other) (fun rule => by rw [mem_rules, mem_rules, same]) work
  unfold busy
  refine congrArg (1 + work.mind.length + ·) (((options_.filter _).length_eq).trans (congrArg List.length (List.filter_congr fun act _ => ?_)))
  exact decide_eq_decide.mpr (by simp only [(choices_perm same _).mem_iff])

theorem busys_same : ∀ (way : List (Move Mark)) (work : Work Mark), busys one work way = busys other work way
  | [], _ => rfl
  | move :: later, work => by simp only [busys, busy_same same, busys_same later]

theorem way_same : ∀ {way : List (Move Mark)} {work : Work Mark}, Way one work way → Way other work way
  | [], _, _ => trivial
  | _ :: _, work, can => ⟨(choices_perm same work).mem_iff.mp can.1, way_same can.2⟩

end SameRules

/-- What the learner thinks about at a step doesn't depend on the rest of the page. It is the same on two pages, with the same marks in mind, if the learner can do the same
at this mark and on this square, before the step and after it. The options elsewhere can differ in any way. -/
theorem busy_near {all : List (Entry Mark)} {one other : Work Mark} {move : Move Mark} (mind : one.mind.length = other.mind.length)
    (before : ∀ act, (∃ way ∈ choices all one, way.act = act ∧ way.Near move) ↔ ∃ way ∈ choices all other, way.act = act ∧ way.Near move)
    (after : ∀ act, (∃ way ∈ choices all one, way.act = act ∧ way.Near move) → ((∃ way ∈ choices all (one.after move.act), way.act = act) ↔ ∃ way ∈ choices all (other.after move.act), way.act = act)) :
    busy all one move = busy all other move := by
  have only : ∀ {work : Work Mark} {act : Act Mark}, (∃ way ∈ choices all work, way.act = act ∧ way.Near move) → act ∈ options (rules all) work :=
    fun ⟨_, member, same, _⟩ => same ▸ choices_options member
  unfold busy
  rw [mind]
  congr 1
  refine ((List.perm_ext_iff_of_nodup ((nodup_eraseDups _).filter _) ((nodup_eraseDups _).filter _)).mpr fun act => ?_).length_eq
  simp only [List.mem_filter, decide_eq_true_eq]
  have none_ : ∀ {work : Work Mark}, (∀ way ∈ choices all work, way.act ≠ act) ↔ ¬ ∃ way ∈ choices all work, way.act = act := by simp
  rw [none_, none_]
  constructor
  · rintro ⟨_, different, here, gone⟩
    exact ⟨only ((before act).mp here), different, (before act).mp here, fun there => gone ((after act here).mpr there)⟩
  · rintro ⟨_, different, here, gone⟩
    have here' := (before act).mpr here
    exact ⟨only here', different, here', fun there => gone ((after act here').mp there)⟩

/-! What the learner can't see. -/

theorem EndsRight.both {all : List (Entry Mark)} {one other : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark},
    EndsRight all one count work → EndsRight all other count work → ∃ page, one page = true ∧ other page = true
  | 0, _, first, second => ⟨_, first.2, second.2⟩
  | count + 1, work, first, second => by
    cases can : choices all work with
    | nil => exact ⟨_, first.1 can, second.1 can⟩
    | cons move rest => exact (first.2 move (can ▸ List.mem_cons_self)).both (second.2 move (can ▸ List.mem_cons_self))

/-- The learner sees only the page. If a DAG covers its tasks and two of its questions look the same, some page is a right answer to both. So
questions that have no right answer in common have to look different, also when they belong to different tasks. -/
theorem same_page {course : Course (learner subject tasks) Skill} (valid : course.Valid) {one other : Tag} {first second : Question}
    (there : tasks one first) (here : tasks other second) (same : subject.page first = subject.page second) :
    ∃ page, subject.right first page = true ∧ subject.right second page = true := by
  obtain ⟨all, count, is, ends⟩ := (valid one).2 ⟨first, there⟩
  obtain ⟨all', count', is', ends'⟩ := (valid other).2 ⟨second, here⟩
  have start : subject.start second = subject.start first := by simp only [Subject.start, same]
  have ends' := endsRight_same (fun entry => (is' entry).trans (is entry).symm) ends'
  rw [start] at ends'
  exact (ends.more count').both (Nat.add_comm count' count ▸ ends'.more count)

end Ink
