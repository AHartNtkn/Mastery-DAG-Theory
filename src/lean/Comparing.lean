import Helping
import Practice
import Programs
import Sheets

/-! Draft: when one mastery DAG is better than another.

Nobody says what a learner knows before a skill. It is worked out from the DAG: exactly what the skills before it contribute, both rules and
limits. A limit only reaches the skills that come after the one that teaches it. Before the first skill the learner knows no rules at all. They can see marks, act on a rule and keep marks in mind. If learners are to know
anything else at the start, it has to be a skill in the DAG, and it is counted.

Besides the DAG, an author only gives each skill its questions. The totals count only for a DAG that covers its tasks and whose skills can
all be mastered on their questions. -/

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

variable [DecidableEq Skill] (course)

/-- What the learner knows before a skill from all its prerequisites but this one. -/
def knownWithout (left : Skill) (skill : Skill) : List (Entry Mark) :=
  (course.dag.vertices.filter fun other => course.dag.before other skill ∧ other ≠ left).flatMap course.part

/-- The test for an edge: this prerequisite helps with this skill, on the skill's own questions. No skill comes between the two. If one did, what is left
without the prerequisite could not have been learned either. -/
def EdgeHelps (questions : Skill → Weights Question) (first second : Skill) : Prop :=
  SkillModel.Cover course.dag first second ∧ Helps subject (knownWithout course first second) (course.part first) (course.part second) (questions second)

end Known

variable (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]
  (questions : Skill → Weights Question)

/-- The DAG covers its tasks, and each skill can be mastered on its questions with what the skills before it teach. The skill that a task
is about is mastered on whole problems of that task. The count is a number of moves that is enough for every question. Any other that is
enough gives the same load, by `load_same`. -/
structure Works (count : Nat) : Prop where
  covers : course.Valid
  mastered : ∀ skill ∈ course.dag.vertices, Masters subject (known course skill) (course.part skill) count (questions skill)
  anchored : ∀ tag, Anchors subject (known course (course.anchor tag)) (course.part (course.anchor tag)) count
    (questions (course.anchor tag)) fun page => ∃ question, tasks tag question ∧ page = subject.page question

/-- What a learner practises in a skill: its questions, with what the skill teaches and what the skills before it teach. -/
def practiceOf (skill : Skill) : Practice Mark Question := ⟨known course skill ++ course.part skill, (questions skill).map (·.1)⟩

/-- All the practice that comes before a skill. -/
def practisedBefore (skill : Skill) : List (Practice Mark Question) := (course.dag.vertices.filter fun other => course.dag.before other skill).map (practiceOf course questions)

open Classical in
/-- What was taught before and is new again in this skill, because its practice corrects a habit that all the practice before let through. Until then nobody can
say that the learner had the whole cue. It has to hold for every large enough number of moves, as in `PractisedEnough`. -/
noncomputable def newAgain (skill : Skill) : List (Entry Mark) := (known course skill).eraseDups.filter fun entry =>
  ∃ enough, ∀ more, Corrects subject (enough + more) (practisedBefore course questions skill) (practiceOf course questions skill) entry

/-- The first axis for comparing DAGs: what all the skills cost to learn. What is new again isn't paid for twice, because the learner only learns later
what they could have learned before. -/
def totalLearning : Nat := (course.dag.vertices.map fun skill => learning (known course skill) (course.part skill)).sum

/-- The most that the learner has to think about at any moment in a skill, while something is new or new again. -/
noncomputable def skillLoad (count : Nat) (skill : Skill) : Nat :=
  loadOf subject (known course skill ++ course.part skill) count (questions skill) (fresh (known course skill) (course.part skill) ++ newAgain course questions skill)

/-- The second axis: the most that the learner has to think about at any moment, in any of the skills. -/
noncomputable def maxLoad (count : Nat) : Nat := highest (course.dag.vertices.map (skillLoad course questions count))

/-- The part of the load that comes from what each skill teaches. -/
def loadOfTaught (count : Nat) : Nat := highest (course.dag.vertices.map fun skill => load subject (known course skill) (course.part skill) count (questions skill))

/-- Everything that the DAG teaches. -/
def everything : List (Entry Mark) := course.dag.vertices.flatMap course.part

/-- With everything in the DAG mastered, the learner can still answer the questions of this skill, by this skill's method or by another. It
fails when a limit takes away what the skill was good for and nothing else does it, or when another skill's rule gets in the way. That isn't forbidden, and the tasks don't say so.
It needs no tasks, only the skill's own questions. -/
def Kept (skill : Skill) : Prop := ∃ count, Answers subject (everything course) count (questions skill)

/-- How often each question comes up for each task. -/
structure Mix (tasks : Tag → Question → Prop) where
  tags : List Tag
  every : ∀ tag, tag ∈ tags
  once : tags.Nodup
  problems : Tag → Weights Question
  some_ : ∀ tag, problems tag ≠ []
  fair : ∀ tag, ∀ pair ∈ problems tag, tasks tag pair.1 ∧ 0 < pair.2

/-- How often the problems of each task come up. This belongs to the tasks and not to a DAG, so it is the same for all the DAGs that are
compared, however they write the problems. Only finitely many problems can have a weight. -/
structure Problems (Input : Tag → Type) where
  tags : List Tag
  every : ∀ tag, tag ∈ tags
  once : tags.Nodup
  often : ∀ tag, Weights (Input tag)
  some_ : ∀ tag, often tag ≠ []
  fair : ∀ tag, ∀ pair ∈ often tag, 0 < pair.2

/-- The problems, asked the way a DAG asks them. -/
def Asks.mix {Input Output : Tag → Type} {these : ∀ tag, Contracts.Task (Input tag) (Output tag)} {content : Content Input Output}
    (asks : Asks these content subject tasks) (problems : Problems Input) : Mix tasks where
  tags := problems.tags
  every := problems.every
  once := problems.once
  problems tag := (problems.often tag).map fun pair => (asks.usually tag pair.1, pair.2)
  some_ tag := by simpa using problems.some_ tag
  fair tag pair member := by
    obtain ⟨problem, there, rfl⟩ := List.mem_map.mp member
    exact ⟨(asks.every tag _).mpr ⟨_, _, _, rfl⟩, problems.fair tag problem there⟩

/-- The practice in the DAG is enough for these problems of the tasks: every habit that survives all the skills gets them right, and does nothing there that no
rule of the DAG would do. Otherwise a DAG could count on rules that its learners never had to learn in full. It has to hold for every large enough
number of moves, so that no habit is ruled out only because it takes longer. -/
def PractisedEnough (mix : Mix tasks) : Prop := ∃ enough, ∀ more, ∀ tag,
  Ready subject (enough + more) (everything course) (course.dag.vertices.map (practiceOf course questions)) ((mix.problems tag).map (·.1))

/-- The third axis: the work of doing the tasks with everything in the DAG mastered. For each task this is an average over its problems, and
the tasks are added up. -/
def taskWork (mix : Mix tasks) (count : Nat) : Rat := (mix.tags.map fun tag => use subject [] (everything course) count (mix.problems tag)).sum

/-- This many moves are enough for the problems of all the tasks. -/
def EnoughMoves (mix : Mix tasks) (count : Nat) : Prop := ∀ tag, Answers subject (everything course) count (mix.problems tag)

section More

/-! More moves than are needed change nothing. -/

variable {course} {questions}

theorem Works.more {count : Nat} (works : Works course questions count) (more : Nat) : Works course questions (count + more) where
  covers := works.covers
  mastered skill member := (works.mastered skill member).more subject more
  anchored tag := by
    obtain ⟨masters, tasks_, all⟩ := works.anchored tag
    refine ⟨masters.more subject more, tasks_, fun page task way can entry member up => ?_⟩
    obtain ⟨pair, there, uses⟩ := all page task way can entry member up
    exact ⟨pair, there, by unfold waysWith at uses ⊢; rwa [ways_more more (masters.ends pair there)]⟩

theorem Works.same {one other : Nat} (first : Works course questions one) (second : Works course questions other) :
    maxLoad course questions one = maxLoad course questions other :=
  congrArg highest (List.map_congr_left fun skill member => loadOf_same subject (first.mastered skill member) (second.mastered skill member) _)

theorem Works.same_taught {one other : Nat} (first : Works course questions one) (second : Works course questions other) :
    loadOfTaught course questions one = loadOfTaught course questions other :=
  congrArg highest (List.map_congr_left fun skill member => load_same subject (first.mastered skill member) (second.mastered skill member))

/-- What is new again only adds to the load of what the skills teach. -/
theorem taught_le (count : Nat) : loadOfTaught course questions count ≤ maxLoad course questions count := by
  refine highest_le_of fun value member => ?_
  obtain ⟨skill, there, rfl⟩ := List.mem_map.mp member
  exact le_highest (List.mem_map.mpr ⟨skill, there, rfl⟩) (loadOf_more subject)

/-- When no habit is corrected later, that is all. -/
theorem taught_only (count : Nat) (never : ∀ skill ∈ course.dag.vertices, newAgain course questions skill = []) :
    maxLoad course questions count = loadOfTaught course questions count :=
  congrArg highest (List.map_congr_left fun skill member => by simp only [skillLoad, never skill member, List.append_nil, load])

/-- What is new again can be worked out with any number of moves that is enough for every habit. -/
theorem newAgain_is {skill : Skill} {count : Nat}
    (inside : ∀ one ∈ practiceOf course questions skill :: practisedBefore course questions skill, one.all ⊆ (practiceOf course questions skill).all)
    (ends : ∀ one ∈ practiceOf course questions skill :: practisedBefore course questions skill, ∀ question ∈ one.questions,
      EndsRight one.all (subject.right question) count (subject.start question))
    (over : ∀ missing ∈ everyChoice ((practiceOf course questions skill).all.flatMap (·.looks)), ∀ one ∈ practiceOf course questions skill :: practisedBefore course questions skill,
      ∀ question ∈ one.questions, Finished (one.inMind subject count).all missing count (subject.start question)) :
    newAgain course questions skill = (known course skill).eraseDups.filter fun entry =>
      Corrects subject count (practisedBefore course questions skill) (practiceOf course questions skill) entry := by
  refine List.filter_congr fun entry _ => decide_eq_decide.mpr ⟨fun ⟨enough, always⟩ => ?_, fun now => ⟨count, fun more => (corrects_always inside ends over more).mpr now⟩⟩
  have := always count
  rw [Nat.add_comm] at this
  exact (corrects_always inside ends over enough).mp this

/-- Before the first skill nothing is known, so nothing can be new again. -/
theorem newAgain_first {skill : Skill} (first : ∀ other, ¬ course.dag.before other skill) : newAgain course questions skill = [] := by
  simp [newAgain, known_first first]

end More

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

omit same in
theorem ways_perm {one other : List (Entry Mark)} (same : ∀ entry, entry ∈ one ↔ entry ∈ other) :
    ∀ (moves : Nat) (work : Work Mark), (ways one moves work).Perm (ways other moves work)
  | 0, _ => .refl _
  | _ + 1, work => by
    have perm := choices_perm same work
    have length := perm.length_eq
    unfold ways
    split
    · next none_ => rw [none_same same none_]
    · next some_ =>
      split
      · next none_ => exact absurd (none_same (fun entry => (same entry).symm) none_) some_
      · rw [length]
        refine (perm.flatMap_right _).trans ?_
        generalize (choices other work).length = size
        generalize choices other work = now
        induction now with
        | nil => exact .refl _
        | cons move later ih => exact ((ways_perm same _ _).map _).append ih

theorem busy_same (work : Work Mark) (move : Move Mark) : busy one work move = busy other work move := by
  have options_ := options_perm (one := rules one) (other := rules other) (fun rule => by rw [mem_rules, mem_rules, same]) work
  unfold busy
  refine congrArg (1 + work.mind.length + ·) (((options_.filter _).length_eq).trans (congrArg List.length (List.filter_congr fun act _ => ?_)))
  exact decide_eq_decide.mpr (by simp only [(choices_perm same _).mem_iff])

omit same in
theorem works_same {one other : List (Entry Mark)} (same : ∀ entry, entry ∈ one ↔ entry ∈ other) : ∀ (way : List (Move Mark)) (seen seen' : List (Entry Mark)) (work : Work Mark),
    (timeline one seen work way).map (·.busy) = (timeline other seen' work way).map (·.busy)
  | [], _, _, _ => rfl
  | move :: later, _, _, work => by
    simp only [timeline, List.map_cons, busy_same same]
    exact congrArg _ (works_same same later _ _ _)

/-- Everything mastered, the same rules take the same work. -/
theorem use_same {Question : Type} (subject : Subject Mark Question) (count : Nat) (weights : Weights Question) : use subject [] one count weights = use subject [] other count weights := by
  refine weighted_congr fun pair _ => ?_
  simp only [List.nil_append, works_same same _ [] []]
  have perm := ways_perm same count (subject.start pair.1)
  unfold weighted
  rw [sum_perm _ perm, sum_perm _ perm]

end SameRules

section Better

variable {Input Output : Tag → Type} {these : ∀ tag, Contracts.Task (Input tag) (Output tag)} {content : Content Input Output}
  {Other Mark' Question' : Type} [DecidableEq Mark'] {subject' : Subject Mark' Question'} {tasks' : Tag → Question' → Prop}

/-- One DAG is better than another for the same tasks. Each DAG has its own marks, its own questions and its own way of asking the tasks. Both
teach what they say and their practice is enough, and one is no worse on any of the three axes and better on one. -/
def Better (problems : Problems Input) (asks : Asks these content subject tasks) (rivals : Asks these content subject' tasks')
    (course : Course (learner subject tasks) Skill) (rival : Course (learner subject' tasks') Other)
    [∀ first second, Decidable (course.dag.before first second)] [∀ first second, Decidable (rival.dag.before first second)]
    (questions : Skill → Weights Question) (theirs : Other → Weights Question') : Prop :=
  (PractisedEnough course questions (asks.mix problems) ∧ PractisedEnough rival theirs (rivals.mix problems)) ∧
  ∃ count, (Works course questions count ∧ EnoughMoves course (asks.mix problems) count) ∧
    (Works rival theirs count ∧ EnoughMoves rival (rivals.mix problems) count) ∧
    (totalLearning course ≤ totalLearning rival ∧ maxLoad course questions count ≤ maxLoad rival theirs count ∧
      taskWork course (asks.mix problems) count ≤ taskWork rival (rivals.mix problems) count) ∧
    (totalLearning course < totalLearning rival ∨ maxLoad course questions count < maxLoad rival theirs count ∨
      taskWork course (asks.mix problems) count < taskWork rival (rivals.mix problems) count)

end Better

section Finite

variable {course} {questions} {mix : Mix tasks}

omit [∀ first second, Decidable (course.dag.before first second)] in
/-- A DAG that covers its tasks can do each of these problems within some number of moves. -/
theorem enough_of_covers (covers : course.Valid) (mix : Mix tasks) : ∃ count, EnoughMoves course mix count := by
  have each : ∀ tag, ∀ pair ∈ mix.problems tag, ∃ count, EndsRight (everything course) (subject.right pair.1) count (subject.start pair.1) := fun tag pair member => by
    obtain ⟨all, count, same, ends⟩ := (covers tag).2 ⟨pair.1, (mix.fair tag pair member).1⟩
    refine ⟨count, endsRight_same (fun entry => (same entry).trans ?_) ends⟩
    simp only [everything, List.mem_flatMap, Course.parts, Course.all]
  have task : ∀ weights : Weights Question, (∀ pair ∈ weights, ∃ count, EndsRight (everything course) (subject.right pair.1) count (subject.start pair.1)) →
      ∃ count, Answers subject (everything course) count weights := fun weights => by
    induction weights with
    | nil => exact fun _ => ⟨0, fun _ member => nomatch member⟩
    | cons pair later ih =>
      intro some_
      obtain ⟨one, first⟩ := some_ pair List.mem_cons_self
      obtain ⟨two, rest⟩ := ih fun other member => some_ other (List.mem_cons_of_mem _ member)
      refine ⟨one + two, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact first.more two
      · rw [Nat.add_comm]; exact (rest other member).more one
  have all : ∀ tags : List Tag, ∃ count, ∀ tag ∈ tags, Answers subject (everything course) count (mix.problems tag) := fun tags => by
    induction tags with
    | nil => exact ⟨0, fun _ member => nomatch member⟩
    | cons tag later ih =>
      obtain ⟨one, first⟩ := task _ (each tag)
      obtain ⟨two, rest⟩ := ih
      refine ⟨one + two, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact fun pair here => (first pair here).more two
      · rw [Nat.add_comm]; exact fun pair here => (rest other member pair here).more one
  obtain ⟨count, enough⟩ := all mix.tags
  exact ⟨count, fun tag => enough tag (mix.every tag)⟩

omit [∀ first second, Decidable (course.dag.before first second)] in
theorem EnoughMoves.more {count : Nat} (enough : EnoughMoves course mix count) (more : Nat) : EnoughMoves course mix (count + more) :=
  fun tag pair member => (enough tag pair member).more more

/-- When two DAGs teach the same rules and limits, only the learning cost and the load decide, whichever problems the tasks have. -/
theorem better_of_same {Other : Type} {rival : Course (learner subject tasks) Other} [∀ first second, Decidable (rival.dag.before first second)]
    {theirs : Other → Weights Question} {count : Nat} {Input Output : Tag → Type} {these : ∀ tag, Contracts.Task (Input tag) (Output tag)}
    {content : Content Input Output} (asks : Asks these content subject tasks) (ours : Works course questions count) (works : Works rival theirs count)
    (same : ∀ entry, entry ∈ everything course ↔ entry ∈ everything rival)
    (total : totalLearning course ≤ totalLearning rival) (load_ : maxLoad course questions count ≤ maxLoad rival theirs count)
    (less : totalLearning course < totalLearning rival ∨ maxLoad course questions count < maxLoad rival theirs count)
    (problems : Problems Input) (practised : PractisedEnough course questions (asks.mix problems) ∧ PractisedEnough rival theirs (asks.mix problems)) :
    Better problems asks asks course rival questions theirs := by
  let mix := asks.mix problems
  obtain ⟨more, enough⟩ := enough_of_covers ours.covers mix
  have enough : EnoughMoves course mix (count + more) := Nat.add_comm more count ▸ enough.more count
  have mine := ours.same (ours.more more)
  have other := works.same (works.more more)
  rw [mine, other] at load_ less
  refine ⟨practised, count + more, ⟨ours.more more, enough⟩, ⟨works.more more, fun tag pair member => endsRight_same same (enough tag pair member)⟩, ⟨total, load_, ?_⟩, ?_⟩
  · rw [show taskWork course mix (count + more) = taskWork rival mix (count + more) from congrArg List.sum (List.map_congr_left fun tag _ => use_same same subject _ _)]
    exact Rat.le_refl
  · exact less.elim .inl fun less => .inr (.inl less)

end Finite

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
