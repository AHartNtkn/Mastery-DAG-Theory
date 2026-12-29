import Effort

/-! Draft: when mastering one skill helps with learning another. This is the test for a prerequisite: an edge from A to B is beneficial if
mastering A helps with learning B.

A helps if it makes it possible, or less effort, to practise something that B teaches. The author shows one question of B, one rule or limit
that B teaches, and a way of getting the question right in which it comes up. Every way of doing so without A has to take more effort. If there
is no such way without A, nothing is left to compare, and A helps however effort is counted.

So it isn't help when A answers a question of B by itself, because then nothing that B teaches is practised. A second copy of something that the
learner knows already is no help either.

This says only that A before B is a good order for these two skills. It doesn't say that A is worth learning. If B only teaches learners to stop
using a rule of A, that can't be practised without A, so A helps. Whether A should be taught at all shows when whole DAGs are compared. -/

set_option autoImplicit false

namespace Ink

variable {Mark Question : Type} [DecidableEq Mark]

/-- Where the work stands after these moves. -/
def finish : Work Mark → List (Move Mark) → Work Mark
  | work, [] => work
  | work, move :: later => finish (work.after move.act) later

/-- How much the learner has to think about while doing a question in this way, when the `new` entries are new. This is the work itself, familiar
steps included, and what the newness adds. -/
def effort (all new : List (Entry Mark)) (work : Work Mark) (way : List (Move Mark)) : Nat :=
  ((timeline all new [] work way).map (·.busy)).sum + (new.map fun entry => charge new entry (timeline all new [] work way)).sum

section Definition

variable (subject : Subject Mark Question)

/-- A way of practising something on a question: the learner works until there is nothing left to do, gets a right answer, and this comes up on
the way. -/
structure Practises (all : List (Entry Mark)) (entry : Entry Mark) (question : Question) (way : List (Move Mark)) : Prop where
  can : Way all (subject.start question) way
  over : choices all (finish (subject.start question) way) = []
  right : subject.right question (finish (subject.start question) way).page = true
  up : comes all entry (subject.start question) way = true

/-- With A mastered, there is a way of practising this on the question that takes less effort than any way without A. -/
def Eases (known first second : List (Entry Mark)) (entry : Entry Mark) (question : Question) : Prop :=
  ∃ way, Practises subject (known ++ first ++ second) entry question way ∧ ∀ other, Practises subject (known ++ second) entry question other →
    effort (known ++ first ++ second) (fresh (known ++ first) second) (subject.start question) way <
      effort (known ++ second) (fresh known second) (subject.start question) other

/-- Mastering A helps with learning B. With A, B can be mastered on its questions, and something that B teaches is easier to practise on one of
them, or only then possible. -/
def Helps (known first second : List (Entry Mark)) (weights : Weights Question) : Prop :=
  (∃ count, Masters subject (known ++ first) second count weights) ∧ ∃ entry ∈ second, ∃ pair ∈ weights, Eases subject known first second entry pair.1

end Definition

theorem options_of_moves (all : List (Step Mark)) (work : Work Mark) : options all work = ((moves all work).map (·.act)).eraseDups := by
  simp only [options, moves, Step.acts, List.map_flatMap, List.map_map]
  congr 1
  refine congrArg (fun value => List.flatMap value all) (funext fun step => congrArg (fun value => List.flatMap value _) (funext fun place => ?_))
  exact (List.map_id _).symm

/-! Two learners who always have the same moves do the same. -/

section Same

variable {one other : List (Entry Mark)} {fine : Work Mark → Prop} (limits_ : limits one = limits other)
  (same : ∀ work, fine work → moves (rules one) work = moves (rules other) work)
  (stays : ∀ work, fine work → ∀ move ∈ choices one work, fine (work.after move.act))

section
include same

theorem stops_alike {work : Work Mark} (here : fine work) (entry : Entry Mark) : entry.stopsSome one work = entry.stopsSome other work := by
  cases entry with
  | step => rfl
  | limit => simp only [Entry.stopsSome, same work here]

include limits_ in
theorem choices_alike {work : Work Mark} (here : fine work) : choices one work = choices other work := by
  unfold choices; rw [same work here, limits_]
end

include limits_ same stays

theorem ends_alike (right : Page Mark → Bool) : ∀ (count : Nat) {work : Work Mark}, fine work → (EndsRight one right count work ↔ EndsRight other right count work)
  | 0, work, here => by rw [EndsRight, EndsRight, choices_alike limits_ same here]
  | count + 1, work, here => by
    unfold EndsRight
    rw [← choices_alike limits_ same here]
    exact and_congr_right fun _ => forall_congr' fun move => imp_congr_right fun can => ends_alike right count (stays _ here _ can)

theorem ways_alike : ∀ (count : Nat) {work : Work Mark}, fine work → ways one count work = ways other count work
  | 0, _, _ => rfl
  | count + 1, work, here => by
    unfold ways
    rw [← choices_alike limits_ same here]
    split
    · rfl
    · exact congrArg List.flatten (List.map_congr_left fun move can => by rw [ways_alike count (stays _ here _ can)])

omit limits_ in
theorem comes_alike (entry : Entry Mark) : ∀ {way : List (Move Mark)} {work : Work Mark}, fine work → Way one work way → comes one entry work way = comes other entry work way
  | [], _, here, _ => by unfold comes; exact stops_alike same here entry
  | move :: later, _, here, can => by
    unfold comes; rw [stops_alike same here, comes_alike entry (stays _ here _ can.1) can.2]

theorem timeline_alike {new : List (Entry Mark)} : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark}, fine work → Way one work way →
    timeline one new seen work way = timeline other new seen work way
  | [], seen, work, here, _ => by
    unfold timeline noticed; simp only [stops_alike same here]
  | move :: later, seen, work, here, can => by
    have after_ := stays _ here _ can.1
    have busy_ : busy one new work move = busy other new work move := by
      unfold busy; rw [options_of_moves, options_of_moves, same _ here, choices_alike limits_ same after_, limits_]
    have noticed_ : noticed one new seen work = noticed other new seen work := by unfold noticed; simp only [stops_alike same here]
    unfold timeline; rw [busy_, noticed_, timeline_alike after_ can.2]

end Same

/-! Showing that A helps because there is no way without it. -/

/-- Marks that can never be written stay away, however the learner works. -/
theorem stays_way {all : List (Entry Mark)} {start final : Page Mark} (closed : Closed (rules all) start final) : ∀ {way : List (Move Mark)} {work : Work Mark},
    Stays start final work → Way all work way → Stays start final (finish work way)
  | [], _, inside, _ => inside
  | move :: _, work, inside, can => stays_way (work := work.after move.act) closed (stays_after closed inside (choices_options can.1)) can.2

theorem over_of_ways {all : List (Entry Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark} {way : List (Move Mark) × Rat},
    EndsRight all right count work → way ∈ ways all count work → choices all (finish work way.1) = [] ∧ right (finish work way.1).page = true
  | 0, _, _, ends, there => by simp only [ways, List.mem_singleton] at there; subst there; exact ends
  | count + 1, work, way, ends, there => by
    unfold ways at there
    split at there
    · rename_i none_; simp only [List.mem_singleton] at there; subst there; exact ⟨none_, ends.1 none_⟩
    · obtain ⟨move, can, there⟩ := List.mem_flatMap.mp there
      obtain ⟨later, inside, rfl⟩ := List.mem_map.mp there
      have := over_of_ways (ends.2 _ can) inside; exact this

section Needed

variable (subject : Subject Mark Question)

/-- With these rules and limits, only the marks on this page can ever be written, and one that every right answer has isn't among them. -/
structure Missing (all : List (Entry Mark)) (question : Question) (final : Page Mark) (place : Site) (mark : Mark) : Prop where
  closed : Closed (rules all) (subject.page question) final
  start : ∀ mark ∈ subject.page question, mark ∈ final
  gone : (place, mark) ∉ final
  needs : ∀ page, subject.right question page = true → page.at place = some mark

theorem Missing.never {all : List (Entry Mark)} {question : Question} {final : Page Mark} {place : Site} {mark : Mark} (missing : Missing subject all question final place mark)
    {entry : Entry Mark} {way : List (Move Mark)} : ¬ Practises subject all entry question way := fun does =>
  missing.gone ((stays_way missing.closed (stays_start subject missing.start) does.can).2 _ _ (missing.needs _ does.right))

/-- Every way that is counted in `waysWith` is one of practising the entry, once the learner always gets the question right. -/
theorem practises_of_ways {all : List (Entry Mark)} {entry : Entry Mark} {question : Question} {count : Nat}
    (ends : EndsRight all (subject.right question) count (subject.start question)) {way : List (Move Mark) × Rat} (there : way ∈ waysWith subject all entry count question) :
    Practises subject all entry question way.1 := by
  obtain ⟨there, up⟩ := List.mem_filter.mp there
  exact ⟨(mem_ways there).1, (over_of_ways ends there).1, (over_of_ways ends there).2, up⟩

/-- A helps if B can be mastered with it, and there is a question that can't be answered without it, however the learner works. Something that B
teaches has to come up on one way of doing the question with A. How effort is counted makes no difference here. -/
theorem Helps.of_missing {known first second : List (Entry Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject (known ++ first) second count weights)
    (pair : Question × Rat) (there : pair ∈ weights) {entry : Entry Mark} (member : entry ∈ second) (up : waysWith subject (known ++ first ++ second) entry count pair.1 ≠ [])
    {final : Page Mark} {place : Site} {mark : Mark} (missing : Missing subject (known ++ second) pair.1 final place mark) : Helps subject known first second weights := by
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ up
  exact ⟨⟨count, masters⟩, entry, member, pair, there, _, practises_of_ways subject (masters.ends pair there) here, fun other does => absurd does missing.never⟩

/-- A limit never comes up for a learner who doesn't know its rule. -/
theorem limit_idle {all : List (Entry Mark)} {limit : Limit Mark} (unknown : limit.rule ∉ rules all) : ∀ {way : List (Move Mark)} {work : Work Mark},
    comes all (.limit limit) work way = false := by
  have idle : ∀ work, Entry.stopsSome all work (.limit limit) = false := fun work => List.any_eq_false.mpr fun move there stops => by
    simp only [Limit.stops, Bool.and_eq_true, decide_eq_true_eq] at stops
    exact unknown (stops.1 ▸ (mem_moves there).1)
  intro way
  induction way with
  | nil => exact idle _
  | cons move later rest => intro work; simp only [comes, idle, rest]; simp

/-- So a skill helps if it teaches a rule that the later skill puts a limit on, and nothing else teaches that rule. -/
theorem Helps.of_limit {known first second : List (Entry Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject (known ++ first) second count weights)
    {limit : Limit Mark} (member : .limit limit ∈ second) (unknown : limit.rule ∉ rules (known ++ second)) : Helps subject known first second weights := by
  obtain ⟨pair, there, up⟩ := masters.used _ member
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ up
  exact ⟨⟨count, masters⟩, _, member, pair, there, _, practises_of_ways subject (masters.ends pair there) here, fun other does => by
    have := does.up; rw [limit_idle unknown] at this; cases this⟩

end Needed

/-! Checking the ways one by one, for small examples. -/

section Search

variable (subject : Subject Mark Question)

/-- The work is over within this many moves, whatever the learner chooses. The answer may be wrong. -/
def Over (all : List (Entry Mark)) (count : Nat) (question : Question) : Prop := EndsRight all (fun _ => true) count (subject.start question)

instance (all : List (Entry Mark)) (count : Nat) (question : Question) : Decidable (Over subject all count question) := inferInstanceAs (Decidable (EndsRight _ _ _ _))

theorem mem_ways_of {all : List (Entry Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark} {way : List (Move Mark)}, EndsRight all right count work →
    Way all work way → choices all (finish work way) = [] → way ∈ (ways all count work).map (·.1)
  | 0, _, [], _, _, _ => by simp [ways]
  | 0, _, _ :: _, ends, can, _ => by have here := can.1; rw [ends.1] at here; cases here
  | _ + 1, work, [], _, _, over => by have over : choices all work = [] := over; simp [ways, over]
  | count + 1, work, move :: later, ends, can, over => by
    obtain ⟨way, there, same⟩ := List.mem_map.mp (mem_ways_of (ends.2 _ can.1) can.2 over)
    have here := can.1
    unfold ways
    split
    · rename_i none_; rw [none_] at here; cases here
    · exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨move, here, List.mem_map.mpr ⟨way, there, rfl⟩⟩, by rw [← same]⟩

/-- All the ways of practising this on the question, if the work is over within this many moves. -/
def practice (all : List (Entry Mark)) (count : Nat) (entry : Entry Mark) (question : Question) : List (List (Move Mark)) :=
  ((ways all count (subject.start question)).map (·.1)).filter fun way => (choices all (finish (subject.start question) way)).isEmpty &&
    subject.right question (finish (subject.start question) way).page && comes all entry (subject.start question) way

theorem mem_practice {all : List (Entry Mark)} {count : Nat} {entry : Entry Mark} {question : Question} (over : Over subject all count question) {way : List (Move Mark)} :
    way ∈ practice subject all count entry question ↔ Practises subject all entry question way := by
  simp only [practice, List.mem_filter, Bool.and_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨there, ⟨done, right⟩, up⟩
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp there
    exact ⟨(mem_ways inside).1, done, right, up⟩
  · exact fun does => ⟨mem_ways_of over does.can does.over, ⟨does.over, does.right⟩, does.up⟩

/-- `Eases`, checked way by way. -/
def Easier (known first second : List (Entry Mark)) (count : Nat) (entry : Entry Mark) (question : Question) : Prop :=
  ∃ way ∈ practice subject (known ++ first ++ second) count entry question, ∀ other ∈ practice subject (known ++ second) count entry question,
    effort (known ++ first ++ second) (fresh (known ++ first) second) (subject.start question) way <
      effort (known ++ second) (fresh known second) (subject.start question) other

instance (known first second : List (Entry Mark)) (count : Nat) (entry : Entry Mark) (question : Question) : Decidable (Easier subject known first second count entry question) :=
  inferInstanceAs (Decidable (∃ way ∈ _, _))

/-- So for one question this can be checked, if the work always comes to an end. -/
theorem eases_iff {known first second : List (Entry Mark)} {count : Nat} {entry : Entry Mark} {question : Question}
    (over : Over subject (known ++ first ++ second) count question ∧ Over subject (known ++ second) count question) :
    Eases subject known first second entry question ↔ Easier subject known first second count entry question := by
  simp only [Eases, Easier, mem_practice subject over.1, mem_practice subject over.2]

theorem helps_iff {known first second : List (Entry Mark)} {weights : Weights Question} {count : Nat} (masters : Masters subject (known ++ first) second count weights)
    (over : ∀ pair ∈ weights, Over subject (known ++ first ++ second) count pair.1 ∧ Over subject (known ++ second) count pair.1) :
    Helps subject known first second weights ↔ ∃ entry ∈ second, ∃ pair ∈ weights, Easier subject known first second count entry pair.1 :=
  ⟨fun ⟨_, entry, member, pair, there, eases⟩ => ⟨entry, member, pair, there, (eases_iff subject (over pair there)).mp eases⟩,
    fun ⟨entry, member, pair, there, eases⟩ => ⟨⟨count, masters⟩, entry, member, pair, there, (eases_iff subject (over pair there)).mpr eases⟩⟩

end Search

/-! Showing that A doesn't help. -/

section Useless

variable (subject : Subject Mark Question)

/-- A doesn't help when nothing that B teaches gets easier to practise on any of its questions. -/
theorem not_helps_of {known first second : List (Entry Mark)} {weights : Weights Question} (none_ : ∀ pair ∈ weights, ∀ entry ∈ second, ¬ Eases subject known first second entry pair.1) :
    ¬ Helps subject known first second weights := fun ⟨_, entry, member, pair, there, eases⟩ => none_ pair there entry member eases

/-- The effort, worked out from what can come up in this question. -/
def effortWithin (final : Question → Page Mark) (all new : List (Entry Mark)) (question : Question) (way : List (Move Mark)) : Nat :=
  let moments := timeline (few subject final all question) (few subject final new question) [] (subject.start question) way
  (moments.map (·.busy)).sum + (new.map fun entry => charge (few subject final new question) entry moments).sum

theorem effort_few {known skill new : List (Entry Mark)} {weights : Weights Question} {final : Question → Page Mark} (marks : Known subject (known ++ skill) weights final)
    {pair : Question × Rat} (member : pair ∈ weights) {way : List (Move Mark)} (can : Way (known ++ skill) (subject.start pair.1) way) :
    effort (known ++ skill) new (subject.start pair.1) way = effortWithin subject final (known ++ skill) new pair.1 way := by
  unfold effort effortWithin
  rw [List.map_congr_left fun entry _ => charge_few_eq marks entry member can, timeline_few marks member can]

/-- For one question, it is enough to look at what can come up in it. Nothing gets easier if there is a way without A for every way with it, with
the same thing to practise and no more effort. -/
theorem not_eases_few {known first second : List (Entry Mark)} {count : Nat} {final : Question → Page Mark} {question : Question}
    (with_ : Checked subject (known ++ first) second count final question) (without : Checked subject known second count final question)
    (none_ : ∀ entry ∈ few subject final second question, ∀ way ∈ waysWith subject (few subject final (known ++ first ++ second) question) entry count question,
      ∃ other ∈ waysWith subject (few subject final (known ++ second) question) entry count question,
        effortWithin subject final (known ++ second) (fresh known second) question other.1 ≤ effortWithin subject final (known ++ first ++ second) (fresh (known ++ first) second) question way.1)
    {entry : Entry Mark} (taught : entry ∈ second) : ¬ Eases subject known first second entry question := by
  have one : ∀ pair ∈ [(question, (1 : Rat))], pair.1 = question := by simp
  have marks : Known subject (known ++ first ++ second) [(question, 1)] final := .of subject fun pair there => (one pair there).symm ▸ with_
  have marks' : Known subject (known ++ second) [(question, 1)] final := .of subject fun pair there => (one pair there).symm ▸ without
  have here := List.mem_singleton_self (question, (1 : Rat))
  have inside := stays_start subject with_.start
  have ends := (ends_within with_.closed _ _ inside).mpr with_.ends
  have ends' := (ends_within without.closed _ _ (stays_start subject without.start)).mpr without.ends
  rintro ⟨way, does, less⟩
  obtain ⟨item, there, rfl⟩ := List.mem_map.mp (mem_ways_of ends does.can does.over)
  obtain ⟨other, there', least⟩ := none_ entry (List.mem_filter.mpr ⟨taught, canCome_of_comes with_.closed inside does.can does.up⟩) item (by
    rw [← waysWith_few marks here]; exact List.mem_filter.mpr ⟨there, does.up⟩)
  have does' := practises_of_ways subject ends' (by rw [← waysWith_few marks' here] at there'; exact there')
  have := less _ does'
  rw [effort_few subject marks here does.can, effort_few subject marks' here does'.can] at this
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this least)

end Useless

/-! If A changes nothing in what the learner can do on B's questions, it doesn't help. -/

section Unused

variable {subject : Subject Mark Question} {fine : Question → Work Mark → Prop} {one other : List (Entry Mark)} {question : Question}

theorem fine_finish {all : List (Entry Mark)} {fine : Work Mark → Prop} (stays : ∀ work, fine work → ∀ move ∈ choices all work, fine (work.after move.act)) :
    ∀ {way : List (Move Mark)} {work : Work Mark}, fine work → Way all work way → fine (finish work way)
  | [], _, here, _ => here
  | move :: _, work, here, can => fine_finish (work := work.after move.act) stays (stays _ here _ can.1) can.2

theorem way_alike {fine : Work Mark → Prop} (limits_ : limits one = limits other) (same : ∀ work, fine work → moves (rules one) work = moves (rules other) work)
    (stays : ∀ work, fine work → ∀ move ∈ choices one work, fine (work.after move.act)) : ∀ {way : List (Move Mark)} {work : Work Mark}, fine work →
      (Way one work way ↔ Way other work way)
  | [], _, _ => Iff.rfl
  | move :: later, work, here => by
    unfold Way
    rw [← choices_alike limits_ same here]
    exact and_congr_right fun can => way_alike limits_ same stays (stays _ here _ can)

theorem practises_alike {fine : Work Mark → Prop} (limits_ : limits one = limits other) (same : ∀ work, fine work → moves (rules one) work = moves (rules other) work)
    (stays : ∀ work, fine work → ∀ move ∈ choices one work, fine (work.after move.act)) (start : fine (subject.start question)) {entry : Entry Mark} {way : List (Move Mark)} :
    Practises subject one entry question way ↔ Practises subject other entry question way := by
  have ways_ := way_alike limits_ same stays start (way := way)
  constructor
  · rintro ⟨can, over, right, up⟩
    exact ⟨ways_.mp can, by rw [← choices_alike limits_ same (fine_finish stays start can)]; exact over, right, by rw [← comes_alike same stays entry start can]; exact up⟩
  · rintro ⟨can, over, right, up⟩
    have can := ways_.mpr can
    exact ⟨can, by rw [choices_alike limits_ same (fine_finish stays start can)]; exact over, right, by rw [comes_alike same stays entry start can]; exact up⟩

theorem effort_alike {fine : Work Mark → Prop} (limits_ : limits one = limits other) (same : ∀ work, fine work → moves (rules one) work = moves (rules other) work)
    (stays : ∀ work, fine work → ∀ move ∈ choices one work, fine (work.after move.act)) {new : List (Entry Mark)} {work : Work Mark} (start : fine work)
    {way : List (Move Mark)} (can : Way one work way) : effort one new work way = effort other new work way := by
  unfold effort; rw [timeline_alike limits_ same stays start can]

/-- When the learner has the same moves with A as without it, whatever they do, A doesn't ease anything. -/
theorem not_eases_alike {fine : Work Mark → Prop} {known first second : List (Entry Mark)} (limits_ : limits (known ++ first ++ second) = limits (known ++ second))
    (same : ∀ work, fine work → moves (rules (known ++ first ++ second)) work = moves (rules (known ++ second)) work)
    (stays : ∀ work, fine work → ∀ move ∈ choices (known ++ first ++ second) work, fine (work.after move.act)) (start : fine (subject.start question))
    (new : fresh (known ++ first) second = fresh known second) (entry : Entry Mark) : ¬ Eases subject known first second entry question := by
  rintro ⟨way, does, less⟩
  have := less way ((practises_alike limits_ same stays start).mp does)
  rw [new, effort_alike limits_ same stays start does.can] at this
  exact Nat.lt_irrefl _ this

end Unused

#print axioms Helps.of_missing
#print axioms Helps.of_limit
#print axioms helps_iff
#print axioms not_eases_few
#print axioms not_eases_alike

end Ink
