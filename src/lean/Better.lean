import Learner
import Sheets

/-! Draft: what it takes to learn the skills of a mastery DAG, and when one DAG is better than another.

A rule is easy to learn when there is little to think about while using it. The learner looks at each square that its cue goes through. If another
rule of the same skill wrote what they see there, that rule isn't mastered yet either, and what it looked at is still on their mind. If a mastered rule wrote it, or
if it was printed, it is just a mark.

Who wrote a mark depends on the page. Nobody picks the pages. The least that a rule takes is for a page where no new rule wrote anything that the learner looks at. The
most is for a page where the new rule with the longest cue that can write such a mark did, for each thing that the learner looks at. `Step.fills` shows that no
work on any page goes beyond that. So both can be read off the rules, for problems of any size.

A DAG is judged by three things. Its effort adds up all that is new, with the least and the most that each takes. Its load is the most that anything new
takes, and the most that the learner thinks about at any step of a problem later. Its work is what the learner thinks about while doing a problem of the tasks with everything mastered. -/

set_option autoImplicit false

namespace Ink

open Mastery

section Learning

variable {Mark : Type} [DecidableEq Mark]

/-- Something that a learner looks for, on the page or in mind, or something that they put there. -/
structure Item (Mark : Type) where
  held : Bool
  sign : Sign Mark

/-- These can stand for the same mark. -/
def Sign.agrees : Sign Mark → Sign Mark → Bool
  | .mark one, .mark other => one = other
  | _, _ => true

def Doing.leaves : Doing Mark → Item Mark
  | .write _ sign => ⟨false, sign⟩
  | .hold sign => ⟨true, sign⟩

/-- The marks that the learner looks for. A blank isn't one, because nobody wrote it. -/
def Entry.items : Entry Mark → List (Item Mark)
  | .step rule => rule.sees.filterMap (fun look => look.2.map (⟨false, ·⟩)) ++ rule.recalls.map (⟨true, ·.1⟩)
  | .limit this => this.sees.filterMap fun look => look.2.map (⟨false, ·⟩)

/-- What is looked for here can be what this rule left. -/
def Entry.fills (writer : Entry Mark) (item : Item Mark) : Bool := match writer with
  | .step rule => rule.does.leaves.held == item.held && rule.does.leaves.sign.agrees item.sign
  | .limit _ => false

/-- What something new takes at the least: 1 for each thing to look at, and 1 for the mark that a rule leaves. -/
def Entry.least (entry : Entry Mark) : Nat := entry.parts + match entry with | .step _ => 1 | .limit _ => 0

/-- What the learner looked at for the new rule that wrote this, for the one with the longest cue. -/
def longest (new : List (Entry Mark)) (entry : Entry Mark) (item : Item Mark) : Nat :=
  ((new.filter fun writer => writer ≠ entry ∧ writer.fills item).map Entry.parts).foldr max 0

/-- What something new takes at the most, while all of this is new. -/
def Entry.most (new : List (Entry Mark)) (entry : Entry Mark) : Nat := entry.least + (entry.items.map (longest new entry)).sum

/-- What a skill teaches that wasn't known before. -/
def fresh (known part : List (Entry Mark)) : List (Entry Mark) := part.eraseDups.filter (· ∉ known)

/-- What it takes to learn a skill at the least. -/
def least (known part : List (Entry Mark)) : Nat := ((fresh known part).map Entry.least).sum

/-- And at the most. -/
def most (known part : List (Entry Mark)) : Nat := ((fresh known part).map (Entry.most (fresh known part))).sum

/-- The most that the learner has to think about at once while learning it. -/
def load (known part : List (Entry Mark)) : Nat := ((fresh known part).map (Entry.most (fresh known part))).foldr max 0

/-! Why this is enough for every page. -/

omit [DecidableEq Mark] in
theorem Sign.agrees_of [DecidableEq Mark] {writes seen : Sign Mark} {made names after : Names Mark} {mark : Mark} (wrote : writes.value made = some mark)
    (reads : seen.read names mark = some after) : writes.agrees seen = true := by
  cases writes with
  | name _ => rfl
  | mark one =>
    cases seen with
    | name _ => rfl
    | mark other =>
      cases wrote
      simp only [Sign.read] at reads
      split at reads
      · rename_i same; simp [Sign.agrees, same]
      · cases reads

/-- What the learner sees when they use a rule: for each square with something to look for, that mark is there. -/
theorem looks_reads {page : Page Mark} {place : Site} : ∀ {sees : List (Path × Option (Sign Mark))} {names last : Names Mark}, looks page place sees names = some last →
    ∀ look ∈ sees, ∀ sign, look.2 = some sign → ∃ mark names after, look.1.mark page place = some mark ∧ sign.read names mark = some after
  | (way, sign) :: rest, names, last, found, look, member, sign', is => by
    unfold looks at found
    split at found
    · rcases List.mem_cons.mp member with rfl | member
      · cases is
      · exact looks_reads found look member sign' is
    · rename_i sign seen here
      obtain ⟨names', reads, found⟩ := Option.bind_eq_some_iff.mp found
      rcases List.mem_cons.mp member with rfl | member
      · cases is; exact ⟨seen, names, names', here, reads⟩
      · exact looks_reads found look member sign' is
    · cases found

/-- Whatever page the learner works on: if one rule wrote a mark, and another rule is used where the learner sees that mark, then the first is counted among the rules that
can have written it. -/
theorem Step.fills {writer rule : Step Mark} {before now : Work Mark} {act : Act Mark} {written place : Site} {mark : Mark} (acts : act ∈ writer.acts before)
    (wrote : act.done = .written written mark) (used : rule.fits now place ≠ []) {look : Path × Option (Sign Mark)} (member : look ∈ rule.sees) {sign : Sign Mark}
    (is : look.2 = some sign) (sees : look.1.mark now.page place = some mark) :
    (⟨false, sign⟩ : Item Mark) ∈ (Entry.step rule).items ∧ (Entry.step writer).fills ⟨false, sign⟩ = true := by
  refine ⟨List.mem_append.mpr (.inl (List.mem_filterMap.mpr ⟨look, member, by simp [is]⟩)), ?_⟩
  obtain ⟨_, _, can⟩ := List.mem_flatMap.mp acts
  obtain ⟨found, _, can⟩ := List.mem_filterMap.mp can
  obtain ⟨done, does, rfl⟩ := Option.map_eq_some_iff.mp can
  unfold Step.fits at used
  split at used
  · exact absurd rfl used
  · rename_i names seen
    obtain ⟨other, _, _, here, reads⟩ := looks_reads seen look member sign is
    obtain rfl : mark = other := by rw [sees] at here; exact Option.some.inj here
    cases doing : writer.does with
    | write way sign' =>
      rw [doing] at does
      obtain ⟨made, value, does⟩ := Option.bind_eq_some_iff.mp does
      split at does
      · cases does; cases wrote
        simp [Entry.fills, doing, Doing.leaves, Sign.agrees_of value reads]
      · cases does
    | hold sign' =>
      rw [doing] at does
      obtain ⟨made, value, does⟩ := Option.bind_eq_some_iff.mp does
      split at does
      · cases does
      · cases does; cases wrote

/-! What splitting a skill does. -/

theorem max_le {limit : Nat} : ∀ {all : List Nat}, all.foldr max 0 ≤ limit ↔ ∀ value ∈ all, value ≤ limit
  | [] => by simp
  | first :: rest => by simp only [List.foldr_cons, Nat.max_le, max_le, List.forall_mem_cons]

theorem le_max {value : Nat} {all : List Nat} (member : value ∈ all) : value ≤ all.foldr max 0 := max_le.mp (Nat.le_refl _) value member

theorem sum_le {Thing : Type} {one other : Thing → Nat} : ∀ {all : List Thing}, (∀ thing ∈ all, one thing ≤ other thing) → (all.map one).sum ≤ (all.map other).sum
  | [], _ => Nat.le_refl _
  | _ :: _, less => Nat.add_le_add (less _ (.head _)) (sum_le fun thing member => less thing (.tail _ member))

theorem sum_lt {Thing : Type} {one other : Thing → Nat} : ∀ {all : List Thing}, (∀ thing ∈ all, one thing ≤ other thing) → (∃ thing ∈ all, one thing < other thing) →
    (all.map one).sum < (all.map other).sum
  | [], _, ⟨_, member, _⟩ => by cases member
  | first :: rest, less, ⟨thing, member, more⟩ => by
    have rest_ := fun thing member => less thing (List.mem_cons_of_mem first member)
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.add_lt_add_of_lt_of_le more (sum_le rest_)
    · exact Nat.add_lt_add_of_le_of_lt (less _ (.head _)) (sum_lt rest_ ⟨thing, member, more⟩)

theorem max_perm {one other : List Nat} (same : one.Perm other) : one.foldr max 0 = other.foldr max 0 :=
  Nat.le_antisymm (max_le.mpr fun _ member => le_max (same.mem_iff.mp member)) (max_le.mpr fun _ member => le_max (same.mem_iff.mpr member))

theorem mem_fresh {known part : List (Entry Mark)} {entry : Entry Mark} : entry ∈ fresh known part ↔ entry ∈ part ∧ entry ∉ known := by
  simp [fresh, List.mem_eraseDups]

theorem fresh_nodup (known part : List (Entry Mark)) : (fresh known part).Nodup := (nodup_eraseDups _).filter _

theorem longest_mono {new more : List (Entry Mark)} (sub : ∀ entry ∈ new, entry ∈ more) (entry : Entry Mark) (item : Item Mark) : longest new entry item ≤ longest more entry item := by
  refine max_le.mpr fun value member => le_max ?_
  obtain ⟨writer, inside, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨writer, List.mem_filter.mpr ⟨sub _ (List.mem_filter.mp inside).1, (List.mem_filter.mp inside).2⟩, rfl⟩

theorem most_mono {new more : List (Entry Mark)} (sub : ∀ entry ∈ new, entry ∈ more) (entry : Entry Mark) : entry.most new ≤ entry.most more :=
  Nat.add_le_add_left (sum_le fun item _ => longest_mono sub entry item) _

theorem most_same {one other : List (Entry Mark)} (same : ∀ entry, entry ∈ one ↔ entry ∈ other) (entry : Entry Mark) : entry.most one = entry.most other :=
  Nat.le_antisymm (most_mono (fun _ => (same _).mp) entry) (most_mono (fun _ => (same _).mpr) entry)

section Known

variable {known known' part part' : List (Entry Mark)} (same : ∀ entry, entry ∈ fresh known part ↔ entry ∈ fresh known' part')
include same

theorem fresh_perm : (fresh known part).Perm (fresh known' part') := (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (fresh_nodup _ _)).mpr same

/-! Only what is new matters: neither its order, nor how often it is listed, nor what else is known. -/

theorem least_same : least known part = least known' part' := ((fresh_perm same).map _).sum_nat

theorem most_new : (fresh known part).map (Entry.most (fresh known part)) = (fresh known part).map (Entry.most (fresh known' part')) :=
  List.map_congr_left fun entry _ => most_same same entry

theorem mosts_same : most known part = most known' part' := by unfold most; rw [most_new same]; exact ((fresh_perm same).map _).sum_nat

theorem load_same : load known part = load known' part' := by unfold load; rw [most_new same]; exact max_perm ((fresh_perm same).map _)

end Known

section Split

variable (known first second : List (Entry Mark))

theorem fresh_split : (fresh known (first ++ second)).Perm (fresh known first ++ fresh (known ++ first) second) := by
  refine (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (List.nodup_append.mpr ⟨fresh_nodup _ _, fresh_nodup _ _, ?_⟩)).mpr fun entry => ?_
  · rintro one here _ there rfl
    exact (mem_fresh.mp there).2 (List.mem_append.mpr (.inr (mem_fresh.mp here).1))
  · simp only [List.mem_append, mem_fresh]
    by_cases inside : entry ∈ first <;> simp [inside]

/-- Teaching a skill in two parts takes as much at the least. -/
theorem least_split : least known (first ++ second) = least known first + least (known ++ first) second := by
  unfold least; rw [((fresh_split known first second).map _).sum_nat, List.map_append, List.sum_append]

theorem new_first : ∀ entry ∈ fresh known first, entry ∈ fresh known (first ++ second) := fun _ member =>
  (fresh_split known first second).mem_iff.mpr (List.mem_append.mpr (.inl member))

theorem new_second : ∀ entry ∈ fresh (known ++ first) second, entry ∈ fresh known (first ++ second) := fun _ member =>
  (fresh_split known first second).mem_iff.mpr (List.mem_append.mpr (.inr member))

theorem most_both : most known (first ++ second) = ((fresh known first).map (Entry.most (fresh known (first ++ second)))).sum +
    ((fresh (known ++ first) second).map (Entry.most (fresh known (first ++ second)))).sum := by
  unfold most; rw [((fresh_split known first second).map _).sum_nat, List.map_append, List.sum_append]

/-- It never takes more at the most. -/
theorem most_split : most known first + most (known ++ first) second ≤ most known (first ++ second) := by
  rw [most_both]
  exact Nat.add_le_add (sum_le fun entry _ => most_mono (new_first known first second) entry) (sum_le fun entry _ => most_mono (new_second known first second) entry)

/-- The load never gets higher. -/
theorem load_split : max (load known first) (load (known ++ first) second) ≤ load known (first ++ second) := by
  refine Nat.max_le.mpr ⟨?_, ?_⟩ <;> refine max_le.mpr fun value member => ?_ <;> obtain ⟨entry, there, rfl⟩ := List.mem_map.mp member
  · exact Nat.le_trans (most_mono (new_first known first second) entry) (le_max (List.mem_map.mpr ⟨entry, new_first known first second entry there, rfl⟩))
  · exact Nat.le_trans (most_mono (new_second known first second) entry) (le_max (List.mem_map.mpr ⟨entry, new_second known first second entry there, rfl⟩))

variable {known first second}

/-- It takes less at the most if a rule of the second part goes by something that a rule of the first part writes, and no rule of the second part with as long a cue
writes such a mark. So the second part builds on the first. -/
theorem most_builds {entry writer : Entry Mark} {item : Item Mark} (there : entry ∈ fresh (known ++ first) second) (looks_ : item ∈ entry.items)
    (writes : writer ∈ fresh known first) (fills : writer.fills item) (longer : longest (fresh (known ++ first) second) entry item < writer.parts) :
    most known first + most (known ++ first) second < most known (first ++ second) := by
  rw [most_both]
  refine Nat.add_lt_add_of_le_of_lt (sum_le fun entry _ => most_mono (new_first known first second) entry)
    (sum_lt (fun entry _ => most_mono (new_second known first second) entry) ⟨entry, there, Nat.add_lt_add_left
      (sum_lt (fun item _ => longest_mono (new_second known first second) entry item) ⟨item, looks_, Nat.lt_of_lt_of_le longer (le_max ?_)⟩) _⟩)
  refine List.mem_map.mpr ⟨writer, List.mem_filter.mpr ⟨new_first known first second _ writes, ?_⟩, rfl⟩
  have : writer ≠ entry := fun same => (mem_fresh.mp there).2 (List.mem_append.mpr (.inr (same ▸ (mem_fresh.mp writes).1)))
  simp [this, fills]

/-- If neither part goes by anything that the other writes, teaching them together or apart takes the same. -/
theorem split_apart (one : ∀ writer ∈ fresh known first, ∀ entry ∈ fresh (known ++ first) second, ∀ item ∈ entry.items, writer.fills item = false)
    (other : ∀ writer ∈ fresh (known ++ first) second, ∀ entry ∈ fresh known first, ∀ item ∈ entry.items, writer.fills item = false) :
    most known (first ++ second) = most known first + most (known ++ first) second ∧ load known (first ++ second) = max (load known first) (load (known ++ first) second) := by
  have same : ∀ {part : List (Entry Mark)} {entry : Entry Mark}, (∀ writer ∈ fresh known (first ++ second), writer ∈ part ∨ ∀ item ∈ entry.items, writer.fills item = false) →
      (∀ writer ∈ part, writer ∈ fresh known (first ++ second)) → entry.most (fresh known (first ++ second)) = entry.most part := by
    intro part entry only sub
    refine Nat.le_antisymm (Nat.add_le_add_left (sum_le fun item there => max_le.mpr fun value member => ?_) _) (most_mono sub entry)
    obtain ⟨writer, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, fits⟩ := List.mem_filter.mp inside
    rcases only writer inside with here | none_
    · exact le_max (List.mem_map.mpr ⟨writer, List.mem_filter.mpr ⟨here, fits⟩, rfl⟩)
    · simp [none_ item there] at fits
  have split := fun writer member => List.mem_append.mp ((fresh_split known first second).mem_iff.mp (show writer ∈ fresh known (first ++ second) from member))
  have first_ : (fresh known first).map (Entry.most (fresh known (first ++ second))) = (fresh known first).map (Entry.most (fresh known first)) :=
    List.map_congr_left fun entry there => same (fun writer member => (split writer member).imp id fun here => other writer here entry there) (new_first known first second)
  have second_ : (fresh (known ++ first) second).map (Entry.most (fresh known (first ++ second))) = (fresh (known ++ first) second).map (Entry.most (fresh (known ++ first) second)) :=
    List.map_congr_left fun entry there => same (fun writer member => (split writer member).symm.imp id fun here => one writer here entry there) (new_second known first second)
  refine ⟨by rw [most_both, first_, second_]; rfl, Nat.le_antisymm ?_ (load_split known first second)⟩
  refine max_le.mpr fun value member => ?_
  rw [((fresh_split known first second).map _).mem_iff, List.map_append, List.mem_append, first_, second_] at member
  exact member.elim (fun here => Nat.le_trans (le_max here) (Nat.le_max_left _ _)) fun here => Nat.le_trans (le_max here) (Nat.le_max_right _ _)

end Split

end Learning

/-! Whole DAGs. -/

section Whole

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}
  (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What it takes to learn a DAG at the least, skill by skill, each with everything that comes before it already mastered. -/
def leastEffort : Nat := (course.dag.vertices.map fun skill => least (known course skill) (course.part skill)).sum

/-- And at the most. -/
def mostEffort : Nat := (course.dag.vertices.map fun skill => most (known course skill) (course.part skill)).sum

/-- The most that the learner has to think about at once while learning any of it. -/
def highestLoad : Nat := (course.dag.vertices.map fun skill => load (known course skill) (course.part skill)).foldr max 0

/-- With everything mastered, doing this question takes at most this much, whatever the learner chooses: what they think about, added up over the steps. -/
def WorkWithin (question : Question) (limit : Nat) : Prop :=
  ∀ way, Way (everything course) (subject.start question) way → (busys (everything course) (subject.start question) way).sum ≤ limit

/-- With everything mastered, the learner never has to think about more than this at once while doing this question, whatever they choose. -/
def LoadWithin (question : Question) (limit : Nat) : Prop :=
  ∀ way, Way (everything course) (subject.start question) way → ∀ busy ∈ busys (everything course) (subject.start question) way, busy ≤ limit

end Whole

/-- What a skill takes depends only on the skill and what comes before it in the DAG. -/
theorem learning_local {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}
    {one other : Course (learner subject tasks) Skill} [∀ first second, Decidable (one.dag.before first second)] [∀ first second, Decidable (other.dag.before first second)] {skill : Skill}
    (alike : SkillDAG.AlikeUpTo skill one.toSkillDAG other.toSkillDAG) :
    least (known one skill) (one.part skill) = least (known other skill) (other.part skill) ∧ most (known one skill) (one.part skill) = most (known other skill) (other.part skill) ∧
      load (known one skill) (one.part skill) = load (known other skill) (other.part skill) := by
  have before : ∀ earlier, one.dag.before earlier skill ↔ other.dag.before earlier skill := fun earlier => alike.before earlier skill (.inl rfl)
  have same : ∀ entry, entry ∈ fresh (known one skill) (one.part skill) ↔ entry ∈ fresh (known other skill) (other.part skill) := by
    intro entry
    simp only [mem_fresh, known, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    rw [alike.part skill (.inl rfl)]
    refine and_congr_right fun _ => not_congr (exists_congr fun earlier => ⟨fun ⟨⟨_, here⟩, there⟩ => ?_, fun ⟨⟨_, here⟩, there⟩ => ?_⟩)
    · exact ⟨⟨(other.dag.ends _ _ ((before _).mp here)).1, (before _).mp here⟩, alike.part earlier (.inr here) ▸ there⟩
    · have here := (before _).mpr here
      exact ⟨⟨(one.dag.ends _ _ here).1, here⟩, (alike.part earlier (.inr here)).symm ▸ there⟩
  exact ⟨least_same same, mosts_same same, load_same same⟩

/-! A skill can only be learned if its rules can come up when its turn comes. A mark that no question shows and that nobody could have written yet can't be
looked at. Someone who can't add yet never sees the total that column addition goes by, so columns can't come before sums there. An author who wants to print such a mark for the
learner has to ask for it in a task. -/

section Turn

variable {Mark : Type}

/-- The marks that can come up on a page: those that questions show, and those that some rule writes when it goes by marks that can come up. A rule that copies marks brings no new ones. -/
inductive ComesUp (shown : Mark → Prop) (all : List (Entry Mark)) : Mark → Prop where
  | shown {mark} (there : shown mark) : ComesUp shown all mark
  | written {rule mark} (member : .step rule ∈ all) (goes : ∀ item ∈ (Entry.step rule).items, ∀ other, item.sign = .mark other → ComesUp shown all other)
      (leaves : rule.does.leaves.sign = .mark mark) : ComesUp shown all mark

/-- The learner can meet all that this goes by. For a limit, they also need to know its rule. -/
def Entry.Ready (shown : Mark → Prop) (all : List (Entry Mark)) (entry : Entry Mark) : Prop :=
  (∀ item ∈ entry.items, ∀ mark, item.sign = .mark mark → ComesUp shown all mark) ∧ ∀ this, entry = .limit this → .step this.rule ∈ all

/-- A mark that some question of the tasks shows. -/
def Shown {Tag Question : Type} [DecidableEq Mark] (subject : Subject Mark Question) (tasks : Tag → Question → Prop) (mark : Mark) : Prop :=
  ∃ tag question site, tasks tag question ∧ (subject.page question).at site = some mark

end Turn

/-- Every skill can be learned when its turn comes: with what comes before it and the skill itself, everything that it teaches can come up. -/
def Learnable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop} (course : Course (learner subject tasks) Skill)
    [∀ first second, Decidable (course.dag.before first second)] : Prop :=
  ∀ skill ∈ course.dag.vertices, ∀ entry ∈ course.part skill, entry.Ready (Shown subject tasks) (known course skill ++ course.part skill)

section Comparing

open Contracts

variable {Tag : Type} {Input Output : Tag → Type}

/-- A DAG for these tasks, with its own notation, its own marks for the work, and its own skills. -/
structure Plan (tasks : ∀ tag, Task (Input tag) (Output tag)) (content : Content Input Output) where
  {Mark Question Skill : Type}
  [marks : DecidableEq Mark]
  {subject : Subject Mark Question}
  {asked : Tag → Question → Prop}
  course : Course (learner subject asked) Skill
  [order : ∀ first second, Decidable (course.dag.before first second)]
  covers : Covers tasks content course
  learnable : Learnable course

attribute [instance] Plan.marks Plan.order

variable {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}

/-- The question that asks this problem, written with just enough room. -/
def Plan.question (plan : Plan tasks content) (tag : Tag) (input : Input tag) : plan.Question := plan.covers.asks.ask tag input _ (roomFor_fits plan.covers.asks.style _)

/-- It takes no more to learn this DAG than the other one, neither at the least nor at the most. The load is no higher, neither while learning nor in any problem of the
tasks later. And no problem takes more work. -/
structure NoWorse (one other : Plan tasks content) : Prop where
  least : leastEffort one.course ≤ leastEffort other.course
  most : mostEffort one.course ≤ mostEffort other.course
  load : highestLoad one.course ≤ highestLoad other.course
  doing : ∀ tag input limit, LoadWithin other.course (other.question tag input) limit → LoadWithin one.course (one.question tag input) limit
  work : ∀ tag input limit, WorkWithin other.course (other.question tag input) limit → WorkWithin one.course (one.question tag input) limit

/-- No worse in anything, and better in something. If each of two DAGs is better in something, neither is better than the other. -/
def Better (one other : Plan tasks content) : Prop := NoWorse one other ∧ ¬ NoWorse other one

theorem NoWorse.refl (plan : Plan tasks content) : NoWorse plan plan := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans {one two three : Plan tasks content} (first : NoWorse one two) (second : NoWorse two three) : NoWorse one three :=
  ⟨Nat.le_trans first.least second.least, Nat.le_trans first.most second.most, Nat.le_trans first.load second.load,
    fun tag input limit within => first.doing tag input limit (second.doing tag input limit within),
    fun tag input limit within => first.work tag input limit (second.work tag input limit within)⟩

/-- Improvements add up, so a DAG can be improved step by step and never ends up where it was. -/
theorem Better.trans {one two three : Plan tasks content} (first : Better one two) (second : Better two three) : Better one three :=
  ⟨first.1.trans second.1, fun back => first.2 (second.1.trans back)⟩

theorem Better.irrefl (plan : Plan tasks content) : ¬ Better plan plan := fun better => better.2 better.1

end Comparing

/-- And they have the same load while doing a question. -/
theorem doing_same {Tag Skill Skill' Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop} {one : Course (learner subject tasks) Skill}
    {other : Course (learner subject tasks) Skill'} (same : ∀ entry, entry ∈ everything one ↔ entry ∈ everything other) {question : Question} {limit : Nat}
    (within : LoadWithin other question limit) : LoadWithin one question limit := fun way can => by
  rw [busys_same same]; exact within way (way_same same can)

/-- DAGs that teach the same rules and limits take the same work. -/
theorem work_same {Tag Skill Skill' Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop} {one : Course (learner subject tasks) Skill}
    {other : Course (learner subject tasks) Skill'} (same : ∀ entry, entry ∈ everything one ↔ entry ∈ everything other) {question : Question} {limit : Nat}
    (within : WorkWithin other question limit) : WorkWithin one question limit := fun way can => by
  rw [busys_same same]; exact within way (way_same same can)

end Ink
