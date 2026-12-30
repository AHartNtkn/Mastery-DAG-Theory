import Sheets

/-! Draft: what it takes to learn the skills of a mastery DAG, and when one DAG is better than another.

A rule or limit is new in a skill if nothing before the skill in the DAG teaches it. Everything new counts once in each skill where it is new, and takes two things:

- Using it takes its time × its load. The time is 1 for each square that the learner looks at or mark that they recall, and 1 more. The load is 1 for each
  mark that they go by, on the page or recalled, and 1 more. A limit has 1 more in both, for the rule that is held back.
- Finding it takes 1 for each other new thing in the same skill. What is mastered comes to mind by itself. What is new doesn't, so the learner has to tell which of the new things applies.

The effort of a DAG is the sum of all this, and its load is the highest load of anything new in it. No problems, practice or tasks come into it, and nothing that an author declares.

That finding takes exactly 1 for each other new thing is a choice. It could be any amount that never falls when there is more to choose from. So a DAG is no worse than another in
effort only if it takes no more for every such amount.

Marks that are merely held in mind while something new is used don't count here, on purpose. How much a way of working holds in mind is what it takes to carry it out, and `busy` counts it there.

A DAG is judged by its effort and its load, and by what the learner thinks about in each problem of the tasks once everything is mastered. -/

set_option autoImplicit false

namespace Ink

open Mastery

section Learning

variable {Mark : Type} [DecidableEq Mark]

/-- This way goes to a mark, or stays at the start. -/
def Path.lands (path : Path) : Bool := match path.getLast? with
  | none | some (.next _) | some (.last _) => true
  | some (.beside _ _) => false

/-- The squares that a rule goes to on the page, besides those that it looks at. -/
def Doing.ways : Doing Mark → List Path
  | .write way _ => [way]
  | .hold _ => []

/-- The squares that the learner goes through for a rule. -/
def Step.passed (rule : Step Mark) : List Path := (rule.sees.map (·.1) ++ rule.does.ways).flatMap prefixes

/-- What the rule looks for at this square. -/
def Step.sought (rule : Step Mark) (way : Path) : List (Sign Mark) := rule.sees.filterMap fun look => if look.1 = way then look.2 else none

/-- The squares with a mark that the learner goes by: one that they look for, or one that they only start at or go to. Getting somewhere by a mark depends on it as much as looking for it does. -/
def Step.goesBy (rule : Step Mark) : List Path := rule.passed.eraseDups.filter fun way => way.lands || rule.sought way ≠ []

/-- To learn where not to use a rule, the learner has to notice that the rule has come to mind. That is one more thing, besides what is on the page. -/
def Entry.stopped : Entry Mark → Nat | .step _ => 0 | .limit _ => 1

/-- How long using something new takes: 1 for each thing to look at or recall, 1 for a rule that is held back, and 1 for the mark that a rule leaves, or for not leaving it. -/
def Entry.time (entry : Entry Mark) : Nat := entry.parts + entry.stopped + 1

/-- What the learner has to think about at the moment of using something new: the act, and each mark that they go by, on the page or in mind, and a rule that
is held back. -/
def Entry.load (entry : Entry Mark) : Nat := 1 + entry.case.goesBy.length + entry.case.recalls.length + entry.stopped

/-- What using something new takes: its load, for as long as it takes. -/
def Entry.use (entry : Entry Mark) : Nat := entry.time * entry.load

/-- What a skill teaches that wasn't known before. -/
def fresh (known part : List (Entry Mark)) : List (Entry Mark) := part.eraseDups.filter (· ∉ known)

/-- How much it can take to find something new among this many other new things: nothing if there is nothing else, and never less if there is more. -/
structure Finding (finding : Nat → Nat) : Prop where
  alone : finding 0 = 0
  grows : ∀ {fewer more}, fewer ≤ more → finding fewer ≤ finding more

/-- Finding each of this many new things among the others. -/
def search (finding : Nat → Nat) (count : Nat) : Nat := count * finding (count - 1)

/-- What a skill takes: using everything new in it, and finding it. Finding takes 1 for each other new thing, unless something else is said. -/
def effort (known part : List (Entry Mark)) (finding : Nat → Nat := id) : Nat := ((fresh known part).map Entry.use).sum + search finding (fresh known part).length

/-- The highest load of anything new in a skill. -/
def load (known part : List (Entry Mark)) : Nat := ((fresh known part).map Entry.load).foldr max 0

theorem finding_id : Finding id := ⟨rfl, id⟩

/-! Simple facts about lists. -/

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

theorem sum_reorder {Thing : Type} {value : Thing → Nat} {one other : List Thing} (same : one.Perm other) : (one.map value).sum = (other.map value).sum := (same.map value).sum_nat

theorem sum_sub {Thing : Type} [DecidableEq Thing] {value : Thing → Nat} {one other : List Thing} (once : one.Nodup) (once' : other.Nodup) (sub : ∀ thing ∈ one, thing ∈ other) :
    (one.map value).sum ≤ (other.map value).sum := by
  have : other.Perm (one ++ other.filter (· ∉ one)) := (List.perm_ext_iff_of_nodup once' (List.nodup_append.mpr ⟨once, once'.filter _, fun thing here _ there same => by
    subst same; simp [here] at there⟩)).mpr fun thing => by
      by_cases here : thing ∈ one <;> simp [here]; exact sub _ here
  rw [sum_reorder this, List.map_append, List.sum_append]; exact Nat.le_add_right _ _

theorem prefixes_trans : ∀ {long middle short : Path}, short ∈ prefixes middle → middle ∈ prefixes long → short ∈ prefixes long
  | [], _, _, there, here => by cases List.mem_singleton.mp here; exact there
  | goes :: rest, middle, short, there, here => by
    rcases List.mem_cons.mp here with rfl | here
    · cases List.mem_singleton.mp there; exact .head _
    · obtain ⟨other, inside, rfl⟩ := List.mem_map.mp here
      rcases List.mem_cons.mp there with rfl | there
      · exact .head _
      · obtain ⟨last, first, rfl⟩ := List.mem_map.mp there
        exact .tail _ (List.mem_map.mpr ⟨last, prefixes_trans first inside, rfl⟩)

theorem mem_fresh {known part : List (Entry Mark)} {entry : Entry Mark} : entry ∈ fresh known part ↔ entry ∈ part ∧ entry ∉ known := by
  simp [fresh, List.mem_eraseDups]

theorem fresh_nodup (known part : List (Entry Mark)) : (fresh known part).Nodup := (nodup_eraseDups _).filter _

theorem sum_ones {Thing : Type} (all : List Thing) : (all.map fun _ => 1).sum = all.length := by
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one]

omit [DecidableEq Mark] in
theorem use_pos (entry : Entry Mark) : 0 < entry.use := Nat.mul_pos (Nat.succ_pos _) (by unfold Entry.load; omega)

theorem search_grows {finding : Nat → Nat} (fine : Finding finding) {fewer more : Nat} (less : fewer ≤ more) : search finding fewer ≤ search finding more :=
  Nat.mul_le_mul less (fine.grows (Nat.sub_le_sub_right less 1))

/-- Finding things in two lots never takes more than finding them all in one. -/
theorem search_split {finding : Nat → Nat} (fine : Finding finding) (one other : Nat) : search finding one + search finding other ≤ search finding (one + other) := by
  unfold search
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (fine.grows (by omega))) (Nat.mul_le_mul_left _ (fine.grows (by omega)))

/-- With 1 for each other new thing, two lots take less if there is something in both. -/
theorem search_builds {one other : Nat} (some_ : 0 < one) (some' : 0 < other) : search id one + search id other < search id (one + other) := by
  obtain ⟨one, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt some_)
  obtain ⟨other, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt some')
  unfold search
  rw [Nat.add_mul]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left (by simp only [id]; omega) (by omega)) (Nat.mul_lt_mul_of_pos_left (by simp only [id]; omega) (by omega))

/-! Fewer and easier things take less. -/

/-- A skill takes no more than another if each new thing in it can be matched with a different new thing in the other that takes at least as much to use and has at least the same load. -/
theorem skill_fewer {known known' part part' : List (Entry Mark)} (match_ : Entry Mark → Entry Mark) (there : ∀ entry ∈ fresh known part, match_ entry ∈ fresh known' part')
    (apart : ((fresh known part).map match_).Nodup) (use : ∀ entry ∈ fresh known part, entry.use ≤ (match_ entry).use) (load_ : ∀ entry ∈ fresh known part, entry.load ≤ (match_ entry).load) :
    (∀ {finding}, Finding finding → effort known part finding ≤ effort known' part' finding) ∧ load known part ≤ load known' part' := by
  have once' : (fresh known' part').Nodup := fresh_nodup _ _
  have inside : ∀ entry ∈ (fresh known part).map match_, entry ∈ fresh known' part' := fun _ found => by
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp found; exact there entry member
  constructor
  · intro finding fine
    refine Nat.add_le_add ?_ (search_grows fine ?_)
    · refine Nat.le_trans (sum_le use) ?_
      have := sum_sub (value := Entry.use) apart once' inside
      rwa [List.map_map] at this
    · have := sum_sub (value := fun _ => 1) apart once' inside
      simpa only [sum_ones, List.length_map] using this
  · refine max_le.mpr fun _ found => ?_
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp found
    exact Nat.le_trans (load_ entry member) (le_max (List.mem_map.mpr ⟨_, there entry member, rfl⟩))

theorem skill_sub {known known' part part' : List (Entry Mark)} (sub : ∀ entry ∈ fresh known part, entry ∈ fresh known' part') :
    (∀ {finding}, Finding finding → effort known part finding ≤ effort known' part' finding) ∧ load known part ≤ load known' part' :=
  skill_fewer id sub (by rw [List.map_id]; exact fresh_nodup _ _) (fun _ _ => Nat.le_refl _) fun _ _ => Nat.le_refl _

section Same

variable {known known' part part' : List (Entry Mark)} (same : ∀ entry, entry ∈ fresh known part ↔ entry ∈ fresh known' part')
include same

theorem fresh_perm : (fresh known part).Perm (fresh known' part') := (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (fresh_nodup _ _)).mpr same

/-- Only what is new matters: neither its order, nor how often it is listed, nor what else is known. So a skill can be written in full, with everything in it that was taught before. -/
theorem skill_same : (∀ finding, effort known part finding = effort known' part' finding) ∧ load known part = load known' part' := by
  refine ⟨fun finding => ?_, Nat.le_antisymm (skill_sub fun entry => (same entry).mp).2 (skill_sub fun entry => (same entry).mpr).2⟩
  unfold effort; rw [sum_reorder (fresh_perm same), (fresh_perm same).length_eq]

end Same

/-- What comes before a skill makes no difference, unless the skill repeats some of it. This also holds for limits: teaching an exception before its rule makes the rule no easier. -/
theorem skill_alone {known part : List (Entry Mark)} (apart : ∀ entry ∈ part, entry ∉ known) : (∀ finding, effort known part finding = effort [] part finding) ∧ load known part = load [] part :=
  skill_same fun entry => by simp only [mem_fresh, List.not_mem_nil, not_false_eq_true, and_true]; exact ⟨(·.1), fun there => ⟨there, apart _ there⟩⟩

/-! What an edge does. -/

section Edge

variable {known : List (Entry Mark)} (first second : List (Entry Mark))

theorem fresh_after {entry : Entry Mark} (there : entry ∈ fresh (known ++ first) second) : entry ∈ fresh known second := by
  simp only [mem_fresh, List.mem_append, not_or] at there ⊢; exact ⟨there.1, there.2.1⟩

/-- Mastering something first never makes a skill take more. -/
theorem edge_no_worse : (∀ {finding}, Finding finding → effort (known ++ first) second finding ≤ effort known second finding) ∧ load (known ++ first) second ≤ load known second :=
  skill_sub fun _ => fresh_after first second

/-- It makes the skill take less exactly if it teaches a part of the skill that wasn't known. -/
theorem edge_helps {finding : Nat → Nat} (fine : Finding finding) :
    effort (known ++ first) second finding < effort known second finding ↔ ∃ entry ∈ first, entry ∈ second ∧ entry ∉ known := by
  constructor
  · intro less
    refine Classical.byContradiction fun none_ => Nat.ne_of_lt less ((skill_same fun entry => ⟨fresh_after first second, fun there => ?_⟩).1 finding)
    simp only [mem_fresh, List.mem_append, not_or] at there ⊢
    exact ⟨there.1, there.2, fun here => none_ ⟨entry, here, there⟩⟩
  · rintro ⟨entry, here, there, new_⟩
    have less := sum_sub (value := Entry.use) (one := entry :: fresh (known ++ first) second) (other := fresh known second)
      (List.nodup_cons.mpr ⟨fun back => (mem_fresh.mp back).2 (List.mem_append_right _ here), fresh_nodup _ _⟩) (fresh_nodup _ _) fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact mem_fresh.mpr ⟨there, new_⟩
        · exact fresh_after first second member
    have count := sum_sub (value := fun _ => 1) (fresh_nodup (known ++ first) second) (fresh_nodup known second) fun _ => fresh_after first second
    rw [List.map_cons, List.sum_cons] at less
    rw [sum_ones, sum_ones] at count
    exact Nat.add_lt_add_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (use_pos entry)) less) (search_grows fine count)

end Edge

section Split

variable (known first second : List (Entry Mark))

theorem fresh_split : (fresh known (first ++ second)).Perm (fresh known first ++ fresh (known ++ first) second) := by
  refine (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (List.nodup_append.mpr ⟨fresh_nodup _ _, fresh_nodup _ _, ?_⟩)).mpr fun entry => ?_
  · rintro one here _ there rfl
    exact (mem_fresh.mp there).2 (List.mem_append.mpr (.inr (mem_fresh.mp here).1))
  · simp only [List.mem_append, mem_fresh]
    by_cases inside : entry ∈ first <;> simp [inside]

/-- Teaching a skill in two parts never takes more, however much finding takes, and never has a higher load. -/
theorem effort_split {finding : Nat → Nat} (fine : Finding finding) : effort known first finding + effort (known ++ first) second finding ≤ effort known (first ++ second) finding := by
  unfold effort
  rw [sum_reorder (fresh_split known first second), (fresh_split known first second).length_eq, List.map_append, List.sum_append, List.length_append]
  have := search_split fine (fresh known first).length (fresh (known ++ first) second).length
  omega

theorem load_split : load known first ≤ load known (first ++ second) ∧ load (known ++ first) second ≤ load known (first ++ second) :=
  ⟨(skill_sub fun _ there => (fresh_split known first second).mem_iff.mpr (List.mem_append.mpr (.inl there))).2,
    (skill_sub fun _ there => (fresh_split known first second).mem_iff.mpr (List.mem_append.mpr (.inr there))).2⟩

variable {known first second}

/-- With 1 for each other new thing, it takes less if there is something new in both parts. -/
theorem effort_builds (some_ : fresh known first ≠ []) (some' : fresh (known ++ first) second ≠ []) : effort known first + effort (known ++ first) second < effort known (first ++ second) := by
  unfold effort
  rw [sum_reorder (fresh_split known first second), (fresh_split known first second).length_eq, List.map_append, List.sum_append, List.length_append]
  have := search_builds (List.length_pos_iff.mpr some_) (List.length_pos_iff.mpr some')
  omega

end Split

/-! A further condition never makes a rule easier. -/

/-- The rule, with something more to check. -/
def Step.checking (rule : Step Mark) (way : Path) (sign : Option (Sign Mark)) : Step Mark := { rule with sees := rule.sees ++ [(way, sign)] }

theorem ways_nodup (ways : List Path) : ways.eraseDups.Nodup := by
  have same : (List.instBEq : BEq Path) = instBEqOfDecidableEq := congrArg BEq.mk (funext fun one => funext fun other => Bool.eq_iff_iff.mpr (by
    show (one == other) = true ↔ decide (one = other) = true; simp))
  rw [same]; exact nodup_eraseDups ways

omit [DecidableEq Mark] in
theorem mem_passed {rule : Step Mark} {way : Path} {sign : Option (Sign Mark)} {other : Path} : other ∈ (rule.checking way sign).passed ↔ other ∈ rule.passed ∨ other ∈ prefixes way := by
  simp only [Step.passed, Step.checking, List.map_append, List.flatMap_append, List.mem_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  constructor <;> intro there <;> rcases there with (there | there) | there <;> simp [there]

omit [DecidableEq Mark] in
theorem parts_passed (rule : Step Mark) : rule.cue = if rule.sees = [] && !rule.does.writes then 0 else ([] :: rule.passed).eraseDups.length := by
  unfold Step.cue looked Step.passed Doing.ways; rfl

omit [DecidableEq Mark] in
theorem parts_checking (rule : Step Mark) (way : Path) (sign : Option (Sign Mark)) : rule.parts ≤ (rule.checking way sign).parts := by
  refine Nat.add_le_add_right ?_ _
  rw [parts_passed, parts_passed (rule.checking way sign)]
  have some_ : (rule.checking way sign).sees ≠ [] := by simp [Step.checking]
  simp only [some_, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Nat.zero_le _
  · have := sum_sub (value := fun _ => 1) (ways_nodup ([] :: rule.passed)) (ways_nodup ([] :: (rule.checking way sign).passed)) fun other there => by
      simp only [List.mem_eraseDups, List.mem_cons, mem_passed] at there ⊢; exact there.imp id .inl
    simpa only [List.map_const', List.sum_replicate_nat, Nat.mul_one] using this

omit [DecidableEq Mark] in
theorem goes_nodup (rule : Step Mark) : rule.goesBy.Nodup := (ways_nodup _).filter _

omit [DecidableEq Mark] in
theorem mem_goes {rule : Step Mark} {way : Path} : way ∈ rule.goesBy ↔ way ∈ rule.passed ∧ (way.lands = true ∨ rule.sought way ≠ []) := by
  simp only [Step.goesBy, List.mem_filter, List.mem_eraseDups, Bool.or_eq_true, decide_eq_true_eq]

omit [DecidableEq Mark] in
theorem goes_checking (rule : Step Mark) (way : Path) (sign : Option (Sign Mark)) : rule.goesBy.length ≤ (rule.checking way sign).goesBy.length := by
  have := sum_sub (value := fun _ => 1) (goes_nodup rule) (goes_nodup (rule.checking way sign)) fun other there => by
    rw [mem_goes] at there ⊢
    refine ⟨mem_passed.mpr (.inl there.1), there.2.imp id fun some_ none_ => some_ ?_⟩
    unfold Step.sought Step.checking at none_
    rw [List.filterMap_append] at none_
    exact (List.append_eq_nil_iff.mp none_).1
  simpa only [sum_ones] using this

omit [DecidableEq Mark] in
/-- Checking something more never makes a rule take less, or lowers its load. -/
theorem checking_more (rule : Step Mark) (way : Path) (sign : Option (Sign Mark)) :
    (Entry.step rule).use ≤ (Entry.step (rule.checking way sign)).use ∧ (Entry.step rule).load ≤ (Entry.step (rule.checking way sign)).load := by
  have load_ : (Entry.step rule).load ≤ (Entry.step (rule.checking way sign)).load := Nat.add_le_add_right (Nat.add_le_add_left (goes_checking ..) _) _
  exact ⟨Nat.mul_le_mul (Nat.add_le_add_right (parts_checking ..) 1) load_, load_⟩

omit [DecidableEq Mark] in
theorem passed_blank {rule : Step Mark} {way : Path} (on : way ∈ rule.passed) (other : Path) : other ∈ (rule.checking way none).passed ↔ other ∈ rule.passed := by
  rw [mem_passed, or_iff_left_iff_imp]
  intro there
  obtain ⟨long, here, on⟩ := List.mem_flatMap.mp on
  exact List.mem_flatMap.mpr ⟨long, here, prefixes_trans there on⟩

omit [DecidableEq Mark] in
theorem parts_blank {rule : Step Mark} {way : Path} (on : way ∈ rule.passed) : (rule.checking way none).parts ≤ rule.parts := by
  refine Nat.add_le_add_right ?_ _
  rw [parts_passed, parts_passed rule]
  have some_ : ¬ (rule.sees = [] && !rule.does.writes) = true := fun none_ => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at none_
    obtain ⟨no, no'⟩ := none_
    unfold Step.passed at on
    cases does : rule.does <;> simp_all [Doing.ways, Doing.writes]
  rw [ite_eq_right some_]
  split
  · exact Nat.zero_le _
  · have := sum_sub (value := fun _ => 1) (ways_nodup ([] :: (rule.checking way none).passed)) (ways_nodup ([] :: rule.passed)) fun other there => by
      simp only [List.mem_eraseDups, List.mem_cons, passed_blank on] at there ⊢; exact there
    simpa only [List.map_const', List.sum_replicate_nat, Nat.mul_one] using this

omit [DecidableEq Mark] in
/-- Checking that a square is blank changes nothing if the learner goes through that square anyway. -/
theorem blank_same {rule : Step Mark} {way : Path} (on : way ∈ rule.passed) :
    (Entry.step (rule.checking way none)).use = (Entry.step rule).use ∧ (Entry.step (rule.checking way none)).load = (Entry.step rule).load := by
  have more := checking_more rule way none
  have goes : (rule.checking way none).goesBy.length ≤ rule.goesBy.length := by
    have := sum_sub (value := fun _ => 1) (goes_nodup (rule.checking way none)) (goes_nodup rule) fun other there => by
      rw [mem_goes, passed_blank on] at there
      rw [mem_goes]
      refine ⟨there.1, there.2.imp id fun some_ none_ => some_ ?_⟩
      unfold Step.sought at none_ ⊢
      unfold Step.checking
      rw [List.filterMap_append, none_]
      by_cases here : way = other <;> simp [here]
    simpa only [sum_ones] using this
  have load_ : (Entry.step (rule.checking way none)).load ≤ (Entry.step rule).load := Nat.add_le_add_right (Nat.add_le_add_left goes _) _
  exact ⟨Nat.le_antisymm (Nat.mul_le_mul (Nat.add_le_add_right (parts_blank on) 1) load_) more.1, Nat.le_antisymm load_ more.2⟩

theorem fresh_cons {known rest : List (Entry Mark)} {one : Entry Mark} (new_ : one ∉ known) (once : one ∉ rest) : (fresh known (one :: rest)).Perm (one :: fresh known rest) :=
  (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (List.nodup_cons.mpr ⟨fun there => once (mem_fresh.mp there).1, fresh_nodup _ _⟩)).mpr fun entry => by
    simp only [mem_fresh, List.mem_cons]
    constructor
    · rintro ⟨rfl | there, out⟩; exact .inl rfl; exact .inr ⟨there, out⟩
    · rintro (rfl | ⟨there, out⟩); exact ⟨.inl rfl, new_⟩; exact ⟨.inr there, out⟩

theorem replace_more {known rest : List (Entry Mark)} {one other : Entry Mark} (new_ : one ∉ known) (once : one ∉ rest) (new' : other ∉ known) (once' : other ∉ rest)
    (use : one.use ≤ other.use) (load_ : one.load ≤ other.load) :
    (∀ finding, effort known (one :: rest) finding ≤ effort known (other :: rest) finding) ∧ load known (one :: rest) ≤ load known (other :: rest) := by
  constructor
  · intro finding
    unfold effort
    rw [sum_reorder (fresh_cons new_ once), sum_reorder (fresh_cons new' once'), (fresh_cons new_ once).length_eq, (fresh_cons new' once').length_eq, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.length_cons, List.length_cons]
    exact Nat.add_le_add_right (Nat.add_le_add_right use _) _
  · refine max_le.mpr fun _ there => ?_
    obtain ⟨entry, here, rfl⟩ := List.mem_map.mp there
    rcases List.mem_cons.mp ((fresh_cons new_ once).mem_iff.mp here) with rfl | here
    · exact Nat.le_trans load_ (le_max (List.mem_map.mpr ⟨other, (fresh_cons new' once').mem_iff.mpr (.head _), rfl⟩))
    · exact le_max (List.mem_map.mpr ⟨entry, (fresh_cons new' once').mem_iff.mpr (.tail _ here), rfl⟩)

/-- For the whole skill: a further check never lowers its effort or its load. -/
theorem skill_checking {known rest : List (Entry Mark)} {rule : Step Mark} {way : Path} {sign : Option (Sign Mark)}
    (new_ : .step rule ∉ known) (once : .step rule ∉ rest) (new' : .step (rule.checking way sign) ∉ known) (once' : .step (rule.checking way sign) ∉ rest) :
    (∀ finding, effort known (.step rule :: rest) finding ≤ effort known (.step (rule.checking way sign) :: rest) finding) ∧
      load known (.step rule :: rest) ≤ load known (.step (rule.checking way sign) :: rest) :=
  replace_more new_ once new' once' (checking_more ..).1 (checking_more ..).2

/-- And checking that a square is blank changes neither, if the learner goes through that square anyway. -/
theorem skill_blank {known rest : List (Entry Mark)} {rule : Step Mark} {way : Path} (on : way ∈ rule.passed)
    (new_ : .step rule ∉ known) (once : .step rule ∉ rest) (new' : .step (rule.checking way none) ∉ known) (once' : .step (rule.checking way none) ∉ rest) :
    (∀ finding, effort known (.step (rule.checking way none) :: rest) finding = effort known (.step rule :: rest) finding) ∧
      load known (.step (rule.checking way none) :: rest) = load known (.step rule :: rest) := by
  have more := skill_checking (sign := none) new_ once new' once'
  have less := replace_more new' once' new_ once (Nat.le_of_eq (blank_same on).1) (Nat.le_of_eq (blank_same on).2)
  exact ⟨fun finding => Nat.le_antisymm (less.1 finding) (more.1 finding), Nat.le_antisymm less.2 more.2⟩

end Learning

/-! Whole DAGs. -/

section Whole

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}
  (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What it takes to learn a DAG, skill by skill. Finding something new takes 1 for each other new thing in the skill, unless something else is said. -/
def learningEffort (finding : Nat → Nat := id) : Nat := (course.dag.vertices.map fun skill => effort (known course skill) (course.part skill) finding).sum

/-- The highest load of anything new in the DAG. -/
def learningLoad : Nat := (course.dag.vertices.map fun skill => load (known course skill) (course.part skill)).foldr max 0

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
    (∀ finding, effort (known one skill) (one.part skill) finding = effort (known other skill) (other.part skill) finding) ∧
      load (known one skill) (one.part skill) = load (known other skill) (other.part skill) := by
  have before : ∀ earlier, one.dag.before earlier skill ↔ other.dag.before earlier skill := fun earlier => alike.before earlier skill (.inl rfl)
  have known_ : ∀ entry, entry ∈ known one skill ↔ entry ∈ known other skill := by
    intro entry
    simp only [known, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    refine exists_congr fun earlier => ⟨fun ⟨⟨_, here⟩, there⟩ => ?_, fun ⟨⟨_, here⟩, there⟩ => ?_⟩
    · exact ⟨⟨(other.dag.ends _ _ ((before _).mp here)).1, (before _).mp here⟩, alike.part earlier (.inr here) ▸ there⟩
    · have here := (before _).mpr here
      exact ⟨⟨(one.dag.ends _ _ here).1, here⟩, (alike.part earlier (.inr here)).symm ▸ there⟩
  exact skill_same fun entry => by rw [mem_fresh, mem_fresh, known_, alike.part skill (.inl rfl)]

section Comparing

open Contracts

variable {Tag : Type} {Input Output : Tag → Type}

/-- A DAG for these tasks, with its own notation, its own marks for the work, and its own skills. -/
structure Plan (tasks : ∀ tag, Task (Input tag) (Output tag)) where
  {Mark Question Skill : Type}
  [marks : DecidableEq Mark]
  {subject : Subject Mark Question}
  {asked : Tag → Question → Prop}
  course : Course (learner subject asked) Skill
  [order : ∀ first second, Decidable (course.dag.before first second)]
  covers : Covers tasks course

attribute [instance] Plan.marks Plan.order

variable {tasks : ∀ tag, Task (Input tag) (Output tag)}

/-- The question that asks this problem. -/
def Plan.question (plan : Plan tasks) (tag : Tag) (input : Input tag) : plan.Question := plan.covers.asks.ask tag input

/-- It takes no more effort to learn, however much finding something new takes, and has no higher load. And whatever limit holds for the load or the work of a problem with the other DAG also holds for this one. -/
structure NoWorse (one other : Plan tasks) : Prop where
  effort : ∀ {finding}, Finding finding → learningEffort one.course finding ≤ learningEffort other.course finding
  load : learningLoad one.course ≤ learningLoad other.course
  doing : ∀ tag input limit, LoadWithin other.course (other.question tag input) limit → LoadWithin one.course (one.question tag input) limit
  work : ∀ tag input limit, WorkWithin other.course (other.question tag input) limit → WorkWithin one.course (one.question tag input) limit

/-- No worse in anything, and better in something. If each of two DAGs is better in something, neither is better than the other. -/
def Better (one other : Plan tasks) : Prop := NoWorse one other ∧ ¬ NoWorse other one

theorem NoWorse.refl (plan : Plan tasks) : NoWorse plan plan := ⟨fun _ => Nat.le_refl _, Nat.le_refl _, fun _ _ _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans {one two three : Plan tasks} (first : NoWorse one two) (second : NoWorse two three) : NoWorse one three :=
  ⟨fun fine => Nat.le_trans (first.effort fine) (second.effort fine), Nat.le_trans first.load second.load,
    fun tag input limit within => first.doing tag input limit (second.doing tag input limit within),
    fun tag input limit within => first.work tag input limit (second.work tag input limit within)⟩

/-- Improvements add up, so a DAG can be improved step by step and never ends up where it was. -/
theorem Better.trans {one two three : Plan tasks} (first : Better one two) (second : Better two three) : Better one three :=
  ⟨first.1.trans second.1, fun back => first.2 (second.1.trans back)⟩

/-- Taking less effort for one amount that finding takes is enough to be better, if nothing is worse. -/
theorem Better.of_effort {one other : Plan tasks} {finding : Nat → Nat} (fine : Finding finding) (no_worse : NoWorse one other)
    (less : learningEffort one.course finding < learningEffort other.course finding) : Better one other := ⟨no_worse, fun back => Nat.not_le.mpr less (back.effort fine)⟩

theorem Better.irrefl (plan : Plan tasks) : ¬ Better plan plan := fun better => better.2 better.1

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
