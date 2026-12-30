import Sheets

/-! Draft: what it takes to learn the skills of a mastery DAG, and when one DAG is better than another.

Using a new rule takes 1 for each square that the learner looks at or mark that they recall, and 1 for the mark that the rule leaves. A limit takes what a rule for that case would. For each mark that
a rule goes by, what the learner looks at for another new rule that can leave such a mark counts too, because they may have only just worked it out. If several can leave it, the one that looks at the
most counts. A mark that no new rule leaves was printed or comes from something mastered, and takes only the look.

The effort of a DAG is the sum of that over all its new rules and limits, each counted once, and its load is the highest of them. All of this is worked out from what the skills teach. No practice
pages and no tasks come into it.

A DAG is judged by its effort and its load, by the least that it takes when no new rule goes by the mark of another, and by what the learner thinks about in each problem of the
tasks once everything is mastered. -/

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

/-- This rule can leave a mark that is like that. -/
def Entry.leaves (writer : Entry Mark) (held : Bool) (signs : List (Sign Mark)) : Bool := match writer with
  | .step rule => rule.does.leaves.held == held && signs.all rule.does.leaves.sign.agrees
  | .limit _ => false

/-- What the learner looks at for another new rule that can leave this, for the one that looks at the most. -/
def longest (new : List (Entry Mark)) (entry : Entry Mark) (held : Bool) (signs : List (Sign Mark)) : Nat :=
  ((new.filter fun writer => writer ≠ entry ∧ writer.leaves held signs).map Entry.parts).foldr max 0

/-- What something new takes at the least: 1 for each thing to look at, and 1 for the mark that a rule leaves, or for not leaving it. -/
def Entry.least (entry : Entry Mark) : Nat := entry.parts + 1

/-- What something takes to learn, together with all else that is new. -/
def Entry.takes (new : List (Entry Mark)) (entry : Entry Mark) : Nat :=
  entry.least + (entry.case.goesBy.map fun way => longest new entry false (entry.case.sought way)).sum + (entry.case.recalls.map fun need => longest new entry true [need.1]).sum

/-- What a skill teaches that wasn't known before. -/
def fresh (known part : List (Entry Mark)) : List (Entry Mark) := part.eraseDups.filter (· ∉ known)

/-- The least that a skill takes. -/
def least (known part : List (Entry Mark)) : Nat := ((fresh known part).map Entry.least).sum

/-- What a skill takes: the sum over all that is new. -/
def effort (known part : List (Entry Mark)) : Nat := ((fresh known part).map (Entry.takes (fresh known part))).sum

/-- The most that something new in a skill takes. -/
def load (known part : List (Entry Mark)) : Nat := ((fresh known part).map (Entry.takes (fresh known part))).foldr max 0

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

theorem sum_change {Thing : Type} [DecidableEq Thing] {value : Thing → Nat} {one : Thing} {less : Nat} (lower : less < value one) : ∀ {all : List Thing}, one ∈ all →
    (all.map fun thing => if thing = one then less else value thing).sum < (all.map value).sum := fun member =>
  sum_lt (fun thing _ => by split; · rename_i same; subst same; omega
                            · exact Nat.le_refl _) ⟨one, member, by simpa using lower⟩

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

/-! Learning more at once never makes anything take less. -/

theorem longest_grow {new more : List (Entry Mark)} (sub : ∀ entry ∈ new, entry ∈ more) (entry : Entry Mark) (held : Bool) (signs : List (Sign Mark)) :
    longest new entry held signs ≤ longest more entry held signs := by
  refine max_le.mpr fun _ there => ?_
  obtain ⟨writer, here, rfl⟩ := List.mem_map.mp there
  obtain ⟨here, leaves⟩ := List.mem_filter.mp here
  exact le_max (List.mem_map.mpr ⟨writer, List.mem_filter.mpr ⟨sub _ here, leaves⟩, rfl⟩)

theorem takes_grow {new more : List (Entry Mark)} (sub : ∀ entry ∈ new, entry ∈ more) (entry : Entry Mark) : entry.takes new ≤ entry.takes more :=
  Nat.add_le_add (Nat.add_le_add_left (sum_le fun _ _ => longest_grow sub ..) _) (sum_le fun _ _ => longest_grow sub ..)

theorem takes_same {new more : List (Entry Mark)} (same : ∀ entry, entry ∈ new ↔ entry ∈ more) (entry : Entry Mark) : entry.takes new = entry.takes more :=
  Nat.le_antisymm (takes_grow (fun entry => (same entry).mp) entry) (takes_grow (fun entry => (same entry).mpr) entry)

theorem least_takes (new : List (Entry Mark)) (entry : Entry Mark) : entry.least ≤ entry.takes new := by unfold Entry.takes; omega

section Same

variable {known known' part part' : List (Entry Mark)} (same : ∀ entry, entry ∈ fresh known part ↔ entry ∈ fresh known' part')
include same

theorem fresh_perm : (fresh known part).Perm (fresh known' part') := (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (fresh_nodup _ _)).mpr same

/-- Only what is new matters: neither its order, nor how often it is listed, nor what else is known. -/
theorem skill_same : least known part = least known' part' ∧ effort known part = effort known' part' ∧ load known part = load known' part' := by
  have takes : Entry.takes (fresh known part) = Entry.takes (fresh known' part') := funext (takes_same same)
  refine ⟨sum_reorder (fresh_perm same), ?_, Nat.le_antisymm ?_ ?_⟩
  · unfold effort; rw [takes, sum_reorder (fresh_perm same)]
  all_goals
    unfold load; rw [takes]
    refine max_le.mpr fun value there => le_max ?_
    simpa only [List.mem_map, same] using there

end Same

/-- What comes before a skill makes no difference, unless the skill repeats some of it. This also holds for limits: teaching an exception before its rule makes the rule no easier. -/
theorem skill_alone {known part : List (Entry Mark)} (apart : ∀ entry ∈ part, entry ∉ known) : least known part = least [] part ∧ effort known part = effort [] part ∧ load known part = load [] part :=
  skill_same fun entry => by simp only [mem_fresh, List.not_mem_nil, not_false_eq_true, and_true]; exact ⟨(·.1), fun there => ⟨there, apart _ there⟩⟩

section Split

variable (known first second : List (Entry Mark))

theorem fresh_split : (fresh known (first ++ second)).Perm (fresh known first ++ fresh (known ++ first) second) := by
  refine (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (List.nodup_append.mpr ⟨fresh_nodup _ _, fresh_nodup _ _, ?_⟩)).mpr fun entry => ?_
  · rintro one here _ there rfl
    exact (mem_fresh.mp there).2 (List.mem_append.mpr (.inr (mem_fresh.mp here).1))
  · simp only [List.mem_append, mem_fresh]
    by_cases inside : entry ∈ first <;> simp [inside]

theorem sum_split (value : Entry Mark → Nat) : ((fresh known (first ++ second)).map value).sum = ((fresh known first).map value).sum + ((fresh (known ++ first) second).map value).sum := by
  rw [sum_reorder (fresh_split known first second), List.map_append, List.sum_append]

/-- Teaching a skill in two parts takes as much at the least. -/
theorem least_split : least known (first ++ second) = least known first + least (known ++ first) second := sum_split known first second Entry.least

theorem fresh_first {entry : Entry Mark} (there : entry ∈ fresh known first) : entry ∈ fresh known (first ++ second) :=
  (fresh_split known first second).mem_iff.mpr (List.mem_append.mpr (.inl there))
theorem fresh_second {entry : Entry Mark} (there : entry ∈ fresh (known ++ first) second) : entry ∈ fresh known (first ++ second) :=
  (fresh_split known first second).mem_iff.mpr (List.mem_append.mpr (.inr there))

/-- Teaching a skill in two parts never takes more. -/
theorem effort_split : effort known first + effort (known ++ first) second ≤ effort known (first ++ second) := by
  unfold effort
  rw [sum_split known first second]
  exact Nat.add_le_add (sum_le fun _ _ => takes_grow (fun _ there => fresh_first _ _ _ there) _) (sum_le fun _ _ => takes_grow (fun _ there => fresh_second _ _ _ there) _)

theorem load_split : load known first ≤ load known (first ++ second) ∧ load (known ++ first) second ≤ load known (first ++ second) := by
  constructor <;> refine max_le.mpr fun _ there => ?_ <;> obtain ⟨entry, here, rfl⟩ := List.mem_map.mp there
  · exact Nat.le_trans (takes_grow (fun _ there => fresh_first _ _ _ there) _) (le_max (List.mem_map.mpr ⟨entry, fresh_first _ _ _ here, rfl⟩))
  · exact Nat.le_trans (takes_grow (fun _ there => fresh_second _ _ _ there) _) (le_max (List.mem_map.mpr ⟨entry, fresh_second _ _ _ here, rfl⟩))

variable {known first second}

/-- It takes less if something in the second part takes more while the first part is still new. So the second part builds on the first. -/
theorem effort_builds {entry : Entry Mark} (there : entry ∈ fresh (known ++ first) second) (more : entry.takes (fresh (known ++ first) second) < entry.takes (fresh known (first ++ second))) :
    effort known first + effort (known ++ first) second < effort known (first ++ second) := by
  unfold effort
  rw [sum_split known first second]
  exact Nat.add_lt_add_of_le_of_lt (sum_le fun _ _ => takes_grow (fun _ there => fresh_first _ _ _ there) _) (sum_lt (fun _ _ => takes_grow (fun _ there => fresh_second _ _ _ there) _) ⟨entry, there, more⟩)

end Split

/-! A further condition never makes a rule easier, except that it can say which mark is meant where the rule already goes by one. -/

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
theorem sought_other {rule : Step Mark} {way other : Path} {sign : Option (Sign Mark)} (same : sign = none ∨ other ≠ way) : (rule.checking way sign).sought other = rule.sought other := by
  unfold Step.sought Step.checking
  rw [List.filterMap_append]
  rcases same with rfl | apart
  · by_cases here : way = other <;> simp [here]
  · simp [Ne.symm apart]

omit [DecidableEq Mark] in
theorem goes_nodup (rule : Step Mark) : rule.goesBy.Nodup := (ways_nodup _).filter _

/-- Checking something more never makes a rule take less, if it is that a square is blank, or if it is about a square that has no mark that the rule goes by anyway. The rest of what is new can be
anything here. -/
theorem checking_more {new : List (Entry Mark)} {rule : Step Mark} {way : Path} {sign : Option (Sign Mark)} (free : sign = none ∨ way ∉ rule.goesBy)
    (new_ : .step rule ∉ new) (new' : .step (rule.checking way sign) ∉ new) : (Entry.step rule).takes new ≤ (Entry.step (rule.checking way sign)).takes new := by
  have writers : ∀ held signs, longest new (.step rule) held signs = longest new (.step (rule.checking way sign)) held signs := fun held signs => by
    unfold longest
    congr 2
    refine List.filter_congr fun writer there => ?_
    have one : writer ≠ .step rule := fun same => new_ (same ▸ there)
    have two : writer ≠ .step (rule.checking way sign) := fun same => new' (same ▸ there)
    simp [one, two]
  have kept : ∀ other ∈ rule.goesBy, (rule.checking way sign).sought other = rule.sought other := fun other there =>
    sought_other (free.imp id fun out same => out (same ▸ there))
  unfold Entry.takes Entry.least Entry.parts Entry.case
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (parts_checking ..) _) ?_) (Nat.le_of_eq (by simp only [writers]; rfl))
  refine Nat.le_trans (sum_le (other := fun other => longest new (.step (rule.checking way sign)) false ((rule.checking way sign).sought other)) fun other there => ?_) (sum_sub ?_ ?_ fun other there => ?_)
  · dsimp only; rw [writers, kept other there]; exact Nat.le_refl _
  · exact goes_nodup rule
  · exact goes_nodup (rule.checking way sign)
  · have kept := kept other there
    simp only [Step.goesBy, List.mem_filter, List.mem_eraseDups, mem_passed] at there ⊢
    exact ⟨.inl there.1, by rw [kept]; exact there.2⟩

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

/-- Checking that a square is blank changes nothing if the learner goes through that square anyway. -/
theorem blank_same {new : List (Entry Mark)} {rule : Step Mark} {way : Path} (on : way ∈ rule.passed) (new_ : .step rule ∉ new) (new' : .step (rule.checking way none) ∉ new) :
    (Entry.step (rule.checking way none)).takes new = (Entry.step rule).takes new := by
  refine Nat.le_antisymm ?_ (checking_more (.inl rfl) new_ new')
  have writers : ∀ held signs, longest new (.step (rule.checking way none)) held signs = longest new (.step rule) held signs := fun held signs => by
    unfold longest
    congr 2
    refine List.filter_congr fun writer there => ?_
    have one : writer ≠ .step rule := fun same => new_ (same ▸ there)
    have two : writer ≠ .step (rule.checking way none) := fun same => new' (same ▸ there)
    simp [one, two]
  unfold Entry.takes Entry.least Entry.parts Entry.case
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (parts_blank on) _) ?_) (Nat.le_of_eq (by simp only [writers]; rfl))
  simp only [writers, sought_other (rule := rule) (way := way) (.inl rfl)]
  refine sum_sub (goes_nodup (rule.checking way none)) (goes_nodup rule) fun other there => ?_
  simpa only [Step.goesBy, List.mem_filter, List.mem_eraseDups, passed_blank on, sought_other (rule := rule) (way := way) (.inl rfl)] using there

theorem fresh_cons {known rest : List (Entry Mark)} {one : Entry Mark} (new_ : one ∉ known) (once : one ∉ rest) : (fresh known (one :: rest)).Perm (one :: fresh known rest) :=
  (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (List.nodup_cons.mpr ⟨fun there => once (mem_fresh.mp there).1, fresh_nodup _ _⟩)).mpr fun entry => by
    simp only [mem_fresh, List.mem_cons]
    constructor
    · rintro ⟨rfl | there, out⟩; exact .inl rfl; exact .inr ⟨there, out⟩
    · rintro (rfl | ⟨there, out⟩); exact ⟨.inl rfl, new_⟩; exact ⟨.inr there, out⟩

/-- A rule doesn't count towards itself. -/
theorem takes_cons {new : List (Entry Mark)} {one : Entry Mark} : one.takes (one :: new) = one.takes new := by
  unfold Entry.takes longest; simp

/-- If a rule is replaced by one that leaves the same and looks at no less, nothing else in the skill takes less. -/
theorem takes_replace {rest : List (Entry Mark)} {one other entry : Entry Mark} (leaves : ∀ held signs, one.leaves held signs = other.leaves held signs) (parts : one.parts ≤ other.parts)
    (apart : entry ≠ other) : entry.takes (one :: rest) ≤ entry.takes (other :: rest) := by
  have more : ∀ held signs, longest (one :: rest) entry held signs ≤ longest (other :: rest) entry held signs := fun held signs => by
    refine max_le.mpr fun value there => ?_
    obtain ⟨writer, here, rfl⟩ := List.mem_map.mp there
    obtain ⟨here, fits⟩ := List.mem_filter.mp here
    rcases List.mem_cons.mp here with rfl | here
    · refine Nat.le_trans parts (le_max (List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨.head _, ?_⟩, rfl⟩))
      simp only [decide_eq_true_eq] at fits ⊢
      exact ⟨Ne.symm apart, leaves held signs ▸ fits.2⟩
    · exact le_max (List.mem_map.mpr ⟨writer, List.mem_filter.mpr ⟨.tail _ here, fits⟩, rfl⟩)
  exact Nat.add_le_add (Nat.add_le_add_left (sum_le fun _ _ => more ..) _) (sum_le fun _ _ => more ..)

theorem replace_more {known rest : List (Entry Mark)} {one other : Entry Mark} (new_ : one ∉ known) (once : one ∉ rest) (new' : other ∉ known) (once' : other ∉ rest)
    (leaves : ∀ held signs, one.leaves held signs = other.leaves held signs) (parts : one.parts ≤ other.parts) (own : one.takes (fresh known rest) ≤ other.takes (fresh known rest)) :
    effort known (one :: rest) ≤ effort known (other :: rest) ∧ load known (one :: rest) ≤ load known (other :: rest) := by
  have each : ∀ entry ∈ fresh known rest, entry.takes (fresh known (one :: rest)) ≤ entry.takes (fresh known (other :: rest)) := fun entry there => by
    rw [takes_same fun _ => (fresh_cons new_ once).mem_iff, takes_same fun _ => (fresh_cons new' once').mem_iff]
    exact takes_replace leaves parts fun same => once' (same ▸ (mem_fresh.mp there).1)
  have own : one.takes (fresh known (one :: rest)) ≤ other.takes (fresh known (other :: rest)) := by
    rw [takes_same fun _ => (fresh_cons new_ once).mem_iff, takes_same fun _ => (fresh_cons new' once').mem_iff, takes_cons, takes_cons]; exact own
  constructor
  · unfold effort
    rw [sum_reorder (fresh_cons new_ once), sum_reorder (fresh_cons new' once'), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add own (sum_le each)
  · refine max_le.mpr fun _ there => ?_
    obtain ⟨entry, here, rfl⟩ := List.mem_map.mp there
    rcases List.mem_cons.mp ((fresh_cons new_ once).mem_iff.mp here) with rfl | here
    · exact Nat.le_trans own (le_max (List.mem_map.mpr ⟨other, (fresh_cons new' once').mem_iff.mpr (.head _), rfl⟩))
    · exact Nat.le_trans (each _ here) (le_max (List.mem_map.mpr ⟨entry, (fresh_cons new' once').mem_iff.mpr (.tail _ here), rfl⟩))

/-- For the whole skill: a further check never lowers its effort or its load, if it is that a square is blank, or about a square without a mark that the rule goes by anyway. -/
theorem skill_checking {known rest : List (Entry Mark)} {rule : Step Mark} {way : Path} {sign : Option (Sign Mark)} (free : sign = none ∨ way ∉ rule.goesBy)
    (new_ : .step rule ∉ known) (once : .step rule ∉ rest) (new' : .step (rule.checking way sign) ∉ known) (once' : .step (rule.checking way sign) ∉ rest) :
    effort known (.step rule :: rest) ≤ effort known (.step (rule.checking way sign) :: rest) ∧ load known (.step rule :: rest) ≤ load known (.step (rule.checking way sign) :: rest) :=
  replace_more new_ once new' once' (fun _ _ => rfl) (parts_checking ..) (checking_more free (fun there => once (mem_fresh.mp there).1) fun there => once' (mem_fresh.mp there).1)

/-- And checking that a square is blank changes neither, if the learner goes through that square anyway. -/
theorem skill_blank {known rest : List (Entry Mark)} {rule : Step Mark} {way : Path} (on : way ∈ rule.passed)
    (new_ : .step rule ∉ known) (once : .step rule ∉ rest) (new' : .step (rule.checking way none) ∉ known) (once' : .step (rule.checking way none) ∉ rest) :
    effort known (.step (rule.checking way none) :: rest) = effort known (.step rule :: rest) ∧ load known (.step (rule.checking way none) :: rest) = load known (.step rule :: rest) := by
  have more := skill_checking (sign := none) (.inl rfl) new_ once new' once'
  have less := replace_more new' once' new_ once (fun _ _ => rfl) (parts_blank on)
    (Nat.le_of_eq (blank_same on (fun there => once (mem_fresh.mp there).1) fun there => once' (mem_fresh.mp there).1))
  exact ⟨Nat.le_antisymm less.1 more.1, Nat.le_antisymm less.2 more.2⟩

end Learning

/-! Whole DAGs. -/

section Whole

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}
  (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What it takes to learn a DAG at the least, skill by skill. -/
def leastEffort : Nat := (course.dag.vertices.map fun skill => least (known course skill) (course.part skill)).sum

/-- What it takes to learn a DAG, added up over everything new. -/
def learningEffort : Nat := (course.dag.vertices.map fun skill => effort (known course skill) (course.part skill)).sum

/-- The most that anything new in the DAG takes at once. -/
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
    least (known one skill) (one.part skill) = least (known other skill) (other.part skill) ∧ effort (known one skill) (one.part skill) = effort (known other skill) (other.part skill) ∧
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

/-- It takes no more to learn, at the least, in effort and in load. And whatever limit holds for the load or the work of a problem with the other DAG also holds for this one. -/
structure NoWorse (one other : Plan tasks) : Prop where
  least : leastEffort one.course ≤ leastEffort other.course
  effort : learningEffort one.course ≤ learningEffort other.course
  load : learningLoad one.course ≤ learningLoad other.course
  doing : ∀ tag input limit, LoadWithin other.course (other.question tag input) limit → LoadWithin one.course (one.question tag input) limit
  work : ∀ tag input limit, WorkWithin other.course (other.question tag input) limit → WorkWithin one.course (one.question tag input) limit

/-- No worse in anything, and better in something. If each of two DAGs is better in something, neither is better than the other. -/
def Better (one other : Plan tasks) : Prop := NoWorse one other ∧ ¬ NoWorse other one

theorem NoWorse.refl (plan : Plan tasks) : NoWorse plan plan := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans {one two three : Plan tasks} (first : NoWorse one two) (second : NoWorse two three) : NoWorse one three :=
  ⟨Nat.le_trans first.least second.least, Nat.le_trans first.effort second.effort, Nat.le_trans first.load second.load,
    fun tag input limit within => first.doing tag input limit (second.doing tag input limit within),
    fun tag input limit within => first.work tag input limit (second.work tag input limit within)⟩

/-- Improvements add up, so a DAG can be improved step by step and never ends up where it was. -/
theorem Better.trans {one two three : Plan tasks} (first : Better one two) (second : Better two three) : Better one three :=
  ⟨first.1.trans second.1, fun back => first.2 (second.1.trans back)⟩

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
