import Sheets

/-! Draft: what it takes to learn the skills of a mastery DAG, and when one DAG is better than another.

While learning a skill, the learner uses its rules and limits and those of the skills before it, on any page at all. Marks can also be filled in by someone else along the way, as when a teacher writes in
the sums while the learner practices only the columns. Using a new rule takes 1 for each square that they look at or
mark that they recall, and 1 for the mark that the rule leaves. A limit takes what a rule for that case would. If another new rule left a mark that they go by, they have only just worked it out, so what that rule looks at is still on
their mind and counts too. A mark that was printed, or that a mastered rule left, takes only the look.

The load of a rule is the most that using it can take. The effort of a DAG is the sum of that over all its new rules, each counted once. Nobody picks the pages: a limit on the
effort or the load has to hold for every page and every way of working on it. `takes_most` shows how to find such a limit from the rules alone.

A DAG is judged by its effort and its load, by the least that it takes when no new rule ever goes by the mark of another, and by what the learner thinks about in each problem of the
tasks once everything is mastered. -/

set_option autoImplicit false

namespace Ink

open Mastery

section Learning

variable {Mark : Type} [DecidableEq Mark]

/-- Where a mark can be found: in a square, or in mind. -/
inductive Spot (Mark : Type) where
  | square (site : Site)
  | mind (mark : Mark)
deriving DecidableEq

/-- Where the mark is that this left. -/
def Done.spot : Done Mark → Spot Mark
  | .written site _ => .square site
  | .held mark => .mind mark

/-- This way goes to a mark, or stays at the start. -/
def Path.lands (path : Path) : Bool := match path.getLast? with
  | none | some (.next _) | some (.last _) => true
  | some (.beside _ _) => false

/-- The marks that the learner goes by, and what each has to be: the marks that they look for, and any mark that they only start at or go to. Getting somewhere by a mark depends on it as
much as looking for it does. -/
def cues (sees : List (Path × Option (Sign Mark))) (goes : List Path) : List (Path × Sign Mark) :=
  let sought := sees.filterMap fun look => look.2.map (look.1, ·)
  sought ++ (((sees.map (·.1) ++ goes).flatMap prefixes).eraseDups.filter fun way => way.lands ∧ way ∉ sought.map (·.1)).map (·, .name 0)

/-- The squares that a rule goes to on the page, besides those that it looks at. -/
def Doing.ways : Doing Mark → List Path
  | .write way _ => [way]
  | .hold _ => []

/-- Where the marks are that the learner goes by at this place. Blanks aren't among them. -/
def spots (page : Page Mark) (place : Site) (cues : List (Path × Sign Mark)) (recalls : List (Sign Mark × Bool)) (names : Names Mark) : List (Spot Mark) :=
  (cues.map fun cue => .square (cue.1.to page place)).eraseDups ++ recalls.filterMap fun need => (need.1.value names).map .mind

/-- The learner uses this now, and goes by these marks. A rule is used by making a move with it, and a limit by not making a move that it stops. For that, the learner goes by the marks that
bring the rule to mind and by those that the limit adds. -/
def Entry.Uses (all : List (Entry Mark)) (work : Work Mark) (marks : List (Spot Mark)) (entry : Entry Mark) : Prop :=
  ∃ move, (match entry with | .step rule => move ∈ choices all work ∧ move.step = rule | .limit this => move ∈ moves (rules all) work ∧ this.stops work move) ∧
    ∃ found ∈ move.step.fits work move.place, move.step.does.here work move.place found.1 = some move.act.done ∧
      marks = spots work.page move.place (cues entry.case.sees entry.case.does.ways) entry.case.recalls found.1

/-- There is still room for this mark: the square is blank, or the mark isn't in mind yet. -/
def Done.Open (work : Work Mark) : Done Mark → Prop
  | .written site _ => work.page.at site = none
  | .held mark => mark ∉ work.mind

/-- The learner makes these moves, and ends up with this page and mind. Before and between them, marks can come
from elsewhere: they are printed, or someone else writes or says them. The learner can let go of marks in mind for them. So whatever a mastered rule could do can also happen without it. -/
inductive Proceeds (all : List (Entry Mark)) : Work Mark → List (Move Mark) → Work Mark → Prop where
  | done {work} : Proceeds all work [] work
  | move {work move later last} (can : move ∈ choices all work) (rest : Proceeds all (work.after move.act) later last) : Proceeds all work (move :: later) last
  | given {work way last} (act : Act Mark) (still : act.done.Open work) (rest : Proceeds all (work.after act) way last) : Proceeds all work way last

/-- The page and the mind after this work. -/
def Work.afterAll (work : Work Mark) (way : List (Move Mark)) : Work Mark := way.foldl (fun now move => now.after move.act) work

/-- Work without anything from elsewhere. -/
theorem Way.proceeds {all : List (Entry Mark)} : ∀ {way : List (Move Mark)} {work : Work Mark}, Way all work way → Proceeds all work way (work.afterAll way)
  | [], _, _ => .done
  | _ :: _, _, can => .move can.1 (Way.proceeds can.2)

instance decideWay (all : List (Entry Mark)) : ∀ work way, Decidable (Way all work way)
  | _, [] => .isTrue trivial
  | work, move :: later => have := decideWay all (work.after move.act) later; inferInstanceAs (Decidable (_ ∧ _))

/-- Making a move uses its rule. -/
theorem uses_move {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) (nothing : move.step.recalls = []) :
    (Entry.step move.step).Uses all work (spots work.page move.place (cues move.step.sees move.step.does.ways) [] fun _ => none) := by
  have there := choices_sub can
  simp only [moves, List.mem_flatMap, List.mem_map] at there
  obtain ⟨_, _, _, _, act, offers, rfl⟩ := there
  obtain ⟨found, fits, offers⟩ := List.mem_filterMap.mp offers
  obtain ⟨done, does, rfl⟩ := Option.map_eq_some_iff.mp offers
  exact ⟨_, ⟨can, rfl⟩, found, fits, does, by dsimp only [Entry.case] at nothing ⊢; rw [nothing]; rfl⟩

/-- What the learner looked at for this mark, if they have just worked it out with another new rule. -/
def behind (new : List (Entry Mark)) (entry : Entry Mark) (way : List (Move Mark)) (spot : Spot Mark) : Nat :=
  match way.reverse.find? (·.act.done.spot = spot) with
  | some move => if .step move.step ∈ new ∧ .step move.step ≠ entry then move.step.parts else 0
  | none => 0

/-- What something new takes at the least: 1 for each thing to look at, and 1 for the mark that a rule leaves, or for not leaving it. -/
def Entry.least (entry : Entry Mark) : Nat := entry.parts + 1

/-- Using this can take so much, for a learner who knows all of these rules and limits, some of them new: there is a page, and a way of working on it, maybe with marks from elsewhere, after which it does. -/
def Entry.Takes (all new : List (Entry Mark)) (entry : Entry Mark) (cost : Nat) : Prop :=
  ∃ start way last marks, Proceeds all start way last ∧ entry.Uses all last marks ∧ cost = entry.least + (marks.map (behind new entry way)).sum

/-- What the learner has of all that was taught before a skill. A limit is about a rule, so one whose rule hasn't been taught is no help while that rule is learned, and it can still be new
then. -/
def usable (known : List (Entry Mark)) : List (Entry Mark) := known.filter fun | .step _ => true | .limit stop => .step stop.rule ∈ known

/-- What a skill teaches that wasn't known before. -/
def fresh (known part : List (Entry Mark)) : List (Entry Mark) := part.eraseDups.filter (· ∉ usable known)

/-- For everything that this skill teaches, using it never takes more than this. -/
def Within (known part : List (Entry Mark)) (limit : Entry Mark → Nat) : Prop :=
  ∀ entry ∈ fresh known part, entry.least ≤ limit entry ∧ ∀ cost, entry.Takes (usable known ++ part) (fresh known part) cost → cost ≤ limit entry

/-- The least that a skill takes. -/
def least (known part : List (Entry Mark)) : Nat := ((fresh known part).map Entry.least).sum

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

/-- If some number does, there is a smallest one that does. -/
theorem smallest {does : Nat → Prop} : ∀ {number : Nat}, does number → ∃ one, does one ∧ ∀ less < one, ¬ does less := fun {number} fine => by
  induction number using Nat.strongRecOn with
  | ind number ih =>
    by_cases smaller : ∃ less < number, does less
    · exact let ⟨less, lower, fine⟩ := smaller; ih less lower fine
    · exact ⟨number, fine, fun less lower does_ => smaller ⟨less, lower, does_⟩⟩

theorem mem_fresh {known part : List (Entry Mark)} {entry : Entry Mark} : entry ∈ fresh known part ↔ entry ∈ part ∧ entry ∉ usable known := by
  simp [fresh, List.mem_eraseDups]

theorem usable_rule {known : List (Entry Mark)} {rule : Step Mark} : .step rule ∈ usable known ↔ .step rule ∈ known := by simp [usable]

theorem usable_limit {known : List (Entry Mark)} {stop : Limit Mark} : .limit stop ∈ usable known ↔ .limit stop ∈ known ∧ .step stop.rule ∈ known := by simp [usable]

theorem usable_sub {known : List (Entry Mark)} {entry : Entry Mark} (there : entry ∈ usable known) : entry ∈ known := (List.mem_filter.mp there).1

theorem usable_same {known known' : List (Entry Mark)} (same : ∀ entry, entry ∈ known ↔ entry ∈ known') (entry : Entry Mark) : entry ∈ usable known ↔ entry ∈ usable known' := by
  cases entry <;> simp only [usable_rule, usable_limit, same]

/-- Every limit here comes with its rule. -/
def Met (known : List (Entry Mark)) : Prop := ∀ stop, .limit stop ∈ known → .step stop.rule ∈ known

omit [DecidableEq Mark] in
theorem met_nothing : Met ([] : List (Entry Mark)) := fun _ there => nomatch there

/-- Then all of it is of use. -/
theorem usable_all {known : List (Entry Mark)} (met : Met known) : usable known = known :=
  List.filter_eq_self.mpr fun entry there => by
    cases entry with
    | step _ => rfl
    | limit stop => simpa using met stop there

theorem fresh_apart {known part : List (Entry Mark)} (apart : ∀ entry ∈ part, entry ∉ known) : fresh known part = fresh [] part :=
  List.filter_congr fun entry member => by
    have : entry ∉ usable known := fun there => apart entry (List.mem_eraseDups.mp member) (usable_sub there)
    rw [decide_eq_true this]; rfl

theorem fresh_nodup (known part : List (Entry Mark)) : (fresh known part).Nodup := (nodup_eraseDups _).filter _

/-! Knowing more, or having more to learn at once, never makes anything take less. -/

section Grows

variable {one other new more : List (Entry Mark)} (rules_ : ∀ rule, .step rule ∈ one → .step rule ∈ other) (limits_ : ∀ limit, .limit limit ∈ other → .limit limit ∈ one)
include rules_

theorem moves_grow {work : Work Mark} {move : Move Mark} (can : move ∈ moves (rules one) work) : move ∈ moves (rules other) work := by
  simp only [moves, List.mem_flatMap, mem_rules] at can ⊢
  exact let ⟨rule, there, rest⟩ := can; ⟨rule, rules_ rule there, rest⟩

include limits_

theorem choices_grow {work : Work Mark} {move : Move Mark} (can : move ∈ choices one work) : move ∈ choices other work := by
  simp only [choices, List.mem_eraseDups, List.mem_filter, Bool.not_eq_true', List.any_eq_false, mem_limits] at can ⊢
  exact ⟨moves_grow rules_ can.1, fun limit there => can.2 limit (limits_ limit there)⟩

theorem proceeds_grow {way : List (Move Mark)} {work last : Work Mark} (goes : Proceeds one work way last) : Proceeds other work way last := by
  induction goes with
  | done => exact .done
  | move can _ ih => exact .move (choices_grow rules_ limits_ can) ih
  | given mark still _ ih => exact .given mark still ih

theorem uses_grow {work : Work Mark} {marks : List (Spot Mark)} : ∀ {entry : Entry Mark}, entry.Uses one work marks → entry.Uses other work marks
  | .step _, ⟨move, can, rest⟩ => ⟨move, ⟨choices_grow rules_ limits_ can.1, can.2⟩, rest⟩
  | .limit _, ⟨move, can, rest⟩ => ⟨move, ⟨moves_grow rules_ can.1, can.2⟩, rest⟩

theorem takes_grow (sub : ∀ entry ∈ new, entry ∈ more) {entry : Entry Mark} {cost : Nat} (takes : entry.Takes one new cost) : ∃ higher ≥ cost, entry.Takes other more higher := by
  obtain ⟨start, way, last, marks, can, uses, rfl⟩ := takes
  refine ⟨_, Nat.add_le_add_left (sum_le fun spot _ => ?_) _, start, way, last, marks, proceeds_grow rules_ limits_ can, uses_grow rules_ limits_ uses, rfl⟩
  unfold behind
  split
  · split
    · rename_i both; rw [ite_eq_left ⟨sub _ both.1, both.2⟩]; exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.le_refl _

end Grows

/-- A move fills a blank square, or takes a mark into mind that isn't there yet. -/
theorem move_new {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) : move.act.done.Open work := by
  obtain ⟨_, place, _, offers⟩ := (mem_moves (choices_sub can)).imp id List.mem_flatMap.mp
  obtain ⟨found, _, offers⟩ := List.mem_filterMap.mp offers
  obtain ⟨done, does, same⟩ := Option.map_eq_some_iff.mp offers
  rw [← same]; dsimp only
  revert does
  cases move.step.does <;> simp only [Doing.here] <;> intro does <;> obtain ⟨_, _, does⟩ := Option.bind_eq_some_iff.mp does <;> split at does <;>
    first | (cases does; assumption) | cases does

/-- Without limits, what is mastered makes no difference to what something new takes, as long as the skill doesn't have to teach it itself. Somebody else could do whatever the mastered rules do. -/
theorem takes_alone {known part new : List (Entry Mark)} {entry : Entry Mark} {cost : Nat} (none_ : ∀ stop, .limit stop ∉ known ++ part) (sub : ∀ one ∈ new, one ∈ part) (there : entry ∈ part)
    (takes : entry.Takes (known ++ part) new cost) : ∃ higher ≥ cost, entry.Takes part new higher := by
  obtain ⟨start, way, last, marks, goes, uses, rfl⟩ := takes
  have choose : ∀ {work : Work Mark} {move : Move Mark}, move ∈ choices (known ++ part) work → .step move.step ∈ part → move ∈ choices part work := by
    intro work move can own
    have offers := choices_sub can
    simp only [choices, List.mem_eraseDups, List.mem_filter, Bool.not_eq_true', List.any_eq_false, mem_limits]
    refine ⟨?_, fun stop here => absurd (List.mem_append.mpr (.inr here)) (none_ stop)⟩
    simp only [moves, List.mem_flatMap, mem_rules] at offers ⊢
    obtain ⟨rule, _, place, at_, offers⟩ := offers
    have same : move.step = rule := let ⟨_, _, made⟩ := List.mem_map.mp offers; made ▸ rfl
    exact ⟨rule, same ▸ own, place, at_, offers⟩
  have goes : Proceeds part start (way.filter fun move => .step move.step ∈ part) last := by
    clear uses
    induction goes with
    | done => exact .done
    | given act still _ ih => exact .given act still ih
    | @move work move later last can _ ih =>
      rw [List.filter_cons]
      split
      · rename_i own; exact .move (choose can (of_decide_eq_true own)) ih
      · exact .given move.act (move_new can) ih
  have uses : entry.Uses part last marks := by
    cases entry with
    | step rule => obtain ⟨move, ⟨can, rfl⟩, rest⟩ := uses; exact ⟨move, ⟨choose can there, rfl⟩, rest⟩
    | limit stop => exact absurd (List.mem_append.mpr (.inr there)) (none_ stop)
  refine ⟨_, Nat.add_le_add_left (sum_le fun spot _ => ?_) _, start, _, last, marks, goes, uses, rfl⟩
  unfold behind
  rw [← List.filter_reverse]
  generalize way.reverse = way
  induction way with
  | nil => exact Nat.le_refl _
  | cons move way ih =>
    by_cases here : move.act.done.spot = spot <;> by_cases own : .step move.step ∈ part
    · simp [here, own]
    · have : .step move.step ∉ new := fun fresh_ => own (sub _ fresh_)
      simp [List.find?_cons, here, this]
    · simpa [List.find?_cons, here, own] using ih
    · simpa [List.find?_cons, here, own] using ih

theorem Within.grow {known known' part part' : List (Entry Mark)} {limit : Entry Mark → Nat} (rules_ : ∀ rule, .step rule ∈ known ++ part → .step rule ∈ known' ++ part')
    (limits_ : ∀ limit, .limit limit ∈ usable known' ++ part' → .limit limit ∈ usable known ++ part) (sub : ∀ entry ∈ fresh known part, entry ∈ fresh known' part')
    (within : Within known' part' limit) : Within known part limit := fun entry there =>
  ⟨(within entry (sub entry there)).1, fun _ takes =>
    let ⟨_, more, takes⟩ := takes_grow (fun rule there => by simp only [List.mem_append, usable_rule] at rules_ there ⊢; exact rules_ rule there) limits_ sub takes
    Nat.le_trans more ((within entry (sub entry there)).2 _ takes)⟩

/-- So without limits, a skill takes the same whatever comes before it, unless it repeats some of that. -/
theorem Within.alone {known part : List (Entry Mark)} {limit : Entry Mark → Nat} (none_ : ∀ stop, .limit stop ∉ known ++ part) (apart : ∀ entry ∈ part, entry ∉ known) :
    Within known part limit ↔ Within [] part limit := by
  have same : fresh known part = fresh [] part := fresh_apart apart
  have all_ : usable known = known := usable_all fun stop there => absurd (List.mem_append.mpr (.inl there)) (none_ stop)
  refine ⟨fun within => within.grow (fun _ there => List.mem_append.mpr (.inr there)) (fun stop there => absurd (all_ ▸ there) (none_ stop)) fun _ there => same ▸ there, fun within entry there => ?_⟩
  rw [same] at there
  refine ⟨(within entry there).1, fun cost takes => ?_⟩
  rw [same, all_] at takes
  obtain ⟨higher, more, takes⟩ := takes_alone none_ (fun _ there => (mem_fresh.mp there).1) (mem_fresh.mp there).1 takes
  exact Nat.le_trans more ((within entry there).2 higher takes)

/-- Only which rules and limits are known and which are new matters: neither their order, nor how often they are listed. -/
theorem Within.same {known known' part part' : List (Entry Mark)} {limit : Entry Mark → Nat} (known_ : ∀ entry, entry ∈ known ↔ entry ∈ known') (part_ : ∀ entry, entry ∈ part ↔ entry ∈ part')
    (within : Within known' part' limit) : Within known part limit :=
  within.grow (fun _ => by simp only [List.mem_append, known_, part_]; exact id) (fun _ => by simp only [List.mem_append, usable_same known_, part_]; exact id)
    fun _ => by simp only [mem_fresh, usable_same known_, part_]; exact id

/-- An exception that is taught before its rule is no help in learning the rule, and whoever teaches it again then teaches something new. -/
theorem Within.early {known stops part : List (Entry Mark)} {limit : Entry Mark → Nat} (early : ∀ entry ∈ stops, ∃ stop, entry = .limit stop ∧ .step stop.rule ∉ known) :
    Within (known ++ stops) part limit ↔ Within known part limit := by
  have same : usable (known ++ stops) = usable known := by
    have ruleless : ∀ rule, .step rule ∉ stops := fun rule there => nomatch (early _ there).choose_spec.1
    unfold usable
    have none_ : (stops.filter fun | .step _ => true | .limit stop => .step stop.rule ∈ known ++ stops) = [] := List.filter_eq_nil_iff.mpr fun entry there => by
      obtain ⟨stop, rfl, unmet⟩ := early entry there
      simp [unmet, ruleless]
    rw [List.filter_append]
    refine (congrArg (_ ++ ·) none_).trans ((List.append_nil _).trans ?_)
    exact List.filter_congr fun entry _ => by cases entry <;> simp [ruleless]
  simp only [Within, fresh, same]

theorem fresh_perm {known known' part part' : List (Entry Mark)} (known_ : ∀ entry, entry ∈ known ↔ entry ∈ known') (part_ : ∀ entry, entry ∈ part ↔ entry ∈ part') :
    (fresh known part).Perm (fresh known' part') := (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (fresh_nodup _ _)).mpr fun entry => by simp only [mem_fresh, usable_same known_, part_]

section Split

variable (known first second : List (Entry Mark))

theorem fresh_split (met : Met known) (met' : Met (known ++ first)) : (fresh known (first ++ second)).Perm (fresh known first ++ fresh (known ++ first) second) := by
  refine (List.perm_ext_iff_of_nodup (fresh_nodup _ _) (List.nodup_append.mpr ⟨fresh_nodup _ _, fresh_nodup _ _, ?_⟩)).mpr fun entry => ?_
  · rintro one here _ there rfl
    exact (mem_fresh.mp there).2 ((usable_all met').symm ▸ List.mem_append.mpr (.inr (mem_fresh.mp here).1))
  · simp only [List.mem_append, mem_fresh, usable_all met, usable_all met']
    by_cases inside : entry ∈ first <;> simp [inside]

/-- What a skill takes is the sum of what its parts take, when each new thing takes the same in both. -/
theorem sum_split (met : Met known) (met' : Met (known ++ first)) (value : Entry Mark → Nat) : ((fresh known (first ++ second)).map value).sum = ((fresh known first).map value).sum + ((fresh (known ++ first) second).map value).sum := by
  rw [((fresh_split known first second met met').map _).sum_nat, List.map_append, List.sum_append]

/-- Teaching a skill in two parts takes as much at the least. -/
theorem least_split (met : Met known) (met' : Met (known ++ first)) : least known (first ++ second) = least known first + least (known ++ first) second := sum_split known first second met met' Entry.least

variable {known first second}

/-- Teaching a skill in two parts never makes anything in it take more. The first part has to be taught with the limits of the second, because a limit keeps a learner from using a rule where
it would be hard. And it has to teach the rules that its limits are about, unless they are known. -/
theorem Within.split {limit : Entry Mark → Nat} (limits_ : ∀ stop, .limit stop ∈ second → .limit stop ∈ known ++ first) (met : Met known) (met' : Met (known ++ first)) (within : Within known (first ++ second) limit) :
    Within known first limit ∧ Within (known ++ first) second limit := by
  refine ⟨within.grow (fun rule there => by rw [← List.append_assoc]; exact List.mem_append.mpr (.inl there)) (fun stop there => ?_) fun entry there => (fresh_split known first second met met').mem_iff.mpr (List.mem_append.mpr (.inl there)),
    within.grow (fun rule there => by rw [← List.append_assoc]; exact there) (fun stop there => ?_) fun entry there => (fresh_split known first second met met').mem_iff.mpr (List.mem_append.mpr (.inr there))⟩
  · rw [usable_all met, ← List.append_assoc] at there
    rw [usable_all met]
    exact (List.mem_append.mp there).elim id (limits_ stop)
  · rw [usable_all met, ← List.append_assoc] at there
    rw [usable_all met']; exact there

/-- It takes less if something in the second part can go by marks of the first that the learner has only just worked out, and takes more then than it ever does once the first part is
mastered. So the second part builds on the first. -/
theorem Within.builds {limit : Entry Mark → Nat} (limits_ : ∀ stop, .limit stop ∈ second → .limit stop ∈ known ++ first) (met : Met known) (met' : Met (known ++ first))
    (within : Within known (first ++ second) limit) {entry : Entry Mark}
    (there : entry ∈ fresh (known ++ first) second) {less more : Nat} (lower : less < more) (together : entry.Takes (usable known ++ (first ++ second)) (fresh known (first ++ second)) more)
    (least_ : entry.least ≤ less) (apart : ∀ cost, entry.Takes (usable (known ++ first) ++ second) (fresh (known ++ first) second) cost → cost ≤ less) :
    ∃ limit', Within known first limit' ∧ Within (known ++ first) second limit' ∧
      ((fresh known first).map limit').sum + ((fresh (known ++ first) second).map limit').sum < ((fresh known (first ++ second)).map limit).sum := by
  have both : entry ∈ fresh known (first ++ second) := (fresh_split known first second met met').mem_iff.mpr (List.mem_append.mpr (.inr there))
  have parts_ := within.split limits_ met met'
  refine ⟨fun one => if one = entry then less else limit one, fun one here => ?_, fun one here => ?_, ?_⟩
  · have : one ≠ entry := fun same => (mem_fresh.mp there).2 ((usable_all met').symm ▸ List.mem_append.mpr (.inr (same ▸ (mem_fresh.mp here).1)))
    simpa only [ite_eq_right this] using parts_.1 one here
  · by_cases same : one = entry
    · subst same; simpa only [↓reduceIte] using ⟨least_, apart⟩
    · simpa only [ite_eq_right same] using parts_.2 one here
  · rw [← sum_split _ _ _ met met']
    exact sum_change (Nat.lt_of_lt_of_le lower ((within entry both).2 _ together)) both

end Split

/-! How to find a limit from the rules alone. -/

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

/-- The marks that the learner goes by. -/
def Entry.items (entry : Entry Mark) : List (Item Mark) :=
  (cues entry.case.sees entry.case.does.ways).map (⟨false, ·.2⟩) ++ entry.case.recalls.map (⟨true, ·.1⟩)

/-- What is looked for here can be what this rule leaves. -/
def Entry.fills (writer : Entry Mark) (item : Item Mark) : Bool := match writer with
  | .step rule => rule.does.leaves.held == item.held && rule.does.leaves.sign.agrees item.sign
  | .limit _ => false

/-- What the learner looks at for another new rule that can leave this, for the one with the longest cue. -/
def longest (new : List (Entry Mark)) (entry : Entry Mark) (item : Item Mark) : Nat :=
  ((new.filter fun writer => writer ≠ entry ∧ writer.fills item).map Entry.parts).foldr max 0

/-- An upper estimate of what something new can take. -/
def Entry.most (new : List (Entry Mark)) (entry : Entry Mark) : Nat := entry.least + (entry.items.map (longest new entry)).sum

omit [DecidableEq Mark] in
theorem Sign.agrees_of [DecidableEq Mark] {writes seen : Sign Mark} {made names after : Names Mark} {mark : Mark} (wrote : writes.value made = some mark) (reads : seen.read names mark = some after) : writes.agrees seen = true := by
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

omit [DecidableEq Mark] in
/-- The mark that the learner sees at the end of a way is in the square where the way ends. -/
theorem Path.mark_to {page : Page Mark} {mark : Mark} : ∀ {path : Path} {here : Site}, path.mark page here = some mark → page.at (path.to page here) = some mark
  | [], _, seen => seen
  | [goes], here, seen => by obtain ⟨site, goes_, seen⟩ := Option.bind_eq_some_iff.mp seen; simpa [Path.to, goes_] using seen
  | _ :: next :: rest, _, seen => Path.mark_to (path := next :: rest) seen

/-- What a move leaves is what its rule says, and it only writes on blank squares. -/
theorem move_leaves {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) :
    match move.act.done with
    | .written site mark => work.page.at site = none ∧ move.step.does.leaves.held = false ∧ ∃ names, move.step.does.leaves.sign.value names = some mark
    | .held mark => move.step.does.leaves.held = true ∧ ∃ names, move.step.does.leaves.sign.value names = some mark := by
  obtain ⟨_, place, _, offers⟩ := (mem_moves (choices_sub can)).imp id List.mem_flatMap.mp
  obtain ⟨found, _, offers⟩ := List.mem_filterMap.mp offers
  obtain ⟨done, does, same⟩ := Option.map_eq_some_iff.mp offers
  rw [← same]
  dsimp only
  cases doing : move.step.does with
  | write way sign =>
    rw [doing] at does
    obtain ⟨made, value, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · rename_i blank; cases does; exact ⟨blank, rfl, _, value⟩
    · cases does
  | hold sign =>
    rw [doing] at does
    obtain ⟨made, value, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · cases does
    · cases does; exact ⟨rfl, _, value⟩

omit [DecidableEq Mark] in
theorem at_cons (page : Page Mark) (site other : Site) (mark : Mark) : Page.at ((site, mark) :: page) other = if site = other then some mark else page.at other := by
  unfold Page.at; rw [List.find?_cons]; by_cases same : site = other <;> simp [same]

theorem after_at {work : Work Mark} {act : Act Mark} (still : act.done.Open work) {site : Site} {mark : Mark} (there : work.page.at site = some mark) :
    (work.after act).page.at site = some mark := by
  unfold Work.after
  cases done : act.done with
  | held _ => exact there
  | written other made =>
    rw [done] at still
    dsimp only
    rw [at_cons]; split
    · rename_i same; subst same; exact absurd (still.symm.trans there) nofun
    · exact there

theorem move_open {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) {site : Site} {mark : Mark} (there : work.page.at site = some mark) :
    (work.after move.act).page.at site = some mark := by
  have leaves := move_leaves can
  cases done : move.act.done with
  | held _ => unfold Work.after; rw [done]; exact there
  | written _ _ => rw [done] at leaves; exact after_at (by rw [done]; exact leaves.1) there

/-- What was written stays. -/
theorem stays {all : List (Entry Mark)} {way : List (Move Mark)} {work last : Work Mark} (goes : Proceeds all work way last) {site : Site} {mark : Mark}
    (there : work.page.at site = some mark) : last.page.at site = some mark := by
  induction goes with
  | done => exact there
  | move can _ ih => exact ih (move_open can there)
  | given _ still _ ih => exact ih (after_at still there)

/-- Every move on the way was possible, and what it wrote is still there. -/
theorem way_wrote {all : List (Entry Mark)} {way : List (Move Mark)} {work last : Work Mark} (goes : Proceeds all work way last) : ∀ move ∈ way,
    (∃ before, move ∈ choices all before) ∧ ∀ site mark, move.act.done = .written site mark → last.page.at site = some mark := by
  induction goes with
  | done => exact fun _ none_ => nomatch none_
  | given _ _ _ ih => exact ih
  | move can rest ih =>
    intro move member
    rcases List.mem_cons.mp member with rfl | member
    · refine ⟨⟨_, can⟩, fun site mark wrote => stays rest ?_⟩
      unfold Work.after; rw [wrote]; dsimp only; rw [at_cons, ite_eq_left rfl]
    · exact ih move member

omit [DecidableEq Mark] in
theorem agrees_values {one other : Sign Mark} {names names' : Names Mark} {mark : Mark} [DecidableEq Mark] (first : one.value names = some mark) (second : other.value names' = some mark) :
    one.agrees other = true := by
  cases one <;> cases other <;> simp_all [Sign.agrees, Sign.value]

/-- What is behind a mark is no more than the estimate for it. -/
theorem behind_le {all new : List (Entry Mark)} {entry : Entry Mark} {start last : Work Mark} {way : List (Move Mark)} (can : Proceeds all start way last) {spot : Spot Mark} {item : Item Mark}
    (reads : match spot with
      | .square site => item.held = false ∧ ∀ mark, last.page.at site = some mark → ∃ names after, item.sign.read names mark = some after
      | .mind mark => item.held = true ∧ ∃ names, item.sign.value names = some mark) : behind new entry way spot ≤ longest new entry item := by
  unfold behind
  split
  · rename_i move found
    split
    · rename_i both
      have member := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
      have same : move.act.done.spot = spot := by simpa using List.find?_some found
      obtain ⟨⟨before, could⟩, wrote⟩ := way_wrote can move member
      have leaves := move_leaves could
      refine le_max (List.mem_map.mpr ⟨.step move.step, List.mem_filter.mpr ⟨both.1, ?_⟩, rfl⟩)
      subst same
      cases done : move.act.done with
      | written site mark =>
        rw [done] at leaves reads
        obtain ⟨held, reads⟩ := reads
        obtain ⟨names, after, reads⟩ := reads mark (wrote site mark done)
        obtain ⟨_, held', made, value⟩ := leaves
        simp [both.2, Entry.fills, held, held', Sign.agrees_of value reads]
      | held mark =>
        rw [done] at leaves reads
        obtain ⟨held, names, value⟩ := reads
        obtain ⟨held', made, value'⟩ := leaves
        simp [both.2, Entry.fills, held, held', agrees_values value' value]
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem sum_filter {Thing : Type} {value : Thing → Nat} {keeps : Thing → Bool} : ∀ all : List Thing, ((all.filter keeps).map value).sum ≤ (all.map value).sum
  | [] => Nat.le_refl _
  | first :: rest => by
    have later := sum_filter (value := value) (keeps := keeps) rest
    rw [List.filter_cons]; split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem sum_once {Thing : Type} [DecidableEq Thing] {value : Thing → Nat} : ∀ all : List Thing, (all.eraseDups.map value).sum ≤ (all.map value).sum
  | [] => Nat.le_refl _
  | first :: rest => by
    rw [List.eraseDups_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (Nat.le_trans (sum_once _) (sum_filter _)) _
termination_by all => all.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem cues_le {page : Page Mark} {place : Site} {value : Spot Mark → Nat} {limit : Item Mark → Nat} {all : List (Path × Sign Mark)}
    (each : ∀ cue ∈ all, value (.square (cue.1.to page place)) ≤ limit ⟨false, cue.2⟩) :
    ((all.map fun cue => Spot.square (cue.1.to page place)).eraseDups.map value).sum ≤ ((all.map fun cue => (⟨false, cue.2⟩ : Item Mark)).map limit).sum := by
  refine Nat.le_trans (sum_once _) ?_
  rw [List.map_map, List.map_map]
  exact sum_le each

omit [DecidableEq Mark] in
theorem recalls_le {names : Names Mark} {value : Spot Mark → Nat} {limit : Item Mark → Nat} : ∀ {recalls : List (Sign Mark × Bool)},
    (∀ need ∈ recalls, ∀ mark, need.1.value names = some mark → value (.mind mark) ≤ limit ⟨true, need.1⟩) →
    ((recalls.filterMap fun need => (need.1.value names).map Spot.mind).map value).sum ≤ ((recalls.map fun need => (⟨true, need.1⟩ : Item Mark)).map limit).sum
  | [], _ => Nat.le_refl _
  | first :: rest, each => by
    have later := recalls_le (value := value) (limit := limit) fun need member => each need (.tail _ member)
    cases is : first.1.value names with
    | none => simp only [List.filterMap_cons, is, Option.map_none, List.map_cons, List.sum_cons]; exact Nat.le_trans later (Nat.le_add_left _ _)
    | some mark => simp only [List.filterMap_cons, is, Option.map_some, List.map_cons, List.sum_cons]; exact Nat.add_le_add (each _ (.head _) mark is) later

/-- Nothing ever takes more than the estimate, on any page. -/
theorem takes_most {all new : List (Entry Mark)} {entry : Entry Mark} {cost : Nat} (takes : entry.Takes all new cost) : cost ≤ entry.most new := by
  obtain ⟨start, way, work, marks, can, uses, rfl⟩ := takes
  refine Nat.add_le_add_left ?_ _
  obtain ⟨move, using_, found, fits, _, rfl⟩ := uses
  have looks_ : ∀ look ∈ entry.case.sees, ∀ sign, look.2 = some sign → ∃ mark names after, look.1.mark work.page move.place = some mark ∧ sign.read names mark = some after := by
    have own : ∀ look ∈ move.step.sees, ∀ sign, look.2 = some sign → ∃ mark names after, look.1.mark work.page move.place = some mark ∧ sign.read names mark = some after := by
      unfold Step.fits at fits
      split at fits
      · cases fits
      · rename_i _ all_; exact looks_reads all_
    cases entry with
    | step rule => obtain ⟨_, rfl⟩ := using_; exact own
    | limit this =>
      obtain ⟨same, stops⟩ := Bool.and_eq_true .. ▸ using_.2
      obtain ⟨_, all_⟩ := Option.isSome_iff_exists.mp stops
      intro look member
      rcases List.mem_append.mp member with member | member
      · exact own look ((of_decide_eq_true same : this.rule = move.step) ▸ member)
      · exact looks_reads all_ look member
  simp only [spots, Entry.items, List.map_append, List.sum_append]
  refine Nat.add_le_add (cues_le fun cue member => ?_) (recalls_le fun need _ mark is => behind_le can ⟨rfl, found.1, is⟩)
  refine behind_le can ⟨rfl, fun mark here => ?_⟩
  rcases List.mem_append.mp member with member | member
  · obtain ⟨look, there, same⟩ := List.mem_filterMap.mp member
    obtain ⟨sign, is, rfl⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨mark', names, after, seen, reads⟩ := looks_ look there sign is
    rw [Path.mark_to seen] at here
    cases here
    exact ⟨names, after, reads⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact ⟨fun _ => none, _, rfl⟩

/-- So every skill stays within the estimate. -/
theorem within_most (known part : List (Entry Mark)) : Within known part (Entry.most (fresh known part)) := fun _ _ => ⟨Nat.le_add_right _ _, fun _ => takes_most⟩

end Learning

/-! Whole DAGs. -/

section Whole

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}
  (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What it takes to learn a DAG at the least, skill by skill, each with everything that comes before it already mastered. -/
def leastEffort : Nat := (course.dag.vertices.map fun skill => least (known course skill) (course.part skill)).sum

/-- Learning the DAG takes no more than this, added up over everything new. -/
def EffortWithin (limit : Nat) : Prop := ∃ each : Skill → Entry Mark → Nat, (∀ skill ∈ course.dag.vertices, Within (known course skill) (course.part skill) (each skill)) ∧
  (course.dag.vertices.map fun skill => ((fresh (known course skill) (course.part skill)).map (each skill)).sum).sum ≤ limit

/-- While learning the DAG, nothing new ever takes more than this at once. -/
def LearningWithin (limit : Nat) : Prop := ∀ skill ∈ course.dag.vertices, Within (known course skill) (course.part skill) fun _ => limit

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
    least (known one skill) (one.part skill) = least (known other skill) (other.part skill) ∧
      ∀ limit, Within (known other skill) (other.part skill) limit → Within (known one skill) (one.part skill) limit := by
  have before : ∀ earlier, one.dag.before earlier skill ↔ other.dag.before earlier skill := fun earlier => alike.before earlier skill (.inl rfl)
  have known_ : ∀ entry, entry ∈ known one skill ↔ entry ∈ known other skill := by
    intro entry
    simp only [known, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    refine exists_congr fun earlier => ⟨fun ⟨⟨_, here⟩, there⟩ => ?_, fun ⟨⟨_, here⟩, there⟩ => ?_⟩
    · exact ⟨⟨(other.dag.ends _ _ ((before _).mp here)).1, (before _).mp here⟩, alike.part earlier (.inr here) ▸ there⟩
    · have here := (before _).mpr here
      exact ⟨⟨(one.dag.ends _ _ here).1, here⟩, (alike.part earlier (.inr here)).symm ▸ there⟩
  have part_ : ∀ entry, entry ∈ one.part skill ↔ entry ∈ other.part skill := fun entry => by rw [alike.part skill (.inl rfl)]
  exact ⟨((fresh_perm known_ part_).map _).sum_nat, fun _ within => within.same known_ part_⟩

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

/-- Whatever limit holds for what the other DAG takes also holds for this one: for the effort and the load of learning it, and for the load and the work in every problem of the tasks. And
the least that it takes is no more. -/
structure NoWorse (one other : Plan tasks) : Prop where
  least : leastEffort one.course ≤ leastEffort other.course
  effort : ∀ limit, EffortWithin other.course limit → EffortWithin one.course limit
  load : ∀ limit, LearningWithin other.course limit → LearningWithin one.course limit
  doing : ∀ tag input limit, LoadWithin other.course (other.question tag input) limit → LoadWithin one.course (one.question tag input) limit
  work : ∀ tag input limit, WorkWithin other.course (other.question tag input) limit → WorkWithin one.course (one.question tag input) limit

/-- No worse in anything, and better in something. If each of two DAGs is better in something, neither is better than the other. -/
def Better (one other : Plan tasks) : Prop := NoWorse one other ∧ ¬ NoWorse other one

theorem NoWorse.refl (plan : Plan tasks) : NoWorse plan plan := ⟨Nat.le_refl _, fun _ => id, fun _ => id, fun _ _ _ => id, fun _ _ _ => id⟩

theorem NoWorse.trans {one two three : Plan tasks} (first : NoWorse one two) (second : NoWorse two three) : NoWorse one three :=
  ⟨Nat.le_trans first.least second.least, fun limit within => first.effort limit (second.effort limit within), fun limit within => first.load limit (second.load limit within),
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
