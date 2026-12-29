import Helping

/-! A fast way to work out the numbers in `Effort.lean`.

There, the numbers are averages over every way of working on. When five marks can be written in any order, there are 120 ways, and a longer
question has too many to list. But the page looks the same in the end, whatever the order was. So here each situation that the learner can
get into is looked at only once, and its numbers come from those of the situations that can follow it.

The definitions in `Effort.lean` stay what they are. This file proves that the fast way gives the same numbers for `learning`, `load` and
`use`. From here on, `#eval` works them out in the fast way by itself, and so does `decide +kernel` for `Answers` and `Masters`. For a proof about
the numbers, use `work_out`.

Only the section on what the ways of working on come to depends on how effort is counted. -/

set_option autoImplicit false

namespace Ink

/-! Sharing. -/

/-- Something to calculate for a situation from what it is for the situations that can come next. -/
structure Plan (State Node Value : Type) where
  /-- What there is to know about a situation by itself. -/
  look : State → Node
  next : Node → List State
  last : Node → Value
  value : Node → List Value → Value

section Plan

variable {State Node Value : Type} 

/-- What it is for a situation, this many moves before the end. -/
def Plan.direct (plan : Plan State Node Value) : Nat → State → Value
  | 0, state => plan.last (plan.look state)
  | count + 1, state => plan.value (plan.look state) ((plan.next (plan.look state)).map (plan.direct count))

variable [DecidableEq State] (plan : Plan State Node Value)

def lookUp (state : State) : List (State × Value) → Option Value
  | [] => none
  | (other, value) :: rest => if other = state then some value else lookUp state rest

/-- The same for several situations at once, where each situation that can come next is only calculated once. -/
def Plan.shared (plan : Plan State Node Value) : Nat → List State → List Value
  | 0, level => level.map fun state => plan.last (plan.look state)
  | count + 1, level =>
    let nodes := level.map plan.look
    let below := (nodes.flatMap plan.next).eraseDups
    let values := below.zip (plan.shared count below)
    nodes.map fun node => plan.value node ((plan.next node).filterMap (lookUp · values))

theorem lookUp_zip (value : State → Value) {state : State} : ∀ {states : List State}, state ∈ states → lookUp state (states.zip (states.map value)) = some (value state)
  | other :: rest, member => by
    simp only [List.map_cons, List.zip_cons_cons, lookUp]
    split
    · rename_i same; rw [same]
    · rename_i different
      exact lookUp_zip value ((List.mem_cons.mp member).resolve_left fun same => different same.symm)

theorem filterMap_some {One Other : Type} {part : One → Option Other} {whole : One → Other} : ∀ {items : List One}, (∀ item ∈ items, part item = some (whole item)) →
    items.filterMap part = items.map whole
  | [], _ => rfl
  | item :: _, all => by
    rw [List.filterMap_cons, all item List.mem_cons_self, List.map_cons]
    exact congrArg _ (filterMap_some fun other member => all other (List.mem_cons_of_mem _ member))

theorem Plan.shared_eq : ∀ (count : Nat) (level : List State), plan.shared count level = level.map (plan.direct count)
  | 0, _ => rfl
  | count + 1, level => by
    simp only [Plan.shared, Plan.shared_eq count, List.map_map]
    refine List.map_congr_left fun state member => ?_
    simp only [Function.comp, Plan.direct]
    refine congrArg _ (filterMap_some fun next there => ?_)
    exact lookUp_zip _ (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨state, member, rfl⟩, there⟩))

end Plan

variable {Mark Question : Type} [DecidableEq Mark]

theorem flatMap_perm {One Other : Type} {first second : One → List Other} : ∀ (items : List One), (∀ item ∈ items, (first item).Perm (second item)) →
    (items.flatMap first).Perm (items.flatMap second)
  | [], _ => .refl _
  | item :: items, each => by
    simp only [List.flatMap_cons]
    exact (each item List.mem_cons_self).append (flatMap_perm items fun other member => each other (List.mem_cons_of_mem _ member))

/-! The order in which marks were written makes no difference. -/

/-- The same marks are on the page and in mind. -/
structure Alike (one other : Work Mark) : Prop where
  mind : one.mind = other.mind
  page : one.page.Perm other.page
  seen : ∀ place, one.page.at place = other.page.at place

section Alike

variable {one other : Work Mark} (alike : Alike one other)
include alike

theorem Alike.looks (place : Site) : ∀ (sees : List (Site × Option (Sign Mark))) (names : Names Mark), looks one.page place sees names = looks other.page place sees names
  | [], _ => rfl
  | (far, sign) :: rest, names => by
    unfold Ink.looks
    rw [alike.seen]
    split
    · exact Alike.looks place rest names
    · exact congrArg _ (funext fun names => Alike.looks place rest names)
    · rfl

theorem Alike.moves (all : List (Step Mark)) : (moves all one).Perm (moves all other) := by
  unfold Ink.moves
  refine flatMap_perm _ fun step _ => ?_
  have here : ∀ place, step.here one place = step.here other place := fun place => by
    have does : ∀ names, step.does.here one place names = step.does.here other place names := fun names => by
      unfold Doing.here; split <;> simp only [alike.seen, alike.mind]
    simp only [Step.here, Step.fits, alike.looks, alike.mind, does]
  simp only [here]
  refine List.Perm.flatMap_right _ ?_
  unfold Step.places
  split
  · exact alike.page.map _
  · exact .refl _

theorem Alike.stops (limit : Limit Mark) (move : Move Mark) : limit.stops one move = limit.stops other move := by
  simp only [Limit.stops, alike.looks]

theorem Alike.choices (all : List (Entry Mark)) : (choices all one).Perm (choices all other) := by
  refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).mpr fun move => ?_
  simp only [List.mem_eraseDups, List.mem_filter, (alike.moves _).mem_iff, alike.stops]

theorem Alike.stopsSome (all : List (Entry Mark)) (entry : Entry Mark) : entry.stopsSome all one = entry.stopsSome all other := by
  cases entry with
  | step _ => rfl
  | limit limit => simp only [Entry.stopsSome, alike.stops]; exact (alike.moves _).any_eq

theorem Alike.after (act : Act Mark) : Alike (one.after act) (other.after act) := by
  unfold Work.after
  rw [alike.mind]
  split
  · refine ⟨rfl, alike.page.cons _, fun place => ?_⟩
    have := alike.seen place
    simp only [Page.at, List.find?_cons] at this ⊢
    split <;> simp_all
  · exact ⟨rfl, alike.page, alike.seen⟩

theorem Alike.busy (all : List (Entry Mark)) (move : Move Mark) : busy all one move = busy all other move := by
  unfold Ink.busy
  rw [alike.mind]
  congr 1
  have options_ : (options (rules all) one).Perm (options (rules all) other) := by
    refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).mpr fun act => ?_
    constructor <;> intro can <;> obtain ⟨move, there, rfl⟩ := options_moves can
    · exact moves_options ((alike.moves _).mem_iff.mp there)
    · exact moves_options ((alike.moves _).mem_iff.mpr there)
  have := (options_.filter fun act => act ≠ move.act ∧ (∃ other_ ∈ Ink.choices all one, other_.act = act) ∧ ∀ other_ ∈ Ink.choices all (one.after move.act), other_.act ≠ act).length_eq
  rw [this]
  simp only [(alike.choices all).mem_iff, ((alike.after move.act).choices all).mem_iff]

theorem Alike.ways (all : List (Entry Mark)) (count : Nat) : (ways all count one).Perm (ways all count other) := by
  induction count generalizing one other with
  | zero => exact .refl _
  | succ count ih =>
    have perm := alike.choices all
    have length := perm.length_eq
    unfold Ink.ways
    split
    · rename_i none_; rw [none_] at perm; rw [perm.symm.eq_nil]
    · rename_i some_
      split
      · rename_i none_; rw [none_] at perm; exact absurd perm.eq_nil some_
      · rw [length]
        exact (perm.flatMap_right _).trans (flatMap_perm _ fun move _ => (ih (alike.after move.act)).map _)

end Alike

/-- The same limits were noticed. -/
def SeenAlike (all one other : List (Entry Mark)) : Prop := ∀ limit : Limit Mark, .limit limit ∈ all → (Entry.limit limit ∈ one ↔ Entry.limit limit ∈ other)

theorem SeenAlike.noticed {all seen seen' : List (Entry Mark)} (same : SeenAlike all seen seen') {one other : Work Mark} (alike : Alike one other) :
    noticed all seen one = noticed all seen' other := by
  refine List.filter_congr fun entry member => ?_
  rw [alike.stopsSome]
  cases entry with
  | step _ => rfl
  | limit limit => simp only [same limit member]

theorem timeline_same {all : List (Entry Mark)} : ∀ (way : List (Move Mark)) {seen seen' : List (Entry Mark)} {one other : Work Mark},
    SeenAlike all seen seen' → Alike one other → timeline all seen one way = timeline all seen' other way
  | [], _, _, _, _, same, alike => by simp only [timeline, same.noticed alike]
  | move :: later, _, _, _, _, same, alike => by
    simp only [timeline, same.noticed alike, alike.busy]
    exact congrArg _ (timeline_same later (fun limit member => by simp only [List.mem_append, same limit member]) (alike.after _))

/-- Write a mark among the others in a fixed order, so that pages that were written in different orders look the same. -/
def insertMark (mark : Site × Mark) : Page Mark → Page Mark
  | [] => [mark]
  | other :: rest => if mark.1.1 < other.1.1 ∨ mark.1.1 = other.1.1 ∧ mark.1.2 < other.1.2 then mark :: other :: rest else other :: insertMark mark rest

def Work.sorted (work : Work Mark) (act : Act Mark) : Work Mark :=
  let mind := work.mind.filter (· ∉ act.drops)
  match act.done with
  | .written site mark => ⟨insertMark (site, mark) work.page, mind⟩
  | .held mark => ⟨work.page, mind ++ [mark]⟩

omit [DecidableEq Mark] in
theorem insertMark_perm (mark : Site × Mark) : ∀ page : Page Mark, (mark :: page).Perm (insertMark mark page)
  | [] => .refl _
  | other :: rest => by
    unfold insertMark
    split
    · exact .refl _
    · exact (List.Perm.swap _ _ _).trans ((insertMark_perm mark rest).cons _)

omit [DecidableEq Mark] in
theorem insertMark_at {site : Site} {mark : Mark} (place : Site) : ∀ {page : Page Mark}, page.at site = none → Page.at ((site, mark) :: page) place = (insertMark (site, mark) page).at place
  | [], _ => rfl
  | other :: rest, blank => by
    unfold insertMark
    split
    · rfl
    · simp only [Page.at, List.find?_cons, Option.map_eq_none_iff] at blank
      split at blank
      · cases blank
      · rename_i away
        have := insertMark_at (mark := mark) place (page := rest) (by simp only [Page.at, Option.map_eq_none_iff]; exact blank)
        simp only [Page.at, List.find?_cons] at this ⊢
        by_cases here : other.1 = place
        · have : site ≠ place := fun same => by simp [here, same] at away
          simp [here, this]
        · simp only [here, decide_false]; exact this

theorem sorted_alike {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) : Alike (work.after move.act) (work.sorted move.act) := by
  obtain ⟨_, offers⟩ := mem_moves (choices_sub can)
  obtain ⟨place, _, offers⟩ := List.mem_flatMap.mp offers
  obtain ⟨found, _, offers⟩ := List.mem_filterMap.mp offers
  simp only [Option.map_eq_some_iff] at offers
  obtain ⟨done, does, same⟩ := offers
  rw [← same]
  unfold Work.after Work.sorted
  cases done with
  | held mark => exact ⟨rfl, .refl _, fun _ => rfl⟩
  | written site mark =>
    refine ⟨rfl, insertMark_perm _ _, fun other => insertMark_at other ?_⟩
    unfold Doing.here at does
    split at does <;> obtain ⟨this, _, does⟩ := Option.bind_eq_some_iff.mp does <;> split at does <;> simp at does
    rename_i blank
    exact does.1 ▸ blank

/-! All ways of working on, summed up. -/

/-- What the learner goes through in each way of working on, and how likely it is. -/
def runs (all : List (Entry Mark)) (count : Nat) (seen : List (Entry Mark)) (work : Work Mark) : Weights (List (Moment Mark)) :=
  (ways all count work).map fun way => (timeline all seen work way.1, way.2)

/-- The sum over a distribution. -/
def summed {Item : Type} (weights : Weights Item) (value : Item → Rat) : Rat := (weights.map fun pair => pair.2 * value pair.1).sum

theorem runs_alike {all : List (Entry Mark)} {count : Nat} {seen seen' : List (Entry Mark)} {one other : Work Mark}
    (same : SeenAlike all seen seen') (alike : Alike one other) : (runs all count seen one).Perm (runs all count seen' other) := by
  unfold runs
  simp only [timeline_same _ same alike]
  exact (alike.ways all count).map _

theorem runs_end {all : List (Entry Mark)} {count : Nat} {seen : List (Entry Mark)} {work : Work Mark} (over : count = 0 ∨ choices all work = []) :
    runs all count seen work = [([⟨noticed all seen work, 0⟩], 1)] := by
  unfold runs ways
  cases count with
  | zero => rfl
  | succ count => simp only [over.resolve_left (by omega)]; rfl

theorem runs_next {all : List (Entry Mark)} {count : Nat} {seen : List (Entry Mark)} {work : Work Mark} (some_ : choices all work ≠ []) :
    runs all (count + 1) seen work = (choices all work).flatMap fun move => (runs all count (noticed all seen work ++ seen) (work.after move.act)).map fun run =>
      (⟨.step move.step :: noticed all seen work, busy all work move⟩ :: run.1, run.2 / ((choices all work).length : Rat)) := by
  unfold runs
  rw [ways]
  split
  · contradiction
  · simp only [List.map_flatMap, List.map_map]; rfl

theorem runs_some {all : List (Entry Mark)} {count : Nat} {seen : List (Entry Mark)} {work : Work Mark} : runs all count seen work ≠ [] := by
  simp [runs, ways_some]

section Sums

variable {Item Other : Type}

theorem summed_perm {one other : Weights Item} (same : one.Perm other) (value : Item → Rat) : summed one value = summed other value :=
  sum_perm (fun pair : Item × Rat => pair.2 * value pair.1) same

theorem sum_scaled (value : Item → Rat) (by_ : Rat) : ∀ items : List Item, (items.map fun item => value item / by_).sum = (items.map value).sum / by_
  | [] => by simp [Rat.div_def]
  | item :: rest => by simp only [List.map_cons, List.sum_cons, sum_scaled value by_ rest]; simp only [Rat.div_def]; grind

theorem sum_added (one other : Item → Rat) : ∀ items : List Item, (items.map fun item => one item + other item).sum = (items.map one).sum + (items.map other).sum
  | [] => (Rat.add_zero 0).symm
  | item :: rest => by simp only [List.map_cons, List.sum_cons, sum_added one other rest]; grind

theorem summed_added (weights : Weights Item) (one other : Item → Rat) : summed weights (fun item => one item + other item) = summed weights one + summed weights other := by
  unfold summed
  rw [← sum_added]
  exact congrArg List.sum (List.map_congr_left fun pair _ => by grind)

theorem summed_const (weights : Weights Item) (value : Rat) : summed weights (fun _ => value) = (weights.map (·.2)).sum * value := sum_const value

theorem summed_congr {weights : Weights Item} {one other : Item → Rat} (same : ∀ pair ∈ weights, one pair.1 = other pair.1) : summed weights one = summed weights other :=
  congrArg List.sum (List.map_congr_left fun pair member => congrArg _ (same pair member))

/-- The sum over what comes of each move, when all moves are equally likely. -/
theorem summed_next (moves : List Other) (after : Other → Weights Item) (first : Other → Item → Item) (size : Rat) (value : Item → Rat) :
    summed (moves.flatMap fun move => (after move).map fun run => (first move run.1, run.2 / size)) value =
      (moves.map fun move => summed (after move) fun run => value (first move run)).sum / size := by
  induction moves with
  | nil => simp [summed, Rat.div_def]
  | cons move rest ih =>
    have here : summed ((after move).map fun run => (first move run.1, run.2 / size)) value = (summed (after move) fun run => value (first move run)) / size := by
      unfold summed
      rw [← sum_scaled, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun pair _ => by simp only [Function.comp, Rat.div_def]; grind)
    have parts : ∀ one other : Weights Item, summed (one ++ other) value = summed one value + summed other value := fun one other => by
      simp only [summed, List.map_append, List.sum_append]
    rw [List.flatMap_cons, parts, ih, here, List.map_cons, List.sum_cons]
    simp only [Rat.div_def]; grind

end Sums

/-- Something is sure to happen. -/
theorem runs_sure {all : List (Entry Mark)} : ∀ {count : Nat} {seen : List (Entry Mark)} {work : Work Mark}, ((runs all count seen work).map (·.2)).sum = 1
  | 0, _, _ => by rw [runs_end (.inl rfl)]; exact Rat.add_zero 1
  | count + 1, seen, work => by
    by_cases none_ : choices all work = []
    · rw [runs_end (.inr none_)]; exact Rat.add_zero 1
    · have := summed_next (choices all work) (fun move => runs all count (noticed all seen work ++ seen) (work.after move.act))
        (fun move run => ⟨.step move.step :: noticed all seen work, busy all work move⟩ :: run) (choices all work).length fun _ => 1
      rw [← runs_next none_] at this
      simp only [summed_const, Rat.mul_one, runs_sure (count := count)] at this
      rw [this]
      have size : ((choices all work).length : Rat) ≠ 0 := by
        have := List.length_pos_iff.mpr none_
        exact_mod_cast (by omega : (choices all work).length ≠ 0)
      have : ((choices all work).map fun _ => (1 : Rat)).sum = (choices all work).length := by
        generalize choices all work = moves
        induction moves with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; grind
      rw [this, Rat.div_def, Rat.mul_inv_cancel _ size]

/-! The highest value. -/

theorem highest_perm {one other : List Nat} (same : ∀ value, value ∈ one ↔ value ∈ other) : highest one = highest other :=
  Nat.le_antisymm (highest_le_of fun value member => le_highest ((same value).mp member) (Nat.le_refl _))
    (highest_le_of fun value member => le_highest ((same value).mpr member) (Nat.le_refl _))

/-! What the ways of working on come to. This is the only part that depends on how effort is counted. -/

/-- The numbers for a distribution over what the learner goes through. The lists have one item for each new entry. -/
structure Reckoning where
  /-- The average work. -/
  work : Rat
  /-- How likely it is that the entry comes up, and the average charge for it. -/
  costs : List (Rat × Rat)
  /-- The highest load. -/
  peak : Nat
  /-- Which new entries come up together in some way of working on. -/
  later : List (List Bool)

/-- When nothing is left to do, the learner may still notice limits. -/
def Reckoning.last (parts : List Nat) (noticed : List Bool) : Reckoning where
  work := 0
  costs := (noticed.zip parts).map fun new => if new.1 then (1, (new.2 : Rat)) else (0, 0)
  peak := ((noticed.zip parts).map fun new => if new.1 then new.2 else 0).sum
  later := [noticed]

/-- One step first, in which these new entries are used, and then the rest. -/
def Reckoning.before (parts : List Nat) (uses : List Bool) (busy : Nat) (rest : Reckoning) : Reckoning where
  work := busy + rest.work
  costs := ((uses.zip parts).zip rest.costs).map fun new => if new.1.1 then (1, (new.1.2 : Rat) + new.2.2) else (new.2.1, new.2.1 + new.2.2)
  peak := max (busy + highest (rest.later.map fun later => (((uses.zip parts).zip later).map fun new => if new.1.1 then new.1.2 else if new.2 then 1 else 0).sum)) rest.peak
  later := rest.later.map fun later => (uses.zip later).map fun new => new.1 || new.2

/-- One of these, all equally likely. -/
def Reckoning.either (parts : List Nat) (each : List Reckoning) : Reckoning where
  work := (each.map (·.work)).sum / each.length
  costs := (each.foldr (fun one all => (one.costs.zip all).map fun both => (both.1.1 + both.2.1, both.1.2 + both.2.2)) (parts.map fun _ => (0, 0))).map
    fun sums => (sums.1 / each.length, sums.2 / each.length)
  peak := highest (each.map (·.peak))
  later := (each.flatMap (·.later)).eraseDups

/-- The entry comes up. -/
def up (entry : Entry Mark) (items : List (Moment Mark)) : Bool := items.any (entry ∈ ·.uses)

/-- The numbers are right for this distribution. -/
structure Reckons (new : List (Entry Mark)) (runs : Weights (List (Moment Mark))) (this : Reckoning) : Prop where
  work : this.work = summed runs fun items => (((items.map (·.busy)).sum : Nat) : Rat)
  costs : this.costs = new.map fun entry => (summed runs fun items => if up entry items then 1 else 0, summed runs fun items => (charge entry items : Rat))
  peak : this.peak = highest (runs.map fun run => peak new run.1)
  later : ∀ mask, mask ∈ this.later ↔ ∃ run ∈ runs, mask = new.map (up · run.1)

theorem zip_same {One Other Item : Type} (one : Item → One) (other : Item → Other) (items : List Item) :
    (items.map one).zip (items.map other) = items.map fun item => (one item, other item) := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem Reckons.perm {new : List (Entry Mark)} {one other : Weights (List (Moment Mark))} {this : Reckoning} (reckons : Reckons new one this) (same : one.Perm other) :
    Reckons new other this where
  work := reckons.work.trans (summed_perm same _)
  costs := by simp only [reckons.costs, summed_perm same]
  peak := reckons.peak.trans (highest_perm fun value => (same.map _).mem_iff)
  later mask := (reckons.later mask).trans (exists_congr fun run => and_congr_left fun _ => same.mem_iff)

theorem Reckons.last (new uses : List (Entry Mark)) :
    Reckons new [([⟨uses, 0⟩], 1)] (.last (new.map Entry.parts) (new.map fun entry => decide (entry ∈ uses))) where
  work := by simp [Reckoning.last, summed, Rat.add_zero]
  costs := by
    simp only [Reckoning.last, zip_same, List.map_map]
    refine List.map_congr_left fun entry _ => ?_
    by_cases here : entry ∈ uses <;> simp [here, summed, up, charge, newness, Rat.add_zero]
  peak := by
    simp only [Reckoning.last, zip_same, List.map_map, List.map_cons, List.map_nil, highest, Ink.peak, demand, Nat.zero_add, Nat.max_zero]
    refine congrArg List.sum (List.map_congr_left fun entry _ => ?_)
    by_cases here : entry ∈ uses <;> simp [here, newness]
  later mask := by simp [Reckoning.last, up]

theorem highest_added {Item : Type} (more : Nat) (one other : Item → Nat) : ∀ {items : List Item}, items ≠ [] →
    highest (items.map fun item => max (more + one item) (other item)) = max (more + highest (items.map one)) (highest (items.map other))
  | [item], _ => by simp [highest]
  | item :: next :: rest, _ => by
    have := highest_added more one other (items := next :: rest) (by simp)
    have apart : ∀ value : Item → Nat, highest ((item :: next :: rest).map value) = max (value item) (highest ((next :: rest).map value)) := fun _ => rfl
    rw [apart, apart, apart, this]; omega

theorem Reckons.before {new : List (Entry Mark)} {runs : Weights (List (Moment Mark))} {rest : Reckoning} (reckons : Reckons new runs rest) (item : Moment Mark)
    (some_ : runs ≠ []) (sure : (runs.map (·.2)).sum = 1) :
    Reckons new (runs.map fun run => (item :: run.1, run.2)) (.before (new.map Entry.parts) (new.map fun entry => decide (entry ∈ item.uses)) item.busy rest) := by
  have through : ∀ value : List (Moment Mark) → Rat, summed (runs.map fun run => (item :: run.1, run.2)) value = summed runs fun items => value (item :: items) := fun value => by
    simp only [summed, List.map_map]; rfl
  refine ⟨?_, ?_, ?_, fun mask => ?_⟩
  · simp only [Reckoning.before, through, List.map_cons, List.sum_cons, Rat.natCast_add, summed_added, summed_const, sure, Rat.one_mul, reckons.work]
  · simp only [Reckoning.before, through, reckons.costs, zip_same, List.map_map]
    refine List.map_congr_left fun entry _ => ?_
    simp only [Function.comp, up, List.any_cons, charge, newness, Rat.natCast_add, summed_added]
    by_cases here : entry ∈ item.uses
    · simp [here, summed_const, sure]
    · simp only [here, decide_false, Bool.false_eq_true, ite_false, Bool.false_or, Prod.mk.injEq]
      refine ⟨rfl, congrArg (· + _) (summed_congr fun run _ => ?_)⟩
      by_cases later : (run.1.any fun item => decide (entry ∈ item.uses)) = true <;> simp [later]
  · simp only [Reckoning.before, List.map_map]
    have := highest_added item.busy (fun run : List (Moment Mark) × Rat => (new.map (newness · item run.1)).sum) (fun run => Ink.peak new run.1) some_
    simp only [Function.comp_def, Ink.peak, demand, this, reckons.peak]
    congr 2
    refine highest_perm fun value => ?_
    simp only [List.mem_map, reckons.later]
    have same : ∀ run : List (Moment Mark) × Rat, ((((new.map fun entry => decide (entry ∈ item.uses)).zip (new.map Entry.parts)).zip (new.map (up · run.1))).map fun new =>
        if new.1.1 then new.1.2 else if new.2 then 1 else 0).sum = (new.map (newness · item run.1)).sum := fun run => by
      simp only [zip_same, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun entry _ => ?_)
      simp [newness, up]
    constructor
    · rintro ⟨_, ⟨run, member, rfl⟩, rfl⟩; exact ⟨run, member, (same run).symm⟩
    · rintro ⟨run, member, rfl⟩; exact ⟨_, ⟨run, member, rfl⟩, same run⟩
  · simp only [Reckoning.before, List.mem_map, reckons.later]
    have same : ∀ run : List (Moment Mark) × Rat, (((new.map fun entry => decide (entry ∈ item.uses)).zip (new.map (up · run.1))).map fun new => new.1 || new.2) =
        new.map (up · (item :: run.1)) := fun run => by simp only [zip_same, List.map_map, up, List.any_cons]; rfl
    constructor
    · rintro ⟨_, ⟨run, member, rfl⟩, rfl⟩; exact ⟨_, ⟨run, member, rfl⟩, same run⟩
    · rintro ⟨_, ⟨run, member, rfl⟩, rfl⟩; exact ⟨_, ⟨run, member, rfl⟩, same run⟩

theorem highest_append : ∀ one other : List Nat, highest (one ++ other) = max (highest one) (highest other)
  | [], _ => by simp [highest]
  | value :: rest, other => by simp only [List.cons_append, highest, highest_append rest other]; omega

theorem highest_flatMap {Item : Type} (parts : Item → List Nat) : ∀ items : List Item, highest (items.flatMap parts) = highest (items.map fun item => highest (parts item))
  | [] => rfl
  | item :: rest => by simp only [List.flatMap_cons, highest_append, List.map_cons, highest, highest_flatMap parts rest]

theorem Reckons.either {Item : Type} {new : List (Entry Mark)} (items : List Item) {runs : Item → Weights (List (Moment Mark))} {each : Item → Reckoning}
    (reckons : ∀ item ∈ items, Reckons new (runs item) (each item)) :
    Reckons new (items.flatMap fun item => (runs item).map fun run => (run.1, run.2 / (items.length : Rat))) (.either (new.map Entry.parts) (items.map each)) := by
  have through := fun value => summed_next items runs (fun _ run => run) items.length value
  refine ⟨?_, ?_, ?_, fun mask => ?_⟩
  · simp only [Reckoning.either, through, List.map_map, List.length_map]
    exact congrArg (fun values => List.sum values / _) (List.map_congr_left fun item member => (reckons item member).work)
  · simp only [Reckoning.either, through, List.length_map, List.foldr_map]
    have sums : items.foldr (fun one all => ((each one).costs.zip all).map fun both => (both.1.1 + both.2.1, both.1.2 + both.2.2)) ((new.map Entry.parts).map fun _ => ((0 : Rat), (0 : Rat))) =
        new.map fun entry => ((items.map fun item => summed (runs item) fun items => if up entry items then 1 else 0).sum,
          (items.map fun item => summed (runs item) fun items => (charge entry items : Rat)).sum) := by
      clear through
      induction items with
      | nil => simp
      | cons item rest ih =>
        rw [List.foldr_cons, ih fun other member => reckons other (List.mem_cons_of_mem _ member), (reckons item List.mem_cons_self).costs, zip_same, List.map_map]
        rfl
    rw [sums, List.map_map]; rfl
  · simp only [Reckoning.either, List.map_map, List.map_flatMap, highest_flatMap]
    exact congrArg highest (List.map_congr_left fun item member => (reckons item member).peak)
  · simp only [Reckoning.either, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨item, member, rfl⟩, inside⟩
      obtain ⟨run, there, rfl⟩ := ((reckons item member).later mask).mp inside
      exact ⟨_, ⟨item, member, run, there, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨item, member, run, there, rfl⟩, rfl⟩
      exact ⟨_, ⟨item, member, rfl⟩, ((reckons item member).later _).mpr ⟨run, there, rfl⟩⟩

/-! The calculation. -/

/-- What there is to know about a situation by itself. The lists of truth values have one item for each new entry. -/
structure Scene (Mark : Type) where
  work : Work Mark
  /-- The moves to choose from, and which new rule each one uses. -/
  now : List (Move Mark × List Bool)
  /-- Which new limits are noticed now for the first time. -/
  noticed : List Bool
  /-- The limits that have been noticed after this. -/
  seen : List (Entry Mark)

/-- What is calculated for a situation. -/
structure Tally (Mark : Type) where
  /-- What the learner can do now. -/
  acts : List (Act Mark)
  /-- The work always ends with a right answer. -/
  right : Bool
  reckoning : Reckoning

/-- This is that rule. What the rules do is compared first, because that is usually different. -/
def Entry.is (rule : Step Mark) : Entry Mark → Bool
  | .step other => other.does = rule.does && other = rule
  | .limit _ => false

theorem is_eq (entry : Entry Mark) (rule : Step Mark) : entry.is rule = decide (entry = .step rule) := by
  cases entry with
  | limit => simp [Entry.is]
  | step other => rw [Bool.eq_iff_iff]; simp only [Entry.is, Bool.and_eq_true, decide_eq_true_eq, Entry.step.injEq]; exact ⟨And.right, fun same => ⟨same ▸ rfl, same⟩⟩

/-- The rules, and for each one which new entry it is. -/
def markedRules (all new : List (Entry Mark)) : List (Step Mark × List Bool) := (rules all).map fun rule => (rule, new.map fun entry => entry.is rule)

/-- Where a rule can be used. Only places with the first mark that it looks for are worth a closer look. -/
def Step.likely (step : Step Mark) (page : Page Mark) : List Site :=
  match step.sees.find? (·.2.isSome) with
  | some (far, some (.mark mark)) => (page.filter (·.2 = mark)).map fun item => (item.1.1 - far.1, item.1.2 - far.2)
  | _ => step.places page

/-- All that this rule offers now. -/
def Step.offers (step : Step Mark) (work : Work Mark) : List (Move Mark) :=
  (step.likely work.page).flatMap fun place => (step.here work place).map (⟨step, place, ·⟩)

def scene (all new : List (Entry Mark)) (marked : List (Step Mark × List Bool)) (now : Work Mark × List (Entry Mark)) : Scene Mark :=
  let offered := marked.flatMap fun rule => (rule.1.offers now.1).map (·, rule.2)
  let limits := limits all
  let noticed := (limits.filter fun limit => (offered.any fun move => limit.stops now.1 move.1) && .limit limit ∉ now.2).map Entry.limit
  { work := now.1
    now := (offered.filter fun move => !limits.any (·.stops now.1 move.1)).eraseDups
    noticed := new.map fun entry => decide (entry ∈ noticed)
    seen := if noticed = [] then now.2 else (limits.map Entry.limit).filter fun entry => entry ∈ noticed ∨ entry ∈ now.2 }

/-- The numbers of all the ways of working on from any situation. -/
def tallyPlan (all new : List (Entry Mark)) (right : Page Mark → Bool) : Plan (Work Mark × List (Entry Mark)) (Scene Mark) (Tally Mark) :=
  let marked := markedRules all new
  let parts := new.map Entry.parts
  let last (scene : Scene Mark) : Tally Mark :=
    ⟨(scene.now.map (·.1.act)).eraseDups, scene.now.isEmpty && right scene.work.page, .last parts scene.noticed⟩
  { look := scene all new marked
    next scene := scene.now.map fun move => (scene.work.sorted move.1.act, scene.seen)
    last
    value scene after := if scene.now.isEmpty then last scene else
      let acts := (scene.now.map (·.1.act)).eraseDups
      let each := (scene.now.zip after).map fun (move, rest) =>
        let ruledOut := acts.filter fun act => act ≠ move.1.act ∧ act ∉ rest.acts
        rest.reckoning.before parts ((move.2.zip scene.noticed).map fun new => new.1 || new.2) (1 + scene.work.mind.length + ruledOut.length)
      ⟨acts, after.all (·.right), .either parts each⟩ }

section Scene

variable {all new : List (Entry Mark)} {now : Work Mark × List (Entry Mark)}

omit [DecidableEq Mark] in
theorem sees_first {page : Page Mark} [DecidableEq Mark] {place : Site} {far : Site} {mark : Mark} : ∀ {sees : List (Site × Option (Sign Mark))} {names last : Names Mark},
    (far, some (Sign.mark mark)) ∈ sees → looks page place sees names = some last → page.at (shift place far) = some mark
  | (far', sign) :: rest, names, last, member, found => by
    unfold looks at found
    rcases List.mem_cons.mp member with same | there
    · cases same
      split at found
      · contradiction
      · rename_i sign' seen same here
        cases same
        obtain ⟨_, read, _⟩ := Option.bind_eq_some_iff.mp found
        simp only [Sign.read] at read
        split at read
        · rename_i same; rw [here, same]
        · cases read
      · cases found
    · split at found
      · exact sees_first there found
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found; exact sees_first there found
      · cases found

theorem mem_offers {step : Step Mark} {work : Work Mark} {move : Move Mark} : move ∈ step.offers work ↔ move ∈ moves [step] work := by
  simp only [Step.offers, moves, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap]
  refine exists_congr fun place => and_congr_left fun here => ?_
  unfold Step.likely Step.places
  split
  · rename_i far mark first
    simp only [first, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨item, ⟨member, _⟩, same⟩; exact ⟨item, member, same⟩
    · rintro ⟨item, _, same⟩
      obtain ⟨act, can, _⟩ := List.mem_map.mp here
      obtain ⟨found, fits, _⟩ := List.mem_filterMap.mp can
      unfold Step.fits at fits
      split at fits
      · cases fits
      · rename_i seen
        have := sees_first (List.mem_of_find?_eq_some first) seen
        simp only [Page.at, Option.map_eq_some_iff] at this
        obtain ⟨other, there, rfl⟩ := this
        have at_ := List.find?_some there
        simp only [decide_eq_true_eq] at at_
        refine ⟨other, ⟨List.mem_of_find?_eq_some there, rfl⟩, ?_⟩
        rw [at_]; simp only [shift]; ext <;> simp <;> omega
  · rfl

theorem mem_offered {pair : Move Mark × List Bool} : pair ∈ ((markedRules all new).flatMap fun rule => (rule.1.offers now.1).map (·, rule.2)) ↔
    pair ∈ (moves (rules all) now.1).map fun move => (move, new.map fun entry => decide (entry = .step move.step)) := by
  simp only [markedRules, is_eq, List.mem_flatMap, List.mem_map, mem_offers]
  constructor
  · rintro ⟨_, ⟨step, there, rfl⟩, move, member, rfl⟩
    have := (mem_moves member).1
    simp only [List.mem_singleton] at this
    refine ⟨move, ?_, by rw [this]⟩
    simp only [moves, List.flatMap_cons, List.flatMap_nil, List.append_nil] at member
    exact List.mem_flatMap.mpr ⟨step, there, member⟩
  · rintro ⟨move, member, rfl⟩
    obtain ⟨step, there, member⟩ := List.mem_flatMap.mp member
    refine ⟨_, ⟨step, there, rfl⟩, move, by simpa [moves] using member, ?_⟩
    obtain ⟨_, _, member⟩ := List.mem_flatMap.mp member
    obtain ⟨_, _, same⟩ := List.mem_map.mp member
    rw [← same]

/-- The moves in the scene are those that the learner chooses from, perhaps in another order. -/
theorem scene_now : ∃ moves : List (Move Mark), moves.Perm (choices all now.1) ∧
    (scene all new (markedRules all new) now).now = moves.map fun move => (move, new.map fun entry => decide (entry = .step move.step)) := by
  let marks := fun move : Move Mark => (move, new.map fun entry => decide (entry = .step move.step))
  have fits : ∀ pair ∈ (scene all new (markedRules all new) now).now, pair = marks pair.1 := fun pair member => by
    obtain ⟨move, _, rfl⟩ := List.mem_map.mp (mem_offered.mp (List.mem_filter.mp (List.mem_eraseDups.mp member)).1)
    rfl
  have whole : (scene all new (markedRules all new) now).now = ((scene all new (markedRules all new) now).now.map (·.1)).map marks := by
    rw [List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fits)
  refine ⟨_, (List.perm_ext_iff_of_nodup ?_ (nodup_eraseDups _)).mpr fun move => ?_, whole⟩
  · have : ((scene all new (markedRules all new) now).now).Nodup := nodup_eraseDups _
    rw [whole] at this
    exact List.Pairwise.of_map marks (fun _ _ apart same => apart (congrArg marks same)) this
  · simp only [scene, List.mem_map, List.mem_eraseDups, List.mem_filter, mem_offered]
    constructor
    · rintro ⟨_, ⟨⟨move, member, rfl⟩, free⟩, rfl⟩; exact ⟨member, free⟩
    · rintro ⟨member, free⟩; exact ⟨_, ⟨⟨move, member, rfl⟩, free⟩, rfl⟩

/-- The limits that are noticed. -/
theorem mem_newly {entry : Entry Mark} : entry ∈ ((limits all).filter fun limit => (((markedRules all new).flatMap fun rule => (rule.1.offers now.1).map (·, rule.2)).any
    fun move => limit.stops now.1 move.1) && .limit limit ∉ now.2).map Entry.limit ↔ entry ∈ noticed all now.2 now.1 := by
  have any_ : ∀ limit : Limit Mark, (((markedRules all new).flatMap fun rule => (rule.1.offers now.1).map (·, rule.2)).any fun move => limit.stops now.1 move.1) =
      (moves (rules all) now.1).any (limit.stops now.1 ·) := fun limit => by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [mem_offered, List.mem_map]
    exact ⟨fun ⟨_, ⟨move, member, same⟩, stops⟩ => ⟨move, member, by subst same; exact stops⟩, fun ⟨move, member, stops⟩ => ⟨_, ⟨move, member, rfl⟩, stops⟩⟩
  simp only [any_, mem_noticed, List.mem_map, List.mem_filter, mem_limits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨limit, ⟨member, stops, unseen⟩, rfl⟩; exact ⟨member, stops, unseen⟩
  · rintro ⟨member, stops, unseen⟩
    cases entry with
    | step => cases stops
    | limit limit => exact ⟨limit, ⟨member, stops, unseen⟩, rfl⟩

theorem scene_noticed : (scene all new (markedRules all new) now).noticed = new.map fun entry => decide (entry ∈ noticed all now.2 now.1) := by
  simp only [scene, mem_newly]

theorem scene_seen : SeenAlike all (noticed all now.2 now.1 ++ now.2) (scene all new (markedRules all new) now).seen := by
  intro limit member
  simp only [scene]
  split
  · rename_i none_
    have : Entry.limit limit ∉ noticed all now.2 now.1 := by rw [← mem_newly (new := new), none_]; simp
    simp [this]
  · simp only [List.mem_append, List.mem_filter, mem_newly, decide_eq_true_eq]
    exact ⟨fun inside => ⟨List.mem_map.mpr ⟨limit, mem_limits.mpr member, rfl⟩, inside⟩, And.right⟩

end Scene

/-- Whether an answer is right depends only on the marks on the page, and not on the order in which they were written. -/
class Subject.Reads (subject : Subject Mark Question) : Prop where
  same : ∀ question {one other : Work Mark}, Alike one other → subject.right question one.page = subject.right question other.page

theorem ends_alike_page {all : List (Entry Mark)} {right : Page Mark → Bool} (reads : ∀ {one other : Work Mark}, Alike one other → right one.page = right other.page) :
    ∀ {count : Nat} {one other : Work Mark}, Alike one other → (EndsRight all right count one ↔ EndsRight all right count other) := by
  have none_ : ∀ {one other : Work Mark}, Alike one other → (choices all one = [] ↔ choices all other = []) := fun alike =>
    ⟨fun none_ => ((none_ ▸ alike.choices all).symm).eq_nil, fun none_ => (none_ ▸ alike.choices all).eq_nil⟩
  intro count
  induction count with
  | zero => intro one other alike; simp only [EndsRight, none_ alike, reads alike]
  | succ count ih =>
    intro one other alike
    simp only [EndsRight, none_ alike, reads alike, (alike.choices all).mem_iff]
    exact and_congr_right fun _ => forall_congr' fun move => imp_congr_right fun _ => ih (alike.after _)

/-- The tally is right for this situation. -/
structure Tallies (all new : List (Entry Mark)) (right : Page Mark → Bool) (count : Nat) (now : Work Mark × List (Entry Mark)) (this : Tally Mark) : Prop where
  acts : ∀ act, act ∈ this.acts ↔ ∃ move ∈ choices all now.1, move.act = act
  right : (∀ {one other : Work Mark}, Alike one other → right one.page = right other.page) → (this.right = true ↔ EndsRight all right count now.1)
  reckons : Reckons new (runs all count now.2 now.1) this.reckoning

/-- What the learner thinks about, from what they can do now and next. -/
theorem busy_quick {all : List (Entry Mark)} {work after : Work Mark} {move : Move Mark} (alike : Alike (work.after move.act) after) {acts later : List (Act Mark)}
    (once : acts.Nodup) (acts_ : ∀ act, act ∈ acts ↔ ∃ move ∈ choices all work, move.act = act) (later_ : ∀ act, act ∈ later ↔ ∃ move ∈ choices all after, move.act = act) :
    1 + work.mind.length + (acts.filter fun act => act ≠ move.act ∧ act ∉ later).length = busy all work move := by
  unfold busy
  congr 1
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (once.filter _) ((nodup_eraseDups _).filter _)).mpr fun act => ?_)
  simp only [List.mem_filter, acts_, later_, decide_eq_true_eq, ← (alike.choices all).mem_iff]
  constructor
  · rintro ⟨⟨other, there, rfl⟩, apart, gone⟩
    exact ⟨choices_options there, apart, ⟨other, there, rfl⟩, fun next can same => gone ⟨next, can, same⟩⟩
  · rintro ⟨_, apart, there, gone⟩
    exact ⟨there, apart, fun ⟨next, can, same⟩ => gone next can same⟩

theorem tally_right (all new : List (Entry Mark)) (right : Page Mark → Bool) : ∀ (count : Nat) (now : Work Mark × List (Entry Mark)),
    Tallies all new right count now ((tallyPlan all new right).direct count now) := by
  intro count
  induction count with
  | zero => exact fun now => over (.inl rfl)
  | succ count ih =>
    intro now
    obtain ⟨moves, perm, now_⟩ := scene_now (all := all) (new := new) (now := now)
    by_cases none_ : choices all now.1 = []
    · have empty : (scene all new (markedRules all new) now).now.isEmpty = true := by
        have nil : moves = [] := by rw [none_] at perm; exact perm.eq_nil
        rw [now_, nil]; rfl
      have : (tallyPlan all new right).direct (count + 1) now = (tallyPlan all new right).last ((tallyPlan all new right).look now) := by
        simp only [Plan.direct, tallyPlan, empty, ite_true]
      rw [this]; exact over (.inr none_)
    · let after := fun move : Move Mark => (now.1.sorted move.act, (scene all new (markedRules all new) now).seen)
      let tallies := fun move => (tallyPlan all new right).direct count (after move)
      let acts := (moves.map (·.act)).eraseDups
      have some_ : (scene all new (markedRules all new) now).now.isEmpty = false := by
        rw [now_, List.isEmpty_map]
        cases moves with
        | nil => exact absurd perm.symm.eq_nil none_
        | cons _ _ => rfl
      have value : (tallyPlan all new right).direct (count + 1) now =
          ⟨acts, moves.all fun move => (tallies move).right, .either (new.map Entry.parts) (moves.map fun move =>
            (tallies move).reckoning.before (new.map Entry.parts)
              (((new.map fun entry => decide (entry = .step move.step)).zip (scene all new (markedRules all new) now).noticed).map fun new => new.1 || new.2)
              (1 + now.1.mind.length + (acts.filter fun act => act ≠ move.act ∧ act ∉ (tallies move).acts).length))⟩ := by
        have : (tallyPlan all new right).direct (count + 1) now = (tallyPlan all new right).value ((tallyPlan all new right).look now) (moves.map tallies) := by
          simp only [Plan.direct]
          refine congrArg _ ?_
          simp only [tallyPlan, now_, List.map_map]; rfl
        rw [this]
        simp only [tallyPlan, some_, Bool.false_eq_true, ite_false]
        simp only [now_, List.map_map, zip_same, List.all_map]
        rfl
      have acts_ : ∀ act, act ∈ acts ↔ ∃ move ∈ choices all now.1, move.act = act := fun act => by
        simp only [acts, List.mem_eraseDups, List.mem_map, perm.mem_iff]
      rw [value]
      refine ⟨acts_, fun reads => ?_, ?_⟩
      · simp only [List.all_eq_true, EndsRight, none_, false_implies, true_and, perm.mem_iff]
        exact forall_congr' fun move => imp_congr_right fun can =>
          ((ih (after move)).right reads).trans (ends_alike_page reads (sorted_alike can)).symm
      · rw [runs_next none_]
        refine Reckons.perm ?_ (perm.flatMap_right _)
        let item := fun move : Move Mark => (⟨.step move.step :: noticed all now.2 now.1, busy all now.1 move⟩ : Moment Mark)
        have flat : (moves.flatMap fun move => (runs all count (noticed all now.2 now.1 ++ now.2) (now.1.after move.act)).map fun run =>
            (item move :: run.1, run.2 / ((choices all now.1).length : Rat))) =
            moves.flatMap fun move => ((runs all count (noticed all now.2 now.1 ++ now.2) (now.1.after move.act)).map fun run => (item move :: run.1, run.2)).map fun run =>
              (run.1, run.2 / (moves.length : Rat)) := by
          simp only [List.map_map, perm.length_eq]; rfl
        rw [flat]
        refine .either _ fun move member => ?_
        have can := perm.mem_iff.mp member
        have rest := (ih (after move)).reckons.perm (runs_alike scene_seen (sorted_alike can)).symm
        have := rest.before (item move) runs_some runs_sure
        have uses : (new.map fun entry => decide (entry ∈ (item move).uses)) =
            ((new.map fun entry => decide (entry = .step move.step)).zip (scene all new (markedRules all new) now).noticed).map fun new => new.1 || new.2 := by
          simp only [scene_noticed, zip_same, List.map_map]
          exact List.map_congr_left fun entry _ => by simp [item]
        rw [uses] at this
        rw [busy_quick (all := all) (sorted_alike can) (nodup_eraseDups _) acts_ (ih (after move)).acts]
        exact this
where
  over {all new : List (Entry Mark)} {right : Page Mark → Bool} {count : Nat} {now : Work Mark × List (Entry Mark)} (over : count = 0 ∨ choices all now.1 = []) :
      Tallies all new right count now ((tallyPlan all new right).last ((tallyPlan all new right).look now)) := by
    obtain ⟨moves, perm, now_⟩ := scene_now (all := all) (new := new) (now := now)
    refine ⟨fun act => ?_, fun _ => ?_, ?_⟩
    · simp only [tallyPlan, now_, List.map_map, List.mem_eraseDups, List.mem_map, Function.comp, perm.mem_iff]
    · have : moves.isEmpty = true ↔ choices all now.1 = [] := by
        rw [List.isEmpty_iff]; exact ⟨fun none_ => (none_ ▸ perm).symm.eq_nil, fun none_ => (none_ ▸ perm).eq_nil⟩
      simp only [tallyPlan, now_, List.isEmpty_map, Bool.and_eq_true, this]
      cases count with
      | zero => rfl
      | succ count => simp [EndsRight, over.resolve_left (by omega), scene]
    · rw [runs_end over]
      simp only [tallyPlan, scene_noticed]
      exact .last new _

/-! The numbers of a skill. -/

section Skill

variable (subject : Subject Mark Question) (all new : List (Entry Mark)) (count : Nat)

/-- All the ways of doing one question. -/
def tally (question : Question) : Tally Mark :=
  let plan := tallyPlan all new (subject.right question)
  let start := (subject.start question, [])
  ((plan.shared count [start]).head?).getD (plan.last (plan.look start))

/-- These are the numbers for this question. -/
abbrev Counts (question : Question) (this : Tally Mark) : Prop := Tallies all new (subject.right question) count (subject.start question, []) this

theorem tally_spec (question : Question) : Counts subject all new count question (tally subject all new count question) := by
  simp only [tally, Plan.shared_eq, List.map_cons, List.head?_cons, Option.getD_some]
  exact tally_right ..

/-- What can't come up can be left out, when it is known which marks can be written where. -/
theorem tally_few {final : Question → Page Mark} {question : Question} (closed : Closed (rules all) (subject.page question) (final question))
    (start : ∀ mark ∈ subject.page question, mark ∈ final question) :
    Counts subject all new count question (tally subject (few subject final all question) new count question) := by
  have few_ := tally_spec subject (few subject final all question) new count question
  have inside := stays_start subject start
  refine ⟨fun act => ?_, fun reads => ?_, ?_⟩
  · rw [few_.acts]
    exact exists_congr fun move => by rw [show choices all (subject.start question) = choices (few subject final all question) (subject.start question) from choices_within inside]
  · exact (few_.right reads).trans (ends_within closed _ _ inside).symm
  · have : runs all count [] (subject.start question) = runs (few subject final all question) count [] (subject.start question) := by
      unfold runs
      rw [ways_within closed _ _ inside]
      refine List.map_congr_left fun way member => ?_
      rw [timeline_within closed inside (mem_ways (ways_within closed _ _ inside ▸ member)).1]; rfl
    dsimp only; rw [this]; exact few_.reckons

/-- The entry comes up. -/
theorem up_comes {entry : Entry Mark} (known : entry ∈ all) (work : Work Mark) (way : List (Move Mark)) : up entry (timeline all [] work way) = comes all entry work way := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro there
    obtain ⟨item, member, uses⟩ := List.any_eq_true.mp there
    exact comes_of_mem member (of_decide_eq_true uses)
  · exact any_of_comes known (by simp)

theorem summed_runs (value : List (Moment Mark) → Rat) (work : Work Mark) :
    summed (runs all count [] work) value = summed (ways all count work) fun way => value (timeline all [] work way) := by
  simp only [summed, runs, List.map_map]; rfl

theorem summed_filter {Item : Type} (value : Item → Rat) (keep : Item → Bool) : ∀ {weights : Weights Item}, (∀ pair ∈ weights, keep pair.1 = false → value pair.1 = 0) →
    summed weights value = ((weights.filter fun pair => keep pair.1).map fun pair => pair.2 * value pair.1).sum
  | [], _ => rfl
  | pair :: rest, zero => by
    have ih := summed_filter value keep (weights := rest) fun other member => zero other (List.mem_cons_of_mem _ member)
    unfold summed at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    split
    · rfl
    · rename_i out
      rw [zero pair List.mem_cons_self (by simpa using out), Rat.mul_zero, Rat.zero_add]

variable {subject all new count}

/-- How likely it is that an entry comes up in a question, and its average charge there. -/
def share (subject : Subject Mark Question) (all : List (Entry Mark)) (count : Nat) (question : Question) (entry : Entry Mark) : Rat × Rat :=
  let found := waysWith subject all entry count question
  ((found.map (·.2)).sum, (found.map fun way => way.2 * (charge entry (timeline all [] (subject.start question) way.1) : Rat)).sum)

theorem costs_spec {this : Tally Mark} (known : ∀ entry ∈ new, entry ∈ all) {question : Question} (counts : Counts subject all new count question this) :
    this.reckoning.costs = new.map (share subject all count question) := by
  rw [counts.reckons.costs]
  refine List.map_congr_left fun entry member => ?_
  simp only [summed_runs, up_comes all (known entry member), share]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [summed_filter _ (comes all entry (subject.start question))]
    · refine congrArg List.sum (List.map_congr_left fun way there => ?_)
      have := (List.mem_filter.mp there).2
      simp only [this, ite_true, Rat.mul_one]
    · intro way _ never; simp [never]
  · rw [summed_filter _ (comes all entry (subject.start question))]
    · rfl
    · intro way _ never
      rw [← up_comes all (known entry member)] at never
      rw [charge_none never]; rfl

theorem chance_zero {entry : Entry Mark} {question : Question} : (share subject all count question entry).1 = 0 ↔ waysWith subject all entry count question = [] := by
  dsimp only [share]
  constructor
  · intro zero
    refine Classical.byContradiction fun some_ => ?_
    have := total_pos (waysWith_fair subject) some_
    rw [zero] at this; exact absurd this (by decide)
  · intro none_; rw [none_]; rfl

end Skill

/-- The learning cost, from how likely each new entry is to come up in each question and its average charge there. -/
def averageCosts (size : Nat) (each : Weights (List (Rat × Rat))) : Rat :=
  ((each.foldr (fun question sums => (question.1.zip sums).map fun both =>
    if both.1.1 = 0 then both.2 else (question.2 * (both.1.2 / both.1.1) + both.2.1, question.2 + both.2.2)) (List.replicate size (0, 0))).map fun sums => sums.1 / sums.2).sum

/-- Everything comes up in some question. -/
def allUsed (size : Nat) (each : List (List (Rat × Rat))) : Bool :=
  (each.foldr (fun costs used => (costs.zip used).map fun both => both.1.1 ≠ 0 || both.2) (List.replicate size false)).all id

theorem fresh_all {known skill : List (Entry Mark)} : ∀ entry ∈ fresh known skill, entry ∈ known ++ skill := fun _ member =>
  List.mem_append_right _ (mem_fresh.mp member).1

theorem eraseDups_nodup {Item : Type} [BEq Item] [LawfulBEq Item] : ∀ {items : List Item}, items.Nodup → items.eraseDups = items
  | [], _ => by simp
  | first :: rest, once => by
    have ⟨away, once⟩ := List.nodup_cons.mp once
    rw [List.eraseDups_cons, List.filter_eq_self.mpr fun other member => by simpa using fun same : other = first => away (same ▸ member), eraseDups_nodup once]

omit [DecidableEq Mark] in
theorem fresh_all_new [DecidableEq Mark] {known skill : List (Entry Mark)} (once : skill.Nodup) (new : ∀ entry ∈ skill, entry ∉ known) : fresh known skill = skill := by
  unfold fresh
  rw [List.filter_eq_self.mpr fun entry member => by simpa using new entry member]
  exact eraseDups_nodup once

/-! The numbers of a skill come from those of its questions, however those were found. -/

section Whole

variable {subject : Subject Mark Question} {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {each : Question → Tally Mark}

theorem learning_shares {costs : Question → List (Rat × Rat)} (same : ∀ pair ∈ weights, costs pair.1 = (fresh known skill).map (share subject (known ++ skill) count pair.1)) :
    learning subject known skill count weights = averageCosts (fresh known skill).length (weights.map fun pair => (costs pair.1, pair.2)) := by
  rw [List.map_congr_left fun pair member => by rw [same pair member]]
  clear same
  simp only [learning, cost, averageCosts]
  generalize fresh known skill = new
  have sums : (weights.map fun pair => (new.map (share subject (known ++ skill) count pair.1), pair.2)).foldr
      (fun question sums => (question.1.zip sums).map fun both =>
        if both.1.1 = 0 then both.2 else (question.2 * (both.1.2 / both.1.1) + both.2.1, question.2 + both.2.2)) (List.replicate new.length ((0 : Rat), (0 : Rat))) =
      new.map fun entry =>
        let found := weights.filter fun pair => waysWith subject (known ++ skill) entry count pair.1 ≠ []
        ((found.map fun pair => pair.2 * weighted (waysWith subject (known ++ skill) entry count pair.1) fun way =>
          (charge entry (timeline (known ++ skill) [] (subject.start pair.1) way) : Rat)).sum, (found.map (·.2)).sum) := by
    induction weights with
    | nil => simp [List.map_const']
    | cons pair rest ih =>
      rw [List.map_cons, List.foldr_cons, ih, zip_same, List.map_map]
      refine List.map_congr_left fun entry _ => ?_
      simp only [Function.comp, chance_zero, List.filter_cons]
      by_cases none_ : waysWith subject (known ++ skill) entry count pair.1 = []
      · simp [none_]
      · simp [none_, weighted, share]
  rw [sums, List.map_map]
  rfl

theorem load_counts (counts : ∀ pair ∈ weights, Counts subject (known ++ skill) (fresh known skill) count pair.1 (each pair.1)) :
    load subject known skill count weights = highest (weights.map fun pair => (each pair.1).reckoning.peak) := by
  refine congrArg highest (List.map_congr_left fun pair member => ?_)
  rw [(counts pair member).reckons.peak]
  simp only [runs, List.map_map]; rfl

theorem work_counts {new : List (Entry Mark)} {question : Question} {this : Tally Mark} (counts : Counts subject (known ++ skill) new count question this) :
    (weighted (ways (known ++ skill) count (subject.start question)) fun way =>
      ((((timeline (known ++ skill) [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)) = this.reckoning.work := by
  rw [counts.reckons.work, summed_runs]
  have sure : ((ways (known ++ skill) count (subject.start question)).map (·.2)).sum = 1 := by
    have := runs_sure (all := known ++ skill) (count := count) (seen := []) (work := subject.start question)
    simp only [runs, List.map_map] at this; exact this
  unfold weighted
  rw [sure, Rat.div_def, show (1 : Rat)⁻¹ = 1 from by decide +kernel, Rat.mul_one]; rfl

theorem answers_counts [reads : subject.Reads] {all new : List (Entry Mark)} (counts : ∀ pair ∈ weights, Counts subject all new count pair.1 (each pair.1)) :
    (weights.all fun pair => (each pair.1).right) = true ↔ Answers subject all count weights := by
  simp only [List.all_eq_true]
  exact forall_congr' fun pair => forall_congr' fun member => (counts pair member).right (reads.same pair.1)

theorem masters_shares {right : Question → Bool} (ends : (weights.all fun pair => right pair.1) = true ↔ Answers subject (known ++ skill) count weights)
    {costs : Question → List (Rat × Rat)} (same : ∀ pair ∈ weights, costs pair.1 = skill.map (share subject (known ++ skill) count pair.1)) :
    ((weights.all (0 < ·.2) && weights.all fun pair => right pair.1) && allUsed skill.length (weights.map fun pair => costs pair.1)) = true ↔
      Masters subject known skill count weights := by
  have used : allUsed skill.length (weights.map fun pair => costs pair.1) =
      (skill.map fun entry => weights.any fun pair => waysWith subject (known ++ skill) entry count pair.1 ≠ []).all id := by
    rw [List.map_congr_left same]
    unfold allUsed
    clear same ends
    refine congrArg (List.all · id) ?_
    induction weights with
    | nil => simp [List.map_const']
    | cons pair rest ih =>
      rw [List.map_cons, List.foldr_cons, ih, zip_same, List.map_map]
      refine List.map_congr_left fun entry _ => ?_
      simp only [Function.comp, List.any_cons, chance_zero, ne_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, ends, used]
  simp only [List.all_map, List.all_eq_true, decide_eq_true_eq, Function.comp, id, List.any_eq_true]
  exact ⟨fun ⟨⟨fair, ends⟩, used⟩ => ⟨fair, ends, used⟩, fun ⟨fair, ends, used⟩ => ⟨⟨fair, ends⟩, used⟩⟩

end Whole

/-! So these are the same as the definitions. -/

def learningQuick (subject : Subject Mark Question) (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Rat :=
  let new := fresh known skill
  averageCosts new.length (weights.map fun pair => ((tally subject (known ++ skill) new count pair.1).reckoning.costs, pair.2))

def loadQuick (subject : Subject Mark Question) (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Nat :=
  let new := fresh known skill
  highest (weights.map fun pair => (tally subject (known ++ skill) new count pair.1).reckoning.peak)

def useQuick (subject : Subject Mark Question) (known skill : List (Entry Mark)) (count : Nat) (weights : Weights Question) : Rat :=
  weighted weights fun question => (tally subject (known ++ skill) [] count question).reckoning.work

@[csimp] theorem learning_quick : @learning = @learningQuick := by
  funext Mark Question _ subject known skill count weights
  exact learning_shares (costs := fun question => (tally subject (known ++ skill) (fresh known skill) count question).reckoning.costs) fun pair _ => costs_spec fresh_all (tally_spec ..)

@[csimp] theorem load_quick : @load = @loadQuick := by
  funext Mark Question _ subject known skill count weights
  exact load_counts (each := tally subject (known ++ skill) (fresh known skill) count) fun pair _ => tally_spec ..

@[csimp] theorem use_quick : @use = @useQuick := by
  funext Mark Question _ subject known skill count weights
  exact weighted_congr fun pair _ => work_counts (tally_spec subject (known ++ skill) [] count pair.1)

instance {subject : Subject Mark Question} [subject.Reads] {all : List (Entry Mark)} {count : Nat} {weights : Weights Question} : Decidable (Answers subject all count weights) :=
  decidable_of_iff _ (answers_counts fun pair _ => tally_spec subject all [] count pair.1)

instance {subject : Subject Mark Question} [subject.Reads] {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} :
    Decidable (Masters subject known skill count weights) := decidable_of_iff _ (masters_shares (right := fun question => (tally subject (known ++ skill) skill count question).right)
    (costs := fun question => (tally subject (known ++ skill) skill count question).reckoning.costs) (answers_counts fun pair _ => tally_spec subject (known ++ skill) skill count pair.1)
    fun pair _ => costs_spec (fun _ => List.mem_append_right _) (tally_spec subject (known ++ skill) skill count pair.1))

/-! And these leave out what can't come up in a question. That is quicker for a large skill, when it is known which marks can be written where. -/

/-- Put these back at the places where it says true, with nothing at the others. -/
def scatter : List Bool → List (Rat × Rat) → List (Rat × Rat)
  | true :: places, item :: items => item :: scatter places items
  | _ :: places, items => (0, 0) :: scatter places items
  | [], _ => []

theorem scatter_filter {Item : Type} (value : Item → Rat × Rat) (keep : Item → Bool) : ∀ {items : List Item}, (∀ item ∈ items, keep item = false → value item = (0, 0)) →
    scatter (items.map keep) ((items.filter keep).map value) = items.map value
  | [], _ => rfl
  | item :: rest, zero => by
    have ih := scatter_filter value keep (items := rest) fun other member => zero other (List.mem_cons_of_mem _ member)
    rw [List.map_cons, List.map_cons, List.filter_cons]
    cases here : keep item with
    | true => simp only [ite_true, List.map_cons, scatter, ih]
    | false => simp only [Bool.false_eq_true, ite_false, scatter, ih, zero item List.mem_cons_self here]

section Few

/-- All the ways of doing one question, with only what can come up in it. -/
def tallyFew (subject : Subject Mark Question) (final : Question → Page Mark) (all new : List (Entry Mark)) (count : Nat) (question : Question) : Tally Mark :=
  tally subject (few subject final all question) (few subject final new question) count question

def costsFew (subject : Subject Mark Question) (final : Question → Page Mark) (all new : List (Entry Mark)) (count : Nat) (question : Question) : List (Rat × Rat) :=
  scatter (new.map (·.canCome (subject.page question) (final question))) (tallyFew subject final all new count question).reckoning.costs

variable {subject : Subject Mark Question} {known skill : List (Entry Mark)} {count : Nat} {weights : Weights Question} {final : Question → Page Mark}
  (marks : Known subject (known ++ skill) weights final)
include marks

theorem counts_few (new : List (Entry Mark)) (count : Nat) : ∀ pair ∈ weights, Counts subject (known ++ skill) (few subject final new pair.1) count pair.1
    (tallyFew subject final (known ++ skill) new count pair.1) :=
  fun pair member => tally_few _ _ _ _ (marks pair member).1 (marks pair member).2

theorem costs_few {new : List (Entry Mark)} (known_ : ∀ entry ∈ new, entry ∈ known ++ skill) (count : Nat) : ∀ pair ∈ weights,
    costsFew subject final (known ++ skill) new count pair.1 = new.map (share subject (known ++ skill) count pair.1) := fun pair member => by
  unfold costsFew
  rw [costs_spec (fun entry there => known_ entry (List.mem_filter.mp there).1) (counts_few marks new count pair member)]
  refine scatter_filter _ _ fun entry _ never => ?_
  have none_ : waysWith subject (known ++ skill) entry count pair.1 = [] := List.filter_eq_nil_iff.mpr fun way there up => by
    rw [canCome_of_comes (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways there).1 up] at never; cases never
  simp [share, none_]

theorem learning_few : learning subject known skill count weights = averageCosts (fresh known skill).length
    (weights.map fun pair => (costsFew subject final (known ++ skill) (fresh known skill) count pair.1, pair.2)) := learning_shares (costs_few marks fresh_all count)

theorem load_few : load subject known skill count weights =
    highest (weights.map fun pair => (tallyFew subject final (known ++ skill) (fresh known skill) count pair.1).reckoning.peak) := by
  refine congrArg highest (List.map_congr_left fun pair member => ?_)
  rw [(counts_few marks (fresh known skill) count pair member).reckons.peak]
  simp only [runs, List.map_map]
  exact congrArg highest (List.map_congr_left fun way here =>
    peak_new (timeline_canCome (marks pair member).1 (stays_start subject (marks pair member).2) (mem_ways here).1))

theorem use_few (new : List (Entry Mark)) : use subject known skill count weights =
    weighted weights fun question => (tallyFew subject final (known ++ skill) new count question).reckoning.work := by
  unfold use
  refine weighted_congr fun pair member => ?_
  exact work_counts (counts_few marks new count pair member)

theorem masters_few [subject.Reads] : ((weights.all (0 < ·.2) && weights.all fun pair => (tallyFew subject final (known ++ skill) skill count pair.1).right) &&
      allUsed skill.length (weights.map fun pair => costsFew subject final (known ++ skill) skill count pair.1)) = true ↔
    Masters subject known skill count weights := by
  have counts := counts_few marks skill count
  refine masters_shares (right := fun question => (tallyFew subject final (known ++ skill) skill count question).right) ?_ (costs_few marks (fun _ => List.mem_append_right _) count)
  simp only [List.all_eq_true]
  exact forall_congr' fun pair => forall_congr' fun member => (counts pair member).right (Subject.Reads.same pair.1)

/-- All at once, for a skill with nothing in it that is known already. What it asks for can be decided. -/
theorem numbers_few [subject.Reads] {cost work : Rat} {most : Nat} (new : fresh known skill = skill) (found :
    ((weights.all (0 < ·.2) && weights.all fun pair => (tallyFew subject final (known ++ skill) skill count pair.1).right) &&
      allUsed skill.length (weights.map fun pair => costsFew subject final (known ++ skill) skill count pair.1)) = true ∧
    averageCosts skill.length (weights.map fun pair => (costsFew subject final (known ++ skill) skill count pair.1, pair.2)) = cost ∧
    highest (weights.map fun pair => (tallyFew subject final (known ++ skill) skill count pair.1).reckoning.peak) = most ∧
    (weighted weights fun question => (tallyFew subject final (known ++ skill) skill count question).reckoning.work) = work) :
    Masters subject known skill count weights ∧ learning subject known skill count weights = cost ∧ load subject known skill count weights = most ∧
      use subject known skill count weights = work := by
  obtain ⟨masters, cost, most, work⟩ := found
  exact ⟨(masters_few marks).mp masters, by rw [learning_few marks, new]; exact cost, by rw [load_few marks, new]; exact most, (use_few marks skill).trans work⟩

end Few

/-- Works out `learning`, `load` and `use`, and checks what is said about them. -/
macro "work_out" : tactic => `(tactic| (simp only [learning_quick, load_quick, use_quick]; decide +kernel))

end Ink
