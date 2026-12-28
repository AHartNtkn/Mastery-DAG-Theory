import Machine

/-! Work that fills in a page.

Paper only gains marks, so each step narrows down what the finished page can be. When every step writes the
mark that belongs in its place, whatever order the learner takes them in, the page comes out the same, nothing
is ruled out along the way, and the effort is the number of marks to write. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

@[simp] theorem Page.at_nil (site : Site) : Page.at ([] : Page Mark) site = none := rfl

theorem Page.at_cons (page : Page Mark) (place site : Site) (mark : Mark) :
    Page.at ((place, mark) :: page) site = if place = site then some mark else page.at site := by
  by_cases same : place = site <;> simp [Page.at, same]

theorem Page.mem_of_at {page : Page Mark} {site : Site} {mark : Mark} (here : page.at site = some mark) :
    (site, mark) ∈ page := by
  unfold Page.at at here
  obtain ⟨found, seen, rfl⟩ := Option.map_eq_some_iff.mp here
  have member := List.mem_of_find?_eq_some seen
  have same := List.find?_some seen
  simp only [decide_eq_true_eq] at same
  exact same ▸ member

/-- The finished pages that this page can still become. -/
def Page.Becomes (page : Page Mark) (finished : Site → Option Mark) : Prop :=
  ∀ site mark, page.at site = some mark → finished site = some mark

theorem Making.here_blank {making : Making Mark} {work : Work Mark} {place site : Site} {names : Names Mark} {mark : Mark}
    (made : making.here work place names = some (.written site mark)) : work.page.at site = none := by
  cases making with
  | write far sign =>
    simp only [Making.here, Option.bind_eq_some_iff] at made
    obtain ⟨_, _, made⟩ := made
    split at made <;> simp_all
  | hold sign =>
    simp only [Making.here, Option.bind_eq_some_iff] at made
    obtain ⟨_, _, made⟩ := made
    split at made <;> simp_all

theorem ways_blank {step : Step Mark} {work : Work Mark} {drops : List Mark} {site : Site} {mark : Mark}
    (way : ⟨drops, .written site mark⟩ ∈ step.ways work) : work.page.at site = none := by
  simp only [Step.ways, List.mem_flatMap] at way
  obtain ⟨place, _, way⟩ := way
  split at way
  · simp at way
  · simp only [List.mem_filterMap, Option.map_eq_some_iff, Act.mk.injEq] at way
    obtain ⟨_, _, _, made, _, rfl⟩ := way
    exact Making.here_blank made

theorem option_way {steps : List (Step Mark)} {work : Work Mark} {act : Act Mark} (can : act ∈ options steps work) :
    ∃ step ∈ steps, act ∈ step.ways work := by
  unfold options at can
  simp only at can
  split at can <;>
  · simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter] at can
    obtain ⟨step, ⟨member, _⟩, way⟩ := can
    exact ⟨step, member, way⟩

/-- A step never changes a mark that is already there. -/
theorem marks_stay {steps : List (Step Mark)} {work : Work Mark} {act : Act Mark} (can : act ∈ options steps work)
    {site : Site} {mark : Mark} (here : work.page.at site = some mark) : (work.after act).page.at site = some mark := by
  obtain ⟨step, _, way⟩ := option_way can
  obtain ⟨drops, made⟩ := act
  cases made with
  | held => exact here
  | written place other =>
    have blank := ways_blank way
    rw [Work.after, Page.at_cons, ite_eq_right (by rintro rfl; simp [here] at blank)]
    exact here

/-- Every step narrows down what the page can become. -/
theorem narrows {steps : List (Step Mark)} {work last : Work Mark} (reaches : Reaches steps work last)
    {finished : Site → Option Mark} (still : last.page.Becomes finished) : work.page.Becomes finished := by
  induction reaches with
  | refl => exact still
  | step can _ ih => exact fun site mark here => ih still site mark (marks_stay can here)

/-- However the work goes from this page, each step writes the mark that the finished page has there, and there
is a step to take until all the places are filled. -/
structure Fills (steps : List (Step Mark)) (page : Page Mark) (finished : Site → Option Mark) (places : List Site) :
    Prop where
  plain : ∀ step ∈ steps, step.uses = [] ∧ step.stuck = false ∧ ∃ far sign, step.makes = .write far sign
  start : page.Becomes finished
  distinct : places.Nodup
  /-- These are the places left to fill. -/
  listed : ∀ site, site ∈ places ↔ page.at site = none ∧ finished site ≠ none
  right : ∀ now : Page Mark, now.Becomes finished → (∀ site mark, page.at site = some mark → now.at site = some mark) →
    ∀ step ∈ steps, ∀ place names, looks now place step.sees (fun _ => none) = some names →
      (∀ far sign mark, step.makes = .write far sign → sign.value names = some mark → now.at (shift place far) = none →
        finished (shift place far) = some mark) ∧
      ∀ far, (far, none) ∈ step.sees → finished (shift place far) = none
  goes : ∀ now : Page Mark, now.Becomes finished → (∀ site mark, page.at site = some mark → now.at site = some mark) →
    (∃ site ∈ places, now.at site = none) → options steps ⟨now, []⟩ ≠ []

section Fills

variable {steps : List (Step Mark)}

theorem mem_ways_plain {step : Step Mark} (uses : step.uses = []) {far : Site} {sign : Sign Mark}
    (makes : step.makes = .write far sign) {page : Page Mark} {act : Act Mark} :
    act ∈ step.ways ⟨page, []⟩ ↔ ∃ place ∈ step.places page, ∃ names,
      looks page place step.sees (fun _ => none) = some names ∧ ∃ mark, sign.value names = some mark ∧
        page.at (shift place far) = none ∧ act = ⟨[], .written (shift place far) mark⟩ := by
  simp only [Step.ways, List.mem_flatMap, uses, makes, finds, Making.here]
  refine exists_congr fun place => and_congr_right fun _ => ?_
  cases looks page place step.sees fun _ => none with
  | none => simp
  | some names =>
    cases value : sign.value names with
    | none => simp [value]
    | some mark => by_cases blank : page.at (shift place far) = none <;> simp [value, blank, eq_comm]

theorem mem_options_plain (unstuck : ∀ step ∈ steps, step.stuck = false) {work : Work Mark} {act : Act Mark} :
    act ∈ options steps work ↔ ∃ step ∈ steps, act ∈ step.ways work := by
  refine ⟨option_way, fun ⟨step, member, way⟩ => ?_⟩
  have offered : act ∈ ((steps.filter (·.stuck = false)).flatMap (·.ways work)).eraseDups := by
    simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter]
    exact ⟨step, ⟨member, by simp [unstuck step member]⟩, way⟩
  unfold options
  simp only
  rw [ite_eq_right (List.ne_nil_of_mem offered)]
  exact offered

theorem looks_more {page : Page Mark} {site : Site} {mark : Mark} (blank : page.at site = none) (place : Site) :
    ∀ (sees : List (Site × Option (Sign Mark))) (names last : Names Mark), looks page place sees names = some last →
      (∀ far, (far, none) ∈ sees → shift place far ≠ site) → looks ((site, mark) :: page) place sees names = some last
  | [], _, _, looked, _ => looked
  | (far, none) :: rest, names, last, looked, away => by
    have other := away far (by simp)
    simp only [looks, Page.at_cons, ite_eq_right (Ne.symm other)] at looked ⊢
    split at looked <;> simp_all
    exact looks_more blank place rest names last looked fun far member => away far.1 far.2 member
  | (far, some sign) :: rest, names, last, looked, away => by
    simp only [looks] at looked ⊢
    cases here : page.at (shift place far) with
    | none => simp [here] at looked
    | some seen =>
      have other : site ≠ shift place far := by rintro rfl; simp [here] at blank
      simp only [Page.at_cons, ite_eq_right other, here] at looked ⊢
      obtain ⟨names', read, looked⟩ := Option.bind_eq_some_iff.mp looked
      rw [read]
      exact looks_more blank place rest names' last looked fun far member => away far (List.mem_cons_of_mem _ member)

theorem places_more {step : Step Mark} {page : Page Mark} {mark : Site × Mark} {place : Site}
    (member : place ∈ step.places page) : place ∈ step.places (mark :: page) := by
  unfold Step.places at member ⊢
  split at member <;> simp_all

variable {page : Page Mark} {finished : Site → Option Mark} {places : List Site}

/-- What is true of the page all along. -/
structure Midway (page now : Page Mark) (finished : Site → Option Mark) : Prop where
  right : now.Becomes finished
  kept : ∀ site mark, page.at site = some mark → now.at site = some mark

/-- One option in such work. -/
theorem Fills.option (fills : Fills steps page finished places) {now : Page Mark} (midway : Midway page now finished)
    {act : Act Mark} (can : act ∈ options steps ⟨now, []⟩) :
    ∃ site mark, act = ⟨[], .written site mark⟩ ∧ now.at site = none ∧ finished site = some mark := by
  obtain ⟨step, member, way⟩ := option_way can
  obtain ⟨uses, _, far, sign, makes⟩ := fills.plain step member
  obtain ⟨place, _, names, looked, mark, value, blank, rfl⟩ := (mem_ways_plain uses makes).mp way
  exact ⟨_, _, rfl, blank, (fills.right now midway.right midway.kept step member place names looked).1 far sign mark makes value blank⟩

theorem Fills.next (fills : Fills steps page finished places) {now : Page Mark} (midway : Midway page now finished)
    {act : Act Mark} (can : act ∈ options steps ⟨now, []⟩) :
    ∃ next, (⟨now, []⟩ : Work Mark).after act = ⟨next, []⟩ ∧ Midway page next finished := by
  obtain ⟨site, mark, rfl, blank, belongs⟩ := fills.option midway can
  refine ⟨(site, mark) :: now, rfl, ?_, ?_⟩
  · intro other seen here
    rw [Page.at_cons] at here
    split at here
    · simp_all
    · exact midway.right _ _ here
  · exact fun other seen here => marks_stay can (midway.kept _ _ here)

theorem Fills.reaches (fills : Fills steps page finished places) {first last : Work Mark} (reaches : Reaches steps first last) :
    (∃ now, first = ⟨now, []⟩ ∧ Midway page now finished) → ∃ now, last = ⟨now, []⟩ ∧ Midway page now finished := by
  induction reaches with
  | refl => exact id
  | step can _ ih =>
    rintro ⟨now, rfl, midway⟩
    obtain ⟨next, same, midway⟩ := fills.next midway can
    exact ih ⟨next, same, midway⟩

theorem Fills.start_ (fills : Fills steps page finished places) : Midway page page finished := ⟨fills.start, fun _ _ => id⟩

/-- An option not taken stays open, unless it does the same thing. So nothing is ever ruled out. -/
theorem Fills.ruledOut (fills : Fills steps page finished places) {now : Page Mark} (midway : Midway page now finished)
    {act : Act Mark} (can : act ∈ options steps ⟨now, []⟩) : ruledOut steps ⟨now, []⟩ act = 0 := by
  unfold Ink.ruledOut
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro other open_
  simp only [decide_eq_true_eq, not_and, Decidable.not_not]
  intro different
  obtain ⟨site, mark, rfl, blank, belongs⟩ := fills.option midway can
  obtain ⟨step, member, way⟩ := option_way open_
  obtain ⟨uses, _, far, sign, makes⟩ := fills.plain step member
  obtain ⟨place, near, names, looked, seen, value, blank', rfl⟩ := (mem_ways_plain uses makes).mp way
  have right := fills.right now midway.right midway.kept step member place names looked
  have apart : site ≠ shift place far := by
    rintro rfl
    have := right.1 far sign seen makes value blank'
    simp_all
  refine (mem_options_plain fun step member => (fills.plain step member).2.1).mpr ⟨step, member, ?_⟩
  refine (mem_ways_plain uses makes).mpr ⟨place, places_more near, names, ?_, seen, value, ?_, rfl⟩
  · refine looks_more blank place _ _ _ looked fun far' empty same => ?_
    have := right.2 far' empty
    simp_all
  · rw [Page.at_cons, ite_eq_right apart]; exact blank'

/-- Every way of working ends with the finished page. -/
theorem Fills.ends (fills : Fills steps page finished places) {last : Work Mark} (reaches : Reaches steps ⟨page, []⟩ last)
    (over : options steps last = []) : last.page.at = finished := by
  obtain ⟨now, rfl, midway⟩ := fills.reaches reaches ⟨page, rfl, fills.start_⟩
  funext site
  cases here : now.at site with
  | some mark => exact (midway.right _ _ here).symm
  | none =>
    cases there : finished site with
    | none => rfl
    | some mark =>
      have empty : page.at site = none := by
        cases first : page.at site with
        | none => rfl
        | some other => simp [midway.kept _ _ first] at here
      exact absurd over (fills.goes now midway.right midway.kept ⟨site, (fills.listed site).mpr ⟨empty, by simp [there]⟩, here⟩)

/-- While a step is new, it takes attention for what it goes by and for the mark that it writes, and for nothing else. -/
theorem Fills.costs {problems : Page Mark → Prop} (all : ∀ page, problems page → ∃ finished places, Fills steps page finished places)
    (step : Step Mark) : Costs steps problems step (step.cue + 1) := by
  refine ⟨Nat.le_refl _, fun page work act problem reaches can _ => ?_⟩
  obtain ⟨finished, places, fills⟩ := all page problem
  obtain ⟨now, rfl, midway⟩ := fills.reaches reaches ⟨page, rfl, fills.start_⟩
  simp [fills.ruledOut midway can, Step.idle]

/-- How many places are left to fill. -/
def left (places : List Site) (now : Page Mark) : Nat := (places.filter fun site => now.at site = none).length

theorem left_after {places : List Site} (distinct : places.Nodup) {now : Page Mark} {site : Site} {mark : Mark}
    (member : site ∈ places) (blank : now.at site = none) : left places ((site, mark) :: now) + 1 = left places now := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  have apart := List.nodup_append.mp distinct
  have rest := List.nodup_cons.mp apart.2.1
  have same : ∀ list : List Site, site ∉ list →
      (list.filter fun other => Page.at ((site, mark) :: now) other = none) = list.filter fun other => now.at other = none :=
    fun list absent => List.filter_congr fun other inside => by
      rw [Page.at_cons, ite_eq_right (by rintro rfl; exact absent inside)]
  have here : Page.at ((site, mark) :: now) site = some mark := by simp [Page.at_cons]
  simp only [left, List.filter_append, List.length_append, List.filter_cons, here, blank,
    same before (fun inside => apart.2.2 site inside site (by simp) rfl), same after rest.1]
  simp; omega

theorem sum_same {Item : Type} (value : Item → Rat) (same : Rat) : ∀ items : List Item, (∀ item ∈ items, value item = same) →
    (items.map value).sum = items.length * same
  | [], _ => by simp
  | item :: items, all => by
    rw [List.map_cons, List.sum_cons, all item (by simp), sum_same value same items fun item member => all item (by simp [member])]
    rw [List.length_cons]; push_cast; grind

theorem Fills.average (fills : Fills steps page finished places) : ∀ (count : Nat) (now : Page Mark), Midway page now finished →
    average steps count ⟨now, []⟩ = (min count (left places now) : Nat)
  | 0, now, _ => by simp [Ink.average]
  | count + 1, now, midway => by
    simp only [Ink.average]
    by_cases over : options steps ⟨now, []⟩ = []
    · have none_ : left places now = 0 := by
        rw [left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro site member
        simp only [decide_eq_true_eq]
        exact fun blank => fills.goes now midway.right midway.kept ⟨site, member, blank⟩ over
      simp [over, none_, Rat.div_def]
    · rw [sum_same _ ((min (count + 1) (left places now) : Nat) : Rat)]
      · have : ((options steps ⟨now, []⟩).length : Rat) ≠ 0 := by
          have := List.length_pos_iff.mpr over
          exact_mod_cast (Nat.ne_of_gt this)
        rw [Rat.div_def, Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ this, Rat.one_mul]
      · intro act can
        obtain ⟨site, mark, rfl, blank, belongs⟩ := fills.option midway can
        obtain ⟨next, same, midway'⟩ := fills.next midway can
        have next_ : next = (site, mark) :: now := by simpa [Work.after] using (congrArg Work.page same).symm
        have empty : page.at site = none := by
          cases first : page.at site with
          | none => rfl
          | some other => simp [midway.kept _ _ first] at blank
        have fewer := left_after (mark := mark) fills.distinct ((fills.listed site).mpr ⟨empty, by simp [belongs]⟩) blank
        rw [same, fills.average count next midway', attention, fills.ruledOut midway can, next_]
        have least : ∀ list : List (Step Mark), list.foldr (fun step least => min (step.idle ⟨now, []⟩) least) 0 = 0 := by
          intro list; induction list with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        simp only [List.length_nil, least]
        rw [← fewer]
        have : min (count + 1) (left places ((site, mark) :: now) + 1) = min count (left places ((site, mark) :: now)) + 1 := by omega
        rw [this]; push_cast; grind

/-- The effort of doing the problem is the number of marks to write. -/
theorem Fills.does (fills : Fills steps page finished places) (effort : Rat) :
    Does steps ⟨page, []⟩ effort ↔ (places.length : Rat) ≤ effort := by
  have all : left places page = places.length := by
    rw [left, List.filter_eq_self.mpr fun site member => by simp [((fills.listed site).mp member).1]]
  constructor
  · intro does
    have := does places.length
    rwa [fills.average _ _ fills.start_, all, Nat.min_self] at this
  · intro enough count
    rw [fills.average _ _ fills.start_, all]
    refine Rat.le_trans ?_ enough
    exact_mod_cast Nat.min_le_right _ _

end Fills
end Ink
