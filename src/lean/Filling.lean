import Machine

/-! Skills that fill in a page.

Paper only gains marks, so each step narrows down what the finished page can be. Suppose that every mark a skill writes
is the one that belongs in its place, whatever order the learner takes the steps in. Then the page comes out the same,
nothing is ruled out along the way, and the effort is the number of marks to write. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Ink

variable {Mark Name : Type} [DecidableEq Mark]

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

theorem here_blank {work : Work Mark} {place : Site} {drops : List Mark} {site : Site} {mark : Mark} : ∀ {route : Route Mark Name},
    ⟨drops, .written site mark⟩ ∈ route.here work place → work.page.at site = none
  | [], here => by simp [Route.here] at here
  | [(_, step)], here => by
    simp only [Route.here, List.mem_filterMap, Option.map_eq_some_iff, Act.mk.injEq] at here
    obtain ⟨found, _, _, made, _, rfl⟩ := here
    cases doing : step.does with
    | write far sign =>
      simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
      obtain ⟨_, _, made⟩ := made
      split at made <;> simp_all
    | hold sign =>
      simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
      obtain ⟨_, _, made⟩ := made
      split at made <;> simp_all
    | use name => simp [doing, Doing.here] at made
  | (_, step) :: next :: rest, here => by
    simp only [Route.here] at here
    split at here
    · simp at here
    · exact here_blank here

theorem mem_fitting {all : List (Route Mark Name)} {work : Work Mark} {act : Act Mark} :
    act ∈ fitting all work ↔ ∃ route ∈ all, ∃ place ∈ route.places work.page, act ∈ route.here work place := by
  simp [fitting, Route.acts, List.mem_flatMap]

theorem option_fits {all : List (Route Mark Name)} {work : Work Mark} {act : Act Mark} (can : act ∈ options all work) :
    act ∈ fitting all work := by
  simp only [options, List.mem_eraseDups] at can
  split at can
  · exact can
  · simp only [fitting, List.mem_flatMap, List.mem_filter] at can ⊢
    obtain ⟨route, ⟨member, _⟩, here⟩ := can
    exact ⟨route, member, here⟩

/-- Work is over only when nothing fits. -/
theorem over_iff {all : List (Route Mark Name)} {work : Work Mark} : options all work = [] ↔ fitting all work = [] := by
  constructor
  · intro over
    have none_ : ∀ act, act ∉ options all work := by simp [over]
    simp only [options, List.mem_eraseDups] at none_
    split at none_
    · exact List.eq_nil_iff_forall_not_mem.mpr none_
    · rename_i some_; exact absurd (List.eq_nil_iff_forall_not_mem.mpr none_) some_
  · exact fun none_ => List.eq_nil_iff_forall_not_mem.mpr fun act can => by simpa [none_] using option_fits can

/-- A step never changes a mark that is already there. -/
theorem marks_stay {all : List (Route Mark Name)} {work : Work Mark} {act : Act Mark} (can : act ∈ options all work)
    {site : Site} {mark : Mark} (here : work.page.at site = some mark) : (work.after act).page.at site = some mark := by
  obtain ⟨_, _, _, _, way⟩ := mem_fitting.mp (option_fits can)
  obtain ⟨drops, done⟩ := act
  cases done with
  | written place other =>
    have blank := here_blank way
    simp only [Work.after]
    rw [Page.at_cons, ite_eq_right (by rintro rfl; simp [here] at blank)]
    exact here
  | held => exact here

/-- Every step narrows down what the page can become. -/
theorem narrows {all : List (Route Mark Name)} {work last : Work Mark} (reaches : Reaches all work last)
    {finished : Site → Option Mark} (still : last.page.Becomes finished) : work.page.Becomes finished := by
  induction reaches with
  | refl => exact still
  | step can _ ih => exact fun site mark here => ih still site mark (marks_stay can here)

/-- What is true of a page all along, when it started as this one. -/
structure Midway (page now : Page Mark) (finished : Site → Option Mark) : Prop where
  right : now.Becomes finished
  kept : ∀ site mark, page.at site = some mark → now.at site = some mark

/-- A part of a skill that goes only by the page, and isn't for being stuck. -/
def Plain (step : Step Mark Name) : Prop := step.uses = [] ∧ step.stuck = false

/-- From this page on, whatever the route offers to do is to write a mark that belongs where it goes, and the places that it
needs to be blank stay blank. -/
def Right (page : Page Mark) (finished : Site → Option Mark) (route : Route Mark Name) : Prop :=
  ∀ now, Midway page now finished → ∀ place act, act ∈ route.here ⟨now, []⟩ place →
    (∃ site mark, act = ⟨[], .written site mark⟩ ∧ finished site = some mark) ∧
    ∀ part ∈ route, ∀ far, (far, none) ∈ part.2.sees → finished (shift place far) = none

/-- These steps only write marks that belong. -/
structure Fills (all : List (Route Mark Name)) (page : Page Mark) (finished : Site → Option Mark) : Prop where
  plain : ∀ route ∈ all, ∀ part ∈ route, Plain part.2
  right : ∀ route ∈ all, Right page finished route
  start : page.Becomes finished

/-- In addition, some step fits until these places are filled. -/
structure Completes (all : List (Route Mark Name)) (page : Page Mark) (finished : Site → Option Mark) (places : List Site) : Prop
    extends Fills all page finished where
  distinct : places.Nodup
  /-- These are the places left to fill. -/
  listed : ∀ site, site ∈ places ↔ page.at site = none ∧ finished site ≠ none
  goes : ∀ now, Midway page now finished → (∃ site ∈ places, now.at site = none) → fitting all ⟨now, []⟩ ≠ []

section Fills

variable {all : List (Route Mark Name)} {page : Page Mark} {finished : Site → Option Mark} {places : List Site}

theorem mem_fits_plain {step : Step Mark Name} (plain : Plain step) {page : Page Mark} {place : Site} {found : Names Mark × List Mark} :
    found ∈ step.fits ⟨page, []⟩ place ↔ (∀ mark ∈ step.shows, ∃ seen ∈ page, seen.2 = mark) ∧ found.2 = [] ∧
      looks page place step.sees (fun _ => none) = some found.1 := by
  obtain ⟨names, drops⟩ := found
  simp only [Step.fits, plain.1, finds]
  split
  · rename_i shows
    rw [and_iff_right shows]
    cases looks page place step.sees fun _ => none <;> simp [eq_comm, and_comm]
  · rename_i shows; simp only [List.not_mem_nil, false_iff]; exact fun all => shows all.1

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

/-- Writing a mark that belongs takes nothing away from what a step goes by. -/
theorem fits_more {step : Step Mark Name} (plain : Plain step) {now : Page Mark} {place site : Site} {mark : Mark}
    (empty : now.at site = none) (blank : ∀ far, (far, none) ∈ step.sees → shift place far ≠ site) {found : Names Mark × List Mark}
    (fits : found ∈ step.fits ⟨now, []⟩ place) : found ∈ step.fits ⟨(site, mark) :: now, []⟩ place := by
  rw [mem_fits_plain plain] at fits ⊢
  refine ⟨fun mark member => ?_, fits.2.1, looks_more empty place _ _ _ fits.2.2 blank⟩
  obtain ⟨seen, there, same⟩ := fits.1 mark member
  exact ⟨seen, List.mem_cons_of_mem _ there, same⟩

theorem here_more {now : Page Mark} {place site target : Site} {mark other : Mark} (empty : now.at site = none) (apart : site ≠ target) :
    ∀ {route : Route Mark Name}, (∀ part ∈ route, Plain part.2) → (∀ part ∈ route, ∀ far, (far, none) ∈ part.2.sees → shift place far ≠ site) →
      ⟨[], .written target other⟩ ∈ route.here ⟨now, []⟩ place → ⟨[], .written target other⟩ ∈ route.here ⟨(site, mark) :: now, []⟩ place
  | [], _, _, here => by simp [Route.here] at here
  | [(name, step)], plain, blank, here => by
    simp only [Route.here, List.mem_filterMap, Option.map_eq_some_iff] at here ⊢
    obtain ⟨found, fits, done, made, same⟩ := here
    refine ⟨found, fits_more (plain (name, step) (by simp)) empty (blank (name, step) (by simp)) fits, done, ?_, by simpa using same⟩
    obtain rfl : done = .written target other := by simpa using congrArg Act.done same
    cases doing : step.does with
    | write far sign =>
      simp only [doing, Doing.here, Option.bind_eq_some_iff] at made ⊢
      obtain ⟨seen, value, made⟩ := made
      refine ⟨seen, value, ?_⟩
      split at made
      · rename_i free
        have same := made
        simp only [Option.some.injEq, Done.written.injEq] at same
        have still : Page.at ((site, mark) :: now) (shift place far) = none := by
          rw [Page.at_cons, ite_eq_right (by rw [same.1]; exact apart)]; exact free
        rw [ite_eq_left still]; exact made
      · simp at made
    | hold sign =>
      simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
      obtain ⟨_, _, made⟩ := made
      split at made <;> simp at made
    | use name => simp [doing, Doing.here] at made
  | (name, step) :: next :: rest, plain, blank, here => by
    simp only [Route.here] at here ⊢
    split at here
    · simp at here
    · rename_i some_
      obtain ⟨found, fits⟩ := List.exists_mem_of_ne_nil _ some_
      rw [ite_eq_right (List.ne_nil_of_mem (fits_more (plain (name, step) (by simp)) empty (blank (name, step) (by simp)) fits))]
      exact here_more empty apart (fun part member => plain part (by simp [member])) (fun part member => blank part (by simp [member])) here

theorem places_more {route : Route Mark Name} {page : Page Mark} {mark : Site × Mark} {place : Site}
    (member : place ∈ route.places page) : place ∈ route.places (mark :: page) := by
  unfold Route.places at member ⊢
  split at member <;> simp_all
  exact member.1

/-- Each option writes a mark that belongs, and takes nothing away from the others. -/
theorem Fills.option (fills : Fills all page finished) {now : Page Mark} (midway : Midway page now finished) {act : Act Mark}
    (can : act ∈ options all ⟨now, []⟩) : ruledOut all ⟨now, []⟩ act = 0 ∧ ∃ site mark, act = ⟨[], .written site mark⟩ ∧
      now.at site = none ∧ finished site = some mark ∧ Midway page ((site, mark) :: now) finished := by
  obtain ⟨route, member, place, near, here⟩ := mem_fitting.mp (option_fits can)
  obtain ⟨⟨site, mark, rfl, belongs⟩, _⟩ := fills.right route member now midway place act here
  have empty : now.at site = none := here_blank here
  refine ⟨?_, site, mark, rfl, empty, belongs, ?_, ?_⟩
  · rw [ruledOut, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro another open_
    simp only [decide_eq_true_eq, not_and, Decidable.not_not]
    intro different
    obtain ⟨route, member, place, near, here⟩ := mem_fitting.mp (option_fits open_)
    obtain ⟨⟨target, other, rfl, fits⟩, blank⟩ := fills.right route member now midway place another here
    refine mem_fitting.mpr ⟨route, member, place, places_more near, ?_⟩
    refine here_more empty (by rintro rfl; simp_all) (fills.plain route member) (fun part inside far none_ same => ?_) here
    have := blank part inside far none_
    simp_all
  · intro place seen there
    rw [Page.at_cons] at there
    split at there
    · simp_all
    · exact midway.right _ _ there
  · intro place seen there
    rw [Page.at_cons, ite_eq_right]
    · exact midway.kept _ _ there
    · rintro rfl; simp [midway.kept _ _ there] at empty

theorem Fills.reaches (fills : Fills all page finished) {first last : Work Mark} (reaches : Reaches all first last)
    (going : ∃ now, Midway page now finished ∧ first = ⟨now, []⟩) : ∃ now, Midway page now finished ∧ last = ⟨now, []⟩ := by
  induction reaches with
  | refl => exact going
  | step can _ ih =>
    obtain ⟨now, midway, rfl⟩ := going
    obtain ⟨_, site, mark, rfl, _, _, next⟩ := fills.option midway can
    exact ih ⟨_, next, rfl⟩

theorem Fills.begin (fills : Fills all page finished) : Midway page page finished := ⟨fills.start, fun _ _ => id⟩

/-- The same goes for some of the steps alone. -/
theorem Fills.some (fills : Fills all page finished) {part : List (Route Mark Name)} (within : ∀ route ∈ part, route ∈ all) :
    Fills part page finished :=
  ⟨fun route member => fills.plain route (within route member), fun route member => fills.right route (within route member), fills.start⟩

/-- Then a step takes one for what it does. While it is new, it also takes one for each thing that it goes by. -/
theorem Fills.load (fills : Fills all page finished) {now : Page Mark} (midway : Midway page now finished) {act : Act Mark}
    (can : act ∈ options all ⟨now, []⟩) : load all ⟨now, []⟩ act = 1 := by
  simp [Ink.load, (fills.option midway can).1]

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

theorem least_zero : ∀ list : List Nat, (∀ item ∈ list, item = 0) → least list = 0
  | [], _ => rfl
  | [one], all => all one (by simp)
  | one :: two :: rest, all => by
    rw [least, all one (by simp)]; simp
    simp

theorem Completes.over (completes : Completes all page finished places) {now : Page Mark} (midway : Midway page now finished) :
    options all ⟨now, []⟩ = [] ↔ left places now = 0 := by
  rw [over_iff]
  constructor
  · intro none_
    rw [left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro site member
    simp only [decide_eq_true_eq]
    exact fun empty => completes.goes now midway ⟨site, member, empty⟩ none_
  · intro none_
    rw [← over_iff]
    refine List.eq_nil_iff_forall_not_mem.mpr fun act can => ?_
    obtain ⟨_, site, mark, _, empty, belongs, _⟩ := completes.option midway can
    have before : page.at site = none := by
      cases here : page.at site with
      | none => rfl
      | some seen => simp [midway.kept _ _ here] at empty
    rw [left, List.length_eq_zero_iff, List.filter_eq_nil_iff] at none_
    exact none_ site ((completes.listed site).mpr ⟨before, by simp [belongs]⟩) (by simp [empty])

/-- Every way of working ends with the finished page. -/
theorem Completes.ends (completes : Completes all page finished places) {last : Work Mark}
    (reaches : Reaches all ⟨page, []⟩ last) (over : options all last = []) : last.page.at = finished := by
  obtain ⟨now, midway, rfl⟩ := completes.toFills.reaches reaches ⟨_, completes.begin, rfl⟩
  have none_ := (completes.over midway).mp over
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
      rw [left, List.length_eq_zero_iff, List.filter_eq_nil_iff] at none_
      exact absurd here (by simpa using none_ site ((completes.listed site).mpr ⟨empty, by simp [there]⟩))

theorem Completes.average (completes : Completes all page finished places) : ∀ (count : Nat) (now : Page Mark),
    Midway page now finished → average all (fun _ => true) count ⟨now, []⟩ = (min count (left places now) : Nat)
  | 0, now, _ => by simp [Ink.average]
  | count + 1, now, midway => by
    simp only [Ink.average]
    by_cases over : options all ⟨now, []⟩ = []
    · simp [over, (completes.over midway).mp over, Rat.div_def]
    · rw [sum_same _ ((min (count + 1) (left places now) : Nat) : Rat)]
      · have : ((options all ⟨now, []⟩).length : Rat) ≠ 0 := by
          have := List.length_pos_iff.mpr over
          exact_mod_cast (Nat.ne_of_gt this)
        rw [Rat.div_def, Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ this, Rat.one_mul]
      · intro act can
        have one : attention all (fun _ => true) ⟨now, []⟩ act = 1 := by
          simp only [attention, completes.load midway can, ite_true]
          rw [least_zero _ (by
            simp only [List.mem_map]; rintro _ ⟨route, _, rfl⟩
            have : ∀ list : Route Mark Name, (list.map fun _ => 0).sum = 0 := by
              intro list; induction list <;> simp_all
            exact this route)]
        obtain ⟨_, site, mark, rfl, empty, belongs, next⟩ := completes.option midway can
        have before : page.at site = none := by
          cases here : page.at site with
          | none => rfl
          | some seen => simp [midway.kept _ _ here] at empty
        have fewer := left_after (mark := mark) completes.distinct ((completes.listed site).mpr ⟨before, by simp [belongs]⟩) empty
        have step : Ink.average all (fun _ => true) count (Work.after ⟨now, []⟩ ⟨[], .written site mark⟩) = _ :=
          completes.average count _ next
        rw [step, one, ← fewer]
        have : min (count + 1) (left places ((site, mark) :: now) + 1) = min count (left places ((site, mark) :: now)) + 1 := by omega
        rw [this]; push_cast; grind

/-- The effort of doing the problem is the number of marks to write. -/
theorem Completes.does (completes : Completes all page finished places) (effort : Rat) :
    Does all (fun _ => true) ⟨page, []⟩ effort ↔ (places.length : Rat) ≤ effort := by
  have every : left places page = places.length := by
    rw [left, List.filter_eq_self.mpr fun site member => by simp [((completes.listed site).mp member).1]]
  constructor
  · intro does
    have := does places.length
    rwa [completes.average _ _ completes.begin, every, Nat.min_self] at this
  · intro enough count
    rw [completes.average _ _ completes.begin, every]
    refine Rat.le_trans ?_ enough
    exact_mod_cast Nat.min_le_right _ _

end Fills
/-! Skills that go by particular marks at particular places. -/

/-- See these marks and blanks, write that mark. -/
def see (sees : List (Site × Option Mark)) (place : Site) (mark : Mark) : Step Mark Name where
  sees := sees.map fun look => (look.1, look.2.map .mark)
  does := .write place (.mark mark)

/-- Where these marks and blanks are, this skill applies. -/
def useAt (sees : List (Site × Option Mark)) (name : Name) : Step Mark Name where
  sees := sees.map fun look => (look.1, look.2.map .mark)
  does := .use name

/-- The route amounts to one step, with its situation shared out among the uses on the way and the step itself. -/
inductive Amounts : Route Mark Name → List (Site × Option Mark) → Site → Mark → Prop where
  | step {name sees target mark} : Amounts [(name, see sees target mark)] sees target mark
  | use {name other sees rest target mark route} (next : Amounts route rest target mark) :
      Amounts ((name, useAt sees other) :: route) (sees ++ rest) target mark

theorem looks_see (now : Page Mark) (place : Site) (names last : Names Mark) (sees : List (Site × Option Mark)) :
    looks now place (sees.map fun look => (look.1, look.2.map .mark)) names = some last ↔
      last = names ∧ ∀ look ∈ sees, now.at (shift place look.1) = look.2 := by
  induction sees with
  | nil => simp [looks, eq_comm]
  | cons look sees ih =>
    obtain ⟨far, sign⟩ := look
    cases sign with
    | none => cases here : now.at (shift place far) <;> simp [looks, here, ih]
    | some mark =>
      cases here : now.at (shift place far) with
      | none => simp [looks, here]
      | some seen =>
        by_cases same : mark = seen
        · subst same; simp [looks, here, Sign.read, ih]
        · simp [looks, here, Sign.read, same, Ne.symm same]

section Amounts

variable {route : Route Mark Name} {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}

omit [DecidableEq Mark] in
theorem Amounts.looks (amounts : Amounts route sees target mark) :
    route.flatMap (·.2.sees) = sees.map fun look => (look.1, look.2.map .mark) := by
  induction amounts with
  | step => simp [see]
  | use _ ih => simp [useAt, ih]

omit [DecidableEq Mark] in
theorem Amounts.plain (amounts : Amounts route sees target mark) : ∀ part ∈ route, Plain part.2 := by
  induction amounts with
  | step => simp [see, Plain]
  | use _ ih => simpa [useAt, Plain] using ih

theorem Amounts.here (amounts : Amounts route sees target mark) {now : Page Mark} {place : Site} {act : Act Mark} :
    act ∈ route.here ⟨now, []⟩ place ↔ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
      now.at (shift place target) = none ∧ act = ⟨[], .written (shift place target) mark⟩ := by
  induction amounts with
  | @step name sees target mark =>
    have plain : Plain (see sees target mark : Step Mark Name) := ⟨rfl, rfl⟩
    simp only [Route.here, List.mem_filterMap, Option.map_eq_some_iff, mem_fits_plain plain]
    constructor
    · rintro ⟨⟨names, drops⟩, ⟨_, _, looked⟩, done, made, rfl⟩
      simp only [see, Doing.here, Sign.value, Option.bind_some] at made
      split at made
      · exact ⟨((looks_see ..).mp looked).2, by assumption, by simpa using made.symm⟩
      · simp at made
    · rintro ⟨seen, blank, rfl⟩
      exact ⟨(fun _ => none, []), ⟨by simp [see], rfl, (looks_see ..).mpr ⟨rfl, seen⟩⟩, .written (shift place target) mark,
        by simp [see, Doing.here, Sign.value, blank], by simp⟩
  | @use name other sees rest target mark route next ih =>
    have plain : Plain (useAt sees other : Step Mark Name) := ⟨rfl, rfl⟩
    have fits : (useAt sees other : Step Mark Name).fits ⟨now, []⟩ place = [] ↔ ¬ ∀ look ∈ sees, now.at (shift place look.1) = look.2 := by
      rw [List.eq_nil_iff_forall_not_mem]
      constructor
      · exact fun none_ seen => none_ (fun _ => none, []) ((mem_fits_plain plain).mpr ⟨by simp [useAt], rfl, (looks_see ..).mpr ⟨rfl, seen⟩⟩)
      · exact fun no found fit => no ((looks_see ..).mp ((mem_fits_plain plain).mp fit).2.2).2
    have unfold_ : Route.here ⟨now, []⟩ place ((name, useAt sees other) :: route) =
        if (useAt sees other : Step Mark Name).fits ⟨now, []⟩ place = [] then [] else Route.here ⟨now, []⟩ place route := by
      cases next <;> rfl
    rw [unfold_]
    by_cases seen : ∀ look ∈ sees, now.at (shift place look.1) = look.2
    · rw [ite_eq_right (fun none_ => fits.mp none_ seen), ih]
      simp only [List.mem_append, or_imp, forall_and]
      exact ⟨fun all => ⟨⟨seen, all.1⟩, all.2⟩, fun all => ⟨all.1.2, all.2⟩⟩
    · rw [ite_eq_left (fits.mpr seen)]
      simp only [List.not_mem_nil, false_iff]
      exact fun all => seen fun look member => all.1 look (List.mem_append_left _ member)

/-- The step fits wherever its situation is on the page and its place is blank. -/
theorem Amounts.opens {all : List (Route Mark Name)} {far : Site} {first : Mark} {rest : List (Site × Option Mark)}
    (amounts : Amounts route ((far, some first) :: rest) target mark) (member : route ∈ all) {now : Page Mark}
    (place : Site) (seen : ∀ look ∈ (far, some first) :: rest, now.at (shift place look.1) = look.2)
    (blank : now.at (shift place target) = none) : fitting all ⟨now, []⟩ ≠ [] := by
  refine List.ne_nil_of_mem (mem_fitting.mpr ⟨route, member, place, ?_, amounts.here.mpr ⟨seen, blank, rfl⟩⟩)
  have here := Page.mem_of_at (seen (far, some first) (by simp))
  simp only [Route.places, amounts.looks, List.map_cons, Option.map_some, List.find?_cons, Option.isSome_some, List.mem_map]
  exact ⟨_, here, by simp [shift]⟩

end Amounts
end Ink
