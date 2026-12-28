import Machine

/-! Work that fills in a page.

Paper only gains marks, so each step narrows down what the finished page can be. Suppose that every mark a skill writes
is the one that belongs in its place, whatever order the learner takes the steps in. Then the page comes out the same,
nothing is ruled out along the way, and the effort is the number of marks to write, and one more if the skill uses
another. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Ink

variable {Mark Name : Type} [DecidableEq Mark] [DecidableEq Name]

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

theorem ways_blank {step : Step Mark Name} {work : Work Mark Name} {level : Nat} {drops : List Mark} {site : Site} {mark : Mark}
    (way : ⟨drops, .written site mark⟩ ∈ step.ways work level) : work.page.at site = none := by
  simp only [Step.ways, List.mem_flatMap] at way
  obtain ⟨place, _, way⟩ := way
  split at way
  · simp at way
  · simp only [List.mem_filterMap, Option.map_eq_some_iff, Act.mk.injEq] at way
    obtain ⟨found, _, _, made, _, rfl⟩ := way
    cases doing : step.does with
    | write far sign =>
      simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
      obtain ⟨_, _, made⟩ := made
      split at made <;> simp_all
    | hold sign =>
      simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
      obtain ⟨_, _, made⟩ := made
      split at made <;> simp_all
    | use name => simp only [doing, Doing.here] at made; split at made <;> simp_all
    | stop => simp only [doing, Doing.here] at made; split at made <;> simp_all

theorem mem_fitting {skills : Library Mark Name} {work : Work Mark Name} {act : Act Mark Name} :
    act ∈ fitting skills work ↔ ∃ level name, work.inUse[level]? = some name ∧ ∃ step ∈ skills name, act ∈ step.ways work level := by
  simp only [fitting, offers, List.mem_flatMap, List.mem_append, List.mem_filter, Prod.exists, List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨name, level, here, ⟨step, ⟨member, _⟩, way⟩ | ⟨step, ⟨member, _⟩, way⟩⟩ <;>
      exact ⟨level, name, here, step, member, way⟩
  · rintro ⟨level, name, here, step, member, way⟩
    refine ⟨name, level, here, ?_⟩
    cases stuck : step.stuck
    · exact .inl ⟨step, ⟨member, by simp [stuck]⟩, way⟩
    · exact .inr ⟨step, ⟨member, by simp [stuck]⟩, way⟩

theorem option_fits {skills : Library Mark Name} {work : Work Mark Name} {act : Act Mark Name}
    (can : act ∈ options skills work) : act ∈ fitting skills work := by
  simp only [options, List.mem_eraseDups] at can
  cases found : (work.inUse.zipIdx.map (offers skills work false) ++ work.inUse.zipIdx.reverse.map (offers skills work true)).find? (· ≠ []) with
  | none => rw [found] at can; simp at can
  | some turn =>
    rw [found, Option.getD_some] at can
    have member := List.mem_of_find?_eq_some found
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at member
    simp only [fitting, List.mem_flatMap, List.mem_append]
    rcases member with ⟨skill, inside, rfl⟩ | ⟨skill, inside, rfl⟩
    · exact ⟨skill, inside, .inl can⟩
    · exact ⟨skill, inside, .inr can⟩

/-- Work is over only when nothing fits. -/
theorem over_iff {skills : Library Mark Name} {work : Work Mark Name} : options skills work = [] ↔ fitting skills work = [] := by
  constructor
  · intro over
    refine List.eq_nil_iff_forall_not_mem.mpr fun act fits => ?_
    simp only [options] at over
    cases found : (work.inUse.zipIdx.map (offers skills work false) ++ work.inUse.zipIdx.reverse.map (offers skills work true)).find? (· ≠ []) with
    | some turn =>
      rw [found, Option.getD_some] at over
      have full := List.find?_some found
      cases turn with
      | nil => simp at full
      | cons act rest => simp [List.eraseDups_cons] at over
    | none =>
      rw [List.find?_eq_none] at found
      simp only [fitting, List.mem_flatMap, List.mem_append] at fits
      obtain ⟨skill, inside, here | here⟩ := fits
      · have := found (offers skills work false skill) (List.mem_append_left _ (List.mem_map_of_mem inside))
        simp at this; simp [this] at here
      · have := found (offers skills work true skill) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_reverse.mpr inside)))
        simp at this; simp [this] at here
  · exact fun none_ => List.eq_nil_iff_forall_not_mem.mpr fun act can => by simpa [none_] using option_fits can

/-- A step never changes a mark that is already there. -/
theorem marks_stay {skills : Library Mark Name} {work : Work Mark Name} {act : Act Mark Name} (can : act ∈ options skills work)
    {site : Site} {mark : Mark} (here : work.page.at site = some mark) : (work.after act).page.at site = some mark := by
  obtain ⟨_, _, _, step, _, way⟩ := mem_fitting.mp (option_fits can)
  obtain ⟨drops, done⟩ := act
  cases done with
  | written place other =>
    have blank := ways_blank way
    simp only [Work.after]
    rw [Page.at_cons, ite_eq_right (by rintro rfl; simp [here] at blank)]
    exact here
  | _ => exact here

/-- Every step narrows down what the page can become. -/
theorem narrows {skills : Library Mark Name} {work last : Work Mark Name} (reaches : Reaches skills work last)
    {finished : Site → Option Mark} (still : last.page.Becomes finished) : work.page.Becomes finished := by
  induction reaches with
  | refl => exact still
  | step can _ ih => exact fun site mark here => ih still site mark (marks_stay can here)

/-- What is true of a page all along, when it started as this one. -/
structure Midway (page now : Page Mark) (finished : Site → Option Mark) : Prop where
  right : now.Becomes finished
  kept : ∀ site mark, page.at site = some mark → now.at site = some mark

/-- A step that writes, and goes only by the page. -/
def Plain (step : Step Mark Name) : Prop := step.uses = [] ∧ step.stuck = false ∧ ∃ far sign, step.does = .write far sign

/-- From this page on, every mark that the step writes is the one that belongs there, and the places that it needs to be
blank stay blank. -/
def Right (page : Page Mark) (finished : Site → Option Mark) (step : Step Mark Name) : Prop :=
  ∀ now, Midway page now finished → ∀ place names, looks now place step.sees (fun _ => none) = some names →
    (∀ far sign mark, step.does = .write far sign → sign.value names = some mark → now.at (shift place far) = none →
      finished (shift place far) = some mark) ∧
    ∀ far, (far, none) ∈ step.sees → finished (shift place far) = none

/-- This skill only writes marks that belong, and may use one other skill, which does the same. -/
structure Fills (skills : Library Mark Name) (skill : Name) (other : Option Name) (page : Page Mark)
    (finished : Site → Option Mark) : Prop where
  own : ∀ step ∈ skills skill, Plain step ∨ step.uses = [] ∧ step.stuck = false ∧ ∃ name, other = some name ∧ step.does = .use name
  others : ∀ name, other = some name → ∀ step ∈ skills name, Plain step
  right : ∀ name, name = skill ∨ other = some name → ∀ step ∈ skills name, Right page finished step
  start : page.Becomes finished

/-- In addition, some step fits until these places are filled. -/
structure Completes (skills : Library Mark Name) (skill : Name) (other : Option Name) (page : Page Mark)
    (finished : Site → Option Mark) (places : List Site) : Prop extends Fills skills skill other page finished where
  distinct : places.Nodup
  /-- These are the places left to fill. -/
  listed : ∀ site, site ∈ places ↔ page.at site = none ∧ finished site ≠ none
  /-- The other skill can be taken up at any time. -/
  takes : ∀ name, other = some name → ∀ now, Midway page now finished → ∃ step ∈ skills skill,
    ⟨[], .started name⟩ ∈ step.ways ⟨now, [], [skill]⟩ 0
  goes : ∀ now, Midway page now finished → (∃ site ∈ places, now.at site = none) →
    fitting skills ⟨now, [], skill :: other.toList⟩ ≠ []

section Fills

variable {skills : Library Mark Name} {skill : Name} {other : Option Name} {page : Page Mark} {finished : Site → Option Mark}
  {places : List Site}

theorem mem_ways_plain {step : Step Mark Name} (uses : step.uses = []) {far : Site} {sign : Sign Mark}
    (does : step.does = .write far sign) {page : Page Mark} {inUse : List Name} {level : Nat} {act : Act Mark Name} :
    act ∈ step.ways ⟨page, [], inUse⟩ level ↔ ∃ place ∈ step.places page, ∃ names,
      looks page place step.sees (fun _ => none) = some names ∧ ∃ mark, sign.value names = some mark ∧
        page.at (shift place far) = none ∧ act = ⟨[], .written (shift place far) mark⟩ := by
  simp only [Step.ways, List.mem_flatMap, uses, does, finds, Doing.here]
  refine exists_congr fun place => and_congr_right fun _ => ?_
  cases looks page place step.sees fun _ => none with
  | none => simp
  | some names =>
    cases value : sign.value names with
    | none => simp [value]
    | some mark => by_cases blank : page.at (shift place far) = none <;> simp [value, blank, eq_comm]

theorem mem_ways_use {step : Step Mark Name} (uses : step.uses = []) {name : Name} (does : step.does = .use name)
    {page : Page Mark} {inUse : List Name} {level : Nat} {act : Act Mark Name} :
    act ∈ step.ways ⟨page, [], inUse⟩ level ↔ level + 1 = inUse.length ∧ act = ⟨[], .started name⟩ ∧
      ∃ place ∈ step.places page, ∃ names, looks page place step.sees (fun _ => none) = some names := by
  simp only [Step.ways, List.mem_flatMap, uses, does, finds, Doing.here]
  constructor
  · rintro ⟨place, near, way⟩
    cases looked : looks page place step.sees fun _ => none with
    | none => simp [looked] at way
    | some names =>
      rw [looked] at way
      by_cases top : level + 1 = inUse.length <;> simp [top] at way
      exact ⟨top, way, place, near, names, looked⟩
  · rintro ⟨top, rfl, place, near, names, looked⟩
    exact ⟨place, near, by simp [looked, top]⟩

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

theorem places_more {step : Step Mark Name} {page : Page Mark} {mark : Site × Mark} {place : Site}
    (member : place ∈ step.places page) : place ∈ step.places (mark :: page) := by
  unfold Step.places at member ⊢
  split at member <;> simp_all

/-- Work in progress: the skill alone, or together with the one it uses. -/
def Going (skill : Name) (other : Option Name) (page : Page Mark) (finished : Site → Option Mark) (work : Work Mark Name) : Prop :=
  ∃ now, Midway page now finished ∧ (work = ⟨now, [], [skill]⟩ ∨ ∃ name, other = some name ∧ work = ⟨now, [], [skill, name]⟩)

theorem Fills.going (fills : Fills skills skill other page finished) : Going skill other page finished ⟨page, [], [skill]⟩ :=
  ⟨page, ⟨fills.start, fun _ _ => id⟩, .inl rfl⟩

/-- Whatever fits either writes a mark that belongs, or takes up the other skill. -/
theorem Fills.fit (fills : Fills skills skill other page finished) {now : Page Mark} (midway : Midway page now finished)
    {inUse : List Name} (known : ∀ level name, inUse[level]? = some name → (name = skill ∧ level = 0) ∨ other = some name)
    {act : Act Mark Name} (fits : act ∈ fitting skills ⟨now, [], inUse⟩) :
    (∃ site mark, act = ⟨[], .written site mark⟩ ∧ now.at site = none ∧ finished site = some mark ∧
      ∀ later more, (∃ place seen, now.at place = none ∧ finished place = some seen ∧ later = (place, seen) :: now ∧ place ≠ site) ∨ later = now →
        act ∈ fitting skills ⟨later, [], inUse ++ more⟩) ∨
    ∃ name, other = some name ∧ inUse.length = 1 ∧ act = ⟨[], .started name⟩ ∧
      ∀ place seen, now.at place = none → finished place = some seen → act ∈ fitting skills ⟨(place, seen) :: now, [], inUse⟩ := by
  obtain ⟨level, name, here, step, member, way⟩ := mem_fitting.mp fits
  have which : name = skill ∨ other = some name := (known _ _ here).imp And.left id
  have right := fills.right name which step member now midway
  have kind : Plain step ∨ level = 0 ∧ step.uses = [] ∧ step.stuck = false ∧ ∃ name, other = some name ∧ step.does = .use name := by
    rcases known _ _ here with ⟨rfl, rfl⟩ | same
    · exact (fills.own step member).imp id fun use => ⟨rfl, use⟩
    · exact .inl (fills.others name same step member)
  rcases kind with ⟨uses, _, far, sign, does⟩ | ⟨rfl, uses, _, next, same, does⟩
  · left
    obtain ⟨place, near, names, looked, mark, value, blank, rfl⟩ := (mem_ways_plain uses does).mp way
    have right := right place names looked
    refine ⟨_, _, rfl, blank, right.1 far sign mark does value blank, fun later more changed => ?_⟩
    have here' : (inUse ++ more)[level]? = some name := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here
    refine mem_fitting.mpr ⟨level, name, here', step, member, (mem_ways_plain uses does).mpr ?_⟩
    rcases changed with ⟨site, seen, empty, belongs, rfl, apart⟩ | rfl
    · refine ⟨place, places_more near, names, looks_more empty place _ _ _ looked fun far' none_ same => ?_, mark, value, ?_, rfl⟩
      · have := right.2 far' none_; simp_all
      · rw [Page.at_cons, ite_eq_right apart]; exact blank
    · exact ⟨place, near, names, looked, mark, value, blank, rfl⟩
  · right
    obtain ⟨top, rfl, place, near, names, looked⟩ := (mem_ways_use uses does).mp way
    refine ⟨next, same, by omega, rfl, fun site seen empty belongs => ?_⟩
    refine mem_fitting.mpr ⟨0, name, here, step, member, (mem_ways_use uses does).mpr ⟨top, rfl, place, places_more near, names, ?_⟩⟩
    exact looks_more empty place _ _ _ looked fun far' none_ same => by have := (right place names looked).2 far' none_; simp_all

theorem known_one : ∀ (level : Nat) (name : Name), [skill][level]? = some name → (name = skill ∧ level = 0) ∨ other = some name := by
  intro level name here
  cases level <;> simp_all

theorem known_two {next : Name} (same : other = some next) :
    ∀ (level : Nat) (name : Name), [skill, next][level]? = some name → (name = skill ∧ level = 0) ∨ other = some name := by
  intro level name here
  match level with
  | 0 => simp_all
  | 1 => simp_all
  | _ + 2 => simp at here

/-- Each option leaves work in progress, takes nothing away from the others, and either fills a place or takes up the other
skill. -/
theorem Fills.option (fills : Fills skills skill other page finished) {work : Work Mark Name}
    (going : Going skill other page finished work) {act : Act Mark Name} (can : act ∈ options skills work) :
    work.mind = [] ∧ ruledOut skills work act = 0 ∧ Going skill other page finished (work.after act) ∧
      ((∃ site mark, work.page.at site = none ∧ finished site = some mark ∧
          work.after act = { work with page := (site, mark) :: work.page }) ∨
        ∃ name, other = some name ∧ work.inUse = [skill] ∧ work.after act = { work with inUse := [skill, name] }) := by
  obtain ⟨now, midway, shape⟩ := going
  have grown : ∀ site mark, now.at site = none → finished site = some mark → Midway page ((site, mark) :: now) finished := by
    intro site mark empty belongs
    constructor
    · intro place seen here
      rw [Page.at_cons] at here
      split at here
      · simp_all
      · exact midway.right _ _ here
    · intro place seen here
      rw [Page.at_cons, ite_eq_right]
      · exact midway.kept _ _ here
      · rintro rfl; simp [midway.kept _ _ here] at empty
  have main : ∀ inUse : List Name, (∀ level name, inUse[level]? = some name → (name = skill ∧ level = 0) ∨ other = some name) →
      act ∈ options skills ⟨now, [], inUse⟩ → ruledOut skills ⟨now, [], inUse⟩ act = 0 := by
    intro inUse known can
    rw [ruledOut, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro another open_
    simp only [decide_eq_true_eq, not_and, Decidable.not_not]
    intro different
    rcases fills.fit midway known (option_fits can) with ⟨site, mark, rfl, empty, belongs, _⟩ | ⟨name, same, one, rfl, _⟩ <;>
    rcases fills.fit midway known (option_fits open_) with ⟨site', mark', rfl, empty', belongs', stays⟩ | ⟨name', same', one', rfl, stays⟩
    · have := stays ((site, mark) :: now) [] (.inl ⟨site, mark, empty, belongs, rfl, by rintro rfl; simp_all⟩)
      simpa [Work.after] using this
    · simpa [Work.after] using stays site mark empty belongs
    · simpa [Work.after] using stays now [name] (.inr rfl)
    · simp_all
  rcases shape with rfl | ⟨next, same, rfl⟩
  · refine ⟨rfl, main _ known_one can, ?_⟩
    rcases fills.fit midway known_one (option_fits can) with ⟨site, mark, rfl, empty, belongs, _⟩ | ⟨name, same, one, rfl, _⟩
    · exact ⟨⟨_, grown _ _ empty belongs, .inl rfl⟩, .inl ⟨site, mark, empty, belongs, rfl⟩⟩
    · exact ⟨⟨now, midway, .inr ⟨name, same, rfl⟩⟩, .inr ⟨name, same, rfl, rfl⟩⟩
  · refine ⟨rfl, main _ (known_two same) can, ?_⟩
    rcases fills.fit midway (known_two same) (option_fits can) with ⟨site, mark, rfl, empty, belongs, _⟩ | ⟨name, _, one, _⟩
    · exact ⟨⟨_, grown _ _ empty belongs, .inr ⟨next, same, rfl⟩⟩, .inl ⟨site, mark, empty, belongs, rfl⟩⟩
    · simp at one

theorem Fills.reaches (fills : Fills skills skill other page finished) {first last : Work Mark Name}
    (reaches : Reaches skills first last) (going : Going skill other page finished first) : Going skill other page finished last := by
  induction reaches with
  | refl => exact going
  | step can _ ih => exact ih (fills.option going can).2.2.1

/-- The other skill, by itself, from any page that the work has reached. -/
theorem Fills.alone (fills : Fills skills skill other page finished) {name : Name} (same : other = some name) {now : Page Mark}
    (midway : Midway page now finished) : Fills skills name none now finished where
  own step member := .inl (fills.others name same step member)
  others _ none_ := by simp at none_
  right part which step member later further := by
    obtain rfl : part = name := by simpa using which
    exact fills.right part (.inr same) step member later ⟨further.right, fun _ _ here => further.kept _ _ (midway.kept _ _ here)⟩
  start := midway.right

/-- While a step is new, it takes one for each thing that it looks at and one for what it does, if whatever it uses is mastered. -/
theorem Fills.costs {mastered : Name → Bool} {starts : Work Mark Name → Prop}
    (all : ∀ work, starts work → ∃ other page finished, Fills skills skill other page finished ∧ work = ⟨page, [], [skill]⟩ ∧
      ∀ name, other = some name → mastered name = true)
    {part : Name} {step : Step Mark Name} (plain : step.uses = []) : Costs skills mastered starts part step step.size := by
  refine ⟨Nat.le_refl _, fun first work act level begins reaches can _ _ => ?_⟩
  obtain ⟨other, page, finished, fills, rfl, known⟩ := all first begins
  have going := fills.reaches reaches fills.going
  obtain ⟨mind, ruled, _⟩ := fills.option going can
  have strangers : (work.inUse.tail.filter fun name => !mastered name) = [] := by
    obtain ⟨now, _, rfl | ⟨name, same, rfl⟩⟩ := going
    · rfl
    · simp [known name same]
  simp [load, mind, ruled, strangers, Step.size, plain]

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

/-- What is left to do: the places to fill, and taking up the other skill. -/
def Completes.rest (places : List Site) (other : Option Name) (work : Work Mark Name) : Nat :=
  left places work.page + if work.inUse.length = 1 then other.toList.length else 0

theorem least_zero : ∀ list : List Nat, (∀ item ∈ list, item = 0) → least list = 0
  | [], _ => rfl
  | [one], all => all one (by simp)
  | one :: two :: rest, all => by
    rw [least, all one (by simp)]; simp
    simp

theorem Completes.over (completes : Completes skills skill other page finished places) {work : Work Mark Name}
    (going : Going skill other page finished work) : options skills work = [] ↔ rest places other work = 0 := by
  obtain ⟨now, midway, shape⟩ := going
  have full : fitting skills ⟨now, [], skill :: other.toList⟩ = [] → left places now = 0 := by
    intro none_
    rw [left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro site member
    simp only [decide_eq_true_eq]
    exact fun empty => completes.goes now midway ⟨site, member, empty⟩ none_
  have done : left places now = 0 → ∀ inUse : List Name,
      (∀ level name, inUse[level]? = some name → (name = skill ∧ level = 0) ∨ other = some name) →
      (inUse.length = 1 → other = none) → fitting skills ⟨now, [], inUse⟩ = [] := by
    intro none_ inUse known enough
    refine List.eq_nil_iff_forall_not_mem.mpr fun act fits => ?_
    rcases completes.fit midway known fits with ⟨site, mark, _, empty, belongs, _⟩ | ⟨name, same, one, _⟩
    · have before : page.at site = none := by
        cases here : page.at site with
        | none => rfl
        | some seen => simp [midway.kept _ _ here] at empty
      rw [left, List.length_eq_zero_iff, List.filter_eq_nil_iff] at none_
      exact none_ site ((completes.listed site).mpr ⟨before, by simp [belongs]⟩) (by simp [empty])
    · simp [enough one] at same
  rw [over_iff]
  rcases shape with rfl | ⟨next, same, rfl⟩
  · cases other with
    | none =>
      simp only [rest, Option.toList, List.length_nil, List.length_singleton, ite_true, Nat.add_zero]
      exact ⟨full, fun zero => done zero _ known_one fun _ => rfl⟩
    | some name =>
      simp only [rest, Option.toList, List.length_singleton, ite_true]
      constructor
      · intro none_
        obtain ⟨step, member, way⟩ := completes.takes name rfl now midway
        have := mem_fitting.mpr ⟨0, skill, rfl, step, member, way⟩
        simp [none_] at this
      · simp
  · subst same
    simp only [rest, List.length_cons, List.length_nil]
    exact ⟨fun none_ => by simpa using full none_, fun zero => done (by simpa using zero) _ (known_two rfl) (by simp)⟩

/-- Every way of working ends with the finished page. -/
theorem Completes.ends (completes : Completes skills skill other page finished places) {last : Work Mark Name}
    (reaches : Reaches skills ⟨page, [], [skill]⟩ last) (over : options skills last = []) : last.page.at = finished := by
  have going := completes.toFills.reaches reaches completes.going
  have zero := (completes.over going).mp over
  obtain ⟨now, midway, shape⟩ := going
  have same : last.page = now := by rcases shape with rfl | ⟨_, _, rfl⟩ <;> rfl
  have none_ : left places now = 0 := by rw [← same]; unfold rest at zero; omega
  rw [same]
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

theorem Completes.average (completes : Completes skills skill other page finished places) : ∀ (count : Nat) (work : Work Mark Name),
    Going skill other page finished work → average skills (fun _ => true) count work = (min count (rest places other work) : Nat)
  | 0, work, _ => by simp [Ink.average]
  | count + 1, work, going => by
    simp only [Ink.average]
    by_cases over : options skills work = []
    · simp [over, (completes.over going).mp over, Rat.div_def]
    · rw [sum_same _ ((min (count + 1) (rest places other work) : Nat) : Rat)]
      · have : ((options skills work).length : Rat) ≠ 0 := by
          have := List.length_pos_iff.mpr over
          exact_mod_cast (Nat.ne_of_gt this)
        rw [Rat.div_def, Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ this, Rat.one_mul]
      · intro act can
        obtain ⟨mind, ruled, next, change⟩ := completes.option going can
        have fewer : rest places other (work.after act) + 1 = rest places other work := by
          rcases change with ⟨site, mark, empty, belongs, same⟩ | ⟨name, same, one, two⟩
          · have before : page.at site = none := by
              obtain ⟨now, midway, shape⟩ := going
              have same : work.page = now := by rcases shape with rfl | ⟨_, _, rfl⟩ <;> rfl
              cases here : page.at site with
              | none => rfl
              | some seen => simp [same, midway.kept _ _ here] at empty
            have := left_after (mark := mark) completes.distinct ((completes.listed site).mpr ⟨before, by simp [belongs]⟩) empty
            rw [same]; simp only [rest]; omega
          · rw [two]; simp [rest, one, same]
        rw [completes.average count _ next]
        have one : attention skills (fun _ => true) work act = 1 := by
          simp only [attention, load, mind, ruled]
          rw [least_zero _ (by simp only [List.mem_flatMap, List.mem_map, ite_true]; rintro _ ⟨_, _, _, _, rfl⟩; rfl)]
          simp
        rw [one, ← fewer]
        have : min (count + 1) (rest places other (work.after act) + 1) = min count (rest places other (work.after act)) + 1 := by omega
        rw [this]; push_cast; grind

/-- The effort of doing the problem is the number of marks to write, and one more for using the other skill. -/
theorem Completes.does (completes : Completes skills skill other page finished places) (effort : Rat) :
    Does skills (fun _ => true) ⟨page, [], [skill]⟩ effort ↔ ((places.length + other.toList.length : Nat) : Rat) ≤ effort := by
  have all : rest places other ⟨page, [], [skill]⟩ = places.length + other.toList.length := by
    simp only [rest, left, List.length_singleton, ite_true]
    rw [List.filter_eq_self.mpr fun site member => by simp [((completes.listed site).mp member).1]]
  constructor
  · intro does
    have := does (places.length + other.toList.length)
    rwa [completes.average _ _ completes.going, all, Nat.min_self] at this
  · intro enough count
    rw [completes.average _ _ completes.going, all]
    refine Rat.le_trans ?_ enough
    exact_mod_cast Nat.min_le_right _ _

end Fills
end Ink
