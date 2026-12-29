import Machine

/-! Skills that fill in a page.

Paper only gains marks, so each step leaves fewer pages that can still come about. This says nothing about which answers are
right. Suppose that every mark that the steps write
is the one that belongs in its place, whatever order the learner takes them in. Then the page comes out the same, nothing is
ruled out along the way, and the attention adds up over the places to fill. -/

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

/-- A page that shows what a function says at each of these places. -/
theorem Page.at_built (marks : Site → Option Mark) (sites : List Site) (place : Site) :
    Page.at (sites.filterMap fun place => (marks place).map fun mark => (place, mark)) place =
      if place ∈ sites then marks place else none := by
  induction sites with
  | nil => rfl
  | cons other sites ih =>
    cases here : marks other with
    | none =>
      simp only [List.filterMap_cons, here, Option.map_none, ih, List.mem_cons]
      by_cases same : place = other
      · subst same; simp [here]
      · simp [same]
    | some mark =>
      simp only [List.filterMap_cons, here, Option.map_some, Page.at_cons, ih, List.mem_cons]
      by_cases same : other = place
      · subst same; simp [here]
      · simp [same, Ne.symm same]

/-- The finished pages that this page can still become. -/
def Page.Becomes (page : Page Mark) (finished : Site → Option Mark) : Prop :=
  ∀ site mark, page.at site = some mark → finished site = some mark

theorem here_blank {work : Work Mark} {place : Site} {drops : List Mark} {site : Site} {mark : Mark} {step : Step Mark}
    (here : ⟨drops, .written site mark⟩ ∈ step.here work place) : work.page.at site = none := by
  simp only [Step.here, List.mem_filterMap, Option.map_eq_some_iff, Act.mk.injEq] at here
  obtain ⟨found, _, _, made, _, rfl⟩ := here
  cases doing : step.does with
  | write way sign =>
    simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
    obtain ⟨_, _, _, _, made⟩ := made
    split at made <;> simp_all
  | hold sign =>
    simp only [doing, Doing.here, Option.bind_eq_some_iff] at made
    obtain ⟨_, _, made⟩ := made
    split at made <;> simp_all

/-- A step never changes a mark that is already there. -/
theorem marks_stay {all : List (Step Mark)} {work : Work Mark} {act : Act Mark} (can : act ∈ options all work)
    {site : Site} {mark : Mark} (here : work.page.at site = some mark) : (work.after act).page.at site = some mark := by
  obtain ⟨step, _, offers⟩ := mem_options.mp can
  obtain ⟨_, _, way⟩ := List.mem_flatMap.mp offers
  obtain ⟨drops, done⟩ := act
  cases done with
  | written place other =>
    have blank := here_blank way
    simp only [Work.after]
    rw [Page.at_cons, ite_eq_right (by rintro rfl; simp [here] at blank)]
    exact here
  | held => exact here

/-- What the page can become after a step, it could become before. This is about pages, not about right answers. -/
theorem narrows {all : List (Step Mark)} {work last : Work Mark} (reaches : Reaches all work last)
    {finished : Site → Option Mark} (still : last.page.Becomes finished) : work.page.Becomes finished := by
  induction reaches with
  | refl => exact still
  | step can _ ih => exact fun site mark here => ih still site mark (marks_stay can here)

/-! Steps that go by particular marks at particular places. -/

/-- Look at squares that lie here from the mark where the step is taken. Each way goes from the nearest square already looked at. -/
def near (sees : List (Site × Option (Sign Mark))) : List (Path × Option (Sign Mark)) :=
  (routes [((0, 0), [])] (sees.map (·.1))).zip (sees.map (·.2))

/-- The way to the place that lies here, after looking at those squares. -/
def nearTo (sees : List (Site × Option (Sign Mark))) (target : Site) : Path :=
  (routes [((0, 0), [])] (sees.map (·.1) ++ [target])).getLastD []

omit [DecidableEq Mark] in
theorem near_far (sees : List (Site × Option (Sign Mark))) : (near sees).map (fun look => (look.1.far, look.2)) = sees.map fun look => (some look.1, look.2) := by
  have ways := routes_far (sites := sees.map (·.1)) (known := [((0, 0), [])]) (by intro one member; cases List.mem_singleton.mp member; rfl)
  unfold near
  generalize routes [((0, 0), [])] (sees.map (·.1)) = found at ways
  induction sees generalizing found with
  | nil => cases found <;> simp
  | cons look sees ih =>
    cases found with
    | nil => simp at ways
    | cons way found =>
      simp only [List.map_cons, List.cons.injEq] at ways
      simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq, ways.1, true_and]
      exact ih found ways.2

omit [DecidableEq Mark] in
theorem nearTo_far (sees : List (Site × Option (Sign Mark))) (target : Site) : (nearTo sees target).far = some target := by
  have ways := routes_far (sites := sees.map (·.1) ++ [target]) (known := [((0, 0), [])]) (by intro one member; cases List.mem_singleton.mp member; rfl)
  unfold nearTo
  generalize routes [((0, 0), [])] (sees.map (·.1) ++ [target]) = found at ways
  have last := congrArg List.getLast? ways
  rw [List.getLast?_map, List.map_append, List.map_singleton, List.getLast?_concat] at last
  obtain ⟨way, there, same⟩ := Option.map_eq_some_iff.mp last
  rw [List.getLastD_eq_getLast?, there]; exact same

/-- See these marks and blanks, write that mark. -/
def see (sees : List (Site × Option Mark)) (place : Site) (mark : Mark) : Step Mark where
  sees := near (sees.map fun look => (look.1, look.2.map .mark))
  does := .write (nearTo (sees.map fun look => (look.1, look.2.map .mark)) place) (.mark mark)

theorem see_inj {sees others : List (Site × Option Mark)} {place other : Site} {mark another : Mark} :
    see sees place mark = see others other another ↔ sees = others ∧ place = other ∧ mark = another := by
  constructor
  · intro same
    simp only [see, Step.mk.injEq, Doing.write.injEq, Sign.mark.injEq] at same
    have places := congrArg Path.far same.2.2.1
    rw [nearTo_far, nearTo_far] at places
    have looks := congrArg (List.map fun look => (look.1.far, look.2)) same.1
    rw [near_far, near_far, List.map_map, List.map_map] at looks
    exact ⟨(List.map_inj_right (by rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp)).mp looks, Option.some.inj places, same.2.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The squares that a step looks at, when they lie at a known distance. -/
theorem looks_far (now : Page Mark) (place : Site) (names last : Names Mark) : ∀ {ways : List (Path × Option (Sign Mark))} {sees : List (Site × Option Mark)},
    ways.map (fun look => (look.1.far, look.2)) = sees.map (fun look => (some look.1, look.2.map .mark)) →
    (looks now place ways names = some last ↔ last = names ∧ ∀ look ∈ sees, now.at (shift place look.1) = look.2)
  | [], [], _ => by simp [looks, eq_comm]
  | [], _ :: _, same | _ :: _, [], same => by simp at same
  | (way, sign) :: ways, (far, mark) :: sees, same => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨at_, rfl⟩, same⟩ := same
    have ih := looks_far now place names last same
    simp only [looks, Path.to_far now at_]
    cases mark with
    | none => cases here : now.at (shift place far) <;> simp [here, ih]
    | some mark =>
      cases here : now.at (shift place far) with
      | none => simp [here]
      | some seen =>
        by_cases same : mark = seen
        · subst same; simp [here, Sign.read, ih]
        · simp [here, Sign.read, same, Ne.symm same]

theorem looks_see (now : Page Mark) (place : Site) (names last : Names Mark) (sees : List (Site × Option Mark)) :
    looks now place (near (sees.map fun look => (look.1, look.2.map .mark))) names = some last ↔
      last = names ∧ ∀ look ∈ sees, now.at (shift place look.1) = look.2 :=
  looks_far now place names last (by rw [near_far, List.map_map]; rfl)

theorem see_here {now : Page Mark} {place target : Site} {mark : Mark} {sees : List (Site × Option Mark)} {act : Act Mark} :
    act ∈ (see sees target mark).here ⟨now, []⟩ place ↔ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
      now.at (shift place target) = none ∧ act = ⟨[], .written (shift place target) mark⟩ := by
  have found : ∀ found, found ∈ (see sees target mark).fits ⟨now, []⟩ place ↔
      found = (fun _ => none, []) ∧ ∀ look ∈ sees, now.at (shift place look.1) = look.2 := by
    rintro ⟨names, drops⟩
    simp only [Step.fits]
    cases looked : looks now place (see sees target mark).sees fun _ => none with
    | none =>
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, seen⟩
      have := (looks_see now place (fun _ => none) (fun _ => none) sees).mpr ⟨rfl, seen⟩
      simp only [see] at looked
      simp [this] at looked
    | some last =>
      obtain ⟨rfl, seen⟩ := (looks_see ..).mp looked
      simp only [see, finds, List.mem_singleton, Prod.mk.injEq]
      exact ⟨fun same => ⟨same, seen⟩, fun same => same.1⟩
  have there := Path.to_far now (nearTo_far (sees.map fun look => (look.1, look.2.map Sign.mark)) target) place
  simp only [Step.here, List.mem_filterMap, found, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨rfl, seen⟩, done, made, rfl⟩
    simp only [see, Doing.here, Sign.value, Option.bind_some, there] at made
    split at made
    · exact ⟨seen, by assumption, by simpa using made.symm⟩
    · simp at made
  · rintro ⟨seen, blank, rfl⟩
    exact ⟨_, ⟨rfl, seen⟩, .written (shift place target) mark, by simp [see, Doing.here, Sign.value, there, blank], by simp⟩

/-- The learner takes the step at a particular mark, which it looks for. -/
def Rooted (sees : List (Site × Option Mark)) : Prop := ∃ first, ((0, 0), some first) ∈ sees

/-- What a step offers, if it looks for the mark where it is taken. -/
theorem see_acts {now : Page Mark} {target : Site} {mark : Mark} {sees : List (Site × Option Mark)} {act : Act Mark} (rooted : Rooted sees) :
    act ∈ (see sees target mark).acts ⟨now, []⟩ ↔ ∃ place, (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
      now.at (shift place target) = none ∧ act = ⟨[], .written (shift place target) mark⟩ := by
  simp only [Step.acts, List.mem_flatMap, see_here]
  refine exists_congr fun place => ⟨And.right, fun holds => ⟨?_, holds⟩⟩
  obtain ⟨first, member⟩ := rooted
  have here := Page.mem_of_at (holds.1 _ member)
  rw [shift_zero] at here
  simp only [Step.places, see, Doing.writes, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  exact List.mem_map.mpr ⟨_, here, rfl⟩

/-- A step that writes a particular mark, and looks for the mark where it is taken. -/
def Seeing (step : Step Mark) : Prop := ∃ sees target mark, step = see sees target mark ∧ Rooted sees

/-- What is true of a page all along, when it started as this one. -/
structure Midway (page now : Page Mark) (finished : Site → Option Mark) : Prop where
  right : now.Becomes finished
  kept : ∀ site mark, page.at site = some mark → now.at site = some mark

/-- Wherever the situation holds, from this page on, the step's mark belongs where it goes, and the places that have to be
blank stay blank. -/
def Right (page : Page Mark) (finished : Site → Option Mark) (sees : List (Site × Option Mark)) (target : Site) (mark : Mark) : Prop :=
  ∀ now, Midway page now finished → ∀ place, (∀ look ∈ sees, now.at (shift place look.1) = look.2) →
    now.at (shift place target) = none → finished (shift place target) = some mark ∧
      ∀ far, (far, none) ∈ sees → finished (shift place far) = none

/-- These steps only write marks that belong, and some step fits until these places are filled. -/
structure Completes (all : List (Step Mark)) (page : Page Mark) (finished : Site → Option Mark) (places : List Site) : Prop where
  seeing : ∀ step ∈ all, Seeing step
  right : ∀ sees target mark, see sees target mark ∈ all → Right page finished sees target mark
  start : page.Becomes finished
  distinct : places.Nodup
  /-- These are the places left to fill. -/
  listed : ∀ site, site ∈ places ↔ page.at site = none ∧ finished site ≠ none
  goes : ∀ now, Midway page now finished → (∃ site ∈ places, now.at site = none) →
    ∃ sees target mark place, see sees target mark ∈ all ∧ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
      now.at (shift place target) = none

namespace Completes

variable {all : List (Step Mark)} {page : Page Mark} {finished : Site → Option Mark} {places : List Site}
  (completes : Completes all page finished places)
include completes

theorem begin : Midway page page finished := ⟨completes.start, fun _ _ => id⟩

/-- Each option writes a mark that belongs, and takes nothing away from the others. -/
theorem option {now : Page Mark} (midway : Midway page now finished) {act : Act Mark}
    (can : act ∈ options all ⟨now, []⟩) : ruledOut all ⟨now, []⟩ act = 0 ∧ ∃ site mark, act = ⟨[], .written site mark⟩ ∧
      site ∈ places ∧ now.at site = none ∧ finished site = some mark ∧ Midway page ((site, mark) :: now) finished := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨sees, target, mark, rfl, rooted⟩ := completes.seeing step member
  obtain ⟨place, seen, empty, rfl⟩ := (see_acts rooted).mp offers
  obtain ⟨belongs, _⟩ := completes.right _ _ _ member now midway place seen empty
  refine ⟨?_, _, mark, rfl, (completes.listed _).mpr ⟨?_, by simp [belongs]⟩, empty, belongs, ?_, ?_⟩
  · rw [ruledOut, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro another open_
    simp only [decide_eq_true_eq, not_and, Decidable.not_not]
    intro different
    obtain ⟨step, member', offers⟩ := mem_options.mp open_
    obtain ⟨sees', target', mark', rfl, rooted'⟩ := completes.seeing step member'
    obtain ⟨place', seen', empty', rfl⟩ := (see_acts rooted').mp offers
    obtain ⟨belongs', blank'⟩ := completes.right _ _ _ member' now midway place' seen' empty'
    have apart : shift place target ≠ shift place' target' := by
      intro same; rw [same, belongs'] at belongs; simp_all
    refine mem_options.mpr ⟨_, member', (see_acts rooted').mpr ⟨place', fun look inside => ?_, ?_, rfl⟩⟩
    · change Page.at ((_, mark) :: now) _ = _
      rw [Page.at_cons, ite_eq_right]
      · exact seen' look inside
      · intro same
        obtain ⟨far'', sign⟩ := look
        have now_ := seen' _ inside
        rw [← same, empty] at now_
        cases now_
        have := blank' _ inside
        simp [← same, belongs] at this
    · change Page.at ((_, mark) :: now) _ = _
      rw [Page.at_cons, ite_eq_right apart]; exact empty'
  · cases here : page.at (shift place target) with
    | none => rfl
    | some seen => simp [midway.kept _ _ here] at empty
  · intro site seen there
    rw [Page.at_cons] at there
    split at there
    · simp_all
    · exact midway.right _ _ there
  · intro site seen there
    rw [Page.at_cons, ite_eq_right]
    · exact midway.kept _ _ there
    · rintro rfl; simp [midway.kept _ _ there] at empty

theorem reaches {first last : Work Mark} (reaches : Reaches all first last)
    (going : ∃ now, Midway page now finished ∧ first = ⟨now, []⟩) : ∃ now, Midway page now finished ∧ last = ⟨now, []⟩ := by
  induction reaches with
  | refl => exact going
  | step can _ ih =>
    obtain ⟨now, midway, rfl⟩ := going
    obtain ⟨_, site, mark, rfl, _, _, _, next⟩ := completes.option midway can
    exact ih ⟨_, next, rfl⟩

/-- What the places that are still blank add up to. -/
def left (places : List Site) (price : Site → Nat) (now : Page Mark) : Nat :=
  ((places.filter fun site => now.at site = none).map price).sum

omit completes in
theorem left_after {places : List Site} (distinct : places.Nodup) (price : Site → Nat) {now : Page Mark} {site : Site} {mark : Mark}
    (member : site ∈ places) (blank : now.at site = none) : left places price ((site, mark) :: now) + price site = left places price now := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  have apart := List.nodup_append.mp distinct
  have rest := List.nodup_cons.mp apart.2.1
  have same : ∀ list : List Site, site ∉ list →
      (list.filter fun other => Page.at ((site, mark) :: now) other = none) = list.filter fun other => now.at other = none :=
    fun list absent => List.filter_congr fun other inside => by
      rw [Page.at_cons, ite_eq_right (by rintro rfl; exact absent inside)]
  have here : Page.at ((site, mark) :: now) site = some mark := by simp [Page.at_cons]
  simp only [left, List.filter_append, List.filter_cons, here, blank,
    same before (fun inside => apart.2.2 site inside site (by simp) rfl), same after rest.1]
  simp; omega

theorem over_iff {now : Page Mark} (midway : Midway page now finished) :
    options all ⟨now, []⟩ = [] ↔ ∀ site ∈ places, now.at site ≠ none := by
  constructor
  · intro none_ site member empty
    obtain ⟨sees, target, mark, place, belongs, seen, blank⟩ := completes.goes now midway ⟨site, member, empty⟩
    obtain ⟨_, target', mark', same, rooted⟩ := completes.seeing _ belongs
    obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    have := mem_options.mpr ⟨_, belongs, (see_acts rooted).mpr ⟨place, seen, blank, rfl⟩⟩
    simp [none_] at this
  · intro full
    refine List.eq_nil_iff_forall_not_mem.mpr fun act can => ?_
    obtain ⟨_, site, mark, _, member, empty, _⟩ := completes.option midway can
    exact full site member empty

/-- Every way of working ends with the finished page. -/
theorem ends {last : Work Mark} (reaches : Reaches all ⟨page, []⟩ last) (over : options all last = []) :
    last.page.at = finished := by
  obtain ⟨now, midway, rfl⟩ := completes.reaches reaches ⟨_, completes.begin, rfl⟩
  have full := (completes.over_iff midway).mp over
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
      exact absurd here (full site ((completes.listed site).mpr ⟨empty, by simp [there]⟩))

theorem over : ∀ (count : Nat) (now : Page Mark), Midway page now finished → left places (fun _ => 1) now ≤ count →
    OverWithin all count ⟨now, []⟩
  | 0, now, midway, few => by
    refine (completes.over_iff midway).mpr fun site member empty => ?_
    have := left_after (mark := (finished site).getD (by
      cases there : finished site with
      | none => exact absurd there ((completes.listed site).mp member).2
      | some mark => exact mark)) completes.distinct (fun _ => 1) member empty
    omega
  | count + 1, now, midway, few => by
    intro act can
    obtain ⟨_, site, mark, rfl, member, empty, _, next⟩ := completes.option midway can
    have := left_after (mark := mark) completes.distinct (fun _ => 1) member empty
    have fewer : left places (fun _ => 1) ((site, mark) :: now) ≤ count := by omega
    exact over count _ next fewer

omit completes in
theorem ones {Item : Type} : ∀ items : List Item, (items.map fun _ => 1).sum = items.length
  | [] => rfl
  | _ :: items => by simp only [List.map_cons, List.sum_cons, ones items, List.length_cons]; omega

omit completes in
theorem sum_same {Item : Type} (value : Item → Rat) (same : Rat) : ∀ items : List Item, (∀ item ∈ items, value item = same) →
    (items.map value).sum = items.length * same
  | [], _ => by simp
  | item :: items, all => by
    rw [List.map_cons, List.sum_cons, all item (by simp), sum_same value same items fun item member => all item (by simp [member])]
    rw [List.length_cons]; push_cast; grind

/-- What recognizing each step costs, by the place that it writes at. -/
def Priced (all : List (Step Mark)) (automatic : Step Mark → Bool) (page : Page Mark) (finished : Site → Option Mark) (price : Site → Nat) : Prop :=
  ∀ now, Midway page now finished → ∀ site mark, ⟨[], .written site mark⟩ ∈ options all ⟨now, []⟩ →
    recognizing all automatic ⟨now, []⟩ ⟨[], .written site mark⟩ = price site

theorem average_eq {automatic : Step Mark → Bool} {price : Site → Nat} (priced : Priced all automatic page finished price) :
    ∀ (count : Nat) (now : Page Mark), Midway page now finished → left places (fun _ => 1) now ≤ count →
      average all automatic count ⟨now, []⟩ = (left places (fun site => 1 + price site) now : Nat)
  | 0, now, midway, few => by
    have full := (completes.over_iff midway).mp (completes.over 0 now midway few)
    have : (places.filter fun site => now.at site = none) = [] := List.filter_eq_nil_iff.mpr fun site member => by simpa using full site member
    simp [average, left, this]
  | count + 1, now, midway, few => by
    simp only [average]
    by_cases over : options all ⟨now, []⟩ = []
    · have full := (completes.over_iff midway).mp over
      have : (places.filter fun site => now.at site = none) = [] := List.filter_eq_nil_iff.mpr fun site member => by simpa using full site member
      simp [over, left, this, Rat.div_def]
    · rw [sum_same _ ((left places (fun site => 1 + price site) now : Nat) : Rat)]
      · have : ((options all ⟨now, []⟩).length : Rat) ≠ 0 := by
          have := List.length_pos_iff.mpr over
          exact_mod_cast (Nat.ne_of_gt this)
        rw [Rat.div_def, Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ this, Rat.one_mul]
      · intro act can
        obtain ⟨none_, site, mark, rfl, member, empty, _, next⟩ := completes.option midway can
        have one := left_after (mark := mark) completes.distinct (fun _ => 1) member empty
        have fewer : left places (fun _ => 1) ((site, mark) :: now) ≤ count := by omega
        have many := left_after (mark := mark) completes.distinct (fun site => 1 + price site) member empty
        have rest : average all automatic count (Work.after ⟨now, []⟩ ⟨[], .written site mark⟩) = _ :=
          average_eq priced count _ next fewer
        rw [rest, attention, none_, priced now midway site mark can, ← many]
        simp only [List.length_nil, Nat.add_zero]
        push_cast; grind

theorem left_all (price : Site → Nat) : left places price page = (places.map price).sum := by
  rw [left, List.filter_eq_self.mpr fun site member => by simp [((completes.listed site).mp member).1]]

theorem over_within : OverWithin all places.length ⟨page, []⟩ :=
  completes.over _ _ completes.begin (by rw [completes.left_all, ones]; exact Nat.le_refl _)

theorem average_all {automatic : Step Mark → Bool} {price : Site → Nat} (priced : Priced all automatic page finished price) :
    average all automatic places.length ⟨page, []⟩ = ((places.map fun site => 1 + price site).sum : Nat) := by
  rw [completes.average_eq priced _ _ completes.begin (by rw [completes.left_all, ones]; exact Nat.le_refl _), completes.left_all]

/-- The attention that the work takes is one for each place to fill, and the cues of the steps that aren't automatic. -/
theorem takes {automatic : Step Mark → Bool} {price : Site → Nat} (priced : Priced all automatic page finished price) (most : Rat) :
    Takes all automatic ⟨page, []⟩ most ↔ (((places.map fun site => 1 + price site).sum : Nat) : Rat) ≤ most := by
  rw [takes_iff completes.over_within, completes.average_all priced]

end Completes

end Ink
