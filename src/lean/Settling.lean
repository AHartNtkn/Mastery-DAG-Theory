import Learner
import Carrying

/-! Work that always leads to the same finished page.

Paper only gains marks. Suppose that a finished page is known. If no rule ever writes anything else, and as long as something is missing some rule
can go on, then the work ends with that page, whatever the learner chooses.

Some rules look for a blank, or for the last mark in a line. They can be used too early, before a mark that belongs there is written. So a proof can say
what each mark needs: marks that are always there before it. This is something to prove about the rules, and nothing that the learner has to know.

A larger DAG adds rules. That something can go on stays proved, because the rules that were enough are still there. Only the new rules have to
be checked, one by one, and those that look for a mark that this work never has fit at once.

This covers rules that write, and no limits or marks held in mind. It is also only for problems that lead to one finished page. If a learner can choose
between two methods that leave different work behind, something else is needed. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

/-- What is on a page on the way from the question to the finished page. Whatever a mark needs was there before it. -/
structure Partway (shown final : Site → Option Mark) (needs : Site → Site → Prop) (now : Site → Option Mark) : Prop where
  right : ∀ site mark, now site = some mark → final site = some mark
  kept : ∀ site mark, shown site = some mark → now site = some mark
  after : ∀ site, now site ≠ none → shown site = none → ∀ other, needs site other → now other ≠ none

/-- On the way to the finished page, the rule only writes marks that belong there, and none before what it needs. -/
def Step.Fits (step : Step Mark) (page : Page Mark) (final : Site → Option Mark) (needs : Site → Site → Prop) : Prop :=
  ∀ now : Page Mark, Partway page.at final needs now.at → ∀ act ∈ step.acts ⟨now, []⟩, ∃ site mark, act = ⟨[], .written site mark⟩ ∧ now.at site = none ∧
    final site = some mark ∧ ∀ other, needs site other → now.at other ≠ none

/-- One order in which the squares can be filled in. Each of them can be filled once these are there and the ones before it in the list. The learner
is free to take another order. -/
def InOrder (can : (Site → Prop) → Site → Prop) : (Site → Prop) → List Site → Prop
  | _, [] => True
  | there, site :: rest => can there site ∧ InOrder can (fun other => there other ∨ other = site) rest

/-- Some rule can go on as long as this square is blank. -/
def CanGo (all : List (Step Mark)) (page : Page Mark) (final : Site → Option Mark) (needs : Site → Site → Prop) (there : Site → Prop) (site : Site) : Prop :=
  ∀ now : Page Mark, Partway page.at final needs now.at → (∀ other, there other → now.at other ≠ none) → now.at site = none → ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ []

/-- These rules lead from the question to the finished page. -/
structure Settles (all : List (Step Mark)) (page : Page Mark) (final : Site → Option Mark) (needs : Site → Site → Prop) : Prop where
  start : page.Becomes final
  fits : ∀ step ∈ all, step.Fits page final needs
  goes : ∃ sites, (∀ site, final site ≠ none → page.at site ≠ none ∨ site ∈ sites) ∧ InOrder (CanGo all page final needs) (page.at · ≠ none) sites

section InOrder

variable {can : (Site → Prop) → Site → Prop}

theorem InOrder.more {can' : (Site → Prop) → Site → Prop} : ∀ {sites : List Site} {there there' : Site → Prop}, InOrder can there sites →
    (∀ some_ some_' site, (∀ other, some_ other → some_' other) → can some_ site → can' some_' site) → (∀ other, there other → there' other) → InOrder can' there' sites
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, order, each, more => ⟨each _ _ _ more order.1, order.2.more each fun other here => here.imp (more other) id⟩

/-- One piece of work after another. -/
theorem InOrder.append : ∀ {first : List Site} {there : Site → Prop} {second : List Site}, InOrder can there first →
    InOrder can (fun other => there other ∨ other ∈ first) second → InOrder can there (first ++ second)
  | [], there, _, _, rest => by simpa using rest
  | site :: first, there, second, order, rest => ⟨order.1, order.2.append (by
      have : (fun other => (there other ∨ other = site) ∨ other ∈ first) = fun other => there other ∨ other ∈ site :: first := by funext; simp [or_assoc]
      rwa [this])⟩

/-- It is enough to number the squares, so that each can be filled once those with smaller numbers are there. -/
theorem InOrder.of_rank (rank : Site → Nat) {there : Site → Prop} (sites : List Site) (more : ∀ {some_ some_' site}, (∀ other, some_ other → some_' other) → can some_ site → can some_' site)
    (each : ∀ site ∈ sites, can (fun other => there other ∨ other ∈ sites ∧ rank other < rank site) site) :
    ∃ order, (∀ site, site ∈ order ↔ site ∈ sites) ∧ InOrder can there order := by
  let order := sites.mergeSort fun one other => rank one ≤ rank other
  have same : ∀ site, site ∈ order ↔ site ∈ sites := fun site => List.mem_mergeSort
  have sorted : order.Pairwise fun one other => rank one ≤ rank other := by
    have := List.pairwise_mergeSort (le := fun one other => decide (rank one ≤ rank other)) (by intro _ _ _; simp; omega) (by intro _ _; simp; omega) sites
    simpa using this
  refine ⟨order, same, ?_⟩
  have : ∀ (rest : List Site) (before : Site → Prop), rest.Pairwise (fun one other => rank one ≤ rank other) → (∀ site ∈ rest, site ∈ sites) →
      (∀ site ∈ sites, before site ∨ site ∈ rest) → InOrder can (fun other => there other ∨ before other) rest := by
    intro rest
    induction rest with
    | nil => exact fun _ _ _ _ => trivial
    | cons site rest ih =>
      intro before sorted inside every
      obtain ⟨least, sorted⟩ := List.pairwise_cons.mp sorted
      refine ⟨more ?_ (each site (inside _ List.mem_cons_self)), ?_⟩
      · rintro other (here | ⟨member, less⟩)
        · exact .inl here
        · refine .inr ((every other member).resolve_right fun later => ?_)
          rcases List.mem_cons.mp later with rfl | later
          · omega
          · have := least _ later; omega
      · have := ih (fun other => before other ∨ other = site) sorted (fun other member => inside _ (List.mem_cons_of_mem _ member)) fun other member => by
          rcases every other member with here | here
          · exact .inl (.inl here)
          · exact (List.mem_cons.mp here).imp .inr id
        simpa only [or_assoc] using this
  have := this order (fun _ => False) sorted (fun site => (same site).mp) fun site member => .inr ((same site).mpr member)
  simpa using this

/-- From some squares to others: those that are new can be filled in one after another. -/
def Leads (can : (Site → Prop) → Site → Prop) (there there' : Site → Prop) : Prop :=
  ∃ sites, InOrder can there sites ∧ ∀ site, there' site → there site ∨ site ∈ sites

namespace Leads

variable {there there' : Site → Prop}

/-- One piece of work after another. -/
theorem trans {last : Site → Prop} (more : ∀ some_ some_' site, (∀ other, some_ other → some_' other) → can some_ site → can some_' site)
    (first : Leads can there there') (second : Leads can there' last) : Leads can there last := by
  obtain ⟨one, order, covers⟩ := first
  obtain ⟨two, order', covers'⟩ := second
  refine ⟨one ++ two, order.append (order'.more more covers), fun site here => ?_⟩
  rcases covers' site here with here | member
  · exact (covers site here).imp id (List.mem_append_left _)
  · exact .inr (List.mem_append_right _ member)

/-- Each new square can be filled once those with smaller numbers are there. -/
theorem of_rank (rank : Site → Nat) (every : List Site) (more : ∀ some_ some_' site, (∀ other, some_ other → some_' other) → can some_ site → can some_' site)
    (each : ∀ site, there' site → there site ∨ site ∈ every ∧ can (fun other => there other ∨ there' other ∧ rank other < rank site) site) : Leads can there there' := by
  classical
  obtain ⟨order, same, goes⟩ := InOrder.of_rank (can := can) (there := there) rank (every.filter fun site => there' site ∧ ¬ there site) (fun {_ _ _} => more _ _ _) fun site member => by
    simp only [List.mem_filter, decide_eq_true_eq] at member
    refine more _ _ _ (fun other here => ?_) ((each site member.2.1).resolve_left member.2.2).2
    by_cases before : there other
    · exact .inl before
    · have here := here.resolve_left before
      exact .inr ⟨by simpa only [List.mem_filter, decide_eq_true_eq] using ⟨((each other here.1).resolve_left before).1, here.1, before⟩, here.2⟩
  refine ⟨order, goes, fun site here => ?_⟩
  by_cases before : there site
  · exact .inl before
  · exact .inr ((same site).mpr (by simpa only [List.mem_filter, decide_eq_true_eq] using ⟨((each site here).resolve_left before).1, here, before⟩))

/-- Each new square can be filled right away. -/
theorem at_once (every : List Site) (more : ∀ some_ some_' site, (∀ other, some_ other → some_' other) → can some_ site → can some_' site)
    (each : ∀ site, there' site → there site ∨ site ∈ every ∧ can there site) : Leads can there there' :=
  of_rank (fun _ => 0) every more fun site here => (each site here).imp id fun new => ⟨new.1, more _ _ _ (fun _ => .inl) new.2⟩

end Leads

end InOrder

theorem CanGo.more {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop} (some_ some_' : Site → Prop) (site : Site)
    (more : ∀ other, some_ other → some_' other) (can : CanGo all page final needs some_ site) : CanGo all page final needs some_' site :=
  fun now partway there blank => can now partway (fun other here => there other (more other here)) blank

namespace Settles

variable {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop}

theorem begin (settles : Settles all page final needs) : Partway page.at final needs page.at :=
  ⟨settles.start, fun _ _ => id, fun _ there blank => absurd blank there⟩

theorem option (settles : Settles all page final needs) {now : Page Mark} (partway : Partway page.at final needs now.at) {act : Act Mark} (can : act ∈ options all ⟨now, []⟩) :
    ∃ site mark, act = ⟨[], .written site mark⟩ ∧ now.at site = none ∧ final site = some mark ∧ Partway page.at final needs (Page.at ((site, mark) :: now)) := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨site, mark, rfl, blank, belongs, ready⟩ := settles.fits step member now partway act offers
  refine ⟨site, mark, rfl, blank, belongs, ⟨fun other seen here => ?_, fun other seen here => ?_, fun other there shown third need => ?_⟩⟩
  · rw [Page.at_cons] at here; split at here
    · rename_i same; cases here; exact same ▸ belongs
    · exact partway.right _ _ here
  · rw [Page.at_cons, ite_eq_right (by rintro rfl; rw [partway.kept _ _ here] at blank; cases blank)]
    exact partway.kept _ _ here
  · have : now.at third ≠ none := by
      rw [Page.at_cons] at there; split at there
      · rename_i same; exact ready _ (same ▸ need)
      · exact partway.after _ there shown _ need
    rw [Page.at_cons]; split
    · simp
    · exact this

theorem over (settles : Settles all page final needs) {now : Page Mark} (partway : Partway page.at final needs now.at) (none_ : options all ⟨now, []⟩ = []) : now.at = final := by
  obtain ⟨sites, every, order⟩ := settles.goes
  have stuck : ∀ step ∈ all, step.acts ⟨now, []⟩ = [] := fun step member => List.eq_nil_iff_forall_not_mem.mpr fun act there => by
    have := mem_options.mpr ⟨step, member, there⟩
    rw [none_] at this; cases this
  have full : ∀ (sites : List Site) (there : Site → Prop), InOrder (CanGo all page final needs) there sites → (∀ other, there other → now.at other ≠ none) → ∀ site ∈ sites, now.at site ≠ none := by
    intro sites
    induction sites with
    | nil => exact fun _ _ _ _ member => by cases member
    | cons first rest ih =>
      intro there order here
      have first_ : now.at first ≠ none := fun blank => let ⟨step, member, some_⟩ := order.1 now partway here blank; some_ (stuck step member)
      intro site member
      rcases List.mem_cons.mp member with rfl | member
      · exact first_
      · exact ih _ order.2 (fun other => Or.rec (here other) (by rintro rfl; exact first_)) site member
  have shown : ∀ site, page.at site ≠ none → now.at site ≠ none := fun site here => by
    obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp here
    rw [partway.kept _ _ here]; simp
  funext site
  cases here : now.at site with
  | some mark => exact (partway.right _ _ here).symm
  | none =>
    refine Classical.byContradiction fun some_ => ?_
    exact (every site (Ne.symm some_)).elim (fun there => shown _ there here) fun member => full sites _ order shown site member here

/-- How many of these sites are still blank. -/
def blank (sites : List Site) (now : Page Mark) : Nat := (sites.filter fun site => now.at site = none).length

theorem blank_less {sites : List Site} {now : Page Mark} {site : Site} {mark : Mark} (member : site ∈ sites) (empty : now.at site = none) :
    blank sites ((site, mark) :: now) < blank sites now := by
  have fewer : ((sites.filter fun other => now.at other = none).filter fun other => other ≠ site).length < blank sites now := by
    refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun same => ?_
    have := List.length_filter_eq_length_iff.mp same site (List.mem_filter.mpr ⟨member, by simp [empty]⟩)
    simp at this
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) fewer
  rw [blank, List.filter_filter]
  refine congrArg _ (List.filter_congr fun other _ => ?_)
  rw [Page.at_cons]; by_cases same : site = other
  · subst same; simp
  · simp [same, Ne.symm same]

theorem within (settles : Settles all page final needs) {sites : List Site} (every : ∀ site, final site ≠ none → page.at site ≠ none ∨ site ∈ sites) :
    ∀ (count : Nat) {now : Page Mark}, Partway page.at final needs now.at → blank sites now ≤ count →
      OverWithin all count ⟨now, []⟩ ∧ ∀ last, Reaches all ⟨now, []⟩ last → options all last = [] → last.page.at = final := by
  have less : ∀ {now : Page Mark} {site mark}, Partway page.at final needs now.at → now.at site = none → final site = some mark → blank sites ((site, mark) :: now) < blank sites now := by
    intro now site mark partway empty belongs
    refine blank_less ((every site (by simp [belongs])).resolve_left fun there => ?_) empty
    obtain ⟨mark, there⟩ := Option.ne_none_iff_exists'.mp there
    rw [partway.kept _ _ there] at empty; cases empty
  intro count
  induction count with
  | zero =>
    intro now partway few
    have none_ : options all ⟨now, []⟩ = [] := List.eq_nil_iff_forall_not_mem.mpr fun act can => by
      obtain ⟨site, mark, rfl, empty, belongs, _⟩ := settles.option partway can
      have := less partway empty belongs
      omega
    refine ⟨none_, fun last reaches over => ?_⟩
    cases reaches with
    | refl => exact settles.over partway over
    | step can => rw [none_] at can; cases can
  | succ count ih =>
    intro now partway few
    have next : ∀ act ∈ options all ⟨now, []⟩, OverWithin all count (Work.after ⟨now, []⟩ act) ∧
        ∀ last, Reaches all (Work.after ⟨now, []⟩ act) last → options all last = [] → last.page.at = final := by
      intro act can
      obtain ⟨site, mark, rfl, empty, belongs, after⟩ := settles.option partway can
      exact ih after (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (less partway empty belongs) few))
    refine ⟨fun act can => (next act can).1, fun last reaches over => ?_⟩
    cases reaches with
    | refl => exact settles.over partway over
    | step can rest => exact (next _ can).2 _ rest over

/-- Whatever the learner chooses, the work comes to an end with the finished page. -/
theorem ends (settles : Settles all page final needs) {right : Page Mark → Bool} (good : ∀ last : Page Mark, last.at = final → right last) :
    ∃ count, EndsRight (steps all) right count ⟨page, []⟩ := by
  obtain ⟨sites, every, _⟩ := settles.goes
  have := settles.within every (blank sites page) settles.begin (Nat.le_refl _)
  exact ⟨_, ends_of_over this.1 fun last reaches over => good _ (this.2 last reaches over)⟩

/-- Nothing changes when more is known, as long as the new rules fit. -/
theorem more {extra : List (Step Mark)} (settles : Settles all page final needs) (fits : ∀ step ∈ extra, step.Fits page final needs) : Settles (all ++ extra) page final needs where
  start := settles.start
  fits step member := (List.mem_append.mp member).elim (settles.fits step) (fits step)
  goes := by
    obtain ⟨sites, every, order⟩ := settles.goes
    refine ⟨sites, every, order.more (fun _ _ site more can now partway there blank => ?_) fun _ => id⟩
    obtain ⟨step, member, some_⟩ := can now partway (fun other here => there other (more other here)) blank
    exact ⟨step, List.mem_append_left _ member, some_⟩

end Settles

/-- A rule can only be used if the particular marks that it looks for are on the page. -/
theorem looks_there {page : Page Mark} {place : Site} : ∀ {sees : List (Path × Option (Sign Mark))} {names after : Names Mark}, looks page place sees names = some after →
    ∀ way mark, (way, some (.mark mark)) ∈ sees → way.mark page place = some mark
  | [], _, _, _, _, _, member => by cases member
  | (one, sign) :: rest, names, after, found, way, mark, member => by
    unfold looks at found; split at found
    · exact looks_there found way mark ((List.mem_cons.mp member).resolve_left (by rintro ⟨⟩))
    · rename_i sign seen here
      obtain ⟨between, reads, found⟩ := Option.bind_eq_some_iff.mp found
      rcases List.mem_cons.mp member with same | member
      · cases same; simp only [Sign.read] at reads; split at reads
        · rename_i same; exact same ▸ here
        · cases reads
      · exact looks_there found way mark member
    · cases found

/-- A rule that looks for a mark that this work never has can't be used, so it fits. -/
theorem Looks.fits {step : Step Mark} {strange : Mark → Prop} (looks_ : Looks strange step) {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop}
    (missing : ∀ site mark, final site = some mark → ¬ strange mark) : step.Fits page final needs := by
  intro now partway act can
  obtain ⟨place, _, can⟩ := List.mem_flatMap.mp can
  obtain ⟨found, fits, _⟩ := List.mem_filterMap.mp can
  unfold Step.fits at fits; split at fits
  · cases fits
  · rename_i names seen
    obtain ⟨⟨far, _⟩, member, mark, rfl, is_⟩ := looks_
    obtain ⟨site, there⟩ := Path.mark_at (looks_there seen far mark member)
    exact absurd is_ (missing _ _ (partway.right _ _ there))

/-! Rules that look at squares at a fixed distance. -/

/-- Wherever this rule can be used on the way to the finished page, it writes a mark that belongs, and what that mark needs is there. -/
def Belongs (shown final : Site → Option Mark) (needs : Site → Site → Prop) (sees : List (Site × Option Mark)) (target : Site) (mark : Mark) : Prop :=
  ∀ now, Partway shown final needs now → ∀ place, (∀ look ∈ sees, now (shift place look.1) = look.2) → now (shift place target) = none →
    final (shift place target) = some mark ∧ ∀ other, needs (shift place target) other → now other ≠ none

theorem Belongs.fits {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop} {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}
    (belongs : Belongs page.at final needs sees target mark) (rooted : Rooted sees) : (see sees target mark).Fits page final needs := by
  intro now partway act can
  obtain ⟨place, seen, empty, rfl⟩ := (see_acts rooted).mp can
  have := belongs now.at partway place seen empty
  exact ⟨_, _, rfl, empty, this⟩

/-- Some rule writes in this square, and it goes by marks that are there. A square that it wants blank is blank on the finished page. -/
def Cue (all : List (Step Mark)) (final : Site → Option Mark) (there : Site → Prop) (site : Site) : Prop :=
  ∃ sees target mark place, see sees target mark ∈ all ∧ Rooted sees ∧ shift place target = site ∧ ∀ look ∈ sees, final (shift place look.1) = look.2 ∧ (look.2 ≠ none → there (shift place look.1))

theorem Cue.canGo {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop} {there : Site → Prop} {site : Site}
    (cue : Cue all final there site) : CanGo all page final needs there site := by
  intro now partway here blank
  obtain ⟨sees, target, mark, place, member, rooted, rfl, looks⟩ := cue
  refine ⟨_, member, List.ne_nil_of_mem ((see_acts rooted).mpr ⟨place, fun look inside => ?_, blank, rfl⟩)⟩
  obtain ⟨is_, there_⟩ := looks look inside
  cases seen : now.at (shift place look.1) with
  | some mark => exact (partway.right _ _ seen).symm.trans is_
  | none =>
    cases wants : look.2 with
    | none => rfl
    | some mark => exact absurd seen (here _ (there_ (by simp [wants])))

omit [DecidableEq Mark] in
theorem Cue.more {all : List (Step Mark)} {final : Site → Option Mark} {there there' : Site → Prop} {site : Site}
    (more : ∀ other, there other → there' other) (cue : Cue all final there site) : Cue all final there' site := by
  obtain ⟨sees, target, mark, place, member, rooted, same, looks⟩ := cue
  exact ⟨sees, target, mark, place, member, rooted, same, fun look inside => ⟨(looks look inside).1, fun wants => more _ ((looks look inside).2 wants)⟩⟩

omit [DecidableEq Mark] in
/-- If the rules never look for a blank that is filled later, it is enough to look at the finished page. -/
theorem Belongs.of_final {shown final : Site → Option Mark} {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}
    (right : ∀ place, (∀ far mark, (far, some mark) ∈ sees → final (shift place far) = some mark) → (∀ far, (far, none) ∈ sees → shown (shift place far) = none) →
      shown (shift place target) = none → final (shift place target) = some mark) : Belongs shown final (fun _ _ => False) sees target mark := by
  intro now partway place seen empty
  have still : ∀ site, now site = none → shown site = none := fun site blank => by
    cases here : shown site with
    | none => rfl
    | some mark => rw [partway.kept _ _ here] at blank; cases blank
  exact ⟨right place (fun far mark look => partway.right _ _ (seen _ look)) (fun far look => still _ (seen _ look)) (still _ empty), fun _ => False.elim⟩

/-- The usual way to show that rules lead to a finished page: every rule only writes what belongs, and every square that isn't on the question has a rule that
goes by marks of the question and by squares with smaller numbers. -/
theorem Settles.of_rank {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop} (rank : Site → Nat)
    (start : page.Becomes final) (finite : ∃ sites : List Site, ∀ site, final site ≠ none → site ∈ sites) (seeing : ∀ step ∈ all, Seeing step)
    (belongs : ∀ sees target mark, see sees target mark ∈ all → Belongs page.at final needs sees target mark)
    (cue : ∀ site, final site ≠ none → page.at site = none → ∃ sees target mark place, see sees target mark ∈ all ∧ shift place target = site ∧
      ∀ look ∈ sees, final (shift place look.1) = look.2 ∧ (look.2 = none ∨ page.at (shift place look.1) ≠ none ∨ rank (shift place look.1) < rank site)) :
    Settles all page final needs where
  start := start
  fits step member := by obtain ⟨sees, target, mark, rfl, rooted⟩ := seeing step member; exact (belongs _ _ _ member).fits rooted
  goes := by
    obtain ⟨sites, every⟩ := finite
    let blanks := sites.filter fun site => final site ≠ none ∧ page.at site = none
    have member : ∀ {site}, site ∈ blanks ↔ final site ≠ none ∧ page.at site = none := fun {site} => by simpa [blanks] using fun some_ _ => every site some_
    obtain ⟨order, same, goes⟩ := InOrder.of_rank (can := Cue all final) (there := fun other => page.at other ≠ none) rank blanks (fun more => Cue.more more) fun site here => by
      obtain ⟨some_, blank⟩ := member.mp here
      obtain ⟨sees, target, mark, place, known, at_, looks⟩ := cue site some_ blank
      obtain ⟨_, _, _, is_, rooted⟩ := seeing _ known
      obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp is_
      refine ⟨_, _, _, place, known, rooted, at_, fun look inside => ⟨(looks look inside).1, fun wants => ?_⟩⟩
      by_cases there : page.at (shift place look.1) = none
      · exact .inr ⟨member.mpr ⟨by rwa [(looks look inside).1], there⟩, ((looks look inside).2.resolve_left wants).resolve_left (absurd there)⟩
      · exact .inl there
    refine ⟨order, fun site here => ?_, goes.more (fun _ _ _ more cue => (cue.more more).canGo) fun _ => id⟩
    by_cases there : page.at site = none
    · exact .inr ((same site).mpr (member.mpr ⟨here, there⟩))
    · exact .inl there

/-! A skill used inside a longer calculation.

A long calculation has shorter ones in it, such as the subtractions in a long division. What was proved about a short one on a page of its own holds for each of
them, under two conditions. Its rules go by marks of its own, and don't look beyond the squares that belong to it. And it only starts when its question is
complete. Otherwise a blank might only mean that a digit hasn't been written yet. -/

/-- A smaller piece of work on the page: where it is, which squares belong to it, what it starts from, how it ends, and what each of its marks needs. -/
structure Piece (Mark : Type) where
  corner : Site
  region : Site → Prop
  shown : Site → Option Mark
  final : Site → Option Mark
  needs : Site → Site → Prop

structure Piece.Within (piece : Piece Mark) (own : Mark → Prop) (shown final : Site → Option Mark) (needs : Site → Site → Prop) : Prop where
  alike : ∀ site, piece.region site → final (shift piece.corner site) = piece.final site
  whole : ∀ site, piece.final site ≠ none → piece.region site
  start : ∀ site mark, piece.shown site = some mark → piece.final site = some mark
  needed : ∀ site other, piece.needs site other → piece.final other ≠ none
  /-- Once one of its own marks is there, its question is complete. -/
  started : ∀ now, Partway shown final needs now → ∀ site mark, piece.region site → now (shift piece.corner site) = some mark → own mark →
    ∀ other, piece.shown other ≠ none → now (shift piece.corner other) ≠ none
  /-- What is needed is the same as on a page of its own. -/
  same : ∀ site, piece.region site → piece.shown site = none → (shown (shift piece.corner site) = none ∧ ∀ other, piece.needs site other → needs (shift piece.corner site) (shift piece.corner other)) ∧
    ∀ other, needs (shift piece.corner site) other → ∃ far, other = shift piece.corner far ∧ (piece.needs site far ∨ piece.shown far ≠ none)

omit [DecidableEq Mark] in
/-- What was proved about a rule on a page of its own holds inside the longer calculation, if from one of the piece's own marks it doesn't look or write beyond the squares of the piece. -/
theorem Belongs.inside {Part : Type} {piece : Part → Piece Mark} {own : Mark → Prop} {shown final : Site → Option Mark} {needs : Site → Site → Prop}
    (within : ∀ part, (piece part).Within own shown final needs)
    (only : ∀ site mark, final site = some mark → own mark → ∃ part far, site = shift (piece part).corner far ∧ (piece part).region far)
    {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}
    (closed : ∃ far first, (far, some first) ∈ sees ∧ own first ∧ ∀ part place, (piece part).region (shift place far) → (piece part).final (shift place far) = some first →
      (∀ look ∈ sees, (piece part).region (shift place look.1)) ∧ (piece part).region (shift place target))
    (belongs : ∀ part, Belongs (piece part).shown (piece part).final (piece part).needs sees target mark) : Belongs shown final needs sees target mark := by
  classical
  intro now partway place seen empty
  obtain ⟨far, first, member, own_, closed⟩ := closed
  have here := seen _ member
  obtain ⟨part, site, at_, region⟩ := only _ _ (partway.right _ _ here) own_
  have within := within part
  let corner := (piece part).corner
  let from_ : Site := (place.1 - corner.1, place.2 - corner.2)
  have back : ∀ far, shift place far = shift corner (shift from_ far) := fun far => by simp only [shift, from_, Prod.mk.injEq]; omega
  have inj : ∀ {one other}, shift corner one = shift corner other → one = other := fun same => by
    simp only [shift, Prod.mk.injEq] at same; ext <;> omega
  obtain rfl : shift from_ far = site := inj ((back far).symm.trans at_)
  obtain ⟨looks, writes⟩ := closed part from_ region (by rw [← within.alike _ region, ← back]; exact partway.right _ _ here)
  have started := within.started now partway _ _ region (by rw [← back]; exact here) own_
  let view : Site → Option Mark := fun site => if (piece part).region site then now (shift corner site) else none
  have view_ : ∀ {site}, (piece part).region site → view site = now (shift corner site) := fun region => ite_eq_left region
  have whole : ∀ {site}, (piece part).shown site ≠ none → (piece part).region site := fun {site} there => by
    obtain ⟨mark, there⟩ := Option.ne_none_iff_exists'.mp there
    exact within.whole _ (by simp [within.start _ _ there])
  have partway' : Partway (piece part).shown (piece part).final (piece part).needs view := by
    refine ⟨fun site mark there => ?_, fun site mark there => ?_, fun site there blank other need => ?_⟩
    · by_cases region : (piece part).region site
      · rw [view_ region] at there; rw [← within.alike _ region]; exact partway.right _ _ there
      · simp [view, region] at there
    · have region := whole (site := site) (by simp [there])
      rw [view_ region]
      obtain ⟨mark', here⟩ := Option.ne_none_iff_exists'.mp (started site (by simp [there]))
      rw [here, ← partway.right _ _ here, within.alike _ region, within.start _ _ there]
    · by_cases region : (piece part).region site
      · rw [view_ region] at there
        obtain ⟨⟨blank_, need_⟩, _⟩ := within.same site region blank
        have := partway.after _ there blank_ _ (need_ other need)
        rwa [view_ (within.whole _ (within.needed _ _ need))]
      · simp [view, region] at there
  obtain ⟨right, ready⟩ := belongs part view partway' from_ (fun look inside => by rw [view_ (looks look inside), ← back]; exact seen look inside) (by rw [view_ writes, ← back]; exact empty)
  rw [back]
  refine ⟨(within.alike _ writes).trans right, fun other need => ?_⟩
  have blank : (piece part).shown (shift from_ target) = none := by
    cases there : (piece part).shown (shift from_ target) with
    | none => rfl
    | some mark =>
      have := partway'.kept _ _ there
      rw [view_ writes, ← back, empty] at this; cases this
  obtain ⟨far', rfl, need | there⟩ := (within.same _ writes blank).2 other need
  · have := ready _ need
    rwa [view_ (within.whole _ (within.needed _ _ need))] at this
  · exact started _ there

omit [DecidableEq Mark] in
/-- And the order in which it can be done on a page of its own is also an order for that part of the calculation. -/
theorem InOrder.inside {all : List (Step Mark)} {small final : Site → Option Mark} {corner : Site} (alike : ∀ site, small site ≠ none → final (shift corner site) = small site)
    (blanks : ∀ sees target mark, see sees target mark ∈ all → ∀ place far, (far, none) ∈ sees → (∀ look ∈ sees, small (shift place look.1) = look.2) → final (shift corner (shift place far)) = none) :
    ∀ {sites : List Site} {there there' : Site → Prop}, InOrder (Cue all small) there sites → (∀ site, there site → there' (shift corner site)) →
      InOrder (Cue all final) there' (sites.map (shift corner))
  | [], _, _, _, _ => trivial
  | site :: _, _, _, order, more => by
    refine ⟨?_, order.2.inside alike blanks fun other here => here.imp (more other) (congrArg _)⟩
    obtain ⟨sees, target, mark, place, member, rooted, rfl, looks⟩ := order.1
    refine ⟨sees, target, mark, shift corner place, member, rooted, shift_shift _ _ _, fun look inside => ?_⟩
    obtain ⟨is_, here⟩ := looks look inside
    rw [shift_shift]
    refine ⟨?_, fun wants => more _ (here wants)⟩
    cases wants : look.2 with
    | none => exact blanks _ _ _ member place look.1 (by rw [← wants]; exact inside) fun look inside => (looks look inside).1
    | some mark => rw [alike _ (by simp [is_, wants]), is_, wants]

end Ink
