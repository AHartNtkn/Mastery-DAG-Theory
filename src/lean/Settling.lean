import Learner
import Carrying

/-! Work that always leads to the same finished page.

Paper only gains marks. Suppose that a finished page is known, and what has to be there before each of its marks. If no rule ever writes anything
else, or anything too early, then whatever the learner chooses, the work ends with that page. This needs two things of the rules. Each rule that
the learner knows must fit, which means that it only ever writes marks that belong. And whatever is still missing, some rule can go on.

A larger DAG adds rules. That something can go on stays proved, because the rules that were enough are still there. Only the new rules have to
be checked, one by one, and those that look for a mark that this work never has fit at once. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

/-- A page on the way from the question to the finished page. No mark is there before the marks that it needs. -/
structure Partway (page : Page Mark) (final : Site → Option Mark) (needs : Site → Site → Prop) (now : Page Mark) : Prop extends Midway page now final where
  after : ∀ site, now.at site ≠ none → page.at site = none → ∀ other, needs site other → now.at other ≠ none

/-- On the way to the finished page, the rule only writes marks that belong there, and none too early. -/
def Step.Fits (step : Step Mark) (page : Page Mark) (final : Site → Option Mark) (needs : Site → Site → Prop) : Prop :=
  ∀ now, Partway page final needs now → ∀ act ∈ step.acts ⟨now, []⟩, ∃ site mark, act = ⟨[], .written site mark⟩ ∧ now.at site = none ∧ final site = some mark ∧
    ∀ other, needs site other → now.at other ≠ none

/-- These rules lead from the question to the finished page. -/
structure Settles (all : List (Step Mark)) (page : Page Mark) (final : Site → Option Mark) (needs : Site → Site → Prop) : Prop where
  fits : ∀ step ∈ all, step.Fits page final needs
  start : page.Becomes final
  finite : ∃ sites : List Site, ∀ site, final site ≠ none → site ∈ sites
  /-- Nothing needs itself, not even by a detour, and what is needed is on the finished page. -/
  order : ∃ rank : Site → Nat, ∀ site other, final site ≠ none → needs site other → rank other < rank site ∧ final other ≠ none
  /-- Once everything is there that a mark needs, some rule can write it. -/
  goes : ∀ now, Partway page final needs now → ∀ site, final site ≠ none → now.at site = none → (∀ other, needs site other → now.at other ≠ none) →
    ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ []

namespace Settles

variable {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop}

theorem begin (settles : Settles all page final needs) : Partway page final needs page :=
  ⟨⟨settles.start, fun _ _ => id⟩, fun _ there blank => absurd blank there⟩

theorem option (settles : Settles all page final needs) {now : Page Mark} (partway : Partway page final needs now) {act : Act Mark} (can : act ∈ options all ⟨now, []⟩) :
    ∃ site mark, act = ⟨[], .written site mark⟩ ∧ now.at site = none ∧ final site = some mark ∧ Partway page final needs ((site, mark) :: now) := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨site, mark, rfl, blank, belongs, ready⟩ := settles.fits step member now partway act offers
  refine ⟨site, mark, rfl, blank, belongs, ⟨fun other seen here => ?_, fun other seen here => ?_⟩, fun other there given third need => ?_⟩
  · rw [Page.at_cons] at here; split at here
    · rename_i same; cases here; exact same ▸ belongs
    · exact partway.right _ _ here
  · rw [Page.at_cons, ite_eq_right (by rintro rfl; rw [partway.kept _ _ here] at blank; cases blank)]
    exact partway.kept _ _ here
  · have : now.at third ≠ none := by
      rw [Page.at_cons] at there; split at there
      · rename_i same; exact ready _ (same ▸ need)
      · exact partway.after _ there given _ need
    rw [Page.at_cons]; split
    · simp
    · exact this

theorem over (settles : Settles all page final needs) {now : Page Mark} (partway : Partway page final needs now) (none_ : options all ⟨now, []⟩ = []) : now.at = final := by
  obtain ⟨rank, order⟩ := settles.order
  have full : ∀ least site, rank site = least → final site ≠ none → now.at site ≠ none := by
    intro least
    induction least using Nat.strongRecOn with
    | ind least ih =>
      intro site same belongs empty
      obtain ⟨step, member, some_⟩ := settles.goes now partway site belongs empty fun other need =>
        have ⟨less, there⟩ := order site other belongs need
        ih _ (same ▸ less) other rfl there
      obtain ⟨act, there⟩ := List.exists_mem_of_ne_nil _ some_
      have := mem_options.mpr ⟨step, member, there⟩
      rw [none_] at this; cases this
  funext site
  cases here : now.at site with
  | some mark => exact (partway.right _ _ here).symm
  | none => exact (Classical.byContradiction fun some_ => full _ site rfl (Ne.symm some_) here)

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

theorem within (settles : Settles all page final needs) {sites : List Site} (every : ∀ site, final site ≠ none → site ∈ sites) : ∀ (count : Nat) {now : Page Mark}, Partway page final needs now →
    blank sites now ≤ count → OverWithin all count ⟨now, []⟩ ∧ ∀ last, Reaches all ⟨now, []⟩ last → options all last = [] → last.page.at = final := by
  intro count
  induction count with
  | zero =>
    intro now partway few
    have none_ : options all ⟨now, []⟩ = [] := List.eq_nil_iff_forall_not_mem.mpr fun act can => by
      obtain ⟨site, mark, rfl, empty, belongs, _⟩ := settles.option partway can
      have := blank_less (mark := mark) (every site (by simp [belongs])) empty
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
      obtain ⟨site, mark, rfl, empty, belongs, partway⟩ := settles.option partway can
      have := blank_less (mark := mark) (every site (by simp [belongs])) empty
      exact ih partway (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le this few))
    refine ⟨fun act can => (next act can).1, fun last reaches over => ?_⟩
    cases reaches with
    | refl => exact settles.over partway over
    | step can rest => exact (next _ can).2 _ rest over

/-- Whatever the learner chooses, the work comes to an end with the finished page. -/
theorem ends (settles : Settles all page final needs) {right : Page Mark → Bool} (good : ∀ last : Page Mark, last.at = final → right last) :
    ∃ count, EndsRight (steps all) right count ⟨page, []⟩ := by
  obtain ⟨sites, every⟩ := settles.finite
  have := settles.within every (blank sites page) settles.begin (Nat.le_refl _)
  exact ⟨_, ends_of_over this.1 fun last reaches over => good _ (this.2 last reaches over)⟩

end Settles

/-- A rule can only be used where the particular marks that it looks for are. -/
theorem looks_there {page : Page Mark} {place : Site} : ∀ {sees : List (Site × Option (Sign Mark))} {names after : Names Mark}, looks page place sees names = some after →
    ∀ far mark, (far, some (.mark mark)) ∈ sees → page.at (shift place far) = some mark
  | [], _, _, _, _, _, member => by cases member
  | (one, sign) :: rest, names, after, found, far, mark, member => by
    unfold looks at found; split at found
    · exact looks_there found far mark ((List.mem_cons.mp member).resolve_left (by rintro ⟨⟩))
    · rename_i sign seen here
      obtain ⟨between, reads, found⟩ := Option.bind_eq_some_iff.mp found
      rcases List.mem_cons.mp member with same | member
      · cases same; simp only [Sign.read] at reads; split at reads
        · rename_i same; exact same ▸ here
        · cases reads
      · exact looks_there found far mark member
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
    exact absurd is_ (missing _ _ (partway.right _ _ (looks_there seen far mark member)))

namespace Settles

variable {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop}

/-- Nothing changes when more is known, as long as the new rules fit. -/
theorem more {extra : List (Step Mark)} (settles : Settles all page final needs) (fits : ∀ step ∈ extra, step.Fits page final needs) : Settles (all ++ extra) page final needs where
  fits step member := (List.mem_append.mp member).elim (settles.fits step) (fits step)
  start := settles.start
  finite := settles.finite
  order := settles.order
  goes now partway site belongs blank ready := let ⟨step, member, can⟩ := settles.goes now partway site belongs blank ready; ⟨step, List.mem_append_left _ member, can⟩

end Settles

/-- What there is to check about a skill whose rules go by particular marks. It is all about the finished page, and not about the ways to get there.
Wherever the marks that a rule looks for are on the finished page, its own mark belongs, and a place that it wants blank stays blank. And every mark
that isn't given has a rule that goes by marks that come earlier in some order. -/
structure Fills (all : List (Step Mark)) (page : Page Mark) (final : Site → Option Mark) (before : Site → Site → Prop) : Prop where
  order : WellFounded before
  seeing : ∀ step ∈ all, Seeing step
  start : page.Becomes final
  finite : ∃ sites : List Site, ∀ site, final site ≠ none → site ∈ sites
  belongs : ∀ sees target mark, see sees target mark ∈ all → ∀ place, (∀ far mark, (far, some mark) ∈ sees → final (shift place far) = some mark) →
    (∀ far, (far, none) ∈ sees → page.at (shift place far) = none) → page.at (shift place target) = none →
    final (shift place target) = some mark ∧ ∀ far, (far, none) ∈ sees → final (shift place far) = none
  cue : ∀ site, final site ≠ none → page.at site = none → ∃ sees target mark place, see sees target mark ∈ all ∧ shift place target = site ∧
    ∀ look ∈ sees, final (shift place look.1) = look.2 ∧ (look.2 = none ∨ page.at (shift place look.1) ≠ none ∨ before (shift place look.1) site)

theorem Fills.settles {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {before : Site → Site → Prop} (fills : Fills all page final before) :
    Settles all page final fun _ _ => False where
  start := fills.start
  finite := fills.finite
  order := ⟨fun _ => 0, fun _ _ _ => False.elim⟩
  fits step member now partway act can := by
    obtain ⟨far, first, rest, target, mark, rfl⟩ := fills.seeing step member
    obtain ⟨place, seen, empty, rfl⟩ := see_acts.mp can
    have still : ∀ site, now.at site = none → page.at site = none := fun site blank => by
      cases here : page.at site with
      | none => rfl
      | some mark => rw [partway.kept _ _ here] at blank; cases blank
    exact ⟨_, _, rfl, empty, (fills.belongs _ _ _ member place (fun far mark look => partway.right _ _ (seen _ look))
      (fun far look => still _ (seen _ look)) (still _ empty)).1, fun _ => False.elim⟩
  goes now partway := by
    have : ∀ site, final site ≠ none → now.at site = none → ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ [] := by
      intro site
      induction site using fills.order.induction with
      | h site ih =>
        intro there blank
        have given : page.at site = none := by
          cases here : page.at site with
          | none => rfl
          | some mark => rw [partway.kept _ _ here] at blank; cases blank
        obtain ⟨sees, target, mark, place, member, rfl, cue⟩ := fills.cue site there given
        by_cases seen : ∀ look ∈ sees, now.at (shift place look.1) = look.2
        · obtain ⟨far, first, rest, target', mark', same⟩ := fills.seeing _ member
          obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
          exact ⟨_, member, List.ne_nil_of_mem (see_acts.mpr ⟨place, seen, blank, rfl⟩)⟩
        · simp only [Classical.not_forall] at seen
          obtain ⟨look, inside, missing⟩ := seen
          obtain ⟨is_, when_⟩ := cue look inside
          have empty : now.at (shift place look.1) = none := by
            cases here : now.at (shift place look.1) with
            | none => rfl
            | some mark => exact absurd (here.trans ((partway.right _ _ here).symm.trans is_)) missing
          rcases when_ with none_ | given | less
          · exact absurd (empty.trans none_.symm) missing
          · obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp given
            rw [partway.kept _ _ here] at empty; cases empty
          · exact ih _ less (fun none_ => missing (empty.trans (none_.symm.trans is_))) empty
    exact fun site there blank _ => this site there blank

/-- A proof in the way of `Filling.lean` is one of these too. -/
theorem Completes.settles {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {places : List Site} (completes : Completes all page final places) :
    Settles all page final fun _ _ => False where
  start := completes.start
  finite := ⟨places ++ page.map (·.1), fun site there => List.mem_append.mpr <| by
    cases here : page.at site with
    | none => exact .inl ((completes.listed site).mpr ⟨here, there⟩)
    | some mark => exact .inr (List.mem_map.mpr ⟨_, Page.mem_of_at here, rfl⟩)⟩
  order := ⟨fun _ => 0, fun _ _ _ => False.elim⟩
  fits step member now partway act can := by
    obtain ⟨_, site, mark, same, _, blank, belongs, _⟩ := completes.option partway.toMidway (mem_options.mpr ⟨step, member, can⟩)
    exact ⟨site, mark, same, blank, belongs, fun _ => False.elim⟩
  goes now partway site there blank _ := by
    have given : page.at site = none := by
      cases here : page.at site with
      | none => rfl
      | some mark => rw [partway.kept _ _ here] at blank; cases blank
    obtain ⟨sees, target, mark, place, member, seen, empty⟩ := completes.goes now partway.toMidway ⟨site, (completes.listed site).mpr ⟨given, there⟩, blank⟩
    obtain ⟨far, first, rest, target', mark', same⟩ := completes.seeing _ member
    obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    exact ⟨_, member, List.ne_nil_of_mem (see_acts.mpr ⟨place, seen, empty, rfl⟩)⟩

/-! A skill used inside a longer calculation.

A long calculation has several short ones below each other, such as the subtractions in a long division. What was proved about a short one on a page
of its own should hold for each of them. It does, as long as every rule looks for a mark that shows which row it is in, and doesn't look beyond
the rows of the short calculation. Both can be checked by going through the rules. -/

/-- Wherever all the marks that the rule looks for are, the finished page also has the mark that it writes. -/
def Sure (final : Site → Option Mark) (sees : List (Site × Option Mark)) (target : Site) (mark : Mark) : Prop :=
  ∀ place, (∀ look ∈ sees, final (shift place look.1) = look.2) → final (shift place target) = some mark

/-- The rule looks for a mark that is always in the same row, and only looks and writes in the rows from `low` to `high`. -/
def Keeps (home : Mark → Option Int) (low high : Int) (step : Step Mark) : Prop := ∃ look ∈ step.sees, ∃ mark row target sign,
  look.2 = some (.mark mark) ∧ home mark = some row ∧ step.does = .write target sign ∧
  (∀ other ∈ step.sees, other.2 ≠ none ∧ low ≤ row - look.1.2 + other.1.2 ∧ row - look.1.2 + other.1.2 ≤ high) ∧
  low ≤ row - look.1.2 + target.2 ∧ row - look.1.2 + target.2 ≤ high

/-- The same, as something that can be checked by going through the cues. -/
def keeps (home : Mark → Option Int) (low high : Int) (step : Step Mark) : Bool := match step.does with
  | .write target _ => step.sees.any fun look => match look.2 with
    | some (.mark mark) => match home mark with
      | some row => (step.sees.all fun other => other.2.isSome && decide (low ≤ row - look.1.2 + other.1.2) && decide (row - look.1.2 + other.1.2 ≤ high)) &&
        decide (low ≤ row - look.1.2 + target.2) && decide (row - look.1.2 + target.2 ≤ high)
      | none => false
    | _ => false
  | _ => false

omit [DecidableEq Mark] in
theorem keeps_of {home : Mark → Option Int} {low high : Int} {step : Step Mark} (checked : keeps home low high step) : Keeps home low high step := by
  unfold keeps at checked
  split at checked
  · rename_i target sign does
    obtain ⟨look, member, checked⟩ := List.any_eq_true.mp checked
    split at checked
    · rename_i mark is_
      split at checked
      · rename_i row at_
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
        exact ⟨look, member, mark, row, target, sign, is_, at_, does, fun other there =>
          ⟨Option.isSome_iff_ne_none.mp (checked.1.1 other there).1.1, (checked.1.1 other there).1.2, (checked.1.1 other there).2⟩, checked.1.2, checked.2⟩
      · cases checked
    · cases checked
  · cases checked

/-- The larger page has these smaller ones at these places. -/
structure Holds {Part : Type} (home : Mark → Option Int) (low high : Int) (final : Site → Option Mark) (corner : Part → Site) (small : Part → Site → Option Mark) : Prop where
  alike : ∀ part x y, low ≤ y → y ≤ high → final (shift (corner part) (x, y)) = small part (x, y)
  /-- The marks that show the row are only in the smaller pages, and there they are in their row. -/
  inside : ∀ x y mark row, final (x, y) = some mark → home mark = some row → ∃ part, y = (corner part).2 + row
  rows : ∀ part x y mark row, small part (x, y) = some mark → home mark = some row → y = row

namespace Holds

variable {Part : Type} {home : Mark → Option Int} {low high : Int} {final : Site → Option Mark} {corner : Part → Site} {small : Part → Site → Option Mark}

omit [DecidableEq Mark] in
/-- A rule that is right on each of the smaller pages is right on the larger one. -/
theorem sure (holds : Holds home low high final corner small) {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (keeps : Keeps home low high (see sees target mark))
    (all : ∀ part, Sure (small part) sees target mark) : Sure final sees target mark := by
  rintro ⟨x, y⟩ seen
  obtain ⟨look, member, own, row, target', sign, is_, at_, does, near, one, two⟩ := keeps
  cases does
  obtain ⟨⟨far, first⟩, there, rfl⟩ := List.mem_map.mp member
  cases first with
  | none => cases is_
  | some first =>
    cases is_
    have first_ := seen _ there
    obtain ⟨part, here⟩ := holds.inside _ _ _ _ first_ at_
    have same : ∀ far' : Site, low ≤ row - far.2 + far'.2 → row - far.2 + far'.2 ≤ high →
        final (shift (x, y) far') = small part (shift (x - (corner part).1, y - (corner part).2) far') := by
      intro far' one two
      simp only [shift] at here ⊢
      rw [← holds.alike part _ _ (by omega) (by omega)]
      simp only [shift]; congr 2 <;> omega
    rw [same _ one two]
    refine all part _ fun look member => ?_
    have := (near _ (List.mem_map.mpr ⟨look, member, rfl⟩)).2
    rw [← same _ this.1 this.2]; exact seen _ member

omit [DecidableEq Mark] in
/-- And where a rule can be used on a smaller page, it can be used on the larger one. -/
theorem cue (holds : Holds home low high final corner small) {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (keeps : Keeps home low high (see sees target mark))
    {part : Part} {place : Site} (seen : ∀ look ∈ sees, small part (shift place look.1) = look.2) :
    ∀ look ∈ sees, final (shift (shift (corner part) place) look.1) = look.2 ∧ low ≤ (shift place look.1).2 ∧ (shift place look.1).2 ≤ high := by
  obtain ⟨look, member, own, row, target', sign, is_, at_, does, near, one, two⟩ := keeps
  obtain ⟨⟨far, first⟩, there, rfl⟩ := List.mem_map.mp member
  cases first with
  | none => cases is_
  | some first =>
    cases is_
    have first_ := seen _ there
    have here := holds.rows _ _ _ _ _ first_ at_
    intro look member
    have := (near _ (List.mem_map.mpr ⟨look, member, rfl⟩)).2
    simp only [shift] at here this ⊢
    refine ⟨?_, by omega, by omega⟩
    rw [← seen _ member, ← holds.alike part _ _ (by simp only [shift]; omega) (by simp only [shift]; omega)]
    simp only [shift]; congr 2 <;> omega

end Holds

end Ink
