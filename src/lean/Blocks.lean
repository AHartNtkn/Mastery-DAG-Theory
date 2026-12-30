import Settling

/-! A calculation inside a larger one.

The rules of a calculation were proved right on a page of its own. In a larger calculation it stands somewhere on the page, in a block of a few rows. Each of its rules
goes by a mark that belongs only to this calculation, and doesn't look or write beyond the block. Then everything goes as on a page of its own, and nothing about the
calculation is proved again. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

/-- It is enough that some rule can go on when a square is missing and everything before it is there. -/
theorem Settles.of_least {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop} (rank : Site → Nat)
    (start : page.Becomes final) (finite : ∃ sites : List Site, ∀ site, final site ≠ none → site ∈ sites) (fits : ∀ step ∈ all, step.StaysRight page final needs)
    (goes : ∀ now : Page Mark, Partway page.at final needs now.at → ∀ site, final site ≠ none → now.at site = none →
      (∀ other, rank other < rank site → final other ≠ none → now.at other ≠ none) → ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ []) : Settles all page final needs where
  start := start
  fits := fits
  goes := by
    classical
    obtain ⟨sites, every⟩ := finite
    have can : ∀ (there : Site → Prop) (site : Site), final site ≠ none → CanGo all page final needs there site := by
      intro there site belongs now partway _ blank
      generalize bound : rank site = least
      induction least using Nat.strongRecOn generalizing site with
      | ind least ih =>
        by_cases more : ∃ other, rank other < rank site ∧ final other ≠ none ∧ now.at other = none
        · obtain ⟨other, less, belongs, blank⟩ := more; exact ih _ (bound ▸ less) other belongs blank rfl
        · exact goes now partway site belongs blank fun other less belongs blank => more ⟨other, less, belongs, blank⟩
    refine ⟨sites.filter fun site => final site ≠ none, fun site there => .inr (List.mem_filter.mpr ⟨every site there, by simpa using there⟩), ?_⟩
    have : ∀ (rest : List Site) (there : Site → Prop), (∀ site ∈ rest, final site ≠ none) → InOrder (CanGo all page final needs) there rest := by
      intro rest
      induction rest with
      | nil => exact fun _ _ => trivial
      | cons site rest ih => exact fun there each => ⟨can _ _ (each _ (.head _)), ih _ fun other member => each _ (.tail _ member)⟩
    exact this _ _ fun site member => by simpa using (List.mem_filter.mp member).2

/-- Nothing changes when more is known, as long as every rule fits. -/
theorem Settles.wider {all more : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {needs : Site → Site → Prop} (settles : Settles all page final needs)
    (known : ∀ step ∈ all, step ∈ more) (fits : ∀ step ∈ more, step.StaysRight page final needs) : Settles more page final needs where
  start := settles.start
  fits := fits
  goes := by
    obtain ⟨sites, every, order⟩ := settles.goes
    refine ⟨sites, every, order.more (fun _ _ site more can now partway there blank => ?_) fun _ => id⟩
    obtain ⟨step, member, some_⟩ := can now partway (fun other here => there other (more other here)) blank
    exact ⟨step, known _ member, some_⟩

theorem Completes.settles {all : List (Step Mark)} {page : Page Mark} {final : Site → Option Mark} {places : List Site} (completes : Completes all page final places) :
    Settles all page final fun _ _ => False := by
  have midway : ∀ {now : Page Mark}, Partway page.at final (fun _ _ => False) now.at → Midway page now final := fun partway => ⟨partway.right, partway.kept⟩
  refine .of_least (fun _ => 0) completes.start ?_ (fun step member now partway act can => ?_) fun now partway site belongs blank _ => ?_
  · refine ⟨places ++ page.map (·.1), fun site there => ?_⟩
    by_cases blank : page.at site = none
    · exact List.mem_append_left _ ((completes.listed site).mpr ⟨blank, there⟩)
    · obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp blank
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, Page.mem_of_at here, rfl⟩)
  · obtain ⟨sees, target, mark, rfl, rooted⟩ := completes.seeing step member
    obtain ⟨place, seen, empty, rfl⟩ := (see_acts rooted).mp can
    exact ⟨_, _, rfl, empty, (completes.right _ _ _ member now (midway partway) place seen empty).1, fun _ => False.elim⟩
  · have empty : page.at site = none := by
      cases here : page.at site with
      | none => rfl
      | some mark => rw [partway.kept _ _ here] at blank; cases blank
    have due : site ∈ places := (completes.listed site).mpr ⟨empty, belongs⟩
    obtain ⟨sees, target, mark, place, member, seen, empty⟩ := completes.goes now (midway partway) ⟨site, due, blank⟩
    obtain ⟨_, _, _, same, rooted⟩ := completes.seeing _ member
    obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    exact ⟨_, member, List.ne_nil_of_mem ((see_acts rooted).mpr ⟨place, seen, empty, rfl⟩)⟩

/-- The rows of a block, seen from the square where its sign stands. -/
abbrev InBlock (row : Int) : Prop := -3 ≤ row ∧ row ≤ 3

/-- This rule looks for a mark whose row in the block is known, and from there it doesn't look or write beyond the block. -/
def staysIn (own : Mark → Option Int) (step : Step Mark) : Bool :=
  let looks := step.sees.map fun look => (look.1.far, look.2)
  let inside (row : Int) (far : Option Site) : Bool := match far with
    | some other => decide (InBlock (row + other.2))
    | none => false
  looks.any fun look => match look with
    | (some far, some (.mark mark)) => match own mark with
      | some row => looks.all (fun other => inside (row - far.2) other.1) && match step.does with
        | .write way _ => inside (row - far.2) way.far
        | .hold _ => false
      | none => false
    | _ => false

omit [DecidableEq Mark] in
theorem staysIn_see {own : Mark → Option Int} {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (stays : staysIn own (see sees target mark)) :
    ∃ far first row, (far, some first) ∈ sees ∧ own first = some row ∧ (∀ look ∈ sees, InBlock (row - far.2 + look.1.2)) ∧ InBlock (row - far.2 + target.2) := by
  simp only [staysIn, see, near_far, nearTo_far, List.map_map, List.any_map, List.all_map, List.any_eq_true] at stays
  obtain ⟨⟨far, first⟩, member, stays⟩ := stays
  cases first with
  | none => simp at stays
  | some first =>
    simp only [Function.comp, Option.map_some] at stays
    split at stays
    · rename_i row known
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at stays
      exact ⟨far, first, row, member, known, fun look inside => by simpa using stays.1 look inside, stays.2⟩
    · cases stays

/-- A calculation that can stand inside a larger one. -/
structure Block (rules : List (Step Mark)) (own : Mark → Option Int) where
  page : Page Mark
  final : Site → Option Mark
  settles : Settles rules page final fun _ _ => False
  high : ∀ site, final site ≠ none → InBlock site.2
  row : ∀ site mark row, final site = some mark → own mark = some row → site.2 = row
  stays : ∀ step ∈ rules, staysIn own step
  seeing : ∀ step ∈ rules, Seeing step

/-- The part of the page that belongs to the block at this corner, as a page of its own. -/
def cut (corner : Site) (now : Page Mark) : Page Mark :=
  (now.filter fun item => InBlock (item.1.2 - corner.2)).map fun item => ((item.1.1 - corner.1, item.1.2 - corner.2), item.2)

theorem cut_at (corner site : Site) : ∀ now : Page Mark, (cut corner now).at site = if InBlock site.2 then now.at (shift corner site) else none
  | [] => by simp [cut]
  | (place, mark) :: now => by
    have ih := cut_at corner site now
    have same : ((place.1 - corner.1, place.2 - corner.2) = site) ↔ place = shift corner site := by
      obtain ⟨x, y⟩ := place; obtain ⟨x', y'⟩ := site; simp only [shift, Prod.mk.injEq]; omega
    by_cases inside : InBlock (place.2 - corner.2)
    · have : cut corner ((place, mark) :: now) = ((place.1 - corner.1, place.2 - corner.2), mark) :: cut corner now := by simp [cut, inside]
      rw [this, Page.at_cons, Page.at_cons, ih]
      by_cases here : place = shift corner site
      · rw [ite_eq_left (same.mpr here), ite_eq_left here, ite_eq_left]
        rw [here] at inside; simp only [shift] at inside; omega
      · rw [ite_eq_right (mt same.mp here), ite_eq_right here]
    · have : cut corner ((place, mark) :: now) = cut corner now := by simp [cut, inside]
      rw [this, ih, Page.at_cons]
      split
      · rename_i high
        rw [ite_eq_right]
        rintro rfl
        exact inside (by simp only [shift]; omega)
      · rfl

section Inside

variable {rules : List (Step Mark)} {own : Mark → Option Int} {block : Block rules own} {corner : Site} {final : Site → Option Mark} {now : Page Mark}

/-- On the larger page, the block will look as on a page of its own. -/
def Alike (block : Block rules own) (corner : Site) (final : Site → Option Mark) : Prop := ∀ site, InBlock site.2 → final (shift corner site) = block.final site

theorem Block.partway (alike : Alike block corner final) (right : ∀ site mark, now.at site = some mark → final site = some mark)
    (there : ∀ site, block.page.at site ≠ none → now.at (shift corner site) ≠ none) : Partway block.page.at block.final (fun _ _ => False) (cut corner now).at := by
  refine ⟨fun site mark here => ?_, fun site mark here => ?_, fun _ _ _ _ => False.elim⟩
  · rw [cut_at] at here; split at here
    · rename_i inside; exact (alike site inside).symm.trans (right _ _ here)
    · cases here
  · have belongs := block.settles.start _ _ here
    have inside := block.high site (by simp [belongs])
    rw [cut_at, ite_eq_left inside]
    cases seen : now.at (shift corner site) with
    | none => exact absurd seen (there _ (by simp [here]))
    | some other => rw [← belongs, ← alike site inside]; exact (right _ _ seen).symm

/-- A rule of the calculation goes by a mark of its own. If that mark is in this block, the rule only writes what belongs. -/
theorem Block.sound (alike : Alike block corner final) (right : ∀ site mark, now.at site = some mark → final site = some mark)
    (there : ∀ site, block.page.at site ≠ none → now.at (shift corner site) ≠ none) {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}
    (known : see sees target mark ∈ rules) {place : Site} (seen : ∀ look ∈ sees, now.at (shift place look.1) = look.2) (empty : now.at (shift place target) = none)
    {far : Site} {first : Mark} {row : Int} (member : (far, some first) ∈ sees) (own_ : own first = some row) (looks_ : ∀ look ∈ sees, InBlock (row - far.2 + look.1.2))
    (writes_ : InBlock (row - far.2 + target.2)) (here : InBlock ((shift place far).2 - corner.2)) :
    final (shift place target) = some mark ∧ InBlock ((shift place target).2 - corner.2) := by
  obtain ⟨_, _, _, same, rooted⟩ := block.seeing _ known
  obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
  let from_ : Site := (place.1 - corner.1, place.2 - corner.2)
  have back : ∀ far, shift corner (shift from_ far) = shift place far := fun far => by simp only [shift, from_, Prod.mk.injEq]; omega
  have at_row : (shift from_ far).2 = row := by
    have inside : InBlock (shift from_ far).2 := by simp only [shift, from_] at here ⊢; omega
    exact block.row _ _ _ ((alike _ inside).symm.trans ((congrArg final (back far)).trans (right _ _ (seen _ member)))) own_
  have inside : ∀ {other : Site}, InBlock (row - far.2 + other.2) → InBlock (shift from_ other).2 := fun {other} there => by
    simp only [shift] at at_row ⊢; omega
  obtain ⟨site, mark', same, blank, belongs, _⟩ := block.settles.fits _ known (cut corner now) (block.partway alike right there) ⟨[], .written (shift from_ target) mark⟩
    ((see_acts rooted).mpr ⟨from_, fun look member => by rw [cut_at, ite_eq_left (inside (looks_ look member)), back]; exact seen _ member,
      by rw [cut_at, ite_eq_left (inside writes_), back]; exact empty, rfl⟩)
  cases same
  refine ⟨by rw [← back, alike _ (inside writes_)]; exact belongs, ?_⟩
  have := inside writes_; simp only [shift, from_] at this ⊢; omega

/-- As long as something is missing in the block, some rule of the calculation can go on. -/
theorem Block.goes (alike : Alike block corner final) (right : ∀ site mark, now.at site = some mark → final site = some mark)
    (there : ∀ site, block.page.at site ≠ none → now.at (shift corner site) ≠ none) {site : Site} (belongs : block.final site ≠ none) (missing : now.at (shift corner site) = none) :
    ∃ step ∈ rules, step.acts ⟨now, []⟩ ≠ [] := by
  have partway := block.partway alike right there
  have blank : (cut corner now).at site = none := by
    rw [cut_at]; split
    · exact missing
    · rfl
  have some_ : options rules ⟨cut corner now, []⟩ ≠ [] := fun none_ => belongs (by rw [← block.settles.over partway none_]; exact blank)
  obtain ⟨act, can⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨step, known, offers⟩ := mem_options.mp can
  refine ⟨step, known, ?_⟩
  have stays := block.stays _ known
  obtain ⟨sees, target, mark, rfl, rooted⟩ := block.seeing _ known
  obtain ⟨place, seen, empty, rfl⟩ := (see_acts rooted).mp offers
  obtain ⟨far, first, row, member, own_, looks_, writes_⟩ := staysIn_see stays
  have at_row : (shift place far).2 = row := block.row _ _ _ (partway.right _ _ (seen _ member)) own_
  have back : ∀ far, shift corner (shift place far) = shift (shift corner place) far := fun far => (shift_shift ..).symm
  have whole : ∀ {other : Site}, InBlock (row - far.2 + other.2) → (cut corner now).at (shift place other) = now.at (shift (shift corner place) other) := fun {other} inside => by
    rw [cut_at, ite_eq_left (by simp only [shift] at at_row ⊢; omega), back]
  exact List.ne_nil_of_mem ((see_acts rooted).mpr ⟨shift corner place, fun look member => (whole (looks_ look member)).symm.trans (seen _ member), (whole writes_).symm.trans empty, rfl⟩)

end Inside

end Ink
