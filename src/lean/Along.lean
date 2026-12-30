import Settling

/-! Rules that look along a row or a column. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

/-- See these marks and blanks at the ends of these ways, and write that mark at the end of that way. -/
def along (sees : List (Path × Option Mark)) (target : Path) (mark : Mark) : Step Mark where
  sees := sees.map fun look => (look.1, look.2.map .mark)
  does := .write target (.mark mark)

theorem looks_along (now : Page Mark) (place : Site) (names last : Names Mark) : ∀ (sees : List (Path × Option Mark)),
    looks now place (sees.map fun look => (look.1, look.2.map .mark)) names = some last ↔ last = names ∧ ∀ look ∈ sees, look.1.mark now place = look.2
  | [] => by simp [looks, eq_comm]
  | (way, mark) :: sees => by
    have ih := looks_along now place names last sees
    simp only [List.map_cons, looks]
    cases mark with
    | none => cases here : way.mark now place <;> simp [here, ih]
    | some mark =>
      cases here : way.mark now place with
      | none => simp [here]
      | some seen =>
        by_cases same : mark = seen
        · subst same; simp [here, Sign.read, ih]
        · simp [here, Sign.read, same, Ne.symm same]

/-- What such a rule offers, if it looks for the mark where it is used. -/
theorem along_acts {now : Page Mark} {target : Path} {mark first : Mark} {sees : List (Path × Option Mark)} {act : Act Mark} (rooted : ([], some first) ∈ sees) :
    act ∈ (along sees target mark).acts ⟨now, []⟩ ↔ ∃ place, (∀ look ∈ sees, look.1.mark now place = look.2) ∧ now.at (target.to now place) = none ∧
      act = ⟨[], .written (target.to now place) mark⟩ := by
  have found : ∀ place found, found ∈ (along sees target mark).fits ⟨now, []⟩ place ↔ found = (fun _ => none, []) ∧ ∀ look ∈ sees, look.1.mark now place = look.2 := by
    rintro place ⟨names, drops⟩
    simp only [Step.fits, along]
    cases looked : looks now place (sees.map fun look => (look.1, look.2.map .mark)) fun _ => none with
    | none =>
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, seen⟩
      rw [(looks_along now place (fun _ => none) (fun _ => none) sees).mpr ⟨rfl, seen⟩] at looked; cases looked
    | some last =>
      obtain ⟨rfl, seen⟩ := (looks_along ..).mp looked
      simp only [finds, List.mem_singleton, Prod.mk.injEq]
      exact ⟨fun same => ⟨same, seen⟩, fun same => same.1⟩
  simp only [Step.acts, List.mem_flatMap, Step.here, List.mem_filterMap, found, Option.map_eq_some_iff]
  constructor
  · rintro ⟨place, _, _, ⟨rfl, seen⟩, done, made, rfl⟩
    simp only [along, Doing.here, Sign.value, Option.bind_some] at made
    split at made
    · exact ⟨place, seen, by assumption, by simpa using made.symm⟩
    · cases made
  · rintro ⟨place, seen, blank, rfl⟩
    refine ⟨place, ?_, _, ⟨rfl, seen⟩, .written (target.to now place) mark, by simp [along, Doing.here, Sign.value, blank], by simp⟩
    have here := Page.mem_of_at (seen _ rooted)
    simp only [Step.places, along, Doing.writes, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact List.mem_map.mpr ⟨_, here, rfl⟩

theorem pick_some {line : Line} {here : Site} : ∀ {sites : List Site} {site : Site} {far : Nat}, site ∈ sites → line.along here site = some far → pick line true here sites ≠ none
  | first :: rest, site, far, member, at_ => by
    unfold pick
    split
    · rename_i none_
      rcases List.mem_cons.mp member with rfl | member
      · rw [at_] at none_; cases none_
      · exact pick_some member at_
    · simp
    · split
      · simp
      · split <;> simp

theorem pick_last {line : Line} {here : Site} : ∀ {sites : List Site} {site : Site}, pick line true here sites = some site →
    site ∈ sites ∧ ∃ far, line.along here site = some far ∧ ∀ other ∈ sites, ∀ far', line.along here other = some far' → far' ≤ far
  | [], _, found => by cases found
  | first :: rest, site, found => by
    unfold pick at found
    split at found
    · rename_i none_
      obtain ⟨member, far, at_, most⟩ := pick_last found
      exact ⟨.tail _ member, far, at_, List.forall_mem_cons.mpr ⟨fun far' there => by (rw [none_] at there; cases there), most⟩⟩
    · rename_i far at_ none_
      cases found
      refine ⟨.head _, far, at_, List.forall_mem_cons.mpr ⟨fun far' there => by (rw [at_] at there; cases there; exact Nat.le_refl _), fun other member far' there => ?_⟩⟩
      exact absurd none_ (pick_some member there)
    · rename_i far other at_ picked
      obtain ⟨member, far', at_', most⟩ := pick_last picked
      rw [at_'] at found
      dsimp only at found
      by_cases less : far < far'
      · simp [less] at found; subst found
        exact ⟨.tail _ member, far', at_', List.forall_mem_cons.mpr ⟨fun _ there => by (rw [at_] at there; cases there; omega), most⟩⟩
      · simp [less] at found; subst found
        exact ⟨.head _, far, at_, List.forall_mem_cons.mpr ⟨fun _ there => by (rw [at_] at there; cases there; exact Nat.le_refl _),
          fun other member far'' there => by have := most other member far'' there; omega⟩⟩

omit [DecidableEq Mark] in
theorem listed {now : Page Mark} {site : Site} : site ∈ now.map (·.1) ↔ now.at site ≠ none := by
  simp only [List.mem_map, Page.at, ne_eq, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, Classical.not_forall, Decidable.not_not, exists_prop]

omit [DecidableEq Mark] in
/-- No mark in this direction is further away than the last one. -/
theorem last_far {now : Page Mark} {line : Line} {here site : Site} (found : (Goes.last line).to now here = some site) :
    ∃ far, line.along here site = some far ∧ ∀ other, now.at other ≠ none → ∀ far', line.along here other = some far' → far' ≤ far :=
  let ⟨_, far, at_, most⟩ := pick_last found
  ⟨far, at_, fun other there => most other (listed.mpr there)⟩

omit [DecidableEq Mark] in
/-- The last mark up from here, if there is one. -/
theorem up_last {now : Page Mark} {x y : Int} {site : Site} : (Goes.last .up).to now (x, y) = some site ↔
    ∃ top < y, site = (x, top) ∧ now.at (x, top) ≠ none ∧ ∀ other < top, now.at (x, other) = none := by
  have at_ : ∀ {x' y' : Int} {far : Nat}, Line.along .up (x, y) (x', y') = some far ↔ x' = x ∧ y' = y - far ∧ 0 < far := by
    intro x' y' far; simp only [Line.along]; split <;> simp <;> omega
  constructor
  · intro found
    obtain ⟨member, far, here, most⟩ := pick_last found
    obtain ⟨x', y'⟩ := site
    obtain ⟨rfl, rfl, pos⟩ := at_.mp here
    refine ⟨_, by omega, rfl, listed.mp member, fun other less => ?_⟩
    refine Classical.byContradiction fun there => ?_
    have := most _ (listed.mpr there) (y - other).toNat (at_.mpr ⟨rfl, by omega, by omega⟩)
    omega
  · rintro ⟨top, less, rfl, there, above⟩
    have here := (at_ (x' := x) (y' := top) (far := (y - top).toNat)).mpr ⟨rfl, by omega, by omega⟩
    cases found : (Goes.last .up).to now (x, y) with
    | none => exact absurd found (pick_some (listed.mpr there) here)
    | some site =>
      obtain ⟨member, far, at_', most⟩ := pick_last found
      obtain ⟨x', y'⟩ := site
      obtain ⟨rfl, rfl, _⟩ := at_.mp at_'
      have one := most _ (listed.mpr there) _ here
      have two : ¬ y - (far : Int) < top := fun more => listed.mp member (above _ more)
      congr 2; omega

omit [DecidableEq Mark] in
/-- The last mark to the right of here, if there is one. -/
theorem right_last {now : Page Mark} {x y : Int} {site : Site} : (Goes.last .right).to now (x, y) = some site ↔
    ∃ far > x, site = (far, y) ∧ now.at (far, y) ≠ none ∧ ∀ other > far, now.at (other, y) = none := by
  have at_ : ∀ {x' y' : Int} {far : Nat}, Line.along .right (x, y) (x', y') = some far ↔ y' = y ∧ x' = x + far ∧ 0 < far := by
    intro x' y' far; simp only [Line.along]; split <;> simp <;> omega
  constructor
  · intro found
    obtain ⟨member, far, here, most⟩ := pick_last found
    obtain ⟨x', y'⟩ := site
    obtain ⟨rfl, rfl, pos⟩ := at_.mp here
    refine ⟨_, by omega, rfl, listed.mp member, fun other less => ?_⟩
    refine Classical.byContradiction fun there => ?_
    have := most _ (listed.mpr there) (other - x).toNat (at_.mpr ⟨rfl, by omega, by omega⟩)
    omega
  · rintro ⟨far', less, rfl, there, beyond⟩
    have here := (at_ (x' := far') (y' := y) (far := (far' - x).toNat)).mpr ⟨rfl, by omega, by omega⟩
    cases found : (Goes.last .right).to now (x, y) with
    | none => exact absurd found (pick_some (listed.mpr there) here)
    | some site =>
      obtain ⟨member, far, at_', most⟩ := pick_last found
      obtain ⟨x', y'⟩ := site
      obtain ⟨rfl, rfl, _⟩ := at_.mp at_'
      have one := most _ (listed.mpr there) _ here
      have two : ¬ x + (far : Int) > far' := fun more => listed.mp member (beyond _ more)
      congr 2; omega

end Ink
