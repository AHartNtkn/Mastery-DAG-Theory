import Machine

/-! The length of a bar can't be seen at a glance.

A step that writes something on one bar writes the same on a bar of another length, unless the learner looks at as many
squares as the shorter bar is long. This is for a page with nothing but the two ends of the bar. So telling a bar of 15 from a bar of 16 takes at least 15 looks (`bar_alike`). -/

set_option autoImplicit false

namespace Ink.BarLength

variable {Mark : Type} [DecidableEq Mark]

section Bar

variable (left right : Mark)

/-- A bar of this length, with a mark at each end. -/
def bar (length : Nat) : Page Mark := [((0, 0), left), (((length : Int), 0), right)]

/-- The same square of a longer or shorter bar. Up to `steps` squares from the left end it counts from there, and otherwise from the right end. -/
def Alike (one other steps : Nat) (here there : Site) : Prop :=
  -(steps : Int) ≤ here.2 ∧ here.2 ≤ steps ∧ here.2 = there.2 ∧
    ((here.1 = there.1 ∧ -(steps : Int) ≤ here.1 ∧ here.1 ≤ steps) ∨
      (here.1 - one = there.1 - other ∧ -(steps : Int) ≤ here.1 - one ∧ here.1 - one ≤ steps))

omit [DecidableEq Mark] in
theorem Alike.more {one other steps more : Nat} {here there : Site} (alike : Alike one other steps here there) (le : steps ≤ more) :
    Alike one other more here there := by unfold Alike at *; omega

variable {left right : Mark} {one other steps : Nat} {here there : Site}

omit [DecidableEq Mark] in
theorem at_bar (length : Nat) (site : Site) : (bar left right length).at site =
    if site = (0, 0) then some left else if site = ((length : Int), 0) then some right else none := by
  unfold bar Page.at
  by_cases first : site = (0, 0)
  · subst first; simp
  · by_cases second : site = ((length : Int), 0)
    · subst second; simp [first, Ne.symm first]
    · simp [first, second, Ne.symm first, Ne.symm second]

omit [DecidableEq Mark] in
theorem at_alike (alike : Alike one other steps here there) (short : steps < one) (short' : steps < other) :
    (bar left right one).at here = (bar left right other).at there := by
  obtain ⟨x, y⟩ := here
  obtain ⟨u, v⟩ := there
  unfold Alike at alike
  simp only at alike
  rw [at_bar, at_bar]
  have start : ((x, y) : Site) = (0, 0) ↔ ((u, v) : Site) = (0, 0) := by simp only [Prod.mk.injEq]; omega
  have stop : ((x, y) : Site) = ((one : Int), 0) ↔ ((u, v) : Site) = ((other : Int), 0) := by simp only [Prod.mk.injEq]; omega
  simp only [start, stop]

theorem pick_two (line : Line) (farthest : Bool) (here site other : Site) : pick line farthest here [site, other] =
    match line.along here site, line.along here other with
    | none, none => none
    | some _, none => some site
    | none, some _ => some other
    | some one, some two => if (one < two) != farthest then some site else some other := by
  simp only [pick]
  cases first : line.along here site <;> cases second : line.along here other <;> simp [second]

/-- From alike squares the same ends lie on a line, in the same order. -/
theorem along_alike (alike : Alike one other steps here there) (short : steps < one) (short' : steps < other) (line : Line) :
    ((line.along here (0, 0)).isSome ↔ (line.along there (0, 0)).isSome) ∧
    ((line.along here ((one : Int), 0)).isSome ↔ (line.along there ((other : Int), 0)).isSome) ∧
    ∀ a b c d, line.along here (0, 0) = some a → line.along here ((one : Int), 0) = some b →
      line.along there (0, 0) = some c → line.along there ((other : Int), 0) = some d → (a < b ↔ c < d) := by
  obtain ⟨x, y⟩ := here
  obtain ⟨u, v⟩ := there
  unfold Alike at alike
  simp only at alike
  cases line <;> simp only [Line.along, Option.isSome_ite, Option.ite_none_right_eq_some, Option.some.injEq] <;>
    refine ⟨by omega, by omega, fun a b c d => ?_⟩ <;> omega

theorem ends_alike (one other steps : Nat) : Alike one other steps (0, 0) (0, 0) ∧ Alike one other steps ((one : Int), 0) ((other : Int), 0) :=
  ⟨⟨by omega, by omega, rfl, .inl ⟨rfl, by omega, by omega⟩⟩, by omega, by omega, rfl, .inr ⟨by omega, by omega, by omega⟩⟩

omit [DecidableEq Mark] in
/-- One more look from alike squares leads to alike squares, or nowhere from either. -/
theorem goes_alike (alike : Alike one other steps here there) (short : steps < one) (short' : steps < other) (goes : Goes) :
    (goes.to (bar left right one) here = none ∧ goes.to (bar left right other) there = none) ∨
      ∃ site site', goes.to (bar left right one) here = some site ∧ goes.to (bar left right other) there = some site' ∧ Alike one other (steps + 1) site site' := by
  have ends := ends_alike one other (steps + 1)
  have lines : ∀ line farthest, (pick line farthest here [(0, 0), ((one : Int), 0)] = none ∧ pick line farthest there [(0, 0), ((other : Int), 0)] = none) ∨
      ∃ site site', pick line farthest here [(0, 0), ((one : Int), 0)] = some site ∧ pick line farthest there [(0, 0), ((other : Int), 0)] = some site' ∧
        Alike one other (steps + 1) site site' := by
    intro line farthest
    obtain ⟨start, stop, order⟩ := along_alike alike short short' line
    rw [pick_two, pick_two]
    cases a : line.along here (0, 0) <;> cases c : line.along there (0, 0) <;> simp only [a, c, Option.isSome_none, Option.isSome_some] at start <;>
      (try simp at start) <;>
      cases b : line.along here ((one : Int), 0) <;> cases d : line.along there ((other : Int), 0) <;>
      simp only [b, d, Option.isSome_none, Option.isSome_some] at stop <;> (try simp at stop)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, rfl, ends.2⟩
    · exact .inr ⟨_, _, rfl, rfl, ends.1⟩
    · have same := order _ _ _ _ a b c d
      simp only [same]
      split
      · exact .inr ⟨_, _, rfl, rfl, ends.1⟩
      · exact .inr ⟨_, _, rfl, rfl, ends.2⟩
  cases goes with
  | beside across down =>
    refine .inr ⟨_, _, rfl, rfl, ?_⟩
    unfold Alike at alike ⊢
    cases across <;> cases down <;> simp only [Side.value] <;> omega
  | next line => exact lines line false
  | last line => exact lines line true

omit [DecidableEq Mark] in
theorem step_alike (alike : Alike one other steps here there) (short : steps < one) (short' : steps < other) (goes : Goes) :
    Alike one other (steps + 1) ((goes.to (bar left right one) here).getD here) ((goes.to (bar left right other) there).getD there) := by
  rcases goes_alike (left := left) (right := right) alike short short' goes with ⟨first, second⟩ | ⟨_, _, first, second, alike⟩
  · rw [first, second]; exact alike.more (Nat.le_succ _)
  · rw [first, second]; exact alike

omit [DecidableEq Mark] in
/-- The same way leads to alike squares, if both bars are longer than the way. -/
theorem way_alike : ∀ {way : Path} {steps : Nat} {here there : Site}, Alike one other steps here there → steps + way.length < one → steps + way.length < other →
    Alike one other (steps + way.length) (way.to (bar left right one) here) (way.to (bar left right other) there)
  | [], _, _, _, alike, _, _ => alike
  | goes :: rest, steps, _, _, alike, short, short' => by
    simp only [List.length_cons] at short short' ⊢
    have := way_alike (way := rest) (step_alike (left := left) (right := right) alike (by omega) (by omega) goes) (by omega) (by omega)
    rwa [show steps + (rest.length + 1) = steps + 1 + rest.length by omega]

omit [DecidableEq Mark] in
/-- And the learner sees the same there. -/
theorem mark_alike : ∀ {way : Path} {steps : Nat} {here there : Site}, Alike one other steps here there → steps + way.length < one → steps + way.length < other →
    way.mark (bar left right one) here = way.mark (bar left right other) there
  | [], _, _, _, alike, short, short' => at_alike alike short short'
  | [goes], steps, _, _, alike, short, short' => by
    simp only [List.length_cons, List.length_nil] at short short'
    rcases goes_alike (left := left) (right := right) alike (by omega) (by omega) goes with ⟨first, second⟩ | ⟨_, _, first, second, alike⟩
    · simp only [Path.mark, first, second, Option.bind_none]
    · simp only [Path.mark, first, second, Option.bind_some]; exact at_alike alike (by omega) (by omega)
  | goes :: next :: rest, steps, _, _, alike, short, short' => by
    simp only [List.length_cons] at short short'
    exact mark_alike (way := next :: rest) (step_alike (left := left) (right := right) alike (by omega) (by omega) goes) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)

theorem looks_alike {here there : Site} (alike : Alike one other 0 here there) : ∀ {sees : List (Path × Option (Sign Mark))} {names : Names Mark},
    (∀ look ∈ sees, look.1.length < one ∧ look.1.length < other) → looks (bar left right one) here sees names = looks (bar left right other) there sees names
  | [], _, _ => rfl
  | (way, sign) :: rest, names, short => by
    have ⟨one_, two_⟩ := short _ List.mem_cons_self
    simp only at one_ two_
    have ih := fun names => looks_alike alike (names := names) fun look member => short look (List.mem_cons_of_mem _ member)
    unfold looks
    rw [mark_alike (way := way) alike (by omega) (by omega)]
    split
    · exact ih _
    · exact congrArg _ (funext ih)
    · rfl

theorem prefixes_length : ∀ way : Path, (prefixes way).map List.length = List.range (way.length + 1)
  | [] => rfl
  | goes :: rest => by
    rw [prefixes, List.map_cons, List.map_map, List.length_cons, List.range_succ_eq_map, ← prefixes_length rest, List.map_map]
    rfl

theorem length_le {Item : Type} [DecidableEq Item] : ∀ {one other : List Item}, one.Nodup → (∀ item ∈ one, item ∈ other) → one.length ≤ other.length
  | [], _, _, _ => Nat.zero_le _
  | item :: rest, other, once, all => by
    have ⟨apart, once⟩ := List.nodup_cons.mp once
    have there := all item List.mem_cons_self
    have := length_le (other := other.erase item) once fun next member =>
      (List.mem_erase_of_ne (by rintro rfl; exact apart member)).mpr (all next (List.mem_cons_of_mem _ member))
    rw [List.length_erase_of_mem there] at this
    have := List.length_pos_of_mem there
    simp only [List.length_cons]; omega

/-- A way is shorter than the number of squares that the learner looks at. -/
theorem way_short {ways : List Path} {way : Path} (member : way ∈ ways) : way.length < looked ways := by
  have once : (prefixes way).Nodup := by
    have : ((prefixes way).map List.length).Nodup := prefixes_length way ▸ List.nodup_range
    exact List.Pairwise.imp (fun different same => different (congrArg _ same)) (List.pairwise_map.mp this)
  have := length_le (other := ([] :: ways.flatMap prefixes).eraseDups) once fun part inside =>
    List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨way, member, inside⟩))
  have long := congrArg List.length (prefixes_length way)
  rw [List.length_map, List.length_range] at long
  unfold looked; omega

/-- A step that writes something on one bar writes the same on every other bar, unless one of them is no longer than the number of squares
that the learner looks at. -/
theorem bar_alike (step : Step Mark) (short : step.cue < one) (short' : step.cue < other) {mind drops : List Mark} {site : Site} {mark : Mark}
    (writes : ⟨drops, .written site mark⟩ ∈ step.acts ⟨bar left right one, mind⟩) : ∃ site', ⟨drops, .written site' mark⟩ ∈ step.acts ⟨bar left right other, mind⟩ := by
  obtain ⟨here, start, writes⟩ := List.mem_flatMap.mp writes
  obtain ⟨found, fits, made⟩ := List.mem_filterMap.mp writes
  obtain ⟨done, does, made⟩ := Option.map_eq_some_iff.mp made
  simp only [Act.mk.injEq] at made
  obtain ⟨dropped, rfl⟩ := made
  cases act : step.does with
  | hold sign =>
    rw [act] at does
    obtain ⟨_, _, does⟩ := Option.bind_eq_some_iff.mp does
    split at does <;> cases does
  | write way sign =>
    rw [act] at does
    obtain ⟨mark', value, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    case isFalse => cases does
    rename_i blank
    cases does
    have cue : step.cue = looked (step.sees.map (·.1) ++ [way]) := by simp [Step.cue, act, Doing.writes]
    rw [cue] at short short'
    have place : ∀ length : Nat, step.places (bar left right length) = [(0, 0), ((length : Int), 0)] := by intro length; simp [Step.places, act, Doing.writes, bar]
    rw [place] at start
    obtain ⟨there, start', alike⟩ : ∃ there, there ∈ step.places (bar left right other) ∧ Alike one other 0 here there := by
      rw [place]
      have := ends_alike one other 0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at start ⊢
      rcases start with rfl | rfl
      · exact ⟨_, .inl rfl, this.1⟩
      · exact ⟨_, .inr rfl, this.2⟩
    have few := way_short (ways := step.sees.map (·.1) ++ [way]) (way := way) (by simp)
    have marks := at_alike (left := left) (right := right) (way_alike (left := left) (right := right) (way := way) alike (by omega) (by omega)) (by omega) (by omega)
    refine ⟨way.to (bar left right other) there, List.mem_flatMap.mpr ⟨there, start', List.mem_filterMap.mpr ⟨found, ?_, ?_⟩⟩⟩
    · unfold Step.fits at fits ⊢
      rwa [← looks_alike alike fun look member => by
        have := way_short (ways := step.sees.map (·.1) ++ [way]) (way := look.1) (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨look, member, rfl⟩)
        omega]
    · simp only [act, Doing.here, value, Option.bind_some, ← marks, blank, ite_true, Option.map_some, ← dropped]

end Bar

#print axioms bar_alike
end Ink.BarLength
