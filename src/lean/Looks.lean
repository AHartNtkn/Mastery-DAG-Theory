import Machine

/-! Draft: what a learner can notice on a page.

A learner sees marks and how they lie to each other, but no distances. A cue is a list of looks. A look finds a mark anywhere on the page, or
it starts from a square that was looked at before and goes to the square beside it, to the next mark in its row or column, or to the last
one. So a square far from everything else can only be named by going there square by square, and `bar_alike` says so for the end of a bar.

The rules of `Machine.lean` name squares by coordinates instead. They don't use this yet. -/

set_option autoImplicit false

namespace Ink.Looks

variable {Mark : Type} [DecidableEq Mark]

/-- One square back, none, or one square on. -/
inductive Side where | back | level | on
deriving DecidableEq

def Side.value : Side → Int | .back => -1 | .level => 0 | .on => 1

/-- Along a row or a column. The learner doesn't see which marks lie exactly on a slanted line. -/
inductive Line where | left | right | up | down
deriving DecidableEq

/-- How many squares along the line from the first site the second one is, if it lies on that line. -/
def Line.along (line : Line) (here there : Site) : Option Nat :=
  let far : Int := match line with | .left => here.1 - there.1 | .right => there.1 - here.1 | .up => here.2 - there.2 | .down => there.2 - here.2
  let off : Int := match line with | .left | .right => there.2 - here.2 | .up | .down => there.1 - here.1
  if off = 0 ∧ 0 < far then some far.toNat else none

/-- Where a look goes from a square. -/
inductive Goes where
  | beside (across down : Side)
  | next (line : Line)
  | last (line : Line)
deriving DecidableEq

/-- The nearest of these places on the line, or the farthest. -/
def pick (line : Line) (farthest : Bool) (here : Site) : List Site → Option Site
  | [] => none
  | site :: rest => match line.along here site, pick line farthest here rest with
    | none, found => found
    | some _, none => some site
    | some one, some other => match line.along here other with
      | none => some site
      | some two => if (one < two) != farthest then some site else some other

def Goes.to (page : Page Mark) (here : Site) : Goes → Option Site
  | .beside across down => some (here.1 + across.value, here.2 + down.value)
  | .next line => pick line false here (page.map (·.1))
  | .last line => pick line true here (page.map (·.1))

/-- What has to be seen there. A square that is only passed on the way can hold anything. -/
inductive Shows (Mark : Type) where
  | anything
  | blank
  | sign (sign : Sign Mark)
deriving DecidableEq

def Shows.read (names : Names Mark) (seen : Option Mark) : Shows Mark → Option (Names Mark)
  | .anything => some names
  | .blank => if seen = none then some names else none
  | .sign wanted => seen.bind fun mark => wanted.read names mark

/-- One look. It finds a mark anywhere, or goes on from the square of an earlier look, counted from the first. -/
structure Look (Mark : Type) where
  «from» : Option (Nat × Goes) := none
  shows : Shows Mark
deriving DecidableEq

def Look.places (page : Page Mark) (seen : List Site) (look : Look Mark) : List Site := match look.from with
  | none => page.map (·.1)
  | some (earlier, goes) => (seen[earlier]?.bind (goes.to page)).toList

/-- Every way of finding what the looks ask for: the squares looked at, and what the names stand for. -/
def finds (page : Page Mark) : List (Look Mark) → List Site → Names Mark → List (List Site × Names Mark)
  | [], seen, names => [(seen, names)]
  | look :: rest, seen, names => (look.places page seen).flatMap fun site =>
      match look.shows.read names (page.at site) with
      | none => []
      | some names => finds page rest (seen ++ [site]) names

/-- “When you see this, write that.” The mark goes into the square of one of the looks, so finding that square is counted too. -/
structure Rule (Mark : Type) where
  looks : List (Look Mark)
  place : Nat
  mark : Sign Mark
deriving DecidableEq

/-- How much there is to notice. -/
def Rule.size (rule : Rule Mark) : Nat := rule.looks.length

def Rule.writes (rule : Rule Mark) (page : Page Mark) : List (Site × Mark) :=
  ((finds page rule.looks [] fun _ => none).filterMap fun found => do
    let site ← found.1[rule.place]?
    let mark ← rule.mark.value found.2
    if page.at site = none then some (site, mark) else none).eraseDups

/-! The length of a bar can't be seen at a glance. -/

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
/-- One more look from alike squares leads to alike squares, or to nothing in both bars. -/
theorem goes_alike (alike : Alike one other steps here there) (short : steps < one) (short' : steps < other) (goes : Goes) {site : Site}
    (found : goes.to (bar left right one) here = some site) :
    ∃ site', goes.to (bar left right other) there = some site' ∧ Alike one other (steps + 1) site site' := by
  have ends := ends_alike one other (steps + 1)
  have lines : ∀ line farthest, pick line farthest here [(0, 0), ((one : Int), 0)] = some site →
      ∃ site', pick line farthest there [(0, 0), ((other : Int), 0)] = some site' ∧ Alike one other (steps + 1) site site' := by
    intro line farthest found
    obtain ⟨start, stop, order⟩ := along_alike alike short short' line
    rw [pick_two] at found ⊢
    cases a : line.along here (0, 0) <;> cases c : line.along there (0, 0) <;> simp only [a, c, Option.isSome_none, Option.isSome_some] at start <;>
      (try simp at start) <;>
      cases b : line.along here ((one : Int), 0) <;> cases d : line.along there ((other : Int), 0) <;>
      simp only [b, d, Option.isSome_none, Option.isSome_some] at stop <;> (try simp at stop) <;> simp only [a, b] at found
    · cases found
    · cases found; exact ⟨_, rfl, ends.2⟩
    · cases found; exact ⟨_, rfl, ends.1⟩
    · have same := order _ _ _ _ a b c d
      simp only [same] at found
      split at found <;> rename_i way <;> cases found
      · exact ⟨_, by simp only [way, ite_true], ends.1⟩
      · exact ⟨_, by simp only [way]; rfl, ends.2⟩
  cases goes with
  | beside across down =>
    cases found
    refine ⟨_, rfl, ?_⟩
    unfold Alike at alike ⊢
    cases across <;> cases down <;> simp only [Side.value] <;> omega
  | next line => exact lines line false found
  | last line => exact lines line true found

/-- Whatever a cue finds on one bar, it finds on the other bar as well, at alike squares and with the same marks, if each bar is longer than
the cue has looks. -/
theorem finds_alike (short : steps < one) (short' : steps < other) : ∀ (looks : List (Look Mark)) (seen seen' : List Site) (names : Names Mark),
    seen.length + looks.length ≤ steps → seen.length = seen'.length →
    (∀ (place : Nat) (site : Site), seen[place]? = some site → ∃ site', seen'[place]? = some site' ∧ Alike one other seen.length site site') →
    ∀ found ∈ finds (bar left right one) looks seen names, ∃ sites', (sites', found.2) ∈ finds (bar left right other) looks seen' names ∧
      ∀ (place : Nat) (site : Site), found.1[place]? = some site → ∃ site', sites'[place]? = some site' ∧ Alike one other steps site site'
  | [], seen, seen', names, enough, _, same, found, member => by
    simp only [finds, List.mem_singleton] at member ⊢
    subst member
    refine ⟨seen', rfl, fun place site at_ => ?_⟩
    obtain ⟨site', at', alike⟩ := same place site at_
    exact ⟨site', at', alike.more (by simp only [List.length_nil] at enough; omega)⟩
  | look :: rest, seen, seen', names, enough, long, same, found, member => by
    simp only [List.length_cons] at enough
    simp only [finds, List.mem_flatMap] at member ⊢
    obtain ⟨site, there, member⟩ := member
    have ⟨site', there', alike⟩ : ∃ site', site' ∈ look.places (bar left right other) seen' ∧ Alike one other (seen.length + 1) site site' := by
      unfold Look.places at there ⊢
      cases way : look.from with
      | none =>
        simp only [way, bar, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at there ⊢
        rcases there with rfl | rfl
        · exact ⟨(0, 0), .inl rfl, (ends_alike ..).1⟩
        · exact ⟨((other : Int), 0), .inr rfl, (ends_alike ..).2⟩
      | some earlier =>
        simp only [way, Option.mem_toList, Option.bind_eq_some_iff] at there ⊢
        obtain ⟨here, at_, to⟩ := there
        obtain ⟨here', at', alike⟩ := same _ _ at_
        obtain ⟨site', to', alike⟩ := goes_alike alike (by omega) (by omega) _ to
        exact ⟨site', ⟨here', at', to'⟩, alike⟩
    have marks := at_alike (left := left) (right := right) alike (by omega) (by omega)
    suffices enough : ∃ sites', (sites', found.2) ∈ (match look.shows.read names ((bar left right other).at site') with
        | none => []
        | some names => finds (bar left right other) rest (seen' ++ [site']) names) ∧
        ∀ (place : Nat) (site : Site), found.1[place]? = some site → ∃ site', sites'[place]? = some site' ∧ Alike one other steps site site' by
      obtain ⟨sites', member', all⟩ := enough
      exact ⟨sites', ⟨site', there', member'⟩, all⟩
    rw [← marks]
    cases reads : look.shows.read names ((bar left right one).at site) with
    | none => simp [reads] at member
    | some names' =>
      simp only [reads] at member ⊢
      refine finds_alike short short' rest (seen ++ [site]) (seen' ++ [site']) names' (by simp only [List.length_append, List.length_singleton]; omega) (by simp [long]) ?_ found member
      intro place other_ at_
      rw [List.length_append, List.length_singleton]
      by_cases old : place < seen.length
      · rw [List.getElem?_append_left old] at at_
        obtain ⟨site'', at', alike'⟩ := same _ _ at_
        exact ⟨site'', by rwa [List.getElem?_append_left (long ▸ old)], alike'.more (by omega)⟩
      · rw [List.getElem?_append_right (by omega)] at at_
        rw [List.getElem?_append_right (by omega), ← long]
        cases gap : place - seen.length with
        | zero => simp only [gap, List.getElem?_cons_zero, Option.some.injEq] at at_ ⊢; exact ⟨site', rfl, at_ ▸ alike⟩
        | succ more => simp [gap] at at_

/-- A rule that writes something on one bar writes the same on every other bar, unless one of them is no longer than the number of looks that
the rule takes. So telling a bar of 15 from a bar of 16 takes at least 15 looks. -/
theorem bar_alike (rule : Rule Mark) (short : rule.size < one) (short' : rule.size < other) {site : Site} {mark : Mark}
    (writes : (site, mark) ∈ rule.writes (bar left right one)) : ∃ site', (site', mark) ∈ rule.writes (bar left right other) := by
  simp only [Rule.writes, List.mem_eraseDups, List.mem_filterMap] at writes ⊢
  obtain ⟨found, member, done⟩ := writes
  obtain ⟨sites', member', all⟩ := finds_alike short short' rule.looks [] [] _ (by simp [Rule.size]) rfl (by simp) found member
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨place, at_, wrote, value, done⟩ := done
  obtain ⟨place', at', alike⟩ := all _ _ at_
  have marks := at_alike (left := left) (right := right) alike short short'
  split at done
  · rename_i blank
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact ⟨place', _, member', by simp [at', value, ← marks, blank]⟩
  · cases done

end Bar

#print axioms bar_alike
end Ink.Looks
