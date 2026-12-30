import Std

/-! What a learner can notice on a page.

A learner sees marks and how they lie to each other, but no distances. The learner starts at a mark, wherever it is, and looks from square to
square: to the square beside, to the next mark in the same row or column, or to the last one. So a square far from everything else can
only be named by going there square by square. How much there is to notice is the number of squares that the learner goes through. -/

set_option autoImplicit false

namespace Ink

/-- A square of the page. There is no edge. -/
abbrev Site := Int × Int

variable {Mark : Type} [DecidableEq Mark]

/-- Marks at places. Marks are never erased. -/
abbrev Page (Mark : Type) := List (Site × Mark)

def Page.at (page : Page Mark) (site : Site) : Option Mark := (page.find? (·.1 = site)).map (·.2)

def shift (place far : Site) : Site := (place.1 + far.1, place.2 + far.2)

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

/-- Where the learner can look from a square. -/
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

/-- The way from one square to another, look by look. -/
abbrev Path := List Goes

/-- Where a way ends up. If there is no next mark to go to, the learner goes on from where they are. So a way never decides whether a rule can be
used. If it matters that a mark is there, the cue has to look for it. -/
def Path.to (page : Page Mark) (here : Site) : Path → Site
  | [] => here
  | goes :: rest => Path.to page ((goes.to page here).getD here) rest

/-- What the learner sees at the end of a way. Looking for the next mark where there is none, they see nothing. -/
def Path.mark (page : Page Mark) (here : Site) : Path → Option Mark
  | [] => page.at here
  | [goes] => (goes.to page here).bind page.at
  | goes :: rest => Path.mark page ((goes.to page here).getD here) rest

/-- Where a way always ends up, seen from its start, if it only goes from a square to the one beside it. -/
def Path.far : Path → Option Site
  | [] => some (0, 0)
  | .beside across down :: rest => (Path.far rest).map (shift (across.value, down.value))
  | _ :: _ => none

theorem shift_zero (place : Site) : shift place (0, 0) = place := by simp [shift]

theorem shift_shift (place one other : Site) : shift (shift place one) other = shift place (shift one other) := by
  simp only [shift, Prod.mk.injEq]; omega

omit [DecidableEq Mark] in
theorem Path.to_far (page : Page Mark) : ∀ {path : Path} {far : Site}, path.far = some far → ∀ here, path.to page here = shift here far
  | [], far, same, here => by cases same; simp [Path.to, shift_zero]
  | .beside across down :: rest, far, same, here => by
    obtain ⟨more, there, rfl⟩ := Option.map_eq_some_iff.mp same
    rw [Path.to, Goes.to, Option.getD_some, Path.to_far page there]
    exact shift_shift here (across.value, down.value) more
  | .next _ :: _, _, same, _ => by cases same
  | .last _ :: _, _, same, _ => by cases same

omit [DecidableEq Mark] in
/-- At a known distance, the learner sees what is in that square. -/
theorem Path.mark_far (page : Page Mark) : ∀ {path : Path} {far : Site}, path.far = some far → ∀ here, path.mark page here = page.at (shift here far)
  | [], far, same, here => by cases same; simp [Path.mark, shift_zero]
  | [.beside across down], far, same, here => by cases same; simp [Path.mark, Goes.to, shift]
  | .beside across down :: next :: rest, far, same, here => by
    obtain ⟨more, there, rfl⟩ := Option.map_eq_some_iff.mp same
    rw [Path.mark, Goes.to, Option.getD_some, Path.mark_far page there]
    · exact congrArg page.at (shift_shift here (across.value, down.value) more)
    · exact List.cons_ne_nil _ _
  | .next _ :: _, _, same, _ => by cases same
  | .last _ :: _, _, same, _ => by cases same

omit [DecidableEq Mark] in
/-- What the learner sees is somewhere on the page. -/
theorem Path.mark_at {page : Page Mark} {mark : Mark} : ∀ {path : Path} {here : Site}, path.mark page here = some mark → ∃ site, page.at site = some mark
  | [], here, seen => ⟨here, seen⟩
  | [_], _, seen => let ⟨site, _, seen⟩ := Option.bind_eq_some_iff.mp seen; ⟨site, seen⟩
  | _ :: next :: rest, _, seen => Path.mark_at (path := next :: rest) seen

/-- The parts of a way that start where it starts: one for each square that it goes through. -/
def prefixes : Path → List Path
  | [] => [[]]
  | goes :: rest => [] :: (prefixes rest).map (goes :: ·)

/-- How many squares the learner looks at on these ways, with the start. Ways that begin alike share their squares. -/
def looked (paths : List Path) : Nat := ([] :: paths.flatMap prefixes).eraseDups.length

theorem looked_pos (paths : List Path) : 0 < looked paths := by
  unfold looked; rw [List.eraseDups_cons]; simp

/-! Ways to squares at a known distance. -/

def Side.of (far : Int) : Side := if far < 0 then .back else if far = 0 then .level else .on

/-- Go this many squares, slanting as long as that helps and then straight. -/
def walk : Nat → Site → Path
  | 0, _ => []
  | count + 1, far => .beside (.of far.1) (.of far.2) :: walk count (far.1 - (Side.of far.1).value, far.2 - (Side.of far.2).value)

def reach (far : Site) : Nat := max far.1.natAbs far.2.natAbs

theorem walk_far : ∀ {count : Nat} {far : Site}, reach far = count → (walk count far).far = some far
  | 0, (x, y), same => by
    simp only [reach] at same
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    rfl
  | count + 1, (x, y), same => by
    simp only [reach] at same
    rw [walk, Path.far, walk_far (count := count)]
    · simp only [Option.map_some, shift, Option.some.injEq, Prod.mk.injEq]; omega
    · simp only [reach, Side.of]; (repeat' split) <;> simp only [Side.value] <;> omega

/-- The nearest of the squares that were already looked at. -/
def nearest (to : Site) : List (Site × Path) → Site × Path
  | [] => ((0, 0), [])
  | one :: rest =>
    let other := nearest to rest
    if reach (to.1 - other.1.1, to.2 - other.1.2) < reach (to.1 - one.1.1, to.2 - one.1.2) then other else one

/-- The way to a square from the nearest one that was already looked at. -/
def route (known : List (Site × Path)) (to : Site) : Path :=
  let start := nearest to known
  let far := (to.1 - start.1.1, to.2 - start.1.2)
  start.2 ++ walk (reach far) far

/-- The squares on a way. -/
def through (path : Path) : List (Site × Path) := (prefixes path).filterMap fun part => part.far.map (·, part)

/-- Ways to these squares, one after the other, each from the nearest square that was already looked at. -/
def routes : List (Site × Path) → List Site → List Path
  | _, [] => []
  | known, to :: rest => route known to :: routes (through (route known to) ++ known) rest

def Charted (known : List (Site × Path)) : Prop := ∀ one ∈ known, one.2.far = some one.1

theorem far_append : ∀ {first second : Path} {one other : Site}, first.far = some one → second.far = some other → (first ++ second).far = some (shift one other)
  | [], second, one, other, same, same' => by cases same; simpa [shift] using same'
  | .beside across down :: rest, second, one, other, same, same' => by
    obtain ⟨more, there, rfl⟩ := Option.map_eq_some_iff.mp same
    rw [List.cons_append, Path.far, far_append there same', Option.map_some, shift_shift]
  | .next _ :: _, _, _, _, same, _ => by cases same
  | .last _ :: _, _, _, _, same, _ => by cases same

theorem nearest_charted (to : Site) : ∀ {known : List (Site × Path)}, Charted known → (nearest to known).2.far = some (nearest to known).1
  | [], _ => rfl
  | one :: rest, all => by
    unfold nearest
    dsimp only
    split
    · exact nearest_charted to fun other member => all other (List.mem_cons_of_mem _ member)
    · exact all one List.mem_cons_self

theorem route_far {known : List (Site × Path)} (all : Charted known) (to : Site) : (route known to).far = some to := by
  unfold route
  dsimp only
  rw [far_append (nearest_charted to all) (walk_far rfl)]
  simp only [shift, Option.some.injEq]; ext <;> dsimp only <;> omega

theorem through_charted (path : Path) : Charted (through path) := by
  intro one member
  obtain ⟨part, _, same⟩ := List.mem_filterMap.mp member
  obtain ⟨far, there, rfl⟩ := Option.map_eq_some_iff.mp same
  exact there

theorem routes_far : ∀ {sites : List Site} {known : List (Site × Path)}, Charted known → (routes known sites).map Path.far = sites.map some
  | [], _, _ => rfl
  | to :: rest, known, all => by
    rw [routes, List.map_cons, List.map_cons, route_far all, routes_far]
    intro one member
    exact (List.mem_append.mp member).elim (through_charted _ one) (all one)

end Ink
