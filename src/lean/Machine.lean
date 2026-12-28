import Board

/-! The learner's paper and mind, and the effort of working on them.

A skill has steps, which say what to do in a situation, and uses, which say in which situation another skill applies.
Nothing is started or stopped, and nothing says which step comes next: the learner may take any step whose situation
holds, in a skill that applies there. Effort is read off the work. It is the number of things that each step makes the
learner attend to. -/

set_option autoImplicit false

namespace Ink

section Definitions

variable {Mark Name : Type} [DecidableEq Mark]

/-- Marks at places. Marks are never erased. -/
abbrev Page (Mark : Type) := List (Site × Mark)

def Page.at (page : Page Mark) (site : Site) : Option Mark := (page.find? (·.1 = site)).map (·.2)

/-- The paper, and the marks held in mind. -/
structure Work (Mark : Type) where
  page : Page Mark
  mind : List Mark := []
deriving DecidableEq

/-- A particular mark, or whichever mark goes by this name in the step. Using a name twice means the same mark. -/
inductive Sign (Mark : Type) where
  | mark (mark : Mark)
  | name (name : Nat)
deriving DecidableEq

/-- What happens in the situation. Places are given relative to the place where the step is used. -/
inductive Doing (Mark Name : Type) where
  | write (place : Site) (sign : Sign Mark)
  | hold (sign : Sign Mark)
  /-- Another skill applies here. This is not something that the learner does. -/
  | use (name : Name)
deriving DecidableEq

/-- One part of a skill. It is a step, “in this situation, do this”, or a use, “in this situation, this skill applies”. -/
structure Step (Mark Name : Type) where
  /-- Marks seen at places, and places seen to be blank. -/
  sees : List (Site × Option (Sign Mark)) := []
  /-- Marks that have to be somewhere on the page, wherever that is. -/
  shows : List Mark := []
  /-- Marks held in mind, and whether they stay in mind. -/
  uses : List (Sign Mark × Bool) := []
  /-- Whether this is only for when nothing else fits. -/
  stuck : Bool := false
  does : Doing Mark Name
deriving DecidableEq

/-- What the names stand for. -/
abbrev Names (Mark : Type) := Nat → Option Mark

def Sign.value (names : Names Mark) : Sign Mark → Option Mark
  | .mark this => some this
  | .name label => names label

/-- Read a mark as this sign. -/
def Sign.read (names : Names Mark) (seen : Mark) : Sign Mark → Option (Names Mark)
  | .mark this => if this = seen then some names else none
  | .name label => match names label with
    | none => some fun other => if other = label then some seen else names other
    | some known => if known = seen then some names else none

def shift (place far : Site) : Site := (place.1 + far.1, place.2 + far.2)

/-- Look at the places in turn. -/
def looks (page : Page Mark) (place : Site) : List (Site × Option (Sign Mark)) → Names Mark → Option (Names Mark)
  | [], names => some names
  | (far, sign) :: rest, names => match sign, page.at (shift place far) with
    | none, none => looks page place rest names
    | some sign, some mark => (sign.read names mark).bind (looks page place rest)
    | _, _ => none

/-- Ways of finding the used marks in mind, with the marks let go of. -/
def finds : List (Sign Mark × Bool) → List Mark → Names Mark → List (Names Mark × List Mark)
  | [], _, names => [(names, [])]
  | (sign, stays) :: rest, mind, names => mind.flatMap fun mark => match sign.read names mark with
    | none => []
    | some names => (finds rest (mind.erase mark) names).map fun found =>
        (found.1, if stays then found.2 else mark :: found.2)

/-- What has been done by taking a step. -/
inductive Done (Mark : Type) where
  | written (site : Site) (mark : Mark)
  | held (mark : Mark)
deriving DecidableEq

structure Act (Mark : Type) where
  drops : List Mark
  done : Done Mark
deriving DecidableEq

/-- Whether the situation holds when the step is used at this place: each way that it does, with what the names stand for
and the marks let go of. -/
def Step.fits (step : Step Mark Name) (work : Work Mark) (place : Site) : List (Names Mark × List Mark) :=
  if ∀ mark ∈ step.shows, ∃ seen ∈ work.page, seen.2 = mark then
    match looks work.page place step.sees fun _ => none with
    | none => []
    | some names => finds step.uses work.mind names
  else []

/-- What the step does here, if it is something new. -/
def Doing.here (work : Work Mark) (place : Site) (names : Names Mark) : Doing Mark Name → Option (Done Mark)
  | .write far sign => (sign.value names).bind fun mark =>
      if work.page.at (shift place far) = none then some (.written (shift place far) mark) else none
  | .hold sign => (sign.value names).bind fun mark => if mark ∈ work.mind then none else some (.held mark)
  | .use _ => none

def Doing.writes : Doing Mark Name → Bool
  | .write _ _ => true
  | _ => false

/-- The skills by name. -/
abbrev Library (Mark Name : Type) := Name → List (Step Mark Name)

/-- A step together with the uses that lead to it, each with the name of the skill that it belongs to. -/
abbrev Route (Mark Name : Type) := List (Name × Step Mark Name)

/-- Every step that a skill brings to bear, through at most this many uses. All the uses along a route have to hold at the
same place as the step, so a route that comes back to the same skill adds nothing. -/
def routes (skills : Library Mark Name) : Nat → Name → List (Route Mark Name)
  | 0, name => (skills name).flatMap fun step => match step.does with
    | .use _ => []
    | _ => [[(name, step)]]
  | count + 1, name => (skills name).flatMap fun step => match step.does with
    | .use other => (routes skills count other).map ((name, step) :: ·)
    | _ => [[(name, step)]]

omit [DecidableEq Mark] in
/-- A route is either a step of the skill itself, or a use followed by a route of the skill used. -/
theorem mem_routes {skills : Library Mark Name} {count : Nat} {name : Name} {route : Route Mark Name} : route ∈ routes skills count name ↔
    ∃ step ∈ skills name, ((∀ other, step.does ≠ .use other) ∧ route = [(name, step)]) ∨
      ∃ fewer other, count = fewer + 1 ∧ step.does = .use other ∧ ∃ rest ∈ routes skills fewer other, route = (name, step) :: rest := by
  cases count <;> simp only [routes, List.mem_flatMap] <;>
    refine exists_congr fun step => and_congr_right fun _ => ?_ <;> cases step.does <;> simp [eq_comm]

/-- What can be done at this place by a route. -/
def Route.here (work : Work Mark) (place : Site) : Route Mark Name → List (Act Mark)
  | [] => []
  | [(_, step)] => (step.fits work place).filterMap fun found =>
      (step.does.here work place found.1).map fun done => ⟨work.mind.filter (· ∈ found.2), done⟩
  | (_, step) :: rest => if step.fits work place = [] then [] else Route.here work place rest

/-- Where a route could be used: wherever the first mark that it looks for at a place is on the page. If it looks at no
place, it can only hold something in mind. -/
def Route.places (route : Route Mark Name) (page : Page Mark) : List Site :=
  match (route.flatMap (·.2.sees)).find? (·.2.isSome) with
  | some look => page.map fun mark => (mark.1.1 - look.1.1, mark.1.2 - look.1.2)
  | none => if route.all fun part => part.2.sees = [] && !part.2.does.writes then [(0, 0)] else []

/-- Everything that a route offers to do. -/
def Route.acts (route : Route Mark Name) (work : Work Mark) : List (Act Mark) :=
  (route.places work.page).flatMap fun place => route.here work place

def Route.stuck (route : Route Mark Name) : Bool := route.any (·.2.stuck)

/-- Everything that fits, including what is only for when the learner is stuck. -/
def fitting (all : List (Route Mark Name)) (work : Work Mark) : List (Act Mark) := all.flatMap (·.acts work)

/-- What the learner can do now. Steps for when the learner is stuck count only if nothing else fits. -/
def options (all : List (Route Mark Name)) (work : Work Mark) : List (Act Mark) :=
  let ordinary := fitting (all.filter (!·.stuck)) work
  (if ordinary = [] then fitting all work else ordinary).eraseDups

def Work.after (work : Work Mark) (act : Act Mark) : Work Mark :=
  let mind := work.mind.filter (· ∉ act.drops)
  match act.done with
  | .written site mark => ⟨(site, mark) :: work.page, mind⟩
  | .held mark => ⟨work.page, mind ++ [mark]⟩

/-- Work that can come about. It is over when there are no options. -/
inductive Reaches (all : List (Route Mark Name)) : Work Mark → Work Mark → Prop where
  | refl {work} : Reaches all work work
  | step {work act last} (can : act ∈ options all work) (rest : Reaches all (work.after act) last) : Reaches all work last

/-! Effort. -/

/-- The other options that this one rules out: those that no longer fit after it. -/
def ruledOut (all : List (Route Mark Name)) (work : Work Mark) (act : Act Mark) : Nat :=
  ((options all work).filter fun other => other ≠ act ∧ other ∉ fitting all (work.after act)).length

/-- What a new part of a skill goes by: each mark or blank that it looks for, and being stuck. Marks in mind are counted
anyway. -/
def Step.cue (step : Step Mark Name) : Nat := step.sees.length + step.shows.length + if step.stuck then 1 else 0

/-- What a step takes however well it is known: the one thing it does, everything held in mind, and the options that it
rules out. -/
def load (all : List (Route Mark Name)) (work : Work Mark) (act : Act Mark) : Nat :=
  1 + work.mind.length + ruledOut all work act

def least : List Nat → Nat
  | [] => 0
  | [one] => one
  | one :: rest => min one (least rest)

/-- The attention that this option takes. That includes what each part of the route goes by, if it belongs to a skill that
isn't mastered. If several routes offer it, the easiest counts. -/
def attention (all : List (Route Mark Name)) (mastered : Name → Bool) (work : Work Mark) (act : Act Mark) : Nat :=
  load all work act + least ((all.filter (act ∈ ·.acts work)).map fun route =>
    (route.map fun part => if mastered part.1 then 0 else part.2.cue).sum)

/-- The effort of the first `count` steps of the work, on average when each option is equally likely. -/
def average (all : List (Route Mark Name)) (mastered : Name → Bool) : Nat → Work Mark → Rat
  | 0, _ => 0
  | count + 1, work =>
    let now := options all work
    (now.map fun act => (attention all mastered work act : Rat) + average all mastered count (work.after act)).sum / now.length

/-- The work takes at most this much effort on average, for someone who has mastered these skills. -/
def Does (all : List (Route Mark Name)) (mastered : Name → Bool) (work : Work Mark) (effort : Rat) : Prop :=
  ∀ count, average all mastered count work ≤ effort

/-- The least that a part of a skill can take while it is new. -/
def Step.size (step : Step Mark Name) : Nat := 1 + step.uses.length + step.cue

/-- Whatever the learner chooses, the work is over within this many steps. -/
def OverWithin (all : List (Route Mark Name)) : Nat → Work Mark → Prop
  | 0, work => options all work = []
  | count + 1, work => ∀ act ∈ options all work, OverWithin all count (work.after act)

instance (all : List (Route Mark Name)) : ∀ count work, Decidable (OverWithin all count work)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | count + 1, work =>
    have := fun act => instDecidableOverWithin all count (work.after act)
    inferInstanceAs (Decidable (∀ act ∈ options all work, OverWithin all count (work.after act)))

theorem inv_nonneg (count : Nat) : 0 ≤ (count : Rat)⁻¹ := by
  cases count with
  | zero => simp
  | succ count =>
    exact Rat.le_of_lt (Rat.inv_pos.mpr (by exact_mod_cast Nat.succ_pos count))

theorem sum_le_sum {Item : Type} (one other : Item → Rat) : ∀ items : List Item, (∀ item ∈ items, one item ≤ other item) →
    (items.map one).sum ≤ (items.map other).sum
  | [], _ => Rat.le_refl
  | item :: items, all => by
    simp only [List.map_cons, List.sum_cons]
    have first := all item (by simp)
    have rest := sum_le_sum one other items fun item member => all item (by simp [member])
    grind

theorem average_step (all : List (Route Mark Name)) (mastered : Name → Bool) : ∀ count work, average all mastered count work ≤ average all mastered (count + 1) work
  | 0, work => by
    simp only [average, Rat.add_zero]
    rw [Rat.div_def]
    refine Rat.mul_nonneg ?_ (inv_nonneg _)
    have := sum_le_sum (fun _ => 0) (fun act => (attention all mastered work act : Rat)) (options all work) fun _ _ => by exact_mod_cast Nat.zero_le _
    have zero : ∀ list : List (Act Mark), (list.map fun _ => (0 : Rat)).sum = 0 := by
      intro list; induction list with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; exact Rat.add_zero 0
    rwa [zero] at this
  | count + 1, work => by
    have := sum_le_sum (fun act => (attention all mastered work act : Rat) + average all mastered count (work.after act))
      (fun act => (attention all mastered work act : Rat) + average all mastered (count + 1) (work.after act)) (options all work)
      fun act _ => by have := average_step all mastered count (work.after act); grind
    rw [average, average, Rat.div_def, Rat.div_def]
    refine Rat.mul_le_mul_of_nonneg_right this ?_
    exact inv_nonneg _

theorem average_over (all : List (Route Mark Name)) (mastered : Name → Bool) : ∀ count work, OverWithin all count work →
    average all mastered (count + 1) work = average all mastered count work
  | 0, work, over => by simp only [OverWithin] at over; simp [average, over, Rat.div_def]
  | count + 1, work, over => by
    rw [average, average]
    have : ((options all work).map fun act => (attention all mastered work act : Rat) + average all mastered (count + 1) (work.after act)) =
        (options all work).map fun act => (attention all mastered work act : Rat) + average all mastered count (work.after act) :=
      List.map_congr_left fun act can => by rw [average_over all mastered count _ (over act can)]
    simp only [this]

theorem OverWithin.more {all : List (Route Mark Name)} : ∀ {count work}, OverWithin all count work → OverWithin all (count + 1) work
  | 0, work, over => by intro act can; simp only [OverWithin] at over; simp [over] at can
  | _ + 1, _, over => fun act can => (over act can).more

/-- For one problem whose work is sure to end, the effort of doing it is a number that can be computed. -/
theorem does_iff {all : List (Route Mark Name)} {mastered : Name → Bool} {count : Nat} {work : Work Mark} (over : OverWithin all count work) (effort : Rat) :
    Does all mastered work effort ↔ average all mastered count work ≤ effort := by
  refine ⟨fun does => does count, fun enough other => Rat.le_trans ?_ enough⟩
  have up : ∀ more, OverWithin all (count + more) work ∧ average all mastered (count + more) work = average all mastered count work := by
    intro more; induction more with
    | zero => exact ⟨over, rfl⟩
    | succ more ih => exact ⟨ih.1.more, (average_over all mastered _ work ih.1).trans ih.2⟩
  have grows : ∀ more, average all mastered other work ≤ average all mastered (other + more) work := by
    intro more; induction more with
    | zero => exact Rat.le_refl
    | succ more ih => exact Rat.le_trans ih (average_step all mastered _ work)
  rw [← (up other).2, Nat.add_comm]
  exact grows count

end Definitions
end Ink
