import Board

/-! The learner's paper and mind, and the effort of working on them.

A step says what to do in a situation. It makes exactly one thing: a mark on paper, or a mark held in mind.
Nothing says which step comes next, so the learner may take any step that fits. Effort is read off the work:
it is the number of things each step makes the learner attend to. -/

set_option autoImplicit false

namespace Ink

section Definitions

variable {Mark : Type} [DecidableEq Mark]

/-- Marks at places. Marks are never erased. -/
abbrev Page (Mark : Type) := List (Site × Mark)

def Page.at (page : Page Mark) (site : Site) : Option Mark := (page.find? (·.1 = site)).map (·.2)

/-- The paper, and the marks held in mind. -/
structure Work (Mark : Type) where
  page : Page Mark
  mind : List Mark
deriving DecidableEq

/-- A particular mark, or whichever mark goes by this name in the step. Using a name twice means the same mark. -/
inductive Sign (Mark : Type) where
  | mark (mark : Mark)
  | name (name : Nat)
deriving DecidableEq

/-- The one thing a step makes. Places are given relative to the place where the step is used. -/
inductive Making (Mark : Type) where
  | write (place : Site) (sign : Sign Mark)
  | hold (sign : Sign Mark)
deriving DecidableEq

/-- In this situation, make this. -/
structure Step (Mark : Type) where
  /-- Marks seen at places, and places seen to be blank. -/
  sees : List (Site × Option (Sign Mark))
  /-- Marks held in mind that the step uses, and whether they stay in mind. -/
  uses : List (Sign Mark × Bool) := []
  /-- Whether the step is only for when nothing else fits. -/
  stuck : Bool := false
  makes : Making Mark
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

/-- What taking a step does. -/
inductive Made (Mark : Type) where
  | written (site : Site) (mark : Mark)
  | held (mark : Mark)
deriving DecidableEq

structure Act (Mark : Type) where
  drops : List Mark
  made : Made Mark
deriving DecidableEq

/-- Where a step could be used: wherever the first mark it looks for is on the page. -/
def Step.places (step : Step Mark) (page : Page Mark) : List Site :=
  match step.sees.find? (·.2.isSome) with
  | none => [(0, 0)]
  | some look => page.map fun mark => (mark.1.1 - look.1.1, mark.1.2 - look.1.2)

/-- What the step makes here, if it is something new: a mark on a blank place, or a mark not yet in mind. -/
def Making.here (work : Work Mark) (place : Site) (names : Names Mark) : Making Mark → Option (Made Mark)
  | .write far sign => (sign.value names).bind fun mark =>
      if work.page.at (shift place far) = none then some (.written (shift place far) mark) else none
  | .hold sign => (sign.value names).bind fun mark => if mark ∈ work.mind then none else some (.held mark)

/-- Everything the step offers to do, leaving aside whether the learner is stuck. -/
def Step.ways (step : Step Mark) (work : Work Mark) : List (Act Mark) :=
  (step.places work.page).flatMap fun place =>
    match looks work.page place step.sees fun _ => none with
    | none => []
    | some names => (finds step.uses work.mind names).filterMap fun found =>
        (step.makes.here work place found.1).map fun made =>
          ⟨work.mind.filter (· ∈ found.2), made⟩

/-- The different things the learner can do now. Steps for when the learner is stuck count only if no other fits.
Steps that do the same thing are one option. -/
def options (steps : List (Step Mark)) (work : Work Mark) : List (Act Mark) :=
  let offered := fun stuck => ((steps.filter (·.stuck = stuck)).flatMap (·.ways work)).eraseDups
  if offered false = [] then offered true else offered false

def Work.after (work : Work Mark) (act : Act Mark) : Work Mark :=
  let mind := work.mind.filter (· ∉ act.drops)
  match act.made with
  | .written site mark => ⟨(site, mark) :: work.page, mind⟩
  | .held mark => ⟨work.page, mind ++ [mark]⟩

/-- Work that can come about. It is over when there are no options. -/
inductive Reaches (steps : List (Step Mark)) : Work Mark → Work Mark → Prop where
  | refl {work} : Reaches steps work work
  | step {work act last} (can : act ∈ options steps work) (rest : Reaches steps (work.after act) last) :
      Reaches steps work last

/-! Effort. -/

/-- The other options that this one rules out: those that are open now and not after it. -/
def ruledOut (steps : List (Step Mark)) (work : Work Mark) (act : Act Mark) : Nat :=
  ((options steps work).filter fun other => other ≠ act ∧ other ∉ options steps (work.after act)).length

/-- The marks held in mind that the step does not use. -/
def Step.idle (step : Step Mark) (work : Work Mark) : Nat := work.mind.length - step.uses.length

/-- What the step goes by: each thing looked at or used, and being stuck. -/
def Step.cue (step : Step Mark) : Nat := step.sees.length + step.uses.length + if step.stuck then 1 else 0

/-- The attention an automatic step takes: the one thing it makes, what is held in mind besides, and the options
it rules out. If several steps do the same thing, the learner goes by the one that leaves least held. -/
def attention (steps : List (Step Mark)) (work : Work Mark) (act : Act Mark) : Nat :=
  1 + ((steps.filter (act ∈ ·.ways work)).foldr (fun step least => min (step.idle work) least) work.mind.length) +
    ruledOut steps work act

/-- The effort of the first `count` steps of the work, on average when each option is equally likely. -/
def average (steps : List (Step Mark)) : Nat → Work Mark → Rat
  | 0, _ => 0
  | count + 1, work =>
    let now := options steps work
    (now.map fun act => (attention steps work act : Rat) + average steps count (work.after act)).sum / now.length

/-- The work takes at most this much effort on average. -/
def Does (steps : List (Step Mark)) (work : Work Mark) (effort : Rat) : Prop :=
  ∀ count, average steps count work ≤ effort

/-- The step takes at most this much attention while it is new, on any of these problems. A new step also takes
attention for what it goes by. If it never comes up, only its own size counts. -/
def Costs (steps : List (Step Mark)) (problems : Page Mark → Prop) (step : Step Mark) (effort : Nat) : Prop :=
  step.cue + 1 ≤ effort ∧ ∀ page work act, problems page → Reaches steps ⟨page, []⟩ work →
    act ∈ options steps work → act ∈ step.ways work →
      step.cue + 1 + step.idle work + ruledOut steps work act ≤ effort

/-- Whatever the learner chooses, the work is over within this many steps. -/
def OverWithin (steps : List (Step Mark)) : Nat → Work Mark → Prop
  | 0, work => options steps work = []
  | count + 1, work => ∀ act ∈ options steps work, OverWithin steps count (work.after act)

instance (steps : List (Step Mark)) : ∀ count work, Decidable (OverWithin steps count work)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | count + 1, work =>
    have := fun act => instDecidableOverWithin steps count (work.after act)
    inferInstanceAs (Decidable (∀ act ∈ options steps work, OverWithin steps count (work.after act)))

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

theorem average_step (steps : List (Step Mark)) : ∀ count work, average steps count work ≤ average steps (count + 1) work
  | 0, work => by
    simp only [average, Rat.add_zero]
    rw [Rat.div_def]
    refine Rat.mul_nonneg ?_ (inv_nonneg _)
    have := sum_le_sum (fun _ => 0) (fun act => (attention steps work act : Rat)) (options steps work) fun _ _ => by exact_mod_cast Nat.zero_le _
    have zero : ∀ list : List (Act Mark), (list.map fun _ => (0 : Rat)).sum = 0 := by
      intro list; induction list with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; exact Rat.add_zero 0
    rwa [zero] at this
  | count + 1, work => by
    have := sum_le_sum (fun act => (attention steps work act : Rat) + average steps count (work.after act))
      (fun act => (attention steps work act : Rat) + average steps (count + 1) (work.after act)) (options steps work)
      fun act _ => by have := average_step steps count (work.after act); grind
    rw [average, average, Rat.div_def, Rat.div_def]
    refine Rat.mul_le_mul_of_nonneg_right this ?_
    exact inv_nonneg _

theorem average_over (steps : List (Step Mark)) : ∀ count work, OverWithin steps count work →
    average steps (count + 1) work = average steps count work
  | 0, work, over => by simp only [OverWithin] at over; simp [average, over, Rat.div_def]
  | count + 1, work, over => by
    rw [average, average]
    have : ((options steps work).map fun act => (attention steps work act : Rat) + average steps (count + 1) (work.after act)) =
        (options steps work).map fun act => (attention steps work act : Rat) + average steps count (work.after act) :=
      List.map_congr_left fun act can => by rw [average_over steps count _ (over act can)]
    simp only [this]

theorem OverWithin.more {steps : List (Step Mark)} : ∀ {count work}, OverWithin steps count work → OverWithin steps (count + 1) work
  | 0, work, over => by intro act can; simp only [OverWithin] at over; simp [over] at can
  | _ + 1, _, over => fun act can => (over act can).more

/-- For one problem whose work is sure to end, the effort of doing it is a number that can be computed. -/
theorem does_iff {steps : List (Step Mark)} {count : Nat} {work : Work Mark} (over : OverWithin steps count work) (effort : Rat) :
    Does steps work effort ↔ average steps count work ≤ effort := by
  refine ⟨fun does => does count, fun enough other => Rat.le_trans ?_ enough⟩
  have up : ∀ more, OverWithin steps (count + more) work ∧ average steps (count + more) work = average steps count work := by
    intro more; induction more with
    | zero => exact ⟨over, rfl⟩
    | succ more ih => exact ⟨ih.1.more, (average_over steps _ work ih.1).trans ih.2⟩
  have grows : ∀ more, average steps other work ≤ average steps (other + more) work := by
    intro more; induction more with
    | zero => exact Rat.le_refl
    | succ more ih => exact Rat.le_trans ih (average_step steps _ work)
  rw [← (up other).2, Nat.add_comm]
  exact grows count

end Definitions
end Ink
