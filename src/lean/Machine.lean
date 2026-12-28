import Board

/-! The learner's paper and mind, and the effort of working on them.

A step says what to do in a situation. It does exactly one thing: it writes a mark, holds a mark in mind, starts using
another skill, or stops using it. Nothing says which step comes next, so the learner may take any step that fits. Effort
is read off the work: it is the number of things that each step makes the learner attend to. -/

set_option autoImplicit false

namespace Ink

section Definitions

variable {Mark Name : Type} [DecidableEq Mark] [DecidableEq Name]

/-- Marks at places. Marks are never erased. -/
abbrev Page (Mark : Type) := List (Site × Mark)

def Page.at (page : Page Mark) (site : Site) : Option Mark := (page.find? (·.1 = site)).map (·.2)

/-- The paper, the marks held in mind, and the skills in use. The first skill in use is the one that the learner works on
the problem with, and each one after it is used by the one before. -/
structure Work (Mark Name : Type) where
  page : Page Mark
  mind : List Mark
  inUse : List Name
deriving DecidableEq

/-- A particular mark, or whichever mark goes by this name in the step. Using a name twice means the same mark. -/
inductive Sign (Mark : Type) where
  | mark (mark : Mark)
  | name (name : Nat)
deriving DecidableEq

/-- The one thing that a step does. Places are given relative to the place where the step is used. -/
inductive Doing (Mark Name : Type) where
  | write (place : Site) (sign : Sign Mark)
  | hold (sign : Sign Mark)
  /-- Start using another skill. -/
  | use (name : Name)
  /-- Stop using the skill that this one is using. -/
  | stop
deriving DecidableEq

/-- In this situation, do this. -/
structure Step (Mark Name : Type) where
  /-- Marks seen at places, and places seen to be blank. -/
  sees : List (Site × Option (Sign Mark))
  /-- Marks held in mind that the step uses, and whether they stay in mind. -/
  uses : List (Sign Mark × Bool) := []
  /-- Whether the step is only for when nothing else fits. -/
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

/-- What has been done by taking a step. The number says which of the skills in use has stopped using the next. -/
inductive Done (Mark Name : Type) where
  | written (site : Site) (mark : Mark)
  | held (mark : Mark)
  | started (name : Name)
  | stopped (level : Nat)
deriving DecidableEq

structure Act (Mark Name : Type) where
  drops : List Mark
  done : Done Mark Name
deriving DecidableEq

/-- Where a step could be used: wherever the first mark it looks for is on the page. A step that writes has to look for a
mark, and a step that looks for nothing on the page can be used anywhere, to the same effect. -/
def Step.places (step : Step Mark Name) (page : Page Mark) : List Site :=
  match step.sees.find? (·.2.isSome), step.does with
  | some look, _ => page.map fun mark => (mark.1.1 - look.1.1, mark.1.2 - look.1.2)
  | none, .write _ _ => []
  | none, _ => if step.sees = [] then [(0, 0)] else []

/-- What the step does here, if it is something new. A skill uses one other skill at a time. -/
def Doing.here (work : Work Mark Name) (level : Nat) (place : Site) (names : Names Mark) : Doing Mark Name → Option (Done Mark Name)
  | .write far sign => (sign.value names).bind fun mark =>
      if work.page.at (shift place far) = none then some (.written (shift place far) mark) else none
  | .hold sign => (sign.value names).bind fun mark => if mark ∈ work.mind then none else some (.held mark)
  | .use name => if level + 1 = work.inUse.length then some (.started name) else none
  | .stop => if level + 1 < work.inUse.length then some (.stopped level) else none

/-- Everything that a step offers to do, when it belongs to the skill in use at this level. -/
def Step.ways (step : Step Mark Name) (work : Work Mark Name) (level : Nat) : List (Act Mark Name) :=
  (step.places work.page).flatMap fun place =>
    match looks work.page place step.sees fun _ => none with
    | none => []
    | some names => (finds step.uses work.mind names).filterMap fun found =>
        (step.does.here work level place found.1).map fun done =>
          ⟨work.mind.filter (· ∈ found.2), done⟩

/-- The steps of each skill. -/
abbrev Library (Mark Name : Type) := Name → List (Step Mark Name)

/-- What one of the skills in use offers, either by its ordinary steps or by those for when the learner is stuck. -/
def offers (skills : Library Mark Name) (work : Work Mark Name) (stuck : Bool) (skill : Name × Nat) : List (Act Mark Name) :=
  ((skills skill.1).filter (·.stuck = stuck)).flatMap (·.ways work skill.2)

/-- Everything that fits, whether or not something else comes first. -/
def fitting (skills : Library Mark Name) (work : Work Mark Name) : List (Act Mark Name) :=
  work.inUse.zipIdx.flatMap fun skill => offers skills work false skill ++ offers skills work true skill

/-- What the learner can do now. A skill keeps watch over the one that it uses, so its own steps come first. Steps for when
the learner is stuck come after all the others, starting with the skill used last. -/
def options (skills : Library Mark Name) (work : Work Mark Name) : List (Act Mark Name) :=
  let turns := work.inUse.zipIdx.map (offers skills work false) ++ work.inUse.zipIdx.reverse.map (offers skills work true)
  ((turns.find? (· ≠ [])).getD []).eraseDups

def Work.after (work : Work Mark Name) (act : Act Mark Name) : Work Mark Name :=
  let mind := work.mind.filter (· ∉ act.drops)
  match act.done with
  | .written site mark => ⟨(site, mark) :: work.page, mind, work.inUse⟩
  | .held mark => ⟨work.page, mind ++ [mark], work.inUse⟩
  | .started name => ⟨work.page, mind, work.inUse ++ [name]⟩
  | .stopped level => ⟨work.page, mind, work.inUse.take (level + 1)⟩

/-- Work that can come about. It is over when there are no options. -/
inductive Reaches (skills : Library Mark Name) : Work Mark Name → Work Mark Name → Prop where
  | refl {work} : Reaches skills work work
  | step {work act last} (can : act ∈ options skills work) (rest : Reaches skills (work.after act) last) :
      Reaches skills work last

/-! Effort. -/

/-- The other options that this one rules out: those that no longer fit after it. -/
def ruledOut (skills : Library Mark Name) (work : Work Mark Name) (act : Act Mark Name) : Nat :=
  ((options skills work).filter fun other => other ≠ act ∧ other ∉ fitting skills (work.after act)).length

/-- What a new step goes by: each place looked at, and being stuck. Marks in mind are counted anyway. -/
def Step.cue (step : Step Mark Name) : Nat := step.sees.length + if step.stuck then 1 else 0

/-- What a step takes whichever skill it belongs to: the one thing it does, everything held in mind, each skill being used
that isn't mastered yet, and the options it rules out. -/
def load (skills : Library Mark Name) (mastered : Name → Bool) (work : Work Mark Name) (act : Act Mark Name) : Nat :=
  1 + work.mind.length + (work.inUse.tail.filter fun name => !mastered name).length + ruledOut skills work act

def least : List Nat → Nat
  | [] => 0
  | [one] => one
  | one :: rest => min one (least rest)

/-- The attention that this option takes. If the skill that offers it isn't mastered, that includes what the step goes by. If
several steps offer it, the easiest counts. -/
def attention (skills : Library Mark Name) (mastered : Name → Bool) (work : Work Mark Name) (act : Act Mark Name) : Nat :=
  load skills mastered work act + least (work.inUse.zipIdx.flatMap fun skill =>
    ((skills skill.1).filter (act ∈ ·.ways work skill.2)).map fun step => if mastered skill.1 then 0 else step.cue)

/-- The effort of the first `count` steps of the work, on average when each option is equally likely. -/
def average (skills : Library Mark Name) (mastered : Name → Bool) : Nat → Work Mark Name → Rat
  | 0, _ => 0
  | count + 1, work =>
    let now := options skills work
    (now.map fun act => (attention skills mastered work act : Rat) + average skills mastered count (work.after act)).sum / now.length

/-- The work takes at most this much effort on average, for someone who has mastered these skills. -/
def Does (skills : Library Mark Name) (mastered : Name → Bool) (work : Work Mark Name) (effort : Rat) : Prop :=
  ∀ count, average skills mastered count work ≤ effort

/-- The least that a step can take while it is new. -/
def Step.size (step : Step Mark Name) : Nat := 1 + step.uses.length + step.cue

/-- While it is new, this step of this skill takes at most this much attention in any work that starts in one of these ways.
If it never comes up, only its size counts. -/
def Costs (skills : Library Mark Name) (mastered : Name → Bool) (starts : Work Mark Name → Prop) (name : Name)
    (step : Step Mark Name) (effort : Nat) : Prop :=
  step.size ≤ effort ∧ ∀ first work act level, starts first → Reaches skills first work →
    act ∈ options skills work → work.inUse[level]? = some name → act ∈ step.ways work level →
      load skills mastered work act + step.cue ≤ effort

/-- Whatever the learner chooses, the work is over within this many steps. -/
def OverWithin (skills : Library Mark Name) : Nat → Work Mark Name → Prop
  | 0, work => options skills work = []
  | count + 1, work => ∀ act ∈ options skills work, OverWithin skills count (work.after act)

instance (skills : Library Mark Name) : ∀ count work, Decidable (OverWithin skills count work)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | count + 1, work =>
    have := fun act => instDecidableOverWithin skills count (work.after act)
    inferInstanceAs (Decidable (∀ act ∈ options skills work, OverWithin skills count (work.after act)))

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

theorem average_step (skills : Library Mark Name) (mastered : Name → Bool) : ∀ count work, average skills mastered count work ≤ average skills mastered (count + 1) work
  | 0, work => by
    simp only [average, Rat.add_zero]
    rw [Rat.div_def]
    refine Rat.mul_nonneg ?_ (inv_nonneg _)
    have := sum_le_sum (fun _ => 0) (fun act => (attention skills mastered work act : Rat)) (options skills work) fun _ _ => by exact_mod_cast Nat.zero_le _
    have zero : ∀ list : List (Act Mark Name), (list.map fun _ => (0 : Rat)).sum = 0 := by
      intro list; induction list with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; exact Rat.add_zero 0
    rwa [zero] at this
  | count + 1, work => by
    have := sum_le_sum (fun act => (attention skills mastered work act : Rat) + average skills mastered count (work.after act))
      (fun act => (attention skills mastered work act : Rat) + average skills mastered (count + 1) (work.after act)) (options skills work)
      fun act _ => by have := average_step skills mastered count (work.after act); grind
    rw [average, average, Rat.div_def, Rat.div_def]
    refine Rat.mul_le_mul_of_nonneg_right this ?_
    exact inv_nonneg _

theorem average_over (skills : Library Mark Name) (mastered : Name → Bool) : ∀ count work, OverWithin skills count work →
    average skills mastered (count + 1) work = average skills mastered count work
  | 0, work, over => by simp only [OverWithin] at over; simp [average, over, Rat.div_def]
  | count + 1, work, over => by
    rw [average, average]
    have : ((options skills work).map fun act => (attention skills mastered work act : Rat) + average skills mastered (count + 1) (work.after act)) =
        (options skills work).map fun act => (attention skills mastered work act : Rat) + average skills mastered count (work.after act) :=
      List.map_congr_left fun act can => by rw [average_over skills mastered count _ (over act can)]
    simp only [this]

theorem OverWithin.more {skills : Library Mark Name} : ∀ {count work}, OverWithin skills count work → OverWithin skills (count + 1) work
  | 0, work, over => by intro act can; simp only [OverWithin] at over; simp [over] at can
  | _ + 1, _, over => fun act can => (over act can).more

/-- For one problem whose work is sure to end, the effort of doing it is a number that can be computed. -/
theorem does_iff {skills : Library Mark Name} {mastered : Name → Bool} {count : Nat} {work : Work Mark Name} (over : OverWithin skills count work) (effort : Rat) :
    Does skills mastered work effort ↔ average skills mastered count work ≤ effort := by
  refine ⟨fun does => does count, fun enough other => Rat.le_trans ?_ enough⟩
  have up : ∀ more, OverWithin skills (count + more) work ∧ average skills mastered (count + more) work = average skills mastered count work := by
    intro more; induction more with
    | zero => exact ⟨over, rfl⟩
    | succ more ih => exact ⟨ih.1.more, (average_over skills mastered _ work ih.1).trans ih.2⟩
  have grows : ∀ more, average skills mastered other work ≤ average skills mastered (other + more) work := by
    intro more; induction more with
    | zero => exact Rat.le_refl
    | succ more ih => exact Rat.le_trans ih (average_step skills mastered _ work)
  rw [← (up other).2, Nat.add_comm]
  exact grows count

end Definitions
end Ink
