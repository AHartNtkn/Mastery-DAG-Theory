import Board

/-! The learner's paper and mind, and the attention that working on them takes.

A skill contributes steps. A step says what to do in a situation, and the situation belongs to the step: it holds or it
doesn't, whatever else the learner knows. Nothing says which step comes next. The learner may take any step whose situation
holds, and the work is over when none does. Attention is read off the work: it is the number of things that each step makes the
learner attend to.

Marks say nothing here. A step may write any mark in a blank place, right or wrong, so nothing makes a step sound, and a page
that fills up does not narrow down the right answers. -/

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
  mind : List Mark := []
deriving DecidableEq

/-- A particular mark, or whichever mark goes by this name in the step. Using a name twice means the same mark. -/
inductive Sign (Mark : Type) where
  | mark (mark : Mark)
  | name (name : Nat)
deriving DecidableEq

/-- What to do. Places are given relative to the place where the step is taken. -/
inductive Doing (Mark : Type) where
  | write (place : Site) (sign : Sign Mark)
  | hold (sign : Sign Mark)
deriving DecidableEq

/-- “In this situation, do this.” The situation is the cue. -/
structure Step (Mark : Type) where
  /-- Marks seen at places, and places seen to be blank. -/
  sees : List (Site × Option (Sign Mark)) := []
  /-- Marks held in mind, and whether they stay in mind. -/
  recalls : List (Sign Mark × Bool) := []
  does : Doing Mark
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

/-- Ways of finding the marks in mind, with the marks let go of. -/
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

/-- Each way that the situation holds at this place, with what the names stand for and the marks let go of. -/
def Step.fits (step : Step Mark) (work : Work Mark) (place : Site) : List (Names Mark × List Mark) :=
  match looks work.page place step.sees fun _ => none with
  | none => []
  | some names => finds step.recalls work.mind names

/-- What the step does here, if it is something new. -/
def Doing.here (work : Work Mark) (place : Site) (names : Names Mark) : Doing Mark → Option (Done Mark)
  | .write far sign => (sign.value names).bind fun mark =>
      if work.page.at (shift place far) = none then some (.written (shift place far) mark) else none
  | .hold sign => (sign.value names).bind fun mark => if mark ∈ work.mind then none else some (.held mark)

def Doing.writes : Doing Mark → Bool
  | .write _ _ => true
  | .hold _ => false

/-- What can be done at this place by the step. -/
def Step.here (step : Step Mark) (work : Work Mark) (place : Site) : List (Act Mark) :=
  (step.fits work place).filterMap fun found =>
    (step.does.here work place found.1).map fun done => ⟨work.mind.filter (· ∈ found.2), done⟩

/-- Where a step could be taken: wherever the first mark that it looks for is on the page. If it looks for no mark on the
page, it can only hold something in mind. -/
def Step.places (step : Step Mark) (page : Page Mark) : List Site :=
  match step.sees.find? (·.2.isSome) with
  | some look => page.map fun mark => (mark.1.1 - look.1.1, mark.1.2 - look.1.2)
  | none => if step.sees = [] && !step.does.writes then [(0, 0)] else []

/-- Everything that a step offers to do. -/
def Step.acts (step : Step Mark) (work : Work Mark) : List (Act Mark) := (step.places work.page).flatMap (step.here work)

/-- What the learner can do now. -/
def options (all : List (Step Mark)) (work : Work Mark) : List (Act Mark) := (all.flatMap (·.acts work)).eraseDups

def Work.after (work : Work Mark) (act : Act Mark) : Work Mark :=
  let mind := work.mind.filter (· ∉ act.drops)
  match act.done with
  | .written site mark => ⟨(site, mark) :: work.page, mind⟩
  | .held mark => ⟨work.page, mind ++ [mark]⟩

/-- Work that can come about. It is over when there are no options. -/
inductive Reaches (all : List (Step Mark)) : Work Mark → Work Mark → Prop where
  | refl {work} : Reaches all work work
  | step {work act last} (can : act ∈ options all work) (rest : Reaches all (work.after act) last) : Reaches all work last

/-- Take the first option, this many times. -/
def run (all : List (Step Mark)) : Nat → Work Mark → Work Mark
  | 0, work => work
  | count + 1, work => match options all work with
    | [] => work
    | act :: _ => run all count (work.after act)

theorem run_reaches (all : List (Step Mark)) : ∀ count work, Reaches all work (run all count work)
  | 0, _ => .refl
  | count + 1, work => by
    unfold run
    cases here : options all work with
    | nil => exact .refl
    | cons act rest => exact .step (by simp [here]) (run_reaches all count _)

/-! Attention. -/

/-- The other options that this one rules out: those that no longer fit after it. -/
def ruledOut (all : List (Step Mark)) (work : Work Mark) (act : Act Mark) : Nat :=
  ((options all work).filter fun other => other ≠ act ∧ other ∉ options all (work.after act)).length

/-- What a step goes by: each mark or blank that it looks for. Marks in mind are counted anyway. -/
def Step.cue (step : Step Mark) : Nat := step.sees.length

/-- What taking a step costs on top of the work itself: nothing if it is automatic, and otherwise its cue. If several steps
offer the same thing, the easiest counts. -/
def recognizing (all : List (Step Mark)) (automatic : Step Mark → Bool) (work : Work Mark) (act : Act Mark) : Nat :=
  ((all.filter (act ∈ ·.acts work)).map fun step => if automatic step then 0 else step.cue).min?.getD 0

/-- The attention that this option takes: the one thing it does, everything held in mind, the options that it rules out, and
its cue if it isn't automatic. -/
def attention (all : List (Step Mark)) (automatic : Step Mark → Bool) (work : Work Mark) (act : Act Mark) : Nat :=
  1 + work.mind.length + ruledOut all work act + recognizing all automatic work act

/-- The attention that the first `count` steps of the work take, on average when each option is equally likely. -/
def average (all : List (Step Mark)) (automatic : Step Mark → Bool) : Nat → Work Mark → Rat
  | 0, _ => 0
  | count + 1, work =>
    let now := options all work
    (now.map fun act => (attention all automatic work act : Rat) + average all automatic count (work.after act)).sum / now.length

/-- The work takes at most this much attention on average, when these steps are automatic. -/
def Takes (all : List (Step Mark)) (automatic : Step Mark → Bool) (work : Work Mark) (most : Rat) : Prop :=
  ∀ count, average all automatic count work ≤ most

/-- Whatever the learner chooses, the work is over within this many steps. -/
def OverWithin (all : List (Step Mark)) : Nat → Work Mark → Prop
  | 0, work => options all work = []
  | count + 1, work => ∀ act ∈ options all work, OverWithin all count (work.after act)

instance (all : List (Step Mark)) : ∀ count work, Decidable (OverWithin all count work)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | count + 1, work =>
    have := fun act => instDecidableOverWithin all count (work.after act)
    inferInstanceAs (Decidable (∀ act ∈ options all work, OverWithin all count (work.after act)))

theorem mem_options {all : List (Step Mark)} {work : Work Mark} {act : Act Mark} :
    act ∈ options all work ↔ ∃ step ∈ all, act ∈ step.acts work := by simp [options, List.mem_flatMap]

/-! Only which steps there are matters, not their order or how often each is listed. -/

theorem sum_perm {Item : Type} (value : Item → Rat) {one other : List Item} (same : one.Perm other) :
    (one.map value).sum = (other.map value).sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ first second => exact first.trans second

theorem nodup_eraseDups {Item : Type} [BEq Item] [LawfulBEq Item] : ∀ list : List Item, list.eraseDups.Nodup
  | [] => by simp
  | first :: rest => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by list => list.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem options_perm {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other) (work : Work Mark) :
    (options one work).Perm (options other work) := by
  refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).mpr fun act => ?_
  exact mem_options.trans ((exists_congr fun step => and_congr_left fun _ => same step).trans mem_options.symm)

theorem recognizing_congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other)
    {first second : Step Mark → Bool} (agree : ∀ step ∈ one, first step = second step) (work : Work Mark) (act : Act Mark) :
    recognizing one first work act = recognizing other second work act := by
  have : ∀ value, value ∈ ((one.filter (act ∈ ·.acts work)).map fun step => if first step then 0 else step.cue) ↔
      value ∈ ((other.filter (act ∈ ·.acts work)).map fun step => if second step then 0 else step.cue) := by
    intro value
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨step, ⟨member, offers⟩, rfl⟩; exact ⟨step, ⟨(same step).mp member, offers⟩, by rw [agree step member]⟩
    · rintro ⟨step, ⟨member, offers⟩, rfl⟩
      have member := (same step).mpr member
      exact ⟨step, ⟨member, offers⟩, by rw [agree step member]⟩
  unfold recognizing
  congr 1
  apply Option.ext
  intro value
  simp only [List.min?_eq_some_iff, this]

theorem attention_congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other)
    {first second : Step Mark → Bool} (agree : ∀ step ∈ one, first step = second step) (work : Work Mark) (act : Act Mark) :
    attention one first work act = attention other second work act := by
  have ruled : ruledOut one work act = ruledOut other work act := by
    unfold ruledOut
    simp only [(options_perm same (work.after act)).mem_iff]
    exact ((options_perm same work).filter _).length_eq
  rw [attention, attention, ruled, recognizing_congr same agree]

theorem average_congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other)
    {first second : Step Mark → Bool} (agree : ∀ step ∈ one, first step = second step) : ∀ count work,
    average one first count work = average other second count work
  | 0, _ => rfl
  | count + 1, work => by
    simp only [average, attention_congr same agree, average_congr same agree count]
    rw [sum_perm _ (options_perm same work), (options_perm same work).length_eq]

theorem Reaches.congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other) {work last : Work Mark}
    (reaches : Reaches one work last) : Reaches other work last := by
  induction reaches with
  | refl => exact .refl
  | step can _ ih => exact .step ((options_perm same _).mem_iff.mp can) ih

theorem over_congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other) {work : Work Mark}
    (over : options one work = []) : options other work = [] := by
  have := options_perm same work
  rw [over] at this
  exact this.nil_eq.symm

theorem OverWithin.congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other) : ∀ {count work},
    OverWithin one count work → OverWithin other count work
  | 0, _, over => over_congr same over
  | _ + 1, work, over => fun act can => (over act ((options_perm same work).mem_iff.mpr can)).congr same

/-- Work that is over within some number of steps does come to an end. -/
theorem OverWithin.ends {all : List (Step Mark)} : ∀ {count work}, OverWithin all count work →
    ∃ last, Reaches all work last ∧ options all last = []
  | 0, work, over => ⟨work, .refl, over⟩
  | count + 1, work, over => by
    cases here : options all work with
    | nil => exact ⟨work, .refl, here⟩
    | cons act rest =>
      have can : act ∈ options all work := by simp [here]
      obtain ⟨last, reaches, done⟩ := (over act can).ends
      exact ⟨last, .step can reaches, done⟩

theorem inv_nonneg (count : Nat) : 0 ≤ (count : Rat)⁻¹ := by
  cases count with
  | zero => simp
  | succ count => exact Rat.le_of_lt (Rat.inv_pos.mpr (by exact_mod_cast Nat.succ_pos count))

theorem sum_le_sum {Item : Type} (one other : Item → Rat) : ∀ items : List Item, (∀ item ∈ items, one item ≤ other item) →
    (items.map one).sum ≤ (items.map other).sum
  | [], _ => Rat.le_refl
  | item :: items, all => by
    simp only [List.map_cons, List.sum_cons]
    have first := all item (by simp)
    have rest := sum_le_sum one other items fun item member => all item (by simp [member])
    grind

/-- Being automatic never makes a step take more. -/
theorem recognizing_mono {all : List (Step Mark)} {fewer more : Step Mark → Bool} (grows : ∀ step, fewer step → more step)
    (work : Work Mark) (act : Act Mark) : recognizing all more work act ≤ recognizing all fewer work act := by
  unfold recognizing
  generalize all.filter (act ∈ ·.acts work) = offering
  cases least : (offering.map fun step => if fewer step then 0 else step.cue).min? with
  | none => simp [List.min?_eq_none_iff] at least; simp [least]
  | some value =>
    obtain ⟨step, member, rfl⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp least).1
    cases other : (offering.map fun step => if more step then 0 else step.cue).min? with
    | none => simp
    | some value =>
      have := (List.min?_eq_some_iff.mp other).2 _ (List.mem_map.mpr ⟨step, member, rfl⟩)
      have known := grows step
      simp only [Option.getD_some]
      refine Nat.le_trans this ?_
      cases here : fewer step <;> simp_all <;> split <;> simp

theorem average_mono {all : List (Step Mark)} {fewer more : Step Mark → Bool} (grows : ∀ step, fewer step → more step) :
    ∀ count work, average all more count work ≤ average all fewer count work
  | 0, _ => Rat.le_refl
  | count + 1, work => by
    rw [average, average, Rat.div_def, Rat.div_def]
    refine Rat.mul_le_mul_of_nonneg_right (sum_le_sum _ _ _ fun act _ => ?_) (inv_nonneg _)
    have rest := average_mono (all := all) grows count (work.after act)
    have now : (attention all more work act : Rat) ≤ attention all fewer work act := by
      exact_mod_cast Nat.add_le_add_left (recognizing_mono grows work act) _
    grind

theorem average_step (all : List (Step Mark)) (automatic : Step Mark → Bool) : ∀ count work,
    average all automatic count work ≤ average all automatic (count + 1) work
  | 0, work => by
    simp only [average, Rat.add_zero]
    rw [Rat.div_def]
    refine Rat.mul_nonneg ?_ (inv_nonneg _)
    have := sum_le_sum (fun _ => 0) (fun act => (attention all automatic work act : Rat)) (options all work) fun _ _ => by exact_mod_cast Nat.zero_le _
    have zero : ∀ list : List (Act Mark), (list.map fun _ => (0 : Rat)).sum = 0 := by
      intro list; induction list with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; exact Rat.add_zero 0
    rwa [zero] at this
  | count + 1, work => by
    have := sum_le_sum (fun act => (attention all automatic work act : Rat) + average all automatic count (work.after act))
      (fun act => (attention all automatic work act : Rat) + average all automatic (count + 1) (work.after act)) (options all work)
      fun act _ => by have := average_step all automatic count (work.after act); grind
    rw [average, average, Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right this (inv_nonneg _)

theorem average_over (all : List (Step Mark)) (automatic : Step Mark → Bool) : ∀ count work, OverWithin all count work →
    average all automatic (count + 1) work = average all automatic count work
  | 0, work, over => by simp only [OverWithin] at over; simp [average, over, Rat.div_def]
  | count + 1, work, over => by
    rw [average, average]
    have : ((options all work).map fun act => (attention all automatic work act : Rat) + average all automatic (count + 1) (work.after act)) =
        (options all work).map fun act => (attention all automatic work act : Rat) + average all automatic count (work.after act) :=
      List.map_congr_left fun act can => by rw [average_over all automatic count _ (over act can)]
    simp only [this]

theorem OverWithin.more {all : List (Step Mark)} : ∀ {count work}, OverWithin all count work → OverWithin all (count + 1) work
  | 0, work, over => by intro act can; simp only [OverWithin] at over; simp [over] at can
  | _ + 1, _, over => fun act can => (over act can).more

/-- For one problem whose work is sure to end, the attention that it takes is a number that can be computed. -/
theorem takes_iff {all : List (Step Mark)} {automatic : Step Mark → Bool} {count : Nat} {work : Work Mark} (over : OverWithin all count work)
    (most : Rat) : Takes all automatic work most ↔ average all automatic count work ≤ most := by
  refine ⟨fun takes => takes count, fun enough other => Rat.le_trans ?_ enough⟩
  have up : ∀ more, OverWithin all (count + more) work ∧ average all automatic (count + more) work = average all automatic count work := by
    intro more; induction more with
    | zero => exact ⟨over, rfl⟩
    | succ more ih => exact ⟨ih.1.more, (average_over all automatic _ work ih.1).trans ih.2⟩
  have grows : ∀ more, average all automatic other work ≤ average all automatic (other + more) work := by
    intro more; induction more with
    | zero => exact Rat.le_refl
    | succ more ih => exact Rat.le_trans ih (average_step all automatic _ work)
  rw [← (up other).2, Nat.add_comm]
  exact grows count

/-- Work that takes a bounded amount of attention can come to an end, since each step takes some. -/
theorem Takes.ends {all : List (Step Mark)} {automatic : Step Mark → Bool} {work : Work Mark} {most : Rat}
    (takes : Takes all automatic work most) : ∃ last, Reaches all work last ∧ options all last = [] := by
  refine Classical.byContradiction fun never => ?_
  have grows : ∀ (count : Nat) (now : Work Mark), (∀ last, Reaches all now last → options all last ≠ []) →
      (count : Rat) ≤ average all automatic count now := by
    intro count
    induction count with
    | zero => intro now _; exact Rat.le_refl
    | succ count ih =>
      intro now open_
      have some_ := List.length_pos_iff.mpr (open_ now .refl)
      have each := sum_le_sum (fun _ => ((count + 1 : Nat) : Rat))
        (fun act => (attention all automatic now act : Rat) + average all automatic count (now.after act)) (options all now)
        fun act can => by
          have rest := ih (now.after act) fun last reaches => open_ last (.step can reaches)
          have one : ((1 : Nat) : Rat) ≤ attention all automatic now act := by
            exact_mod_cast (by unfold attention; omega : 1 ≤ attention all automatic now act)
          push_cast; grind
      have same : ∀ items : List (Act Mark), (items.map fun _ => ((count + 1 : Nat) : Rat)).sum = items.length * ((count + 1 : Nat) : Rat) := by
        intro items; induction items with
        | nil => simp
        | cons _ rest ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; grind
      rw [same] at each
      rw [average, Rat.div_def]
      have := Rat.mul_le_mul_of_nonneg_right each (inv_nonneg (options all now).length)
      have cancel : ((options all now).length : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt some_)
      rwa [Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ cancel, Rat.one_mul] at this
  have far := Rat.le_trans (grows (most.ceil.toNat + 1) work fun last reaches over => never ⟨last, reaches, over⟩) (takes _)
  have near : most ≤ (most.ceil : Rat) := Rat.le_ceil
  have : (most.ceil : Rat) ≤ ((most.ceil.toNat : Int) : Rat) := by exact_mod_cast Int.self_le_toNat _
  have cast : ((most.ceil.toNat : Int) : Rat) = ((most.ceil.toNat : Nat) : Rat) := rfl
  push_cast at far
  grind

end Definitions
end Ink
