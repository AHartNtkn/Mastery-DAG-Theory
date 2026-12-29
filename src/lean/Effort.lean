import Machine

/-! Draft: how much work it takes to learn a skill, and when mastering one skill helps with learning another.

While a step is new, the learner looks at each part of its cue in turn, and has to keep in mind which marks on the page a new
step will still need. A mastered step takes one moment, whatever its cue is. The work is the number of things in the learner's
head, added up over every moment. Where the learner can choose, it is averaged as if every option were equally likely.

The questions used here say only what a right answer is. They are not the tasks of a DAG, and nobody says which of them a skill
is for: a skill's questions are the ones that it solves together with everything before it. -/

set_option autoImplicit false

namespace Ink

variable {Mark Question : Type} [DecidableEq Mark]

/-- The questions of a subject, as they look on the page, and the finished pages that answer them. -/
structure Subject (Mark Question : Type) where
  page : Question → Page Mark
  right : Question → Page Mark → Bool

def Subject.start (subject : Subject Mark Question) (question : Question) : Work Mark := ⟨subject.page question, []⟩

/-- Something that the learner does: the step taken, where, and what comes of it. -/
structure Move (Mark : Type) where
  step : Step Mark
  place : Site
  act : Act Mark

/-- All that the learner can do now. -/
def moves (all : List (Step Mark)) (work : Work Mark) : List (Move Mark) :=
  all.flatMap fun step => (step.places work.page).flatMap fun place => (step.here work place).map (⟨step, place, ·⟩)

/-! The work of a question. -/

/-- Moments that a move takes: one to act and, while the step is new, one for each part of its cue. -/
def Move.moments (new : List (Step Mark)) (move : Move Mark) : Nat := if move.step ∈ new then 1 + move.step.cue else 1

/-- The new step of this move looks at this place. -/
def Move.needs (new : List (Step Mark)) (site : Site) (move : Move Mark) : Bool :=
  move.step ∈ new && move.step.sees.any fun look => shift move.place look.1 = site

/-- Marks on the page that new steps will still need after this move, given what the learner goes on to do. -/
def waiting (new : List (Step Mark)) (page : Page Mark) (later : List (Move Mark)) : Nat :=
  page.countP fun mark => later.any (·.needs new mark.1)

/-- In the head at each moment of a move: the act, the marks held in mind, the options that it rules out, and the marks on the page
that are still needed later. -/
def load (all new : List (Step Mark)) (work : Work Mark) (move : Move Mark) (later : List (Move Mark)) : Nat :=
  1 + work.mind.length + ruledOut all work move.act + waiting new work.page later

/-- The work of doing a question in this way. -/
def total (all new : List (Step Mark)) : Work Mark → List (Move Mark) → Nat
  | _, [] => 0
  | work, move :: later => move.moments new * load all new work move later + total all new (work.after move.act) later

def across {Item : Type} (items : List Item) (value : Item → Rat) : Rat := (items.map value).sum / items.length

/-- Average over the options, with each thing to do equally likely. When several steps offer to do the same thing, each of them is
equally likely. So knowing two rules that say the same is no more likely to lead the learner that way. -/
def choice (now : List (Move Mark)) (value : Move Mark → Rat) : Rat :=
  across (now.map (·.act)).eraseDups fun act => across (now.filter (·.act = act)) value

/-- Average over everything that the learner might do within this many steps. -/
def mean (all : List (Step Mark)) (value : List (Move Mark) → Rat) : Nat → Work Mark → Rat
  | 0, _ => value []
  | count + 1, work => match moves all work with
    | [] => value []
    | now => choice now fun move => mean all (fun later => value (move :: later)) count (work.after move.act)

/-- Whatever the learner chooses, the work is over within this many steps and leaves a right answer. -/
def EndsRight (all : List (Step Mark)) (right : Page Mark → Bool) : Nat → Work Mark → Prop
  | 0, work => options all work = [] ∧ right work.page
  | count + 1, work => (options all work = [] → right work.page) ∧ ∀ act ∈ options all work, EndsRight all right count (work.after act)

instance (all : List (Step Mark)) (right : Page Mark → Bool) : ∀ count work, Decidable (EndsRight all right count work)
  | 0, _ => inferInstanceAs (Decidable (_ ∧ _))
  | count + 1, work =>
    have := fun act => instDecidableEndsRight all right count (work.after act)
    inferInstanceAs (Decidable (_ ∧ ∀ act ∈ options all work, EndsRight all right count (work.after act)))

/-- The learner can work in this way. -/
def Way (all : List (Step Mark)) : Work Mark → List (Move Mark) → Prop
  | _, [] => True
  | work, move :: later => move ∈ moves all work ∧ Way all (work.after move.act) later

/-! Learning a skill, and what helps. -/

variable (subject : Subject Mark Question)

/-- The learner has mastered the known steps, and the new ones not yet. These questions give enough practice, for at most this much
work: every new step comes up at least once on average, and the learner always answers correctly. Nobody has to say which
questions a skill is for. Any question that the steps always answer will do. -/
def Learnable (known new : List (Step Mark)) (most : Rat) : Prop :=
  ∃ (practice : List Question) (count : Nat),
    (∀ question ∈ practice, EndsRight (known ++ new) (subject.right question) count (subject.start question)) ∧
    (∀ step ∈ new, 1 ≤ (practice.map fun question =>
      mean (known ++ new) (fun way => (way.countP (·.step = step) : Nat)) count (subject.start question)).sum) ∧
    (practice.map fun question =>
      mean (known ++ new) (fun way => (total (known ++ new) new (subject.start question) way : Nat)) count (subject.start question)).sum ≤ most

/-- While these steps are new, the learner always answers this question, for at most this much work on average. -/
def Answers (known new : List (Step Mark)) (question : Question) (most : Rat) : Prop :=
  ∃ count, EndsRight (known ++ new) (subject.right question) count (subject.start question) ∧
    mean (known ++ new) (fun way => (total (known ++ new) new (subject.start question) way : Nat)) count (subject.start question) ≤ most

/-- One of these steps can come up in this question. -/
def WorksOn (known new : List (Step Mark)) (question : Question) : Prop :=
  ∃ work, Reaches (known ++ new) (subject.start question) work ∧ ∃ step ∈ new, step.acts work ≠ []

/-- With these steps, the learner always answers this question. -/
def Solves (all : List (Step Mark)) (question : Question) : Prop := ∃ count, EndsRight all (subject.right question) count (subject.start question)

/-- A question that the second skill works on, and that the learner can answer without the first skill, takes less work once the first
is mastered. The first skill may take over part of the question, as a quick test does for some divisors. So this is about using the
second skill while it is new, and not about how soon each of its rules is practised. -/
def Eases (known first second : List (Step Mark)) : Prop :=
  ∃ question most, WorksOn subject known second question ∧ Solves subject (known ++ second) question ∧
    Answers subject (known ++ first) second question most ∧ ¬ Answers subject known second question most

/-- The second skill can be learned once the first is mastered, and not before. -/
def Enables (known first second : List (Step Mark)) : Prop :=
  (∃ most, Learnable subject (known ++ first) second most) ∧ ∀ most, ¬ Learnable subject known second most

/-- The first skill never spoils a question that the learner could always answer without it, neither with a wrong answer nor by leading
to a place where the learner gets stuck. -/
def Safe (known first second : List (Step Mark)) : Prop :=
  ∀ question, Solves subject (known ++ second) question → Solves subject ((known ++ first) ++ second) question

/-- Mastering the first skill helps with the second. It doesn't have to help on every question, but it must not spoil any. -/
def Helps (known first second : List (Step Mark)) : Prop :=
  Safe subject known first second ∧ (Eases subject known first second ∨ Enables subject known first second)

/-! What the learner may do, move by move. -/

theorem mem_moves {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ moves all work) :
    move.step ∈ all ∧ move.act ∈ move.step.acts work := by
  simp only [moves, List.mem_flatMap, List.mem_map] at member
  obtain ⟨step, there, place, at_, act, can, rfl⟩ := member
  exact ⟨there, List.mem_flatMap.mpr ⟨place, at_, can⟩⟩

theorem sum_add {Item : Type} (one other : Item → Rat) : ∀ items : List Item,
    (items.map fun item => one item + other item).sum = (items.map one).sum + (items.map other).sum
  | [] => by simp [Rat.add_zero]
  | item :: items => by simp only [List.map_cons, List.sum_cons, sum_add one other items]; grind

theorem sum_scale {Item : Type} (scale : Rat) (one : Item → Rat) : ∀ items : List Item,
    (items.map fun item => scale * one item).sum = scale * (items.map one).sum
  | [] => by simp
  | item :: items => by simp only [List.map_cons, List.sum_cons, sum_scale scale one items]; grind

theorem across_le {Item : Type} {items : List Item} {one other : Item → Rat} (less : ∀ item ∈ items, one item ≤ other item) :
    across items one ≤ across items other := by
  rw [across, across, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (sum_le_sum _ _ _ less) (inv_nonneg _)

theorem across_add {Item : Type} (items : List Item) (one other : Item → Rat) :
    across items (fun item => one item + other item) = across items one + across items other := by
  simp only [across, sum_add, Rat.div_def, Rat.add_mul]

theorem across_scale {Item : Type} (items : List Item) (scale : Rat) (one : Item → Rat) :
    across items (fun item => scale * one item) = scale * across items one := by
  simp only [across, sum_scale, Rat.div_def, Rat.mul_assoc]

theorem across_one {Item : Type} {items : List Item} (some_ : items ≠ []) : across items (fun _ => 1) = 1 := by
  have same : ∀ items : List Item, (items.map fun _ => (1 : Rat)).sum = items.length := by
    intro items; induction items with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; grind
  rw [across, same, Rat.div_def]
  exact Rat.mul_inv_cancel _ (by exact_mod_cast fun none_ => some_ (List.length_eq_zero_iff.mp none_))

theorem choice_le {now : List (Move Mark)} {one other : Move Mark → Rat} (less : ∀ move ∈ now, one move ≤ other move) :
    choice now one ≤ choice now other :=
  across_le fun _ _ => across_le fun _ member => less _ (List.mem_filter.mp member).1

theorem choice_congr {now : List (Move Mark)} {one other : Move Mark → Rat} (same : ∀ move ∈ now, one move = other move) :
    choice now one = choice now other :=
  Rat.le_antisymm (choice_le fun _ member => by rw [same _ member]; exact Rat.le_refl) (choice_le fun _ member => by rw [same _ member]; exact Rat.le_refl)

theorem choice_one {now : List (Move Mark)} (some_ : now ≠ []) : choice now (fun _ => 1) = 1 := by
  have each : ∀ act ∈ (now.map (·.act)).eraseDups, across (now.filter (·.act = act)) (fun _ => (1 : Rat)) = 1 := fun act member => by
    obtain ⟨move, there, same⟩ := List.mem_map.mp (List.mem_eraseDups.mp member)
    exact across_one (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using same⟩))
  have acts : (now.map (·.act)).eraseDups ≠ [] := by
    obtain ⟨move, there⟩ := List.exists_mem_of_ne_nil _ some_
    exact List.ne_nil_of_mem (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨move, there, rfl⟩))
  refine Eq.trans ?_ (across_one acts)
  exact Rat.le_antisymm (across_le fun act member => by rw [each act member]; exact Rat.le_refl) (across_le fun act member => by rw [each act member]; exact Rat.le_refl)

theorem mean_mono {all : List (Step Mark)} : ∀ (count : Nat) (work : Work Mark) (one other : List (Move Mark) → Rat),
    (∀ way, Way all work way → one way ≤ other way) → mean all one count work ≤ mean all other count work
  | 0, _, _, _, less => less [] trivial
  | count + 1, work, one, other, less => by
    unfold mean
    split
    · exact less [] trivial
    · refine choice_le fun move member => ?_
      exact mean_mono count _ _ _ fun way can => less _ ⟨member, can⟩

theorem mean_congr {all : List (Step Mark)} {count : Nat} {work : Work Mark} {one other : List (Move Mark) → Rat}
    (same : ∀ way, Way all work way → one way = other way) : mean all one count work = mean all other count work :=
  Rat.le_antisymm (mean_mono _ _ _ _ fun way can => by rw [same way can]; exact Rat.le_refl)
    (mean_mono _ _ _ _ fun way can => by rw [same way can]; exact Rat.le_refl)

theorem mean_add {all : List (Step Mark)} : ∀ (count : Nat) (work : Work Mark) (one other : List (Move Mark) → Rat),
    mean all (fun way => one way + other way) count work = mean all one count work + mean all other count work
  | 0, _, _, _ => rfl
  | count + 1, work, one, other => by
    unfold mean
    split
    · rfl
    · simp only [mean_add count, choice, across_add]

theorem mean_scale {all : List (Step Mark)} (scale : Rat) : ∀ (count : Nat) (work : Work Mark) (one : List (Move Mark) → Rat),
    mean all (fun way => scale * one way) count work = scale * mean all one count work
  | 0, _, _ => rfl
  | count + 1, work, one => by
    unfold mean
    split
    · rfl
    · simp only [mean_scale scale count, choice, across_scale]

theorem mean_zero {all : List (Step Mark)} (count : Nat) (work : Work Mark) : mean all (fun _ => 0) count work = 0 := by
  have := mean_scale (all := all) 0 count work fun _ => 0
  simpa using this

/-! A lower limit. Each new step has to be taken once, and that takes a moment to act and one for each part of its cue. -/

/-- What the new steps of this work take at the very least. -/
def least (steps : List (Step Mark)) (way : List (Move Mark)) : Nat := (steps.map fun step => (1 + step.cue) * way.countP (·.step = step)).sum

theorem least_cons {steps : List (Step Mark)} (once : steps.Nodup) (move : Move Mark) (later : List (Move Mark)) :
    least steps (move :: later) = (if move.step ∈ steps then 1 + move.step.cue else 0) + least steps later := by
  induction steps with
  | nil => simp [least]
  | cons step steps ih =>
    have ⟨apart, once⟩ := List.nodup_cons.mp once
    have ih := ih once
    simp only [least, List.map_cons, List.sum_cons, List.countP_cons, List.mem_cons] at ih ⊢
    rw [ih]
    by_cases same : move.step = step
    · subst same; simp [apart, Nat.mul_add]; omega
    · simp [same]; omega

theorem least_le (all : List (Step Mark)) {new : List (Step Mark)} (once : new.Nodup) : ∀ (work : Work Mark) (way : List (Move Mark)),
    least new way ≤ total all new work way
  | _, [] => by
    have : ∀ steps : List (Step Mark), least steps ([] : List (Move Mark)) = 0 := by
      intro steps; induction steps with
      | nil => rfl
      | cons _ _ ih => simpa [least] using ih
    simp [this, total]
  | work, move :: later => by
    rw [least_cons once, total]
    refine Nat.add_le_add ?_ (least_le all once _ later)
    unfold Move.moments load
    split
    · exact Nat.le_mul_of_pos_right _ (by omega)
    · exact Nat.zero_le _

theorem mean_least {all : List (Step Mark)} (count : Nat) (work : Work Mark) : ∀ steps : List (Step Mark),
    mean all (fun way => (least steps way : Nat)) count work =
      (steps.map fun step => ((1 + step.cue : Nat) : Rat) * mean all (fun way => (way.countP (·.step = step) : Nat)) count work).sum
  | [] => by simpa [least] using mean_zero count work
  | step :: steps => by
    rw [List.map_cons, List.sum_cons, ← mean_least count work steps, ← mean_scale, ← mean_add]
    refine congrArg (fun value => mean all value count work) (funext fun way => ?_)
    simp only [least, List.map_cons, List.sum_cons]
    push_cast; rfl

theorem sum_comm {One Other : Type} (value : One → Other → Rat) : ∀ (ones : List One) (others : List Other),
    (ones.map fun one => (others.map fun other => value one other).sum).sum =
      (others.map fun other => (ones.map fun one => value one other).sum).sum
  | [], others => by
    induction others with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at ih ⊢; rw [← ih, Rat.add_zero]
  | one :: ones, others => by
    simp only [List.map_cons, List.sum_cons, sum_comm value ones others, ← sum_add]

theorem Learnable.least {subject : Subject Mark Question} {known new : List (Step Mark)} {most : Rat} (once : new.Nodup)
    (learnable : Learnable subject known new most) : (((new.map fun step => 1 + step.cue).sum : Nat) : Rat) ≤ most := by
  obtain ⟨practice, count, _, often, enough⟩ := learnable
  refine Rat.le_trans ?_ enough
  have each := sum_le_sum (fun question => mean (known ++ new) (fun way => (Ink.least new way : Nat)) count (subject.start question))
    (fun question => mean (known ++ new) (fun way => (total (known ++ new) new (subject.start question) way : Nat)) count (subject.start question))
    practice fun question _ => mean_mono _ _ _ _ fun way _ => by exact_mod_cast least_le _ once _ way
  refine Rat.le_trans ?_ each
  simp only [mean_least]
  rw [sum_comm]
  simp only [sum_scale]
  have cast : ∀ steps : List (Step Mark), (((steps.map fun step => 1 + step.cue).sum : Nat) : Rat) = (steps.map fun step => ((1 + step.cue : Nat) : Rat)).sum := by
    intro steps; induction steps with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]; push_cast; rfl
  rw [cast]
  refine sum_le_sum _ _ _ fun step member => ?_
  have := Rat.mul_le_mul_of_nonneg_left (often step member) (c := ((1 + step.cue : Nat) : Rat)) (by exact_mod_cast Nat.zero_le _)
  rwa [Rat.mul_one] at this

/-! Steps that can't come up make no difference. This makes the work of a question quicker to calculate, when it is known which marks
can be written where. Different ways of working may write different marks at the same place. -/

/-- The situation can hold here at some time, when the work starts with one page and only these marks can be written. -/
def Step.canFit (start final : Page Mark) (step : Step Mark) (place : Site) : Bool :=
  step.sees.all fun look => match look.2 with
    | some (.mark mark) => (shift place look.1, mark) ∈ final
    | some (.name _) => true
    | none => start.at (shift place look.1) = none

/-- The step can come up somewhere. -/
def Step.canCome (start final : Page Mark) (step : Step Mark) : Bool := (step.places final).any (step.canFit start final)

/-- Taken here, the step writes one of these marks. -/
def Step.agrees (final : Page Mark) (step : Step Mark) (place : Site) : Bool :=
  match step.does with
  | .write far (.mark mark) => (shift place far, mark) ∈ final
  | _ => false

/-- Wherever a step can come up, it writes one of these marks. -/
def Closed (all : List (Step Mark)) (start final : Page Mark) : Prop :=
  ∀ step ∈ all, ∀ place ∈ step.places final, step.canFit start final place = true → step.agrees final place = true

instance (all : List (Step Mark)) (start final : Page Mark) : Decidable (Closed all start final) :=
  inferInstanceAs (Decidable (∀ step ∈ all, ∀ place ∈ step.places final, step.canFit start final place = true → step.agrees final place = true))

/-- The page still has everything from the start, and otherwise only these marks. -/
def Stays (start final : Page Mark) (work : Work Mark) : Prop :=
  (∀ place mark, start.at place = some mark → work.page.at place = some mark) ∧
    ∀ place mark, work.page.at place = some mark → (place, mark) ∈ final

theorem looks_canFit {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {place : Site} :
    ∀ {sees : List (Site × Option (Sign Mark))} {names last : Names Mark}, looks work.page place sees names = some last →
      sees.all (fun look => match look.2 with
        | some (.mark mark) => decide ((shift place look.1, mark) ∈ final)
        | some (.name _) => true
        | none => decide (start.at (shift place look.1) = none)) = true
  | [], _, _, _ => rfl
  | (far, sign) :: rest, names, last, found => by
    unfold looks at found
    rw [List.all_cons, Bool.and_eq_true]
    split at found
    · rename_i blank
      refine ⟨?_, looks_canFit inside found⟩
      cases here : start.at (shift place far) with
      | none => simp
      | some mark => rw [inside.1 _ _ here] at blank; cases blank
    · rename_i sign mark here
      obtain ⟨names', read, found⟩ := Option.bind_eq_some_iff.mp found
      refine ⟨?_, looks_canFit inside found⟩
      cases sign with
      | name _ => rfl
      | mark this =>
        simp only [Sign.read] at read
        split at read
        · rename_i same; subst same; simpa using inside.2 _ _ here
        · cases read
    · cases found

omit [DecidableEq Mark] in
theorem at_isSome {page : Page Mark} {place : Site} : (page.at place).isSome ↔ ∃ mark ∈ page, mark.1 = place := by
  simp [Page.at, List.find?_isSome]

omit [DecidableEq Mark] in
theorem places_canCome {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {step : Step Mark} {place : Site}
    (there : place ∈ step.places work.page) : place ∈ step.places final := by
  unfold Step.places at there ⊢
  split
  · rename_i look here
    rw [here] at there
    obtain ⟨mark, member, same⟩ := List.mem_map.mp there
    have some_ := at_isSome.mpr ⟨mark, member, rfl⟩
    obtain ⟨seen, here⟩ := Option.isSome_iff_exists.mp some_
    exact List.mem_map.mpr ⟨_, inside.2 _ _ here, same⟩
  · rename_i here
    rw [here] at there
    exact there

theorem canFit_here {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {step : Step Mark} {place : Site}
    {act : Act Mark} (offers : act ∈ step.here work place) : step.canFit start final place = true := by
  unfold Step.here Step.fits at offers
  split at offers
  · simp at offers
  · rename_i names found
    exact looks_canFit inside found

theorem here_none {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) {step : Step Mark}
    (never : step.canCome start final = false) {place : Site} (there : place ∈ step.places work.page) : step.here work place = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ offers => by
    have := List.any_eq_true.mpr ⟨place, places_canCome inside there, canFit_here inside offers⟩
    rw [Step.canCome, this] at never; cases never

theorem flatMap_filter {Item Other : Type} (keep : Item → Bool) (value : Item → List Other) : ∀ items : List Item,
    (∀ item, keep item = false → value item = []) → items.flatMap value = (items.filter keep).flatMap value
  | [], _ => rfl
  | item :: items, none_ => by
    cases here : keep item <;> simp [here, flatMap_filter keep value items none_, none_ item]

theorem moves_within {all : List (Step Mark)} {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) :
    moves all work = moves (all.filter (·.canCome start final)) work :=
  flatMap_filter _ _ _ fun step never => List.flatMap_eq_nil_iff.mpr fun place there => by rw [here_none inside never there]; rfl

theorem options_within {all : List (Step Mark)} {start final : Page Mark} {work : Work Mark} (inside : Stays start final work) :
    options all work = options (all.filter (·.canCome start final)) work := by
  refine congrArg List.eraseDups (flatMap_filter (·.canCome start final) (·.acts work) all fun step never => List.flatMap_eq_nil_iff.mpr fun place there => here_none inside never there)

theorem stays_after {all : List (Step Mark)} {start final : Page Mark} (closed : Closed all start final) {work : Work Mark}
    (inside : Stays start final work) {act : Act Mark} (can : act ∈ options all work) : Stays start final (work.after act) := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨place, there, offers⟩ := List.mem_flatMap.mp offers
  have fine := closed step member place (places_canCome inside there) (canFit_here inside offers)
  unfold Step.agrees at fine
  split at fine
  · rename_i far mark does
    simp only [Step.here, List.mem_filterMap, does, Doing.here, Sign.value, Option.bind_some] at offers
    obtain ⟨found, _, offers⟩ := offers
    split at offers
    · rename_i blank
      simp only [Option.map_some, Option.some.injEq] at offers
      subst offers
      have now : ∀ other, (work.after ⟨work.mind.filter (· ∈ found.2), .written (shift place far) mark⟩).page.at other =
          if shift place far = other then some mark else work.page.at other := by
        intro other
        simp only [Work.after, Page.at, List.find?_cons]
        by_cases same : shift place far = other <;> simp [same]
      refine ⟨fun other seen here => ?_, fun other seen here => ?_⟩
      · rw [now]
        split
        · rename_i same; subst same; rw [inside.1 _ _ here] at blank; cases blank
        · exact inside.1 _ _ here
      · rw [now] at here
        split at here
        · rename_i same; subst same; cases here; simpa using fine
        · exact inside.2 _ _ here
    · simp at offers
  · cases fine

theorem moves_options {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (member : move ∈ moves all work) : move.act ∈ options all work :=
  mem_options.mpr ⟨_, mem_moves member⟩

theorem mean_within {all : List (Step Mark)} {start final : Page Mark} (closed : Closed all start final) : ∀ (count : Nat) (work : Work Mark)
    (value : List (Move Mark) → Rat), Stays start final work → mean all value count work = mean (all.filter (·.canCome start final)) value count work
  | 0, _, _, _ => rfl
  | count + 1, work, value, inside => by
    unfold mean
    rw [← moves_within inside]
    split
    · rfl
    · refine choice_congr fun move member => ?_
      exact mean_within closed count _ _ (stays_after closed inside (moves_options member))

section Within

variable {all new : List (Step Mark)} {start final : Page Mark} (closed : Closed all start final)
include closed

omit closed in
theorem new_within {work : Work Mark} {move : Move Mark} (inside : Stays start final work) (member : move ∈ moves all work) :
    move.step ∈ new ↔ move.step ∈ new.filter (·.canCome start final) := by
  rw [moves_within inside] at member
  have := (List.mem_filter.mp (mem_moves member).1).2
  simp [List.mem_filter, this]

theorem needs_within (site : Site) : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    way.any (·.needs new site) = way.any (·.needs (new.filter (·.canCome start final)) site)
  | [], _, _, _ => rfl
  | move :: way, work, inside, can => by
    rw [List.any_cons, List.any_cons, needs_within site (stays_after closed inside (moves_options can.1)) can.2]
    have same : decide (move.step ∈ new) = decide (move.step ∈ new.filter (·.canCome start final)) := decide_eq_decide.mpr (new_within inside can.1)
    rw [Move.needs, Move.needs, same]

theorem total_within : ∀ {way : List (Move Mark)} {work : Work Mark}, Stays start final work → Way all work way →
    total all new work way = total (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) work way
  | [], _, _, _ => rfl
  | move :: way, work, inside, can => by
    have next := stays_after closed inside (moves_options can.1)
    rw [total, total, total_within next can.2]
    refine congrArg (· + _) ?_
    have moments : move.moments new = move.moments (new.filter (·.canCome start final)) := ite_congr (propext (new_within inside can.1)) (fun _ => rfl) fun _ => rfl
    have waits : waiting new work.page way = waiting (new.filter (·.canCome start final)) work.page way :=
      congrArg (work.page.countP ·) (funext fun mark => needs_within closed mark.1 next can.2)
    rw [moments, load, load, waits, ruledOut, ruledOut, options_within inside, options_within next]

/-- The average work of a question, calculated with only the steps that can come up. -/
theorem work_within (count : Nat) {work : Work Mark} (inside : Stays start final work) :
    mean all (fun way => (total all new work way : Nat)) count work =
      mean (all.filter (·.canCome start final)) (fun way => (total (all.filter (·.canCome start final)) (new.filter (·.canCome start final)) work way : Nat)) count work := by
  rw [← mean_within closed count work _ inside]
  exact mean_congr fun way can => by rw [total_within closed inside can]

theorem ends_within (right : Page Mark → Bool) : ∀ (count : Nat) {work : Work Mark}, Stays start final work →
    (EndsRight all right count work ↔ EndsRight (all.filter (·.canCome start final)) right count work)
  | 0, work, inside => by rw [EndsRight, EndsRight, ← options_within inside]
  | count + 1, work, inside => by
    unfold EndsRight
    rw [← options_within inside]
    exact and_congr_right fun _ => forall_congr' fun act => imp_congr_right fun can =>
      ends_within right count (stays_after closed inside can)

theorem reaches_within {work last : Work Mark} (inside : Stays start final work)
    (reaches : Reaches (all.filter (·.canCome start final)) work last) : Reaches all work last := by
  induction reaches with
  | refl => exact .refl
  | step can _ ih => rw [← options_within inside] at can; exact .step can (ih (stays_after closed inside can))

end Within

/-! Checking an exercise. -/

/-- Whatever the learner chooses, the work is over within this many steps, leaves a right answer, and has used each of these steps. -/
def Sure (all : List (Step Mark)) (right : Page Mark → Bool) : Nat → Work Mark → List (Step Mark) → Bool
  | 0, _, _ => false
  | count + 1, work, steps => match moves all work with
    | [] => right work.page && steps.isEmpty && (options all work).isEmpty
    | now => now.all fun move => Sure all right count (work.after move.act) (steps.filter (· ≠ move.step))

theorem options_moves {all : List (Step Mark)} {work : Work Mark} {act : Act Mark} (can : act ∈ options all work) : ∃ move ∈ moves all work, move.act = act := by
  obtain ⟨step, member, offers⟩ := mem_options.mp can
  obtain ⟨place, there, offers⟩ := List.mem_flatMap.mp offers
  exact ⟨⟨step, place, act⟩, List.mem_flatMap.mpr ⟨step, member, List.mem_flatMap.mpr ⟨place, there, List.mem_map.mpr ⟨act, offers, rfl⟩⟩⟩, rfl⟩

theorem ends_of_sure {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark} {steps : List (Step Mark)},
    Sure all right count work steps = true → EndsRight all right count work
  | 0, _, _, sure => by cases sure
  | count + 1, work, steps, sure => by
    unfold Sure at sure
    unfold EndsRight
    split at sure
    · rename_i none_
      simp only [Bool.and_eq_true, List.isEmpty_iff] at sure
      exact ⟨fun _ => sure.1.1, fun act can => by rw [sure.2] at can; cases can⟩
    · rename_i some_
      refine ⟨fun over => ?_, fun act can => ?_⟩
      · obtain ⟨move, member⟩ := List.exists_mem_of_ne_nil _ some_
        have := moves_options member
        rw [over] at this; cases this
      · obtain ⟨move, member, rfl⟩ := options_moves can
        exact ends_of_sure (List.all_eq_true.mp sure move member)

theorem mean_one {all : List (Step Mark)} {count : Nat} {work : Work Mark} : mean all (fun _ => 1) count work = 1 := by
  induction count generalizing work with
  | zero => rfl
  | succ count ih =>
    unfold mean
    split
    · rfl
    · rename_i some_
      simp only [ih]
      exact choice_one some_

theorem often_of_sure {all : List (Step Mark)} {right : Page Mark → Bool} {step : Step Mark} : ∀ {count : Nat} {work : Work Mark}
    {steps : List (Step Mark)}, Sure all right count work steps = true → step ∈ steps →
      1 ≤ mean all (fun way => (way.countP (·.step = step) : Nat)) count work
  | 0, _, _, sure, _ => by cases sure
  | count + 1, work, steps, sure, member => by
    unfold Sure at sure
    split at sure
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at sure
      rw [sure.1.2] at member; cases member
    · rename_i now some_
      unfold mean
      split
      · rename_i none_; exact absurd none_ some_
      · rename_i now' _
        refine choice_one (now := moves all work) some_ ▸ choice_le fun move there => ?_
        have sure := List.all_eq_true.mp sure move there
        by_cases same : move.step = step
        · refine mean_one (all := all) (count := count) (work := work.after move.act) ▸ mean_mono _ _ _ _ fun way _ => ?_
          rw [List.countP_cons, ite_eq_left (by simpa using same)]; exact_mod_cast Nat.le_add_left 1 _
        · refine Rat.le_trans (often_of_sure sure (List.mem_filter.mpr ⟨member, by simpa using Ne.symm same⟩)) (mean_mono _ _ _ _ fun way _ => ?_)
          simp [same]

/-- When the work is always over in time, and always over with a right answer, the learner always answers. -/
theorem ends_of_over {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark}, OverWithin all count work →
    (∀ last, Reaches all work last → options all last = [] → right last.page) → EndsRight all right count work
  | 0, _, over, ends => ⟨over, ends _ .refl over⟩
  | _ + 1, _, over, ends => ⟨ends _ .refl, fun act can => ends_of_over (over act can) fun last reaches => ends last (.step can reaches)⟩

theorem right_of_ends {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work last : Work Mark}, EndsRight all right count work →
    Reaches all work last → options all last = [] → right last.page
  | 0, _, _, ends, reaches, over => by
    cases reaches with
    | refl => exact ends.2
    | step can _ => rw [ends.1] at can; cases can
  | _ + 1, _, _, ends, reaches, over => by
    cases reaches with
    | refl => exact ends.1 over
    | step can rest => exact right_of_ends (ends.2 _ can) rest over

theorem no_moves {all : List (Step Mark)} {work : Work Mark} (over : options all work = []) : moves all work = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ member => by have := moves_options member; rw [over] at this; cases this

/-- Once the work is sure to be over, allowing more steps changes nothing. -/
theorem mean_more {all : List (Step Mark)} {right : Page Mark → Bool} (value : List (Move Mark) → Rat) (more : Nat) : ∀ {count : Nat} {work : Work Mark},
    EndsRight all right count work → mean all value (count + more) work = mean all value count work
  | 0, work, ends => by
    cases more with
    | zero => rfl
    | succ more => simp only [mean, no_moves ends.1]
  | count + 1, work, ends => by
    rw [show count + 1 + more = (count + more) + 1 by omega]
    unfold mean
    split
    · rfl
    · refine choice_congr fun move member => ?_
      exact mean_more _ more (ends.2 _ (moves_options member))

theorem mean_same {all : List (Step Mark)} {right : Page Mark → Bool} (value : List (Move Mark) → Rat) {one other : Nat} {work : Work Mark}
    (first : EndsRight all right one work) (second : EndsRight all right other work) : mean all value one work = mean all value other work := by
  rw [← mean_more value other first, ← mean_more value one second, Nat.add_comm]

/-- A question that is sure to be answered takes one amount of work. -/
theorem answers_iff {known new : List (Step Mark)} {question : Question} {count : Nat} (most : Rat)
    (ends : EndsRight (known ++ new) (subject.right question) count (subject.start question)) : Answers subject known new question most ↔
      mean (known ++ new) (fun way => (total (known ++ new) new (subject.start question) way : Nat)) count (subject.start question) ≤ most :=
  ⟨fun ⟨_, other, enough⟩ => mean_same _ ends other ▸ enough, fun enough => ⟨count, ends, enough⟩⟩

/-- This question practises each of these steps, for at most this much work. -/
structure Exercise (known new : List (Step Mark)) (count : Nat) (question : Question) (steps : List (Step Mark)) (most : Rat) : Prop where
  ends : EndsRight (known ++ new) (subject.right question) count (subject.start question)
  often : ∀ step ∈ steps, 1 ≤ mean (known ++ new) (fun way => (way.countP (·.step = step) : Nat)) count (subject.start question)
  work : mean (known ++ new) (fun way => (total (known ++ new) new (subject.start question) way : Nat)) count (subject.start question) ≤ most

omit [DecidableEq Mark] in
/-- At the start, the page has only marks from this list. -/
theorem stays_start {question : Question} {final : Page Mark} (start : ∀ mark ∈ subject.page question, mark ∈ final) :
    Stays (subject.page question) final (subject.start question) := by
  refine ⟨fun _ _ here => here, fun place mark here => ?_⟩
  simp only [Subject.start, Page.at, Option.map_eq_some_iff] at here
  obtain ⟨other, found, same⟩ := here
  have at_ := List.find?_some found
  have := start other (List.mem_of_find?_eq_some found)
  simp only [decide_eq_true_eq] at at_
  subst at_ same
  exact this

/-- It is enough to look at the steps that can come up. -/
theorem Exercise.of {known new few fresh steps : List (Step Mark)} {question : Question} {final : Page Mark} {count : Nat} {most : Rat}
    (closed : Closed (known ++ new) (subject.page question) final)
    (start : ∀ mark ∈ subject.page question, mark ∈ final)
    (few_ : (known ++ new).filter (·.canCome (subject.page question) final) = few)
    (fresh_ : new.filter (·.canCome (subject.page question) final) = fresh)
    (sure : Sure few (subject.right question) count (subject.start question) steps = true)
    (work : mean few (fun way => (total few fresh (subject.start question) way : Nat)) count (subject.start question) ≤ most) :
    Exercise subject known new count question steps most := by
  have inside := stays_start subject start
  subst few_ fresh_
  exact ⟨(ends_within closed _ _ inside).mpr (ends_of_sure sure), fun step member => by rw [mean_within closed _ _ _ inside]; exact often_of_sure sure member,
    by rw [work_within closed _ inside]; exact work⟩

/-- Exercises that practise every new step between them show how much work is enough. -/
theorem Learnable.of {known new : List (Step Mark)} {count : Nat} (plan : List (Question × List (Step Mark) × Rat))
    (each : ∀ part ∈ plan, Exercise subject known new count part.1 part.2.1 part.2.2) (covers : ∀ step ∈ new, ∃ part ∈ plan, step ∈ part.2.1) :
    Learnable subject known new (plan.map (·.2.2)).sum := by
  refine ⟨plan.map (·.1), count, fun question member => ?_, fun step member => ?_, ?_⟩
  · obtain ⟨part, there, rfl⟩ := List.mem_map.mp member
    exact (each part there).ends
  · obtain ⟨part, there, practised⟩ := covers step member
    have once := (each part there).often step practised
    have none_ : ∀ question, 0 ≤ mean (known ++ new) (fun way => ((way.countP (·.step = step) : Nat) : Rat)) count (subject.start question) := fun question =>
      mean_zero (all := known ++ new) count (subject.start question) ▸ mean_mono _ _ _ _ fun way _ => by exact_mod_cast Nat.zero_le _
    clear each covers
    induction plan with
    | nil => cases there
    | cons first rest ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have others : ∀ questions : List Question, 0 ≤ (questions.map fun question =>
          mean (known ++ new) (fun way => ((way.countP (·.step = step) : Nat) : Rat)) count (subject.start question)).sum := by
        intro questions; induction questions with
        | nil => exact Rat.le_refl
        | cons question _ ih => simp only [List.map_cons, List.sum_cons]; have := none_ question; grind
      rcases List.mem_cons.mp there with rfl | there
      · have := others (rest.map (·.1)); grind
      · have := ih there; have := none_ first.1; grind
  · rw [List.map_map]
    exact sum_le_sum _ _ _ fun part there => (each part there).work

#print axioms Learnable.least
#print axioms Exercise.of
#print axioms Learnable.of
end Ink
