import Comparing
import Filling

/-! Draft: limits for the learning cost and the load of a skill whose questions are only filled in, without going through every order in
which the learner can work.

In such a question each place is written by one known step, whatever the learner does first. So the places tell which steps are taken. What
has to be written before a step can be used gives a lower limit for its cost, and everything that is written gives an upper limit. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Ink

variable {Mark Question : Type} [DecidableEq Mark]

/-! Skills that only have rules. Nothing is limited, so the learner may do whatever the rules offer. -/

omit [DecidableEq Mark] in
theorem steps_append {one other : List (Step Mark)} : steps (one ++ other) = steps one ++ steps other := List.map_append

omit [DecidableEq Mark] in
theorem mem_steps {all : List (Step Mark)} {step : Step Mark} : .step step ∈ steps all ↔ step ∈ all := by simp [steps]

omit [DecidableEq Mark] in
theorem limits_steps {all : List (Step Mark)} : limits (steps all) = [] := by simp [limits, steps, List.filterMap_map, Function.comp_def]

theorem choices_steps {all : List (Step Mark)} {work : Work Mark} : choices (steps all) work = (moves all work).eraseDups := by
  simp only [choices, rules_steps, limits_steps, List.any_nil, Bool.not_false, List.filter_eq_self.mpr fun _ _ => rfl]

theorem moves_of {all : List (Step Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices (steps all) work) : move ∈ moves all work :=
  List.mem_eraseDups.mp (choices_steps (all := all) (work := work) ▸ can)

theorem eraseDups_map {Item Other : Type} [DecidableEq Item] [DecidableEq Other] {value : Item → Other} (apart : ∀ one other, value one = value other → one = other) :
    ∀ items : List Item, (items.map value).eraseDups = items.eraseDups.map value
  | [] => by simp
  | first :: rest => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map, ← eraseDups_map apart]
    congr 3
    refine List.filter_congr fun item _ => ?_
    by_cases same : item = first
    · simp [same]
    · have other : value item ≠ value first := fun here => same (apart _ _ here)
      simp [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr other]
termination_by items => items.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

omit [DecidableEq Mark] in
theorem steps_apart (one other : Step Mark) (same : Entry.step one = .step other) : one = other := Entry.step.inj same

/-- The rules of a skill that aren't known yet. -/
def untaught (known skill : List (Step Mark)) : List (Step Mark) := (skill.filter (· ∉ known)).eraseDups

theorem fresh_steps {known skill : List (Step Mark)} : fresh (steps known) (steps skill) = steps (untaught known skill) := by
  unfold fresh untaught steps
  rw [List.filter_map, eraseDups_map steps_apart]
  exact congrArg (fun items => (List.eraseDups items).map Entry.step) (List.filter_congr fun step _ => by
    simp only [Function.comp, decide_eq_decide]; exact not_congr mem_steps)

theorem mem_untaught {known skill : List (Step Mark)} {step : Step Mark} : step ∈ untaught known skill ↔ step ∈ skill ∧ step ∉ known := by
  simp [untaught]

/-- What the learner has to look at for a rule, and what the rule costs at the very least. -/
def Step.parts (step : Step Mark) : Nat := step.sees.length + step.recalls.length
def Step.least (step : Step Mark) : Nat := step.parts + step.parts * (step.parts + 1) / 2

/-- Moments that a step takes while others wait for it. -/
def waits (new : List (Step Mark)) (step : Step Mark) : Nat := if step ∈ new then 1 + step.parts else 1

/-- What comes up on the way, and what is in the learner's head then. -/
abbrev events (all new : List (Step Mark)) (work : Work Mark) (way : List (Move Mark)) : List (Moment Mark) := timeline (steps all) (steps new) [] work way

theorem noticed_steps {all new : List (Step Mark)} {seen : List (Entry Mark)} {work : Work Mark} : noticed (steps all) (steps new) seen work = [] := by
  refine List.filter_eq_nil_iff.mpr fun entry member => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  simp [Entry.stopsSome]

theorem busy_steps {all new : List (Step Mark)} {work : Work Mark} {move : Move Mark} :
    busy (steps all) (steps new) work move = 1 + work.mind.length + ruledOut all work move.act := by
  unfold busy ruledOut
  rw [rules_steps, limits_steps]
  refine congrArg (fun items => 1 + work.mind.length + List.length items) (List.filter_congr fun act can => ?_)
  obtain ⟨other, there, same⟩ := options_moves can
  have : (moves all work).any (fun other => other.act = act && ([] : List (Limit Mark)).all fun limit => .limit limit ∈ steps new || !limit.stops work other) = true :=
    List.any_eq_true.mpr ⟨other, there, by simp [same]⟩
  have gone : (∀ other ∈ choices (steps all) (work.after move.act), other.act ≠ act) ↔ act ∉ options all (work.after move.act) := by
    constructor
    · intro none_ can
      obtain ⟨other, there, same⟩ := options_moves can
      exact none_ other (by rw [choices_steps]; exact List.mem_eraseDups.mpr there) same
    · intro none_ other there same
      exact none_ (same ▸ moves_options (moves_of there))
  simp only [this, gone, and_true]

theorem events_nil {all new : List (Step Mark)} {work : Work Mark} : events all new work [] = [] := by simp [events, timeline, notice, noticed_steps]

theorem events_cons {all new : List (Step Mark)} {work : Work Mark} {move : Move Mark} {later : List (Move Mark)} : events all new work (move :: later) =
    ⟨.step move.step, 1 + work.mind.length + ruledOut all work move.act, []⟩ :: events all new (work.after move.act) later := by
  simp only [events, timeline, noticed_steps, notice, busy_steps, List.map_nil, List.nil_append]

theorem events_steps {all new : List (Step Mark)} : ∀ {way : List (Move Mark)} {work : Work Mark}, (events all new work way).map (·.entry) = steps (way.map (·.step))
  | [], _ => by rw [events_nil]; rfl
  | move :: later, work => by rw [events_cons, List.map_cons, events_steps]; rfl

theorem events_any {all new : List (Step Mark)} {step : Step Mark} {way : List (Move Mark)} {work : Work Mark} :
    (events all new work way).any (·.entry = .step step) = way.any (·.step = step) := by
  rw [show (events all new work way).any (·.entry = .step step) = ((events all new work way).map (·.entry)).any (· = .step step) by rw [List.any_map]; rfl, events_steps]
  simp only [steps, List.map_map, List.any_map]
  exact congrArg (way.any ·) (funext fun move => by simp)

theorem charge_nil {all new : List (Step Mark)} {step : Step Mark} {work : Work Mark} : charge (steps new) (.step step) (events all new work []) = 0 := by rw [events_nil]; rfl

theorem charge_cons {all new : List (Step Mark)} {step : Step Mark} {work : Work Mark} {move : Move Mark} {later : List (Move Mark)} :
    charge (steps new) (.step step) (events all new work (move :: later)) =
      (if move.step = step then step.parts * (1 + work.mind.length + ruledOut all work move.act) + step.parts * (step.parts + 1) / 2
        else if later.any (·.step = step) then waits new move.step else 0) + charge (steps new) (.step step) (events all new (work.after move.act) later) := by
  rw [events_cons, charge, events_any]
  simp only [mem_steps, Entry.step.injEq, List.not_mem_nil, not_false_eq_true, true_and]
  rfl

theorem peak_cons {all new : List (Step Mark)} {work : Work Mark} {move : Move Mark} {later : List (Move Mark)} :
    peak (steps new) (events all new work (move :: later)) =
      max (1 + work.mind.length + ruledOut all work move.act + (if move.step ∈ new then move.step.parts else 0) +
        ((later.map (·.step)).filter fun other => other ∈ new ∧ other ≠ move.step).eraseDups.length) (peak (steps new) (events all new (work.after move.act) later)) := by
  have same : pending (steps new) (.step move.step) ([] ++ (events all new (work.after move.act) later).map (·.entry)) =
      ((later.map (·.step)).filter fun other => other ∈ new ∧ other ≠ move.step).eraseDups.length := by
    rw [pending, List.nil_append, events_steps, show steps (later.map (·.step)) = (later.map (·.step)).map Entry.step from rfl, List.filter_map, eraseDups_map steps_apart, List.length_map]
    exact congrArg (fun items => (List.eraseDups items).length) (List.filter_congr fun step _ => by simp [mem_steps])
  rw [events_cons, peak, same]
  simp only [mem_steps]
  rfl

theorem comes_steps {all : List (Step Mark)} {step : Step Mark} : ∀ {way : List (Move Mark)} {work : Work Mark},
    comes (steps all) (.step step) work way = way.any (·.step = step)
  | [], _ => rfl
  | move :: later, work => by simp [comes, Entry.stopsSome, comes_steps (way := later)]

/-! Ways of working that go on until nothing is left to do. -/

inductive Full (all : List (Step Mark)) : Work Mark → List (Move Mark) → Prop where
  | over {work} (done : options all work = []) : Full all work []
  | step {work move later} (can : move ∈ moves all work) (rest : Full all (work.after move.act) later) : Full all work (move :: later)

theorem Full.way {all : List (Step Mark)} {work : Work Mark} {way : List (Move Mark)} (full : Full all work way) : Way (steps all) work way := by
  induction full with
  | over => trivial
  | step can _ ih => exact ⟨by rw [choices_steps]; exact List.mem_eraseDups.mpr can, ih⟩

theorem full_of_ways {all : List (Step Mark)} {right : Page Mark → Bool} : ∀ {count : Nat} {work : Work Mark} {way : List (Move Mark) × Rat},
    EndsRight (steps all) right count work → way ∈ ways (steps all) count work → Full all work way.1
  | 0, _, _, ends, member => by
    simp only [ways, List.mem_singleton] at member; subst member; exact .over (choices_nil.mp ends.1)
  | count + 1, work, way, ends, member => by
    unfold ways at member
    split at member
    · rename_i none_
      simp only [List.mem_singleton] at member; subst member; exact .over (choices_nil.mp none_)
    · obtain ⟨move, there, member⟩ := List.mem_flatMap.mp member
      obtain ⟨later, here, rfl⟩ := List.mem_map.mp member
      exact .step (moves_of there) (full_of_ways (ends.2 _ there) here)

/-! The places say which steps are taken. -/

/-- The place that a move fills. -/
def Move.site (move : Move Mark) : Site := match move.act.done with
  | .written site _ => site
  | .held _ => move.place

/-- Whatever the learner chooses, each place is filled by this step. -/
def Written (all : List (Step Mark)) (page : Page Mark) (finished : Site → Option Mark) (writer : Site → Step Mark) : Prop :=
  ∀ now, Midway page now finished → ∀ move ∈ moves all ⟨now, []⟩, move.step = writer move.site

/-- What is on the page was there from the start, or its step has been taken: there is a place where the step would write it, and where
every mark that the step looks for is on the page. -/
def Grounded (page : Page Mark) (writer : Site → Step Mark) (now : Page Mark) : Prop :=
  ∀ site, now.at site ≠ none → page.at site ≠ none ∨ ∃ place sees target mark, writer site = see sees target mark ∧ shift place target = site ∧
    ∀ look ∈ sees, look.2 ≠ none → now.at (shift place look.1) ≠ none

/-- The most that taking this step can add to the cost of a step. -/
def adds (new : List (Step Mark)) (step : Step Mark) : Nat := if step ∈ new then max (1 + step.parts) step.least else 1

section Filled

variable {all new : List (Step Mark)} {page : Page Mark} {finished : Site → Option Mark} {places : List Site} {writer : Site → Step Mark}
  (completes : Completes all page finished places) (written : Written all page finished writer)
include completes written

theorem next {now : Page Mark} (midway : Midway page now finished) {move : Move Mark} (can : move ∈ moves all ⟨now, []⟩) :
    ruledOut all ⟨now, []⟩ move.act = 0 ∧ move.site ∈ places ∧ now.at move.site = none ∧ move.step = writer move.site ∧ move.step ∈ all ∧
      ∃ mark, Work.after ⟨now, []⟩ move.act = ⟨(move.site, mark) :: now, []⟩ ∧ Midway page ((move.site, mark) :: now) finished ∧
      ∃ sees target mark, move.step = see sees target mark ∧ shift move.place target = move.site ∧ sees ≠ [] ∧
        ∀ look ∈ sees, now.at (shift move.place look.1) = look.2 := by
  obtain ⟨none_, site, mark, same, member, blank, _, go⟩ := completes.option midway (moves_options can)
  have at_ : move.site = site := by simp [Move.site, same]
  refine ⟨none_, at_ ▸ member, at_ ▸ blank, written now midway move can, (mem_moves can).1, mark, by rw [same, at_]; simp [Work.after], at_ ▸ go, ?_⟩
  simp only [moves, List.mem_flatMap, List.mem_map] at can
  obtain ⟨step, there, place, _, act, offers, rfl⟩ := can
  obtain ⟨far, first, rest, target, mark', rfl⟩ := completes.seeing _ there
  obtain ⟨seen, _, made⟩ := see_here.mp offers
  exact ⟨_, _, _, rfl, by simp [Move.site, made], by simp, seen⟩

theorem grounded_next {now : Page Mark} (midway : Midway page now finished) (grounded : Grounded page writer now) {move : Move Mark}
    (can : move ∈ moves all ⟨now, []⟩) (mark : Mark) : Grounded page writer ((move.site, mark) :: now) := by
  obtain ⟨_, _, _, writes, _, _, _, _, sees, target, mark', step, there, _, seen⟩ := next completes written midway can
  have stays : ∀ {site : Site}, now.at site ≠ none → Page.at ((move.site, mark) :: now) site ≠ none := by
    intro site here; rw [Page.at_cons]; split <;> simp [here]
  intro site here
  by_cases same : move.site = site
  · subst same
    exact .inr ⟨move.place, sees, target, mark', writes ▸ step, there, fun look member some_ => stays (by rw [seen look member]; exact some_)⟩
  · rw [Page.at_cons, ite_eq_right same] at here
    rcases grounded site here with start | ⟨place, sees, target, mark, writes, there, seen⟩
    · exact .inl start
    · exact .inr ⟨place, sees, target, mark, writes, there, fun look member some_ => stays (seen look member some_)⟩

omit completes written in
theorem grounded_start : Grounded page writer page := fun _ here => .inl here

theorem seeing_least {step : Step Mark} (member : step ∈ all) : 1 + step.parts ≤ step.least := by
  obtain ⟨far, first, rest, target, mark, rfl⟩ := completes.seeing _ member
  simp only [Step.least, Step.parts, see, List.length_map, List.length_cons, List.length_nil, Nat.add_zero]
  have : 2 ≤ (rest.length + 1) * (rest.length + 1 + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (by omega : 2 ≤ rest.length + 1 + 1)
  omega

/-- If all of these places have to be filled before this one can be, then the step that fills it waits for every one of them. -/
theorem charge_waits {use : Site} {before : List Site} (distinct : before.Nodup)
    (first : ∀ now, Midway page now finished → Grounded page writer now → ∀ move ∈ moves all ⟨now, []⟩, move.site = use → ∀ site ∈ before, now.at site ≠ none) :
    ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Grounded page writer now → Way (steps all) ⟨now, []⟩ way →
      (∃ move ∈ way, move.site = use) →
      (writer use).least + Completes.left before (fun site => waits new (writer site)) now ≤ charge (steps new) (.step (writer use)) (events all new ⟨now, []⟩ way)
  | [], _, _, _, _, used => by obtain ⟨_, member, _⟩ := used; cases member
  | move :: later, now, midway, grounded, can, used => by
    have can_ := moves_of can.1
    obtain ⟨_, _, blank, writes, there, mark, after_, go, _⟩ := next completes written midway can_
    have own : (writer use).least ≤ (writer use).parts * (1 + (⟨now, []⟩ : Work Mark).mind.length + ruledOut all ⟨now, []⟩ move.act) + (writer use).parts * ((writer use).parts + 1) / 2 := by
      have : (writer use).parts * 1 ≤ (writer use).parts * (1 + (⟨now, []⟩ : Work Mark).mind.length + ruledOut all ⟨now, []⟩ move.act) := Nat.mul_le_mul_left _ (by omega)
      unfold Step.least; omega
    by_cases here : move.site = use
    · have done : Completes.left before (fun site => waits new (writer site)) now = 0 := by
        have : (before.filter fun site => now.at site = none) = [] := List.filter_eq_nil_iff.mpr fun site member => by
          simpa using first now midway grounded move can_ here site member
        simp [Completes.left, this]
      rw [charge_cons, ite_eq_left (by rw [writes, here]), done]; omega
    · have used' : ∃ move ∈ later, move.site = use := by
        obtain ⟨other, member, same⟩ := used
        rcases List.mem_cons.mp member with rfl | member
        · exact absurd same here
        · exact ⟨other, member, same⟩
      have way_ := can.2; rw [after_] at way_
      have rest := charge_waits distinct first go (grounded_next completes written midway grounded can_ mark) way_ used'
      have uses : later.any (·.step = writer use) = true := by
        obtain ⟨other, member, same⟩ := used'
        have : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Way (steps all) ⟨now, []⟩ way → ∀ move ∈ way, move.step = writer move.site := by
          intro way
          induction way with
          | nil => intro _ _ _ _ member; cases member
          | cons first rest ih =>
            intro now midway can move member
            obtain ⟨_, _, _, writes, _, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
            rcases List.mem_cons.mp member with rfl | member
            · exact writes
            · exact ih go (after_ ▸ can.2) move member
        exact List.any_eq_true.mpr ⟨other, member, by simpa [same] using this go way_ other member⟩
      have less : Completes.left before (fun site => waits new (writer site)) now ≤
          waits new move.step + Completes.left before (fun site => waits new (writer site)) ((move.site, mark) :: now) := by
        by_cases member : move.site ∈ before
        · have := Completes.left_after distinct (fun site => waits new (writer site)) (mark := mark) member blank
          rw [writes]; omega
        · have : (before.filter fun other => Page.at ((move.site, mark) :: now) other = none) = before.filter fun other => now.at other = none :=
            List.filter_congr fun other inside => by rw [Page.at_cons, ite_eq_right (by rintro rfl; exact member inside)]
          simp only [Completes.left, this]; omega
      rw [charge_cons, after_]
      split
      · rename_i same
        have := seeing_least completes written there
        have : waits new move.step ≤ (writer use).least := by unfold waits; rw [← same]; split <;> omega
        omega
      · omega

theorem charge_adds {step : Step Mark} (fresh_ : step ∈ new) : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Way (steps all) ⟨now, []⟩ way →
    charge (steps new) (.step step) (events all new ⟨now, []⟩ way) ≤ Completes.left places (fun site => adds new (writer site)) now
  | [], _, _, _ => by rw [charge_nil]; exact Nat.zero_le _
  | move :: later, now, midway, can => by
    obtain ⟨none_, member, blank, writes, there, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
    have rest := charge_adds fresh_ go (after_ ▸ can.2)
    have := Completes.left_after completes.distinct (fun site => adds new (writer site)) (mark := mark) member blank
    rw [charge_cons, after_, ← this]
    refine Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add rest ?_)
    rw [← writes]
    split
    · rename_i same
      rw [same, adds, ite_eq_left fresh_, none_]
      simp only [List.length_nil, Nat.add_zero, Nat.mul_one]
      exact Nat.le_max_right _ _
    · split
      · unfold waits adds; split <;> omega
      · exact Nat.zero_le _

/-- Each move fills a place that is still blank, with the step for that place. -/
theorem fills_blank : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Way (steps all) ⟨now, []⟩ way →
    ∀ move ∈ way, move.site ∈ places ∧ move.step = writer move.site ∧ now.at move.site = none
  | [], _, _, _, _, member => by cases member
  | first :: rest, now, midway, can, move, member => by
    obtain ⟨_, there, blank, writes, _, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨there, writes, blank⟩
    · obtain ⟨due, writes, blank⟩ := fills_blank go (after_ ▸ can.2) move member
      refine ⟨due, writes, ?_⟩
      rw [Page.at_cons] at blank; split at blank
      · cases blank
      · exact blank

theorem fills_only {way : List (Move Mark)} {now : Page Mark} (midway : Midway page now finished) (can : Way (steps all) ⟨now, []⟩ way) :
    ∀ move ∈ way, move.site ∈ places ∧ move.step = writer move.site := fun move member =>
  have ⟨due, writes, _⟩ := fills_blank completes written midway can move member; ⟨due, writes⟩

/-- What the steps cost that can come before this one. Those that have to come after it cost nothing. -/
theorem charge_before {use : Site} {after : List Site} (single : ∀ site ∈ places, writer site = writer use → site = use)
    (late : ∀ now, Midway page now finished → Grounded page writer now → ∀ site ∈ after, now.at site ≠ none → now.at use ≠ none) :
    ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Grounded page writer now → Way (steps all) ⟨now, []⟩ way →
      charge (steps new) (.step (writer use)) (events all new ⟨now, []⟩ way) ≤
        (writer use).least + Completes.left (places.filter fun site => site ≠ use ∧ site ∉ after) (fun site => waits new (writer site)) now
  | [], _, _, _, _ => by rw [charge_nil]; exact Nat.zero_le _
  | move :: later, now, midway, grounded, can => by
    obtain ⟨none_, member, blank, writes, there, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
    have ground := grounded_next completes written midway grounded (moves_of can.1) mark
    have way_ := can.2; rw [after_] at way_
    by_cases more : later.any (·.step = writer use) = true
    · obtain ⟨other, there', same⟩ := List.any_eq_true.mp more
      obtain ⟨due, writes', empty⟩ := fills_blank completes written go way_ other there'
      have goes : other.site = use := single _ due (by rw [← writes']; simpa using same)
      rw [goes, Page.at_cons] at empty
      have apart : move.site ≠ use := fun same => by rw [ite_eq_left same] at empty; cases empty
      rw [ite_eq_right apart] at empty
      have before : move.site ∈ places.filter fun site => site ≠ use ∧ site ∉ after := by
        refine List.mem_filter.mpr ⟨member, by
          simp only [decide_eq_true_eq]
          refine ⟨apart, fun inside => ?_⟩
          have := late _ go ground _ inside (by rw [Page.at_cons, ite_eq_left rfl]; simp)
          rw [Page.at_cons, ite_eq_right apart] at this; exact this empty⟩
      have rest := charge_before single late go ground way_
      have := Completes.left_after (completes.distinct.filter fun site => site ≠ use ∧ site ∉ after) (fun site => waits new (writer site)) (mark := mark) before blank
      rw [charge_cons, after_, ite_eq_right (by rw [writes]; exact fun same => apart (single _ member same)), ite_eq_left more, writes]
      omega
    · rw [charge_cons, after_, charge_none (by rw [events_any]; simpa using more), ite_eq_right more, none_]
      split
      · unfold Step.least; simp only [List.length_nil]; omega
      · omega

omit completes written in
theorem length_eraseDups_le {Item : Type} [DecidableEq Item] : ∀ items : List Item, items.eraseDups.length ≤ items.length
  | [] => by simp
  | first :: rest => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (length_eraseDups_le _) (List.length_filter_le _ _))
termination_by items => items.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- How many places are still to be filled by a new step. -/
theorem new_left : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Way (steps all) ⟨now, []⟩ way →
    ((way.map (·.step)).filter (· ∈ new)).length ≤ Completes.left places (fun site => if writer site ∈ new then 1 else 0) now
  | [], _, _, _ => Nat.zero_le _
  | move :: later, now, midway, can => by
    obtain ⟨_, member, blank, writes, _, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
    have rest := new_left go (after_ ▸ can.2)
    have := Completes.left_after completes.distinct (fun site => if writer site ∈ new then 1 else 0) (mark := mark) member blank
    rw [List.map_cons, List.filter_cons, writes]
    simp only [decide_eq_true_eq] at *
    split <;> simp_all <;> omega

theorem peak_adds {most : Nat} (small : ∀ step ∈ all, step.parts ≤ 2) : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished →
    Way (steps all) ⟨now, []⟩ way → Completes.left places (fun site => if writer site ∈ new then 1 else 0) now ≤ most → peak (steps new) (events all new ⟨now, []⟩ way) ≤ most + 2
  | [], _, _, _, _ => by rw [events_nil]; exact Nat.zero_le _
  | move :: later, now, midway, can, few => by
    obtain ⟨none_, member, blank, writes, there, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
    have way_ := can.2; rw [after_] at way_
    have drop := Completes.left_after completes.distinct (fun site => if writer site ∈ new then 1 else 0) (mark := mark) member blank
    rw [← writes] at drop
    have rest := peak_adds (most := most) small go way_ (by omega)
    have still : ((later.map (·.step)).filter fun other => other ∈ new ∧ other ≠ move.step).eraseDups.length ≤ Completes.left places (fun site => if writer site ∈ new then 1 else 0) ((move.site, mark) :: now) := by
      refine Nat.le_trans (length_eraseDups_le _) (Nat.le_trans ?_ (new_left completes written go way_))
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left fun _ _ both => by simp only [decide_eq_true_eq] at both ⊢; exact both.1
    have := small _ there
    rw [peak_cons, after_]
    refine Nat.max_le.mpr ⟨?_, rest⟩
    rw [none_]
    simp only [List.length_nil]
    by_cases fresh_ : move.step ∈ new
    · rw [ite_eq_left fresh_] at drop ⊢; omega
    · rw [ite_eq_right fresh_] at drop ⊢; omega

/-- Every place that has to be filled is filled at some point. -/
theorem filled {site : Site} (due : site ∈ places) : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished →
    now.at site = none → Full all ⟨now, []⟩ way → ∃ move ∈ way, move.site = site ∧ move.step = writer site
  | [], now, midway, empty, .over done => absurd empty ((completes.over_iff midway).mp done site due)
  | move :: way, now, midway, empty, .step can rest => by
    obtain ⟨_, _, _, writes, _, mark, after_, go, _⟩ := next completes written midway can
    by_cases same : move.site = site
    · exact ⟨move, List.mem_cons_self, same, same ▸ writes⟩
    · obtain ⟨other, inside, found⟩ := filled due go (by rw [Page.at_cons, ite_eq_right same]; exact empty) (after_ ▸ rest)
      exact ⟨other, List.mem_cons_of_mem _ inside, found⟩

end Filled

section Consequences

variable {all new : List (Step Mark)} {page : Page Mark} {finished : Site → Option Mark} {places : List Site} {writer : Site → Step Mark}

/-- The same, when it is known what has to be on the page once this place is filled. -/
theorem charge_after {use : Site} {before : List Site} (completes : Completes all page finished places) (written : Written all page finished writer)
    (distinct : before.Nodup) (apart : use ∉ before)
    (first : ∀ now, Midway page now finished → Grounded page writer now → now.at use ≠ none → ∀ site ∈ before, now.at site ≠ none)
    (blank : ∀ site ∈ before, page.at site = none) {way : List (Move Mark)} (can : Way (steps all) ⟨page, []⟩ way) (used : ∃ move ∈ way, move.site = use) :
    (writer use).least + (before.map fun site => waits new (writer site)).sum ≤ charge (steps new) (.step (writer use)) (events all new ⟨page, []⟩ way) := by
  have := charge_waits (new := new) completes written distinct (fun now midway grounded move can same site member => by
    obtain ⟨_, _, _, _, _, mark, _, go, _⟩ := next completes written midway can
    have := first _ go (grounded_next completes written midway grounded can mark) (by rw [Page.at_cons, ite_eq_left same]; simp) site member
    rwa [Page.at_cons, ite_eq_right (by rintro rfl; exact apart (same ▸ member))] at this)
    completes.begin grounded_start can used
  rwa [Completes.left, List.filter_eq_self.mpr fun site member => by simpa using blank site member] at this

/-- Skills that lack only steps that never come up fill the page as well. -/
theorem Completes.only (completes : Completes all page finished places) (written : Written all page finished writer) {some_ : List (Step Mark)}
    (sub : ∀ step ∈ some_, step ∈ all) (enough : ∀ site ∈ places, writer site ∈ some_) : Completes some_ page finished places := by
  refine ⟨fun step member => completes.seeing step (sub step member), fun sees target mark member => completes.right _ _ _ (sub _ member), completes.start,
    completes.distinct, completes.listed, fun now midway ⟨site, member, empty⟩ => ?_⟩
  have open_ : options all ⟨now, []⟩ ≠ [] := fun none_ => (completes.over_iff midway).mp none_ site member empty
  obtain ⟨act, can⟩ := List.exists_mem_of_ne_nil _ open_
  obtain ⟨move, can, _⟩ := options_moves can
  obtain ⟨_, there, blank, writes, _, _, _, _, sees, target, mark, step, at_, _, seen⟩ := next completes written midway can
  exact ⟨sees, target, mark, move.place, by rw [← step, writes]; exact enough _ there, seen, by rw [at_]; exact blank⟩

theorem Written.only (written : Written all page finished writer) {some_ : List (Step Mark)} (sub : ∀ step ∈ some_, step ∈ all) :
    Written some_ page finished writer := fun now midway move can => written now midway move (by
  simp only [moves, List.mem_flatMap] at can ⊢
  obtain ⟨step, member, rest⟩ := can
  exact ⟨step, sub step member, rest⟩)

/-! Steps that never come up change nothing. -/

theorem options_of_moves (all : List (Step Mark)) (work : Work Mark) : options all work = ((moves all work).map (·.act)).eraseDups := by
  simp only [options, moves, Step.acts, List.map_flatMap, List.map_map]
  congr 1
  refine congrArg (fun value => List.flatMap value all) (funext fun step => congrArg (fun value => List.flatMap value _) (funext fun place => ?_))
  exact (List.map_id _).symm

section Same

variable {one other : List (Step Mark)} (completes : Completes one page finished places) (written : Written one page finished writer)
  (same : ∀ now, Midway page now finished → moves one ⟨now, []⟩ = moves other ⟨now, []⟩)
include completes written same

theorem ways_agree : ∀ (count : Nat) {now : Page Mark}, Midway page now finished → ways (steps one) count ⟨now, []⟩ = ways (steps other) count ⟨now, []⟩
  | 0, _, _ => rfl
  | count + 1, now, midway => by
    have agree : choices (steps one) ⟨now, []⟩ = choices (steps other) ⟨now, []⟩ := by rw [choices_steps, choices_steps, same now midway]
    unfold ways
    rw [← agree]
    split
    · rfl
    · refine congrArg List.flatten (List.map_congr_left fun move can => ?_)
      obtain ⟨_, _, _, _, _, mark, after_, go, _⟩ := next completes written midway (moves_of can)
      rw [after_, ways_agree count go]

theorem events_agree : ∀ {way : List (Move Mark)} {now : Page Mark}, Midway page now finished → Way (steps one) ⟨now, []⟩ way →
    events one new ⟨now, []⟩ way = events other new ⟨now, []⟩ way
  | [], _, _, _ => by rw [events_nil, events_nil]
  | move :: later, now, midway, can => by
    obtain ⟨_, _, _, _, _, mark, after_, go, _⟩ := next completes written midway (moves_of can.1)
    have out : ruledOut one ⟨now, []⟩ move.act = ruledOut other ⟨now, []⟩ move.act := by
      rw [ruledOut, ruledOut, after_]; simp only [options_of_moves, same _ midway, same _ go]
    rw [events_cons, events_cons, out, after_, events_agree go (after_ ▸ can.2)]

end Same

end Consequences

/-! Limits for a skill. -/

variable (subject : Subject Mark Question)

/-- A step that fills one of the places comes up. -/
theorem comes_up {all : List (Step Mark)} {count : Nat} {question : Question} {finished : Site → Option Mark} {places : List Site}
    {writer : Site → Step Mark} (completes : Completes all (subject.page question) finished places) (written : Written all (subject.page question) finished writer)
    (ends : EndsRight (steps all) (subject.right question) count (subject.start question)) {site : Site} (due : site ∈ places) :
    waysWith subject (steps all) (.step (writer site)) count question ≠ [] := by
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ (ways_some (all := steps all) (count := count) (work := subject.start question))
  obtain ⟨move, moved, _, same⟩ := filled completes written due completes.begin ((completes.listed site).mp due).1 (full_of_ways ends here)
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨here, by rw [comes_steps]; exact List.any_eq_true.mpr ⟨move, moved, by simpa using same⟩⟩)

theorem Masters.of_filled {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} {finished : Question → Site → Option Mark}
    {places : Question → List Site} {writer : Question → Site → Step Mark} (fair : ∀ pair ∈ weights, 0 < pair.2)
    (completes : ∀ pair ∈ weights, Completes (known ++ skill) (subject.page pair.1) (finished pair.1) (places pair.1))
    (written : ∀ pair ∈ weights, Written (known ++ skill) (subject.page pair.1) (finished pair.1) (writer pair.1))
    (right : ∀ pair ∈ weights, ∀ page : Page Mark, page.at = finished pair.1 → subject.right pair.1 page = true)
    (few : ∀ pair ∈ weights, (places pair.1).length ≤ count)
    (used : ∀ step ∈ skill, ∃ pair ∈ weights, ∃ site ∈ places pair.1, writer pair.1 site = step) : Masters subject (steps known) (steps skill) count weights := by
  have ends : ∀ pair ∈ weights, EndsRight (steps (known ++ skill)) (subject.right pair.1) count (subject.start pair.1) := fun pair member =>
    ends_of_over ((completes pair member).over _ _ (completes pair member).begin (by
      rw [(completes pair member).left_all, Completes.ones]; exact few pair member))
      fun last reaches over => right pair member _ ((completes pair member).ends reaches over)
  refine ⟨fair, fun pair member => steps_append ▸ ends pair member, fun entry member => ?_⟩
  obtain ⟨step, there, rfl⟩ := List.mem_map.mp member
  obtain ⟨pair, there, site, due, writes⟩ := used step there
  exact ⟨pair, there, steps_append ▸ writes ▸ comes_up subject (completes pair there) (written pair there) (ends pair there) due⟩

/-- The learning cost is at least the sum of these, when every way of doing a question that uses a new step charges it that much. -/
theorem learning_from {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject (steps known) (steps skill) count weights)
    (least : Step Mark → Nat)
    (more : ∀ pair ∈ weights, ∀ way, Way (steps (known ++ skill)) (subject.start pair.1) way → ∀ step ∈ untaught known skill,
      (∃ move ∈ way, move.step = step) → least step ≤ charge (steps (untaught known skill)) (.step step) (events (known ++ skill) (untaught known skill) (subject.start pair.1) way)) :
    ((((untaught known skill).map least).sum : Nat) : Rat) ≤ learning subject (steps known) (steps skill) count weights := by
  rw [sum_cast, learning, fresh_steps, cost, show (steps (untaught known skill)).map _ = _ from List.map_map ..]
  refine sum_le_sum _ _ _ fun step member => ?_
  obtain ⟨pair, there, uses⟩ := masters.used (.step step) (mem_steps.mpr (mem_untaught.mp member).1)
  dsimp only [Function.comp]
  rw [entryCost, ← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (least step : Rat)]
  refine weighted_le_on (fair_with subject masters.fair) fun pair there => ?_
  rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp there).2) (least step : Rat)]
  refine weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr ?_
  obtain ⟨here, uses⟩ := List.mem_filter.mp here
  rw [← steps_append] at here uses ⊢
  rw [comes_steps] at uses
  obtain ⟨move, moved, same⟩ := List.any_eq_true.mp uses
  exact more pair (List.mem_filter.mp there).1 way.1 (mem_ways here).1 step member ⟨move, moved, by simpa using same⟩

/-- The learning cost is at most this for each new step, when no way of doing a question charges a new step more. -/
theorem learning_le {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject (steps known) (steps skill) count weights) {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way, Way (steps (known ++ skill)) (subject.start pair.1) way → ∀ step ∈ untaught known skill,
      charge (steps (untaught known skill)) (.step step) (events (known ++ skill) (untaught known skill) (subject.start pair.1) way) ≤ most) :
    learning subject (steps known) (steps skill) count weights ≤ (((untaught known skill).length * most : Nat) : Rat) := by
  have := learning_most subject masters (most := most) fun pair member way here entry new => by
    rw [fresh_steps] at new ⊢
    obtain ⟨step, there, rfl⟩ := List.mem_map.mp new
    rw [← steps_append] at here ⊢
    exact less pair member way.1 (mem_ways here).1 step there
  rwa [fresh_steps, show (steps (untaught known skill)).length = _ from List.length_map _] at this

/-- The learning cost is at most the sum of these, when no way of doing a question charges a new step more. -/
theorem learning_upto {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} (masters : Masters subject (steps known) (steps skill) count weights)
    (most : Step Mark → Nat)
    (less : ∀ pair ∈ weights, ∀ way ∈ ways (steps (known ++ skill)) count (subject.start pair.1), ∀ step ∈ untaught known skill,
      charge (steps (untaught known skill)) (.step step) (events (known ++ skill) (untaught known skill) (subject.start pair.1) way.1) ≤ most step) :
    learning subject (steps known) (steps skill) count weights ≤ ((((untaught known skill).map most).sum : Nat) : Rat) := by
  rw [sum_cast, learning, fresh_steps, cost, show (steps (untaught known skill)).map _ = _ from List.map_map ..]
  refine sum_le_sum _ _ _ fun step member => ?_
  obtain ⟨pair, there, uses⟩ := masters.used (.step step) (mem_steps.mpr (mem_untaught.mp member).1)
  dsimp only [Function.comp]
  rw [entryCost, ← weighted_const (fair_with subject masters.fair) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨there, by simpa using uses⟩)) (most step : Rat)]
  refine weighted_le_on (fair_with subject masters.fair) fun pair there => ?_
  rw [← weighted_const (waysWith_fair subject) (by simpa using (List.mem_filter.mp there).2) (most step : Rat)]
  refine weighted_le_on (waysWith_fair subject) fun way here => Rat.natCast_le_natCast.mpr ?_
  have here := (List.mem_filter.mp here).1
  rw [← steps_append] at here ⊢
  exact less pair (List.mem_filter.mp there).1 way here step member

theorem load_le {known skill : List (Step Mark)} {count : Nat} {weights : Weights Question} {most : Nat}
    (less : ∀ pair ∈ weights, ∀ way, Way (steps (known ++ skill)) (subject.start pair.1) way →
      peak (steps (untaught known skill)) (events (known ++ skill) (untaught known skill) (subject.start pair.1) way) ≤ most) :
    load subject (steps known) (steps skill) count weights ≤ most := by
  refine highest_le_of fun value member => ?_
  obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
  refine highest_le_of fun value member => ?_
  obtain ⟨way, here, rfl⟩ := List.mem_map.mp member
  rw [fresh_steps, ← steps_append]
  rw [← steps_append] at here
  exact less pair there way.1 (mem_ways here).1

/-- At the first move, all the other new steps of the question are still to be used. -/
theorem peak_least {all new : List (Step Mark)} {some_ : List (Step Mark)} (distinct : some_.Nodup) (fresh_ : ∀ step ∈ some_, step ∈ new)
    (looks : ∀ step ∈ new, 0 < step.parts) {work : Work Mark} : ∀ {way : List (Move Mark)}, (∀ step ∈ some_, ∃ move ∈ way, move.step = step) → some_ ≠ [] →
      some_.length + 1 ≤ peak (steps new) (events all new work way)
  | [], used, some__ => by
    obtain ⟨step, member⟩ := List.exists_mem_of_ne_nil _ some__
    obtain ⟨_, member, _⟩ := used step member; cases member
  | move :: later, used, _ => by
    have still : (some_.filter (· ≠ move.step)).length ≤
        ((later.map (·.step)).filter fun other => other ∈ new ∧ other ≠ move.step).eraseDups.length := by
      refine List.Nodup.length_le_of_subset (show (some_.filter (· ≠ move.step)).Nodup from distinct.filter _) fun step member => ?_
      obtain ⟨member, other⟩ := List.mem_filter.mp member
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at other
      obtain ⟨use, there, same⟩ := used step member
      rcases List.mem_cons.mp there with rfl | there
      · exact absurd same.symm other
      · rw [List.mem_eraseDups]
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨use, there, same⟩, by simp [fresh_ step member, other]⟩
    have one : some_.length ≤ (some_.filter (· ≠ move.step)).length + if move.step ∈ some_ then 1 else 0 := by
      rw [show (some_.filter (· ≠ move.step)) = some_.erase move.step from (distinct.erase_eq_filter _ ▸ rfl), List.length_erase]
      split <;> omega
    rw [peak_cons]
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    by_cases mine : move.step ∈ some_
    · have := looks _ (fresh_ _ mine)
      rw [ite_eq_left (fresh_ _ mine)]; rw [ite_eq_left mine] at one; omega
    · rw [ite_eq_right mine] at one; omega

theorem flatMap_keep {Item Other : Type} (keep : Item → Bool) (value : Item → List Other) : ∀ items : List Item,
    (∀ item ∈ items, keep item = false → value item = []) → items.flatMap value = (items.filter keep).flatMap value
  | [], _ => rfl
  | item :: items, none_ => by
    have rest := flatMap_keep keep value items fun other member => none_ other (List.mem_cons_of_mem _ member)
    cases here : keep item <;> simp [here, rest]
    exact none_ item List.mem_cons_self here

/-- A skill that only adds steps that never come up in B's questions doesn't help with B. -/
theorem not_helps {known first second : List (Step Mark)} {weights : Weights Question} {count : Nat} (masters : Masters subject (steps known) (steps second) count weights)
    {finished : Question → Site → Option Mark} {places : Question → List Site} {writer : Question → Site → Step Mark}
    (completes : ∀ pair ∈ weights, Completes (known ++ first ++ second) (subject.page pair.1) (finished pair.1) (places pair.1))
    (written : ∀ pair ∈ weights, Written (known ++ first ++ second) (subject.page pair.1) (finished pair.1) (writer pair.1))
    (never : ∀ pair ∈ weights, ∀ site ∈ places pair.1, writer pair.1 site ∈ known ++ second)
    (rest : (known ++ first ++ second).filter (· ∈ known ++ second) = known ++ second) (new : untaught (known ++ first) second = untaught known second) :
    ¬ Helps subject (steps known) (steps first) (steps second) weights := by
  have same : ∀ pair ∈ weights, ∀ now, Midway (subject.page pair.1) now (finished pair.1) →
      moves (known ++ first ++ second) ⟨now, []⟩ = moves (known ++ second) ⟨now, []⟩ := fun pair member now midway => by
    conv => rhs; rw [← rest]
    refine flatMap_keep _ _ _ fun step there gone => List.eq_nil_iff_forall_not_mem.mpr fun move can => ?_
    have is_ : move.step = step := by
      obtain ⟨_, _, can⟩ := List.mem_flatMap.mp can
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp can; rfl
    have can : move ∈ moves (known ++ first ++ second) ⟨now, []⟩ := List.mem_flatMap.mpr ⟨step, there, can⟩
    obtain ⟨_, due, _, writes, _⟩ := next (completes pair member) (written pair member) midway can
    have := never pair member _ due
    rw [← writes, is_] at this
    simp [this] at gone
  have ways_ : ∀ count, ∀ pair ∈ weights, ways (steps (known ++ first ++ second)) count (subject.start pair.1) = ways (steps (known ++ second)) count (subject.start pair.1) :=
    fun count pair member => ways_agree (completes pair member) (written pair member) (same pair member) count (completes pair member).begin
  have with_ : ∀ count step, ∀ pair ∈ weights, waysWith subject (steps (known ++ first ++ second)) (.step step) count pair.1 =
      waysWith subject (steps (known ++ second)) (.step step) count pair.1 := fun count step pair member => by
    unfold waysWith; rw [ways_ count pair member]; simp only [comes_steps]
  rintro (needs | ⟨count, _, _, _, _, less⟩ | ⟨count, _, _, less⟩)
  · exact needs.2 _ masters.ends
  · suffices same_ : learning subject (steps known ++ steps first) (steps second) count weights = learning subject (steps known) (steps second) count weights by
      rw [same_] at less; exact Rat.lt_irrefl less
    unfold learning
    simp only [← steps_append, fresh_steps, new]
    refine congrArg List.sum (List.map_congr_left fun entry there => ?_)
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp there
    unfold entryCost
    rw [List.filter_congr fun pair member => by rw [with_ count step pair member]]
    refine weighted_congr fun pair there => ?_
    have member := (List.mem_filter.mp there).1
    rw [← with_ count step pair member]
    exact weighted_congr fun way here => congrArg (fun items => ((charge _ _ items : Nat) : Rat))
      (events_agree (completes pair member) (written pair member) (same pair member) (completes pair member).begin (mem_ways (List.mem_filter.mp here).1).1)
  · suffices same_ : use subject (steps known ++ steps first) (steps second) count weights = use subject (steps known) (steps second) count weights by
      rw [same_] at less; exact Rat.lt_irrefl less
    unfold use
    simp only [← steps_append]
    refine weighted_congr fun pair member => ?_
    rw [← ways_ count pair member]
    exact weighted_congr fun way here => congrArg (fun items => (((List.map (·.busy) items).sum : Nat) : Rat))
      (events_agree (new := []) (completes pair member) (written pair member) (same pair member) (completes pair member).begin (mem_ways here).1)

end Ink
