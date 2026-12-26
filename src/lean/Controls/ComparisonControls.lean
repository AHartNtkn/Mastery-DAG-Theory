import FourCost
import Comparison

/-! Abstract logical controls for the outer comparison layer. The example charges
are stipulated inputs to the comparison. -/

open Order
open FourCost (orderedCost peakBound)

namespace Comparison

variable {Entrant Tag Continuation Lesson LearnerState : Type}

namespace Controls

/-- Certification may require a different distinguishing test in each world. -/
theorem worldwise_not_uniform :
    let candidate := fun world test : Bool => world = test
    let baseline := fun _ _ : Bool => False
    Certified candidate baseline ∧ ¬ ∃ test, ∀ world, candidate world test ∧ ¬ baseline world test := by
  refine ⟨⟨⟨false⟩, fun w => ⟨fun _ h => h.elim, w, rfl, id⟩⟩, ?_⟩
  rintro ⟨t, h⟩
  cases t
  · cases (h true).1
  · cases (h false).1

local instance (a b : NQ) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

private def rationalCost (value : Rat) (nonnegative : 0 ≤ value := by decide) : NQ :=
  ⟨value, nonnegative⟩
private def execution : FourCost := FourCost.workOnly (nq 1)
private def unrestricted {demand : Demand Tag Continuation} : Limit FourCost (fun _ : Tag => Unit) demand := fun _ _ _ => True
private def allStarts (_ : Entrant) := True
private def onePlan (as : List Lesson) (t : Tag) : Prescription Lesson (fun _ => Unit) (Demand.terminal (Continuation := Continuation) t) :=
  (as, fun _ _ => (), fun _ _ _ impossible => impossible.elim)

private theorem singleNode (o : Ops FourCost Entrant Lesson LearnerState (fun _ : Tag => Unit) (fun _ => Unit))
    {t : Tag} {limit : Limit FourCost (fun _ : Tag => Unit) (Demand.terminal (Continuation := Continuation) t)} {s k log as r z u}
    (fold : Study orderedCost o as s k = some (r, z))
    (run : o.call r t () () = some u)
    (check : limit .root (log ++ [⟨t, ()⟩]) (z.add u)) :
    PassNode orderedCost o (Demand.terminal (Continuation := Continuation) t) limit (onePlan as t) s k log := by
  refine ⟨r, z, fold, fun tag ht input => ?_⟩
  change tag = t at ht
  subst tag
  cases input
  exact ⟨u, run, check, fun _ impossible => impossible.elim⟩

namespace G

/-- The prerequisite lesson U, the assessed lesson V, and the interfering capstone W. -/
inductive Vertex | U | V | W deriving DecidableEq

/-- The lessons the learner has completed. -/
structure State where
  completedU : Bool
  completedV : Bool
  completedW : Bool
deriving DecidableEq

private def entry : State := ⟨false, false, false⟩
private def has (s : State) : Vertex → Bool
  | .U => s.completedU
  | .V => s.completedV
  | .W => s.completedW

private def gate (ordered : Bool) (s : State) (a : Vertex) : Bool :=
  !has s a && (if a = .V then !ordered || s.completedU else true)

private def acquire (s : State) : Vertex → State
  | .U => { s with completedU := true }
  | .V => { s with completedV := true }
  | .W => { s with completedW := true }

private def peak (s : State) : Vertex → NQ
  | .U => rationalCost (Rat.mk' 21 2)
  | .V => if s.completedU then (if s.completedW then rationalCost (Rat.mk' 111 10) else rationalCost (Rat.mk' 169 16))
          else rationalCost (Rat.mk' 151 8)
  | .W => nq 20

private def bill (s : State) (a : Vertex) : FourCost :=
  { FourCost.zero with prep := nq 1, peak := peak s a }

private def ops (ordered : Bool) : Ops FourCost Unit Vertex State
    (fun _ : Vertex => Unit) (fun _ => Unit) where
  init _ := entry
  front s a := gate ordered s a = true
  learn s a := if gate ordered s a then some (acquire s a, bill s a) else none
  learn_front s a r k h := by
    change (if gate ordered s a then _ else _) = _ at h
    split at h
    · assumption
    · contradiction
  call s t _ _ := if has s t then some execution else none

/-- The graph requiring U before offering V. -/
def Ordered := ops true
/-- The graph offering V without a prerequisite. -/
def Independent := ops false
/-- The peak cap used in the qualified comparison. -/
def eleven := nq 11

private theorem learn_eq {ordered s a r k} (h : (ops ordered).learn s a = some (r, k)) :
    gate ordered s a = true ∧ acquire s a = r ∧ bill s a = k := by
  by_cases hg : gate ordered s a = true
  · simpa [ops, hg] using h
  · simp [ops, hg] at h

private theorem call_eq {ordered s t f i k} (h : (ops ordered).call s t f i = some k) :
    has s t = true ∧ execution = k := by
  by_cases hg : has s t = true
  · simpa [ops, hg] using h
  · simp [ops, hg] at h

private theorem reach_noW {ordered e s} (reached : Reach orderedCost peakBound (ops ordered) e eleven s) :
    s.completedW = false := by
  induction reached with
  | start => rfl
  | step _ bounded ih =>
    obtain ⟨lesson, _, fit, _, learned⟩ := bounded
    obtain ⟨_, rfl, rfl⟩ := learn_eq learned
    cases lesson
    · exact ih
    · exact ih
    · exact False.elim ((by decide : ¬ (nq 20 ≤ eleven)) fit)

private theorem ordered_ready {e} {demand : Demand Vertex Continuation} {p} (noW : ¬ Uses .W demand p) :
    Ready orderedCost peakBound Ordered e eleven demand p := by
  intro a s used reached front
  have hw := reach_noW reached
  change gate true s a = true at front
  refine ⟨acquire s a, bill s a, by simp [Ordered, ops, front], ?_⟩
  cases a with
  | U => exact (by decide : rationalCost (Rat.mk' 21 2) ≤ eleven)
  | V =>
    have hu : s.completedU = true := by cases hu : s.completedU <;> simp_all [gate, has]
    change peak s .V ≤ eleven
    simp only [peak, hw, hu, Bool.false_eq_true, ite_false, ite_true]
    decide
  | W => exact False.elim (noW used)

private theorem entry_forbids {a} {demand : Demand Vertex Continuation} {p} (openAtEntry : gate false entry a = true)
    (high : ¬ peak entry a ≤ eleven) (ready : Ready orderedCost peakBound Independent () eleven demand p) :
    ¬ Uses a demand p := by
  intro used
  obtain ⟨r, k, learn, fit⟩ := ready a entry used .start openAtEntry
  obtain ⟨_, _, rfl⟩ := learn_eq learn
  exact high fit

/-- At peak eleven, the ordered graph passes every test the independent graph passes. -/
theorem hard11_inclusion (demand : Demand Vertex Continuation)
    (limit : Limit FourCost (fun _ : Vertex => Unit) demand)
    (pass : Pass orderedCost peakBound (view := id) Independent allStarts demand limit (some eleven)) :
    Pass orderedCost peakBound (view := id) Ordered allStarts demand limit (some eleven) := by
  apply pass_transport_blocks orderedCost peakBound (view := id) (sourceOps := Independent) (targetOps := Ordered)
    (fun _ => ⟨()⟩) (fun _ => id) (within := fun charge => charge.peak ≤ eleven) (relatedStates := Eq)
    (lessonBlock := fun a => [a]) (chargeRel := Eq)
    (fun le peak => Rat.le_trans le.2.1 peak)
    (fun _ _ _ _ peak => peak eleven rfl)
    (by intro _ _ _ _ eq check; cases eq; exact check)
    (by intro _ _ _ _ eq eq'; cases eq; cases eq'; rfl)
    ?_ ?_ (fun _ _ => rfl) rfl ?_ pass
  · intro s s' a r u k z eq learn fit le
    subst s'
    subst z
    obtain ⟨front, rfl, rfl⟩ := learn_eq learn
    have permitted : gate true s a = true := by
      cases a with
      | U => exact front
      | W => exact front
      | V =>
        cases hu : s.completedU
        · exact False.elim ((by decide : ¬ rationalCost (Rat.mk' 151 8) ≤ eleven)
            (by simpa [bill, peak, hu] using fit))
        · simpa [gate, hu] using front
    exact ⟨_, _, by rw [study_cons]; simp [Ordered, ops, permitted, study_nil], rfl, rfl⟩
  · intro s s' t f i u eq run _
    subst s'
    exact ⟨u, run, rfl⟩
  · intro _ _ p plays e he hx b eq
    cases eq
    cases e
    change SafeFrom (StepBound orderedCost peakBound Ordered eleven)
      (ReadyAt orderedCost peakBound Ordered eleven demand (Prescription.mapLessons (fun a => [a]) demand p)) _
    rw [mapLessons_singleton]
    apply (ready_iff_safeFrom orderedCost peakBound Ordered).mp
    exact ordered_ready
      (entry_forbids (a := .W) (by decide) (by decide) ((plays () he hx).2 eleven rfl))

/-- A peak-twenty cap permits W after U, and taking W raises the peak for V above eleven. -/
theorem capstone_interference :
    let afterU := acquire entry .U
    let afterUW := acquire afterU .W
    Reach orderedCost peakBound Ordered () (nq 20) afterUW ∧
      peak afterU .V = rationalCost (Rat.mk' 169 16) ∧
      Ordered.learn afterUW .V =
        some (acquire afterUW .V, bill afterUW .V) ∧
      ¬ (bill afterUW .V).peak ≤ eleven ∧
      ¬ Reach orderedCost peakBound Ordered () eleven afterUW := by
  refine ⟨?_, rfl, rfl, by decide, fun reached => ?_⟩
  · have u : Reach orderedCost peakBound Ordered () (nq 20) (acquire entry .U) :=
      .step .start ⟨.U, bill entry .U,
        by change rationalCost (Rat.mk' 21 2) ≤ nq 20; decide, rfl, rfl⟩
    exact .step u ⟨.W, bill (acquire entry .U) .W,
      by change nq 20 ≤ nq 20; decide, rfl, rfl⟩
  · have hw := reach_noW reached
    contradiction

private def prepOne : Limit FourCost (fun _ : Vertex => Unit) (Demand.terminal (Continuation := Continuation) Vertex.V) := fun _ _ k => k.prep ≤ nq 1
private def vTest : Demand Vertex Continuation := Demand.terminal Vertex.V

/-- The independent graph delivers V with one unit of preparation. -/
theorem independent_ordinaryV : Pass orderedCost peakBound (view := id) Independent allStarts (vTest (Continuation := Continuation)) prepOne none := by
  intro x _
  refine ⟨onePlan [Vertex.V] Vertex.V, fun ⟨e, _⟩ _ => ⟨?_, by simp⟩⟩
  exact singleNode Independent (r := acquire entry .V) (z := bill entry .V)
    (u := execution)
    (by
      change Study orderedCost Independent [.V] entry (FourCost.zero) = _
      rw [study_cons]
      change some (acquire entry .V, FourCost.zero.add (bill entry .V)) = _
      rw [FourCost.zero_add]) rfl ⟨by change (1 : Rat) + 0 ≤ 1; decide +kernel, by simp⟩

/-- The ordered graph qualifies V at peak eleven. -/
theorem ordered_qualifiedV : Pass orderedCost peakBound (view := id) Ordered allStarts (vTest (Continuation := Continuation)) unrestricted (some eleven) := by
  intro x _
  refine ⟨onePlan [Vertex.U, Vertex.V] Vertex.V, fun ⟨e, _⟩ _ => ⟨?_, ?_⟩⟩
  · let ready := acquire (acquire entry .U) .V
    exact singleNode Ordered (r := ready) (z := (bill entry .U).add (bill (acquire entry .U) .V))
      (u := execution)
      (by
        change Study orderedCost Ordered [.U, .V] entry (FourCost.zero) = _
        rw [study_cons]
        change Study orderedCost Ordered [.V] (acquire entry .U) (FourCost.zero.add (bill entry .U)) = _
        rw [FourCost.zero_add]
        rfl) rfl ⟨trivial, fun _ eq => by
          cases eq
          change (max (max (peak entry .U) (peak (acquire entry .U) .V)) (nq 0)) ≤ eleven
          decide⟩
  · intro a eq
    cases eq
    apply ordered_ready
    rintro (mem | ⟨_, _, _, impossible, _⟩)
    · exact (by decide : Vertex.W ∉ [.U, .V]) mem
    · exact impossible.elim

private theorem study_withoutV {ordered as s k r z} (absent : Vertex.V ∉ as)
    (initial : s.completedV = false) (fold : Study orderedCost (ops ordered) as s k = some (r, z)) : r.completedV = false := by
  induction as generalizing s k with
  | nil => cases fold; exact initial
  | cons a as ih =>
    rw [study_cons] at fold
    cases learned : (ops ordered).learn s a with
    | none => simp [learned] at fold
    | some out =>
      obtain ⟨r₁, u₁⟩ := out
      rw [learned] at fold
      obtain ⟨_, rfl, _⟩ := learn_eq learned
      apply ih (fun h => absent (List.mem_cons_of_mem _ h)) _ fold
      cases a with
      | U => exact initial
      | V => exact False.elim (absent (List.mem_cons_self ..))
      | W => exact initial

/-- The independent graph exposes V initially at a peak above eleven. -/
theorem independent_fails_qualifiedV :
    ¬ Pass orderedCost peakBound (view := id) Independent allStarts (vTest (Continuation := Continuation)) unrestricted (some eleven) := by
  intro pass
  obtain ⟨p, plays⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨r, z, fold, calls⟩, ready⟩ := plays ⟨(), trivial⟩ rfl
  obtain ⟨u, call, _, _⟩ := calls _ rfl ()
  have absent := entry_forbids (a := .V) (by decide) (by decide) (ready eleven rfl)
  have noLesson : Vertex.V ∉ p.1 := fun h => absent (Or.inl h)
  have missing := study_withoutV noLesson rfl fold
  have present := (call_eq call).1
  rw [show has r .V = r.completedV from rfl, missing] at present
  contradiction

/-- Delivering V in the ordered graph takes more than one unit of preparation. -/
theorem ordered_fails_ordinaryV : ¬ Pass orderedCost peakBound (view := id) Ordered allStarts (vTest (Continuation := Continuation)) prepOne none := by
  intro pass
  obtain ⟨p, plays⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays ⟨(), trivial⟩ rfl
  obtain ⟨u, call, check, _⟩ := calls _ rfl ()
  have cheap : z.prep ≤ nq 1 := Rat.le_trans (orderedCost.le_add_left z u).1 check.1
  have ready : r.completedV = true := (call_eq call).1
  change Study orderedCost Ordered p.1 entry (FourCost.zero) = some (r, z) at fold
  generalize h : p.1 = as at fold
  cases as with
  | nil =>
    cases fold
    contradiction
  | cons a as =>
    rw [study_cons] at fold
    cases first : Ordered.learn entry a with
    | none => simp [first] at fold
    | some out =>
      obtain ⟨r₁, u₁⟩ := out
      rw [first] at fold
      obtain ⟨front, rfl, rfl⟩ := learn_eq first
      cases as with
      | nil =>
        cases fold
        cases a <;> contradiction
      | cons b bs =>
        change Study orderedCost Ordered (b :: bs) (acquire entry a) (FourCost.zero.add (bill entry a)) =
          some (r, z) at fold
        rw [FourCost.zero_add, study_cons] at fold
        cases second : Ordered.learn (acquire entry a) b with
        | none => simp [second] at fold
        | some out =>
          obtain ⟨r₂, u₂⟩ := out
          rw [second] at fold
          obtain ⟨_, rfl, rfl⟩ := learn_eq second
          have expensive := (study_le orderedCost Ordered fold).1
          change (1 : Rat) + 1 ≤ z.prep.val at expensive
          rw [show (1 : Rat) + 1 = 2 by decide +kernel] at expensive
          exact (by decide : ¬ nq 2 ≤ nq 1) (Rat.le_trans expensive cheap)

/-- A demand and limit with an optional peak cap. -/
abbrev BroadTest (Continuation : Type) :=
  (demand : Demand Vertex Continuation) × (Limit FourCost (fun _ : Vertex => Unit) demand × Option NQ)
/-- A demand and limit evaluated at the fixed peak cap of eleven. -/
abbrev HardTest (Continuation : Type) :=
  (demand : Demand Vertex Continuation) × Limit FourCost (fun _ : Vertex => Unit) demand

/-- An ordinary test and a qualified test separate the same graphs in opposite directions. -/
theorem broad_incomparable :
    let independent := fun test : BroadTest Continuation =>
      Pass orderedCost peakBound (view := id) Independent allStarts test.1 test.2.1 test.2.2
    let ordered := fun test : BroadTest Continuation =>
      Pass orderedCost peakBound (view := id) Ordered allStarts test.1 test.2.1 test.2.2
    (∃ test, independent test ∧ ¬ ordered test) ∧
    (∃ test, ordered test ∧ ¬ independent test) :=
  ⟨⟨⟨vTest, prepOne, none⟩, independent_ordinaryV, ordered_fails_ordinaryV⟩,
   ⟨⟨vTest, unrestricted, some eleven⟩, ordered_qualifiedV, independent_fails_qualifiedV⟩⟩

/-- At peak eleven, the ordered graph strictly dominates the independent graph. -/
theorem hard11_strict :
    (fun test : HardTest Continuation => Pass orderedCost peakBound (view := id) Ordered allStarts test.1 test.2 (some eleven)) ≻
    (fun test : HardTest Continuation => Pass orderedCost peakBound (view := id) Independent allStarts test.1 test.2 (some eleven)) :=
  ⟨fun t => hard11_inclusion t.1 t.2,
    ⟨vTest, unrestricted⟩, ordered_qualifiedV, independent_fails_qualifiedV⟩

end G

namespace Splitting

private def large : FourCost := { FourCost.zero with prep := nq 1000, peak := nq 1000 }
private def small : FourCost := { FourCost.zero with prep := nq 1, peak := nq 1 }

/-- A single costly lesson enables the call. -/
def Monolith : Ops FourCost Unit Unit Bool (fun _ : Unit => Unit) (fun _ => Unit) where
  init _ := false
  front s _ := s = false
  learn s _ := if s then none else some (true, large)
  learn_front s _ _ _ h := by cases s <;> simp_all
  call s _ _ _ := if s then some execution else none

/-- The two lessons that replace the monolithic lesson. -/
inductive Vertex | A | B deriving DecidableEq
/-- The progress through the two lessons. -/
inductive Stage | entry | afterA | afterB

private def splitLearn : Stage → Vertex → Option (Stage × FourCost)
  | .entry, .A => some (.afterA, small)
  | .afterA, .B => some (.afterB, small)
  | _, _ => none

/-- Two inexpensive lessons enable the same call. -/
def Split : Ops FourCost Unit Vertex Stage (fun _ : Unit => Unit) (fun _ => Unit) where
  init _ := .entry
  front s a := ∃ out, splitLearn s a = some out
  learn := splitLearn
  learn_front _ _ _ _ h := ⟨_, h⟩
  call s _ _ _ := match s with
    | .afterB => some execution
    | _ => none

private def test : Demand Unit Continuation := Demand.terminal ()
private def paidLarge := large.add execution
private def paidSplit := (small.add small).add execution

private theorem mono_cost {limit b} (pass : Pass orderedCost peakBound (view := id) Monolith allStarts (test (Continuation := Continuation)) limit b) :
    limit .root [⟨(), ()⟩] paidLarge := by
  obtain ⟨p, plays⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays ⟨(), trivial⟩ rfl
  obtain ⟨u, run, check, _⟩ := calls _ rfl ()
  change Study orderedCost Monolith p.1 false (FourCost.zero) = some (r, z) at fold
  cases as : p.1 with
  | nil =>
    rw [as, study_nil] at fold
    cases fold
    contradiction
  | cons a tail =>
    rw [as, study_cons] at fold
    change Study orderedCost Monolith tail true (FourCost.zero.add large) = some (r, z) at fold
    rw [FourCost.zero_add] at fold
    cases tail with
    | nil =>
      cases fold
      change some execution = some u at run
      cases run
      exact check.1
    | cons =>
      rw [study_cons] at fold
      contradiction

private theorem split_pass {limit : Limit FourCost (fun _ : Unit => Unit) (test (Continuation := Continuation))} {b}
    (check : limit .root [⟨(), ()⟩] paidSplit) (fits : ∀ a, b = some a → (nq 1) ≤ a) :
    Pass orderedCost peakBound (view := id) Split allStarts (test (Continuation := Continuation)) limit b := by
  intro x _
  refine ⟨onePlan [.A, .B] (), fun ⟨e, _⟩ _ => ⟨?_, ?_⟩⟩
  · refine singleNode Split (r := .afterB) (z := small.add small)
      (u := execution) ?_ rfl ⟨check, ?_⟩
    · change Study orderedCost Split [.A, .B] Stage.entry (FourCost.zero) = _
      rw [study_cons]
      change Study orderedCost Split [.B] Stage.afterA (FourCost.zero.add small) = _
      rw [FourCost.zero_add]
      rfl
    · intro a eq
      exact Rat.le_trans (by decide +kernel : paidSplit.peak ≤ nq 1) (fits a eq)
  · intro a eq v s _ _ ⟨out, learned⟩
    change splitLearn s v = some out at learned
    cases s <;> cases v <;> cases learned
    all_goals exact ⟨_, small, rfl, fits a eq⟩

private theorem split_uses (demand : Demand Unit Continuation) (p : Prescription Unit (fun _ => Unit) demand)
    (v : Vertex) (used : Uses v demand (Prescription.mapLessons (fun () => [.A, .B]) demand p)) :
    Uses () demand p := by
  induction demand with
  | node tags live next child ih =>
    rcases used with mem | ⟨t, ht, c, hc, used'⟩
    · obtain ⟨a, ha, _⟩ := List.mem_flatMap.mp mem
      cases a
      exact .inl ha
    · exact .inr ⟨t, ht, c, hc, ih t ht c hc _ used'⟩

/-- Splitting preserves passing for every Unit-task demand, downward limit, and optional peak cap. -/
theorem split_inclusion {demand : Demand Unit Continuation} {limit bound}
    (downward : Downward orderedCost limit)
    (pass : Pass orderedCost peakBound (view := id) Monolith allStarts demand limit bound) :
    Pass orderedCost peakBound (view := id) Split allStarts demand limit bound := by
  apply pass_transport_blocks orderedCost peakBound (view := id) (sourceOps := Monolith) (targetOps := Split)
    (fun _ => ⟨()⟩) (fun _ => id) (within := fun _ => True) (chargeRel := FourCost.le)
    (relatedStates := fun s s' => s' = if s then Stage.afterB else Stage.entry)
    (lessonBlock := fun () => [.A, .B])
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by intro h l k k' le check; exact ⟨downward h l le check.1, fun a eq => Rat.le_trans le.2.1 (check.2 a eq)⟩)
    FourCost.add_le_add ?_ ?_ (fun _ _ => rfl) (FourCost.le_refl _) ?_ pass
  · intro s s' a r u k z related learn _ le
    cases s with
    | true => contradiction
    | false =>
      cases related
      change some (true, large) = some (r, u) at learn
      cases learn
      refine ⟨.afterB, (z.add small).add small, rfl, rfl, ?_⟩
      rw [FourCost.add_assoc]
      exact FourCost.add_le_add le (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · intro s s' t method i u related run _
    cases s with
    | false => contradiction
    | true =>
      cases related
      change some execution = some u at run
      cases run
      exact ⟨execution, rfl, FourCost.le_refl _⟩
  · intro _ _ p plays e he hx a eq
    refine ⟨fun _ => True, trivial, fun _ _ _ _ => trivial, ?_⟩
    intro s _ v used ⟨out, learned⟩
    obtain ⟨_, k, learn, peak⟩ :=
      (plays e he hx).2 a eq () false (split_uses demand p v used) .start rfl
    change some (true, large) = some (_, k) at learn
    cases learn
    have fits := Rat.le_trans (by decide : nq 1 ≤ nq 1000) peak
    change splitLearn s v = some out at learned
    cases s <;> cases v <;> cases learned
    all_goals exact ⟨_, small, rfl, fits⟩

private def prepTwo : Limit FourCost (fun _ : Unit => Unit) (test (Continuation := Continuation)) := fun _ _ k => k.prep ≤ nq 2
private theorem prepTwo_down : Downward orderedCost (prepTwo (Continuation := Continuation)) := by
  intro _ _ _ _ h check
  exact Rat.le_trans h.1 check

/-- The split graph passes the preparation-two test whenever the cap allows each split lesson. -/
theorem split_separates (bound : Option NQ) (fits : ∀ peak, bound = some peak → nq 1 ≤ peak) :
    Pass orderedCost peakBound (view := id) Split allStarts (test (Continuation := Continuation)) prepTwo bound ∧
      ¬ Pass orderedCost peakBound (view := id) Monolith allStarts (test (Continuation := Continuation)) prepTwo bound :=
  ⟨split_pass (by change paidSplit.prep ≤ nq 2; decide +kernel) fits,
   fun pass => (by decide +kernel : ¬ paidLarge.prep ≤ nq 2) (mono_cost pass)⟩

/-- A Unit-task demand, downward limit, and optional peak cap. -/
abbrev Test (Continuation : Type) :=
  (demand : Demand Unit Continuation) ×
    ({limit : Limit FourCost (fun _ : Unit => Unit) demand // Downward orderedCost limit} × Option NQ)

/-- The split graph strictly dominates on the entire family of downward tests. -/
theorem split_strict :
    (fun test : Test Continuation => Pass orderedCost peakBound (view := id) Split allStarts test.1 test.2.1.val test.2.2) ≻
    (fun test : Test Continuation => Pass orderedCost peakBound (view := id) Monolith allStarts test.1 test.2.1.val test.2.2) :=
  ⟨fun t => split_inclusion t.2.1.property, ⟨test, ⟨prepTwo, prepTwo_down⟩, none⟩,
   split_separates none (by simp)⟩

end Splitting

namespace DisjointViews

/-- The learner’s initial credit and whether the learner has studied. -/
structure State where
  baseline : Bool
  studied : Bool

private def price (s : State) : FourCost :=
  { FourCost.zero with prep := nq 1, peak := if s.baseline then nq 10 else nq 1 }

/-- A learner model with entry-dependent initial credit. -/
def ops : Ops FourCost Bool Unit State (fun _ : Unit => Unit) (fun _ => Bool) where
  init e := ⟨e, false⟩
  front s _ := s.studied = false
  learn s _ := if s.studied = false then some ({ s with studied := true }, price s) else none
  learn_front s _ _ _ h := by
    change (if s.studied = false then _ else _) = _ at h
    split at h
    · assumption
    · contradiction
  call s _ learned _ :=
    if learned then
      if s.studied then some execution else none
    else
      if s.baseline then some FourCost.zero else none

private def test := Demand.leaf ()
private def plan (as : List Unit) (learned : Bool) :
    Prescription Unit (fun _ => Bool) test :=
  (as, fun _ _ => learned, fun _ _ _ impossible => impossible.elim)

private theorem novice_noCredit {state bound} (reached : Reach orderedCost peakBound ops false bound state) :
    state.baseline = false := by
  induction reached with
  | start => rfl
  | step _ bounded ih =>
    obtain ⟨lesson, _, _, _, learned⟩ := bounded
    simp only [ops] at learned
    split at learned
    · cases learned
      exact ih
    · contradiction

/-- When credit is observed, each cohort fiber has a plan that qualifies at peak one. -/
theorem distinct_views_pass :
    Pass orderedCost peakBound (view := id) ops allStarts test unrestricted (some (nq 1)) := by
  apply (pass_iff_view_fibers orderedCost peakBound (view := id) ops).mpr
  intro x _ y ⟨e, ⟨_, ex⟩, ey⟩
  have eq : y = x := ey.symm.trans ex
  subst y
  cases x with
  | false =>
    refine ⟨plan [()] true, ?_⟩
    intro ⟨e, he⟩ _
    have he' : e = false := he.2
    subst e
    constructor
    · refine ⟨⟨false, true⟩, price ⟨false, false⟩, ?_, fun _ _ _ => ?_⟩
      · change Study orderedCost ops [()] ⟨false, false⟩ (FourCost.zero) = _
        rw [study_cons]
        change some ((⟨false, true⟩ : State), FourCost.zero.add (price ⟨false, false⟩)) = _
        rw [FourCost.zero_add]
      · exact ⟨execution, rfl, ⟨trivial, fun _ eq => by
          cases eq
          change (max (price ⟨false, false⟩).peak (nq 0)) ≤ nq 1
          decide +kernel⟩, fun _ impossible => impossible.elim⟩
    · intro a eq v s _ reached front
      cases eq
      have h := novice_noCredit reached
      exact ⟨{ s with studied := true }, price s, by simp [ops, show s.studied = false from front],
        by change (if s.baseline then nq 10 else nq 1) ≤ nq 1; simp [h]⟩
  | true =>
    refine ⟨plan [] false, ?_⟩
    intro ⟨e, he⟩ _
    have he' : e = true := he.2
    subst e
    constructor
    · refine ⟨⟨true, false⟩, FourCost.zero, ?_, fun _ _ _ => ?_⟩
      · rfl
      · exact ⟨FourCost.zero, rfl, ⟨trivial, fun _ eq => by
          cases eq
          change (max (nq 0) (nq 0)) ≤ nq 1
          decide +kernel⟩, fun _ impossible => impossible.elim⟩
    · intro _ _ v _ used
      rcases used with mem | ⟨_, _, _, impossible, _⟩
      · cases mem
      · exact impossible.elim

/-- A single plan for both credit states fails at peak one under every limit. -/
theorem shared_view_fails (limit : Limit FourCost (fun _ : Unit => Unit) test) :
    ¬ Pass orderedCost peakBound (view := fun _ => ()) ops allStarts test limit (some (nq 1)) := by
  intro pass
  obtain ⟨p, plays⟩ := pass () ⟨false, trivial, rfl⟩
  cases as : p.1 with
  | nil =>
    obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays ⟨false, trivial⟩ rfl
    change Study orderedCost ops p.1 ⟨false, false⟩ (FourCost.zero) = _ at fold
    rw [as, study_nil] at fold
    cases fold
    obtain ⟨_, call, _⟩ := calls _ rfl ()
    cases f : p.2.1 () rfl <;> simp [ops, f] at call
  | cons a tail =>
    obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays ⟨true, trivial⟩ rfl
    obtain ⟨u, _, check, _⟩ := calls _ rfl ()
    change Study orderedCost ops p.1 ⟨true, false⟩ (FourCost.zero) = _ at fold
    rw [as, study_cons] at fold
    change Study orderedCost ops tail ⟨true, true⟩ (FourCost.zero.add (price ⟨true, false⟩)) = _ at fold
    rw [FourCost.zero_add] at fold
    have spent : nq 10 ≤ z.peak := (study_le orderedCost _ fold).2.1
    exact (by decide : ¬ nq 10 ≤ nq 1)
      (Rat.le_trans spent (Rat.le_trans (orderedCost.le_add_left z u).2.1 (check.2 _ rfl)))

end DisjointViews
end Controls
end Comparison
