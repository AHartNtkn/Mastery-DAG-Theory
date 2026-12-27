import Std

/-! Predicate comparison, downward tests, reachability, and cost algebra. -/

namespace Order

/-- Every test accepted by the baseline is accepted by the candidate. -/
def Includes {Q : Type} (candidate baseline : Q → Prop) : Prop :=
  ∀ test, baseline test → candidate test

/-- Dominance is inclusion of accepted tests. -/
def Dominates {Q : Type} (candidate baseline : Q → Prop) : Prop :=
  Includes candidate baseline

infix:50 " ≽ " => Dominates

/-- Strict dominance also requires a test separating the candidate from the baseline. -/
def StrictDominates {Q : Type} (candidate baseline : Q → Prop) : Prop :=
  candidate ≽ baseline ∧ ∃ test, candidate test ∧ ¬ baseline test

infix:50 " ≻ " => StrictDominates

/-- Certification requires a nonempty world space and strict dominance in every world. -/
def Certified {W Q : Type} (candidate baseline : W → Q → Prop) : Prop :=
  Nonempty W ∧ ∀ world, candidate world ≻ baseline world

/-- A finite family of candidates has a uniform match exactly when every test
family of size at most the number of candidates has a common match. -/
theorem exists_uniform_iff_bounded_tests {Test : Type} {n : Nat}
    (passes : Fin n → Test → Prop) :
    (∃ candidate, ∀ test, passes candidate test) ↔
    (∀ k ≤ n, ∀ tests : Fin k → Test, ∃ candidate, ∀ i, passes candidate (tests i)) := by
  constructor
  · rintro ⟨candidate, passesAll⟩ k _ tests
    exact ⟨candidate, fun i => passesAll (tests i)⟩
  · intro everyBoundedTest
    classical
    apply Classical.byContradiction
    intro noUniformCandidate
    have failure (candidate : Fin n) : ∃ test, ¬ passes candidate test := by
      apply Classical.not_forall.mp
      exact fun passesAll => noUniformCandidate ⟨candidate, passesAll⟩
    let failingTest := fun candidate => Classical.choose (failure candidate)
    obtain ⟨candidate, passesSelected⟩ := everyBoundedTest n (Nat.le_refl n) failingTest
    exact Classical.choose_spec (failure candidate) (passesSelected candidate)

section
variable {Q : Type} {candidate intermediate baseline : Q → Prop}

/-- A predicate includes itself. -/
theorem dominates_refl : candidate ≽ candidate := fun _ accepted => accepted

/-- Inclusion composes through an intermediate predicate. -/
theorem dominates_trans (first : candidate ≽ intermediate)
    (second : intermediate ≽ baseline) : candidate ≽ baseline :=
  fun test accepted => first test (second test accepted)

/-- No predicate strictly dominates itself. -/
theorem strictDominates_irrefl : ¬ candidate ≻ candidate :=
  fun ⟨_, _, accepted, rejected⟩ => rejected accepted

/-- Strict dominance composes, retaining a separating test from the first comparison. -/
theorem strictDominates_trans (first : candidate ≻ intermediate)
    (second : intermediate ≻ baseline) : candidate ≻ baseline := by
  obtain ⟨test, accepted, rejected⟩ := first.2
  exact ⟨dominates_trans first.1 second.1, test, accepted, fun pass => rejected (second.1 test pass)⟩

/-- Mutual dominance is pointwise agreement. -/
theorem dominates_antisymm_iff :
    candidate ≽ baseline ∧ baseline ≽ candidate ↔ ∀ test, candidate test ↔ baseline test :=
  ⟨fun agreement test => ⟨agreement.2 test, agreement.1 test⟩,
    fun agreement => ⟨fun test => (agreement test).mpr, fun test => (agreement test).mp⟩⟩

/-- Dominance continues to hold on a restricted test domain. -/
theorem dominates_restrict (dominates : candidate ≽ baseline) (admitted : Q → Prop) :
    (fun test : Subtype admitted => candidate test.val) ≽
      (fun test : Subtype admitted => baseline test.val) :=
  fun test => dominates test.val
end

section
variable {W Q : Type} {candidate intermediate baseline : W → Q → Prop}

/-- A certificate supplies universal and existential strict comparisons. -/
theorem certified_sound (certificate : Certified candidate baseline) :
    (∀ world, candidate world ≻ baseline world) ∧
      ∃ world, candidate world ≻ baseline world := by
  obtain ⟨⟨world⟩, all⟩ := certificate
  exact ⟨all, world, all world⟩

/-- Certificates compose world by world. -/
theorem certified_trans (first : Certified candidate intermediate)
    (second : Certified intermediate baseline) : Certified candidate baseline :=
  ⟨first.1, fun world => strictDominates_trans (first.2 world) (second.2 world)⟩

/-- A certificate cannot compare a world-indexed predicate strictly with itself. -/
theorem certified_irrefl : ¬ Certified candidate candidate :=
  fun ⟨⟨world⟩, all⟩ => strictDominates_irrefl (all world)

/-- Uniform upper and lower test envelopes give a worldwise certificate. -/
theorem certified_bounds {upper lower : Q → Prop}
    (worlds : Nonempty W) (above : ∀ world, upper ≽ baseline world)
    (below : ∀ world, candidate world ≽ lower) (includes : lower ≽ upper)
    (gap : ∃ test, lower test ∧ ¬ upper test) : Certified candidate baseline := by
  obtain ⟨test, accepted, rejected⟩ := gap
  exact ⟨worlds, fun world =>
    ⟨dominates_trans (below world) (dominates_trans includes (above world)),
      test, below world test accepted, fun pass => rejected (above world test pass)⟩⟩
end

/-- A choice belongs to the menu when it is acceptable at every matching observation. -/
def Menu {I X Y : Type} (observe : I → X) (acceptable : I → Y → Prop)
    (observation : X) (choice : Y) : Prop :=
  ∀ input, observe input = observation → acceptable input choice

/-- A lower limit admits every point below any it admits. -/
def Lower {Z : Type} (le : Z → Z → Prop) (limit : Z → Prop) : Prop :=
  ∀ point upper, le point upper → limit upper → limit point

/-- The downward hull contains every point below some member of the footprint. -/
def Hull {Z : Type} (le : Z → Z → Prop) (footprint : Z → Prop) (point : Z) : Prop :=
  ∃ upper, footprint upper ∧ le point upper

/-- A test passes when a feasible footprint fits within the limit. -/
def Passes {Z : Type} (footprints : (Z → Prop) → Prop) (limit : Z → Prop) : Prop :=
  ∃ footprint, footprints footprint ∧ Includes limit footprint

/-- Every feasible baseline footprint has a feasible candidate footprint in its downward hull. -/
def FootprintDominates {Z : Type} (le : Z → Z → Prop)
    (candidate baseline : (Z → Prop) → Prop) : Prop :=
  ∀ footprint, baseline footprint → Passes candidate (Hull le footprint)

/-- Some feasible candidate footprint has no feasible baseline footprint in its downward hull. -/
def FootprintHasGain {Z : Type} (le : Z → Z → Prop)
    (candidate baseline : (Z → Prop) → Prop) : Prop :=
  ∃ footprint, candidate footprint ∧ ¬ Passes baseline (Hull le footprint)

private theorem hull_lower {Z : Type} {le : Z → Z → Prop}
    (trans : ∀ {point middle upper}, le point middle → le middle upper → le point upper)
    (footprint : Z → Prop) : Lower le (Hull le footprint) :=
  fun _ _ below ⟨upper, member, within⟩ => ⟨upper, member, trans below within⟩

/-- Inclusion on lower limits is exactly coverage of each baseline footprint by a candidate footprint inside its hull. -/
theorem exactOrder {Z : Type} (le : Z → Z → Prop)
    (refl : ∀ point, le point point)
    (trans : ∀ {point middle upper}, le point middle → le middle upper → le point upper)
    (candidate baseline : (Z → Prop) → Prop) :
    (∀ limit, Lower le limit → Passes baseline limit → Passes candidate limit) ↔
      FootprintDominates le candidate baseline := by
  constructor
  · intro implies footprint feasible
    exact implies _ (hull_lower (le := le) trans footprint)
      ⟨footprint, feasible, fun point member => ⟨point, member, refl point⟩⟩
  · intro matchPlans limit lower ⟨footprint, feasible, within⟩
    obtain ⟨matched, feasible', covered⟩ := matchPlans footprint feasible
    exact ⟨matched, feasible', fun point member => by
      obtain ⟨upper, accepted, below⟩ := covered point member
      exact lower point upper below (within upper accepted)⟩

/-- A lower limit separates precisely when a candidate hull contains no feasible baseline footprint. -/
theorem strictOrder {Z : Type} (le : Z → Z → Prop)
    (refl : ∀ point, le point point)
    (trans : ∀ {point middle upper}, le point middle → le middle upper → le point upper)
    (candidate baseline : (Z → Prop) → Prop) :
    (∃ limit, Lower le limit ∧ Passes candidate limit ∧ ¬ Passes baseline limit) ↔
      FootprintHasGain le candidate baseline := by
  constructor
  · rintro ⟨limit, lower, ⟨footprint, feasible, within⟩, rejects⟩
    refine ⟨footprint, feasible, ?_⟩
    rintro ⟨matched, feasible', covered⟩
    exact rejects ⟨matched, feasible', fun point member => by
      obtain ⟨upper, accepted, below⟩ := covered point member
      exact lower point upper below (within upper accepted)⟩
  · rintro ⟨footprint, feasible, rejects⟩
    exact ⟨Hull le footprint, hull_lower (le := le) trans footprint,
      ⟨footprint, feasible, fun point member => ⟨point, member, refl point⟩⟩, rejects⟩

/-- States obtainable from the start by finitely many edges. -/
inductive ReachFrom {S : Type} (edge : S → S → Prop) (start : S) : S → Prop where
  | start : ReachFrom edge start start
  | step {state nextState} :
      ReachFrom edge start state → edge state nextState → ReachFrom edge start nextState

/-- An invariant is closed under every edge out of a state it contains. -/
def Closed {S : Type} (edge : S → S → Prop) (inv : S → Prop) : Prop :=
  ∀ state nextState, inv state → edge state nextState → inv nextState

/-- Safety has an inductive invariant containing the start and implying goodness. -/
def SafeFrom {S : Type} (edge : S → S → Prop) (good : S → Prop) (start : S) : Prop :=
  ∃ inv : S → Prop, inv start ∧ Closed edge inv ∧ ∀ state, inv state → good state

/-- Inductive invariant safety is equivalent to goodness at every reachable state. -/
theorem safeFrom_iff_reachFrom {S : Type} {edge : S → S → Prop}
    {good : S → Prop} {start : S} :
    SafeFrom edge good start ↔ ∀ state, ReachFrom edge start state → good state := by
  constructor
  · rintro ⟨inv, initial, closed, sound⟩ state reached
    apply sound
    induction reached with
    | start => exact initial
    | step _ transition ih => exact closed _ _ ih transition
  · intro sound
    exact ⟨ReachFrom edge start, .start, fun _ _ => .step, sound⟩

/-- Sequential charges combine associatively with a neutral charge. -/
structure CostMonoid (K : Type) where
  zero : K
  add : K → K → K
  zero_add : ∀ charge, add zero charge = charge
  add_zero : ∀ charge, add charge zero = charge
  add_assoc : ∀ first middle last, add (add first middle) last = add first (add middle last)

/-- Accumulate a trace of charges in execution order. -/
def CostMonoid.fold {K : Type} (monoid : CostMonoid K) (costs : List K) : K :=
  costs.foldr monoid.add monoid.zero

/-- Appending traces combines their accumulated charges. -/
theorem CostMonoid.fold_append {K : Type} (monoid : CostMonoid K) (first second : List K) :
    monoid.fold (first ++ second) = monoid.add (monoid.fold first) (monoid.fold second) := by
  induction first <;> simp_all [CostMonoid.fold, monoid.zero_add, monoid.add_assoc]

/-- A cost monoid with a least neutral charge and monotone composition. -/
structure OrderedCost (K : Type) extends CostMonoid K where
  le : K → K → Prop
  le_refl : ∀ charge, le charge charge
  le_trans : ∀ {first middle last}, le first middle → le middle last → le first last
  add_le_add : ∀ {first first' second second'},
    le first first' → le second second' → le (add first second) (add first' second')
  zero_le : ∀ charge, le zero charge

/-- A cumulative charge is at least its first component. -/
theorem OrderedCost.le_add_left {K : Type} (cost : OrderedCost K) (first second : K) :
    cost.le first (cost.add first second) := by
  simpa only [cost.add_zero] using cost.add_le_add (cost.le_refl first) (cost.zero_le second)

/-- A cumulative charge is at least its second component. -/
theorem OrderedCost.le_add_right {K : Type} (cost : OrderedCost K) (first second : K) :
    cost.le second (cost.add first second) := by
  simpa only [cost.zero_add] using cost.add_le_add (cost.zero_le first) (cost.le_refl second)

/-- Peak feasibility is downward closed in the charge order. -/
structure PeakBound {K : Type} (ordered : OrderedCost K) (B : Type) where
  fits : K → B → Prop
  fits_le : ∀ {charge smaller bound}, ordered.le smaller charge → fits charge bound → fits smaller bound

end Order
