import Order

open Order

/-- A nonnegative rational charge or bound. -/
abbrev NQ := {amount : Rat // 0 ≤ amount}
/-- Embed a natural charge into the nonnegative rationals. -/
def nq (amount : Nat) : NQ := ⟨amount, Rat.natCast_le_natCast.mpr (Nat.zero_le amount)⟩

/-- Preparation and work accumulate by addition, and peak and memory by maximum. -/
structure FourCost where
  prep : NQ
  peak : NQ
  work : NQ
  mem : NQ
/-- The neutral charge has zero in every coordinate. -/
def FourCost.zero : FourCost :=
  let neutral : NQ := ⟨0, by decide⟩
  ⟨neutral, neutral, neutral, neutral⟩
/-- Combine two sequential charges. -/
def FourCost.add (first second : FourCost) : FourCost :=
  ⟨⟨first.prep.val + second.prep.val, Rat.add_nonneg first.prep.property second.prep.property⟩, max first.peak second.peak,
   ⟨first.work.val + second.work.val, Rat.add_nonneg first.work.property second.work.property⟩, max first.mem second.mem⟩
/-- Compare charges coordinatewise. -/
def FourCost.le (first second : FourCost) : Prop :=
  first.prep ≤ second.prep ∧ first.peak ≤ second.peak ∧ first.work ≤ second.work ∧ first.mem ≤ second.mem

private theorem nqMax_le {a b c : NQ} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  change max a.val b.val ≤ c.val ↔ _
  rw [Rat.max_def]
  split
  · next h => exact ⟨fun k => ⟨Rat.le_trans h k, k⟩, And.right⟩
  · next h =>
    have h' := (Rat.le_total (a := a.val) (b := b.val)).resolve_left h
    exact ⟨fun k => ⟨k, Rat.le_trans h' k⟩, And.left⟩

private theorem nqMax_left (a b : NQ) : a ≤ max a b :=
  (nqMax_le.mp (Rat.le_refl)).1
private theorem nqMax_right (a b : NQ) : b ≤ max a b :=
  (nqMax_le.mp (Rat.le_refl)).2

namespace FourCost

/-- Componentwise order is reflexive. -/
theorem le_refl (first : FourCost) : first.le first :=
  ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩

/-- Componentwise order is transitive. -/
theorem le_trans {first middle last : FourCost} (firstBelow : first.le middle) (secondBelow : middle.le last) : first.le last :=
  ⟨Rat.le_trans firstBelow.1 secondBelow.1, Rat.le_trans firstBelow.2.1 secondBelow.2.1,
   Rat.le_trans firstBelow.2.2.1 secondBelow.2.2.1, Rat.le_trans firstBelow.2.2.2 secondBelow.2.2.2⟩

private theorem extVal {x y : FourCost} (prep : x.prep.val = y.prep.val) (peak : x.peak.val = y.peak.val)
    (work : x.work.val = y.work.val) (mem : x.mem.val = y.mem.val) : x = y := by
  cases x
  cases y
  congr <;> apply Subtype.ext <;> assumption

private theorem max_zero_left (a : NQ) : max (⟨0, by decide⟩ : NQ) a = a := by
  apply Subtype.ext
  change max (0 : Rat) a.val = a.val
  rw [Rat.max_def, ite_eq_left a.property]

private theorem max_zero_right (a : NQ) : max a (⟨0, by decide⟩ : NQ) = a :=
  Subtype.ext (Rat.le_antisymm (nqMax_le.mpr ⟨Rat.le_refl, a.property⟩)
    (nqMax_left _ _))

/-- Zero is a left identity for composition. -/
theorem zero_add (charge : FourCost) : zero.add charge = charge :=
  extVal (Rat.zero_add _) (congrArg Subtype.val (max_zero_left _))
    (Rat.zero_add _) (congrArg Subtype.val (max_zero_left _))

/-- Zero is a right identity for composition. -/
theorem add_zero (charge : FourCost) : charge.add zero = charge :=
  extVal (Rat.add_zero _) (congrArg Subtype.val (max_zero_right _))
    (Rat.add_zero _) (congrArg Subtype.val (max_zero_right _))

private theorem nqMax_assoc (a b c : NQ) : max (max a b) c = max a (max b c) := by
  apply Subtype.ext
  apply Rat.le_antisymm
  · exact nqMax_le.mpr ⟨nqMax_le.mpr ⟨nqMax_left _ _,
      Rat.le_trans (nqMax_left b c) (nqMax_right _ _)⟩,
      Rat.le_trans (nqMax_right b c) (nqMax_right _ _)⟩
  · exact nqMax_le.mpr ⟨Rat.le_trans (nqMax_left a b) (nqMax_left _ _),
      nqMax_le.mpr ⟨Rat.le_trans (nqMax_right a b) (nqMax_left _ _), nqMax_right _ _⟩⟩

/-- Sequential composition is associative. -/
theorem add_assoc (first second third : FourCost) : (first.add second).add third = first.add (second.add third) :=
  extVal (Rat.add_assoc ..) (congrArg Subtype.val (nqMax_assoc ..))
    (Rat.add_assoc ..) (congrArg Subtype.val (nqMax_assoc ..))

/-- Composition preserves the componentwise order in both arguments. -/
theorem add_le_add {first firstBound second secondBound : FourCost} (firstBelow : first.le firstBound) (secondBelow : second.le secondBound) :
    (first.add second).le (firstBound.add secondBound) :=
  ⟨Rat.le_trans (Rat.add_le_add_right.mpr firstBelow.1) (Rat.add_le_add_left.mpr secondBelow.1),
   nqMax_le.mpr ⟨Rat.le_trans firstBelow.2.1 (nqMax_left _ _),
                 Rat.le_trans secondBelow.2.1 (nqMax_right _ _)⟩,
   Rat.le_trans (Rat.add_le_add_right.mpr firstBelow.2.2.1) (Rat.add_le_add_left.mpr secondBelow.2.2.1),
   nqMax_le.mpr ⟨Rat.le_trans firstBelow.2.2.2 (nqMax_left _ _),
                 Rat.le_trans secondBelow.2.2.2 (nqMax_right _ _)⟩⟩

/-- The coordinate operations form a cost monoid. -/
def costMonoid : CostMonoid FourCost :=
  ⟨zero, add, zero_add, add_zero, add_assoc⟩

/-- Componentwise order is monotone under sequential composition. -/
def orderedCost : OrderedCost FourCost where
  toCostMonoid := costMonoid
  le := le
  le_refl := le_refl
  le_trans := le_trans
  add_le_add := add_le_add
  zero_le charge := ⟨charge.prep.property, charge.peak.property, charge.work.property, charge.mem.property⟩

/-- A bound limits the peak coordinate. -/
def peakBound : PeakBound orderedCost NQ where
  fits charge bound := charge.peak ≤ bound
  fits_le smaller fits := Rat.le_trans smaller.2.1 fits

/-- Project a charge to its scalar work. -/
def workOf (charge : FourCost) : Rat := charge.work.val

/-- The neutral charge has zero work. -/
theorem workOf_zero : workOf costMonoid.zero = 0 := rfl

/-- Sequential work is additive. -/
theorem workOf_add (first second : FourCost) :
    workOf (costMonoid.add first second) = workOf first + workOf second := rfl

/-- Charge work alone. -/
def workOnly (work : NQ) : FourCost := { zero with work }

/-- Charge one unit of preparation and the given lesson peak. -/
def lesson (peak : NQ) : FourCost := { zero with prep := nq 1, peak }

/-- Charge work and memory for a single computation cell. -/
def cell (work mem : Nat) : FourCost := ⟨nq 0, nq 0, nq work, nq mem⟩

/-- Compose cell charges when the second memory peak is at least the first. -/
theorem cell_add {firstMem secondMem : Nat} (bound : firstMem ≤ secondMem)
    (firstWork secondWork : Nat) :
    add (cell firstWork firstMem) (cell secondWork secondMem) =
      cell (firstWork + secondWork) secondMem := by
  have highest : max (nq firstMem) (nq secondMem) = nq secondMem := by
    apply Subtype.ext
    change max (firstMem : Rat) (secondMem : Rat) = _
    rw [Rat.max_def, ite_eq_left (Rat.natCast_le_natCast.mpr bound)]
    rfl
  unfold add cell
  rw [highest]
  congr 1
  · exact Subtype.ext (Rat.zero_add 0)
  · exact Subtype.ext (Rat.natCast_add firstWork secondWork).symm

end FourCost
