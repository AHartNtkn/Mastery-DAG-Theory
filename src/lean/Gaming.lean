import Std

/-! Draft. All comparisons concern candidates for the same fixed target.
Lower scores win. The intended preference is supplied independently. -/

namespace Gaming

variable {C O : Type}

def Aligned (observe : C → O) (score : O → Nat) (better : C → C → Prop) : Prop :=
  ∀ x y, score (observe x) < score (observe y) → better x y

/-- Even a single unbounded class cannot strictly outrank any candidate
when the intended preference is strictly less total burden. -/
theorem cannotWin (observe : C → O) (score : O → Nat) (burden : C → Nat)
    (safe : Aligned observe score (fun x y => burden x < burden y))
    (x y : C) (hidden : ∀ k, ∃ z, observe z = observe x ∧ k ≤ burden z) :
    ¬ score (observe x) < score (observe y) := by
  obtain ⟨z, same, high⟩ := hidden (burden y)
  intro win
  exact Nat.not_lt_of_ge high (safe z y (same.symm ▸ win))

/-- With independently established bounds we can safely approve some edits.
Overlapping ranges yield no conclusion from this test. -/
theorem approve (observe : C → O) (burden : C → Nat) (lo hi : O → Nat)
    (bounds : ∀ x, lo (observe x) ≤ burden x ∧ burden x ≤ hi (observe x))
    (new old : C) (gap : hi (observe new) < lo (observe old)) :
    burden new < burden old :=
  Nat.lt_of_le_of_lt (bounds new).2 (Nat.lt_of_lt_of_le gap (bounds old).1)

-- All courses teach the same fixed facts. Each lesson includes one compulsory
-- drill and any number of repetitions. The toy preference minimizes drill count.
structure Course where
  firstExtra : Nat
  laterExtras : List Nat

def lessons (x : Course) := 1 + x.laterExtras.length
def drills (x : Course) := lessons x + x.firstExtra + x.laterExtras.sum

/-- A lesson-count score cannot certify even one strict improvement here. -/
theorem countMustTie (score : Nat → Nat)
    (safe : Aligned lessons score (fun x y => drills x < drills y))
    (x y : Course) : score (lessons x) = score (lessons y) := by
  have hidden (a : Course) (k : Nat) : ∃ z, lessons z = lessons a ∧ k ≤ drills z := by
    refine ⟨{ a with firstExtra := k }, rfl, ?_⟩
    simp only [drills, lessons]
    omega
  exact Nat.le_antisymm
    (Nat.le_of_not_lt (cannotWin lessons score drills safe y x (hidden y)))
    (Nat.le_of_not_lt (cannotWin lessons score drills safe x y (hidden x)))

-- Merging two short lessons into one can still increase the total.
example : lessons ⟨2, []⟩ < lessons ⟨0, [0]⟩ ∧ drills ⟨2, []⟩ > drills ⟨0, [0]⟩ := by
  decide

end Gaming
