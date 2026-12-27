import InkOverlap

/-! Equal compatible-rival counts can conceal different concentrations of cue support. -/

set_option autoImplicit false

namespace Ink.Overlap.Controls

private abbrev Cue := Observation Nat Unit
private abbrev Memory := List (Association Nat Unit Nat)

private def cue (roles : List Nat) : Cue := roles.map fun role => (role, ())
private def observed : Cue := cue [0, 1, 2, 3]

private def concentrated : Memory := [(observed, 0), (cue [0, 1, 2, 4], 1), (cue [3, 5, 6, 7], 2)]
private def distributed : Memory := [(observed, 0), (cue [0, 1, 4, 5], 1), (cue [2, 3, 6, 7], 2)]
private def concentratedExtra : Memory := concentrated ++ [(cue [8, 9, 10, 11], 3)]
private def distributedExtra : Memory := distributed ++ [(cue [0, 8, 9, 10], 3)]

/-- Both two-rival reads have the same individual counts and different compatible support. -/
theorem concentrated_distributed_profiles :
    profile concentrated observed 0 = ⟨[1, 3], [1, 1, 1, 1]⟩ ∧
    profile distributed observed 0 = ⟨[2, 2], [1, 1, 1, 1]⟩ := by
  cbv <;> simp

/-- Every old additive law ties the two-rival reads. -/
theorem additive_tie (r : Nat) (g : Nat → Nat) (positive : 0 < r) (zero : g 0 = 0)
    (monotone : ∀ {a b}, a ≤ b → g a ≤ g b) :
    (additiveLaw r g positive zero monotone).price (profile concentrated observed 0) =
      (additiveLaw r g positive zero monotone).price (profile distributed observed 0) := by
  rw [concentrated_distributed_profiles.1, concentrated_distributed_profiles.2]
  rfl

/-- Each memory has a third rival cue, visible only in the distributed read. -/
theorem extra_rival_profiles :
    profile concentratedExtra observed 0 = ⟨[1, 3], [1, 1, 1, 1]⟩ ∧
    profile distributedExtra observed 0 = ⟨[1, 2, 2], [1, 1, 1, 2]⟩ := by
  cbv <;> simp

/-- Every old additive law prices the distributed read strictly higher with the third cue. -/
theorem additive_reversal_side (r : Nat) (g : Nat → Nat) (positive : 0 < r) (zero : g 0 = 0)
    (monotone : ∀ {a b}, a ≤ b → g a ≤ g b) :
    (additiveLaw r g positive zero monotone).price (profile concentratedExtra observed 0) <
      (additiveLaw r g positive zero monotone).price (profile distributedExtra observed 0) := by
  rw [extra_rival_profiles.1, extra_rival_profiles.2]
  simp only [additiveLaw, Profile.compatibleRivals, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have counts := monotone (by decide : 1 ≤ 2)
  omega

/-- Cubic support prices the concentrated read higher even with the extra distributed rival. -/
theorem cubic_reversal :
    cubicSupportLaw.price (profile concentratedExtra observed 0) = 30 ∧
    cubicSupportLaw.price (profile distributedExtra observed 0) = 20 := by
  cbv <;> simp

/-- Separate cues for one rival cannot pool support, repeated facts do not add support,
and an incompatible cue contributes only to the individual counts. -/
theorem single_cue_support :
    profile (Role := Nat) (Value := Bool) (Response := Nat)
      [([(0, true), (0, true)], 1), ([(1, true)], 1), ([(0, true), (1, false)], 2)]
      [(0, true), (1, true), (0, true)] 0 = ⟨[1], [1, 2]⟩ := by
  cbv <;> simp

end Ink.Overlap.Controls
