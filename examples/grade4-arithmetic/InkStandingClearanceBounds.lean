import InkWorkspace

/-! Bounds for worksheet procedures whose repeated bodies do not move up. -/

set_option autoImplicit false

namespace Ink.Procedure

variable {limits : Limits}

/-- The first coordinate bounds the vertical cursor displacement on return.
The second bounds every accessed site's height above the entry cursor. -/
def verticalBounds : Code limits → Option (Int × Int)
  | .stop => some (0, 0)
  | .move step rest => do
    let (rise, access) ← verticalBounds rest
    return (step.val.2 + rise, step.val.2 + access)
  | .inferAt table rest => do
    let (rise, access) ← verticalBounds rest
    return (rise, ((table.target :: table.inputs).map (fun p => p.val.2)).foldl max access)
  | .require sensor rest => do
    let (rise, access) ← verticalBounds rest
    return (rise, max (sensorPort sensor).val.2 access)
  | .sweep sensor body rest => do
    let (bodyRise, bodyAccess) ← verticalBounds body
    let (restRise, restAccess) ← verticalBounds rest
    if bodyRise ≤ 0 then return (restRise, max (sensorPort sensor).val.2 (max bodyAccess restAccess))
    else none

private theorem height_fold {z : Int} {sites : List Int} (h : z ∈ sites) (start : Int) :
    z ≤ sites.foldl max start := by
  induction sites generalizing start with
  | nil => simp at h
  | cons head tail ih =>
    have monotone : ∀ (xs : List Int) (v : Int), v ≤ xs.foldl max v := by
      intro xs
      induction xs with
      | nil => intro v; exact Int.le_refl v
      | cons a xs ih => intro v; exact Int.le_trans (Int.le_max_left _ _) (ih _)
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_trans (Int.le_max_right _ _) (monotone tail _)
    · exact ih h _

private theorem height_initial (sites : List Int) (start : Int) :
    start ≤ sites.foldl max start := by
  induction sites generalizing start with
  | nil => exact Int.le_refl start
  | cons head tail ih => exact Int.le_trans (Int.le_max_left _ _) (ih _)

private theorem successful_height {fuel : Nat} {code : Code limits} {input output : Board limits}
    {actions : List (Action limits)} {trace : SkillModel.Trace (Code limits)} {rise access ceiling : Int}
    (bounds : verticalBounds code = some (rise, access))
    (within : input.pos.2 + access ≤ ceiling)
    (ran : evaluate fuel code input = some ((output, true), actions, trace)) :
    output.pos.2 ≤ input.pos.2 + rise ∧ confines (fun p => p.2 ≤ ceiling) input.pos actions := by
  induction fuel generalizing code input output actions trace rise access with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases code <;> rw [evaluate] at ran
    all_goals try split at ran
    all_goals
      simp only [verticalBounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran bounds
    · obtain ⟨⟨rfl,_⟩,rfl,rfl⟩ := ran
      obtain ⟨rfl,rfl⟩ := bounds
      exact ⟨by omega, trivial⟩
    · rename_i step rest
      obtain ⟨⟨r,a⟩, checked, rfl, rfl⟩ := bounds
      obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have next := ih checked (by simpa [shift, Int.add_assoc] using within) follow
      exact ⟨by simpa [shift, Int.add_assoc] using next.1, by
        exact ⟨by simp [observedAt], next.2⟩⟩
    · rename_i table rest
      obtain ⟨⟨r,a⟩, checked, rfl, rfl⟩ := bounds
      obtain ⟨updated,written,⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have same : updated.pos = input.pos := by
        unfold fill at written
        simp only [bind, Option.bind_eq_some_iff, pure] at written
        obtain ⟨_,_,_,_,_,_,h⟩ := written
        cases h
        rfl
      dsimp at within
      have le := height_initial ((table.target :: table.inputs).map (fun p => p.val.2)) a
      have next := ih checked (by rw [same]; omega) follow
      refine ⟨by simpa [same] using next.1, ?_⟩
      refine ⟨?_, by simpa [afterAction, same] using next.2⟩
      intro p hp
      obtain ⟨site, mem, rfl⟩ := List.mem_map.mp hp
      have mapped := List.mem_map_of_mem (f := fun q : Offset limits => q.val.2) mem
      have bound := height_fold mapped a
      change input.pos.2 + site.val.2 ≤ ceiling
      omega
    · rename_i sensor rest h
      obtain ⟨⟨r,a⟩, checked, rfl, rfl⟩ := bounds
      obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      dsimp at within
      have low := Int.le_max_right (sensorPort sensor).val.2 a
      have next := ih checked (by omega) follow
      refine ⟨next.1, ?_⟩
      refine ⟨?_, next.2⟩
      intro p hp
      have eq : p = shift input.pos (sensorPort sensor).val := by simpa [observedAt] using hp
      subst p
      have low := Int.le_max_left (sensorPort sensor).val.2 a
      change input.pos.2 + (sensorPort sensor).val.2 ≤ ceiling
      omega
    · simp at ran
    · rename_i sensor body rest h
      obtain ⟨⟨br, ba⟩, checkedBody, ⟨rr, ra⟩, checkedRest, result⟩ := bounds
      split at result
      next noRise =>
        obtain ⟨rfl,rfl⟩ := Option.some.inj result
        obtain ⟨⟨⟨middle,passed⟩,front,_⟩,tried,tail⟩ := ran
        cases passed <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at tail
        · obtain ⟨_, rfl, ⟨_, impossible⟩, _⟩ := tail
        · obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := tail
          have bodyLow : ba ≤ max (sensorPort sensor).val.2 (max ba ra) :=
            Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
          have first := ih checkedBody (by omega) tried
          have sweepAgain : verticalBounds (.sweep sensor body rest) =
              some (rr, max (sensorPort sensor).val.2 (max ba ra)) := by
            simp [verticalBounds, checkedBody, checkedRest, noRise, bind, pure]
          have later := ih sweepAgain (by omega) follow
          refine ⟨by omega, ?_⟩
          refine ⟨?_, (confines_append _ _ _ _).mpr ⟨first.2, ?_⟩⟩
          · intro p hp
            have eq : p = shift input.pos (sensorPort sensor).val := by simpa [observedAt] using hp
            subst p
            have low := Int.le_max_left (sensorPort sensor).val.2 (max ba ra)
            change input.pos.2 + (sensorPort sensor).val.2 ≤ ceiling
            omega
          · change confines _ (finalSite input.pos front) (.sweepReturn true :: _)
            rw [evaluate_finalSite tried]
            exact ⟨by simp [observedAt], later.2⟩
      next => contradiction
    · rename_i sensor body rest h
      obtain ⟨⟨br, ba⟩, checkedBody, ⟨rr, ra⟩, checkedRest, result⟩ := bounds
      split at result
      next noRise =>
        obtain ⟨rfl,rfl⟩ := Option.some.inj result
        obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
        have restLow : ra ≤ max (sensorPort sensor).val.2 (max ba ra) :=
          Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)
        have next := ih checkedRest (by omega) follow
        refine ⟨next.1, ?_⟩
        refine ⟨?_, next.2⟩
        intro p hp
        have eq : p = shift input.pos (sensorPort sensor).val := by simpa [observedAt] using hp
        subst p
        have low := Int.le_max_left (sensorPort sensor).val.2 (max ba ra)
        change input.pos.2 + (sensorPort sensor).val.2 ≤ ceiling
        omega
      next => contradiction

theorem confines_below {code : Code limits} {input output : Board limits}
    {actions : List (Action limits)} {rise access : Int}
    (bounds : verticalBounds code = some (rise, access))
    (ran : Runs code input (output, true) actions) :
    confines (fun p => p.2 ≤ input.pos.2 + access) input.pos actions := by
  obtain ⟨_,_,evaluated⟩ := ran
  exact (successful_height bounds (Int.le_refl _) evaluated).2

end Ink.Procedure
