import Effort

/-! Draft of a learning cost, meant to replace the effort in `Effort.lean`. It counts what the newness of each rule costs in the questions of
the skill that is being learned, and not how often anything is practised. The cost of using a skill once it is mastered is separate. -/
set_option autoImplicit false
namespace Ink
variable {Mark Question : Type} [DecidableEq Mark]

/-- What it costs that this step is new, in one way of doing a question while all the `new` steps are new. Until its last use the learner
keeps it in mind through every moment of the other moves. Using it takes a moment for each part of the cue, with the parts looked at so far
in mind, the act, and the options that the act rules out. -/
def charge (all new : List (Step Mark)) (step : Step Mark) : Work Mark → List (Move Mark) → Nat
  | _, [] => 0
  | work, move :: later =>
    (if move.step = step then step.cue * (1 + ruledOut all work move.act) + step.cue * (step.cue + 1) / 2
      else if later.any (·.step = step) then move.moments new else 0) + charge all new step (work.after move.act) later

/-- A distribution: questions with weights. -/
abbrev Weights (Question : Type) := List (Question × Rat)

variable (subject : Subject Mark Question)

def expected (all : List (Step Mark)) (count : Nat) (weights : Weights Question) (value : Question → List (Move Mark) → Rat) : Rat :=
  (weights.map fun pair => pair.2 * mean all (value pair.1) count (subject.start pair.1)).sum

/-- The cost of learning one new step: what its newness costs in the questions that use it, on average. -/
def stepCost (all new : List (Step Mark)) (count : Nat) (weights : Weights Question) (step : Step Mark) : Rat :=
  expected subject all count weights (fun question way => (charge all new step (subject.start question) way : Nat)) /
    expected subject all count weights (fun _ way => if way.any (·.step = step) then 1 else 0)

def cost (all new : List (Step Mark)) (count : Nat) (weights : Weights Question) (steps : List (Step Mark)) : Rat :=
  (steps.map (stepCost subject all new count weights)).sum

theorem charge_mono {all less more : List (Step Mark)} (sub : ∀ step ∈ less, step ∈ more) (step : Step Mark) : ∀ (work : Work Mark) (way : List (Move Mark)),
    charge all less step work way ≤ charge all more step work way
  | _, [] => Nat.le_refl _
  | work, move :: later => by
    have rest := charge_mono (all := all) sub step (work.after move.act) later
    have : move.moments less ≤ move.moments more := by
      unfold Move.moments; have := sub move.step; split <;> split <;> simp_all
    unfold charge; split
    · omega
    · split <;> omega

theorem expected_mono {all : List (Step Mark)} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 ≤ pair.2)
    {one other : Question → List (Move Mark) → Rat} (less : ∀ question way, one question way ≤ other question way) :
    expected subject all count weights one ≤ expected subject all count weights other :=
  sum_le_sum _ _ _ fun pair member => Rat.mul_le_mul_of_nonneg_left (mean_mono _ _ _ _ fun way _ => less pair.1 way) (fair pair member)

theorem nonneg_inv {all : List (Step Mark)} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 ≤ pair.2) (step : Step Mark) :
    0 ≤ (expected subject all count weights (fun _ way => if way.any (·.step = step) then 1 else 0))⁻¹ := by
  have zero : expected subject all count weights (fun _ _ => 0) = 0 := by
    unfold expected
    have : (weights.map fun pair => pair.2 * mean all (fun _ => 0) count (subject.start pair.1)) = weights.map fun _ => 0 :=
      List.map_congr_left fun pair _ => by rw [mean_zero]; exact Rat.mul_zero _
    rw [this]
    have : ∀ items : Weights Question, (items.map fun _ => (0 : Rat)).sum = 0 := by
      intro items; induction items with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, Rat.add_zero]
    exact this weights
  have low : 0 ≤ expected subject all count weights (fun _ way => if way.any (·.step = step) then 1 else 0) := by
    have := expected_mono subject (all := all) (count := count) fair (one := fun _ _ => 0) (other := fun _ way => if way.any (·.step = step) then 1 else 0)
      fun _ way => by split <;> decide
    rwa [zero] at this
  rcases Rat.le_iff_lt_or_eq.mp low with more | same
  · exact Rat.le_of_lt (Rat.inv_pos.mpr more)
  · rw [← same, Rat.inv_zero]; exact Rat.le_refl

/-- Learning steps while others are new too costs at least as much as learning them with the others mastered. -/
theorem cost_mono {all less more : List (Step Mark)} (sub : ∀ step ∈ less, step ∈ more) {count : Nat} {weights : Weights Question}
    (fair : ∀ pair ∈ weights, 0 ≤ pair.2) (steps : List (Step Mark)) :
    cost subject all less count weights steps ≤ cost subject all more count weights steps := by
  refine sum_le_sum _ _ _ fun step _ => ?_
  unfold stepCost
  rw [Rat.div_def, Rat.div_def]
  have more_ := expected_mono subject (all := all) (count := count) fair
    (one := fun question way => ((charge all less step (subject.start question) way : Nat) : Rat))
    (other := fun question way => ((charge all more step (subject.start question) way : Nat) : Rat))
    (fun question way => Rat.natCast_le_natCast.mpr (charge_mono sub step _ way))
  exact Rat.mul_le_mul_of_nonneg_right more_ (nonneg_inv subject fair step)

/-- One skill costs at least as much as its two parts, each learned with the other mastered. -/
theorem split {all one other : List (Step Mark)} {count : Nat} {weights : Weights Question} (fair : ∀ pair ∈ weights, 0 ≤ pair.2) :
    cost subject all one count weights one + cost subject all other count weights other ≤ cost subject all (one ++ other) count weights (one ++ other) := by
  have := cost_mono subject (all := all) (count := count) (fun step (member : step ∈ one) => List.mem_append_left other member) fair one
  have := cost_mono subject (all := all) (count := count) (fun step (member : step ∈ other) => List.mem_append_right one member) fair other
  have same : cost subject all (one ++ other) count weights (one ++ other) = cost subject all (one ++ other) count weights one + cost subject all (one ++ other) count weights other := by
    simp [cost, List.map_append, List.sum_append]
  rw [same]; grind

theorem charge_same {all less more : List (Step Mark)} {step : Step Mark} : ∀ (work : Work Mark) (way : List (Move Mark)),
    ((∃ move ∈ way, move.step = step) → ∀ move ∈ way, move.step ∈ less ↔ move.step ∈ more) → charge all less step work way = charge all more step work way
  | _, [], _ => rfl
  | work, move :: later, apart => by
    have rest := charge_same (all := all) (less := less) (more := more) (step := step) (work.after move.act) later fun ⟨other, member, same⟩ one there =>
      apart ⟨other, List.mem_cons_of_mem _ member, same⟩ one (List.mem_cons_of_mem _ there)
    unfold charge; rw [rest]; congr 1
    split
    · rfl
    · split
      · rename_i later_
        obtain ⟨other, member, same⟩ := List.any_eq_true.mp later_
        have := apart ⟨other, List.mem_cons_of_mem _ member, by simpa using same⟩ move List.mem_cons_self
        unfold Move.moments; simp [this]
      · rfl

/-- When no question uses steps of both parts, one skill costs exactly as much as the two parts. -/
theorem split_same {all one other : List (Step Mark)} {count : Nat} {weights : Weights Question}
    (apart : ∀ pair ∈ weights, ∀ way, Way all (subject.start pair.1) way →
      ¬ ((∃ move ∈ way, move.step ∈ one) ∧ ∃ move ∈ way, move.step ∈ other)) :
    cost subject all (one ++ other) count weights (one ++ other) = cost subject all one count weights one + cost subject all other count weights other := by
  have part : ∀ {part : List (Step Mark)}, (∀ pair ∈ weights, ∀ way, Way all (subject.start pair.1) way → ∀ step ∈ part, (∃ move ∈ way, move.step = step) →
      ∀ move ∈ way, move.step ∈ part ↔ move.step ∈ one ++ other) → cost subject all (one ++ other) count weights part = cost subject all part count weights part := by
    intro part alone
    refine congrArg List.sum (List.map_congr_left fun step member => ?_)
    unfold stepCost; congr 1
    refine congrArg List.sum (List.map_congr_left fun pair there => congrArg _ (mean_congr fun way can => ?_))
    exact congrArg (Nat.cast (R := Rat)) (charge_same _ way fun used move here => alone pair there way can step member used move here).symm
  have whole : cost subject all (one ++ other) count weights (one ++ other) = cost subject all (one ++ other) count weights one + cost subject all (one ++ other) count weights other := by
    simp [cost, List.map_append, List.sum_append]
  rw [whole, part, part]
  · intro pair there way can step member ⟨used, here, same⟩ move moved
    have := apart pair there way can
    grind
  · intro pair there way can step member ⟨used, here, same⟩ move moved
    have := apart pair there way can
    grind
#print axioms split
#print axioms split_same
end Ink
