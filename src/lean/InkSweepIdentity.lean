import InkReuse

/-! Literal guard keys distinguish the bodies of singly mastered sweeps. -/

set_option autoImplicit false

namespace Ink

open SkillModel

variable {limits : Limits}

/-- A guard key in an outline has a body strictly smaller than the consumer code. -/
private theorem sweep_body_smaller (sensor : Sensor limits) (body program : Code limits)
    (moment : Event limits) (occurs : moment ∈ outline program)
    (direct : moment.direct = some (.sweep sensor body .stop)) :
    sizeOf body < sizeOf program := by
  induction program generalizing moment with
  | stop => simp [outline] at occurs
  | move step rest ih =>
    rcases List.mem_cons.mp occurs with rfl | remaining
    · simp [walk] at direct
    · have smaller := ih moment remaining direct
      simp; omega
  | inferAt table rest ih =>
    rcases List.mem_cons.mp occurs with rfl | remaining
    · simp [lookup] at direct
    · have smaller := ih moment remaining direct
      simp; omega
  | require guard rest ih =>
    rcases List.mem_cons.mp occurs with rfl | remaining
    · simp [probe] at direct
    · have smaller := ih moment remaining direct
      simp; omega
  | sweep guard inner rest innerIH restIH =>
    rcases List.mem_cons.mp occurs with rfl | remaining
    · obtain ⟨_, rfl⟩ := by simpa [test] using direct
      simp; omega
    rcases List.mem_append.mp remaining with insideBody | afterBody
    · obtain ⟨child, childOccurs, rfl⟩ := List.mem_map.mp insideBody
      have smaller := innerIH child childOccurs direct
      simp; omega
    rcases List.mem_cons.mp afterBody with rfl | inRest
    · simp [resumeAt] at direct
    · have smaller := restIH moment inRest direct
      simp; omega

private theorem sweep_body_eq_or_smaller (sensor : Sensor limits) (body masteredBody : Code limits)
    (known : easy (machine limits) (· = .sweep sensor masteredBody .stop)
      (.sweep sensor body .stop)) :
    body = masteredBody ∨ sizeOf body < sizeOf masteredBody := by
  obtain ⟨program, rfl, moment, occurs, direct⟩ := known
  change moment ∈ outline (.sweep sensor masteredBody .stop) at occurs
  rcases List.mem_cons.mp occurs with rfl | remaining
  · left
    simpa [test, eq_comm] using direct
  rcases List.mem_append.mp remaining with insideBody | afterBody
  · right
    obtain ⟨child, childOccurs, rfl⟩ := List.mem_map.mp insideBody
    exact sweep_body_smaller sensor body masteredBody child childOccurs direct
  simp [outline] at afterBody
  subst moment
  simp [resumeAt] at direct

private theorem sweep_outer_easy (sensor : Sensor limits) (body : Code limits) :
    easy (machine limits) (· = .sweep sensor body .stop) (.sweep sensor body .stop) :=
  ⟨_, rfl, test sensor body, List.mem_cons_self, rfl⟩

private theorem sweep_cold_eq_zero_iff (mastered : MasteryState (Code limits))
    (sensor : Sensor limits) (body : Code limits) :
    cold (machine limits) mastered (.sweep sensor body .stop) = 0 ↔
      easy (machine limits) mastered (.sweep sensor body .stop) := by
  classical
  simp [cold, machine, demand]

/-- Singleton sweeps with the same sensor give equal study work for every fixed
consumer exactly when their literal bodies agree. Mastery states are given. -/
theorem sweep_study_work_eq_iff (weights : Weights) (sensor : Sensor limits)
    (first second : Code limits) :
    (∀ consumer : Code limits,
      (study (machine limits) weights (· = .sweep sensor first .stop) consumer).work =
      (study (machine limits) weights (· = .sweep sensor second .stop) consumer).work) ↔
      first = second := by
  constructor
  · intro sameWork
    have firstEasyInSecond :
        easy (machine limits) (· = .sweep sensor second .stop) (.sweep sensor first .stop) := by
      apply (sweep_cold_eq_zero_iff _ sensor first).mp
      exact (study_work_le_iff_easy_zero weights).mp
        (fun consumer => Nat.le_of_eq (sameWork consumer).symm) _ (sweep_outer_easy sensor first)
    have secondEasyInFirst :
        easy (machine limits) (· = .sweep sensor first .stop) (.sweep sensor second .stop) := by
      apply (sweep_cold_eq_zero_iff _ sensor second).mp
      exact (study_work_le_iff_easy_zero weights).mp
        (fun consumer => Nat.le_of_eq (sameWork consumer)) _ (sweep_outer_easy sensor second)
    rcases sweep_body_eq_or_smaller sensor first second firstEasyInSecond with equal | smaller
    · exact equal
    rcases sweep_body_eq_or_smaller sensor second first secondEasyInFirst with equal | smaller'
    · exact equal.symm
    · omega
  · rintro rfl consumer
    rfl

end Ink
