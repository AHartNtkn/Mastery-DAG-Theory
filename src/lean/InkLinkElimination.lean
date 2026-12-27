import InkControlPruning

/-! Normalization of a study schedule to its acquisitions and final standing link. -/

set_option autoImplicit false

namespace Ink.Control

open SkillModel Contracts

variable {limits : Limits}

private theorem Step.with_entry {memory : Memory limits} {state next : State limits}
    {interval : Interval} (stepped : Step memory state interval next)
    (entry : Option (Term limits)) : Step { memory with entry := entry } state interval next := by
  cases stepped <;> constructor <;> assumption

private theorem Run.with_entry {memory : Memory limits} {state next : State limits}
    {trace : Trace} (ran : Run memory state trace next) (entry : Option (Term limits)) :
    Run { memory with entry := entry } state trace next := by
  induction ran with
  | refl state => exact .refl state
  | step head _ tail => exact .step (head.with_entry entry) tail

private theorem runs_with_entry {memory : Memory limits} {term : Term limits}
    {input output : Board limits} {accepted : Bool} (entry : Option (Term limits)) :
    Runs { memory with entry := entry } term input output accepted ↔
      Runs memory term input output accepted := by
  constructor
  · rintro ⟨trace, ran⟩
    exact ⟨trace, ran.with_entry memory.entry⟩
  · rintro ⟨trace, ran⟩
    exact ⟨trace, ran.with_entry entry⟩

namespace Study

private theorem after_with_entry (memory : Memory limits) (entry : Option (Term limits))
    (scope : Scope limits) (term : Term limits) (reply : Bool) :
    After { memory with entry := entry } scope term reply = After memory scope term reply := by
  funext board
  simp only [After, runs_with_entry]

private theorem completed_with_entry (memory : Memory limits) (entry : Option (Term limits))
    (term : Term limits) :
    Completed { memory with entry := entry } term = Completed memory term := by
  funext board
  simp only [Completed, runs_with_entry]

private theorem SweepHead.with_entry {memory : Memory limits} {scope : Scope limits}
    {sensor : Sensor limits} {body : Term limits} {board : Board limits}
    (reached : SweepHead memory scope sensor body board) (entry : Option (Term limits)) :
    SweepHead { memory with entry := entry } scope sensor body board := by
  induction reached with
  | entry initial => exact .entry initial
  | advance _ observed ran previous => exact .advance previous observed ((runs_with_entry entry).mpr ran)

private theorem sweepHead_with_entry (memory : Memory limits) (entry : Option (Term limits))
    (scope : Scope limits) (sensor : Sensor limits) (body : Term limits) :
    SweepHead { memory with entry := entry } scope sensor body = SweepHead memory scope sensor body := by
  funext board
  exact propext ⟨fun reached => reached.with_entry memory.entry, fun reached => reached.with_entry entry⟩

private theorem Derives.with_entry {prices : Weights} {earlier resulting : Memory limits}
    {mode : Mode} {scope : Scope limits} {term : Term limits} {work peak : Nat}
    (study : Derives prices earlier resulting mode scope term work peak)
    (entry : Option (Term limits)) :
    Derives prices { earlier with entry := entry } { resulting with entry := entry }
      mode scope term work peak := by
  induction study with
  | stop => exact .stop
  | decline => exact .decline
  | move _ tail => exact .move tail
  | lookup _ tail => exact .lookup tail
  | occupied _ tail => exact .occupied tail
  | branch allowed _ arms => exact .branch allowed arms
  | sweep _ _ body tail =>
    exact .sweep (by simpa only [sweepHead_with_entry]) (by simpa only [sweepHead_with_entry])
  | «recall» allowed => exact .recall allowed
  | call known _ _ _ callee success decline =>
    exact .call known callee (by simpa only [after_with_entry]) (by simpa only [after_with_entry])
  | reuse invoked known _ _ outline tail =>
    exact .reuse invoked known outline (by simpa only [after_with_entry])

private theorem Learns.acquire_with_entry {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {memory : Memory limits} {term : Term limits} {cost : SkillCost}
    (learned : Learns prices capacity permits memory (.acquire term) (install memory term) cost)
    (entry : Option (Term limits)) :
    Learns prices capacity permits { memory with entry := entry } (.acquire term)
      { install memory term with entry := entry } cost := by
  cases learned with
  | acquire permitted fresh fits study =>
    refine Learns.acquire (before := { memory with entry := entry }) permitted fresh fits ?_
    change Derives prices { memory with entry := entry } { install memory term with entry := entry }
      .study (Completed { install memory term with entry := entry } term) term _ _
    simpa only [completed_with_entry] using study.with_entry entry

/-- `isLink` identifies standing-entry link steps. -/
def StudyStep.isLink : StudyStep limits → Bool
  | .acquire _ => false
  | .link _ => true

private theorem Schedule.drop_links {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total) (entry : Option (Term limits)) :
    ∃ acquisitions,
      Schedule prices capacity permits { before with entry := entry }
        (steps.filter fun step => !step.isLink) { final with entry := entry } acquisitions ∧
      SkillCost.le acquisitions total ∧
      acquisitions.investment + (steps.countP StudyStep.isLink) * (prices.tick + prices.bind) =
        total.investment ∧
      (final.entry ≠ before.entry → 0 < steps.countP StudyStep.isLink) := by
  induction schedule with
  | done => exact ⟨_, .done, SkillCost.orderedCost.le_refl _, by simp [SkillCost.zero], by simp⟩
  | next change _ shorten =>
    obtain ⟨acquisitions, retained, cheaper, investment, changed⟩ := shorten
    cases change with
    | acquire permitted fresh fits study =>
      refine ⟨_, .next ((Learns.acquire permitted fresh fits study).acquire_with_entry entry) retained,
        SkillCost.orderedCost.add_le_add (SkillCost.orderedCost.le_refl _) cheaper, ?_, ?_⟩
      · simp only [List.countP_cons, StudyStep.isLink, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          SkillCost.add]
        rw [Nat.add_assoc, investment]
      · simpa [StudyStep.isLink, install] using changed
    | link _ _ =>
      refine ⟨acquisitions, retained, ?_, ?_, by simp [StudyStep.isLink]⟩
      · refine SkillCost.orderedCost.le_trans cheaper ?_
        change SkillCost.le _ _
        simp [linkCharge, SkillCost.le, SkillCost.add, SkillCost.studyCharge, Nat.le_max_right]
      · simp only [List.countP_cons, StudyStep.isLink, ↓reduceIte, Nat.add_mul,
          Nat.one_mul, linkCharge, SkillCost.add, SkillCost.studyCharge]
        rw [← Nat.add_assoc, investment, Nat.add_comm]

private theorem Schedule.append {prices : Weights} {capacity : Nat} {permits : Term limits → Prop}
    {before between final : Memory limits} {first second : List (StudyStep limits)}
    {firstCost secondCost : SkillCost}
    (initial : Schedule prices capacity permits before first between firstCost)
    (remaining : Schedule prices capacity permits between second final secondCost) :
    Schedule prices capacity permits before (first ++ second) final (firstCost.add secondCost) := by
  induction initial with
  | done =>
    have zeroCost : SkillCost.zero.add secondCost = secondCost := SkillCost.orderedCost.zero_add _
    simpa only [List.nil_append, zeroCost] using remaining
  | @next _ _ _ charge _ _ total change _ later =>
    have addCost : (charge.add total).add secondCost = charge.add (total.add secondCost) :=
      SkillCost.orderedCost.add_assoc charge total secondCost
    rw [addCost]
    exact .next change (later remaining)

/-- Every schedule from empty memory can keep its acquisitions in order and
install its final entry at the end. The new schedule reaches the same memory
at no greater cost. Investment falls strictly if the original schedule has
at least two links. -/
theorem Schedule.keep_final_link {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {steps : List (StudyStep limits)}
    {final : Memory limits} {total : SkillCost}
    (schedule : Schedule prices capacity permits empty steps final total) :
    ∃ replacement,
      Schedule prices capacity permits empty
        ((steps.filter fun step => !step.isLink) ++ (final.entry.toList.map StudyStep.link))
        final replacement ∧
      SkillCost.le replacement total ∧
      (2 ≤ steps.countP StudyStep.isLink → replacement.investment < total.investment) := by
  have positive : 0 < prices.tick + prices.bind :=
    Nat.lt_of_lt_of_le prices.positive.1 (Nat.le_add_right _ _)
  obtain ⟨acquisitions, retained, cheaper, investment, linked⟩ := schedule.drop_links none
  cases final with
  | mk procedures entry =>
    cases entry with
    | none =>
      refine ⟨acquisitions, by simpa [empty] using retained, cheaper, ?_⟩
      intro twice
      have paid := Nat.mul_pos (by omega : 0 < steps.countP StudyStep.isLink) positive
      omega
    | some term =>
      have known := schedule.entry_known (by simp [empty]) term rfl
      have installEntry := Learns.link (prices := prices) (capacity := capacity) (permits := permits)
        (before := ⟨procedures, none⟩) known (by simp)
      have finalLink := Schedule.next installEntry Schedule.done
      have lowerPeak := (schedule.entry_paid rfl (by simp)).2
      have atLeastOne := linked (by simp [empty])
      have oneLinkPaid := Nat.mul_le_mul_right (prices.tick + prices.bind) (Nat.succ_le_of_lt atLeastOne)
      refine ⟨_, retained.append finalLink, ?_, ?_⟩
      · obtain ⟨_, peak, time, live, marks⟩ := cheaper
        simp only [linkCharge, SkillCost.le, SkillCost.add, SkillCost.studyCharge, SkillCost.zero, Nat.add_zero,
          Nat.max_zero, Nat.max_le]
        exact ⟨by omega, ⟨peak, lowerPeak⟩, time, live, marks⟩
      · intro twice
        have twoLinksPaid := Nat.mul_le_mul_right (prices.tick + prices.bind) twice
        simp only [linkCharge, SkillCost.add, SkillCost.studyCharge, SkillCost.zero, Nat.add_zero]
        omega

/-- Eliminating extra paid links strictly improves a solving schedule's
footprint when the task family has a valid display. -/
theorem strict_link_elimination {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    {prices : Weights} {law : Overlap.Law} {capacity : Nat} {repertoire : List (Term limits)}
    {steps : List (StudyStep limits)} {final : Memory limits} {total : SkillCost}
    (schedule : Schedule prices capacity (· ∈ repertoire) empty steps final total)
    (solves : Solves representations prices law final)
    (inhabited : Nonempty (Σ tag, (representations tag).ValidDisplay))
    (multiple : 2 ≤ steps.countP StudyStep.isLink) :
    ∃ replacement,
      Catalog.Feasible representations prices law capacity repertoire
        (checks representations prices law final replacement) ∧
      Order.Includes (Order.Hull CheckLe (checks representations prices law final total))
        (checks representations prices law final replacement) ∧
      ¬ Order.Includes (Order.Hull CheckLe (checks representations prices law final replacement))
        (checks representations prices law final total) := by
  obtain ⟨replacement, shortened, cheaper, investment⟩ := schedule.keep_final_link
  exact ⟨replacement, ⟨_, final, replacement, shortened, solves, rfl⟩,
    strict_checks_of_lower_preparation representations solves inhabited cheaper (investment multiple)⟩

end Study

end Ink.Control
