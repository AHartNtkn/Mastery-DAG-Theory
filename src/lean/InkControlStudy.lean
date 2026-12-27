import InkExecution

/-! Acquisition and family assessment for the controller in
`docs/research/responses/ink-cognitive-control.md`. Ordinary Ink intervals and
whole-prefix preparation follow `InkMachine` and `InkPreparation`. The
recognition law supplies execution rivalry prices in place of `Weights.rival`. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits}

/-- An outline can count new bindings as well as physical activity, or count physical activity alone. -/
inductive Mode where
  | study
  | physical

private def binding (prices : Weights) (mode : Mode) (demand : Nat) : Nat :=
  match mode with
  | .study => prices.bind * demand
  | .physical => 0

private def focus (prices : Weights) (mode : Mode) (demand : Nat) : Nat :=
  match mode with
  | .study => prices.focus * demand
  | .physical => 0

open Classical in
/-- The binding demand of a branch is one for a primitive test and otherwise
the number of cases, with a lower bound of one. -/
noncomputable def branchDemand (branch : Term limits) (cases : Nat) : Nat :=
  if PrimitiveTest branch then 1 else max 1 cases

open Classical in
/-- The distinct continuations written in a branch. -/
noncomputable def distinctArms {field : Field limits} (cases : Cases field)
    (arms : {observed // observed ∈ cases.samples} → Term limits) : List (Term limits) :=
  (cases.samples.attach.map arms).eraseDups

/-- A scope is the set of boards on entry to a piece of a procedure. -/
abbrev Scope (limits : Limits) := Board limits → Prop

/-- Boards at the next instruction after a given reply to the current procedure. -/
def After (memory : Memory limits) (scope : Scope limits) (term : Term limits)
    (reply : Bool) : Scope limits :=
  fun board => ∃ input, scope input ∧ Runs memory term input board reply

/-- A sweep head is reached on entry or after successive committing iterations. -/
inductive SweepHead (memory : Memory limits) (scope : Scope limits)
    (sensor : Sensor limits) (body : Term limits) : Scope limits where
  | entry {board} : scope board → SweepHead memory scope sensor body board
  | advance {board next} : SweepHead memory scope sensor body board →
      sees board sensor = true → Runs memory body board next true →
      SweepHead memory scope sensor body next

/-- Boards entering a distinct, explicitly written arm. -/
def ArmScope (scope : Scope limits) {field : Field limits} (cases : Cases field)
    (arms : {observed // observed ∈ cases.samples} → Term limits)
    (arm : Term limits) : Scope limits :=
  fun board => scope board ∧
    ∃ observed, field.observe board = observed.val ∧ arms observed = arm

/-- Entry boards of finite completed executions, on either reply. -/
def Completed (memory : Memory limits) (term : Term limits) : Scope limits :=
  fun input => ∃ board reply, Runs memory term input board reply

/-- A preparation derivation prices one term at its entry scope. Earlier mastery
licenses calls and intact reuse. The resulting mastery determines the boards
reached during the term's use. -/
inductive Derives (prices : Weights) (earlier resulting : Memory limits) :
    Mode → Scope limits → Term limits → Nat → Nat → Prop where
  | stop {mode scope} : Derives prices earlier resulting mode scope .stop 0 0
  | decline {mode scope} :
      Derives prices earlier resulting mode scope .decline prices.tick 0
  | move {mode scope step rest work peak}
      (tail : Derives prices earlier resulting mode
        (fun board => ∃ input, scope input ∧ board = { input with pos := shift input.pos step.val })
        rest work peak) :
      Derives prices earlier resulting mode scope (.move step rest)
        (prices.tick * (Ink.walk (limits := limits)).ticks + work) peak
  | lookup {mode scope table rest work peak}
      (tail : Derives prices earlier resulting mode
        (fun board => ∃ input, scope input ∧ fill table input = some board) rest work peak) :
      Derives prices earlier resulting mode scope (.inferAt table rest)
        (prices.tick * (Ink.lookup table).ticks + binding prices mode (max 1 table.rows.length) + work)
        (max (prices.slot * (Ink.lookup table).shared + focus prices mode (max 1 table.rows.length)) peak)
  | branch {mode scope} {field : Field limits} {cases : Cases field}
      {arms : {observed // observed ∈ cases.samples} → Term limits}
      {work peak : Term limits → Nat}
      (allowed : BranchAllowed field cases arms)
      (armPreparation : ∀ arm ∈ distinctArms cases arms, Derives prices earlier resulting mode
        (ArmScope scope cases arms arm) arm (work arm) (peak arm)) :
      Derives prices earlier resulting mode scope (.branch field cases arms)
        (prices.tick * (field.sites.length + 1) +
          binding prices mode (branchDemand (.branch field cases arms) cases.samples.length) +
          ((distinctArms cases arms).map work).sum)
        (max (prices.slot * field.sites.length +
          focus prices mode (branchDemand (.branch field cases arms) cases.samples.length))
          ((distinctArms cases arms).foldr (fun arm load => max (peak arm) load) 0))
  | sweep {mode scope sensor body rest bodyWork bodyPeak restWork restPeak}
      (child : Derives prices earlier resulting mode
        (fun board => SweepHead resulting scope sensor body board ∧ sees board sensor = true)
        body bodyWork bodyPeak)
      (tail : Derives prices earlier resulting mode
        (fun board => SweepHead resulting scope sensor body board ∧ sees board sensor = false)
        rest restWork restPeak) :
      Derives prices earlier resulting mode scope (.sweep sensor body rest)
        (prices.tick * ((Ink.test sensor .stop).ticks + (Ink.resumeAt sensor .stop).ticks) +
          binding prices mode 1 + bodyWork + restWork)
        (max (prices.slot + focus prices mode 1 + bodyPeak) restPeak)
  | recall {mode scope field}
      (allowed : field.sites.length ≤ limits.arity) :
      Derives prices earlier resulting mode scope (.recall field)
        (prices.tick * (field.sites.length + 1) + binding prices mode 1)
        (prices.slot * field.sites.length + focus prices mode 1)
  | call {mode scope target onSuccess onDecline targetWork targetPeak successWork successPeak
      declineWork declinePeak}
      (known : target ∈ earlier.procedures)
      (callee : Derives prices earlier resulting .physical scope target targetWork targetPeak)
      (success : Derives prices earlier resulting mode (After resulting scope target true)
        onSuccess successWork successPeak)
      (decline : Derives prices earlier resulting mode (After resulting scope target false)
        onDecline declineWork declinePeak) :
      Derives prices earlier resulting mode scope (.call target onSuccess onDecline)
        (prices.tick * 2 + binding prices mode 1 + targetWork + successWork + declineWork)
        (max (prices.slot + focus prices mode 1 + targetPeak) (max successPeak declinePeak))
  | reuse {scope} {source : Ink.Code limits} {rest sourceWork sourcePeak work peak}
      (invoked : ∃ board, scope board)
      (known : Term.ofCode source ∈ earlier.procedures)
      (outline : Derives prices earlier resulting .physical scope (Term.ofCode source) sourceWork sourcePeak)
      (tail : Derives prices earlier resulting .study
        (After resulting scope (Term.ofCode source) true) rest work peak) :
      Derives prices earlier resulting .study scope (Term.splice source rest)
        (sourceWork + work) (max sourcePeak peak)

/-- Study can acquire a fresh term or install a standing link to a known term. -/
inductive StudyStep (limits : Limits) where
  | acquire (term : Term limits)
  | link (term : Term limits)

/-- The memory before any study. -/
def empty : Memory limits := ⟨[], none⟩

/-- Installing an acquired term leaves existing procedures and the entry available. -/
def install (memory : Memory limits) (term : Term limits) : Memory limits :=
  { memory with procedures := term :: memory.procedures }

/-- Installing a standing link incurs a single binding at its physical work and peak. -/
def linkCharge (prices : Weights) : SkillCost :=
  SkillCost.studyCharge ⟨prices.tick + prices.bind, prices.slot + prices.focus, 0⟩

/-- One permitted step changes only long-term memory and incurs its study charge. -/
inductive Learns (prices : Weights) (capacity : Nat) (permits : Term limits → Prop) :
    Memory limits → StudyStep limits → Memory limits → SkillCost → Prop where
  | acquire {before term work peak}
      (permitted : permits term)
      (fresh : term ∉ before.procedures)
      (fits : Fits capacity (install before term))
      (study : Derives prices before (install before term) .study
        (Completed (install before term) term) term work peak) :
      Learns prices capacity permits before (.acquire term) (install before term)
        (SkillCost.studyCharge ⟨work, peak, 0⟩)
  | link {before term}
      (known : term ∈ before.procedures)
      (changed : before.entry ≠ some term) :
      Learns prices capacity permits before (.link term) { before with entry := some term }
        (linkCharge prices)

/-- A schedule is a fixed sequence of study steps, with cumulative work and peak load. -/
inductive Schedule (prices : Weights) (capacity : Nat) (permits : Term limits → Prop) :
    Memory limits → List (StudyStep limits) → Memory limits → SkillCost → Prop where
  | done {memory} : Schedule prices capacity permits memory [] memory SkillCost.zero
  | next {before step after charge remaining final total}
      (change : Learns prices capacity permits before step after charge)
      (rest : Schedule prices capacity permits after remaining final total) :
      Schedule prices capacity permits before (step :: remaining) final (charge.add total)

/-- Permitting a larger repertoire preserves a fixed study schedule and its charge. -/
theorem Schedule.mono {prices : Weights} {capacity : Nat}
    {permits permitsMore : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {charge : SkillCost}
    (schedule : Schedule prices capacity permits before steps final charge)
    (included : ∀ term, permits term → permitsMore term) :
    Schedule prices capacity permitsMore before steps final charge := by
  induction schedule with
  | done => exact .done
  | next step _ later =>
    cases step with
    | acquire permitted fresh fits study =>
      exact .next (.acquire (included _ permitted) fresh fits study) later
    | link known changed => exact .next (.link known changed) later

/-- Study preserves membership of the standing entry in the acquired procedures. -/
theorem Schedule.entry_known {prices : Weights} {capacity : Nat} {permits : Term limits → Prop}
    {before final : Memory limits} {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total)
    (known : ∀ term, before.entry = some term → term ∈ before.procedures) :
    ∀ term, final.entry = some term → term ∈ final.procedures := by
  induction schedule with
  | done => exact known
  | next change _ later =>
    apply later
    intro term entered
    cases change with
    | acquire _ _ _ _ => exact List.mem_cons_of_mem _ (known term entered)
    | link learned _ =>
      have same : _ = term := Option.some.inj entered
      simpa [← same] using learned

/-- Reaching an installed entry from an absent entry incurs at least the
link's work and peak charges. -/
theorem Schedule.entry_paid {prices : Weights} {capacity : Nat} {permits : Term limits → Prop}
    {before final : Memory limits} {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total)
    (absent : before.entry = none) (entered : final.entry.isSome) :
    prices.tick + prices.bind ≤ total.investment ∧ prices.slot + prices.focus ≤ total.peak := by
  induction schedule with
  | done => simp [absent] at entered
  | next change _ later =>
    cases change with
    | acquire _ _ _ _ =>
      obtain ⟨work, peak⟩ := later absent entered
      exact ⟨Nat.le_trans work (Nat.le_add_left _ _),
        Nat.le_trans peak (Nat.le_max_right _ _)⟩
    | link _ _ => exact ⟨Nat.le_add_right _ _, Nat.le_max_left _ _⟩

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- A settled memory serves the whole family from its standing entry. -/
def Solves (prices : Weights) (law : Overlap.Law) (memory : Memory limits) : Prop :=
  ∀ tag (display : (representations tag).ValidDisplay),
    Guarantees prices law memory display.val fun output _ =>
      (representations tag).concreteTask.accepts display
        ((representations tag).abstractOutput output)

/-- Each charge check identifies the request by its tag and semantic input. -/
abbrev Check (Input : Tag → Type) := Sigma Input × SkillCost

/-- The checks in a solved family include the charge of every submission on
every concrete display. A semantic input can admit several actual charges. -/
def checks (prices : Weights) (law : Overlap.Law) (memory : Memory limits)
    (preparation : SkillCost) : Check Input → Prop
  | ⟨⟨tag, input⟩, actual⟩ =>
      ∃ display : (representations tag).ValidDisplay, ∃ trace output,
        (representations tag).abstractInput display = input ∧
        Submitted memory display.val trace output ∧
        let execution := charge prices law trace
        actual = preparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩

/-- A smaller charge is comparable at the same tag and semantic input. -/
def CheckLe (smaller larger : Check Input) : Prop :=
  smaller.1 = larger.1 ∧ SkillCost.le smaller.2 larger.2

theorem CheckLe.refl (point : Check Input) : CheckLe point point :=
  ⟨rfl, SkillCost.orderedCost.le_refl point.2⟩

theorem CheckLe.trans {smaller middle larger : Check Input}
    (first : CheckLe smaller middle) (second : CheckLe middle larger) : CheckLe smaller larger :=
  ⟨first.1.trans second.1, SkillCost.orderedCost.le_trans first.2 second.2⟩

namespace Catalog

/-! A catalog is a menu of permitted terms. A schedule may acquire a subset
of its terms and pick a standing entry. -/

/-- A footprint comes from one fixed study sequence from empty mastery and a
single attained standing entry for every request in the family. -/
def Feasible (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (repertoire : List (Term limits)) (footprint : Check Input → Prop) : Prop :=
  ∃ steps memory preparation,
    Schedule prices capacity (· ∈ repertoire) empty steps memory preparation ∧
    Solves representations prices law memory ∧
    footprint = checks representations prices law memory preparation

/-- The family passes when one feasible footprint meets the limit in full. -/
def Passes (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (repertoire : List (Term limits)) (limit : Check Input → Prop) : Prop :=
  Order.Passes (Feasible representations prices law capacity repertoire) limit

/-- Passage checks all actual submission charges from the same study schedule. -/
theorem passes_iff_schedule {prices : Weights} {law : Overlap.Law} {capacity : Nat}
    {repertoire : List (Term limits)} {limit : Check Input → Prop} :
    Passes representations prices law capacity repertoire limit ↔
      ∃ steps memory preparation,
        Schedule prices capacity (· ∈ repertoire) empty steps memory preparation ∧
        Solves representations prices law memory ∧
        ∀ tag (display : (representations tag).ValidDisplay) trace output,
          Submitted memory display.val trace output →
          let execution := charge prices law trace
          limit ⟨⟨tag, (representations tag).abstractInput display⟩,
            preparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩⟩ := by
  constructor
  · rintro ⟨_, ⟨steps, memory, preparation, schedule, solves, rfl⟩, within⟩
    exact ⟨steps, memory, preparation, schedule, solves, fun tag display trace output submitted =>
      within _ ⟨display, trace, output, rfl, submitted, rfl⟩⟩
  · rintro ⟨steps, memory, preparation, schedule, solves, within⟩
    refine ⟨_, ⟨steps, memory, preparation, schedule, solves, rfl⟩, ?_⟩
    rintro ⟨⟨tag, input⟩, actual⟩ ⟨display, trace, output, rfl, submitted, rfl⟩
    exact within tag display trace output submitted

/-- Dominance compares feasible schedules at common prices, capacity and
semantic tasks. The representations may differ. -/
def DominatesAt
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (candidate baseline : List (Term limits)) : Prop :=
  Order.FootprintDominates CheckLe
    (Feasible representations prices law capacity candidate)
    (Feasible baselineRepresentations prices law capacity baseline)

/-- Dominance at fixed prices is preservation of passage for every downward limit. -/
theorem dominatesAt_iff_downward_limits
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (candidate baseline : List (Term limits)) :
    DominatesAt representations baselineRepresentations prices law capacity candidate baseline ↔
      ∀ limit, Order.Lower CheckLe limit →
        Passes baselineRepresentations prices law capacity baseline limit →
        Passes representations prices law capacity candidate limit :=
  (Order.exactOrder CheckLe CheckLe.refl CheckLe.trans _ _).symm

/-- Robust dominance means dominance at every common price and recognition law. -/
def Dominates
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (capacity : Nat) (candidate baseline : List (Term limits)) : Prop :=
  ∀ prices law,
    DominatesAt representations baselineRepresentations prices law capacity candidate baseline

/-- Robust dominance preserves passage for every downward limit at every common price. -/
theorem dominates_iff_downward_limits
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (capacity : Nat) (candidate baseline : List (Term limits)) :
    Dominates representations baselineRepresentations capacity candidate baseline ↔
      ∀ prices law limit, Order.Lower CheckLe limit →
        Passes baselineRepresentations prices law capacity baseline limit →
        Passes representations prices law capacity candidate limit := by
  constructor
  · intro dominates prices law
    exact (dominatesAt_iff_downward_limits representations baselineRepresentations
      prices law capacity candidate baseline).mp (dominates prices law)
  · intro preserves prices law
    exact (dominatesAt_iff_downward_limits representations baselineRepresentations
      prices law capacity candidate baseline).mpr (preserves prices law)

/-- Enlarging the permitted repertoire leaves every existing schedule available. -/
theorem dominates_of_inclusion (capacity : Nat) {candidate baseline : List (Term limits)}
    (includes : ∀ term ∈ baseline, term ∈ candidate) :
    Dominates representations representations capacity candidate baseline := by
  apply (dominates_iff_downward_limits representations representations capacity candidate baseline).mpr
  rintro prices law limit _ ⟨footprint, ⟨steps, memory, preparation, schedule, solves, actual⟩, within⟩
  exact ⟨footprint, ⟨steps, memory, preparation, schedule.mono includes, solves, actual⟩, within⟩

end Catalog

end Family

end Ink.Control.Study
