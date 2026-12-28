import InkAdditionWorksheet
import InkCodeExecution
import InkDAGPercolation
import InkInvestmentBound

/-! Four organizations for natural-number addition on the canonical aligned decimal
worksheet. The same written sweep performs the task in every case, so they differ in the
effort of learning it. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkStandingAddition

open Ink Ink.Control SkillModel Contracts
open Grade4.InkDecimal Grade4.InkDecimalNotation

inductive Plan where
  | direct
  | facts
  | column
  | factsColumn

abbrev factTerm : Term limits := Term.ofCode digitFacts
abbrev columnTerm : Term limits := Term.ofCode column
abbrev sweepTerm : Term limits := Term.ofCode program

def vertices : Plan → List (Term limits)
  | .direct => [sweepTerm]
  | .facts => [factTerm, sweepTerm]
  | .column => [columnTerm, sweepTerm]
  | .factsColumn => [factTerm, columnTerm, sweepTerm]

/-- The prerequisite relation includes the strict transitive edge in the last plan. -/
inductive Before : Plan → Term limits → Term limits → Prop where
  | factsSweep : Before .facts factTerm sweepTerm
  | columnSweep : Before .column columnTerm sweepTerm
  | bothFactsColumn : Before .factsColumn factTerm columnTerm
  | bothColumnSweep : Before .factsColumn columnTerm sweepTerm
  | bothFactsSweep : Before .factsColumn factTerm sweepTerm

def organization (plan : Plan) : DAG.Organization limits where
  vertices := vertices plan
  nodup := by cases plan <;> simp [vertices, Term.ofCode, Term.splice, digitFacts, column, finishColumn, program]
  before := Before plan
  ends := by intro _ _ edge; cases edge <;> simp [vertices]
  irrefl := by intro term edge; cases edge
  trans := by intro _ _ _ first second; cases first <;> cases second; exact .bothFactsSweep

/-- The memory of a learner who has mastered a plan and starts from the sweep. -/
abbrev mastered (plan : Plan) : Memory limits := (organization plan).memory sweepTerm

private theorem entry_learned (plan : Plan) : sweepTerm ∈ (organization plan).vertices := by
  cases plan <;> simp [organization, vertices]

section Study

open Study

/-- The hundred digit sums, and the 78 other things that a column recalls. -/
private theorem counts : (things factTerm).length = 100 ∧ (things (Term.ofCode finishColumn)).length = 78 := by
  decide +kernel

private theorem things_distinct : (things factTerm ++ things (Term.ofCode finishColumn)).Nodup := by decide +kernel

private theorem column_things : things columnTerm = things factTerm ++ things (Term.ofCode finishColumn) := by
  simp [things, column, digitFacts, recollections, Term.ofCode, Term.splice, instructions]

private theorem sweep_things : things sweepTerm = things factTerm ++ things (Term.ofCode finishColumn) := by
  rw [← column_things]
  simp [things, program, recollections, Term.ofCode, Term.splice, instructions]

private theorem lengths : (written factTerm).length = 1 ∧ (written columnTerm).length = 5 ∧
    (written sweepTerm).length = 6 := by
  simp [Term.ofCode, Term.splice, digitFacts, finishColumn, column, program]

private theorem written_distinct : (written factTerm).Nodup ∧ (written columnTerm).Nodup ∧ (written sweepTerm).Nodup := by
  simp [Term.ofCode, Term.splice, digitFacts, finishColumn, column, program]

private theorem column_after_facts {known : List (Term limits)} (facts : factTerm ∈ known) :
    Learns known ((things (Term.ofCode finishColumn)).map .recall ++ written columnTerm) columnTerm := by
  refine .reuse (source := digitFacts) (rest := Term.ofCode finishColumn) ?_ facts
    (Learns.splice finishColumn .stop ?_ fun _ member _ held => ?_)
  · exact List.mem_append_right _ List.mem_cons_self
  · exact fun _ member => List.mem_append_right _ (List.mem_cons_of_mem _ member)
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, member, held⟩))

/-- The effort of each skill when its declared ancestors are mastered. -/
private def leastEffort (plan : Plan) : Term limits → Nat
  | .sweep .. => match plan with
      | .direct => 184
      | .facts => 84
      | .column | .factsColumn => 2
  | .inferAt _ .stop => 101
  | _ => match plan with
      | .factsColumn => 83
      | _ => 183

private theorem no_shortcut {known : List (Term limits)} (only : ∀ prior ∈ known, prior = factTerm) :
    NoShortcut known := by
  intro source rest member step written
  have same := only _ member
  cases source with
  | inferAt _ tail =>
    obtain ⟨rfl, stopped⟩ := Term.inferAt.inj same
    cases tail with
    | stop => simpa [Term.splice] using written
    | require sensor => cases sensor <;> cases stopped
    | _ => cases stopped
  | require sensor => cases sensor <;> cases same
  | _ => cases same

private theorem floor_cold {known : List (Term limits)} {term : Term limits} {effort : Nat}
    (none : ∀ prior, prior ∉ known) (distinct : (things term).Nodup) (places : (written term).Nodup)
    (learns : LearnsAt known term effort) : (things term).length + (written term).length ≤ effort :=
  learns.floor (fun _ _ member => (none _ member).elim) _ distinct
    (fun _ held => ⟨recalls_iff.mpr held, fun prior member => (none prior member).elim⟩) _ places (List.Subset.refl _)

private theorem floor_after_facts {known : List (Term limits)} {term : Term limits} {effort : Nat}
    (only : ∀ prior ∈ known, prior = factTerm) (recalls : things (Term.ofCode finishColumn) ⊆ things term)
    (places : (written term).Nodup) (learns : LearnsAt known term effort) :
    78 + (written term).length ≤ effort := by
  rw [← counts.2]
  refine learns.floor (no_shortcut only) _ (List.nodup_append.mp things_distinct).2.1 (fun pairing held =>
    ⟨recalls_iff.mpr (recalls held), fun prior member recalled => ?_⟩) _ places (List.Subset.refl _)
  rw [only prior member] at recalled
  exact (List.nodup_append.mp things_distinct).2.2 _ (recalls_iff.mp recalled) _ held rfl

private theorem two_steps {known : List (Term limits)} {effort : Nat}
    (only : ∀ prior ∈ known, prior = factTerm ∨ prior = columnTerm)
    (learns : LearnsAt known sweepTerm effort) : 2 ≤ effort := by
  obtain ⟨new, learns, rfl⟩ := learns
  generalize same : sweepTerm = term at learns
  cases learns with
  | sweep told child _ =>
    obtain ⟨_, rfl, _⟩ := Term.sweep.inj same
    have inner : ∃ step ∈ new, step ≠ .next sweepTerm := by
      rcases child.starts (by intro same; cases same) with member | ⟨_, member⟩
      · exact ⟨_, member, by simp [Term.ofCode, Term.splice, program, column]⟩
      · exact ⟨_, member, by simp⟩
    obtain ⟨step, member, different⟩ := inner
    refine (List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩ :
      [step, NewStep.next sweepTerm].Nodup).length_le_of_subset ?_
    · simpa using different
    · simpa [same] using ⟨member, told⟩
  | @reuse source _ _ mastered _ =>
    have started := only _ mastered
    cases source with
    | stop => rcases started with same | same <;> cases same
    | sweep => rcases started with same | same <;> cases same
    | require sensor => cases sensor <;> cases same
    | _ => cases same
  | _ => cases same

/-- Each skill can be learned at its listed effort and at no lower one. -/
private theorem least_effort (plan : Plan) (term : Term limits) (vertex : term ∈ (organization plan).vertices) :
    LearnsAt ((organization plan).ancestors term) term (leastEffort plan term) ∧
    ∀ effort, LearnsAt ((organization plan).ancestors term) term effort → leastEffort plan term ≤ effort := by
  have known {prior : Term limits} (before : Before plan prior term) :
      prior ∈ (organization plan).ancestors term := ((organization plan).mem_ancestors _ _).mpr before
  have listed {prior : Term limits} (member : prior ∈ (organization plan).ancestors term) :
      Before plan prior term := ((organization plan).mem_ancestors _ _).mp member
  have cold (code : Code limits)
      (size : (things (Term.ofCode code)).length + (written (Term.ofCode code)).length = leastEffort plan term)
      (same : Term.ofCode code = term) (distinct : (things (Term.ofCode code)).Nodup)
      (places : (written (Term.ofCode code)).Nodup)
      (none : ∀ prior, ¬ Before plan prior term) :
      LearnsAt ((organization plan).ancestors term) term (leastEffort plan term) ∧
      ∀ effort, LearnsAt ((organization plan).ancestors term) term effort → leastEffort plan term ≤ effort := by
    subst same
    exact ⟨size ▸ LearnsAt.ofCode _ code _ (List.Subset.refl _),
      fun effort learns => size ▸ floor_cold (fun _ held => none _ (listed held)) distinct places learns⟩
  have factSize : (things factTerm).length + (written factTerm).length = 101 := by rw [counts.1, lengths.1]
  have columnSize : (things columnTerm).length + (written columnTerm).length = 183 := by
    rw [column_things, List.length_append, counts.1, counts.2, lengths.2.1]
  have sweepSize : (things sweepTerm).length + (written sweepTerm).length = 184 := by
    rw [sweep_things, List.length_append, counts.1, counts.2, lengths.2.2]
  have factDistinct := (List.nodup_append.mp things_distinct).1
  cases plan with
  | direct =>
    obtain rfl := List.mem_singleton.mp (show term ∈ [sweepTerm] from vertex)
    exact cold program sweepSize rfl (sweep_things ▸ things_distinct) written_distinct.2.2 (fun _ before => by cases before)
  | facts =>
    have member : term ∈ [factTerm, sweepTerm] := vertex
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact cold digitFacts factSize rfl factDistinct written_distinct.1 (fun _ before => by cases before)
    · refine ⟨⟨(things (Term.ofCode finishColumn)).map .recall ++ written sweepTerm,
          .sweep (List.mem_append_right _ List.mem_cons_self)
            ((column_after_facts (known .factsSweep)).mono (List.Subset.refl _) ?_) .stop, ?_⟩, fun effort learns => ?_⟩
      · exact List.append_subset.mpr ⟨List.subset_append_left _ _, fun _ member =>
          List.mem_append_right _ (by rw [show written sweepTerm = _ :: (written columnTerm ++ []) from written_sweep _ _ _]
                                      simpa using .inr member)⟩
      · rw [List.length_append, List.length_map, counts.2, lengths.2.2]; rfl
      · have floor := floor_after_facts (term := sweepTerm) (fun _ held => by cases listed held; rfl)
          (sweep_things ▸ List.subset_append_right _ _) written_distinct.2.2 learns
        rwa [lengths.2.2] at floor
  | column =>
    have member : term ∈ [columnTerm, sweepTerm] := vertex
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact cold column columnSize rfl (column_things ▸ things_distinct) written_distinct.2.1 (fun _ before => by cases before)
    · exact ⟨⟨[.next sweepTerm, .next columnTerm], .sweep List.mem_cons_self (.reuse (source := column) (rest := .stop)
          (List.mem_cons_of_mem _ List.mem_cons_self) (known .columnSweep) .stop) .stop, rfl⟩,
        fun effort learns => two_steps (fun _ held => by cases listed held; exact .inr rfl) learns⟩
  | factsColumn =>
    have member : term ∈ [factTerm, columnTerm, sweepTerm] := vertex
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact cold digitFacts factSize rfl factDistinct written_distinct.1 (fun _ before => by cases before)
    · refine ⟨⟨_, column_after_facts (known .bothFactsColumn), ?_⟩, fun effort learns => ?_⟩
      · rw [List.length_append, List.length_map, counts.2, lengths.2.1]; rfl
      · have floor := floor_after_facts (term := columnTerm) (fun _ held => by cases listed held; rfl)
          (column_things ▸ List.subset_append_right _ _) written_distinct.2.1 learns
        rwa [lengths.2.1] at floor
    · exact ⟨⟨[.next sweepTerm, .next columnTerm], .sweep List.mem_cons_self (.reuse (source := column) (rest := .stop)
          (List.mem_cons_of_mem _ List.mem_cons_self) (known .bothColumnSweep) .stop) .stop, rfl⟩,
        fun effort learns => two_steps (fun _ held => by
          cases listed held
          · exact .inr rfl
          · exact .inl rfl) learns⟩

end Study

/-- The least effort of learning each plan, in total and at its hardest skill. -/
def cost : Plan → DAG.Learning
  | .direct => ⟨184, 184⟩
  | .facts => ⟨185, 101⟩
  | .column => ⟨185, 183⟩
  | .factsColumn => ⟨186, 101⟩

/-- No way of learning a plan improves on its listed effort in either coordinate, and one way attains both. -/
theorem least (plan : Plan) : DAG.Least (organization plan) (cost plan) := by
  have total : cost plan = (organization plan).learning (leastEffort plan) := by
    cases plan <;> rfl
  refine ⟨⟨leastEffort plan, fun term vertex => (least_effort plan term vertex).1, total⟩, ?_⟩
  rintro _ ⟨effort, learned, rfl⟩
  rw [total]
  exact DAG.learning_le fun term vertex => (least_effort plan term vertex).2 _ (learned term vertex)

section CarryingOut

variable {organization : DAG.Organization limits}

/-- The steps of adding two numbers in columns. -/
def columnSteps (input : Nat × Nat) : Nat := 18 * (decimalColumns input.1 input.2).length + 2

/-- The sweep adds every pair of numbers, and every step of the work is determined. -/
private theorem sweep_path (memory : Memory limits) (input : Nat × Nat) :
    ∃ output trace, UniqueRun memory (State.start sweepTerm (display input)) trace (State.returned output true) ∧
      (InkAdditionWorksheet.worksheet ()).Gives output (input.1 + input.2) ∧
      Study.carryingOut trace = columnSteps input := by
  obtain ⟨output, trace, ran, answer, margin⟩ := addition_keeps_margin input
  obtain ⟨other, counted, again, _, ticks⟩ := solves_rows _ (decimalColumns_positive input)
  obtain ⟨⟨rfl, _⟩, rfl⟩ := by simpa using (show some _ = some _ from ran.symm.trans again)
  obtain ⟨actual, path, physical⟩ := ofCode_execution ran memory []
  refine ⟨output, actual, path, InkAdditionWorksheet.gives_of_readout () answer (margin _), ?_⟩
  have same := congrArg (fun charges => (charges.map Prod.fst).sum) physical
  simp only [List.map_map] at same
  exact Eq.trans same ticks

private theorem performs (has : sweepTerm ∈ organization.vertices) :
    DAG.Performs (InkAdditionWorksheet.worksheet ()).representation organization sweepTerm := by
  refine ⟨has, fun displayed => ?_⟩
  obtain ⟨input, sets⟩ := displayed.property
  have shown := (InkAdditionWorksheet.sets_iff () input _).mp sets
  obtain ⟨output, trace, path, gives, _⟩ := sweep_path (organization.memory sweepTerm) input
  rw [shown] at path
  refine ⟨path.finishes (.submit output), fun other board submitted => ?_⟩
  obtain ⟨entry, _, standing, ran⟩ := submitted
  obtain rfl := Option.some.inj standing
  obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
  refine ⟨input.1 + input.2, (InkAdditionWorksheet.worksheet ()).abstractOutput_eq gives, ?_⟩
  rw [(InkAdditionWorksheet.worksheet ()).abstractInput_eq displayed sets]
  exact rfl

private theorem takes_iff (has : sweepTerm ∈ organization.vertices) {input : Nat × Nat} {output steps : Nat} :
    DAG.Takes (InkAdditionWorksheet.worksheet ()).representation organization sweepTerm input output steps ↔
      output = input.1 + input.2 ∧ steps = columnSteps input := by
  obtain ⟨board, trace, path, gives, count⟩ := sweep_path (organization.memory sweepTerm) input
  have sets := (InkAdditionWorksheet.sets_iff () input _).mpr rfl
  constructor
  · rintro ⟨displayed, rfl, other, returned, ⟨entry, _, standing, ran⟩, given, rfl⟩
    obtain ⟨actual, actualSets⟩ := displayed.property
    rw [(InkAdditionWorksheet.worksheet ()).abstractInput_eq displayed actualSets] at *
    rw [(InkAdditionWorksheet.sets_iff () actual _).mp actualSets] at path
    obtain rfl := Option.some.inj standing
    obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
    exact ⟨Option.some.inj (given.symm.trans ((InkAdditionWorksheet.worksheet ()).abstractOutput_eq gives)), count⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨_, input, sets⟩, (InkAdditionWorksheet.worksheet ()).abstractInput_eq _ sets, trace, board,
      ⟨sweepTerm, has, rfl, path.run⟩, (InkAdditionWorksheet.worksheet ()).abstractOutput_eq gives, count.symm⟩

/-- A skill that leaves only zeros where the answer to 10 + 0 is read does not add. -/
private theorem not_adding {code : Code limits} {size : Nat} (positive : 0 < size)
    (leaves : ((eval 10 code (displayRows [(0, 0), (1, 0)])).map fun result =>
      (result.1.2, (List.range (size + 1)).map fun place => result.1.1.ink
        ((digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true).site result.1.1.pos 0 place))) =
      some (true, List.replicate size (some (digitGlyph 0)) ++ [none])) :
    ¬ DAG.Performs (InkAdditionWorksheet.worksheet ()).representation organization (Term.ofCode code) := by
  intro performs
  have columns : display (10, 0) = displayRows [(0, 0), (1, 0)] := by
    simp [display, decimalColumns, units]
  rw [← columns, Option.map_eq_some_iff] at leaves
  obtain ⟨⟨⟨output, accepted⟩, trace⟩, ran, holds⟩ := leaves
  obtain ⟨rfl, cells⟩ := Prod.mk.inj holds
  have sets := (InkAdditionWorksheet.sets_iff () (10, 0) _).mpr rfl
  obtain ⟨actual, path, _⟩ := ofCode_execution ran (organization.memory (Term.ofCode code)) []
  obtain ⟨given, read, correct⟩ := (performs.2 ⟨_, _, sets⟩).2 actual output ⟨_, performs.1, rfl, path.run⟩
  rw [(InkAdditionWorksheet.worksheet ()).abstractInput_eq _ sets] at correct
  obtain rfl : given = 10 := correct
  obtain ⟨written, spelled, shows⟩ := ((InkAdditionWorksheet.worksheet ()).gives_of_abstractOutput read).1
  cases spelled_single spelled
  refine absurd ((shows_iff positive (Nat.pow_pos (by decide)) (total := 0) ?_ 10).mp shows) (by decide)
  intro place inside
  have digits : (digitsOf 0 size).reverse = List.replicate size (digitGlyph 0) := by
    refine List.eq_replicate_iff.mpr ⟨by simp [digitsOf], fun digit member => ?_⟩
    simp only [digitsOf, List.mem_reverse, List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    simp [InkMultiply.digitAt, units]
  simp only [ite_true, digits, List.length_replicate] at inside ⊢
  have cell := congrArg (·[place]?) cells
  simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le inside), Option.map_some] at cell
  by_cases last : place < size
  · rw [List.getElem?_append_left (by simpa using last)] at cell
    simpa [List.getElem?_replicate, last] using cell
  · obtain rfl : place = size := by omega
    rw [List.getElem?_append_right (by simp)] at cell
    simpa using cell

/-- Whatever else has been mastered on the way, adding two numbers takes the steps of the columns. -/
theorem carriesOut_iff (has : sweepTerm ∈ organization.vertices)
    (only : ∀ term ∈ organization.vertices, term = factTerm ∨ term = columnTerm ∨ term = sweepTerm)
    {allowance : DAG.Allowance fun _ : Unit => Nat × Nat} :
    DAG.CarriesOut InkAdditionWorksheet.presentation organization allowance ↔
      ∀ input, ∀ most ∈ allowance () input, columnSteps input ≤ most := by
  refine DAG.carriesOut_single.trans ⟨fun carries input most allowed => ?_, fun within _ => ?_⟩
  · obtain ⟨entry, performing, bounded⟩ := carries ()
    rcases only entry performing.1 with rfl | rfl | rfl
    · exact (not_adding (size := 1) (by decide) (by decide +kernel) performing).elim
    · exact (not_adding (size := 2) (by decide) (by decide +kernel) performing).elim
    · exact bounded input _ _ ((takes_iff has).mpr ⟨rfl, rfl⟩) most allowed
  · refine ⟨sweepTerm, performs has, fun input output steps taken most allowed => ?_⟩
    rw [((takes_iff has).mp taken).2]
    exact within input most allowed

end CarryingOut

/-- Every plan adds by the same columns. -/
theorem carries_iff (plan : Plan) {allowance : DAG.Allowance fun _ : Unit => Nat × Nat} :
    DAG.CarriesOut InkAdditionWorksheet.presentation (organization plan) allowance ↔
      ∀ input, ∀ most ∈ allowance () input, columnSteps input ≤ most := by
  refine carriesOut_iff (entry_learned plan) fun term member => ?_
  cases plan <;> simp only [organization, vertices, List.mem_cons, List.not_mem_nil, or_false] at member <;> grind

/-- Every plan teaches addition. -/
theorem teaches (plan : Plan) :
    DAG.TeachesIn InkAdditionWorksheet.presentation (organization plan) :=
  DAG.CarriesOut.teaches (allowance := fun _ _ => none) ((carries_iff plan).mpr fun _ _ impossible => by cases impossible)

/-- All four plans add in the same way, so they differ only in the effort of learning. -/
private theorem dominates_iff (candidate baseline : Plan) :
    DAG.Dominates InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
        (organization candidate) (organization baseline) ↔ (cost candidate).le (cost baseline) := by
  rw [DAG.dominates_iff (least candidate) (least baseline) (teaches baseline)]
  exact ⟨And.left, fun lower => ⟨lower, fun _ carries => (carries_iff _).mpr ((carries_iff _).mp carries)⟩⟩

/-- Teaching the digit sums first costs one more step in total and almost halves the hardest
skill. Neither plan is better outright. -/
theorem facts_first_is_a_tradeoff :
    DAG.TradesOff InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      (organization .direct) (organization .facts) :=
  DAG.tradesOff_of_learning (least .direct) (least .facts) (teaches .direct) (teaches .facts) (by decide) (by decide)

/-- With the whole column as the only stepping stone, almost everything is still learned in one
skill. Digit sums first cost no more in total and have a much easier hardest skill. -/
theorem facts_better_than_column :
    DAG.StrictlyDominates InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      (organization .facts) (organization .column) :=
  ⟨(dominates_iff _ _).mpr (by decide), fun reverse => absurd ((dominates_iff _ _).mp reverse) (by decide)⟩

/-- Once the digit sums come first, a separate column adds its own work and lightens no harder skill. -/
theorem column_adds_nothing_after_facts :
    DAG.StrictlyDominates InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      (organization .facts) (organization .factsColumn) :=
  ⟨(dominates_iff _ _).mpr (by decide), fun reverse => absurd ((dominates_iff _ _).mp reverse) (by decide)⟩

private theorem facts_cover : Cover (organization .facts) factTerm sweepTerm :=
  ⟨.factsSweep, by rintro ⟨_, first, second⟩; cases first; cases second⟩

private theorem column_cover : Cover (organization .column) columnTerm sweepTerm :=
  ⟨.columnSweep, by rintro ⟨_, first, second⟩; cases first; cases second⟩

private theorem no_other_ancestors {plan : Plan} {first : Term limits}
    (only : ∀ prior, Before plan prior sweepTerm → prior = first) (prior : Term limits) :
    prior ∈ (organization plan).otherAncestors first sweepTerm ↔
      prior ∈ (organization .direct).ancestors sweepTerm := by
  rw [DAG.Organization.mem_otherAncestors, DAG.Organization.mem_ancestors]
  exact ⟨fun ⟨before, different⟩ => (different (only prior before)).elim, fun before => by cases before⟩

/-- Knowing the digit sums first reduces the effort of learning the sweep from 184 to 84. -/
theorem facts_help_the_sweep :
    DAG.Eases ((organization .facts).otherAncestors factTerm sweepTerm) factTerm sweepTerm := by
  refine ⟨84, (least_effort .facts sweepTerm (entry_learned .facts)).1.of_same_members
    fun prior => (DAG.install_otherAncestors facts_cover prior).symm, fun other learns => ?_⟩
  exact Nat.lt_of_lt_of_le (by decide : 84 < 184) ((least_effort .direct sweepTerm (entry_learned .direct)).2 _
    (learns.of_same_members (no_other_ancestors fun _ before => by cases before; rfl)))

/-- Knowing the whole column first reduces the effort of learning the sweep from 184 to 2. -/
theorem column_helps_the_sweep :
    DAG.Eases ((organization .column).otherAncestors columnTerm sweepTerm) columnTerm sweepTerm := by
  refine ⟨2, (least_effort .column sweepTerm (entry_learned .column)).1.of_same_members
    fun prior => (DAG.install_otherAncestors column_cover prior).symm, fun other learns => ?_⟩
  exact Nat.lt_of_lt_of_le (by decide : 2 < 184) ((least_effort .direct sweepTerm (entry_learned .direct)).2 _
    (learns.of_same_members (no_other_ancestors fun _ before => by cases before; rfl)))

/-- The digit sums are a justified prerequisite of the sweep, and so is the column. -/
theorem prerequisites_are_justified :
    DAG.Justified (organization .facts) ∧ DAG.Justified (organization .column) := by
  constructor
  · rintro _ _ ⟨before, _⟩
    cases before
    exact ⟨_, facts_help_the_sweep⟩
  · rintro _ _ ⟨before, _⟩
    cases before
    exact ⟨_, column_helps_the_sweep⟩

/-- Dropping either prerequisite while keeping both skills raises the total effort. -/
theorem dropping_prerequisites_costs {learning : DAG.Learning} :
    (DAG.Prepares (DAG.deleteCover (organization .facts) factTerm sweepTerm facts_cover) learning →
        (cost .facts).total < learning.total) ∧
    (DAG.Prepares (DAG.deleteCover (organization .column) columnTerm sweepTerm column_cover) learning →
        (cost .column).total < learning.total) := by
  constructor
  · intro prepared
    obtain ⟨better, betterPrepared, _, strict⟩ := facts_help_the_sweep.deletion_costs facts_cover prepared
    exact Nat.lt_of_le_of_lt ((least .facts).2 _ betterPrepared).1 strict
  · intro prepared
    obtain ⟨better, betterPrepared, _, strict⟩ := column_helps_the_sweep.deletion_costs column_cover prepared
    exact Nat.lt_of_le_of_lt ((least .column).2 _ betterPrepared).1 strict

/-- The same two skills in the opposite order. -/
def sweepFirst : DAG.Organization limits where
  vertices := [sweepTerm, factTerm]
  nodup := by simp [Term.ofCode, Term.splice, digitFacts, program]
  before := fun first second => first = sweepTerm ∧ second = factTerm
  ends := by rintro _ _ ⟨rfl, rfl⟩; simp
  irrefl := by rintro _ ⟨rfl, same⟩; cases same
  trans := by rintro _ _ _ ⟨_, middle⟩ ⟨same, _⟩; cases middle.symm.trans same

/-- Postponing the digit sums leaves them to be learned inside the sweep. The total is no lower, and
the hardest skill is almost twice as hard. -/
theorem facts_first_beats_facts_last :
    DAG.StrictlyDominates InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      (organization .facts) sweepFirst := by
  have bounds : ∀ learning, DAG.Prepares sweepFirst learning → 185 ≤ learning.total ∧ 184 ≤ learning.hardest := by
    rintro _ ⟨effort, learned, rfl⟩
    have first := (least_effort .direct sweepTerm (entry_learned .direct)).2 _
      ((learned sweepTerm List.mem_cons_self).of_same_members fun prior => by
        rw [DAG.Organization.mem_ancestors, DAG.Organization.mem_ancestors]
        exact ⟨fun ⟨_, same⟩ => (by cases same), fun before => by cases before⟩)
    have second := (learned factTerm (List.mem_cons_of_mem _ List.mem_cons_self)).pos (by intro same; cases same)
    change 184 ≤ effort sweepTerm at first
    change 185 ≤ effort sweepTerm + (effort factTerm + 0) ∧
      184 ≤ max (effort sweepTerm) (max (effort factTerm) 0)
    omega
  have carries {allowance} : DAG.CarriesOut InkAdditionWorksheet.presentation sweepFirst allowance ↔ _ :=
    carriesOut_iff List.mem_cons_self fun term member => by
      simp only [sweepFirst, List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim (fun same => .inr (.inr same)) .inl
  constructor
  · rintro budget ⟨⟨learning, prepared, within⟩, carried⟩
    obtain ⟨total, hardest⟩ := bounds learning prepared
    exact ⟨⟨_, (least .facts).1, Nat.le_trans total within.1,
      Nat.le_trans (Nat.le_trans (by decide) hardest) within.2⟩, (carries_iff .facts).mpr (carries.mp carried)⟩
  · intro reverse
    obtain ⟨⟨learning, prepared, within⟩, _⟩ := reverse ⟨cost .facts, fun _ _ => none⟩
      ⟨⟨_, (least .facts).1, DAG.Learning.le_refl _⟩, (teaches .facts).carriesOut⟩
    exact absurd (Nat.le_trans (bounds learning prepared).2 within.2) (by decide)

section SharedFacts

private abbrev factThen (step : UnitStep) : Term limits := .inferAt pairTable (.move step .stop)

private abbrev right : UnitStep := ⟨(1, 0), by decide⟩
private abbrev left : UnitStep := ⟨(-1, 0), by decide⟩

/-- Two skills that each look up a digit sum and then move on, learned independently. -/
def factsLearnedTwice : DAG.Organization limits where
  vertices := [factThen right, factThen left]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ absent => absent.elim
  irrefl := fun _ absent => absent
  trans := fun _ _ _ absent _ => absent

/-- The same two skills after a common prerequisite, the digit sums. -/
def factsLearnedOnce : DAG.Organization limits where
  vertices := [factTerm, factThen right, factThen left]
  nodup := by simp [Term.ofCode, Term.splice, digitFacts]
  before := fun first second => first = factTerm ∧ (second = factThen right ∨ second = factThen left)
  ends := by rintro _ _ ⟨rfl, rfl | rfl⟩ <;> simp
  irrefl := by rintro _ ⟨rfl, same | same⟩ <;> cases same
  trans := by rintro _ _ _ ⟨_, middle | middle⟩ ⟨same, _⟩ <;> cases middle.symm.trans same

/-- Two skills that need the same digit sums are cheaper to learn, in total and at the hardest
skill, when the sums are mastered once beforehand. This holds although it adds a third skill. The two
unordered skills each pay for the sums, since their order does not promise that either helps the
other. -/
theorem shared_prerequisite_pays :
    ∃ once, DAG.Prepares factsLearnedOnce once ∧
      ∀ twice, DAG.Prepares factsLearnedTwice twice →
        once.total < twice.total ∧ once.hardest < twice.hardest := by
  have factAlone := Study.LearnsAt.ofCode (factsLearnedOnce.ancestors factTerm) digitFacts _ (List.Subset.refl _)
  rw [counts.1, lengths.1] at factAlone
  have reused (step : UnitStep) (before : factsLearnedOnce.before factTerm (factThen step)) :
      Study.LearnsAt (factsLearnedOnce.ancestors (factThen step)) (factThen step) 2 :=
    ⟨[.next (factThen step), .next (.move step .stop)], .reuse (source := digitFacts) (by simp [Term.splice, digitFacts])
      ((factsLearnedOnce.mem_ancestors _ _).mpr before) (.move (by simp) .stop), rfl⟩
  let effort (term : Term limits) : Nat := match term with
    | .inferAt _ .stop => 101
    | _ => 2
  refine ⟨_, ⟨effort, ?_, rfl⟩, ?_⟩
  · intro term member
    change term ∈ [factTerm, factThen right, factThen left] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact factAlone
    · exact reused right ⟨rfl, Or.inl rfl⟩
    · exact reused left ⟨rfl, Or.inr rfl⟩
  · rintro _ ⟨others, learned, rfl⟩
    have cold (step : UnitStep) (member : factThen step ∈ factsLearnedTwice.vertices) :
        102 ≤ others (factThen step) := by
      have floor := floor_cold (term := factThen step)
        (fun _ held => (((factsLearnedTwice.mem_ancestors _ _).mp held) : False).elim)
        (List.nodup_append.mp things_distinct).1 (by simp) (learned _ member)
      have size : (Study.things (factThen step)).length = 100 := counts.1
      have count : (Study.written (factThen step)).length = 2 := by simp
      rwa [size, count] at floor
    have first := cold right List.mem_cons_self
    have second := cold left (List.mem_cons_of_mem _ List.mem_cons_self)
    change 101 + (2 + (2 + 0)) < others (factThen right) + (others (factThen left) + 0) ∧
      max 101 (max 2 (max 2 0)) < max (others (factThen right)) (max (others (factThen left)) 0)
    omega

end SharedFacts

private abbrev Association := Observation limits × Consequence limits

private theorem column_cases_in_sweep (association : Association)
    (member : association ∈ (instructions columnTerm).flatMap casesAt) :
    association ∈ (instructions sweepTerm).flatMap casesAt := by
  obtain ⟨term, instruction, supported⟩ := List.mem_flatMap.mp member
  apply List.mem_flatMap.mpr
  refine ⟨term, ?_, supported⟩
  change term ∈ sweepTerm :: (instructions columnTerm ++ instructions (.stop : Term limits))
  exact List.mem_cons_of_mem _ (List.mem_append_left _ instruction)

private theorem same_associations_plain (association : Association) :
    association ∈ (mastered .column).associations ↔
      association ∈ (mastered .direct).associations := by
  change association ∈ (instructions columnTerm).flatMap casesAt ++
      ((instructions sweepTerm).flatMap casesAt ++ []) ↔
    association ∈ (instructions sweepTerm).flatMap casesAt ++ []
  simp only [List.append_nil, List.mem_append]
  exact ⟨fun member => member.elim (column_cases_in_sweep _) id, Or.inr⟩

private theorem same_associations_facts (association : Association) :
    association ∈ (mastered .factsColumn).associations ↔
      association ∈ (mastered .facts).associations := by
  change association ∈ (instructions factTerm).flatMap casesAt ++
      ((instructions columnTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])) ↔
    association ∈ (instructions factTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])
  simp only [List.append_nil, List.mem_append]
  exact ⟨fun member => member.elim Or.inl (fun rest => Or.inr (rest.elim (column_cases_in_sweep _) id)),
    fun member => member.elim Or.inl (fun rest => Or.inr (Or.inr rest))⟩

private theorem direct_associations_in_facts :
    (mastered .direct).associations ⊆ (mastered .facts).associations := by
  intro association member
  change association ∈ (instructions factTerm).flatMap casesAt ++
    ((instructions sweepTerm).flatMap casesAt ++ [])
  exact List.mem_append_right _ member

private theorem priced_mem {first second : Memory limits} (included : first.associations ⊆ second.associations) :
    Overlap.mapResponses Consequence.responseKey first.associations ⊆
      Overlap.mapResponses Consequence.responseKey second.associations := by
  intro association member
  obtain ⟨source, known, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨source, included known, rfl⟩

/-- The standalone column duplicates cases already supplied by the sweep. Both
organization pairs have identical recognition profiles on every read. -/
theorem column_preserves_profiles (observed : Observation limits) (selected : Consequence limits) :
    responseProfile (mastered .column) observed selected =
      responseProfile (mastered .direct) observed selected ∧
    responseProfile (mastered .factsColumn) observed selected =
      responseProfile (mastered .facts) observed selected := by
  classical
  constructor
  · exact Overlap.profile_extensional (fun association =>
      ⟨fun member => priced_mem (fun item => (same_associations_plain item).mp) member,
       fun member => priced_mem (fun item => (same_associations_plain item).mpr) member⟩) (fun _ => Iff.rfl) _
  · exact Overlap.profile_extensional (fun association =>
      ⟨fun member => priced_mem (fun item => (same_associations_facts item).mp) member,
       fun member => priced_mem (fun item => (same_associations_facts item).mpr) member⟩) (fun _ => Iff.rfl) _

/-- In isolation, adding digit facts can only increase the price of a fixed read
at a common recognition law. -/
theorem facts_read_price (law : Overlap.Law) (observed : Observation limits)
    (selected : Consequence limits) :
    law.price (responseProfile (mastered .direct) observed selected) ≤
      law.price (responseProfile (mastered .facts) observed selected) := by
  classical
  exact law.monotone (Overlap.profile_monotone (priced_mem direct_associations_in_facts) _ _)

private theorem no_terminal_lookup {table : Recollection limits} {tail : Term limits}
    {cue : Observation limits} {response : Consequence limits}
    (nonterminal : tail ≠ .stop) (known : (cue, response) ∈ casesAt (.inferAt table tail)) :
    response.responseKey ≠ .deposit pairPort 0 .stop := by
  simp only [casesAt] at known
  split at known
  · simp at known
  · obtain ⟨row, _, entry⟩ := List.mem_filterMap.mp known
    cases resolved : answer table row.2 with
    | none => simp [resolved] at entry
    | some value =>
      have same : Consequence.deposit table.target value tail = response := by
        simpa [resolved] using congrArg (Option.map Prod.snd) entry
      subst response
      cases tail <;> simp [Consequence.responseKey, Term.responseKey] at nonterminal ⊢

private theorem no_terminal_in_direct {cue : Observation limits} {response : Consequence limits}
    (known : (cue, response) ∈ (mastered .direct).associations) :
    response.responseKey ≠ .deposit pairPort 0 .stop := by
  change (cue, response) ∈ (instructions sweepTerm).flatMap casesAt ++ [] at known
  simp only [List.append_nil] at known
  obtain ⟨term, instruction, learned⟩ := List.mem_flatMap.mp known
  simp only [sweepTerm, Term.ofCode, program, column, finishColumn, Term.splice, instructions,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at instruction
  rcases instruction with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨value, _, entry⟩ := List.mem_map.mp learned
    have same := congrArg (fun entry : Association => entry.2.responseKey) entry
    intro bad
    rw [bad] at same
    simp only [sweepCase] at same
    split at same <;> cases same
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · simp [casesAt] at learned
  · simp [casesAt] at learned
  · simp [casesAt] at learned

private abbrev zeroBoard := displayRows [(0, 0)]
private abbrev zeroObservation : Observation limits := [(leftPort, some 0), (rightPort, some 0)]

private theorem terminal_is_learned :
    (zeroObservation, Consequence.deposit pairPort 0 .stop) ∈
      (mastered .facts).associations := by
  change _ ∈ (instructions factTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨factTerm, List.mem_cons_self, ?_⟩
  change _ ∈ casesAt (.inferAt pairTable .stop)
  rw [casesAt, ite_eq_right (by decide : ¬ pairTable.inputs.isEmpty = true)]
  apply List.mem_filterMap.mpr
  refine ⟨(0, [0, 0]), pair_mem.mpr ⟨0, 0, rfl⟩, ?_⟩
  rw [show answer pairTable [0, 0] = some 0 by decide +kernel]
  rfl

/-- On the zero worksheet, the standing entry takes the sweep guard and then
pays to read exactly the two digit operands. -/
theorem zero_worksheet_sum_read (plan : Plan) :
    let memory := (mastered plan)
    let stack := [Frame.sweep hasColumn columnTerm (.stop : Term limits)]
    let sumState : State limits := ⟨zeroBoard, .enter columnTerm, stack⟩
    ∃ guardInterval sumInterval next,
      Step memory (State.start sweepTerm zeroBoard) guardInterval sumState ∧
      Step memory sumState sumInterval next ∧
      sumInterval.recognition = some (responseProfile memory
        (operandFacts pairTable zeroBoard)
        (lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard)) := by
  let memory := (mastered plan)
  let stack := [Frame.sweep hasColumn columnTerm (.stop : Term limits)]
  let result := lookupResult memory pairTable (Term.ofCode finishColumn) zeroBoard stack
  exact ⟨_, result.1, result.2, Step.sweep zeroBoard [] hasColumn columnTerm .stop,
    Step.lookup zeroBoard stack pairTable (Term.ofCode finishColumn), rfl⟩

/-- For 0 + 0 the first sum lookup has an extra compatible response when
standalone facts were studied. The rival deposits the same glyph and then stops.
The sweep's lookup deposits it and continues the column. -/
theorem facts_add_a_compatible_rival :
    let observed := operandFacts pairTable zeroBoard
    let selected := lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard
    (responseProfile (mastered .direct) observed selected).compatibleRivals <
      (responseProfile (mastered .facts) observed selected).compatibleRivals := by
  classical
  let observed := operandFacts pairTable zeroBoard
  let selected := lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard
  let rival : Consequence limits := .deposit pairPort 0 .stop
  let direct := Overlap.mapResponses Consequence.responseKey (mastered .direct).associations
  let facts := Overlap.mapResponses Consequence.responseKey (mastered .facts).associations
  have distinct : rival ≠ selected.responseKey := by
    have resolved : selected = .deposit pairPort 0 (Term.ofCode finishColumn) := by
      have readAnswer : (pairTable.inputs.mapM (sample zeroBoard)).bind (answer pairTable) = some 0 := by
        decide +kernel
      simp [selected, lookupResponse, readAnswer, show pairTable.target = pairPort from rfl]
    rw [resolved]
    simp [rival, Consequence.responseKey, Term.ofCode, finishColumn, Term.splice, Term.responseKey]
  have sameRead : observed = zeroObservation := rfl
  have familiar : rival ∈ Overlap.compatibleResponses facts observed selected.responseKey := by
    apply Overlap.mem_compatibleResponses.mpr
    refine ⟨distinct, observed, ?_, ?_, ?_⟩
    · rw [sameRead]
      exact List.mem_map.mpr ⟨(zeroObservation, rival), terminal_is_learned, rfl⟩
    · exact ⟨(leftPort, some 0), by rw [sameRead]; simp, by rw [sameRead]; simp⟩
    · rw [sameRead]
      simp [Overlap.Compatible, zeroObservation, leftPort, rightPort]
  have fresh : rival ∉ Overlap.compatibleResponses direct observed selected.responseKey := by
    intro member
    obtain ⟨_, cue, acquired, _, _⟩ := Overlap.mem_compatibleResponses.mp member
    obtain ⟨⟨_, source⟩, known, eq⟩ := List.mem_map.mp acquired
    obtain ⟨rfl, same⟩ := Prod.mk.inj eq
    exact no_terminal_in_direct known same
  have included :
      rival :: Overlap.compatibleResponses direct observed selected.responseKey ⊆
        Overlap.compatibleResponses facts observed selected.responseKey := by
    intro response present
    rcases List.mem_cons.mp present with rfl | alternative
    · exact familiar
    · obtain ⟨different, cue, learned, shared, compatible⟩ := Overlap.mem_compatibleResponses.mp alternative
      exact Overlap.mem_compatibleResponses.mpr
        ⟨different, cue, priced_mem direct_associations_in_facts learned, shared, compatible⟩
  have nodup := List.nodup_cons.mpr ⟨fresh, Overlap.compatibleResponses_nodup direct observed selected.responseKey⟩
  change (Overlap.profile direct observed selected.responseKey).compatibleRivals <
    (Overlap.profile facts observed selected.responseKey).compatibleRivals
  simpa only [Overlap.profile_compatibleRivals, List.length_cons, Nat.succ_le_iff] using
    nodup.length_le_of_subset included

private def physicalBill (trace : List (Nat × Nat × Nat)) : Effort :=
  ⟨(trace.map (fun interval => weights.tick * interval.1)).sum,
    trace.foldr (fun interval peak => max (weights.slot * interval.2.1) peak) 0,
    (trace.map (fun interval => interval.2.2)).sum⟩

private theorem zero_bill (trace : Ink.Control.Trace) :
    charge weights Overlap.zeroLaw trace = physicalBill (trace.map Interval.physicalCharges) := by
  unfold charge physicalBill
  simp only [List.map_map, List.foldr_map, Interval.physicalCharges]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro interval _
  cases interval.recognition <;> rfl

/-- On every input all four standing entries have exactly the same execution
charge when the shared price of recognition is zero. The statement concerns
actual submissions, including the physical slots and marks. -/
theorem common_execution_at_zero_law (input : Nat × Nat) :
    ∃ execution : Effort, ∀ plan, ∃ output trace,
      Submitted (mastered plan) (display input) trace output ∧
      charge weights Overlap.zeroLaw trace = execution ∧
      Guarantees weights Overlap.zeroLaw (mastered plan) (display input)
        (fun board cost => readout board = some (input.1 + input.2) ∧ cost = execution) := by
  obtain ⟨output, sourceTrace, evaluated, answer⟩ := solves_addition input
  refine ⟨physicalBill (sourceTrace.map (sourceCharges 0)), ?_⟩
  intro plan
  obtain ⟨trace, path, physical⟩ := ofCode_execution evaluated (mastered plan) []
  have paid := (zero_bill trace).trans (congrArg physicalBill physical)
  refine ⟨output, trace, ⟨sweepTerm, entry_learned plan, rfl, path.run⟩, paid, ?_, ?_⟩
  · exact ⟨sweepTerm, entry_learned plan, rfl, path.finishes (.submit output)⟩
  · rintro other board ⟨entry, _, linked, ran⟩
    have same : entry = sweepTerm := (Option.some.inj linked).symm
    subst entry
    obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
    exact ⟨answer, paid⟩

end Grade4.InkStandingAddition
