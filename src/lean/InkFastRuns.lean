import InkObservation
import InkCaseInvestment

/-! A four-tick binary target submission has only one transition. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits}

/-- The two operands vary independently at fixed relative sites. The base board
supplies the cursor and every other cell except for the fresh target. -/
structure BinaryTarget (limits : Limits) (First Second : Type) where
  first : Offset limits
  second : Offset limits
  target : Offset limits
  distinct : [first.val, second.val, target.val].Nodup
  base : Board limits
  firstGlyph : First → Glyph limits
  secondGlyph : Second → Glyph limits
  firstInjective : Function.Injective firstGlyph
  secondInjective : Function.Injective secondGlyph
  result : First → Second → Glyph limits
  variesFirst : ∀ x y, ∃ other, result x y ≠ result other y
  variesSecond : ∀ x y, ∃ other, result x y ≠ result x other

namespace BinaryTarget

variable {First Second : Type} (problem : BinaryTarget limits First Second)

def input (x : First) (y : Second) : Board limits :=
  { problem.base with ink := fun site =>
      if site = Ink.shift problem.base.pos problem.first.val then some (problem.firstGlyph x)
      else if site = Ink.shift problem.base.pos problem.second.val then some (problem.secondGlyph y)
      else if site = Ink.shift problem.base.pos problem.target.val then none
      else problem.base.ink site }

def Correct (x : First) (y : Second) (output : Board limits) : Prop :=
  output.pos = problem.base.pos ∧
  sample output problem.target = some (problem.result x y)

def AllSubmissionsCorrect (memory : Memory limits) : Prop :=
  ∀ x y trace output, Submitted memory (problem.input x y) trace output →
    problem.Correct x y output

private theorem shift_eq (origin a b : Site) : Ink.shift origin a = Ink.shift origin b ↔ a = b := by
  simp [Ink.shift, Prod.ext_iff]

private theorem fresh (x : First) (y : Second) :
    sample (problem.input x y) problem.target = none := by
  have first : problem.target.val ≠ problem.first.val :=
    fun equal => (List.nodup_cons.mp problem.distinct).1 (by simp [equal])
  have second : problem.target.val ≠ problem.second.val :=
    fun equal => (List.nodup_cons.mp (List.nodup_cons.mp problem.distinct).2).1 (by simp [equal])
  simp [input, sample, shift_eq, first, second]

private theorem replay_operand {memory : Memory limits} (solves : problem.AllSubmissionsCorrect memory)
    {x x' : First} {y y' : Second} {trace : Trace} {output : Board limits} {sites : List Site}
    (correct : problem.Correct x y output)
    (replay : ∀ other : Board limits,
      (∀ site ∈ sites, (problem.input x y).ink (Ink.shift (problem.input x y).pos site) =
        other.ink (Ink.shift other.pos site)) →
      ∃ replayed, Submitted memory other trace replayed ∧
        (∀ site, output.pos = Ink.shift (problem.input x y).pos site → replayed.pos = Ink.shift other.pos site) ∧
        (∀ site, (problem.input x y).ink (Ink.shift (problem.input x y).pos site) =
          other.ink (Ink.shift other.pos site) →
          output.ink (Ink.shift (problem.input x y).pos site) = replayed.ink (Ink.shift other.pos site)))
    (agree : ∀ site ∈ sites, (problem.input x y).ink (Ink.shift problem.base.pos site) =
      (problem.input x' y').ink (Ink.shift problem.base.pos site)) :
    problem.result x y = problem.result x' y' := by
  obtain ⟨replayed, submitted, _, preserved⟩ := replay (problem.input x' y') agree
  have accepted := solves x' y' trace replayed submitted
  have equal := preserved problem.target.val (by
    change sample (problem.input x y) problem.target = sample (problem.input x' y') problem.target
    simp only [problem.fresh])
  change output.ink (Ink.shift problem.base.pos problem.target.val) =
    replayed.ink (Ink.shift problem.base.pos problem.target.val) at equal
  have first := correct.2
  have second := accepted.2
  unfold sample at first second
  rw [correct.1] at first
  rw [accepted.1] at second
  exact Option.some.inj (first.symm.trans (equal.trans second))

/-- Replaying a submission must read both operands. The fresh target adds one
further observation, and each successful transition reserves a physical tick. -/
theorem fast_trace_singleton {memory : Memory limits} (solves : problem.AllSubmissionsCorrect memory)
    {x : First} {y : Second} {trace : Trace} {output : Board limits}
    (submitted : Submitted memory (problem.input x y) trace output)
    (fast : (trace.map Interval.ticks).sum ≤ 4) :
    ∃ interval, trace = [interval] := by
  obtain ⟨sites, budget, unchanged, replay⟩ := submitted.replay_budget
  have correct := solves x y trace output submitted
  have targetPresent : problem.target.val ∈ sites := by
    apply Classical.byContradiction
    intro absent
    have equal := unchanged _ absent
    change output.ink (Ink.shift problem.base.pos problem.target.val) = sample (problem.input x y) problem.target at equal
    rw [problem.fresh, ← correct.1] at equal
    change sample output problem.target = none at equal
    rw [correct.2] at equal
    contradiction
  have firstPresent : problem.first.val ∈ sites := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨x', different⟩ := problem.variesFirst x y
    apply different (problem.replay_operand solves correct replay ?_)
    intro site present
    have outside : site ≠ problem.first.val := fun equal => absent (equal ▸ present)
    simp [input, shift_eq, outside]
  have secondPresent : problem.second.val ∈ sites := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨y', different⟩ := problem.variesSecond x y
    apply different (problem.replay_operand solves correct replay ?_)
    intro site present
    have outside : site ≠ problem.second.val := fun equal => absent (equal ▸ present)
    simp [input, shift_eq, outside]
  have three : 3 ≤ sites.length := by
    apply problem.distinct.length_le_of_subset
    intro site present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact firstPresent
    · exact secondPresent
    · exact targetPresent
  cases trace with
  | nil =>
    change sites.length + 0 ≤ 0 at budget
    omega
  | cons head tail =>
    change sites.length + (tail.length + 1) ≤ head.ticks + (tail.map Interval.ticks).sum at budget
    change head.ticks + (tail.map Interval.ticks).sum ≤ 4 at fast
    have empty : tail.length = 0 := by omega
    exact ⟨head, by rw [List.length_eq_zero_iff.mp empty]⟩


/-- The actual mastered case identifies the values at both operand sites. -/
def RootCase (memory : Memory limits) (x : First) (y : Second) (cue : Observation limits) : Prop :=
  cue.length = 2 ∧ (problem.first, some (problem.firstGlyph x)) ∈ cue ∧ (problem.second, some (problem.secondGlyph y)) ∈ cue ∧
  ∃ term ∈ memory.procedures, ∃ response, (cue, response) ∈ casesAt term

private theorem operand_pair (x : First) (y : Second) :
    sample (problem.input x y) problem.first = some (problem.firstGlyph x) ∧
    sample (problem.input x y) problem.second = some (problem.secondGlyph y) := by
  have second : problem.second.val ≠ problem.first.val :=
    fun equal => (List.nodup_cons.mp problem.distinct).1 (by simp [equal])
  simp [input, sample, shift_eq, second]

private theorem missing_operand {memory : Memory limits} (solves : problem.AllSubmissionsCorrect memory)
    {x : First} {y : Second} {offsets : List (Offset limits)}
    (resubmit : ∀ x' y', (∀ offset ∈ offsets,
      sample (problem.input x y) offset = sample (problem.input x' y') offset) →
      ∃ trace output, Submitted memory (problem.input x' y') trace output ∧
        sample output problem.target = some (problem.result x y)) :
    problem.first ∈ offsets ∧ problem.second ∈ offsets := by
  constructor
  · apply Classical.byContradiction
    intro absent
    obtain ⟨other, different⟩ := problem.variesFirst x y
    obtain ⟨trace, output, submitted, result⟩ := resubmit other y (by
      intro offset member
      have outside : offset.val ≠ problem.first.val :=
        fun equal => absent (Subtype.ext equal ▸ member)
      simp [sample, input, shift_eq, outside])
    exact different (Option.some.inj (result.symm.trans (solves other y trace output submitted).2))
  · apply Classical.byContradiction
    intro absent
    obtain ⟨other, different⟩ := problem.variesSecond x y
    obtain ⟨trace, output, submitted, result⟩ := resubmit x other (by
      intro offset member
      have outside : offset.val ≠ problem.second.val :=
        fun equal => absent (Subtype.ext equal ▸ member)
      simp [sample, input, shift_eq, outside])
    exact different (Option.some.inj (result.symm.trans (solves x other trace output submitted).2))

private theorem record_target (x : First) (y : Second) (glyph : Glyph limits) :
    ∃ output, depositAt problem.target glyph (problem.input x y) = some output ∧
      sample output problem.target = some glyph := by
  let board := problem.input x y
  let site := shift board.pos problem.target.val
  refine ⟨{ board with ink := fun atSite => if atSite = site then some glyph else board.ink atSite }, ?_, ?_⟩
  · simp [depositAt, board, site, problem.fresh, guard, bind, Option.bind, pure]
  · simp [sample, site]

private theorem resubmit_write {memory : Memory limits} {entry rest : Term limits}
    (learned : entry ∈ memory.procedures) (standing : memory.entry = some entry)
    (stopped : enter rest = .reply true) (x : First) (y : Second) (glyph : Glyph limits) (ticks slots : Nat)
    (perform : ∃ interval, Step memory (State.start entry (problem.input x y)) interval
        (finishDeposit (problem.input x y) [] problem.target glyph rest ticks slots).2) :
    ∃ trace output, Submitted memory (problem.input x y) trace output ∧
      sample output problem.target = some glyph := by
  obtain ⟨output, written, marked⟩ := problem.record_target x y glyph
  obtain ⟨interval, stepped⟩ := perform
  have returned : (finishDeposit (problem.input x y) [] problem.target glyph rest ticks slots).2 =
      State.returned output true := by simp [finishDeposit, written, stopped, State.returned]
  rw [returned] at stepped
  exact ⟨[interval], output, ⟨entry, learned, standing, .step stepped (.refl _)⟩, marked⟩

private theorem check_deposit
    {input output : Board limits} {target : Offset limits} {glyph : Glyph limits}
    {rest : Term limits} {ticks slots : Nat}
    (finished : (finishDeposit input [] target glyph rest ticks slots).2 = State.returned output true) :
    (finishDeposit input [] target glyph rest ticks slots).1.ticks = ticks + 2 ∧
      enter rest = .reply true ∧ depositAt target glyph input = some output := by
  cases result : depositAt target glyph input with
  | none => simp [finishDeposit, result, State.returned] at finished
  | some updated =>
    simp [finishDeposit, result, State.returned] at finished
    obtain ⟨rfl, stopped⟩ := finished
    exact ⟨by simp [finishDeposit, result, physical], stopped, rfl⟩

private theorem deposit_target (x : First) (y : Second) {output : Board limits}
    {target : Offset limits} {glyph : Glyph limits}
    (correct : problem.Correct x y output)
    (written : depositAt target glyph (problem.input x y) = some output) :
    target = problem.target ∧ glyph = problem.result x y := by
  unfold depositAt at written
  cases fresh : (sample (problem.input x y) target).isNone <;>
    simp [fresh, guard, bind, Option.bind, pure] at written
  subst output
  have targetEqual : target = problem.target := by
    apply Classical.byContradiction
    intro outside
    have different : problem.target.val ≠ target.val := fun equal => outside (Subtype.ext equal.symm)
    have answer := correct.2
    simp only [sample, input] at answer
    have inputBlank := problem.fresh x y
    simp only [sample, input] at inputBlank
    simp only [shift_eq, different, ite_false] at answer
    simp only [shift_eq] at inputBlank
    rw [inputBlank] at answer
    contradiction
  subst target
  have answer := correct.2
  simpa [sample] using answer

private theorem mapM_samples {offsets : List (Offset limits)} {one another : Board limits}
    (matching : ∀ offset ∈ offsets, sample one offset = sample another offset) :
    offsets.mapM (sample one) = offsets.mapM (sample another) := by
  induction offsets with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.mapM_cons, matching head (List.mem_cons_self ..)]
    rw [ih (fun child present => matching child (List.mem_cons_of_mem _ present))]

private theorem lookup_association (recollection : Recollection limits) (rest : Term limits) (board : Board limits)
    (nonempty : recollection.inputs ≠ []) {glyph : Glyph limits}
    (resolved : lookupResponse recollection rest board = .deposit recollection.target glyph rest) :
    (operandFacts recollection board, .deposit recollection.target glyph rest) ∈ casesAt (.inferAt recollection rest) := by
  unfold lookupResponse at resolved
  cases sampled : recollection.inputs.mapM (sample board) with
  | none => simp [sampled, Option.bind] at resolved
  | some values =>
    have answered : answer recollection values = some glyph := by
      cases result : answer recollection values <;> simp_all [Option.bind]
    have rowExists : ∃ item ∈ recollection.items, item.2 = values := by
      apply Classical.byContradiction
      intro missing
      have empty : recollection.items.filter (fun item => values == item.2) = [] := by
        cases filtered : recollection.items.filter (fun item => values == item.2) with
        | nil => rfl
        | cons item tail =>
          have member : item ∈ recollection.items.filter (fun item => values == item.2) := by
            rw [filtered]
            exact List.mem_cons_self
          have checks := List.mem_filter.mp member
          exact (missing ⟨item, checks.1, (beq_iff_eq.mp checks.2).symm⟩).elim
      simp [answer, empty, unanimous] at answered
    have observations : operandFacts recollection board = recollection.inputs.zip (values.map some) := by
      unfold operandFacts
      suffices ∀ (offsets : List (Offset limits)) (seen : List (Glyph limits)),
          offsets.mapM (sample board) = some seen →
          offsets.map (fun offset => (offset, sample board offset)) = offsets.zip (seen.map some) by
        exact this _ _ sampled
      intro offsets
      induction offsets with
      | nil => intros; rfl
      | cons offset tail ih =>
        intro seen read
        simp only [List.mapM_cons] at read
        cases first : sample board offset <;> cases later : tail.mapM (sample board) <;>
          simp [first, later, bind, Option.bind, pure] at read
        subst seen
        simp [first, ih _ later]
    obtain ⟨item, present, equal⟩ := rowExists
    have hasInputs : recollection.inputs.isEmpty = false := by cases inputs : recollection.inputs <;> simp_all
    simp only [casesAt, hasInputs, Bool.false_eq_true, ↓reduceIte]
    apply List.mem_filterMap.mpr
    exact ⟨item, present, by simp [equal, answered, observations]⟩

private theorem field_facts (field : Field limits) (board : Board limits) :
    (field.observe board).facts = field.sites.map (fun offset => (offset, sample board offset)) := by
  change field.sites.zip (field.sites.map (sample board)) = _
  generalize field.sites = offsets
  induction offsets with
  | nil => rfl
  | cons offset tail ih => simp [ih]

private theorem zip_nodup {α β : Type} {left : List α} (right : List β)
    (distinct : left.Nodup) : (left.zip right).Nodup := by
  induction left generalizing right with
  | nil => simp
  | cons head tail ih =>
    cases right with
    | nil => simp
    | cons next rest =>
      obtain ⟨absent, tailDistinct⟩ := List.nodup_cons.mp distinct
      exact List.nodup_cons.mpr ⟨fun present => absent (List.of_mem_zip present).1, ih rest tailDistinct⟩

private theorem case_nodup {term : Term limits} {cue : Observation limits} {response : Consequence limits}
    (belongs : (cue, response) ∈ casesAt term) : cue.Nodup := by
  cases term with
  | branch field cases arms =>
    obtain ⟨entry, _, equal⟩ := List.mem_map.mp belongs
    cases equal
    exact zip_nodup _ (List.nodup_iff_pairwise_ne.mpr (field.ordered.imp (by
      intro first second order equal
      subst second
      exact order.elim (Int.lt_irrefl _) (fun same => Int.lt_irrefl _ same.2))))
  | occupied offset rest =>
    obtain ⟨value, _, equal⟩ := List.mem_map.mp belongs
    cases equal
    simp
  | sweep sensor body rest =>
    obtain ⟨value, _, equal⟩ := List.mem_map.mp belongs
    cases equal
    simp [Sample.facts, singletonSample, sensorField]
  | inferAt recollection rest =>
    simp only [casesAt] at belongs
    split at belongs
    · simp at belongs
    · obtain ⟨item, _, result⟩ := List.mem_filterMap.mp belongs
      cases reply : answer recollection item.2 with
      | none => simp [reply] at result
      | some glyph =>
        simp only [reply, Option.map_some, Option.some.injEq, Prod.mk.injEq] at result
        obtain ⟨rfl, _⟩ := result
        exact zip_nodup _ (List.nodup_cons.mp recollection.distinct).2
  | _ => simp [casesAt] at belongs

private theorem make_root_case {memory : Memory limits} {x : First} {y : Second}
    {cue : Observation limits} {term : Term limits} {response : Consequence limits}
    (learned : term ∈ memory.procedures) (belongs : (cue, response) ∈ casesAt term)
    (upper : cue.length ≤ 2)
    (operands : problem.first ∈ cue.map Prod.fst ∧ problem.second ∈ cue.map Prod.fst)
    (values : ∀ fact ∈ cue, fact.2 = sample (problem.input x y) fact.1) :
    problem.RootCase memory x y cue := by
  obtain ⟨first, firstMember, firstSite⟩ := List.mem_map.mp operands.1
  obtain ⟨second, secondMember, secondSite⟩ := List.mem_map.mp operands.2
  have firstFact : first = (problem.first, some (problem.firstGlyph x)) :=
    Prod.ext firstSite (by simpa [firstSite] using (values first firstMember).trans (by rw [firstSite]; exact (problem.operand_pair x y).1))
  have secondFact : second = (problem.second, some (problem.secondGlyph y)) :=
    Prod.ext secondSite (by simpa [secondSite] using (values second secondMember).trans (by rw [secondSite]; exact (problem.operand_pair x y).2))
  have unequal : problem.first ≠ problem.second := by
    intro equal
    exact (List.nodup_cons.mp problem.distinct).1 (by simp [equal])
  have lower : 2 ≤ cue.length := by
    apply (show [(problem.first, some (problem.firstGlyph x)), (problem.second, some (problem.secondGlyph y))].Nodup by simp [unequal]).length_le_of_subset
    intro fact present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact firstFact ▸ firstMember
    · exact secondFact ▸ secondMember
  exact ⟨by omega, firstFact ▸ firstMember, secondFact ▸ secondMember, term, learned, response, belongs⟩


private theorem recall_case {memory : Memory limits} (solves : problem.AllSubmissionsCorrect memory)
    {field : Field limits} {x : First} {y : Second} {rest : Term limits}
    (learned : Term.recall field ∈ memory.procedures)
    (standing : memory.entry = some (.recall field))
    (stopped : enter rest = .reply true)
    (available : memory.OpenCases field (problem.input x y)
      (.deposit problem.target (problem.result x y) rest))
    (arity : field.sites.length ≤ 2) :
    ∃ cue, problem.RootCase memory x y cue := by
  obtain ⟨term, mastered, cue, belongs, matching⟩ := available
  have observed : cue ⊆ field.sites.map (fun offset => (offset, sample (problem.input x y) offset)) := by
    simpa only [Overlap.FullyMatches, field_facts] using matching
  have operands := problem.missing_operand solves (offsets := cue.map Prod.fst) (x := x) (y := y)
    (fun x' y' agrees => problem.resubmit_write learned standing stopped x' y' _
      field.sites.length field.sites.length (by
        have opens : memory.OpenCases field (problem.input x' y')
            (.deposit problem.target (problem.result x y) rest) := by
          refine ⟨term, mastered, cue, belongs, ?_⟩
          intro fact present
          rw [field_facts]
          obtain ⟨offset, sampled, rfl⟩ := List.mem_map.mp (observed present)
          exact List.mem_map.mpr ⟨offset, sampled,
            Prod.ext rfl ((agrees offset (List.mem_map_of_mem present)).symm)⟩
        exact ⟨_, Step.recall _ [] field _ opens⟩))
  have upper := (case_nodup belongs).length_le_of_subset observed
  rw [List.length_map] at upper
  refine ⟨cue, problem.make_root_case mastered belongs (by omega) operands ?_⟩
  intro fact present
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp (observed present)
  rfl

private theorem lookup_case {memory : Memory limits} (solves : problem.AllSubmissionsCorrect memory)
    {recollection : Recollection limits} {x : First} {y : Second} {rest : Term limits}
    (learned : Term.inferAt recollection rest ∈ memory.procedures)
    (standing : memory.entry = some (.inferAt recollection rest))
    (stopped : enter rest = .reply true)
    (target : recollection.target = problem.target)
    (resolved : lookupResponse recollection rest (problem.input x y) =
      .deposit recollection.target (problem.result x y) rest)
    (nonempty : recollection.inputs ≠ []) (arity : recollection.inputs.length ≤ 2) :
    ∃ cue, problem.RootCase memory x y cue := by
  have operands := problem.missing_operand solves (offsets := recollection.inputs) (x := x) (y := y)
    (fun x' y' agrees => problem.resubmit_write learned standing stopped x' y' _
      recollection.inputs.length recollection.inputs.length (by
        have same : lookupResponse recollection rest (problem.input x' y') =
            .deposit recollection.target (problem.result x y) rest := by
          unfold lookupResponse at resolved ⊢
          rw [← mapM_samples agrees, resolved]
        have head := Step.lookup (memory := memory) (problem.input x' y') [] recollection rest
        refine ⟨(lookupResult memory recollection rest (problem.input x' y') []).1, ?_⟩
        have hasInputs : recollection.inputs.isEmpty = false := by cases inputs : recollection.inputs <;> simp_all
        simpa [State.start, enter, hasInputs, lookupResult, same, target] using head))
  let cue := operandFacts recollection (problem.input x y)
  have belongs := lookup_association recollection rest (problem.input x y) nonempty resolved
  have mapSites : cue.map Prod.fst = recollection.inputs := by
    simp [cue, operandFacts, List.map_map, Function.comp_def]
  refine ⟨cue, problem.make_root_case learned belongs (by simpa [cue, operandFacts] using arity)
    (by simpa only [mapSites] using operands) ?_⟩
  intro fact present
  obtain ⟨offset, _, rfl⟩ := List.mem_map.mp present
  rfl

private theorem enter_inferAt {term : Term limits} {recollection : Recollection limits} {rest : Term limits}
    (active : enter term = .enter (.inferAt recollection rest)) :
    term = .inferAt recollection rest := by
  cases term <;> simp only [enter, Consequence.enter.injEq] at active
  case inferAt other tail =>
    split at active
    · split at active
      · cases active
      · simpa using active
    · simpa using active
  all_goals cases active

private theorem enter_recall {term : Term limits} {field : Field limits}
    (active : enter term = .enter (.recall field)) : term = .recall field := by
  cases term <;> simp only [enter, Consequence.enter.injEq] at active
  case inferAt recollection rest =>
    split at active
    · split at active <;> cases active
    · cases active
  all_goals cases active <;> rfl

private theorem board_take (board : Board limits) (stack : List (Frame limits))
    (selected : Consequence limits) : (State.take board stack selected).board = board := by
  cases selected <;> rfl

private theorem recall_returns_deposit {memory : Memory limits} {board output : Board limits}
    {stack : List (Frame limits)} {field : Field limits} {selected : Consequence limits}
    (finished : (recallResult memory field board stack selected).2 = State.returned output true)
    (changed : output.ink ≠ board.ink) :
    ∃ target glyph rest, selected = .deposit target glyph rest := by
  cases selected <;> try exact ⟨_, _, _, rfl⟩
  all_goals
    exfalso
    apply changed
    have same := congrArg (fun state : State limits => state.board.ink) finished
    simpa [recallResult, board_take, State.returned] using same.symm


/-- A four-tick submission uses an acquired case identifying both operands. -/
theorem fast_submission_root_case {memory : Memory limits} (solves : problem.AllSubmissionsCorrect memory)
    {x : First} {y : Second} {trace : Trace} {output : Board limits}
    (submitted : Submitted memory (problem.input x y) trace output)
    (fast : (trace.map Interval.ticks).sum ≤ 4) :
    ∃ cue, problem.RootCase memory x y cue := by
  have correct := solves x y trace output submitted
  have changed : output.ink ≠ (problem.input x y).ink := by
    intro equal
    have same := congrFun equal (Ink.shift problem.base.pos problem.target.val)
    change _ = sample (problem.input x y) problem.target at same
    rw [problem.fresh, ← correct.1] at same
    change sample output problem.target = none at same
    rw [correct.2] at same
    contradiction
  obtain ⟨interval, rfl⟩ := problem.fast_trace_singleton solves submitted fast
  have tickBound : interval.ticks ≤ 4 := by simpa using fast
  obtain ⟨entry, learned, standing, ran⟩ := submitted
  have single : Step memory (State.start entry (problem.input x y)) interval (State.returned output true) := by
    cases ran with
    | step head tail =>
      cases tail
      exact head
  generalize sourceEq : State.start entry (problem.input x y) = source at single
  generalize returnEq : State.returned output true = destination at single
  cases single with
  | lookup board stack recollection rest =>
    have sameBoard : problem.input x y = board := congrArg State.board sourceEq
    have sameStack : [] = stack := congrArg State.stack sourceEq
    subst board
    subst stack
    have active : enter entry = .enter (.inferAt recollection rest) := congrArg State.current sourceEq
    have root := enter_inferAt active
    subst entry
    have picked : ∃ glyph, lookupResponse recollection rest (problem.input x y) =
        .deposit recollection.target glyph rest := by
      cases result : ((recollection.inputs.mapM (sample (problem.input x y))).bind (answer recollection)) with
      | some glyph => exact ⟨glyph, by simp [lookupResponse, result]⟩
      | none =>
        have impossible := congrArg State.current returnEq
        simp [lookupResult, lookupResponse, result, State.returned, State.take] at impossible
    obtain ⟨glyph, picked⟩ := picked
    have finished := check_deposit (by simpa [lookupResult, picked] using returnEq.symm)
    obtain ⟨target, value⟩ := problem.deposit_target x y correct finished.2.2
    have nonempty : recollection.inputs ≠ [] := by
      intro empty
      have answered : answer recollection [] = some glyph := by
        cases result : answer recollection [] <;> simp [lookupResponse, empty, result, Option.bind] at picked ⊢
        exact picked
      simp [enter, empty, answered] at active
    have exactTicks : (lookupResult memory recollection rest (problem.input x y) []).1.ticks =
        recollection.inputs.length + 2 := by
      simp only [lookupResult, picked]
      split <;> simpa [readMoment] using finished.1
    exact problem.lookup_case solves learned standing finished.2.1 target
      (by simpa [value] using picked) nonempty (by omega)
  | «recall» board stack field selected available =>
    have sameBoard : problem.input x y = board := congrArg State.board sourceEq
    have sameStack : [] = stack := congrArg State.stack sourceEq
    subst board
    subst stack
    have root := enter_recall (show enter entry = .enter (.recall field) from congrArg State.current sourceEq)
    subst entry
    obtain ⟨target, glyph, rest, rfl⟩ := recall_returns_deposit returnEq.symm changed
    have finished := check_deposit (by simpa [recallResult] using returnEq.symm)
    obtain ⟨targetEqual, value⟩ := problem.deposit_target x y correct finished.2.2
    subst target
    subst glyph
    have exactTicks : (recallResult memory field (problem.input x y) []
        (.deposit problem.target (problem.result x y) rest)).1.ticks = field.sites.length + 2 := by
      simpa [recallResult, readMoment] using finished.1
    exact problem.recall_case solves learned standing finished.2.1 available (by omega)
  | deposit board stack target glyph rest =>
    have sameBoard : problem.input x y = board := congrArg State.board sourceEq
    have sameStack : [] = stack := congrArg State.stack sourceEq
    subst board
    subst stack
    have active : enter entry = .deposit target glyph rest := congrArg State.current sourceEq
    have finished := check_deposit returnEq.symm
    obtain ⟨targetEqual, value⟩ := problem.deposit_target x y correct finished.2.2
    subst target
    subst glyph
    have operands := problem.missing_operand solves (offsets := []) (x := x) (y := y)
      (fun x' y' _ => problem.resubmit_write learned standing finished.2.1 x' y' _ 0 0 (by
        refine ⟨(finishDeposit (problem.input x' y') [] problem.target (problem.result x y) rest 0 0).1, ?_⟩
        simpa [State.start, active] using
          Step.deposit (memory := memory) (problem.input x' y') [] problem.target (problem.result x y) rest))
    simp at operands
  | _ =>
    exfalso
    apply changed
    have atStart := congrArg (fun state : State limits => state.board.ink) sourceEq
    have atEnd := congrArg (fun state : State limits => state.board.ink) returnEq
    simp only [State.start] at atStart
    simp only [State.returned, board_take, recallResult] at atEnd
    exact atEnd.trans atStart.symm


/-- Every distinct operand pair with a fast submission takes at least one step of learning.
The finite list states the portion of the task family to be charged. -/
theorem fast_pairs_learned {organization : DAG.Organization limits} {entry : Term limits} {learning : DAG.Learning}
    (prepared : DAG.Prepares organization learning)
    (solves : problem.AllSubmissionsCorrect (organization.memory entry))
    (pairs : List (First × Second)) (distinct : pairs.Nodup)
    (fast : ∀ pair ∈ pairs, ∃ trace output,
      Submitted (organization.memory entry) (problem.input pair.1 pair.2) trace output ∧
        (trace.map Interval.ticks).sum ≤ 4) :
    pairs.length ≤ learning.total := by
  classical
  have covered : ∀ pair : { pair // pair ∈ pairs }, ∃ cue,
      problem.RootCase (organization.memory entry) pair.val.1 pair.val.2 cue := by
    intro pair
    obtain ⟨trace, output, submitted, paid⟩ := fast pair.val pair.property
    exact problem.fast_submission_root_case solves submitted paid
  let cue := fun pair : { pair // pair ∈ pairs } => Classical.choose (covered pair)
  have witnesses : ∀ pair, problem.RootCase (organization.memory entry) pair.val.1 pair.val.2 (cue pair) :=
    fun pair => Classical.choose_spec (covered pair)
  have injective : Function.Injective cue := by
    intro first second same
    obtain ⟨_, firstSeen, secondSeen, term, _, response, belongs⟩ := witnesses first
    obtain ⟨_, firstAgain, secondAgain, _⟩ := witnesses second
    have assign := (casesAt_valid belongs).2
    rw [← same] at firstAgain secondAgain
    apply Subtype.ext
    exact Prod.ext
      (problem.firstInjective (Option.some.inj (assign _ firstSeen _ firstAgain rfl)))
      (problem.secondInjective (Option.some.inj (assign _ secondSeen _ secondAgain rfl)))
  have attachedDistinct : pairs.attach.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro first second firstBound secondBound ordered equal
    have pairDistinct := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp distinct)
    exact pairDistinct first second (by simpa using firstBound) (by simpa using secondBound) ordered
      (by simpa using congrArg Subtype.val equal)
  have cueDistinct : (pairs.attach.map cue).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.Pairwise.map cue (fun _ _ unequal equal => unequal (injective equal))
      (List.nodup_iff_pairwise_ne.mp attachedDistinct))
  have bound := DAG.Prepares.total_ge_cues prepared (pairs.attach.map cue) cueDistinct
    (fun _ member => by
      obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_of_eq (witnesses pair).1.symm)
    (fun _ member => by
      obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
      obtain ⟨term, mastered, reply, stored⟩ := (witnesses pair).2.2.2
      have atRoot : term ∈ instructions term := by cases term <;> simp [instructions]
      exact ⟨term, mastered, term, atRoot, reply, stored⟩)
  simpa only [List.length_map, List.length_attach] using bound

end BinaryTarget

end Ink.Control
