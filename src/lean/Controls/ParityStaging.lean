import Comparison
import TaskContract
import SkillModel
import InkMachine

/-! An unbounded parity task and three curricula for its shared Ink program. -/

set_option autoImplicit false

namespace ParityStaging

open Ink SkillModel Contracts Comparison

/-- Binary glyphs and a local window large enough for the parity rule. -/
@[reducible] def limits : Ink.Limits := ⟨2, 2, 3, 4⟩

/-- A binary glyph on the parity board. -/
abbrev Bit := Ink.Glyph limits

/-- A finite strip of columns, with three operands per column and no width bound. -/
abbrev Input := List (Bit × Bit × Bit)

/-- The two observed rows, including the blank tail. -/
abbrev Output := Nat → Option Bit × Option Bit

/-- Exclusive or of two glyphs. -/
def parity (first second : Bit) : Bit := if first = second then 0 else 1

/-- The intermediate and final parity at a column, or blanks beyond the input. -/
def expected (columns : Input) (index : Nat) : Option Bit × Option Bit :=
  match columns[index]? with
  | none => (none, none)
  | some (first, second, third) => (some (parity first second), some (parity (parity first second) third))

/-- Require both output rows at every nonnegative column. -/
def problem : Task Input Output :=
  ⟨⟨[]⟩, fun columns output => output = expected columns, fun columns => ⟨expected columns, rfl⟩⟩

private def boardAt (columns : Input) (index : Nat) : Ink.Board limits where
  pos := (index, 0)
  ink := fun (column, row) =>
    if 0 ≤ column then
      match columns[column.toNat]? with
      | none => none
      | some (first, second, third) =>
        if row = 0 then some first else if row = 1 then some second else if row = 3 then some third
        else if column < (index : Int) then
          if row = 2 then some (parity first second)
          else if row = 4 then some (parity (parity first second) third) else none
        else none
    else none

/-- Place the operands at rows zero, one, and three with the cursor at the origin. -/
def mount (columns : Input) : Ink.Board limits where
  pos := (0, 0)
  ink := fun (column, row) =>
    if 0 ≤ column then do
      let (first, second, third) ← columns[column.toNat]?
      if row = 0 then some first else if row = 1 then some second else if row = 3 then some third else none
    else none

private theorem mount_eq (columns : Input) : mount columns = boardAt columns 0 := by
  unfold mount boardAt
  congr 1
  funext site
  rcases site with ⟨column, row⟩
  by_cases nonnegative : 0 ≤ column
  · have noOutput : ¬ column < 0 := by omega
    cases present : columns[column.toNat]? <;> simp [nonnegative, noOutput, bind, Option.bind, present]
  · simp [nonnegative]

/-- The port only mounts operands and reads rows two and four. -/
def paper : Port problem (Ink.Board limits) (Ink.Board limits) :=
  ⟨mount, fun board index => (board.ink (index, 2), board.ink (index, 4))⟩

private def here : Offset limits := ⟨(0, 0), by decide⟩
private def below : Offset limits := ⟨(0, 1), by decide⟩
private def south : UnitStep := ⟨(0, 1), by decide⟩
private def north : UnitStep := ⟨(0, -1), by decide⟩
private def east : UnitStep := ⟨(1, 0), by decide⟩

private def binaryTable (rows : List (Bit × List Bit))
    (bounded : rows.length ≤ limits.rows)
    (proper : rows.Pairwise (fun first second => (first.1 :: first.2) < (second.1 :: second.2)) ∧
      ∀ row ∈ rows, row.2.length = 2) : Ink.Table limits where
  target := ⟨(0, 2), by decide⟩
  inputs := [here, below]
  distinct := by decide
  ordered := by decide
  small := by decide
  rows := rows
  bounded := bounded
  proper := proper

/-- The four-row XOR table reads the cursor and the cell below it and writes two rows down. -/
def rule : Ink.Table limits :=
  binaryTable [(0, [0, 0]), (0, [1, 1]), (1, [0, 1]), (1, [1, 0])] (by decide) (by decide)

/-- The shared inference as a standalone lesson. -/
def localRule : Ink.Code limits := .inferAt rule .stop

/-- Each sweep iteration applies the parity rule twice and advances east. -/
def body : Ink.Code limits :=
  .inferAt rule (.move south (.move south
    (.inferAt rule (.move north (.move north (.move east .stop))))))

/-- Sweep the occupied columns, applying the same rule at two heights in each column. -/
def whole : Ink.Code limits := .sweep (.occupied here) body .stop

private theorem local_ne_whole : localRule ≠ whole := by simp [localRule, whole]
private theorem whole_ne_local : whole ≠ localRule := Ne.symm local_ne_whole

/-- The 2D ink machine specialized to the binary parity limits. -/
noncomputable abbrev machine := Ink.machine limits
/-- The mastery state of a learner in the parity model. -/
abbrev State := MasteryState (Ink.Code limits)

/-- Mastery before any lessons. -/
def emptyState : State := fun _ => False

/-- The ideal containing the local rule alone. -/
def afterLocal : State := gain emptyState localRule
/-- The terminal ideal of the whole-only curriculum. -/
def afterAlone : State := gain emptyState whole
/-- The terminal ideal containing the local rule and the whole sweep. -/
def afterStaged : State := gain afterLocal whole

/-- Offer the whole sweep as the only lesson. -/
def alone : Curriculum (Code limits) Unit where
  vertices := [whole]
  nodup := by simp
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp
  indexed := fun _ program => program = whole
  indexed_mem := by simp

/-- Offer both lessons independently. -/
def bag : Curriculum (Code limits) Unit where
  vertices := [localRule, whole]
  nodup := by simp [local_ne_whole]
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp
  indexed := fun _ program => program = whole
  indexed_mem := by simp

/-- Require the local inference before offering the sweep. -/
def staged : Curriculum (Code limits) Unit where
  vertices := bag.vertices
  nodup := bag.nodup
  before := fun first second => first = localRule ∧ second = whole
  ends := by rintro _ _ ⟨rfl, rfl⟩; simp [bag]
  irrefl := by rintro _ ⟨rfl, equal⟩; exact local_ne_whole equal
  trans := fun _ _ _ first second => ⟨first.1, second.2⟩
  indexed := bag.indexed
  indexed_mem := bag.indexed_mem

/-- Singleton task family containing the unbounded parity problem. -/
def tasks (_ : Unit) : Task Input Output := problem
/-- Singleton port family projecting the parity problem onto the ink board. -/
def ports (tag : Unit) : Port (tasks tag) (Board limits) (Board limits) := paper
/-- Permit assessment as soon as the method is available. -/
def final (_ : Unit) : Bool := false

/-- Attempt the sweep once with no fallback. -/
def sweepMethod : Method (Code limits) := [[whole]]
/-- Shared empty starting mastery state. -/
def init (_ : Unit) : State := emptyState

/-- A compiled curriculum at the singleton parity port. -/
abbrev Candidate :=
  PortCandidate SkillCost ports Unit (Code limits) State (fun _ => Method (Code limits))

/-- Compile the one-lesson curriculum at the shared parity port. -/
noncomputable def aloneCandidate (weights : Weights) : Candidate :=
  toPortCandidate machine weights alone id final ports init

/-- Compile the edgeless two-lesson curriculum at the shared parity port. -/
noncomputable def bagCandidate (weights : Weights) : Candidate :=
  toPortCandidate machine weights bag id final ports init

/-- Compile the prerequisite curriculum at the shared parity port. -/
noncomputable def stagedCandidate (weights : Weights) : Candidate :=
  toPortCandidate machine weights staged id final ports init

private theorem bit_cases (glyph : Bit) : glyph = 0 ∨ glyph = 1 := by
  have bound := glyph.isLt
  change glyph.val < 2 at bound
  rcases (show glyph.val = 0 ∨ glyph.val = 1 by omega) with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

private def deposit (board : Board limits) (site : Site) (glyph : Bit) : Board limits :=
  { board with ink := fun queried => if queried = site then some glyph else board.ink queried }

private theorem fill_rule (board : Board limits) (first second : Bit)
    (blank : sample board rule.target = none)
    (firstSeen : sample board here = some first)
    (secondSeen : sample board below = some second) :
    fill rule board = some (deposit board (shift board.pos rule.target.val) (parity first second)) := by
  have ports_eq : rule.inputs = [here, below] := rfl
  unfold fill
  rw [blank, ports_eq]
  simp only [List.mapM_cons, firstSeen, secondSeen]
  rcases bit_cases first with rfl | rfl <;> rcases bit_cases second with rfl | rfl <;> rfl

private theorem board_sample (columns : Input) (index : Nat) :
    sample (boardAt columns index) here = columns[index]?.map (fun column => column.1) := by
  simp [sample, boardAt, here, shift]
  split <;> simp_all

private theorem body_runs (columns : Input) (index : Nat) (column : Bit × Bit × Bit)
    (present : columns[index]? = some column) :
    eval 8 body (boardAt columns index) = some ((boardAt columns (index + 1), true), outline body) := by
  rcases column with ⟨first, second, third⟩
  let upper := deposit (boardAt columns index) (index, 2) (parity first second)
  let lower : Board limits := { upper with pos := (index, 2) }
  have upperFill : fill rule (boardAt columns index) = some upper := by
    apply fill_rule
    all_goals simp [sample, rule, binaryTable, here, below, shift, boardAt, present]
  have lowerFill : fill rule lower =
      some (deposit lower (index, 4) (parity (parity first second) third)) := by
    apply fill_rule
    all_goals simp [sample, rule, binaryTable, here, below, shift, lower, upper, deposit, boardAt, present]
  have moved : shift (shift upper.pos south.val) south.val = lower.pos := by
    simp [upper, lower, deposit, boardAt, shift, south]
  have samePosition :
      shift (shift (shift (deposit lower (index, 4) (parity (parity first second) third)).pos north.val) north.val) east.val =
        (boardAt columns (index + 1)).pos := by
    simp [deposit, lower, boardAt, shift, north, east]
  have sameInk : (deposit lower (index, 4) (parity (parity first second) third)).ink =
      (boardAt columns (index + 1)).ink := by
    funext site
    rcases site with ⟨column, row⟩
    have next : (↑(index + 1) : Int) = (index : Int) + 1 := by omega
    by_cases current : column = (index : Int)
    · subst column
      simp only [deposit, lower, upper, boardAt, Int.natCast_nonneg, ite_true, Int.toNat_natCast, present,
        next, Int.lt_add_one_iff, Int.le_refl]
      by_cases top : row = 2 <;> by_cases bottom : row = 4 <;> simp_all
    · have prior : column < (index : Int) + 1 ↔ column < (index : Int) := by omega
      simp [deposit, lower, upper, boardAt, current, prior]
  unfold body
  simp only [eval, bind, Option.bind, pure, upperFill, outline]
  rw [moved]
  rw [lowerFill]
  change some ((({ ink := _, pos := _ } : Board limits), true), _) = _
  rw [sameInk, samePosition]

private def sweepTrace (count : Nat) : Trace (Code limits) :=
  match count with
  | 0 => [test (.occupied here) body]
  | count + 1 => test (.occupied here) body ::
    (inside (.occupied here) body (outline body) ++ resumeAt (.occupied here) body :: sweepTrace count)

private theorem sweep_runs (columns : Input) (count index : Nat) (remaining : index + count = columns.length) :
    eval (count + 9) whole (boardAt columns index) =
      some ((boardAt columns columns.length, true), sweepTrace count) := by
  induction count generalizing index with
  | zero =>
    have endIndex : index = columns.length := by omega
    subst index
    simp [whole, eval, sees, board_sample, sweepTrace]
  | succ count inductionStep =>
    have within : index < columns.length := by omega
    have present := List.getElem?_eq_getElem within
    have ran := eval_stable (enough := show 8 ≤ count + 9 by omega)
      (body_runs columns index columns[index] present)
    have rest := inductionStep (index + 1) (by omega)
    change eval ((count + 9) + 1) (.sweep (.occupied here) body .stop) _ = _
    rw [eval]
    simp only [sees, board_sample, present, Option.map_some, Option.isSome_some, ite_true, bind, Option.bind, pure, ran]
    change eval (count + 9) (.sweep (.occupied here) body .stop) (boardAt columns (index + 1)) = _ at rest
    rw [rest]
    rfl

private theorem final_readout (columns : Input) :
    paper.readout (boardAt columns columns.length) = expected columns := by
  funext index
  cases present : columns[index]? with
  | none => simp [paper, boardAt, expected, present]
  | some column =>
    have within : index < columns.length := by
      apply Nat.lt_of_not_ge
      intro beyond
      rw [List.getElem?_eq_none_iff.mpr beyond] at present
      contradiction
    rcases column with ⟨first, second, third⟩
    simp [paper, boardAt, expected, within]

private theorem cold_rule_empty : cold machine emptyState localRule = 4 := by
  exact shattered (easy machine emptyState) rule (by simp [easy, emptyState]) (by decide)

private theorem cold_sweep_empty : cold machine emptyState whole = 1 := by
  change Ink.demand (easy machine emptyState) (.sweep (.occupied here) body .stop) = 1
  simp [Ink.demand, easy, emptyState]

private theorem easy_local (key : Code limits) :
    easy machine afterLocal key ↔ key = localRule := by
  simp [easy, afterLocal, gain, emptyState, machine, Ink.machine, localRule, outline, lookup, eq_comm]

private theorem easy_whole (key : Code limits) :
    easy machine afterAlone key ↔ key = whole ∨ key = localRule := by
  simp [easy, afterAlone, gain, emptyState, machine, Ink.machine, whole, body, localRule,
    outline, test, inside, suspend, resumeAt, lookup, walk, eq_comm]

private theorem cold_local : cold machine afterLocal localRule = 0 :=
  cold_eq_zero_of_easy machine ((easy_local _).mpr rfl)

private theorem cold_whole_after_local : cold machine afterLocal whole = 1 := by
  change Ink.demand (easy machine afterLocal) (.sweep (.occupied here) body .stop) = 1
  simp [Ink.demand, easy_local, localRule]

private theorem cold_local_after_whole : cold machine afterAlone localRule = 0 :=
  cold_eq_zero_of_easy machine ((easy_whole _).mpr (Or.inr rfl))

private theorem cold_whole : cold machine afterAlone whole = 0 :=
  cold_eq_zero_of_easy machine ((easy_whole _).mpr (Or.inl rfl))

private theorem singleton_dedup {Element : Type} [BEq Element] (element : Element) :
    [element].eraseDups = [element] := rfl

private theorem measure_nil (weights : Weights) (mastered : State) :
    SkillModel.measure machine weights mastered [] = ⟨0, 0, 0⟩ := rfl

open Classical in
private theorem measure_cons (weights : Weights) (mastered : State)
    (moment : Event limits) (tail : Trace (Code limits)) :
    SkillModel.measure machine weights mastered (moment :: tail) =
      ⟨weights.tick * moment.ticks + weights.bind * (moment.direct.map (cold machine mastered)).getD 0 +
          (SkillModel.measure machine weights mastered tail).work,
        max (weights.slot * moment.shared + weights.focus *
          (moment.attention.map fun frame => (frame.eraseDups.map (cold machine mastered)).sum).sum)
          (SkillModel.measure machine weights mastered tail).live,
        moment.marks + (SkillModel.measure machine weights mastered tail).marks⟩ := rfl

/-- The cold XOR rule coordinates four rows, holds three ports and writes one glyph. -/
theorem study_localRule_empty (weights : Weights) :
    study machine weights emptyState localRule =
      ⟨4 * weights.tick + 4 * weights.bind, 3 * weights.slot + 4 * weights.focus, 1⟩ := by
  change SkillModel.measure machine weights emptyState [lookup rule] = _
  simp only [measure_cons, measure_nil, lookup, show Code.inferAt rule .stop = localRule from rfl,
    singleton_dedup, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Option.map_some, Option.getD_some, cold_rule_empty]
  simp [rule, binaryTable] <;> omega

private theorem body_outline :
    outline body = [lookup rule, walk, walk, lookup rule, walk, walk, walk] := rfl

private theorem study_sweep (weights : Weights) (mastered : State)
    (guardCold : cold machine mastered whole = 1) :
    study machine weights mastered whole =
      ⟨16 * weights.tick + weights.bind + 2 * (weights.bind * cold machine mastered localRule),
        4 * weights.slot + weights.focus + weights.focus * cold machine mastered localRule, 2⟩ := by
  have guardKey : Code.sweep (.occupied here) body .stop = whole := rfl
  have ruleKey : Code.inferAt rule .stop = localRule := rfl
  unfold study
  change SkillModel.measure machine weights mastered (outline (.sweep (.occupied here) body .stop)) = _
  simp only [outline, body_outline, inside, suspend, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    measure_cons, measure_nil, test, lookup, walk, resumeAt, Option.map_some, Option.map_none,
    Option.getD_some, Option.getD_none, List.sum_cons, List.sum_nil, guardKey, ruleKey, guardCold]
  congr 1 <;> simp [rule, binaryTable, singleton_dedup, guardCold, Nat.mul_add] <;> omega

/-- The cold sweep charges two four-row bindings and the sweep binding. -/
theorem study_whole_empty (weights : Weights) :
    study machine weights emptyState whole =
      ⟨16 * weights.tick + 9 * weights.bind, 4 * weights.slot + 5 * weights.focus, 2⟩ := by
  rw [study_sweep weights emptyState cold_sweep_empty, cold_rule_empty]
  congr 1 <;> omega

/-- Prior local-rule mastery removes both table bindings from sweep study. -/
theorem study_whole_after_localRule (weights : Weights) :
    study machine weights (gain emptyState localRule) whole =
      ⟨16 * weights.tick + weights.bind, 4 * weights.slot + weights.focus, 2⟩ := by
  change study machine weights afterLocal whole = _
  rw [study_sweep weights afterLocal cold_whole_after_local, cold_local]
  simp

private theorem trace_ticks (count : Nat) :
    ((sweepTrace count).map Moment.ticks).sum = 16 * count + 2 := by
  induction count with
  | zero => rfl
  | succ count inductionStep =>
    simp only [sweepTrace, inside, body_outline, suspend, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.sum_cons, test, lookup, walk, resumeAt, rule, binaryTable] at *
    simp only [List.length_cons, List.length_nil] at *
    omega

private theorem trace_measure (weights : Weights) (count : Nat) :
    SkillModel.measure machine weights afterAlone (sweepTrace count) =
      ⟨(16 * count + 2) * weights.tick, if count = 0 then weights.slot else 4 * weights.slot, 2 * count⟩ := by
  have guardKey : Code.sweep (.occupied here) body .stop = whole := rfl
  have ruleKey : Code.inferAt rule .stop = localRule := rfl
  induction count with
  | zero =>
    simp [sweepTrace, test, measure_cons, measure_nil, guardKey, cold_whole, singleton_dedup] <;> omega
  | succ count inductionStep =>
    have tailLoad : (if count = 0 then weights.slot else 4 * weights.slot) ≤ 4 * weights.slot := by
      split <;> omega
    simp only [sweepTrace, inside, body_outline, suspend, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, measure_cons, test, lookup, walk, resumeAt, guardKey, ruleKey,
      singleton_dedup, List.sum_cons, List.sum_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, cold_whole, cold_local_after_whole, inductionStep]
    congr 1 <;> simp [rule, binaryTable, Nat.mul_add, Nat.add_mul] <;> omega

private theorem trace_keys {moment : Event limits} (member : moment ∈ outline whole)
    {key : Code limits} (used : moment.direct = some key ∨ key ∈ moment.attention.flatten) :
    key = whole ∨ key = localRule := by
  have guardKey : Code.sweep (.occupied here) body .stop = whole := rfl
  have ruleKey : Code.inferAt rule .stop = localRule := rfl
  change moment ∈ outline (.sweep (.occupied here) body .stop) at member
  simp only [outline, inside, body_outline, suspend, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [test, lookup, walk, resumeAt, guardKey, ruleKey, eq_comm] at used ⊢ <;> grind

/-- The sweep returns the required rows at every width, with exact ticks, load, and automatic bindings. -/
theorem whole_eval (weights : Weights) (columns : Input) :
    ∃ output trace, Ink.eval (columns.length + 9) whole (mount columns) = some ((output, true), trace) ∧
      paper.readout output = expected columns ∧
      (trace.map Moment.ticks).sum = 16 * columns.length + 2 ∧
      SkillModel.measure machine weights (gain emptyState whole) trace =
        ⟨(16 * columns.length + 2) * weights.tick,
          if columns = [] then weights.slot else 4 * weights.slot, 2 * columns.length⟩ ∧
      ∀ moment ∈ trace, ∀ key, (moment.direct = some key ∨ key ∈ moment.attention.flatten) →
        cold machine (gain emptyState whole) key = 0 := by
  have ran := sweep_runs columns columns.length 0 (Nat.zero_add _)
  refine ⟨_, _, mount_eq columns ▸ ran, final_readout columns, trace_ticks _, ?_, ?_⟩
  · simpa only [afterAlone, List.length_eq_zero_iff] using trace_measure weights columns.length
  · intro moment member key used
    rcases trace_keys (eval_included ran moment member) used with rfl | rfl
    · exact cold_whole
    · exact cold_local_after_whole

private theorem play_sweep {columns : Input} {output : Board limits} {trace : Trace (Code limits)}
    (ran : eval (columns.length + 9) whole (mount columns) = some ((output, true), trace)) :
    play machine sweepMethod (mount columns) = some (output, trace, [whole]) := by
  have fired := (fire_iff machine (Ink.lawful limits) whole (mount columns) (output, true) trace).mpr ⟨_, ran⟩
  simp [sweepMethod, play, attempt, fired]

/-- The whole sweep solves parity on every finite input strip. -/
theorem whole_solves : Solves machine problem paper sweepMethod := by
  intro columns
  have ran := sweep_runs columns columns.length 0 (Nat.zero_add _)
  rw [← mount_eq] at ran
  exact ⟨_, _, _, play_sweep ran, final_readout columns⟩

/-- Each observed row gains exactly one fresh glyph per column and none beyond the strip. -/
theorem fresh_per_row (columns : Input) :
    ∃ output trace, eval (columns.length + 9) whole (mount columns) = some ((output, true), trace) ∧
      ∀ row : Int, row = 2 ∨ row = 4 → ∀ index : Nat,
        ((mount columns).ink (index, row) = none ∧ (output.ink (index, row)).isSome) ↔
          index < columns.length := by
  have ran := sweep_runs columns columns.length 0 (Nat.zero_add _)
  rw [← mount_eq] at ran
  refine ⟨_, _, ran, ?_⟩
  intro row observed index
  by_cases within : index < columns.length
  · rcases observed with rfl | rfl <;> simp [mount, boardAt, within]
  · simp [boardAt, within]

/-- The local inference cannot run on the empty strip, where its operands are blank. -/
theorem localRule_not_solves : ¬ Solves machine problem paper [[localRule]] := by
  intro solves
  obtain ⟨output, trace, visits, played, _⟩ := solves []
  have stuck : fire machine localRule (mount []) = none := by
    cases fired : fire machine localRule (mount []) with
    | none => rfl
    | some result =>
      obtain ⟨answer, events⟩ := result
      obtain ⟨fuel, ran⟩ := (fire_iff machine (Ink.lawful limits) _ _ _ _).mp fired
      have blankFill : fill rule (mount []) = none := rfl
      cases fuel <;> simp [eval, localRule, blankFill] at ran
  change play machine [[localRule]] (mount []) = _ at played
  simp [play, attempt, stuck] at played

/-- On every nonempty strip the local inference leaves the second output row blank. -/
theorem localRule_fails_nonempty (column : Bit × Bit × Bit) (rest : Input) :
    ¬ ∃ output trace, machine.run localRule (mount (column :: rest)) (output, true) trace ∧
      problem.accepts (column :: rest) (paper.readout output) := by
  rcases column with ⟨first, second, third⟩
  let columns : Input := (first, second, third) :: rest
  let written := deposit (mount columns) (0, 2) (parity first second)
  have filled : fill rule (mount columns) = some written := by
    apply fill_rule
    all_goals rfl
  have ran : machine.run localRule (mount columns) (written, true) [lookup rule] := by
    refine ⟨2, ?_⟩
    simp only [localRule, eval, bind, Option.bind, pure, filled]
  rintro ⟨output, trace, otherRun, accepted⟩
  obtain ⟨equal, _⟩ := (Ink.lawful limits).unique localRule (mount columns) (output, true) trace (written, true) _ otherRun ran
  cases equal
  have rowFour := congrArg (fun readout : Output => (readout 0).2) accepted
  change none = some (parity (parity first second) third) at rowFour
  contradiction

/-- A fixed readout cannot supply both the empty result and the singleton result. -/
theorem constant_not_solves (output : Output) :
    ¬ (problem.accepts [] output ∧ problem.accepts [(0, 0, 0)] output) := by
  rintro ⟨empty, singleton⟩
  have different := congrFun (empty.symm.trans singleton) 0
  change (none, none) = (some (parity 0 0), some (parity (parity 0 0) 0)) at different
  contradiction

private theorem no_initial_mastery (dag : MasteryDAG (Code limits)) : Ideal dag emptyState :=
  ⟨fun _ known => known.elim, fun _ _ _ known => known.elim⟩

private theorem alone_ideal : Ideal alone.toMasteryDAG afterAlone := by
  simp [Ideal, alone, afterAlone, gain, emptyState]

private theorem staged_ideal : Ideal staged.toMasteryDAG afterStaged := by
  constructor
  · simp [afterStaged, afterLocal, gain, emptyState, staged, bag]
  · rintro _ _ ⟨rfl, rfl⟩ _
    exact Or.inl (Or.inr rfl)

private theorem alone_count : rivalCount alone () afterAlone = 1 := by
  simp [rivalCount, rivals, alone, afterAlone, gain]

private theorem bag_count : rivalCount bag () afterAlone = 1 := by
  simp [rivalCount, rivals, bag, afterAlone, gain, local_ne_whole]

/-- The unindexed lesson adds no competition, and both terminal states price every replay equally. -/
theorem terminal_assessment_identical (weights : Weights) :
    rivalCount alone () afterAlone = 1 ∧ rivalCount staged () afterStaged = 1 ∧
    ∀ trace visits, assessCost machine weights alone () afterAlone trace visits =
      assessCost machine weights staged () afterStaged trace visits := by
  have automatic : easy machine afterStaged = easy machine afterAlone := by
    funext key
    apply propext
    rw [easy_whole]
    simp [easy, afterStaged, afterLocal, gain, emptyState, machine, Ink.machine, whole, body, localRule,
      outline, test, inside, suspend, resumeAt, lookup, walk, eq_comm]
    grind
  have grows : ∀ program, afterAlone program → afterStaged program :=
    fun _ known => Or.inr (known.resolve_left id)
  have hidden : ∀ program, afterStaged program → ¬ afterAlone program → ¬ bag.indexed () program :=
    fun _ _ missing indexed => missing (Or.inr indexed)
  have neutral := SkillModel.helpers_neutral (computation := machine) weights grows hidden
  refine ⟨alone_count, (neutral [] []).1.symm.trans bag_count, ?_⟩
  intro trace visits
  have sameLoad : (SkillModel.measure machine weights afterAlone trace).live =
      (SkillModel.measure machine weights afterStaged trace).live := by
    simp only [SkillModel.measure, momentLive, cold, automatic]
  exact Eq.trans (by simp only [assessCost, alone_count, bag_count])
    ((neutral trace visits).2.2.mpr sameLoad)

/-- The edgeless bag has the same terminal ideal and interpreter as the prerequisite curriculum. -/
theorem bag_terminal_identical (weights : Weights) :
    Ideal bag.toMasteryDAG afterStaged ∧
    (bagCandidate weights).interp.use afterStaged = (stagedCandidate weights).interp.use afterStaged ∧
    (bagCandidate weights).interp.run afterStaged = (stagedCandidate weights).interp.run afterStaged := by
  have bagIdeal : Ideal bag.toMasteryDAG afterStaged := ⟨staged_ideal.1, fun _ _ before _ => before.elim⟩
  refine ⟨bagIdeal, ?_, rfl⟩
  funext tag method
  apply propext
  simp only [bagCandidate, stagedCandidate, toPortCandidate, toInterpreter, Licensed, bagIdeal, staged_ideal]
  rfl

/-- The enabling cap for the prerequisite curriculum. -/
def stagedPeak (weights : Weights) : Nat :=
  max (3 * weights.slot + 4 * weights.focus) (4 * weights.slot + weights.focus)
private def alonePeak (weights : Weights) := 4 * weights.slot + 5 * weights.focus

private theorem prior_whole : (fun program => staged.before program whole) = afterLocal := by
  funext program
  simp [staged, afterLocal, gain, emptyState]

private theorem prior_local : (fun program => staged.before program localRule) = emptyState := by
  funext program
  simp [staged, local_ne_whole, emptyState]

private theorem without_local :
    (fun program => staged.before program whole ∧ program ≠ localRule) = emptyState := by
  funext program
  simp [staged, emptyState]

private theorem enabling_at (weights : Weights) :
    Cover staged.toMasteryDAG localRule whole ∧ Fits machine weights afterLocal whole (stagedPeak weights) ∧
    ¬ Fits machine weights emptyState whole (stagedPeak weights) ∧
    Fits machine weights emptyState localRule (stagedPeak weights) := by
  have positive := weights.positive.2.2.2.1
  have slotPositive := weights.positive.2.2.1
  refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨middle, ⟨_, equalWhole⟩, ⟨equalLocal, _⟩⟩
    exact whole_ne_local (equalWhole.symm.trans equalLocal)
  · simp [Fits, afterLocal, study_whole_after_localRule, stagedPeak] <;> omega
  · simp [Fits, study_whole_empty, stagedPeak] <;> omega
  · simp [Fits, study_localRule_empty, stagedPeak] <;> omega

/-- The local lesson enables the whole sweep at the staged peak for every positive price vector. -/
theorem staged_enables_peak (weights : Weights) : EnablesPeak machine weights staged.toMasteryDAG localRule whole := by
  obtain ⟨cover, fits, fails, localFits⟩ := enabling_at weights
  refine ⟨cover, stagedPeak weights, ?_, ?_, ?_⟩
  · rwa [prior_whole]
  · rwa [without_local]
  · rintro _ ⟨rfl, _⟩
    rwa [prior_local]

private theorem after_local_ideal : Ideal staged.toMasteryDAG afterLocal := by
  simp [Ideal, staged, bag, afterLocal, gain, emptyState, whole_ne_local]

private theorem staged_cone_fits (weights : Weights) (program : Code limits)
    (member : program ∈ staged.vertices) :
    Fits machine weights (fun prior => staged.before prior program) program (stagedPeak weights) := by
  obtain ⟨_, wholeFits, _, localFits⟩ := enabling_at weights
  rcases (show program = localRule ∨ program = whole from by simpa [staged, bag] using member) with rfl | rfl
  · rwa [prior_local]
  · rwa [prior_whole]

/-- At the exhibited enabling cap, the prerequisite and terminal ideals are both reachable. -/
theorem staged_cap_reachable (weights : Weights) :
    let step := fun mastered program =>
      Front staged.toMasteryDAG mastered program ∧ Fits machine weights mastered program (stagedPeak weights)
    Attain step afterLocal ∧ Attain step afterStaged :=
  ⟨attain_fits_of_cone_fits machine weights staged.toMasteryDAG after_local_ideal
      (fun item known => staged_cone_fits weights item (after_local_ideal.1 item known)),
    attain_fits_of_cone_fits machine weights staged.toMasteryDAG staged_ideal
      (fun item known => staged_cone_fits weights item (staged_ideal.1 item known))⟩

/-- A limit on the charges and input histories of a parity test. -/
abbrev TestLimit {Continuation : Type} (demand : Demand Unit Continuation) :=
  Limit SkillCost (fun _ => Input) demand

/-- The committed comparison predicate specialized to the parity port. -/
abbrev Passes {Continuation : Type} (candidate : Candidate) (cohort : Unit → Prop)
    (demand : Demand Unit Continuation) (limit : TestLimit demand) (cap : Option Nat) :=
  Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (compile candidate) cohort demand limit cap

private noncomputable abbrev courseStudy (candidate : Candidate) :=
  Comparison.Study SkillCost.orderedCost (compile candidate)

private noncomputable def aloneCharge (weights : Weights) :=
  SkillCost.studyCharge (study machine weights emptyState whole)

private noncomputable def localCharge (weights : Weights) :=
  SkillCost.studyCharge (study machine weights emptyState localRule)

private noncomputable def warmCharge (weights : Weights) :=
  SkillCost.studyCharge (study machine weights afterLocal whole)

private noncomputable def stagedCharge (weights : Weights) :=
  SkillCost.add (localCharge weights) (warmCharge weights)

private theorem alone_charge (weights : Weights) :
    aloneCharge weights = ⟨16 * weights.tick + 9 * weights.bind, alonePeak weights, 0, 0, 0⟩ := by
  simp [aloneCharge, SkillCost.studyCharge, study_whole_empty, alonePeak]

private theorem staged_charge (weights : Weights) :
    stagedCharge weights = ⟨20 * weights.tick + 5 * weights.bind, stagedPeak weights, 0, 0, 0⟩ := by
  simp [stagedCharge, localCharge, warmCharge, afterLocal, study_localRule_empty,
    study_whole_after_localRule, SkillCost.studyCharge, SkillCost.add, stagedPeak] <;> omega

private theorem no_call_without_whole {dag : Curriculum (Code limits) Unit} {weights : Weights}
    {mastered : State} {method : Method (Code limits)} {input : Input} {charge : SkillCost}
    (onlySweep : ∀ program, dag.indexed () program → program = whole)
    (missing : ¬ mastered whole)
    (called : (compile (toPortCandidate machine weights dag id final ports init)).call mastered () method input = some charge) :
    False := by
  obtain ⟨⟨_, _, nonempty, available⟩, _⟩ :=
    (exact_toPortCandidate_call machine weights dag id final ports init).mp called
  obtain ⟨queue, queued⟩ := List.exists_mem_of_ne_nil method nonempty
  obtain ⟨populated, usable⟩ := available queue queued
  obtain ⟨program, member⟩ := List.exists_mem_of_ne_nil queue populated
  obtain ⟨known, indexed⟩ := usable program member
  exact missing (onlySweep program indexed ▸ known)

/-- Each parity column requires two fresh writes, one in each observed row. -/
theorem terminal_assessment_charge (weights : Weights) (columns : Input) :
    let charge : SkillCost := ⟨0, 0, (16 * columns.length + 2) * weights.tick,
      if columns = [] then weights.slot else 4 * weights.slot, 2 * columns.length⟩
    (compile (aloneCandidate weights)).call afterAlone () sweepMethod columns = some charge ∧
    (compile (stagedCandidate weights)).call afterStaged () sweepMethod columns = some charge := by
  obtain ⟨output, trace, ran, accepted, ticks, measured, _⟩ := whole_eval weights columns
  have assessed : assessCost machine weights alone () afterAlone trace [whole] =
      ⟨0, 0, (16 * columns.length + 2) * weights.tick,
        if columns = [] then weights.slot else 4 * weights.slot, 2 * columns.length⟩ := by
    change SkillModel.measure machine weights afterAlone trace = _ at measured
    have marks : (trace.map Moment.marks).sum = 2 * columns.length := congrArg Effort.marks measured
    simp [assessCost, alone_count, measured, ticks, marks, Nat.mul_comm]
  refine ⟨(exact_toPortCandidate_call machine weights alone id final ports init).mpr
      ⟨⟨alone_ideal, by simp [final], ?_⟩, output, trace, _, play_sweep ran, accepted, assessed.symm⟩,
    (exact_toPortCandidate_call machine weights staged id final ports init).mpr
      ⟨⟨staged_ideal, by simp [final], ?_⟩, output, trace, _, play_sweep ran, accepted,
        assessed.symm.trans ((terminal_assessment_identical weights).2.2 _ _)⟩⟩
  · simp [Available, sweepMethod, alone, afterAlone, gain]
  · simp [Available, sweepMethod, staged, bag, afterStaged, gain]

private theorem already_whole_calls (weights : Weights) (columns : Input) :
    ∃ charge, (compile (aloneCandidate weights)).call afterAlone () sweepMethod columns = some charge ∧
      (compile (stagedCandidate weights)).call afterStaged () sweepMethod columns = some charge ∧
      charge.investment = 0 ∧ charge.peak = 0 := by
  exact ⟨_, (terminal_assessment_charge weights columns).1, (terminal_assessment_charge weights columns).2, rfl, rfl⟩

private theorem learn_eq (weights : Weights) (dag : Curriculum (Code limits) Unit) {mastered : State}
    {program : Code limits} (ideal : Ideal dag.toMasteryDAG mastered) (frontier : Front dag.toMasteryDAG mastered program) :
    (compile (toPortCandidate machine weights dag id final ports init)).learn mastered program =
      some (gain mastered program, SkillCost.studyCharge (study machine weights mastered program)) :=
  (exact_toPortCandidate_learn machine weights dag id final ports init).mpr
    ⟨_, ⟨ideal, frontier, rfl, rfl⟩, rfl⟩

private theorem alone_front : Front alone.toMasteryDAG emptyState whole := by
  simp [Front, alone, emptyState]

private theorem staged_front_local : Front staged.toMasteryDAG emptyState localRule := by
  simp [Front, staged, bag, emptyState, local_ne_whole]

private theorem staged_front_whole : Front staged.toMasteryDAG afterLocal whole := by
  simp [Front, staged, bag, afterLocal, gain, emptyState, whole_ne_local]

private theorem study_alone_block (weights : Weights) (charge : SkillCost) :
    courseStudy (aloneCandidate weights) [whole] emptyState charge =
      some (afterAlone, SkillCost.add charge (aloneCharge weights)) := by
  unfold courseStudy
  rw [study_cons]
  have learned := learn_eq weights alone (no_initial_mastery alone.toMasteryDAG) alone_front
  change (compile (aloneCandidate weights)).learn emptyState whole = _ at learned
  rw [learned]
  rfl

private theorem study_staged_block (weights : Weights) (charge : SkillCost) :
    courseStudy (stagedCandidate weights) [localRule, whole] emptyState charge =
      some (afterStaged, SkillCost.add charge (stagedCharge weights)) := by
  have localStep := learn_eq weights staged (no_initial_mastery staged.toMasteryDAG) staged_front_local
  have wholeStep := learn_eq weights staged after_local_ideal staged_front_whole
  change (compile (stagedCandidate weights)).learn emptyState localRule = _ at localStep
  change (compile (stagedCandidate weights)).learn afterLocal whole = _ at wholeStep
  unfold courseStudy
  rw [study_cons, localStep]
  change courseStudy (stagedCandidate weights) [whole] afterLocal (SkillCost.add charge (localCharge weights)) = _
  unfold courseStudy
  rw [study_cons, wholeStep]
  exact congrArg some (Prod.ext rfl (SkillCost.orderedCost.add_assoc _ _ _))

private theorem staged_ready {Continuation : Type} (weights : Weights) (cap : Nat)
    (enough : stagedPeak weights ≤ cap) (entry : Unit) (demand : Demand Unit Continuation)
    (plan : Prescription (Code limits) (fun _ => Method (Code limits)) demand) :
    Ready SkillCost.orderedCost SkillCost.peakBound (compile (stagedCandidate weights)) entry cap demand plan := by
  apply (ready_iff_front_fits machine weights staged id final ports init entry
    (no_initial_mastery staged.toMasteryDAG) cap demand plan).mpr
  intro program mastered _ _ frontier
  exact Nat.le_trans (front_fits_of_prior_fits machine weights staged.toMasteryDAG frontier
    (staged_cone_fits weights program frontier.1)) enough

private def leafPlan {Continuation : Type} (lessons : List (Code limits)) :
    Prescription (Code limits) (fun _ => Method (Code limits)) (Demand.terminal (Continuation := Continuation) ()) :=
  (lessons, fun _ _ => sweepMethod, fun _ _ _ impossible => impossible.elim)

private theorem terminal_pass {Continuation : Type} {candidate : Candidate}
    {mastered : State} {lessons : List (Code limits)} {investment : SkillCost} {cohort : Unit → Prop}
    {limit : TestLimit (Demand.terminal (Continuation := Continuation) ())} {peakLimit : Option Nat}
    (initial : candidate.init = init)
    (studied : courseStudy candidate lessons emptyState SkillCost.zero = some (mastered, investment))
    (calls : ∀ columns, ∃ charge, (compile candidate).call mastered () sweepMethod columns = some charge ∧
      charge.investment = 0 ∧ charge.peak = 0)
    (accept : ∀ columns charge, charge.investment = investment.investment → charge.peak = investment.peak →
      limit .root [⟨(), columns⟩] charge)
    (peakFits : ∀ bound, peakLimit = some bound → investment.peak ≤ bound)
    (ready : ∀ entry bound, peakLimit = some bound →
      Ready SkillCost.orderedCost SkillCost.peakBound (compile candidate) entry bound
        (Demand.terminal (Continuation := Continuation) ()) (leafPlan lessons)) :
    Passes candidate cohort (Demand.terminal ()) limit peakLimit := by
  intro observation occupied
  refine ⟨leafPlan lessons, ?_⟩
  intro entry observed
  refine ⟨⟨mastered, investment, ?_, ?_⟩, ready entry.val⟩
  · change courseStudy candidate lessons (candidate.init entry.val) SkillCost.zero = _
    rwa [initial]
  · rintro ⟨⟩ offered columns
    obtain ⟨charge, called, noInvestment, noPeak⟩ := calls columns
    refine ⟨charge, called, ⟨?_, ?_⟩, fun _ impossible => impossible.elim⟩
    · exact accept columns _ (by simp [SkillCost.orderedCost, SkillCost.add, noInvestment])
        (by simp [SkillCost.orderedCost, SkillCost.add, noPeak])
    · intro cap equal
      change max investment.peak charge.peak ≤ cap
      simpa [noPeak] using peakFits cap equal

/-- The staged curriculum passes the terminal parity test at its enabling cap. -/
theorem staged_passes_at_staged_peak {Continuation : Type} (weights : Weights) :
    Passes (stagedCandidate weights) (fun _ => True) (Demand.terminal (Continuation := Continuation) ())
      (fun _ _ _ => True) (some (stagedPeak weights)) := by
  refine terminal_pass (candidate := stagedCandidate weights) (investment := stagedCharge weights) rfl
    (by simpa only [show SkillCost.add SkillCost.zero (stagedCharge weights) = stagedCharge weights from
      SkillCost.orderedCost.zero_add _] using study_staged_block weights SkillCost.zero)
    (fun columns => ?_) (fun _ _ _ _ => trivial) (fun _ equal => ?_) (fun entry _ equal => ?_)
  · obtain ⟨charge, _, called, invest, peak⟩ := already_whole_calls weights columns
    exact ⟨charge, called, invest, peak⟩
  · cases equal
    simp [staged_charge]
  · cases equal
    exact staged_ready weights _ (Nat.le_refl _) entry _ _

private theorem learned_fields {weights : Weights} {dag : Curriculum (Code limits) Unit}
    {mastered successor : State} {program : Code limits} {charge : SkillCost}
    (learned : (compile (toPortCandidate machine weights dag id final ports init)).learn mastered program = some (successor, charge)) :
    Front dag.toMasteryDAG mastered program ∧ successor = gain mastered program ∧
      charge = SkillCost.studyCharge (study machine weights mastered program) := by
  obtain ⟨_, ⟨_, frontier, state, rfl⟩, cost⟩ :=
    (exact_toPortCandidate_learn machine weights dag id final ports init).mp learned
  exact ⟨frontier, state, cost⟩

private theorem study_member {weights : Weights} {dag : Curriculum (Code limits) Unit}
    {lessons : List (Code limits)} {mastered result : State} {charge total : SkillCost}
    (studied : courseStudy (toPortCandidate machine weights dag id final ports init) lessons mastered charge = some (result, total))
    {program : Code limits} (known : result program) :
    mastered program ∨ (program ∈ lessons ∧ program ∈ dag.vertices) := by
  induction lessons generalizing mastered charge with
  | nil =>
    cases Option.some.inj studied
    exact Or.inl known
  | cons lesson lessons inductionStep =>
    unfold courseStudy at studied
    rw [study_cons] at studied
    cases learned : (compile (toPortCandidate machine weights dag id final ports init)).learn mastered lesson with
    | none => simp [learned] at studied
    | some step =>
      obtain ⟨successor, stepCharge⟩ := step
      rw [learned] at studied
      obtain ⟨frontier, rfl, _⟩ := learned_fields learned
      obtain (prior | equal) | ⟨inTail, vertex⟩ := inductionStep studied
      · exact Or.inl prior
      · subst lesson
        exact Or.inr ⟨List.mem_cons_self, frontier.1⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ inTail, vertex⟩

private theorem used_whole {weights : Weights} {dag : Curriculum (Code limits) Unit}
    (onlySweep : ∀ program, dag.indexed () program → program = whole)
    {lessons : List (Code limits)} {mastered : State} {charge stepCharge : SkillCost} {method : Method (Code limits)}
    (studied : courseStudy (toPortCandidate machine weights dag id final ports init) lessons emptyState SkillCost.zero =
      some (mastered, charge))
    (called : (compile (toPortCandidate machine weights dag id final ports init)).call mastered () method [] = some stepCharge) :
    whole ∈ lessons := by
  apply Classical.byContradiction
  intro missing
  apply no_call_without_whole onlySweep _ called
  intro known
  exact (study_member studied known).elim (fun impossible => impossible.elim) (fun found => missing found.1)

private theorem root_witness {Continuation : Type} {candidate : Candidate} {cohort : Unit → Prop}
    {demand : Demand Unit Continuation} {limit : TestLimit demand} {peakLimit : Option Nat}
    (initial : candidate.init = init) (inhabited : ∃ entry, cohort entry)
    (passing : Passes candidate cohort demand limit peakLimit) :
    ∃ plan lessons mastered studiedCharge method callCharge,
      (∀ program ∈ lessons, Uses program demand plan) ∧
      courseStudy candidate lessons emptyState SkillCost.zero = some (mastered, studiedCharge) ∧
      (compile candidate).call mastered () method [] = some callCharge ∧
      limit .root [⟨(), []⟩] (SkillCost.add studiedCharge callCharge) ∧
      (∀ bound, peakLimit = some bound → (SkillCost.add studiedCharge callCharge).peak ≤ bound) ∧
      ∀ bound, peakLimit = some bound →
        Ready SkillCost.orderedCost SkillCost.peakBound (compile candidate) () bound demand plan := by
  obtain ⟨⟨⟩, entrant⟩ := inhabited
  obtain ⟨plan, plays⟩ := passing () ⟨(), entrant, rfl⟩
  obtain ⟨root, ready⟩ := plays ⟨(), entrant⟩ rfl
  rw [show (compile candidate).init = init from initial] at root
  cases demand with
  | node tags live next child =>
    obtain ⟨⟨⟩, offered⟩ := live
    obtain ⟨lessons, methods, continuations⟩ := plan
    obtain ⟨mastered, studiedCharge, studied, calls⟩ := root
    obtain ⟨callCharge, called, ⟨accepted, fits⟩, _⟩ := calls () offered []
    exact ⟨_, _, mastered, studiedCharge, methods () offered, callCharge,
      fun _ member => Or.inl member, studied, called, accepted, fits, ready⟩

private theorem fails_at_staged_peak {Continuation : Type} (weights : Weights)
    (dag : Curriculum (Code limits) Unit)
    (onlySweep : ∀ program, dag.indexed () program → program = whole)
    (frontier : Front dag.toMasteryDAG emptyState whole)
    (cohort : Unit → Prop) (inhabited : ∃ entry, cohort entry) (demand : Demand Unit Continuation)
    (limit : TestLimit demand) :
    ¬ Passes (toPortCandidate machine weights dag id final ports init) cohort demand limit (some (stagedPeak weights)) := by
  intro passing
  obtain ⟨plan, lessons, _, _, _, _, uses, studied, called, _, _, ready⟩ :=
    root_witness rfl inhabited passing
  have used := used_whole onlySweep studied called
  have readyFits := (ready_iff_front_fits machine weights dag id final ports init ()
    (no_initial_mastery dag.toMasteryDAG)
    (stagedPeak weights) demand plan).mp (ready _ rfl)
  exact (enabling_at weights).2.2.1 (readyFits whole emptyState (uses whole used) .start frontier)

/-- A populated test at the staged peak cannot be passed by the single-lesson curriculum. -/
theorem alone_fails_at_staged_peak {Continuation : Type} (weights : Weights)
    (cohort : Unit → Prop) (inhabited : ∃ entry, cohort entry) (demand : Demand Unit Continuation)
    (limit : TestLimit demand) :
    ¬ Passes (aloneCandidate weights) cohort demand limit (some (stagedPeak weights)) := by
  exact fails_at_staged_peak weights alone (fun _ indexed => indexed)
    alone_front cohort inhabited demand limit

/-- A populated test at the staged peak rejects the bag because its cold sweep is offered at entry. -/
theorem bag_fails_at_staged_peak {Continuation : Type} (weights : Weights)
    (cohort : Unit → Prop) (inhabited : ∃ entry, cohort entry) (demand : Demand Unit Continuation)
    (limit : TestLimit demand) :
    ¬ Passes (bagCandidate weights) cohort demand limit (some (stagedPeak weights)) := by
  exact fails_at_staged_peak weights bag (fun _ indexed => indexed) (by simp [Front, bag, emptyState])
    cohort inhabited demand limit

/-- The admitted parity tests, with any optional peak cap. -/
def admitted {Continuation : Type} (cohort : Unit → Prop) (demand : Demand Unit Continuation)
    (limit : TestLimit demand) (_ : Option Nat) : Prop :=
  Admitted SkillCost.orderedCost cohort demand limit

/-- The admitted parity tests at the enabling cap. -/
def admittedAt {Continuation : Type} (weights : Weights) (cohort : Unit → Prop)
    (demand : Demand Unit Continuation) (limit : TestLimit demand) (cap : Option Nat) : Prop :=
  admitted cohort demand limit cap ∧ cap = some (stagedPeak weights)

private theorem strict_from_peak {Continuation : Type} (weights : Weights) (baseline : Candidate)
    (tests : (cohort : Unit → Prop) → (demand : Demand Unit Continuation) → TestLimit demand → Option Nat → Prop)
    (domination : PortDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) baseline tests)
    (admittedLeaf : tests (fun _ => True) (Demand.terminal ()) (fun _ _ _ => True) (some (stagedPeak weights)))
    (fails : ¬ Passes baseline (fun _ => True) (Demand.terminal (Continuation := Continuation) ())
      (fun _ _ _ => True) (some (stagedPeak weights))) :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) baseline tests := by
  refine ⟨domination, ⟨fun _ => True, Demand.terminal (), fun _ _ _ => True, some (stagedPeak weights)⟩, ?_, ?_⟩
  · exact ⟨admittedLeaf, staged_passes_at_staged_peak weights⟩
  · exact fun passed => fails passed.2

private theorem unrestricted_leaf {Continuation : Type} (weights : Weights) :
    admitted (fun _ => True) (Demand.terminal (Continuation := Continuation) ())
      (fun _ _ _ => True) (some (stagedPeak weights)) :=
  ⟨⟨(), trivial⟩, fun _ _ _ _ _ _ => trivial⟩

/-- At the enabling cap, staged strictly dominates the whole-only curriculum. -/
theorem staged_strictly_dominates_alone_at_peak (weights : Weights) {Continuation : Type} :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) (aloneCandidate weights) (admittedAt (Continuation := Continuation) weights) := by
  apply strict_from_peak weights _ _ _ ⟨unrestricted_leaf weights, rfl⟩
    (alone_fails_at_staged_peak weights _ ⟨(), trivial⟩ _ _)
  rintro ⟨cohort, demand, limit, cap⟩ ⟨⟨admittedTest, rfl⟩, passed⟩
  exact (alone_fails_at_staged_peak weights cohort admittedTest.1 demand limit passed).elim

/-- At the enabling cap, staged strictly dominates the edgeless bag. -/
theorem staged_strictly_dominates_bag_at_peak (weights : Weights) {Continuation : Type} :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) (bagCandidate weights) (admittedAt (Continuation := Continuation) weights) := by
  apply strict_from_peak weights _ _ _ ⟨unrestricted_leaf weights, rfl⟩
    (bag_fails_at_staged_peak weights _ ⟨(), trivial⟩ _ _)
  rintro ⟨cohort, demand, limit, cap⟩ ⟨⟨admittedTest, rfl⟩, passed⟩
  exact (bag_fails_at_staged_peak weights cohort admittedTest.1 demand limit passed).elim

private theorem alone_bound {Continuation : Type} {weights : Weights} {cohort : Unit → Prop}
    {demand : Demand Unit Continuation} {limit : TestLimit demand} {cap : Nat}
    (inhabited : ∃ entry, cohort entry) (passing : Passes (aloneCandidate weights) cohort demand limit (some cap)) :
    alonePeak weights ≤ cap := by
  obtain ⟨plan, _, _, _, _, _, uses, studied, called, _, _, ready⟩ := root_witness rfl inhabited passing
  have used := used_whole (dag := alone) (fun _ indexed => indexed) studied called
  have fit := (ready_iff_front_fits machine weights alone id final ports init ()
    (no_initial_mastery alone.toMasteryDAG) cap demand plan).mp
    (ready cap rfl) whole emptyState (uses whole used) .start alone_front
  simpa [Fits, alonePeak, study_whole_empty] using fit

private def related (source target : State) : Prop :=
  (source = emptyState ∧ target = emptyState) ∨ (source = afterAlone ∧ target = afterStaged)

private theorem staged_le_alone (weights : Weights) (price : weights.tick ≤ weights.bind) :
    SkillCost.le (stagedCharge weights) (aloneCharge weights) := by
  rw [staged_charge, alone_charge]
  simp [SkillCost.le, stagedPeak, alonePeak]
  omega

private theorem transport_at_price {Continuation : Type} (weights : Weights)
    (price : weights.tick ≤ weights.bind)
    {cohort : Unit → Prop} {demand : Demand Unit Continuation} {limit : TestLimit demand}
    {cap : Option Nat} (test : Admitted SkillCost.orderedCost cohort demand limit)
    (passing : Passes (aloneCandidate weights) cohort demand limit cap) :
    Passes (stagedCandidate weights) cohort demand limit cap := by
  apply pass_transport_blocks SkillCost.orderedCost SkillCost.peakBound
    (view := id) (sourceOps := compile (aloneCandidate weights))
    (targetOps := compile (stagedCandidate weights))
    (lessonBlock := fun _ => [localRule, whole]) (relatedStates := related)
    (chargeRel := SkillCost.le) (within := fun _ => True)
    (fun _ => ⟨[]⟩) (fun _ method => method)
  · intros; trivial
  · intros; trivial
  · intro position log charge smaller le accepted
    exact ⟨test.2 position log le accepted.1,
      fun bound equal => SkillCost.peakBound.fits_le le (accepted.2 bound equal)⟩
  · exact SkillCost.orderedCost.add_le_add
  · intro source target lesson successor stepCharge charge targetCharge connection learned _ smaller
    obtain ⟨frontier, state, paid⟩ := learned_fields (dag := alone) learned
    have equal : lesson = whole := List.mem_singleton.mp frontier.1
    subst lesson
    rcases connection with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst successor
      subst stepCharge
      exact ⟨afterStaged, SkillCost.add targetCharge (stagedCharge weights),
        study_staged_block weights targetCharge, Or.inr ⟨rfl, rfl⟩,
        SkillCost.orderedCost.add_le_add smaller (staged_le_alone weights price)⟩
    · exact (frontier.2.1 (Or.inr rfl)).elim
  · intro source target tag method input stepCharge connection called _
    cases tag
    rcases connection with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (no_call_without_whole (dag := alone) (fun _ indexed => indexed) id called).elim
    · obtain ⟨⟨_, _, nonempty, available⟩, output, trace, visits, ran, accepted, charged⟩ :=
        (exact_toPortCandidate_call machine weights alone id final ports init).mp called
      refine ⟨stepCharge, (exact_toPortCandidate_call machine weights staged id final ports init).mpr
        ⟨⟨staged_ideal, by simp [final], nonempty, ?_⟩, output, trace, visits, ran, accepted,
          charged.trans ((terminal_assessment_identical weights).2.2 trace visits)⟩,
        SkillCost.orderedCost.le_refl _⟩
      intro queue queued
      obtain ⟨populated, usable⟩ := available queue queued
      refine ⟨populated, ?_⟩
      intro program member
      have indexed : program = whole := (usable program member).2
      exact ⟨Or.inr indexed, indexed⟩
  · exact fun _ _ => Or.inl ⟨rfl, rfl⟩
  · exact SkillCost.orderedCost.le_refl _
  · intro observation occupied plan plays entry entrant observed bound equal
    have baselinePass : Passes (aloneCandidate weights) cohort demand limit (some bound) := equal ▸ passing
    have minimum := alone_bound test.1 baselinePass
    have enough : stagedPeak weights ≤ bound := by
      unfold alonePeak at minimum
      unfold stagedPeak
      omega
    exact (ready_iff_safeFrom SkillCost.orderedCost SkillCost.peakBound
      (compile (stagedCandidate weights))).mp (staged_ready weights bound enough entry _ _)
  · exact passing

/-- At or above the binding-price threshold, staging strictly dominates across all admitted tests. -/
theorem staged_dominates_alone_of_price (weights : Weights) {Continuation : Type}
    (price : weights.tick ≤ weights.bind) :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) (aloneCandidate weights) (admitted (Continuation := Continuation)) := by
  apply strict_from_peak weights _ _ _ (unrestricted_leaf weights)
    (alone_fails_at_staged_peak weights _ ⟨(), trivial⟩ _ _)
  rintro ⟨cohort, demand, limit, cap⟩ ⟨valid, passing⟩
  exact ⟨valid, transport_at_price weights price valid passing⟩

private theorem study_has_first {weights : Weights} {dag : Curriculum (Code limits) Unit}
    {lesson : Code limits} {lessons : List (Code limits)} {mastered result : State} {charge total : SkillCost}
    (studied : courseStudy (toPortCandidate machine weights dag id final ports init) (lesson :: lessons) mastered charge =
      some (result, total)) :
    ∃ successor stepCharge, Front dag.toMasteryDAG mastered lesson ∧ successor = gain mastered lesson ∧
      courseStudy (toPortCandidate machine weights dag id final ports init) lessons successor (SkillCost.add charge stepCharge) =
        some (result, total) := by
  unfold courseStudy at studied
  rw [study_cons] at studied
  cases learned : (compile (toPortCandidate machine weights dag id final ports init)).learn mastered lesson with
  | none => simp [learned] at studied
  | some step =>
    obtain ⟨successor, stepCharge⟩ := step
    obtain ⟨front, state, _⟩ := learned_fields learned
    rw [learned] at studied
    exact ⟨successor, stepCharge, front, state, studied⟩

private theorem staged_lessons {weights : Weights} {lessons : List (Code limits)}
    {result : State} {total : SkillCost}
    (studied : courseStudy (stagedCandidate weights) lessons emptyState SkillCost.zero = some (result, total))
    (used : whole ∈ lessons) : lessons = [localRule, whole] := by
  cases lessons with
  | nil => simp at used
  | cons first rest =>
    obtain ⟨_, _, frontier, rfl, remaining⟩ := study_has_first (dag := staged) studied
    have firstLocal : first = localRule := by
      rcases (show first = localRule ∨ first = whole from by simpa [staged, bag] using frontier.1) with equal | rfl
      · exact equal
      · exact (frontier.2.2 localRule ⟨rfl, rfl⟩).elim
    subst first
    cases rest with
    | nil => simp [whole_ne_local] at used
    | cons second rest =>
      obtain ⟨_, _, frontier, rfl, remaining⟩ := study_has_first (dag := staged) remaining
      have secondWhole : second = whole := by
        rcases (show second = localRule ∨ second = whole from by simpa [staged, bag] using frontier.1) with rfl | equal
        · exact (frontier.2.1 (Or.inr rfl)).elim
        · exact equal
      subst second
      cases rest with
      | nil => rfl
      | cons third rest =>
        obtain ⟨_, _, frontier, _, _⟩ := study_has_first (dag := staged) remaining
        rcases (show third = localRule ∨ third = whole from by simpa [staged, bag] using frontier.1) with rfl | rfl
        · exact (frontier.2.1 (Or.inl (Or.inr rfl))).elim
        · exact (frontier.2.1 (Or.inr rfl)).elim

private def investmentLimit {Continuation : Type} (bound : Nat) :
    TestLimit (Demand.terminal (Continuation := Continuation) ()) :=
  fun _ _ charge => charge.investment ≤ bound

private theorem alone_investment_pass {Continuation : Type} (weights : Weights) :
    Passes (aloneCandidate weights) (fun _ => True) (Demand.terminal (Continuation := Continuation) ())
      (investmentLimit (aloneCharge weights).investment) none := by
  refine terminal_pass (candidate := aloneCandidate weights) (investment := aloneCharge weights) rfl
    (by simpa only [show SkillCost.add SkillCost.zero (aloneCharge weights) = aloneCharge weights from
      SkillCost.orderedCost.zero_add _] using study_alone_block weights SkillCost.zero)
    (fun columns => ?_) (fun _ _ invest _ => Nat.le_of_eq invest) (by simp) (by simp)
  obtain ⟨charge, called, _, invest, peak⟩ := already_whole_calls weights columns
  exact ⟨charge, called, invest, peak⟩

private theorem staged_investment_fail {Continuation : Type} (weights : Weights)
    (price : weights.bind < weights.tick) :
    ¬ Passes (stagedCandidate weights) (fun _ => True) (Demand.terminal (Continuation := Continuation) ())
      (investmentLimit (aloneCharge weights).investment) none := by
  intro passing
  obtain ⟨_, lessons, _, studiedCharge, _, callCharge, _, studied, called, accepted, _, _⟩ :=
    root_witness rfl ⟨(), trivial⟩ passing
  have used := used_whole (dag := staged) (fun _ indexed => indexed) studied called
  have exactLessons := staged_lessons studied used
  rw [exactLessons, study_staged_block] at studied
  have total := (Prod.mk.inj (Option.some.inj studied)).2
  rw [← total] at accepted
  simp [investmentLimit, SkillCost.add, SkillCost.zero, staged_charge, alone_charge] at accepted
  omega

/-- Below the threshold each curriculum passes an admitted test that the other fails. -/
theorem staged_incomparable_alone_below_price (weights : Weights) {Continuation : Type}
    (price : weights.bind < weights.tick) :
    (¬ PortDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) (aloneCandidate weights) (admitted (Continuation := Continuation))) ∧
    (¬ PortDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (aloneCandidate weights) (stagedCandidate weights) (admitted (Continuation := Continuation))) := by
  constructor
  · intro dominates
    have valid : admitted (fun _ => True) (Demand.terminal (Continuation := Continuation) ())
        (investmentLimit (aloneCharge weights).investment) none :=
      ⟨⟨(), trivial⟩, fun _ _ _ _ smaller accepted => Nat.le_trans smaller.1 accepted⟩
    have transported := dominates ⟨fun _ => True, Demand.terminal (), investmentLimit (aloneCharge weights).investment, none⟩
      ⟨valid, alone_investment_pass weights⟩
    exact staged_investment_fail weights price transported.2
  · intro dominates
    have transported := dominates ⟨fun _ => True, Demand.terminal (), fun _ _ _ => True, some (stagedPeak weights)⟩
      ⟨unrestricted_leaf weights, staged_passes_at_staged_peak weights⟩
    exact alone_fails_at_staged_peak weights _ ⟨(), trivial⟩ _ _ transported.2

/-- Strict dominance over all admitted tests holds exactly at or above the binding-price threshold. -/
theorem priceBoundary (weights : Weights) {Continuation : Type} :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (stagedCandidate weights) (aloneCandidate weights) (admitted (Continuation := Continuation)) ↔
      weights.tick ≤ weights.bind := by
  constructor
  · intro dominates
    exact Nat.le_of_not_gt (fun below =>
      (staged_incomparable_alone_below_price weights (Continuation := Continuation) below).1 dominates.1)
  · exact staged_dominates_alone_of_price weights

/-- A standalone east move, with no binding to reuse. -/
def moveOnly : Code limits := .move east .stop

/-- A move costs one tick and holds no slots. -/
theorem study_moveOnly_empty (weights : Weights) :
    study machine weights emptyState moveOnly = ⟨weights.tick, 0, 0⟩ := by
  change SkillModel.measure machine weights emptyState [walk] = _
  simp [measure_cons, measure_nil, walk]

/-- A separate move lesson adds one tick without changing sweep demand. -/
theorem moveOnly_no_savings (weights : Weights) :
    study machine weights (gain emptyState moveOnly) whole = study machine weights emptyState whole ∧
    (study machine weights emptyState whole).work <
      (study machine weights emptyState moveOnly).work +
        (study machine weights (gain emptyState moveOnly) whole).work := by
  have sameKeys : easy machine (gain emptyState moveOnly) = easy machine emptyState := by
    funext key
    simp [easy, gain, emptyState, moveOnly, machine, Ink.machine, outline, walk]
  have same : study machine weights (gain emptyState moveOnly) whole = study machine weights emptyState whole := by
    unfold study SkillModel.measure momentWork momentLive cold
    rw [sameKeys]
  exact ⟨same, by rw [same, study_moveOnly_empty]; exact Nat.lt_add_of_pos_left weights.positive.1⟩

/-- The four rows of binary AND. -/
def andTable : Table limits :=
  binaryTable [(0, [0, 0]), (0, [0, 1]), (0, [1, 0]), (1, [1, 1])] (by decide) (by decide)

/-- The four rows of binary OR. -/
def orTable : Table limits :=
  binaryTable [(0, [0, 0]), (1, [0, 1]), (1, [1, 0]), (1, [1, 1])] (by decide) (by decide)

/-- The four XOR rows shared with the parity program. -/
def xorTable : Table limits := rule

/-- The four rows of binary equality. -/
def eqTable : Table limits :=
  binaryTable [(0, [0, 1]), (0, [1, 0]), (1, [0, 0]), (1, [1, 1])] (by decide) (by decide)

/-- A standalone lesson consisting of one local table inference. -/
def inferLesson (table : Table limits) : Code limits := .inferAt table .stop

/-- Four different inferences on successive columns of a strip. -/
def fourDistinct : Code limits :=
  .inferAt andTable (.move east
    (.inferAt orTable (.move east (.inferAt xorTable (.move east (.inferAt eqTable .stop))))))

/-- The four tables in the order used by the shattering control. -/
def distinctTables : List (Table limits) := [andTable, orTable, xorTable, eqTable]

private theorem tables_distinct : (distinctTables.map Table.rows).Nodup := by decide

private theorem table_sizes :
    ∀ table ∈ distinctTables, table.inputs.length = 2 ∧ table.rows.length = 4 := by decide

private theorem symmetric_rows {table : Table limits} (member : table ∈ distinctTables)
    (index : Nat) (row : Row limits) (present : row ∈ table.rows) :
    ∃ source ∈ table.rows, turn index source = row := by
  cases index with
  | zero =>
    have symmetric : ∀ item ∈ distinctTables, ∀ entry ∈ item.rows,
        ∃ source ∈ item.rows, turn 0 source = entry := by decide
    exact symmetric table member row present
  | succ index =>
    refine ⟨row, present, ?_⟩
    have length := table.proper.2 row present
    rw [(table_sizes table member).1] at length
    rcases row with ⟨glyph, _ | ⟨first, _ | ⟨second, rest⟩⟩⟩ <;> simp at length
    subst rest
    cases index with
    | zero => rfl
    | succ next => cases next <;> rfl

private theorem no_alignment {first second : Table limits}
    (left : first ∈ distinctTables) (right : second ∈ distinctTables)
    (different : first.rows ≠ second.rows) (moves : List Nat) :
    ¬ (moves.foldl (fun rows index => rows.map (turn index)) first.rows) ⊆ second.rows := by
  have differs : ∀ source ∈ distinctTables, ∀ target ∈ distinctTables, source.rows ≠ target.rows →
      ∃ row ∈ source.rows, row ∉ target.rows := by decide
  obtain ⟨row, member, absent⟩ := differs first left second right different
  have keeps (rows : List (Row limits)) (contains : first.rows ⊆ rows) :
      first.rows ⊆ moves.foldl (fun items index => items.map (turn index)) rows := by
    induction moves generalizing rows with
    | nil => exact contains
    | cons index rest inductionStep =>
      apply inductionStep
      intro entry present
      obtain ⟨source, inside, same⟩ := symmetric_rows left index entry present
      exact List.mem_map.mpr ⟨source, contains inside, same⟩
  exact fun subset => absent (subset (keeps first.rows (fun _ known => known) member))

private theorem study_distinct (weights : Weights) (mastered : State) (units : Nat)
    (bindings : ∀ table ∈ distinctTables, cold machine mastered (inferLesson table) = units) :
    study machine weights mastered fourDistinct =
      ⟨19 * weights.tick + 4 * (weights.bind * units),
        3 * weights.slot + weights.focus * units, 4⟩ := by
  have asLesson (table : Table limits) : Code.inferAt table .stop = inferLesson table := rfl
  have coldAnd := bindings andTable (by simp [distinctTables])
  have coldOr := bindings orTable (by simp [distinctTables])
  have coldXor := bindings xorTable (by simp [distinctTables])
  have coldEq := bindings eqTable (by simp [distinctTables])
  change SkillModel.measure machine weights mastered
    [lookup andTable, walk, lookup orTable, walk, lookup xorTable, walk, lookup eqTable] = _
  simp only [measure_cons, measure_nil, lookup, walk, singleton_dedup, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    asLesson, coldAnd, coldOr, coldXor, coldEq]
  congr 1 <;> simp [andTable, orTable, xorTable, eqTable, rule, binaryTable] <;> omega

private def learnedRules : List (Table limits) → State
  | [] => emptyState
  | table :: rest => gain (learnedRules rest) (inferLesson table)

private theorem learnedRules_member (tables : List (Table limits)) (program : Code limits) :
    learnedRules tables program ↔ ∃ table ∈ tables, program = inferLesson table := by
  induction tables with
  | nil => simp [learnedRules, emptyState]
  | cons table rest ih =>
    simp only [learnedRules, gain, ih, List.mem_cons]
    grind

private theorem easy_learnedRule (tables : List (Table limits)) (table : Table limits) :
    easy machine (learnedRules tables) (inferLesson table) ↔ table ∈ tables := by
  constructor
  · rintro ⟨program, known, moment, occurs, direct⟩
    obtain ⟨other, member, rfl⟩ := (learnedRules_member tables program).mp known
    have equal : moment = lookup other := List.mem_singleton.mp occurs
    subst moment
    change some (Code.inferAt other .stop) = some (Code.inferAt table .stop) at direct
    cases Option.some.inj direct
    exact member
  · intro member
    exact ⟨inferLesson table, (learnedRules_member tables _).mpr ⟨table, member, rfl⟩,
      lookup table, List.mem_cons_self, rfl⟩

private theorem fresh_cost {prior : List (Table limits)} {table : Table limits}
    (known : prior ⊆ distinctTables) (member : table ∈ distinctTables)
    (fresh : table.rows ∉ prior.map Table.rows) :
    cold machine (learnedRules prior) (inferLesson table) = 4 := by
  have count := (table_sizes table member).2
  refine (Ink.no_reuse (easy machine (learnedRules prior)) table ?_ (by omega)).trans count
  intro other _ automatic moves
  have previous := (easy_learnedRule prior other).mp automatic
  exact no_alignment (known previous) member
    (fun same => fresh (List.mem_map.mpr ⟨other, previous, same⟩)) moves

/-- Four cold inferences and three moves cost nineteen ticks and sixteen deliberate bindings. -/
theorem study_fourDistinct_empty (weights : Weights) :
    study machine weights emptyState fourDistinct =
      ⟨19 * weights.tick + 16 * weights.bind, 3 * weights.slot + 4 * weights.focus, 4⟩ := by
  have coldRules : ∀ table ∈ distinctTables, cold machine emptyState (inferLesson table) = 4 :=
    fun _ member => fresh_cost (prior := []) (by simp) member (by simp)
  rw [study_distinct weights emptyState 4 coldRules]
  congr 1 <;> omega

private noncomputable def stageRulesFrom (weights : Weights) (prior : List (Table limits)) :
    List (Table limits) → SkillCost
  | [] => SkillCost.studyCharge (study machine weights (learnedRules prior) fourDistinct)
  | table :: rest =>
    SkillCost.add (SkillCost.studyCharge (study machine weights (learnedRules prior) (inferLesson table)))
      (stageRulesFrom weights (table :: prior) rest)

/-- Study each supplied table as a singleton lesson, then study the full straight-line program. -/
noncomputable def stageRules (weights : Weights) (tables : List (Table limits)) : SkillCost :=
  stageRulesFrom weights [] tables

private theorem stageRulesFrom_cost (weights : Weights) (prior rest : List (Table limits))
    (different : ((prior ++ rest).map Table.rows).Nodup)
    (complete : ∀ table, table ∈ prior ++ rest ↔ table ∈ distinctTables) :
    stageRulesFrom weights prior rest =
      ⟨(19 + 4 * rest.length) * weights.tick + rest.length * (4 * weights.bind),
        3 * weights.slot + (if rest = [] then 0 else 4 * weights.focus), 0, 0, 0⟩ := by
  induction rest generalizing prior with
  | nil =>
    have warm : ∀ table ∈ distinctTables, cold machine (learnedRules prior) (inferLesson table) = 0 := by
      intro table member
      have known : table ∈ prior := by simpa using (complete table).mpr member
      exact cold_eq_zero_of_easy machine ((easy_learnedRule prior table).mpr known)
    simp [stageRulesFrom, study_distinct weights _ 0 warm, SkillCost.studyCharge]
  | cons table rest inductionStep =>
    have fresh : table.rows ∉ prior.map Table.rows := by
      intro known
      have nodup := different
      rw [List.map_append, List.map_cons, List.nodup_append] at nodup
      exact nodup.2.2 _ known _ List.mem_cons_self rfl
    have member := (complete table).mp (List.mem_append_right _ List.mem_cons_self)
    have priorKnown : prior ⊆ distinctTables :=
      fun item inside => (complete item).mp (List.mem_append_left _ inside)
    have price : study machine weights (learnedRules prior) (inferLesson table) =
        ⟨4 * weights.tick + 4 * weights.bind, 3 * weights.slot + 4 * weights.focus, 1⟩ := by
      have cost : Ink.demand (easy machine (learnedRules prior)) (.inferAt table .stop) = 4 :=
        fresh_cost priorKnown member fresh
      exact (Ink.tableStudy table (learnedRules prior) weights).trans (by
        simp [cost, (table_sizes table member).1] <;> omega)
    have reorder : ((table :: prior ++ rest).map Table.rows).Nodup := by
      simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
        List.mem_cons] at different ⊢
      grind
    have completeNext : ∀ item, item ∈ (table :: prior) ++ rest ↔ item ∈ distinctTables := by
      intro item
      rw [← complete]
      simp only [List.mem_append, List.mem_cons]
      grind
    rw [stageRulesFrom, price, inductionStep (table :: prior) reorder completeNext]
    simp [SkillCost.studyCharge, SkillCost.add, Nat.mul_add, Nat.add_mul]
    split <;> simp <;> omega

/-- Studying the four distinct rules separately adds sixteen ticks and preserves the peak. -/
theorem zero_reuse_shattering (weights : Weights) :
    stageRules weights distinctTables =
      ⟨35 * weights.tick + 16 * weights.bind, 3 * weights.slot + 4 * weights.focus, 0, 0, 0⟩ ∧
    (stageRules weights distinctTables).investment =
      (study machine weights emptyState fourDistinct).work + 16 * weights.tick ∧
    (study machine weights emptyState fourDistinct).work < (stageRules weights distinctTables).investment ∧
    (study machine weights emptyState fourDistinct).live = (stageRules weights distinctTables).peak := by
  have stagedCost := stageRulesFrom_cost weights [] distinctTables tables_distinct (by simp)
  have evaluated : stageRules weights distinctTables =
      ⟨35 * weights.tick + 16 * weights.bind, 3 * weights.slot + 4 * weights.focus, 0, 0, 0⟩ := by
    change stageRulesFrom weights [] distinctTables = _
    rw [stagedCost]
    simp [distinctTables] <;> omega
  have positive := weights.positive.1
  refine ⟨evaluated, ?_⟩
  rw [evaluated, study_fourDistinct_empty]
  exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩

end ParityStaging
