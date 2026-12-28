import InkPreparation
import InkRecollectionSupport

/-! Recalling 7 × 5 in the units column of multiplying a number ending in 7 by 5.
A glyph can hold a whole intermediate product or a two-digit count of tens. -/

set_option autoImplicit false

namespace Grade4.InkFactReuse
open Ink Ink.Procedure Ink.Preparation SkillModel

private abbrev limits : Limits := ⟨100, 2, 3⟩
private abbrev Digit := Fin 10
private abbrev prices : Weights := ⟨1, 1, 1, 1, by decide⟩

private abbrev unitsPort : Offset limits := ⟨(-1, 0), by decide⟩
private abbrev multiplierPort : Offset limits := ⟨(-1, 1), by decide⟩
private abbrev tensPort : Offset limits := ⟨(0, 0), by decide⟩
private abbrev unitsProductPort : Offset limits := ⟨(1, 0), by decide⟩
private abbrev answerTensPort : Offset limits := ⟨(2, 0), by decide⟩

private def unitsFact : Recollection limits :=
  ⟨unitsProductPort, [unitsPort, multiplierPort], by decide, by decide, by decide,
    [(35, [7, 5])], by decide⟩

/-- The standalone fact writes the product at the same ports used in the worksheet. -/
def recallFact : Code limits := .inferAt unitsFact .stop

private def tensAnswer (tens : Digit) : Glyph limits :=
  ⟨5 * tens.val + 35 / 10, by change 5 * tens.val + 35 / 10 < 100; omega⟩

private def tensColumn : Recollection limits :=
  ⟨answerTensPort, [tensPort, unitsProductPort], by decide, by decide, by decide,
    (List.finRange 10).map fun tens => (tensAnswer tens, [⟨tens.val, by change tens.val < 100; omega⟩, 35]),
    by decide +kernel⟩

/-- Multiply the tens digit by five and add the carry from the units product. -/
def multiply : Code limits := .inferAt unitsFact (.inferAt tensColumn .stop)

private def display (tens : Digit) : Board limits :=
  ⟨fun site =>
    if site = unitsPort.val then some 7 else
    if site = multiplierPort.val then some 5 else
    if site = tensPort.val then some ⟨tens.val, by change tens.val < 100; omega⟩ else none, (0, 0)⟩

private def mark (board : Board limits) (port : Offset limits) (glyph : Glyph limits) : Board limits :=
  { board with ink := fun site =>
    if site = shift board.pos port.val then some glyph else board.ink site }

private def afterRecall (tens : Digit) : Board limits := mark (display tens) unitsProductPort 35

private theorem recall_fills (tens : Digit) : fill unitsFact (display tens) = some (afterRecall tens) :=
  rfl

private theorem tens_fills (tens : Digit) :
    fill tensColumn (afterRecall tens) = some (mark (afterRecall tens) answerTensPort (tensAnswer tens)) := by
  have alternatives : tens = 0 ∨ tens = 1 ∨ tens = 2 ∨ tens = 3 ∨ tens = 4 ∨
      tens = 5 ∨ tens = 6 ∨ tens = 7 ∨ tens = 8 ∨ tens = 9 := by
    simp only [Fin.ext_iff]
    have := tens.isLt
    omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem worksheet_runs (tens : Digit) :
    Runs multiply (display tens)
      (mark (afterRecall tens) answerTensPort (tensAnswer tens), true)
      [.lookup unitsProductPort [unitsPort, multiplierPort] (some 35),
       .lookup answerTensPort [tensPort, unitsProductPort] (some (tensAnswer tens))] := by
  refine ⟨3, [lookup unitsFact, lookup tensColumn], ?_⟩
  simp only [multiply, evaluate, recall_fills, tens_fills, bind, Option.bind, pure]
  rfl

/-- Every worksheet of the form (10t + 7) × 5 commits and writes an answer with that value. -/
theorem solves (tens : Digit) :
    ∃ board actions high low, Runs multiply (display tens) (board, true) actions ∧
      sample board answerTensPort = some high ∧ sample board unitsProductPort = some low ∧
      10 * high.val + low.val % 10 = (10 * tens.val + 7) * 5 := by
  refine ⟨_, _, tensAnswer tens, 35, worksheet_runs tens, rfl, rfl, ?_⟩
  simp [tensAnswer]
  omega

/-- The standalone lookup can itself be acquired from empty mastery. -/
theorem recall_cold : Achievable prices (fun _ => False) recallFact 5 4 :=
  ⟨recallFact, Equivalent.refl _, .lookup .stop⟩

/-- While studying the worksheet, the first operation can use the whole mastered fact. -/
theorem prepared : Achievable prices (· = recallFact) multiply 18 13 := by
  refine ⟨multiply, Equivalent.refl _, ?_⟩
  exact Derives.reuse (prices := prices) (mastered := (· = recallFact)) (scope := Completed multiply) (segment := recallFact)
    (rest := .inferAt tensColumn .stop) ⟨display 0, _, _, worksheet_runs 0⟩
    ⟨recallFact, rfl, Equivalent.refl _⟩ (.lookup .stop)

/-- Direct cold study achieves the lower bound on work proved below. -/
theorem direct : Achievable prices (fun _ => False) multiply 19 13 :=
  ⟨multiply, Equivalent.refl _, .lookup (.lookup .stop)⟩

private theorem lookup_tail {table : Recollection limits} {rest : Code limits}
    {input : Board limits} {output : Board limits × Bool}
    {action : Action limits} {actions : List (Action limits)}
    (ran : Runs (.inferAt table rest) input output (action :: actions)) :
    ∃ mid, Runs rest mid output actions := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    cases filled : fill table input with
    | none => simp [evaluate, filled] at ran
    | some mid =>
      cases continued : evaluate fuel rest mid with
      | none => simp [evaluate, filled, continued] at ran
      | some result =>
        obtain ⟨returned, logged, trace⟩ := result
        simp only [evaluate, filled, bind, Option.bind, continued, pure, Option.some.injEq,
          Prod.mk.injEq, List.cons.injEq] at ran
        obtain ⟨rfl, ⟨_, rfl⟩, _⟩ := ran
        exact ⟨mid, fuel, trace, continued⟩

private theorem written_mem {table : Recollection limits} {input output : Board limits}
    {glyph : Glyph limits} (filled : fill table input = some output)
    (written : sample output table.target = some glyph) : glyph ∈ table.items.map Prod.fst := by
  have read := filled
  simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at read
  obtain ⟨_, _, cues, sampled, _, _, _⟩ := read
  exact List.mem_map.mpr ⟨(glyph, cues),
    observedItem_mem (scope := fun _ => True) ⟨input, output, trivial, sampled, filled, written⟩, rfl⟩

private theorem tens_rows {first second : Recollection limits} {rest : Code limits}
    (same : Equivalent (.inferAt first (.inferAt second rest)) multiply) :
    10 ≤ second.items.length := by
  have answers : ∀ tens, tensAnswer tens ∈ second.items.map Prod.fst := by
    intro tens
    obtain ⟨mid, ran⟩ := lookup_tail ((same _ _ _).mpr (worksheet_runs tens))
    obtain ⟨table, rest, output, equal, target, _, filled, written⟩ := first_lookup ran
    obtain ⟨rfl, _⟩ := Code.inferAt.inj equal
    exact written_mem filled written
  let results := (List.finRange 10).map tensAnswer
  have distinct : results.Nodup := by decide
  have subset : results ⊆ second.items.map Prod.fst := by
    intro answer member
    obtain ⟨tens, _, rfl⟩ := List.mem_map.mp member
    exact answers tens
  have bound := distinct.length_le_of_subset subset
  simpa [results] using bound

private theorem cold_lookup {scope : Board limits → Prop} {code : Code limits} {work peak : Nat}
    (studied : Derives prices (fun _ => False) scope code work peak)
    {table : Recollection limits} {rest : Code limits} (starts : code = .inferAt table rest) :
    ∃ tailWork tailPeak nextScope, Derives prices (fun _ => False) nextScope rest tailWork tailPeak ∧
      work = table.inputs.length + 2 + max 1 table.items.length + tailWork := by
  cases studied with
  | stop | move | probe | sweep => cases starts
  | lookup tail =>
    cases starts
    exact ⟨_, _, _, tail, by simp [Ink.lookup, descriptionSize, Nat.add_assoc]⟩
  | reuse _ known _ =>
    obtain ⟨_, impossible, _⟩ := known
    exact impossible.elim

/-- Every graph-equivalent realization owes both cold bindings. The tens column must be able
to write ten distinct outputs, even if its author changes the hidden lookup rows. -/
theorem multiplication_cold {work peak : Nat}
    (possible : Achievable prices (fun _ => False) multiply work peak) : 19 ≤ work := by
  obtain ⟨realization, same, studied⟩ := possible
  have ran := (same _ _ _).mpr (worksheet_runs 0)
  obtain ⟨first, rest, _, rfl, _, cues₁, _, _⟩ := first_lookup ran
  obtain ⟨_, tailRan⟩ := lookup_tail ran
  obtain ⟨second, rest, _, rfl, _, cues₂, _, _⟩ := first_lookup tailRan
  have rows := tens_rows same
  obtain ⟨tailWork, _, _, tail, cost⟩ := cold_lookup studied rfl
  obtain ⟨finishWork, _, _, _, tailCost⟩ := cold_lookup tail rfl
  simp only [cues₁, cues₂, List.length_cons, List.length_nil] at cost tailCost
  omega

end Grade4.InkFactReuse
