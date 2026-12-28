import InkStandingAddition

/-! Addition with tally marks beside addition in decimal columns. The task is the same, and each
DAG brings its own notation. Copying marks is far easier to learn, and takes ever more steps. -/

set_option autoImplicit false

namespace Grade4.InkTallyAddition

open Ink Ink.Control Contracts SkillModel
open Grade4.InkDecimal (limits offset)
open Grade4.InkAdditionWorksheet (content)
open Grade4.InkAdditionRepresentation (task)

private abbrev one : Glyph limits := 1
private abbrev plus : Glyph limits := 0
private abbrev here : Offset limits := offset 0 0
private abbrev east : UnitStep := ⟨(1, 0), by decide⟩

def tally (n : Nat) : List (Glyph limits) := List.replicate n one

/-- One mark for each unit. -/
def marks : Notation limits Nat where
  writes n words := words = [tally n]
  writable _ := ⟨_, rfl⟩
  readable {first second _} left right := by
    have same := congrArg (fun words => (words.getD 0 []).length) (left.symm.trans right)
    simpa [tally] using same

/-- The marks of both numbers in one row with a plus sign between them, and a cursor on the first mark. -/
def question : QuestionLayout limits where
  cell sizes site :=
    let first := (sizes.getD 0 []).getD 0 0
    if site.2 ≠ 0 ∨ site.1 < 0 then .mark none else
    if site.1.toNat < first then .glyph 0 0 site.1.toNat none else
    if site.1.toNat = first then .mark (some plus) else .glyph 1 0 (site.1.toNat - first - 1) none
  cursor _ := (0, 0)

/-- The row below the question holds the marks of the sum. -/
private def row : Track limits := ⟨(.edge, .edge), (0, 1), (1, 1), (1, 0), none, false, none, none⟩

def answer : AnswerLayout limits := fun value => if value = 0 then some row else none

/-- The question with `copied` marks in the row below it, and the cursor at `pos`. -/
private def sheet (a b copied : Nat) (pos : Site) : Board limits where
  ink site :=
    if site.1 < 0 then none else
    if site.2 = 0 then
      if site.1.toNat = a then some plus else if site.1.toNat < a + 1 + b then some one else none
    else if site.2 = 1 ∧ site.1.toNat < copied then some one else none
  pos := pos

private theorem render_eq (a b : Nat) : question.render [[tally a], [tally b]] = sheet a b 0 (0, 0) := by
  unfold QuestionLayout.render sheet
  refine congrArg (fun ink => (⟨ink, (0, 0)⟩ : Board limits)) ?_
  funext ⟨x, y⟩
  simp only [question, sizes, tally, List.map_cons, List.map_nil, List.length_replicate, List.getD_cons_zero,
    ne_eq]
  by_cases left : x < 0
  · simp [left, Cell.shown]
  by_cases level : y = 0
  · by_cases early : x.toNat < a
    · simp [left, level, early, Cell.shown, glyphAt]
      grind
    · by_cases middle : x.toNat = a
      · simp [left, level, middle, Cell.shown]
      · simp [left, level, early, middle, Cell.shown, glyphAt, List.getElem?_replicate]
        grind
  · simp [left, level, Cell.shown]

private theorem spelled_pair {a b : Nat} {written : List (Words limits)}
    (spelled : Spells (Value := fun _ : Unit => Nat) (fun _ => marks) [⟨(), a⟩, ⟨(), b⟩] written) :
    written = [[tally a], [tally b]] := by
  match written, spelled with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

private theorem spelled_single {n : Nat} {written : List (Words limits)}
    (spelled : Spells (Value := fun _ : Unit => Nat) (fun _ => marks) [⟨(), n⟩] written) :
    written = [[tally n]] := by
  match written, spelled with
  | [_], ⟨first, _⟩ => rw [show _ = _ from first]

private theorem sheet_injective {a b c d : Nat} (same : sheet a b 0 (0, 0) = sheet c d 0 (0, 0)) :
    a = c ∧ b = d := by
  have cell (x : Nat) := congrArg (fun board => board.ink ((x : Int), 0)) same
  simp only [sheet, Int.toNat_natCast, ite_true] at cell
  have right (x : Nat) : ¬ (x : Int) < 0 := by omega
  simp only [right, ite_false] at cell
  obtain rfl : a = c := by
    have first := cell a
    simp only [ite_true] at first
    by_cases equal : a = c
    · exact equal
    · simp only [equal, ite_false] at first
      split at first <;> simp at first
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy b d with less | equal | less
  · have beyond := cell (a + 1 + b)
    simp [show ¬ a + 1 + b = a by omega, less] at beyond
  · exact equal
  · have beyond := cell (a + 1 + d)
    simp [show ¬ a + 1 + d = a by omega, less] at beyond

/-- Addition set and answered in tally marks. -/
def worksheet (tag : Unit) : Worksheet (task tag) (content.question tag) (content.answer tag)
    (fun _ => marks) (fun _ => marks) where
  question := question
  answer := answer
  displays {input _} spelled := by
    cases spelled_pair spelled
    intro value word place present
    match value, word with
    | 0, 0 =>
      have inside : place < input.1 := by simpa [glyphAt, tally] using present
      exact ⟨((place : Int), 0), none, by simp [question, sizes, tally, inside]⟩
    | 1, 0 =>
      refine ⟨((input.1 + 1 + place : Nat), 0), none, ?_⟩
      have right : ¬ ((input.1 + 1 + place : Nat) : Int) < 0 := by omega
      simp only [question, sizes, tally, List.map_cons, List.map_nil, List.length_replicate,
        List.getD_cons_zero, Int.toNat_natCast, right, ne_eq, not_true_eq_false, or_self, ite_false,
        show ¬ input.1 + 1 + place < input.1 by omega, show ¬ input.1 + 1 + place = input.1 by omega]
      congr 1
      omega
    | 0, _ + 1 => simp [glyphAt] at present
    | 1, _ + 1 => simp [glyphAt] at present
    | _ + 2, _ => simp [glyphAt] at present
  legible {first second _ _} left right same := by
    cases spelled_pair left
    cases spelled_pair right
    rw [render_eq, render_eq] at same
    exact Prod.ext (sheet_injective same).1 (sheet_injective same).2

private theorem sets_iff (tag : Unit) (input : Nat × Nat) (board : Board limits) :
    (worksheet tag).Sets input board ↔ sheet input.1 input.2 0 (0, 0) = board := by
  constructor
  · rintro ⟨written, spelled, rfl⟩
    cases spelled_pair spelled
    exact (render_eq _ _).symm
  · rintro rfl
    exact ⟨[[tally input.1], [tally input.2]], ⟨rfl, rfl, trivial⟩, render_eq _ _⟩

private theorem gives (tag : Unit) (a b copied : Nat) (pos : Site) :
    (worksheet tag).Gives (sheet a b copied pos) copied := by
  have along : row.Text (sheet a b copied pos) 0 (tally copied) := by
    intro place inside
    have site : row.site pos 0 place = ((place : Int), 1) := by
      cases place with
      | zero => rfl
      | succ place => simp [Track.site, row, Origin.start]; omega
    rw [show (sheet a b copied pos).pos = pos from rfl, site]
    simp [sheet, tally, List.getElem?_replicate, show ¬ (place : Int) < 0 by omega]
  have shown (n : Nat) : answer.Shows [[tally n]] (sheet a b copied pos) ↔ n = copied := by
    constructor
    · intro shows
      obtain ⟨_, text, other, _, _, same⟩ := shows 0 (Nat.zero_le _)
      cases other.unique along
      have lengths := congrArg List.length same
      simpa [row, padding, tally] using lengths.symm
    · rintro rfl value inside
      match value with
      | 0 => exact ⟨Nat.le_refl _, _, along, 0, 0, by simp [row, padding]⟩
      | 1 => rfl
      | _ + 2 => exact absurd inside (by simp)
  refine ⟨⟨[[tally copied]], ⟨rfl, trivial⟩, (shown copied).mpr rfl⟩, fun other written spelled shows => ?_⟩
  cases spelled_single spelled
  exact (shown other).mp shows

/-- Tally marks throughout. -/
def presentation : Presentation limits task content :=
  .single (fun _ => marks) (fun _ {_ _ _} one other => Eq.trans one (Eq.symm other)) worksheet

/-- Make one mark at a nearby place, whatever is in sight. -/
private def mark (target : Offset limits) : Recollection limits :=
  ⟨target, [], by simp, by simp, by decide, [(one, [])], by simp⟩

private abbrev below : Offset limits := offset 0 1
private abbrev behind : Offset limits := offset (-1) 1

private abbrev onMark : Sensor limits := .isGlyph here one

private abbrev copying (target : Offset limits) : Code limits := .inferAt (mark target) (.move east .stop)

/-- Copy the first row of marks below itself, step over the plus sign, and go on copying. The plus
sign takes a place that the answer does not have, so the second copy goes one place back. -/
def program : Code limits :=
  .sweep onMark (copying below) (.move east (.sweep onMark (copying behind) .stop))

abbrev tallyTerm : Term limits := Term.ofCode program

private theorem copies {a b copied : Nat} {x : Nat} {target : Offset limits}
    (place : shift ((x : Int), 0) target.val = ((copied : Int), 1)) (fuel : Nat) :
    eval (fuel + 3) (copying target) (sheet a b copied ((x : Int), 0)) =
      some ((sheet a b (copied + 1) (((x + 1 : Nat) : Int), 0), true), outline (copying target)) := by
  have filled : fill (mark target) (sheet a b copied ((x : Int), 0)) =
      some (sheet a b (copied + 1) ((x : Int), 0)) := by
    have fresh : sample (sheet a b copied ((x : Int), 0)) target = none := by
      simp [sample, place, sheet]
    simp only [fill, mark, fresh, guard, List.mapM_nil, bind, Option.bind, pure, Option.isNone_none, ite_true]
    simp only [show (sheet a b copied ((x : Int), 0)).pos = ((x : Int), 0) from rfl, place, unanimous,
      List.filter, List.map, List.all, beq_self_eq_true, ite_true]
    refine congrArg some (congrArg (fun ink => (⟨ink, ((x : Int), 0)⟩ : Board limits)) ?_)
    funext ⟨u, v⟩
    simp only [sheet, Prod.mk.injEq]
    grind
  simp only [eval, filled, bind, Option.bind, pure]
  rfl

private theorem on_mark {a b copied x : Nat} (inside : x < a + 1 + b) (off : x ≠ a) :
    sees (sheet a b copied ((x : Int), 0)) onMark = true := by
  simp [sees, sample, shift, sheet, show ¬ (x : Int) < 0 by omega, inside, off]

private theorem off_mark {a b copied x : Nat} (outside : x = a ∨ a + 1 + b ≤ x) :
    sees (sheet a b copied ((x : Int), 0)) onMark = false := by
  rcases outside with rfl | outside
  · simp [sees, sample, shift, sheet, show ¬ (x : Int) < 0 by omega]
  · simp [sees, sample, shift, sheet, show ¬ (x : Int) < 0 by omega, show ¬ x < a + 1 + b by omega,
      show ¬ x = a by omega]

/-- Copying a row of marks takes six steps for each mark. -/
private theorem copies_row {a b : Nat} {target : Offset limits} {rest : Code limits} {output : Board limits}
    {after : SkillModel.Trace (Code limits)} {fuel : Nat} (count : Nat) :
    ∀ {x copied : Nat}, (∀ i < count, x + i < a + 1 + b ∧ x + i ≠ a) →
      (x + count = a ∨ a + 1 + b ≤ x + count) →
      (∀ i, shift (((x + i : Nat) : Int), 0) target.val = (((copied + i : Nat) : Int), 1)) →
      eval (fuel + 3) rest (sheet a b (copied + count) (((x + count : Nat) : Int), 0)) =
        some ((output, true), after) →
      ∃ trace, eval (count + (fuel + 4)) (.sweep onMark (copying target) rest) (sheet a b copied ((x : Int), 0)) =
          some ((output, true), trace) ∧
        (trace.map Moment.ticks).sum = 6 * count + 2 + (after.map Moment.ticks).sum := by
  induction count with
  | zero =>
    intro x copied _ finished _ ran
    refine ⟨test onMark (copying target) :: after, ?_, rfl⟩
    rw [Nat.zero_add, eval]
    simp only [Nat.add_zero] at ran finished
    simp only [off_mark finished, Bool.false_eq_true, ite_false]
    rw [ran]
    rfl
  | succ count ih =>
    intro x copied marked finished places ran
    have body := copies (a := a) (b := b) (x := x) (copied := copied) (places 0) (count + (fuel + 1))
    obtain ⟨trace, later, ticks⟩ := ih (x := x + 1) (copied := copied + 1)
      (fun i less => by have := marked (i + 1) (by omega); omega) (by omega)
      (fun i => by have := places (i + 1); rwa [show x + (i + 1) = x + 1 + i by omega,
        show copied + (i + 1) = copied + 1 + i by omega] at this)
      (by rwa [show copied + 1 + count = copied + (count + 1) by omega,
        show x + 1 + count = x + (count + 1) by omega])
    refine ⟨test onMark (copying target) :: (inside onMark (copying target) (outline (copying target)) ++
      resumeAt onMark (copying target) :: trace), ?_, ?_⟩
    · have here : x < a + 1 + b ∧ x ≠ a := marked 0 (by omega)
      rw [show count + 1 + (fuel + 4) = count + (fuel + 4) + 1 by omega, eval]
      simp only [on_mark here.1 here.2, ite_true]
      rw [show count + (fuel + 4) = count + (fuel + 1) + 3 by omega, body]
      simp only [bind, Option.bind, ite_true]
      rw [show count + (fuel + 1) + 3 = count + (fuel + 4) by omega, later]
      rfl
    · change 2 + (2 + (1 + (1 + (trace.map Moment.ticks).sum))) = _
      rw [ticks]
      omega

/-- The steps of adding two numbers in tally marks. -/
def tallySteps (input : Nat × Nat) : Nat := 6 * (input.1 + input.2) + 5

private theorem runs (a b : Nat) : ∃ trace,
    eval (a + (b + 6)) program (sheet a b 0 (0, 0)) =
      some ((sheet a b (a + b) (((a + 1 + b : Nat) : Int), 0), true), trace) ∧
    (trace.map Moment.ticks).sum = tallySteps (a, b) := by
  obtain ⟨second, ran, ticks⟩ := copies_row (a := a) (b := b) (target := behind) (rest := .stop) (fuel := 0) b
    (x := a + 1) (copied := a) (fun i less => by omega) (by omega)
    (fun i => by simp [shift]; omega) (by rw [eval])
  have moved : eval (b + 2 + 3) (.move east (.sweep onMark (copying behind) .stop)) (sheet a b a ((a : Int), 0)) =
      some ((sheet a b (a + b) (((a + 1 + b : Nat) : Int), 0), true), walk :: second) := by
    rw [eval]
    have step : ({ sheet a b a ((a : Int), 0) with pos := shift (sheet a b a ((a : Int), 0)).pos east.val } :
        Board limits) = sheet a b a (((a + 1 : Nat) : Int), 0) := by
      simp [sheet, shift]
    rw [step, show b + 2 + 2 = b + (0 + 4) by omega, ran]
    rfl
  obtain ⟨trace, whole, total⟩ := copies_row (a := a) (b := b) (target := below) (fuel := b + 2) a
    (x := 0) (copied := 0) (fun i less => by omega) (by omega) (fun i => by simp [shift])
    (by simpa only [Nat.zero_add] using moved)
  refine ⟨trace, whole, ?_⟩
  rw [total]
  simp only [List.map_cons, List.sum_cons, ticks, tallySteps]
  change 6 * a + 2 + (1 + (6 * b + 2 + 0)) = 6 * (a + b) + 5
  omega

/-- Tally addition is learned as one skill. -/
def organization : DAG.Organization limits where
  vertices := [tallyTerm]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ absent => absent.elim
  irrefl := fun _ absent => absent
  trans := fun _ _ _ absent _ => absent

private theorem path (input : Nat × Nat) :
    ∃ output trace, UniqueRun (organization.memory tallyTerm)
        (State.start tallyTerm (sheet input.1 input.2 0 (0, 0))) trace (State.returned output true) ∧
      (worksheet ()).Gives output (input.1 + input.2) ∧ Study.carryingOut trace = tallySteps input := by
  obtain ⟨trace, ran, ticks⟩ := runs input.1 input.2
  obtain ⟨actual, path, physical⟩ := ofCode_execution ran (organization.memory tallyTerm) []
  refine ⟨_, actual, path, gives _ _ _ _ _, ?_⟩
  have same := congrArg (fun charges => (charges.map Prod.fst).sum) physical
  simp only [List.map_map] at same
  exact Eq.trans same ticks

/-- Tally addition is always correct, and the steps it takes grow with the numbers themselves. -/
theorem carriesOut_iff {allowance : DAG.Allowance fun _ : Unit => Nat × Nat} :
    DAG.CarriesOut presentation organization allowance ↔
      ∀ input, ∀ most ∈ allowance () input, tallySteps input ≤ most := by
  refine DAG.carriesOut_single.trans ⟨fun carries input most allowed => ?_, fun within _ => ?_⟩
  · obtain ⟨entry, performing, bounded⟩ := carries ()
    obtain rfl := List.mem_singleton.mp performing.1
    obtain ⟨output, trace, path, given, count⟩ := path input
    have sets := (sets_iff () input _).mpr rfl
    rw [← count]
    exact bounded input _ _ ⟨⟨_, input, sets⟩, (worksheet ()).abstractInput_eq _ sets, trace, output,
      ⟨tallyTerm, performing.1, rfl, path.run⟩, (worksheet ()).abstractOutput_eq given, rfl⟩ most allowed
  · refine ⟨tallyTerm, ⟨List.mem_singleton_self _, fun displayed => ?_⟩, ?_⟩
    · obtain ⟨input, sets⟩ := displayed.property
      obtain ⟨output, trace, path, given, _⟩ := path input
      rw [(sets_iff () input _).mp sets] at path
      refine ⟨path.finishes (.submit output), ?_⟩
      rintro other board ⟨entry, _, standing, ran⟩
      obtain rfl := Option.some.inj standing
      obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
      refine ⟨input.1 + input.2, (worksheet ()).abstractOutput_eq given, ?_⟩
      rw [(worksheet ()).abstractInput_eq displayed sets]
      exact rfl
    · rintro _ output _ ⟨displayed, rfl, other, returned, ⟨entry, _, standing, ran⟩, _, rfl⟩ most allowed
      obtain ⟨input, sets⟩ := displayed.property
      rw [(worksheet ()).abstractInput_eq displayed sets] at allowed
      obtain ⟨board, trace, path, _, count⟩ := path input
      rw [(sets_iff () input _).mp sets] at path
      obtain rfl := Option.some.inj standing
      obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
      exact count ▸ within input most allowed

theorem teaches : DAG.TeachesIn presentation organization :=
  DAG.CarriesOut.teaches (allowance := fun _ _ => none) (carriesOut_iff.mpr fun _ _ impossible => by cases impossible)

open Study in
/-- Tally addition is learned in eight steps: the two marks to make, and six distinct instructions. Both
copying loops end with the same step east. -/
theorem least : DAG.Least organization ⟨8, 8⟩ := by
  let copy (target : Offset limits) : Term limits := Term.ofCode (copying target)
  let second : Term limits := .sweep onMark (copy behind) .stop
  let steps : List (NewStep limits) := [.next tallyTerm, .next (copy below), .next (.move east .stop),
    .next (.move east second), .next second, .next (copy behind)]
  have distinct : steps.Nodup := by
    simp [steps, second, copy, Term.ofCode, Term.splice, program, mark, below, behind]
  have same (step : NewStep limits) : step ∈ written tallyTerm ↔ step ∈ steps := by
    simp [steps, second, copy, Term.ofCode, Term.splice, program]
    grind
  have things : (things tallyTerm).length = 2 ∧ (things tallyTerm).Nodup := by decide +kernel
  constructor
  · refine ⟨fun _ => 8, fun term member => ?_, rfl⟩
    obtain rfl := List.mem_singleton.mp member
    have learned := LearnsAt.ofCode (organization.ancestors tallyTerm) program steps fun _ => (same _).mp
    rwa [things.1] at learned
  · rintro _ ⟨effort, learned, rfl⟩
    have none (prior : Term limits) : prior ∉ organization.ancestors tallyTerm := fun held =>
      ((organization.mem_ancestors _ _).mp held : False)
    have floor := (learned tallyTerm (List.mem_singleton_self _)).floor (fun _ _ held => (none _ held).elim)
      _ things.2 (fun pairing held => ⟨recalls_iff.mpr held, fun prior held => (none prior held).elim⟩) steps distinct fun _ => (same _).mpr
    rw [things.1] at floor
    exact ⟨floor, Nat.le_trans floor (Nat.le_max_left _ _)⟩

/-- Column addition takes few steps even for large numbers. -/
private theorem columns_short (a b : Nat) : (InkDecimal.decimalColumns a b).length ≤ (a + b) / 10 + 1 := by
  fun_induction InkDecimal.decimalColumns a b with
  | case1 => simp
  | case2 a b large ih =>
    rw [List.length_cons]
    omega

/-- Tally marks are easier to learn and decimal columns are quicker on some sums, so neither is
better outright. -/
theorem tally_and_decimal_trade_off (plan : InkStandingAddition.Plan) :
    DAG.TradesOff presentation InkAdditionWorksheet.presentation organization
      (InkStandingAddition.organization plan) := by
  refine ⟨⟨⟨_, _⟩, ⟨_, least.1, DAG.Learning.le_refl _⟩, teaches.carriesOut⟩,
    ⟨⟨_, _⟩, ⟨_, (InkStandingAddition.least plan).1, DAG.Learning.le_refl _⟩,
      (InkStandingAddition.teaches plan).carriesOut⟩, fun dominates => ?_, fun dominates => ?_⟩
  · have carries := ((DAG.dominates_iff least (InkStandingAddition.least plan)
      (InkStandingAddition.teaches plan)).mp dominates).2 (fun _ input => some (InkStandingAddition.columnSteps input))
      ((InkStandingAddition.carries_iff plan).mpr fun _ _ allowed => Option.some.inj allowed ▸ Nat.le_refl _)
    have slow := carriesOut_iff.mp carries (9, 9) _ rfl
    simp [tallySteps, InkStandingAddition.columnSteps, InkDecimal.decimalColumns] at slow
  · have easier := ((DAG.dominates_iff (InkStandingAddition.least plan) least teaches).mp dominates).1
    cases plan <;> exact absurd easier (by decide)

/-- However many steps it should save, decimal addition saves them on all but finitely many sums. -/
theorem decimal_outpaces_tally (plan : InkStandingAddition.Plan) :
    DAG.Outpaces InkAdditionWorksheet.presentation presentation (InkStandingAddition.organization plan)
      organization := by
  let small (bound : Nat) : List (Sigma fun _ : Unit => Nat × Nat) :=
    (List.range bound).flatMap fun a => (List.range bound).map fun b => ⟨(), (a, b)⟩
  have listed {bound a b : Nat} (less : a + b < bound) : (⟨(), (a, b)⟩ : Sigma fun _ : Unit => Nat × Nat) ∈ small bound :=
    List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨InkStandingAddition.teaches plan, teaches, fun few => ?_, fun lead => ⟨small (lead + 20), fun allowance carries =>
    ⟨fun _ input => some (InkStandingAddition.columnSteps input),
      (InkStandingAddition.carries_iff plan).mpr fun _ _ allowed => Option.some.inj allowed ▸ Nat.le_refl _, ?_⟩⟩⟩
  · have bounded : ∃ bound, ∀ problem ∈ few, problem.2.1 < bound := by
      induction few with
      | nil => exact ⟨0, by simp⟩
      | cons problem few ih =>
        obtain ⟨bound, below⟩ := ih
        refine ⟨max (problem.2.1 + 1) bound, fun other member => ?_⟩
        rcases List.mem_cons.mp member with rfl | later
        · omega
        · have := below other later
          omega
    obtain ⟨bound, below⟩ := bounded
    exact ⟨⟨(), (bound, 0)⟩, fun member => Nat.lt_irrefl _ (below _ member)⟩
  · intro _ input outside most allowed
    have large : lead + 20 ≤ input.1 + input.2 := Nat.le_of_not_lt fun less => outside (listed less)
    refine ⟨_, rfl, ?_⟩
    have slow := carriesOut_iff.mp carries input most allowed
    have quick := columns_short input.1 input.2
    simp only [tallySteps, InkStandingAddition.columnSteps] at *
    omega

end Grade4.InkTallyAddition
