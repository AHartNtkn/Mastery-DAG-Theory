import InkCodeExecution
import InkDecimal

/-! A paid read of the two printed operation glyphs selects a worksheet procedure. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel

abbrev limits := InkDecimal.limits
abbrev Tag := Suite.Tag

private abbrev firstPort := InkDecimal.offset (-4) 4
private abbrev secondPort := InkDecimal.offset (-3) 4

def operationField : Field limits :=
  ⟨[firstPort, secondPort], by decide, by decide⟩

private def tags : List Tag :=
  [.add, .subtract, .multiply, .divmod, .compare, .roundToPlace, .evalExpr, .isPrime, .gcd, .lcm, .reduceFraction, .compareFraction, .addFraction, .subtractFraction, .multiplyFractionWhole, .improperToMixed, .mixedToImproper, .fractionToDecimal, .decimalToFraction, .compareDecimal, .factors, .placeValue]

private def firstGlyph (tag : Tag) : Glyph limits :=
  Fin.ofNat limits.glyphs (tags.idxOf tag / 10)

private def secondGlyph (tag : Tag) : Glyph limits :=
  Fin.ofNat limits.glyphs (tags.idxOf tag % 10)

def operationSample (tag : Tag) : Sample operationField :=
  ⟨[some (firstGlyph tag), some (secondGlyph tag)], rfl⟩

def operationCases : Cases operationField :=
  ⟨tags.map operationSample, by
    letI : DecidableLT (Option (Glyph limits)) := fun a b =>
      inferInstanceAs (Decidable (Option.lt (· < ·) a b))
    letI : DecidableRel (fun s t : Sample operationField => s.val < t.val) :=
      fun s t => List.decidableLex (· < ·) s.val t.val
    decide⟩

private def decodeOperation (observed : Sample operationField) : Option Tag :=
  tags.find? (fun tag => operationSample tag == observed)

private theorem decode_printed (tag : Tag) : decodeOperation (operationSample tag) = some tag := by
  cases tag <;> decide

private theorem sample_present (tag : Tag) : operationSample tag ∈ operationCases.samples := by
  apply List.mem_map_of_mem
  cases tag <;> decide

def firstSite (old : Site) : Site := shift old (-6, 5)
def secondSite (old : Site) : Site := shift old (-5, 5)

def printedBody (tag : Tag) (old : Board limits) : Board limits :=
  { old with ink := fun site =>
      if site = firstSite old.pos then some (firstGlyph tag)
      else if site = secondSite old.pos then some (secondGlyph tag)
      else old.ink site }

/-- Print two operation glyphs and begin at the cursor for reading that field. -/
def withHeader (tag : Tag) (old : Board limits) : Board limits :=
  { printedBody tag old with pos := shift old.pos (-2, 1) }

private theorem first_sample_site (old : Site) :
    shift (shift old (-2, 1)) firstPort.val = firstSite old := by
  apply Prod.ext <;> simp [shift, firstSite] <;> omega

private theorem second_sample_site (old : Site) :
    shift (shift old (-2, 1)) secondPort.val = secondSite old := by
  apply Prod.ext <;> simp [shift, secondSite] <;> omega

theorem observes_printed (tag : Tag) (old : Board limits) :
    operationField.observe (withHeader tag old) = operationSample tag := by
  have distinct : secondSite old.pos ≠ firstSite old.pos := by
    intro equal
    have east := congrArg Prod.fst equal
    simp [firstSite, secondSite, shift] at east
  apply Subtype.ext
  change [sample (withHeader tag old) firstPort, sample (withHeader tag old) secondPort] =
    [some (firstGlyph tag), some (secondGlyph tag)]
  simp only [sample, withHeader]
  rw [first_sample_site, second_sample_site]
  simp [printedBody, distinct]

private def east : UnitStep := ⟨(1, 0), by decide⟩
private def south : UnitStep := ⟨(0, -1), by decide⟩

def approach (body : Term limits) : Term limits := .move east (.move east (.move south body))

def arm (program : Tag → Code limits) (entry : {s // s ∈ operationCases.samples}) : Term limits :=
  match decodeOperation entry.val with
  | some tag => approach (Term.ofCode (program tag))
  | none => .decline

def controller (program : Tag → Code limits) : Term limits :=
  .branch operationField operationCases (arm program)

theorem branch_allowed (program : Tag → Code limits) :
    BranchAllowed operationField operationCases (arm program) :=
  Or.inl (by decide)

theorem selects_program (program : Tag → Code limits) (tag : Tag) (old : Board limits) :
    branchResponse operationField operationCases (arm program) (withHeader tag old) =
      enter (approach (Term.ofCode (program tag))) := by
  unfold branchResponse
  simp [observes_printed, sample_present, arm, decode_printed]

private theorem oneMove (memory : Memory limits) (board : Board limits)
    (step : UnitStep) (rest : Term limits) :
    UniqueRun memory (State.start (.move step rest) board) [physical (limits := limits) [] 1 0 0]
      (State.start rest { board with pos := shift board.pos step.val }) := by
  refine .step (.move board [] step rest) ?_ (.refl _)
  intro _ _ next
  change Step memory ⟨board, .enter (.move step rest), []⟩ _ _ at next
  cases next
  exact ⟨rfl, rfl⟩

private theorem readsOperation (memory : Memory limits) (program : Tag → Code limits)
    (tag : Tag) (old : Board limits) :
    ∃ trace, UniqueRun memory (State.start (controller program) (withHeader tag old)) trace
      (State.start (approach (Term.ofCode (program tag))) (withHeader tag old)) := by
  let board := withHeader tag old
  let response := branchResponse operationField operationCases (arm program) board
  let interval := readMoment memory (operationField.observe board).facts response (physical (limits := limits) [] 3 2 0)
  have deterministic : UniqueRun memory (State.start (controller program) board)
      [interval] (State.take board [] response) := by
    refine .step (.branch board [] operationField operationCases (arm program)) ?_ (.refl _)
    intro _ _ other
    change Step memory ⟨board, .enter (controller program), []⟩ _ _ at other
    cases other
    exact ⟨rfl, rfl⟩
  have selected : response = enter (approach (Term.ofCode (program tag))) :=
    selects_program program tag old
  rw [selected] at deterministic
  exact ⟨_, deterministic⟩

private theorem walksToBody (memory : Memory limits) (tag : Tag) (old : Board limits)
    (body : Term limits) :
    UniqueRun memory (State.start (approach body) (withHeader tag old))
      [physical (limits := limits) [] 1 0 0, physical (limits := limits) [] 1 0 0, physical (limits := limits) [] 1 0 0]
      (State.start body (printedBody tag old)) := by
  let start := withHeader tag old
  let next := { start with pos := shift start.pos east.val }
  let last := { next with pos := shift next.pos east.val }
  have reached : { last with pos := shift last.pos south.val } = printedBody tag old := by
    have pos : shift (shift (shift (shift old.pos (-2, 1)) east.val) east.val) south.val =
        old.pos := by
      apply Prod.ext <;> simp [shift, east, south] <;> omega
    cases old
    simp only [last, next, start, withHeader, printedBody] at pos ⊢
    rw [pos]
  have p := (oneMove memory start east (.move east (.move south body))).append
    ((oneMove memory next east (.move south body)).append (oneMove memory last south body))
  rw [reached] at p
  exact p

/-- The operation read, three grid moves, and the selected worksheet execution form one run. -/
theorem controller_execution (memory : Memory limits) (program : Tag → Code limits)
    (tag : Tag) (old output : Board limits) {fuel : Nat} {trace : SkillModel.Trace (Code limits)}
    (evaluated : Ink.eval fuel (program tag) (printedBody tag old) = some ((output, true), trace)) :
    ∃ paid, UniqueRun memory (State.start (controller program) (withHeader tag old)) paid
      (State.returned output true) := by
  obtain ⟨readTrace, scan⟩ := readsOperation memory program tag old
  obtain ⟨paid, evaluatedPath, _⟩ := ofCode_execution evaluated memory []
  exact ⟨readTrace ++ [physical (limits := limits) [] 1 0 0, physical (limits := limits) [] 1 0 0, physical (limits := limits) [] 1 0 0] ++ paid,
    (scan.append (walksToBody memory tag old (Term.ofCode (program tag)))).append evaluatedPath⟩

def controllerMemory (program : Tag → Code limits) : Memory limits :=
  ⟨[controller program], some (controller program)⟩

/-- Every submission from the standing controller yields the selected worksheet's output and charge. -/
theorem controller_guarantees (program : Tag → Code limits) (tag : Tag) (old output : Board limits)
    {fuel : Nat} {trace : SkillModel.Trace (Code limits)} {prices : Weights} {law : Overlap.Law}
    (evaluated : Ink.eval fuel (program tag) (printedBody tag old) = some ((output, true), trace)) :
    ∃ paid, Submitted (controllerMemory program) (withHeader tag old) paid output ∧
      Guarantees prices law (controllerMemory program) (withHeader tag old)
        (fun board cost => board = output ∧ cost = charge prices law paid) := by
  obtain ⟨paid, path⟩ := controller_execution (controllerMemory program) program tag old output evaluated
  have learned : controller program ∈ (controllerMemory program).procedures := by
    simp [controllerMemory]
  refine ⟨paid, ⟨_, learned, rfl, path.run⟩,
    ⟨_, learned, rfl, path.finishes (.submit output)⟩, ?_⟩
  intro other board submitted
  obtain ⟨term, _, standing, otherPath⟩ := submitted
  change some (controller program) = some term at standing
  cases Option.some.inj standing
  obtain ⟨rfl, rfl⟩ := path.only_return rfl otherPath
  exact ⟨rfl, rfl⟩

end Grade4.Standing
