import InkMachine
import InkOverlap

/-! Acquired control terms and the recognition cases they expose.

Do not extend this machine. It departs from the approved model of a skill and is being replaced. See
`docs/research/results/ink-cognitive-control.md`. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits}

/-- Relative sites of a single read, in grid order. -/
structure Field (limits : Limits) where
  sites : List (Offset limits)
  nonempty : sites ≠ []
  ordered : sites.Pairwise (fun first second =>
    first.val.1 < second.val.1 ∨ (first.val.1 = second.val.1 ∧ first.val.2 < second.val.2))

/-- An observed glyph or explicit blank for each site of a field. -/
abbrev Sample (field : Field limits) :=
  {values : List (Option (Glyph limits)) // values.length = field.sites.length}

/-- The written domain of a branch, ordered to identify maps independently of item order. -/
structure Cases (field : Field limits) where
  samples : List (Sample field)
  ordered : samples.Pairwise (fun first second => first.val < second.val)

abbrev Fact (limits : Limits) := Overlap.Fact (Offset limits) (Option (Glyph limits))
abbrev Observation (limits : Limits) := Overlap.Observation (Offset limits) (Option (Glyph limits))

/-- Read the indicated sites once, retaining blanks as values. -/
def Field.observe (field : Field limits) (board : Board limits) : Sample field :=
  ⟨field.sites.map (sample board), List.length_map _⟩

def Sample.facts {field : Field limits} (values : Sample field) : Observation limits :=
  field.sites.zip values.val

private theorem zip_assignment {roles : List (Offset limits)} {values : List (Option (Glyph limits))}
    (distinct : roles.Nodup) : Overlap.IsAssignment (roles.zip values) := by
  induction roles generalizing values with
  | nil => simp [Overlap.IsAssignment]
  | cons role roles ih =>
    cases values with
    | nil => simp [Overlap.IsAssignment]
    | cons value values =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
      intro fact inFacts seen inSeen sameRole
      simp only [List.zip_cons_cons, List.mem_cons] at inFacts inSeen
      rcases inFacts with rfl | earlier <;> rcases inSeen with rfl | later
      · rfl
      · cases seen with
        | mk site glyph =>
          change role = site at sameRole
          exact (fresh (sameRole.symm ▸ (List.of_mem_zip later).1)).elim
      · cases fact with
        | mk site glyph =>
          change site = role at sameRole
          exact (fresh (sameRole ▸ (List.of_mem_zip earlier).1)).elim
      · exact ih rest fact earlier seen later sameRole

private theorem Field.distinct (field : Field limits) : field.sites.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply field.ordered.imp
  rintro first _ order rfl
  exact order.elim (Int.lt_irrefl _) (fun h => Int.lt_irrefl _ h.2)

/-- A field sample contains evidence and assigns a unique value to each sampled site. -/
theorem Sample.valid {field : Field limits} (values : Sample field) :
    values.facts ≠ [] ∧ Overlap.IsAssignment values.facts := by
  refine ⟨?_, zip_assignment field.distinct⟩
  intro empty
  rcases List.zip_eq_nil_iff.mp empty with sitesEmpty | valuesEmpty
  · exact field.nonempty sitesEmpty
  · apply field.nonempty
    have length := values.property
    simp [valuesEmpty] at length
    exact List.length_eq_zero_iff.mp length.symm

/-- The actual relative site of a primitive sensor. -/
def sensorOffset : Sensor limits → Offset limits
  | .occupied offset | .isGlyph offset _ => offset

/-- The field of an original Ink sensor. -/
def sensorField (sensor : Sensor limits) : Field limits :=
  ⟨[sensorOffset sensor], by simp, by simp⟩

def singletonSample (sensor : Sensor limits) (value : Option (Glyph limits)) :
    Sample (sensorField sensor) :=
  ⟨[value], rfl⟩

/-- The case depends on the actual glyph or blank at the sensor's site. -/
def sensorPasses (sensor : Sensor limits) (value : Option (Glyph limits)) : Bool :=
  match sensor with
  | .occupied _ => value.isSome
  | .isGlyph _ glyph => value == some glyph

theorem sees_eq_sensorPasses (board : Board limits) (sensor : Sensor limits) :
    sees board sensor = sensorPasses sensor (sample board (sensorOffset sensor)) := by
  cases sensor <;> rfl

/-- The single accepted sample of a literal glyph test. -/
def glyphCases (offset : Offset limits) (glyph : Glyph limits) :
    Cases (sensorField (.isGlyph offset glyph)) :=
  ⟨[singletonSample (.isGlyph offset glyph) (some glyph)], by simp⟩

/-- Exact memorized code. Branches are finite partial maps and calls contain their actual prior terms. -/
inductive Term (limits : Limits) where
  | stop
  | decline
  | move (step : UnitStep) (rest : Term limits)
  | inferAt (recollection : Recollection limits) (rest : Term limits)
  | occupied (offset : Offset limits) (rest : Term limits)
  | branch (field : Field limits) (cases : Cases field)
      (arms : {sample // sample ∈ cases.samples} → Term limits)
  | sweep (sensor : Sensor limits) (body rest : Term limits)
  | call (target onSuccess onDecline : Term limits)
  | recall (field : Field limits)

/-- Occupancy has one continuation. A literal glyph test is a single written match. -/
def Term.require : Sensor limits → Term limits → Term limits
  | .occupied offset, rest => .occupied offset rest
  | .isGlyph offset glyph, rest =>
    .branch (sensorField (.isGlyph offset glyph)) (glyphCases offset glyph) (fun _ => rest)

/-- A written branch reads no more sites than one step may use. A literal glyph test is
also available through Ink's primitive instruction set. -/
def BranchAllowed (field : Field limits) (cases : Cases field)
    (arms : {sample // sample ∈ cases.samples} → Term limits) : Prop :=
  field.sites.length ≤ limits.arity ∨
  ∃ offset glyph rest, .branch field cases arms = Term.require (.isGlyph offset glyph) rest

/-- Continue an intact original Ink prefix at its sequential successful return. -/
def Term.splice : Code limits → Term limits → Term limits
  | .stop, suffix => suffix
  | .move step rest, suffix => .move step (splice rest suffix)
  | .inferAt recollection rest, suffix => .inferAt recollection (splice rest suffix)
  | .require sensor rest, suffix => require sensor (splice rest suffix)
  | .sweep sensor body rest, suffix => .sweep sensor (splice body .stop) (splice rest suffix)

/-- Original Ink code uses the same grid, sensors, recollections and sweeps. -/
def Term.ofCode (code : Code limits) : Term limits := splice code .stop

/-- A stored return destination. The board is never saved in a frame. -/
inductive Frame (limits : Limits) where
  | sweep (sensor : Sensor limits) (body rest : Term limits)
  | call (onSuccess onDecline : Term limits)

/-- Structurally comparable commitments made by a read. -/
inductive Consequence (limits : Limits) where
  | enter (term : Term limits)
  | deposit (target : Offset limits) (glyph : Glyph limits) (rest : Term limits)
  | iterate (sensor : Sensor limits) (body rest : Term limits)
  | reply (accepted : Bool)
  | stuck

/-- Resolution for a complete operand tuple is shared with the original Ink rule. -/
def answer (recollection : Recollection limits) (values : List (Glyph limits)) : Option (Glyph limits) :=
  unanimous ((recollection.items.filter fun item => values == item.2).map Prod.fst)

/-- An unconditional write has already resolved the choice of glyph. -/
def enter : Term limits → Consequence limits
  | .stop => .reply true
  | .inferAt recollection rest =>
    if recollection.inputs.isEmpty then
      match answer recollection [] with
      | some glyph => .deposit recollection.target glyph rest
      | none => .enter (.inferAt recollection rest)
    else .enter (.inferAt recollection rest)
  | term => .enter term

/-- The observed site selects continuation on a glyph and a fixed decline on blank. -/
def occupiedCase (rest : Term limits) (value : Option (Glyph limits)) : Consequence limits :=
  if value.isSome then enter rest else .reply false

/-- The choice exposed by a sweep's guard at a single sampled glyph or blank. -/
def sweepCase (sensor : Sensor limits) (body rest : Term limits) (value : Option (Glyph limits)) :
    Consequence limits :=
  if sensorPasses sensor value then .iterate sensor body rest else enter rest

/-- Immediate learned associations at one instruction. Fixed defaults produce no association. -/
def casesAt : Term limits → List (Observation limits × Consequence limits)
  | .occupied offset rest => (List.finRange limits.glyphs).map fun glyph =>
      ([(offset, some glyph)], enter rest)
  | .branch field cases arms => cases.samples.attach.map fun entry =>
      (Sample.facts (field := field) entry.val, enter (arms entry))
  | .sweep sensor body rest => (none :: (List.finRange limits.glyphs).map some).map fun value =>
      ((singletonSample sensor value).facts, sweepCase sensor body rest value)
  | .inferAt recollection rest => if recollection.inputs.isEmpty then [] else
      recollection.items.filterMap fun item => (answer recollection item.2).map fun glyph =>
        (recollection.inputs.zip (item.2.map some), .deposit recollection.target glyph rest)
  | _ => []

/-- Derived learned cues are nonempty partial assignments of actual observations. -/
theorem casesAt_valid {term : Term limits} {cue : Observation limits} {response : Consequence limits}
    (learned : (cue, response) ∈ casesAt term) : cue ≠ [] ∧ Overlap.IsAssignment cue := by
  cases term with
  | occupied offset rest =>
    obtain ⟨glyph, _, equal⟩ := List.mem_map.mp learned
    cases equal
    exact (singletonSample (.occupied offset) (some glyph)).valid
  | branch _ _ _ =>
    obtain ⟨entry, _, equal⟩ := List.mem_map.mp learned
    cases equal
    exact entry.val.valid
  | sweep sensor _ _ =>
    obtain ⟨value, _, equal⟩ := List.mem_map.mp learned
    cases equal
    exact (singletonSample sensor value).valid
  | inferAt recollection rest =>
    simp only [casesAt] at learned
    split at learned
    · simp at learned
    · rename_i hasOperands
      obtain ⟨item, member, result⟩ := List.mem_filterMap.mp learned
      cases reply : answer recollection item.2 with
      | none => simp [reply] at result
      | some glyph =>
        simp only [reply, Option.map_some, Option.some.injEq, Prod.mk.injEq] at result
        obtain ⟨rfl, _⟩ := result
        refine ⟨?_, zip_assignment (List.nodup_cons.mp recollection.distinct).2⟩
        have nonempty : recollection.inputs ≠ [] := by simpa using hasOperands
        intro empty
        rcases List.zip_eq_nil_iff.mp empty with inputsEmpty | valuesEmpty
        · exact nonempty inputsEmpty
        · have length := recollection.cued item member
          simp at valuesEmpty
          simp [valuesEmpty] at length
          exact nonempty (List.length_eq_zero_iff.mp length.symm)
  | _ => simp [casesAt] at learned

/-- Every local instruction, including internal arms and sweep bodies. Call targets are already
separate acquired procedures. -/
def instructions : Term limits → List (Term limits)
  | .move step rest => .move step rest :: instructions rest
  | .inferAt recollection rest => .inferAt recollection rest :: instructions rest
  | .occupied offset rest => .occupied offset rest :: instructions rest
  | .branch field cases arms => .branch field cases arms ::
      cases.samples.attach.flatMap fun entry => instructions (arms entry)
  | .sweep sensor body rest => .sweep sensor body rest :: (instructions body ++ instructions rest)
  | .call target onSuccess onDecline => .call target onSuccess onDecline ::
      (instructions onSuccess ++ instructions onDecline)
  | term => [term]
termination_by structural term => term

/-- Finite mastered terms with at most one standing entry. Membership, not list position,
identifies an acquired term. -/
structure Memory (limits : Limits) where
  procedures : List (Term limits)
  entry : Option (Term limits)

/-- Interference includes all acquired cases, including those at internal locations. -/
def Memory.associations (memory : Memory limits) : List (Observation limits × Consequence limits) :=
  memory.procedures.flatMap fun term => (instructions term).flatMap casesAt

/-- The paid sample must verify every fact of a learned case. -/
def Memory.OpenCases (memory : Memory limits) (field : Field limits) (board : Board limits)
    (response : Consequence limits) : Prop :=
  ∃ term ∈ memory.procedures, ∃ cue, (cue, response) ∈ casesAt term ∧
    Overlap.FullyMatches cue (field.observe board).facts

end Ink.Control
