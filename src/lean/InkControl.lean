import InkMachine
import InkOverlap

/-! Acquired control terms and the recognition cases they expose. -/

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

/-- The written domain of a branch, ordered to identify maps independently of row order. -/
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

/-- Every passing glyph of a primitive requirement is a learned case. -/
def passing : (sensor : Sensor limits) → Cases (sensorField sensor)
  | .isGlyph offset glyph => ⟨[singletonSample (.isGlyph offset glyph) (some glyph)], by simp⟩
  | .occupied offset =>
    ⟨(List.finRange limits.glyphs).map fun glyph => singletonSample (.occupied offset) (some glyph), by
      apply List.Pairwise.map
      · intro left right (less : left.val < right.val)
        exact List.Lex.rel (show some left < some right from less)
      · rw [List.pairwise_iff_getElem]
        intro first second firstBound secondBound less
        simpa [List.getElem_finRange] using less⟩

/-- Expanding a primitive requirement gives precisely the samples its original test accepts. -/
theorem mem_passing (sensor : Sensor limits) (value : Option (Glyph limits)) :
    singletonSample sensor value ∈ (passing sensor).samples ↔ sensorPasses sensor value = true := by
  cases sensor with
  | isGlyph offset glyph => simp [passing, singletonSample, sensorPasses, Subtype.ext_iff]
  | occupied offset =>
    cases value with
    | none => simp [passing, singletonSample, sensorPasses, Subtype.ext_iff]
    | some glyph => simp [passing, singletonSample, sensorPasses, Subtype.ext_iff, List.mem_finRange]

/-- Exact memorized code. Branches are finite partial maps and calls contain their actual prior terms. -/
inductive Term (limits : Limits) where
  | stop
  | decline
  | move (step : UnitStep) (rest : Term limits)
  | inferAt (table : Table limits) (rest : Term limits)
  | branch (field : Field limits) (cases : Cases field)
      (arms : {sample // sample ∈ cases.samples} → Term limits)
  | sweep (sensor : Sensor limits) (body rest : Term limits)
  | call (target onSuccess onDecline : Term limits)
  | recall (field : Field limits)

/-- A primitive requirement is exactly its branch on all passing samples. -/
def Term.require (sensor : Sensor limits) (rest : Term limits) : Term limits :=
  .branch (sensorField sensor) (passing sensor) (fun _ => rest)

/-- The single-binding branches admitted as original Ink requirements. -/
def PrimitiveTest (term : Term limits) : Prop :=
  ∃ sensor rest, term = Term.require sensor rest

/-- Study enforces arity and row bounds, with original primitive tests admitted at their former size. -/
def BranchAllowed (field : Field limits) (cases : Cases field)
    (arms : {sample // sample ∈ cases.samples} → Term limits) : Prop :=
  (field.sites.length ≤ limits.arity ∧ cases.samples.length ≤ limits.rows) ∨
  PrimitiveTest (.branch field cases arms)

/-- Continue an intact original Ink prefix at its sequential successful return. -/
def Term.splice : Code limits → Term limits → Term limits
  | .stop, suffix => suffix
  | .move step rest, suffix => .move step (splice rest suffix)
  | .inferAt table rest, suffix => .inferAt table (splice rest suffix)
  | .require sensor rest, suffix => require sensor (splice rest suffix)
  | .sweep sensor body rest, suffix => .sweep sensor (splice body .stop) (splice rest suffix)

/-- Original Ink code uses the same grid, sensors, tables and sweeps. -/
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
def answer (table : Table limits) (values : List (Glyph limits)) : Option (Glyph limits) :=
  unanimous ((table.rows.filter fun row => values == row.2).map Prod.fst)

/-- An unconditional write has already resolved the choice of glyph. -/
def enter : Term limits → Consequence limits
  | .stop => .reply true
  | .inferAt table rest =>
    if table.inputs.isEmpty then
      match answer table [] with
      | some glyph => .deposit table.target glyph rest
      | none => .enter (.inferAt table rest)
    else .enter (.inferAt table rest)
  | term => .enter term

/-- The choice exposed by a sweep's guard at a single sampled glyph or blank. -/
def sweepCase (sensor : Sensor limits) (body rest : Term limits) (value : Option (Glyph limits)) :
    Consequence limits :=
  if sensorPasses sensor value then .iterate sensor body rest else enter rest

/-- Immediate learned associations at one instruction. Fixed defaults produce no association. -/
def casesAt : Term limits → List (Observation limits × Consequence limits)
  | .branch field cases arms => cases.samples.attach.map fun entry =>
      (Sample.facts (field := field) entry.val, enter (arms entry))
  | .sweep sensor body rest => (none :: (List.finRange limits.glyphs).map some).map fun value =>
      ((singletonSample sensor value).facts, sweepCase sensor body rest value)
  | .inferAt table rest => if table.inputs.isEmpty then [] else
      table.rows.filterMap fun row => (answer table row.2).map fun glyph =>
        (table.inputs.zip (row.2.map some), .deposit table.target glyph rest)
  | _ => []

/-- Derived learned cues are nonempty partial assignments of actual observations. -/
theorem casesAt_valid {term : Term limits} {cue : Observation limits} {response : Consequence limits}
    (learned : (cue, response) ∈ casesAt term) : cue ≠ [] ∧ Overlap.IsAssignment cue := by
  cases term with
  | branch _ _ _ =>
    obtain ⟨entry, _, equal⟩ := List.mem_map.mp learned
    cases equal
    exact entry.val.valid
  | sweep sensor _ _ =>
    obtain ⟨value, _, equal⟩ := List.mem_map.mp learned
    cases equal
    exact (singletonSample sensor value).valid
  | inferAt table rest =>
    simp only [casesAt] at learned
    split at learned
    · simp at learned
    · rename_i hasOperands
      obtain ⟨row, member, result⟩ := List.mem_filterMap.mp learned
      cases reply : answer table row.2 with
      | none => simp [reply] at result
      | some glyph =>
        simp only [reply, Option.map_some, Option.some.injEq, Prod.mk.injEq] at result
        obtain ⟨rfl, _⟩ := result
        refine ⟨?_, zip_assignment (List.nodup_cons.mp table.distinct).2⟩
        have nonempty : table.inputs ≠ [] := by simpa using hasOperands
        intro empty
        rcases List.zip_eq_nil_iff.mp empty with inputsEmpty | valuesEmpty
        · exact nonempty inputsEmpty
        · have length := table.proper.2 row member
          simp at valuesEmpty
          simp [valuesEmpty] at length
          exact nonempty (List.length_eq_zero_iff.mp length.symm)
  | _ => simp [casesAt] at learned

/-- Every local instruction, including internal arms and sweep bodies. Call targets are already
separate acquired procedures. -/
def instructions : Term limits → List (Term limits)
  | .move step rest => .move step rest :: instructions rest
  | .inferAt table rest => .inferAt table rest :: instructions rest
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

/-- Active and suspended values share one fixed address alphabet. -/
inductive Address (limits : Limits) where
  | active (value : Consequence limits)
  | suspended (value : Frame limits)

private theorem term_is_instruction (term : Term limits) : term ∈ instructions term := by
  cases term <;> simp [instructions]

/-- A response uses an active address and, when it enters an iteration, a return address. -/
def responseAddresses (value : Consequence limits) : List (Address limits) :=
  match value with
  | .stuck => []
  | .iterate sensor body rest => [.active (enter body), .suspended (.sweep sensor body rest)]
  | other => [.active other]

@[simp] theorem responseAddresses_enter (term : Term limits) :
    responseAddresses (enter term) = [.active (enter term)] := by
  cases term <;> try rfl
  next table rest =>
    simp only [enter]
    split
    · split <;> rfl
    · rfl

/-- The addresses used by an instruction and its immediate dispatches. -/
noncomputable def addressesAt (term : Term limits) : List (Address limits) := by
  classical
  exact responseAddresses (enter term) ++
    ((casesAt term).flatMap fun entry => responseAddresses entry.2) ++
    (match term with
      | .decline => [.active (.reply false)]
      | .branch field cases _ =>
        if ∃ missing : Sample field, missing ∉ cases.samples then [.active (.reply false)] else []
      | .sweep _ _ _ => [.active (.reply false)]
      | .call target onSuccess onDecline => [.active (enter target), .suspended (.call onSuccess onDecline)]
      | _ => [])

/-- The address space is derived from acquired code, never from a list of user-supplied names. -/
noncomputable def Memory.addresses (memory : Memory limits) : List (Address limits) :=
  memory.procedures.flatMap fun term => (instructions term).flatMap addressesAt

/-- Starting a mastered term uses a value in the common address space. -/
theorem Memory.enter_addresses {memory : Memory limits} {term : Term limits}
    (mastered : term ∈ memory.procedures) {value : Address limits}
    (entered : value ∈ responseAddresses (enter term)) : value ∈ memory.addresses := by
  refine List.mem_flatMap.mpr ⟨term, mastered, List.mem_flatMap.mpr ⟨term, term_is_instruction term, ?_⟩⟩
  exact List.mem_append_left _ (List.mem_append_left _ entered)

/-- Recall cannot enter a response calling for an address outside the acquired address space. -/
theorem Memory.OpenCases.addresses {memory : Memory limits} {field : Field limits} {board : Board limits}
    {response : Consequence limits} (recalled : memory.OpenCases field board response)
    {value : Address limits} (needed : value ∈ responseAddresses response) : value ∈ memory.addresses := by
  obtain ⟨term, mastered, cue, learned, _⟩ := recalled
  refine List.mem_flatMap.mpr ⟨term, mastered, List.mem_flatMap.mpr ⟨term, term_is_instruction term, ?_⟩⟩
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(cue, response), learned, needed⟩))

/-- The single-slot values required by the acquired terms can be assigned distinct addresses. -/
def Fits (capacity : Nat) (memory : Memory limits) : Prop :=
  ∃ encode : {value // value ∈ memory.addresses} → Fin capacity, Function.Injective encode

end Ink.Control
