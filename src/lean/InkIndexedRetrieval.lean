import InkObservation

/-! Local indexed retrieval from actual recorded boards. -/
set_option autoImplicit false

namespace Ink.Control.IndexedRetrieval

variable {limits : Limits}

/-- Two boards agree at each cursor-relative site in the window. -/
def Agrees (window : Site → Prop) (first second : Board limits) : Prop :=
  ∀ site, window site → first.ink (shift first.pos site) = second.ink (shift second.pos site)

/-- Recording a string before the index arrives must leave distinct window
configurations whenever a common index can be read by local replay.
The prompt delivery premise requires agreement after a common physical prompt
whenever the actual recorded boards already agree on the window. -/
theorem recorded_windows_separate {length : Nat} {window : Site → Prop}
    (recorded : (Fin length → Bool) → Board limits)
    (memory : Memory limits)
    (prompted : Fin length → Board limits → Board limits)
    (answerSite : Site)
    (read : Option (Glyph limits) → Bool)
    (answerLocal : window answerSite)
    (promptLocal : ∀ index first second, Agrees window first second →
      Agrees window (prompted index first) (prompted index second))
    (finishes : ∀ bits index, ∃ trace returned,
      Submitted memory (prompted index (recorded bits)) trace returned)
    (correct : ∀ bits index trace returned,
      Submitted memory (prompted index (recorded bits)) trace returned →
      read (returned.ink (shift (prompted index (recorded bits)).pos answerSite)) = bits index)
    (localReplay : ∀ bits index trace returned,
      Submitted memory (prompted index (recorded bits)) trace returned →
      ∃ support : List Site, (∀ site ∈ support, window site) ∧
        ∀ other : Board limits,
          (∀ site ∈ support, (prompted index (recorded bits)).ink
            (shift (prompted index (recorded bits)).pos site) = other.ink (shift other.pos site)) →
          ∃ replayed, Submitted memory other trace replayed ∧
            (∀ site, (prompted index (recorded bits)).ink
              (shift (prompted index (recorded bits)).pos site) = other.ink (shift other.pos site) →
              returned.ink (shift (prompted index (recorded bits)).pos site) =
                replayed.ink (shift other.pos site))) :
    ∀ first second, Agrees window (recorded first) (recorded second) → first = second := by
  intro first second same
  funext index
  have samePrompt := promptLocal index _ _ same
  obtain ⟨trace, returned, ran⟩ := finishes first index
  obtain ⟨support, inside, replay⟩ := localReplay first index trace returned ran
  obtain ⟨replayed, replayedRun, sameInk⟩ := replay
    (prompted index (recorded second)) (fun site member => samePrompt site (inside site member))
  rw [← correct first index trace returned ran, ← correct second index trace replayed replayedRun,
    sameInk answerSite (samePrompt answerSite answerLocal)]

/-- The radix code of a finite word, with the first symbol in the low digits. -/
def radix (base : Nat) : (length : Nat) → (Fin length → Fin base) → Fin (base ^ length)
  | 0, _ => ⟨0, by simp⟩
  | length + 1, word =>
    let higher := radix base length (fun index => word index.succ)
    ⟨(word 0).val + base * higher.val, by
      have upper := Nat.mul_le_mul_left base (Nat.succ_le_of_lt higher.isLt)
      rw [Nat.mul_succ] at upper
      rw [Nat.pow_succ, Nat.mul_comm (base ^ length)]
      have lower := (word 0).isLt
      omega⟩

/-- The radix code uniquely identifies the word. -/
theorem radix_injective (base length : Nat) :
    Function.Injective (radix base length) := by
  induction length with
  | zero =>
    intro first second _
    funext index
    exact Fin.elim0 index
  | succ length ih =>
    intro first second same
    let highFirst := radix base length (fun index => first index.succ)
    let highSecond := radix base length (fun index => second index.succ)
    have numeric : (first 0).val + base * highFirst.val =
        (second 0).val + base * highSecond.val := congrArg Fin.val same
    have firstBound := (first 0).isLt
    have secondBound := (second 0).isLt
    have highEq : highFirst.val = highSecond.val := by
      apply Nat.le_antisymm
      · by_cases ordered : highFirst.val ≤ highSecond.val
        · exact ordered
        have reversed : highSecond.val < highFirst.val := by omega
        have upper := Nat.mul_le_mul_left base (Nat.succ_le_of_lt reversed)
        rw [Nat.mul_succ] at upper
        omega
      · by_cases ordered : highSecond.val ≤ highFirst.val
        · exact ordered
        have reversed : highFirst.val < highSecond.val := by omega
        have upper := Nat.mul_le_mul_left base (Nat.succ_le_of_lt reversed)
        rw [Nat.mul_succ] at upper
        omega
    have tailEq := ih (Fin.ext highEq)
    have headEq : first 0 = second 0 := by
      apply Fin.ext
      rw [highEq] at numeric
      omega
    funext index
    refine Fin.cases headEq (fun later => congrFun tailEq later) index

private theorem fin_le_of_injective {small large : Nat}
    (embed : Fin small → Fin large) (injective : Function.Injective embed) : small ≤ large := by
  induction small generalizing large with
  | zero => exact Nat.zero_le _
  | succ small ih =>
    cases large with
    | zero => exact Fin.elim0 (embed 0)
    | succ large =>
      let pivot := (embed 0).val
      have avoids (index : Fin small) : (embed index.succ).val ≠ pivot := by
        intro equal
        have same := injective (Fin.ext equal)
        have value := congrArg Fin.val same
        simp at value
      let remove (index : Fin small) : Fin large :=
        let value := (embed index.succ).val
        ⟨if value < pivot then value else value - 1, by
          have bounded := (embed index.succ).isLt
          have pivotBound := (embed 0).isLt
          have different := avoids index
          change pivot < large + 1 at pivotBound
          split <;> omega⟩
      have remaining : Function.Injective remove := by
        intro first second equal
        have codes := congrArg Fin.val equal
        change (if (embed first.succ).val < pivot then (embed first.succ).val
          else (embed first.succ).val - 1) =
          (if (embed second.succ).val < pivot then (embed second.succ).val
          else (embed second.succ).val - 1) at codes
        have firstAway := avoids first
        have secondAway := avoids second
        have value : (embed first.succ).val = (embed second.succ).val := by
          split at codes <;> split at codes <;> omega
        have same := injective (Fin.ext value)
        exact Fin.ext (by simpa using congrArg Fin.val same)
      exact Nat.succ_le_succ (ih remove remaining)

/-- The bits of a binary index, in low-to-high order. -/
def bits : (length : Nat) → Fin (2 ^ length) → Fin length → Bool
  | 0, _, index => Fin.elim0 index
  | length + 1, id, index =>
    Fin.cases (id.val % 2 == 1) (bits length ⟨id.val / 2, by
      have bound : id.val < 2 ^ length * 2 :=
        calc
          id.val < 2 ^ (length + 1) := id.isLt
          _ = 2 ^ length * 2 := Nat.pow_succ _ _
      omega⟩) index

theorem bits_injective (length : Nat) : Function.Injective (bits length) := by
  induction length with
  | zero =>
    intro x y _
    exact Fin.ext (by have hx := x.isLt; have hy := y.isLt; simp at hx hy; omega)
  | succ length ih =>
    intro x y equal
    have head := congrFun equal 0
    change (x.val % 2 == 1) = (y.val % 2 == 1) at head
    have xBound : x.val / 2 < 2 ^ length := by
      have bound : x.val < 2 ^ length * 2 :=
        calc
          x.val < 2 ^ (length + 1) := x.isLt
          _ = 2 ^ length * 2 := Nat.pow_succ _ _
      omega
    have yBound : y.val / 2 < 2 ^ length := by
      have bound : y.val < 2 ^ length * 2 :=
        calc
          y.val < 2 ^ (length + 1) := y.isLt
          _ = 2 ^ length * 2 := Nat.pow_succ _ _
      omega
    have tails : bits length ⟨x.val / 2, xBound⟩ = bits length ⟨y.val / 2, yBound⟩ :=
      funext (fun index => congrFun equal index.succ)
    have tailEq : x.val / 2 = y.val / 2 := congrArg Fin.val (ih tails)
    apply Fin.ext
    by_cases parity : x.val % 2 = 1
    · have other : y.val % 2 = 1 := by simpa [parity] using head.symm
      omega
    · have xEven : x.val % 2 = 0 := by omega
      by_cases other : y.val % 2 = 1
      · simp [xEven, other] at head
      · omega

/-- A faithful encoding of all local windows as fixed-length words must
reserve at least one configuration for each recorded bit string. -/
theorem capacity_bound {length cells glyphs : Nat} {window : Site → Prop}
    (recorded : (Fin length → Bool) → Board limits)
    (configuration : Board limits → Fin cells → Fin glyphs)
    (adequate : ∀ first second, configuration first = configuration second → Agrees window first second)
    (required : ∀ first second, Agrees window (recorded first) (recorded second) → first = second) :
    2 ^ length ≤ glyphs ^ cells := by
  apply fin_le_of_injective (fun id => radix glyphs cells (configuration (recorded (bits length id))))
  intro first second equal
  exact bits_injective length (required _ _ (adequate _ _ (radix_injective glyphs cells equal)))

private def squareCoordinates (radius : Nat) (site : {site : Site // InSquare radius site}) :
    Fin 2 → Fin (2 * radius + 1) :=
  Fin.cases
    ⟨(site.val.1 + radius).toNat, by have bounds := site.property; unfold InSquare at bounds; omega⟩
    (fun _ =>
      ⟨(site.val.2 + radius).toNat, by have bounds := site.property; unfold InSquare at bounds; omega⟩)

private theorem squareCoordinates_injective (radius : Nat) :
    Function.Injective (squareCoordinates radius) := by
  intro first second equal
  have x := congrArg Fin.val (congrFun equal 0)
  have y := congrArg Fin.val (congrFun equal 1)
  change (first.val.1 + radius).toNat = (second.val.1 + radius).toNat at x
  change (first.val.2 + radius).toNat = (second.val.2 + radius).toNat at y
  have firstBounds := first.property
  have secondBounds := second.property
  unfold InSquare at firstBounds secondBounds
  exact Subtype.ext (Prod.ext (by omega) (by omega))

private def squareIndex (radius : Nat) (site : {site : Site // InSquare radius site}) :
    Fin ((2 * radius + 1) ^ 2) :=
  radix (2 * radius + 1) 2 (squareCoordinates radius site)

private theorem squareIndex_injective (radius : Nat) :
    Function.Injective (squareIndex radius) :=
  fun _ _ equal => squareCoordinates_injective radius (radix_injective _ _ equal)

private def cellCode : Option (Glyph limits) → Fin (limits.glyphs + 1)
  | none => 0
  | some glyph => glyph.succ

private theorem cellCode_injective : Function.Injective (cellCode (limits := limits)) := by
  intro first second equal
  cases first <;> cases second <;> simp [cellCode, Fin.ext_iff] at equal ⊢ <;> omega

open Classical in
private noncomputable def windowCode (radius : Nat) (board : Board limits)
    (index : Fin ((2 * radius + 1) ^ 2)) : Fin (limits.glyphs + 1) :=
  if occupied : ∃ site, squareIndex radius site = index then
    cellCode (board.ink (shift board.pos (Classical.choose occupied).val))
  else 0

private theorem windowCode_read (radius : Nat) (board : Board limits)
    (site : {site : Site // InSquare radius site}) :
    windowCode radius board (squareIndex radius site) =
      cellCode (board.ink (shift board.pos site.val)) := by
  unfold windowCode
  rw [dite_eq_left ⟨site, rfl⟩]
  rw [squareIndex_injective radius (Classical.choose_spec (show ∃ other, squareIndex radius other =
    squareIndex radius site from ⟨site, rfl⟩))]

private theorem windowCode_adequate (radius : Nat) {first second : Board limits}
    (equal : windowCode radius first = windowCode radius second) :
    Agrees (InSquare radius) first second := by
  intro site inside
  have readEq := congrFun equal (squareIndex radius ⟨site, inside⟩)
  rw [windowCode_read, windowCode_read] at readEq
  exact cellCode_injective readEq

/-- A public index signal writes prescribed relative cells; it can leave a
cell alone or supply a blank or glyph. It leaves the actual cursor in place. -/
def withSignal (signal : Site → Option (Option (Glyph limits))) (board : Board limits) :
    Board limits :=
  { board with ink := fun site =>
    match signal (site.1 - board.pos.1, site.2 - board.pos.2) with
    | none => board.ink site
    | some cell => cell }

private theorem withSignal_agrees {window : Site → Prop}
    (signal : Site → Option (Option (Glyph limits))) {first second : Board limits}
    (same : Agrees window first second) : Agrees window (withSignal signal first) (withSignal signal second) := by
  intro site inside
  have cellFirst : (shift first.pos site).1 - first.pos.1 = site.1 := by unfold shift; omega
  have rowFirst : (shift first.pos site).2 - first.pos.2 = site.2 := by unfold shift; omega
  have cellSecond : (shift second.pos site).1 - second.pos.1 = site.1 := by unfold shift; omega
  have rowSecond : (shift second.pos site).2 - second.pos.2 = site.2 := by unfold shift; omega
  simp only [withSignal, cellFirst, rowFirst, cellSecond, rowSecond, same site inside] <;> rfl

/-- An index supplied by a common relative signal and a retrieval run bounded
by physical ticks can distinguish at most the contents of its reachable square.
The answer cell is relative to the retrieval entry cursor. The alphabet includes
one additional value for blank. -/
theorem square_capacity {length ticks : Nat}
    (memory : Memory limits)
    (recorded : (Fin length → Bool) → Board limits)
    (signal : Fin length → Site → Option (Option (Glyph limits)))
    (answerSite : Site) (read : Option (Glyph limits) → Bool)
    (answerLocal : InSquare (ticks + limits.radius) answerSite)
    (finishes : ∀ bits index, ∃ trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned)
    (correct : ∀ bits index trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned →
      read (returned.ink (shift (recorded bits).pos answerSite)) = bits index)
    (budget : ∀ bits index trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned →
      (trace.map Interval.ticks).sum ≤ ticks) :
    2 ^ length ≤ (limits.glyphs + 1) ^ ((2 * (ticks + limits.radius) + 1) ^ 2) := by
  apply capacity_bound recorded (windowCode (ticks + limits.radius))
  · intro first second equal
    exact windowCode_adequate _ equal
  apply recorded_windows_separate recorded memory
    (fun index => withSignal (signal index)) answerSite read answerLocal
    (fun index _ _ same => withSignal_agrees (signal index) same) finishes correct
  intro bits index trace returned ran
  obtain ⟨sites, localSupport, _, _, replay⟩ := ran.replay_square
  refine ⟨sites, ?_, ?_⟩
  · intro site member
    have bound := localSupport site member
    have cost := budget bits index trace returned ran
    unfold InSquare at bound ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro other agreement
    obtain ⟨replayed, replayedRun, _, sameInk⟩ := replay other agreement
    exact ⟨replayed, replayedRun, sameInk⟩

/-- Indexed retrieval from actual cursor-confined submissions. Every cursor
prefix may lie within a much smaller square than the total execution time would
allow. The answer is read at the same local offset from each final cursor. -/
theorem square_capacity_of_displacement {length radius : Nat}
    (memory : Memory limits)
    (recorded : (Fin length → Bool) → Board limits)
    (signal : Fin length → Site → Option (Option (Glyph limits)))
    (answerOffset : Offset limits) (read : Option (Glyph limits) → Bool)
    (finishes : ∀ bits index, ∃ trace returned,
      ConfinedSubmission memory (withSignal (signal index) (recorded bits)) trace returned radius)
    (correct : ∀ bits index trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned →
      read (returned.ink (shift returned.pos answerOffset.val)) = bits index) :
    2 ^ length ≤ (limits.glyphs + 1) ^ ((2 * (radius + limits.radius) + 1) ^ 2) := by
  apply capacity_bound recorded (windowCode (radius + limits.radius))
  · intro first second equal
    exact windowCode_adequate _ equal
  intro first second same
  funext index
  obtain ⟨trace, returned, ran⟩ := finishes first index
  obtain ⟨replayed, replayedRun, sameInk⟩ :=
    ran.replay_final_read answerOffset (withSignal_agrees (signal index) same)
  rw [← correct first index trace returned ran.submitted,
    ← correct second index trace replayed replayedRun, sameInk]

/-- The final-cursor readout bound also follows from a physical tick budget. -/
theorem square_capacity_final_ticks {length ticks : Nat}
    (memory : Memory limits)
    (recorded : (Fin length → Bool) → Board limits)
    (signal : Fin length → Site → Option (Option (Glyph limits)))
    (answerOffset : Offset limits) (read : Option (Glyph limits) → Bool)
    (finishes : ∀ bits index, ∃ trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned)
    (correct : ∀ bits index trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned →
      read (returned.ink (shift returned.pos answerOffset.val)) = bits index)
    (budget : ∀ bits index trace returned,
      Submitted memory (withSignal (signal index) (recorded bits)) trace returned →
      (trace.map Interval.ticks).sum ≤ ticks) :
    2 ^ length ≤ (limits.glyphs + 1) ^ ((2 * (ticks + limits.radius) + 1) ^ 2) := by
  apply square_capacity_of_displacement memory recorded signal answerOffset read _ correct
  intro bits index
  obtain ⟨trace, returned, ran⟩ := finishes bits index
  exact ⟨trace, returned, ran.confined_of_ticks_le (budget bits index trace returned ran)⟩

end Ink.Control.IndexedRetrieval
