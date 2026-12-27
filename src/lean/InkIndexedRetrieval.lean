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
  obtain ⟨replayed, replayedRun, matches⟩ := replay
    (prompted index (recorded second)) (fun site member => samePrompt site (inside site member))
  rw [← correct first index trace returned ran, ← correct second index trace replayed replayedRun,
    matches answerSite (samePrompt answerSite answerLocal)]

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
      · by_contra! reversed
        have upper := Nat.mul_le_mul_left base (Nat.succ_le_of_lt reversed)
        rw [Nat.mul_succ] at upper
        omega
      · by_contra! reversed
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
      have bound := id.isLt
      rw [Nat.pow_succ] at bound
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
    have tail := fun index : Fin length => congrFun equal index.succ
    have tailEq := congrArg Fin.val (ih (funext tail))
    change x.val / 2 = y.val / 2 at tailEq
    apply Fin.ext
    by_cases parity : x.val % 2 = 1
    · have other : y.val % 2 = 1 := by simpa [parity] using head.symm
      omega
    · have other : y.val % 2 ≠ 1 := by simpa [parity] using head.symm
      omega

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

end Ink.Control.IndexedRetrieval
