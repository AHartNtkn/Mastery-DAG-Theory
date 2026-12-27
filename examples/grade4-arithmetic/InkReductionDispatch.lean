import InkReductionFerry

/-! Correctness for the finite digit dispatch used by worksheet ferries. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (repeat_step repeat_stop)

/-- A dispatch list visits its candidate digits in order. A candidate can handle
consecutive matching cells before leaving the cursor on the next one. -/
def dispatch (source : Offset limits) (transport : Digit → Code limits) : List Digit → Code limits
  | [] => .stop
  | d :: ds => .sweep (.isGlyph source (digitGlyph d)) (transport d) (dispatch source transport ds)

private theorem digitGlyph_injective {a b : Digit} (same : digitGlyph a = digitGlyph b) : a = b :=
  Fin.ext (congrArg (fun g : Glyph limits => g.val) same)

/-- A dispatch consumes a suffix-complement prefix of the visible digit row.
If the starting digit occurs among its candidates, the prefix is nonempty. -/
theorem dispatch_runs (source : Offset limits) (transport : Digit → Code limits)
    (invariant : List Digit → Board limits → Prop)
    (visible : ∀ ds b, invariant ds b → sample b source = ds.head?.map digitGlyph)
    (step : ∀ d ds b, invariant (d :: ds) b →
      ∃ out actions, Runs (transport d) b (out,true) actions ∧ invariant ds out)
    (candidates remaining : List Digit) (input : Board limits) (start : invariant remaining input) :
    ∃ out actions rest, Runs (dispatch source transport candidates) input (out,true) actions ∧
      invariant rest out ∧ rest <:+ remaining ∧
      (∀ d, remaining.head? = some d → d ∈ candidates → rest.length < remaining.length) := by
  induction candidates generalizing remaining input with
  | nil => exact ⟨input, [], remaining, ⟨1, [], rfl⟩, start, ⟨[],rfl⟩, fun d _ h => by simp at h⟩
  | cons candidate candidates ih =>
    have one (digits : List Digit) (ins : Board limits) (valid : invariant digits ins) :
        ∃ mid actions rest,
          Runs (.sweep (.isGlyph source (digitGlyph candidate)) (transport candidate) .stop)
            ins (mid,true) actions ∧ invariant rest mid ∧ rest <:+ digits ∧
            (digits.head? = some candidate → rest.length < digits.length) := by
      induction digits generalizing ins with
      | nil =>
        have off : sees ins (.isGlyph source (digitGlyph candidate)) = false := by
          simp [sees, visible [] ins valid]
        obtain ⟨acts, ran⟩ := repeat_stop _ _ ins off
        exact ⟨ins, acts, [], ran, valid, ⟨[],rfl⟩, by simp⟩
      | cons digit ds loopIH =>
        by_cases same : digit = candidate
        · subst digit
          have entered : sees ins (.isGlyph source (digitGlyph candidate)) = true := by
            simp [sees, visible (candidate :: ds) ins valid]
          obtain ⟨mid, front, ranFront, resumed⟩ := step candidate ds ins valid
          obtain ⟨output, tail, rest, ranTail, good, suffix, _⟩ := loopIH mid resumed
          obtain ⟨actions, ran⟩ := repeat_step _ _ entered ⟨front,ranFront⟩ ⟨tail,ranTail⟩
          have leLength := suffix.length_le
          exact ⟨output, actions, rest, ran, good, suffix.trans ⟨[candidate],rfl⟩, by simp; omega⟩
        · have glyphs : digitGlyph digit ≠ digitGlyph candidate := fun eq => same (digitGlyph_injective eq)
          have off : sees ins (.isGlyph source (digitGlyph candidate)) = false := by
            simp [sees, visible (digit :: ds) ins valid, glyphs]
          obtain ⟨acts, ran⟩ := repeat_stop _ _ ins off
          exact ⟨ins, acts, digit :: ds, ran, valid, ⟨[],rfl⟩, by simp [same]⟩
    obtain ⟨mid, front, rest, ranFront, resumed, shorter, firstProgress⟩ :=
      one remaining input start
    obtain ⟨out, tail, left, ranTail, endState, shorter', tailProgress⟩ := ih rest mid resumed
    obtain ⟨actions, ran⟩ := runs_then ⟨front,ranFront⟩ ⟨tail,ranTail⟩
    refine ⟨out, actions, left, ran, endState, shorter'.trans shorter, ?_⟩
    intro d first mem
    have le₁ := shorter.length_le
    have le₂ := shorter'.length_le
    rcases List.mem_cons.mp mem with eq | found
    · subst d
      have progress := firstProgress first
      omega
    · by_cases smaller : rest.length < remaining.length
      · omega
      · have equal : rest.length = remaining.length := by omega
        have same : rest = remaining := by
          obtain ⟨extra, h⟩ := shorter
          have empty : extra.length = 0 := by
            have lens := congrArg List.length h
            simp at lens
            omega
          simpa [List.length_eq_zero_iff.mp empty] using h
        have progress := tailProgress d (same.symm ▸ first) found
        omega

/-- A complete digit dispatch consumes the whole row. -/
theorem forDigits_runs (source : Offset limits) (transport : Digit → Code limits)
    (invariant : List Digit → Board limits → Prop)
    (visible : ∀ ds b, invariant ds b → sample b source = ds.head?.map digitGlyph)
    (step : ∀ d ds b, invariant (d :: ds) b →
      ∃ out actions, Runs (transport d) b (out,true) actions ∧ invariant ds out)
    (remaining : List Digit) (input : Board limits) (start : invariant remaining input) :
    ∃ out actions, Runs (forDigits source transport) input (out,true) actions ∧ invariant [] out := by
  let candidates := (List.finRange 10).reverse
  have shape : forDigits source transport = .sweep (.occupied source) (dispatch source transport candidates) .stop := by
    congr 1
  rw [shape]
  cases remaining with
  | nil =>
    have off : sees input (.occupied source) = false := by simp [sees, visible [] input start]
    obtain ⟨actions, ran⟩ := repeat_stop _ _ input off
    exact ⟨input, actions, ran, start⟩
  | cons digit tail =>
    have entered : sees input (.occupied source) = true := by simp [sees, visible (digit :: tail) input start]
    obtain ⟨mid, front, rest, ranFront, resumed, _, shrinks⟩ :=
      dispatch_runs source transport invariant visible step candidates (digit :: tail) input start
    have short : rest.length < (digit :: tail).length :=
      shrinks digit (by simp) (by simp [candidates])
    obtain ⟨out, actions, later, finished⟩ :=
      forDigits_runs source transport invariant visible step rest mid resumed
    rw [shape] at later
    obtain ⟨total, ran⟩ := repeat_step _ _ entered ⟨front,ranFront⟩ ⟨actions,later⟩
    exact ⟨out, total, ran, finished⟩
termination_by remaining.length

/-- Use an index into a fixed operand as the invariant for a digit dispatch. -/
theorem forDigits_indexed_runs (source : Offset limits) (transport : Digit → Code limits)
    (digits : List Digit) (state : Nat → Board limits → Prop)
    (visible : ∀ n ≤ digits.length, ∀ board, state n board →
      sample board source = digits[n]?.map digitGlyph)
    (step : ∀ n (inside : n < digits.length), ∀ board, state n board →
      ∃ out actions, Runs (transport digits[n]) board (out,true) actions ∧ state (n+1) out)
    (input : Board limits) (start : state 0 input) :
    ∃ out actions, Runs (forDigits source transport) input (out,true) actions ∧
      state digits.length out := by
  let invariant (remaining : List Digit) (board : Board limits) :=
    ∃ n ≤ digits.length, remaining = digits.drop n ∧ state n board
  have row (remaining : List Digit) (board : Board limits) (ready : invariant remaining board) :
      sample board source = remaining.head?.map digitGlyph := by
    obtain ⟨n, bound, rfl, current⟩ := ready
    rw [visible n bound board current]
    simp [List.head?_eq_getElem?]
  have move (digit : Digit) (tail : List Digit) (board : Board limits)
      (ready : invariant (digit::tail) board) :
      ∃ out actions, Runs (transport digit) board (out,true) actions ∧ invariant tail out := by
    obtain ⟨n, bound, remaining, current⟩ := ready
    have inside : n < digits.length := by
      by_cases lt : n < digits.length
      · exact lt
      · rw [List.drop_eq_nil_of_le (by omega)] at remaining
        contradiction
    have first : digit = digits[n] := by
      have reads := congrArg (fun ds : List Digit => ds[0]?) remaining
      simpa [List.getElem?_drop,List.getElem?_eq_getElem inside] using reads
    have rest : tail = digits.drop (n+1) := by
      have drops := congrArg (List.drop 1) remaining
      simpa [List.drop_drop] using drops
    obtain ⟨out,actions,ran,next⟩ := step n inside board current
    exact ⟨out,actions,first ▸ ran,⟨n+1,by omega,rest,next⟩⟩
  obtain ⟨out, actions, ran, n, bound, completed, arrived⟩ :=
    forDigits_runs source transport invariant row move digits input
      ⟨0,Nat.zero_le _,by simp,start⟩
  have equal : n = digits.length := by
    have len := congrArg List.length completed
    simp at len
    omega
  exact ⟨out,actions,ran,by simpa [equal] using arrived⟩

end Grade4.InkReduction
