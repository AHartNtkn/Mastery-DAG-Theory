import TaskContract

/-! Task correctness and capability controls for concrete ports. -/

namespace Contracts.Controls

private def identityPort {Input Output : Type} (task : Task Input Output) : Port task Input Output := ⟨id, id⟩

private def singleton : Task Unit Nat :=
  ⟨⟨()⟩, fun _ o => o = 1, fun _ => ⟨1, rfl⟩⟩

private def unwritable : Port singleton Unit Unit := ⟨id, fun _ => (0 : Nat)⟩

/-- A total abstract task can require an answer outside the readout range. -/
theorem abstract_answer_not_writable :
    (∀ input, ∃ output, singleton.accepts input output) ∧ ¬ ∃ solver : Unit → Unit,
      ∀ input, singleton.accepts input (unwritable.readout (solver (unwritable.display input))) := by
  refine ⟨singleton.total, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (fibres unwritable).mp h ()
  have impossible : (0 : Nat) = 1 := hy () rfl
  contradiction

/-- The three inputs and outputs of the collapsed display control. -/
inductive Color | red | blue | green

private def colors : Color → Color → Prop
  | .red, o => o = .red ∨ o = .blue
  | .blue, o => o = .blue ∨ o = .green
  | .green, o => o = .red ∨ o = .green

private def colorTask : Task Color Color where
  inhabited := ⟨.red⟩
  accepts := colors
  total
    | .red => ⟨.red,.inl rfl⟩
    | .blue => ⟨.blue,.inl rfl⟩
    | .green => ⟨.green,.inr rfl⟩

private def collapsed : Port colorTask Unit Color := ⟨fun _ => (), id⟩

/-- Every pair of color inputs shares an accepted output. -/
theorem colors_pairwise : ∀ first second, ∃ output, colors first output ∧ colors second output := by
  intro first second
  cases first <;> cases second <;>
    first | (refine ⟨.red,?_⟩; simp [colors]; done)
          | (refine ⟨.blue,?_⟩; simp [colors]; done)
          | (refine ⟨.green,?_⟩; simp [colors]; done)

/-- No output satisfies the full three-input display fibre. -/
theorem collapsed_impossible : ¬ ∃ solver : Unit → Color, ∀ input, colors input (solver ()) := by
  intro h
  obtain ⟨o, okay⟩ := (fibres collapsed).mp h ()
  have red := okay .red rfl
  have blue := okay .blue rfl
  have green := okay .green rfl
  cases o <;> simp_all [collapsed, colorTask, colors]

private def addition : Task (Nat × Nat) Nat :=
  ⟨⟨(0, 0)⟩, fun i o => o = i.1 + i.2, fun i => ⟨i.1+i.2, rfl⟩⟩

private def omitAddend : Port addition Nat Nat := ⟨Prod.fst, id⟩

/-- A display that omits the second addend admits no addition solver. -/
theorem omitted_addend_impossible : ¬ ∃ solve : Nat → Nat, ∀ first second, solve first = first+second := by
  intro h
  have solver : ∃ solve : Nat → Nat,
      ∀ input, addition.accepts input (omitAddend.readout (solve (omitAddend.display input))) :=
    ⟨h.choose, fun input => h.choose_spec input.1 input.2⟩
  obtain ⟨submission, okay⟩ := (fibres omitAddend).mp solver (0 : Nat)
  have h0 : Eq (α := Nat) (omitAddend.readout submission) 0 := okay ((0, 0) : Nat × Nat) rfl
  have h1 : Eq (α := Nat) (omitAddend.readout submission) 1 := okay ((0, 1) : Nat × Nat) rfl
  omega

namespace BijectionGap

/-- A word of fixed length with independently observable bit positions. -/
abbrev Bits (length : Nat) := Fin length → Bool

/-- Exclusive-or of all the bits in a word. -/
def parity : {length : Nat} → Bits length → Bool
  | 0, _ => false
  | length+1, word => Bool.xor (word 0) (parity (fun index : Fin length => word index.succ))

variable {length : Nat}

/-- Replace the first bit with parity and retain the remaining coordinates. -/
def scramble (word : Bits (length+1)) : Bits (length+1) :=
  Fin.cases (parity word) (fun index => word index.succ)

/-- The scrambled display has parity equal to the original first bit. -/
theorem parity_scramble (word : Bits (length+1)) : parity (scramble word) = word 0 := by
  change Bool.xor (parity word) (parity (fun index : Fin length => word index.succ)) = word 0
  rw [parity]
  cases word 0 <;> cases parity (fun index : Fin length => word index.succ) <;> rfl

/-- Applying the display scrambling twice recovers the original word. -/
theorem scramble_involutive (word : Bits (length+1)) : scramble (scramble word) = word := by
  funext input
  induction input using Fin.cases with
  | zero => exact parity_scramble word
  | succ position => rfl

/-- Flipping a single bit flips the parity and leaves all other bits fixed. -/
theorem parity_sensitive (word : Bits length) (position : Fin length) :
    ∃ other : Bits length, (∀ input, input ≠ position → other input = word input) ∧ parity other = !parity word := by
  induction length with
  | zero => exact position.elim0
  | succ length ih =>
    induction position using Fin.cases with
    | zero =>
      refine ⟨Fin.cases (!word 0) (fun index => word index.succ), ?_, ?_⟩
      · intro input neq
        induction input using Fin.cases with
        | zero => exact (neq rfl).elim
        | succ input => rfl
      · simp only [parity, Fin.cases_zero, Fin.cases_succ]
        cases word 0 <;> cases parity (fun index : Fin length => word index.succ) <;> rfl
    | succ position =>
      obtain ⟨tail, same, flip⟩ := ih (fun index => word index.succ) position
      refine ⟨Fin.cases (word 0) tail, ?_, ?_⟩
      · intro input neq
        induction input using Fin.cases with
        | zero => rfl
        | succ input => exact same input (fun eq => neq (congrArg Fin.succ eq))
      · simp only [parity, Fin.cases_zero, Fin.cases_succ, flip]
        cases word 0 <;> cases parity (fun index : Fin length => word index.succ) <;> rfl

/-- Read the first coordinate of a fixed-length nonempty bit word. -/
def firstBit (length : Nat) : Task (Bits (length+1)) Bool :=
  ⟨⟨fun _ => false⟩, fun input o => o = input 0, fun input => ⟨input 0, rfl⟩⟩

/-- Display a word through the parity-encoding bijection for the first-bit task. -/
def parityPort (length : Nat) : Port (firstBit length) (Bits (length+1)) Bool :=
  ⟨scramble, id⟩

/-- The identity and scrambled displays each have exactly one preimage per word. -/
theorem bijective_displays (length : Nat) :
    (∀ display : Bits (length+1), ∃ input : Bits (length+1), (identityPort (firstBit length)).display input = display ∧
      ∀ position, (identityPort (firstBit length)).display position = display → position = input) ∧
    (∀ display : Bits (length+1), ∃ input : Bits (length+1), (parityPort length).display input = display ∧
      ∀ position, (parityPort length).display position = display → position = input) := by
  constructor
  · intro display
    exact ⟨display, rfl, fun _ eq => eq⟩
  · intro display
    refine ⟨scramble display, scramble_involutive display, fun input eq => ?_⟩
    change scramble input = display at eq
    exact (scramble_involutive input).symm.trans (congrArg scramble eq)

/-- Reading the parity of the scrambled display solves the first-bit task. -/
theorem parity_port_realizes (word : Bits (length+1)) :
    (firstBit length).accepts word ((parityPort length).readout (parity ((parityPort length).display word))) :=
  parity_scramble word

/-- The inspected coordinates on a terminating run must determine its answer
among all displays. With the bijection, every displayed word is possible. -/
theorem parity_requires_every_bit (solve : Bits (length+1) → Bool)
    (correct : ∀ input, (firstBit length).accepts input ((parityPort length).readout (solve ((parityPort length).display input))))
    (word : Bits (length+1)) (seen : Fin (length+1) → Prop)
    (determined : ∀ other, (∀ position, seen position → other position = word position) → solve other = solve word) :
    ∀ position, seen position := by
  classical
  have answer (display : Bits (length+1)) : solve display = parity display := by
    have h := correct (scramble display)
    change solve (scramble (scramble display)) = parity display at h
    simpa only [scramble_involutive] using h
  intro position
  apply Classical.byContradiction
  intro missing
  obtain ⟨other, same, flip⟩ := parity_sensitive word position
  have eq := determined other (fun input read => same input (fun h => missing (h ▸ read)))
  rw [answer other, answer word, flip] at eq
  cases h : parity word <;> simp [h] at eq

/-- The identity display can be solved by reading its first coordinate alone. -/
theorem identity_head_suffices :
    ∃ solve : Bits (length+1) → Bool,
      (∀ input, (firstBit length).accepts input ((identityPort (firstBit length)).readout
        (solve ((identityPort (firstBit length)).display input)))) ∧
      ∀ input other, (∀ position, position = 0 → input position = other position) → solve input = solve other :=
  ⟨fun input => input 0, fun _ => rfl, fun _ _ same => same 0 rfl⟩

/-- A correct observation-restricted solver must inspect the first coordinate. -/
theorem identity_head_required (solve : Bits (length+1) → Bool)
    (correct : ∀ input, (firstBit length).accepts input ((identityPort (firstBit length)).readout
      (solve ((identityPort (firstBit length)).display input))))
    (word : Bits (length+1)) (seen : Fin (length+1) → Prop)
    (determined : ∀ other, (∀ position, seen position → other position = word position) → solve other = solve word) :
    seen 0 := by
  classical
  apply Classical.byContradiction
  intro missing
  let other : Bits (length+1) := Fin.cases (!word 0) (fun index => word index.succ)
  have eq := determined other (by
    intro position read
    induction position using Fin.cases with
    | zero => exact (missing read).elim
    | succ position => rfl)
  have answer (input : Bits (length+1)) : solve input = input 0 := correct input
  rw [answer other, answer word] at eq
  change (!(word 0)) = word 0 at eq
  cases h : word 0 <;> simp [h] at eq

end BijectionGap

end Contracts.Controls
