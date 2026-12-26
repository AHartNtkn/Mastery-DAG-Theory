import FourCost
import TaskContract

/-! Pure task and port controls. Reversal uses stipulated task-contract bills
as test inputs. -/

open Order Comparison
open FourCost (orderedCost peakBound)

namespace Contracts.Controls

variable {Continuation Tag Entrant Lesson State : Type} {Input Output Display Submission : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {MethodFamily : Tag → Type}
  {ports : ∀ tag, Port (tasks tag) (Display tag) (Submission tag)}
  {candidate : PortCandidate FourCost ports Entrant Lesson State MethodFamily}

local instance (a b : NQ) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

private def identityPort {Input Output : Type} (task : Task Input Output) : Port task Input Output := ⟨id, id⟩

private def single : Demand Unit Continuation := Demand.terminal ()

private def plan {MethodFamily : Unit → Type} (as : List Unit) (f : MethodFamily ()) :
    Prescription Unit MethodFamily (single (Continuation := Continuation)) :=
  (as, fun _ ht => ht.symm ▸ f, fun _ _ _ impossible => impossible.elim)

/-- A method that always fails cannot satisfy any nonempty demand node. -/
theorem always_failing_noNode {tags live next child state charge log}
    {limit : Limit FourCost Input (Demand.node (Continuation := Continuation) tags live next child)}
    {plan : Prescription Lesson MethodFamily (Demand.node (Continuation := Continuation) tags live next child)}
    (fails : ∀ studiedState tag inTags display, candidate.interp.run studiedState tag (plan.2.1 tag inTags) display = none) :
    ¬ PassNode orderedCost (compile candidate) (.node tags live next child) limit plan state charge log := by
  intro pass
  obtain ⟨r, _, _, all⟩ := passNode_total orderedCost candidate pass
  obtain ⟨t, ht⟩ := live
  obtain ⟨i⟩ := (tasks t).inhabited
  obtain ⟨_, _, run, _⟩ := (all t ht).2 i
  rw [fails r t ht] at run
  contradiction

/-- Three symbols drawn from the same finite alphabet. -/
abbrev Triple (alphabetSize : Nat) := Fin alphabetSize × Fin alphabetSize × Fin alphabetSize

/-- A bit represented as a number modulo two. -/
abbrev Bit := Fin 2

private def adjacent {n : Nat} (i : Triple n) : Bit × Bit :=
  (Fin.ofNat 2 (i.1.val + i.2.1.val), Fin.ofNat 2 (i.2.1.val + i.2.2.val))

/-- Return both adjacent parities of a binary triple. -/
def adjacentParity : Task (Triple 2) (Bit × Bit) :=
  ⟨⟨(0, 0, 0)⟩, fun i o => o = adjacent i, fun i => ⟨adjacent i, rfl⟩⟩

/-- Return both adjacent parities of a ternary triple. -/
def adjacentParityLarger : Task (Triple 3) (Bit × Bit) :=
  ⟨⟨(0, 0, 0)⟩, fun i o => o = adjacent i, fun i => ⟨adjacent i, rfl⟩⟩

private def writer {Input Output : Type} (task : Task Input Output) (write : Input → Option Output) :
    PortCandidate FourCost (fun _ : Unit => identityPort task) Unit Unit Unit (fun _ => Unit) where
  interp := ⟨fun _ _ _ => True, fun _ _ _ i => (write i).map fun o => (o, FourCost.zero)⟩
  init := id
  front _ _ := False
  learn _ _ := none
  learn_front _ _ _ _ h := by contradiction

/-- Submit the constant pair of ones on every binary triple. -/
def Ones := writer adjacentParity (fun _ => some (1, 1))

/-- Compute the correct adjacent parities on the binary subdomain of a ternary triple. -/
def BinaryOnly := writer adjacentParityLarger fun i =>
  if i.1.val < 2 ∧ i.2.1.val < 2 ∧ i.2.2.val < 2 then some (adjacent i) else none

/-- The constant method succeeds on both selected binary examples. -/
theorem ones_examples :
    call Ones.interp () () () (0, 1, 0) = some FourCost.zero ∧
    call Ones.interp () () () (1, 0, 1) = some FourCost.zero := by
  constructor <;> exact (exact_call Ones.interp).mpr ⟨trivial, (1, 1), rfl, rfl⟩

/-- The all-zero triple defeats the constant method. -/
theorem ones_not_total : ¬ TotalAt Ones.interp () () () := by
  intro total
  obtain ⟨y, k, run, ok⟩ := total.2 (0, 0, 0)
  change some ((1, 1), FourCost.zero) = some (y, k) at run
  cases run
  exact (by decide : (1, 1) ≠ adjacent ((0, 0, 0) : Triple 2)) ok

private def widen (i : Triple 2) : Triple 3 :=
  (i.1.castLE (by decide), i.2.1.castLE (by decide), i.2.2.castLE (by decide))

/-- The ternary method succeeds on every embedded binary triple. -/
theorem binaryOnly_binary (triple : Triple 2) :
    call BinaryOnly.interp () () () (widen triple) = some FourCost.zero := by
  refine (exact_call BinaryOnly.interp).mpr ⟨trivial, adjacent (widen triple),?_, rfl⟩
  have small : (widen triple).1.val < 2 ∧ (widen triple).2.1.val < 2 ∧ (widen triple).2.2.val < 2 :=
    ⟨triple.1.isLt, triple.2.1.isLt, triple.2.2.isLt⟩
  change (if (widen triple).1.val < 2 ∧ (widen triple).2.1.val < 2 ∧ (widen triple).2.2.val < 2
    then some (adjacent (widen triple)) else none).map (fun o => (o, FourCost.zero)) = _
  rw [ite_eq_left small]
  rfl

/-- The restricted method fails on a legal ternary input. -/
theorem binaryOnly_not_total : ¬ TotalAt BinaryOnly.interp () () () := by
  intro total
  obtain ⟨_, _, run, _⟩ := total.2 (2, 0, 0)
  change none = some _ at run
  contradiction

private theorem unitMethod_noNode
    {Input Output Display Submission : Type} {task : Task Input Output}
    {p₀ : ∀ _ : Unit, Port task Display Submission}
    {candidate : PortCandidate FourCost p₀ Unit Unit Unit (fun _ => Unit)}
    (bad : ¬ TotalAt candidate.interp () () ()) {tags live next child s k log}
    {L : Limit FourCost (fun _ : Unit => Input) (Demand.node (Continuation := Continuation) tags live next child)}
    {p : Prescription Unit (fun _ => Unit) (Demand.node (Continuation := Continuation) tags live next child)} :
    ¬ PassNode orderedCost (compile candidate) (.node tags live next child) L p s k log := by
  intro pass
  obtain ⟨r, _, _, all⟩ := passNode_total orderedCost candidate pass
  obtain ⟨t, ht⟩ := live
  cases r
  cases t
  have total := all () ht
  cases p.2.1 () ht
  exact bad total

/-- Binary examples do not allow the constant method to pass a demand node. -/
theorem ones_noNode {tags live next child state charge log}
    {limit : Limit FourCost (fun _ : Unit => Triple 2) (Demand.node (Continuation := Continuation) tags live next child)}
    {plan : Prescription Unit (fun _ : Unit => Unit) (Demand.node (Continuation := Continuation) tags live next child)} :
    ¬ PassNode orderedCost (compile Ones) (.node tags live next child) limit plan state charge log :=
  unitMethod_noNode (candidate := Ones) ones_not_total

/-- Correctness on the binary subdomain does not pass a ternary demand node. -/
theorem binaryOnly_noNode {tags live next child state charge log}
    {limit : Limit FourCost (fun _ : Unit => Triple 3) (Demand.node (Continuation := Continuation) tags live next child)}
    {plan : Prescription Unit (fun _ : Unit => Unit) (Demand.node (Continuation := Continuation) tags live next child)} :
    ¬ PassNode orderedCost (compile BinaryOnly) (.node tags live next child) limit plan state charge log :=
  unitMethod_noNode (candidate := BinaryOnly) binaryOnly_not_total

/-- An entry-state call can be available in only one of two candidates at the same port. -/
theorem oracle_gap :
    OracleGap orderedCost (writer adjacentParity (some ∘ adjacent))
      (writer adjacentParity (fun _ => none)) := by
  refine ⟨(), (), (), (0, 1, 0), FourCost.zero, (exact_call _).mpr ⟨trivial, (1, 1), rfl, rfl⟩, ?_⟩
  rintro ⟨method, charge, called, _⟩
  obtain ⟨_, _, run, _⟩ := (exact_call _).mp called
  cases run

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

namespace Reversal

/-- A word of four modular bits for the reversal task. -/
abbrev Word := Bit × Bit × Bit × Bit

private def reverseWord (i : Word) : Word := (i.2.2.2, i.2.2.1, i.2.1, i.1)

/-- Return the four input bits in reverse order. -/
def reversal : Task Word Word :=
  ⟨⟨(0, 0, 0, 0)⟩, fun i o => o = reverseWord i, fun i => ⟨reverseWord i, rfl⟩⟩

/-- The array and stack methods receive the same display and submission interface. -/
def frozenPort : Port reversal Word Word := identityPort reversal

private def arrayIn (i : Word) : Array Bit := #[i.1, i.2.1, i.2.2.1, i.2.2.2]
private def arrayCore (cells : Array Bit) : Array Bit :=
  (cells.swapIfInBounds 0 3).swapIfInBounds 1 2
private def arrayOut (cells : Array Bit) : Word :=
  (cells[0]!, cells[1]!, cells[2]!, cells[3]!)

private def stackIn (i : Word) : List Bit := [i.1, i.2.1, i.2.2.1, i.2.2.2]
private def stackCore (input : List Bit) : List Bit :=
  input.foldl (fun stack bit => bit :: stack) []
private def stackOut : List Bit → Word
  | a :: b :: c :: d :: _ => (a, b, c, d)
  | _ => (0, 0, 0, 0)

/-- The array and stack implementations of reversal. -/
inductive Method | array | stack deriving DecidableEq

private def reversalBill (u : NQ) : FourCost := { FourCost.workOnly u with mem := nq 6 }

-- arrayBill and stackBill are stipulated trace bills at the task-contract layer.
private def arrayBill : FourCost := reversalBill (nq 20)
private def stackBill : FourCost := reversalBill (nq 12)

private def methodBill : Method → FourCost
  | .array => arrayBill
  | .stack => stackBill

/-- Return the chosen implementation's reversal with its stipulated charge. -/
def runReversal (method : Method) (word : Word) : Option (Word × FourCost) :=
  match method with
  | .array => some (arrayOut (arrayCore (arrayIn word)), arrayBill)
  | .stack => some (stackOut (stackCore (stackIn word)), stackBill)

/-- Both implementations realize the same reversal at the fixed port. -/
theorem reversal_run (method : Method) (word : Word) :
    runReversal method word = some (reverseWord word, methodBill method) := by
  cases method <;> rfl

private def lessonCharge : FourCost := { FourCost.zero with prep := nq 1, peak := nq 1 }

private def course (taught : Method) :
    PortCandidate FourCost (fun _ : Unit => frozenPort) Unit Unit Bool (fun _ => Method) where
  interp :=
    { use := fun s _ f => s = true ∧ f = taught
      run := fun _ _ => runReversal }
  init _ := false
  front s _ := s = false
  learn s _ := if s then none else some (true, lessonCharge)
  learn_front s _ _ _ h := by cases s <;> first | rfl | contradiction

/-- Teach the array reversal method in one lesson. -/
def ArrayCourse := course .array

/-- Teach the stack reversal method in one lesson. -/
def StackCourse := course .stack

private theorem course_call {taught : Method} {state tag method charge} {word : Word} :
    call (course taught).interp state tag method word = some charge ↔
      state = true ∧ method = taught ∧ charge = methodBill taught := by
  cases tag
  constructor
  · intro called
    obtain ⟨⟨trained, rfl⟩, submission, run, _⟩ := (exact_call _).mp called
    change runReversal method word = some (submission, charge) at run
    rw [reversal_run] at run
    cases run
    exact ⟨trained, rfl, rfl⟩
  · rintro ⟨trained, rfl, rfl⟩
    exact (exact_call _).mpr ⟨⟨trained, rfl⟩, reverseWord word, reversal_run method word, rfl⟩

private theorem bills_order : stackBill.le arrayBill := by
  exact ⟨by decide, by decide, by decide +kernel, by decide⟩

/-- Replacing the array method with the stack method preserves passing under every downward limit. -/
theorem stack_inclusion {cohort} {demand : Demand Unit Continuation} {limit peakLimit} (down : Downward orderedCost limit)
    (pass : Pass orderedCost peakBound (view := id) (compile ArrayCourse) cohort demand limit peakLimit) :
    Pass orderedCost peakBound (view := id) (compile StackCourse) cohort demand limit peakLimit := by
  apply pass_transport_blocks orderedCost peakBound (view := id) (sourceOps := compile ArrayCourse) (targetOps := compile StackCourse)
    (fun _ => reversal.inhabited) (fun _ _ => Method.stack)
    (within := fun _ => True) (relatedStates := Eq) (lessonBlock := fun a => [a]) (chargeRel := FourCost.le)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by intro h l k k' le check; exact ⟨down h l le check.1, fun a eq => FourCost.peakBound.fits_le le (check.2 a eq)⟩)
    FourCost.add_le_add ?_ ?_ (fun _ _ => rfl) (FourCost.le_refl _) ?_ pass
  · intro s s' a r u k z equal learn _ le
    subst s'
    cases s
    · change some (true, lessonCharge) = some (r, u) at learn
      cases learn
      exact ⟨true, z.add lessonCharge, rfl, rfl, FourCost.add_le_add le (FourCost.le_refl _)⟩
    · contradiction
  · intro s s' t f i u equal run _
    subst s'
    obtain ⟨trained, _, rfl⟩ := (course_call (taught := .array)).mp run
    exact ⟨stackBill, (course_call (taught := .stack)).mpr ⟨trained, rfl, rfl⟩, bills_order⟩
  · intro _ _ p plays e he hx a eq
    refine ⟨fun _ => True, trivial, fun _ _ _ _ => trivial, ?_⟩
    intro s _ v used opened
    have used' := (uses_map id id (fun _ => rfl) (fun _ => rfl) (fun _ _ => Method.stack) v demand p).mp used
    obtain ⟨r, k, learn, peak⟩ := (plays e he hx).2 a eq v false used' .start rfl
    change s = false at opened
    subst s
    exact ⟨r, k, learn, peak⟩

private def starts (_ : Unit) := True
private def workTwelve : Limit FourCost (fun _ : Unit => Word) (single (Continuation := Continuation)) := fun _ _ k => k.work ≤ nq 12

private theorem workTwelve_down : Downward orderedCost (workTwelve (Continuation := Continuation)) :=
  by
  intro _ _ _ _ le limit
  exact Rat.le_trans le.2.2.1 limit

private theorem reversal_leaf (taught : Method) (L : Limit FourCost (fun _ : Unit => Word) (single (Continuation := Continuation))) :
    Pass orderedCost peakBound (view := id) (compile (course taught)) starts (single (Continuation := Continuation)) L none ↔
      ∀ i : Word, L .root [⟨(), i⟩] (lessonCharge.add (methodBill taught)) := by
  constructor
  · intro pass i
    obtain ⟨p, plays⟩ := pass () ⟨(), trivial, rfl⟩
    obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays ⟨(), trivial⟩ rfl
    obtain ⟨_, run, check, _⟩ := calls () rfl i
    obtain ⟨rfl, _, rfl⟩ := (course_call (taught := taught)).mp run
    change Study orderedCost (compile (course taught)) p.1 false FourCost.zero =
      some (true, z) at fold
    cases lessons : p.1 with
    | nil => simp [lessons, Study] at fold
    | cons a tail =>
      rw [lessons] at fold
      change Study orderedCost (compile (course taught)) tail true (FourCost.zero.add lessonCharge) =
        some (true, z) at fold
      rw [FourCost.zero_add] at fold
      cases tail with
      | nil => cases fold; exact check.1
      | cons b rest => contradiction
  · intro check x _
    refine ⟨plan [()] taught, fun _ _ => ⟨?_, by simp⟩⟩
    refine ⟨true, lessonCharge,?_, fun t _ i => ?_⟩
    · change some (true, FourCost.zero.add lessonCharge) = _
      rw [FourCost.zero_add]
    · cases t
      exact ⟨methodBill taught,
        (course_call (taught := taught)).mpr ⟨rfl, rfl, rfl⟩,
        ⟨check i, by simp⟩, fun _ impossible => impossible.elim⟩

/-- A downward work cap of twelve separates the stack course from the array course. -/
theorem reversal_separator :
    Pass orderedCost peakBound (view := id) (compile StackCourse) starts (single (Continuation := Continuation)) workTwelve none ∧
      ¬ Pass orderedCost peakBound (view := id) (compile ArrayCourse) starts (single (Continuation := Continuation)) workTwelve none := by
  refine ⟨(reversal_leaf .stack workTwelve).mpr (fun _ => by
    change (lessonCharge.add stackBill).work ≤ nq 12
    decide +kernel), ?_⟩
  intro pass
  exact (by decide +kernel : ¬ (lessonCharge.add arrayBill).work ≤ nq 12)
    ((reversal_leaf .array workTwelve).mp pass (0, 0, 0, 0))

private def workExactlyTwenty : Limit FourCost (fun _ : Unit => Word) (single (Continuation := Continuation)) :=
  fun _ _ k => k.work = nq 20

/-- The exact work-twenty test reverses the comparison and fails downward closure. -/
theorem reversal_nondownward_contrast :
    ¬ Downward orderedCost (workExactlyTwenty (Continuation := Continuation)) ∧
      Pass orderedCost peakBound (view := id) (compile ArrayCourse) starts (single (Continuation := Continuation)) workExactlyTwenty none ∧
      ¬ Pass orderedCost peakBound (view := id) (compile StackCourse) starts (single (Continuation := Continuation)) workExactlyTwenty none := by
  refine ⟨?_, (reversal_leaf .array workExactlyTwenty).mpr (fun _ => by
    change (lessonCharge.add arrayBill).work = nq 20
    decide +kernel), ?_⟩
  · intro down
    exact (by decide +kernel : stackBill.work ≠ nq 20)
      (down .root [] bills_order (by decide +kernel : arrayBill.work = nq 20))
  · intro pass
    exact (by decide +kernel : (lessonCharge.add stackBill).work ≠ nq 20)
      ((reversal_leaf .stack workExactlyTwenty).mp pass (0, 0, 0, 0))

/-- The stack course strictly dominates the array course over admitted tests. -/
theorem stack_strictly_dominates_array :
    PortStrictDominates orderedCost peakBound (view := id) StackCourse ArrayCourse (fun cohort (demand : Demand Unit Continuation) limit _ => Admitted orderedCost cohort demand limit) :=
  ⟨fun ⟨_, _, _, _⟩ ⟨admitted, passed⟩ => ⟨admitted, stack_inclusion admitted.2 passed⟩,
    ⟨starts, single, workTwelve, none⟩,
    ⟨⟨⟨(), trivial⟩, workTwelve_down⟩, reversal_separator.1⟩,
    fun failed => reversal_separator.2 failed.2⟩

end Reversal

end Contracts.Controls
