import FourCost
import TaskContract

open Order Comparison
open FourCost (costMonoid orderedCost peakBound)

namespace Contracts.Controls

variable {Continuation T E U V S : Type} {tasks : T → Task} {M : T → Type}
  {ports : ∀ t, Port (tasks t)} {view : E → U}
  {candidate : PortCandidate FourCost Continuation ports view V S M}

local instance (a b : NQ) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

private def identityPort (a : Task) : Port a := ⟨a.Input,a.Output,id,id⟩

private def single : Demand Unit Continuation := Demand.terminal ()

private def plan {M : Unit → Type} (as : List Unit) (f : M ()) :
    Prescription Unit M (single (Continuation := Continuation)) :=
  (as,fun _ ht => ht.symm ▸ f,fun _ _ _ impossible => impossible.elim)

/-- A method that always fails cannot satisfy any nonempty demand node. -/
theorem always_failing_noNode {tags finTags live next finNext child state charge log}
    {limit : Limit FourCost (fun tag => (tasks tag).Input) (Demand.node (C := Continuation) tags finTags live next finNext child)}
    {fee : At (.node tags finTags live next finNext child) → FourCost}
    {plan : Prescription V M (Demand.node (C := Continuation) tags finTags live next finNext child)}
    (fails : ∀ studiedState tag inTags input, candidate.interp.run studiedState tag (plan.2.1 tag inTags) input = none) :
    ¬ PassNode orderedCost (compile candidate) (.node tags finTags live next finNext child) limit fee plan state charge log := by
  intro pass
  obtain ⟨r,_,_,all⟩ := passNode_total orderedCost candidate pass
  obtain ⟨t,ht⟩ := live
  obtain ⟨i⟩ := (tasks t).inhabited
  obtain ⟨y,w,u,run,_⟩ := (all t ht).2 i
  rw [fails r t ht] at run
  contradiction

/-- Three symbols drawn from the same finite alphabet. -/
abbrev Triple (n : Nat) := Fin n × Fin n × Fin n

/-- A bit represented as a number modulo two. -/
abbrev Bit := Fin 2

private def adjacent {n : Nat} (i : Triple n) : Bit × Bit :=
  (Fin.ofNat 2 (i.1.val + i.2.1.val), Fin.ofNat 2 (i.2.1.val + i.2.2.val))

/-- Return both adjacent parities of a binary triple. -/
def adjacentParity : Task :=
  ⟨Triple 2, Bit × Bit, ⟨(0,0,0)⟩, fun i o => o = adjacent i, fun i => ⟨adjacent i,rfl⟩⟩

/-- Return both adjacent parities of a ternary triple. -/
def adjacentParityLarger : Task :=
  ⟨Triple 3, Bit × Bit, ⟨(0,0,0)⟩, fun i o => o = adjacent i, fun i => ⟨adjacent i,rfl⟩⟩

private def writer (a : Task) (write : a.Input → Option a.Output) :
    PortCandidate FourCost Continuation (fun _ : Unit => identityPort a) (id : Unit → Unit) Unit Unit (fun _ => Unit) where
  interp := ⟨fun _ _ _ => True, fun _ _ _ i => (write i).map fun o => (o,(),FourCost.zero)⟩
  init := id
  front _ _ := False
  learn _ _ := none
  learn_front _ _ _ _ h := by contradiction
  allowed _ _ _ := True
  fee _ _ _ _ := FourCost.zero

/-- Submit the constant pair of ones on every binary triple. -/
def Ones {Continuation : Type} := writer (Continuation := Continuation) adjacentParity (fun _ => some (1,1))

/-- Compute the correct adjacent parities on the binary subdomain of a ternary triple. -/
def BinaryOnly {Continuation : Type} := writer (Continuation := Continuation) adjacentParityLarger fun i =>
  if i.1.val < 2 ∧ i.2.1.val < 2 ∧ i.2.2.val < 2 then some (adjacent i) else none

/-- The constant method succeeds on both selected binary examples. -/
theorem ones_examples :
    call (Ones (Continuation := Empty)).interp () () () (0,1,0) = some ((),FourCost.zero) ∧
    call (Ones (Continuation := Empty)).interp () () () (1,0,1) = some ((),FourCost.zero) := by
  constructor <;> exact (exact_call (Ones (Continuation := Empty)).interp).mpr ⟨trivial,(1,1),rfl,rfl⟩

/-- The all-zero triple defeats the constant method. -/
theorem ones_not_total : ¬ TotalAt (Ones (Continuation := Empty)).interp () () () := by
  intro total
  obtain ⟨y,r,k,run,ok⟩ := total.2 (0,0,0)
  change some ((1,1),(),FourCost.zero) = some (y,r,k) at run
  cases run
  exact (by decide : (1,1) ≠ adjacent ((0,0,0) : Triple 2)) ok

private def widen (i : Triple 2) : Triple 3 :=
  (i.1.castLE (by decide), i.2.1.castLE (by decide), i.2.2.castLE (by decide))

/-- The ternary method succeeds on every embedded binary triple. -/
theorem binaryOnly_binary (triple : Triple 2) :
    call (BinaryOnly (Continuation := Empty)).interp () () () (widen triple) = some ((),FourCost.zero) := by
  refine (exact_call (BinaryOnly (Continuation := Empty)).interp).mpr ⟨trivial,adjacent (widen triple),?_,rfl⟩
  have small : (widen triple).1.val < 2 ∧ (widen triple).2.1.val < 2 ∧ (widen triple).2.2.val < 2 :=
    ⟨triple.1.isLt,triple.2.1.isLt,triple.2.2.isLt⟩
  change (if (widen triple).1.val < 2 ∧ (widen triple).2.1.val < 2 ∧ (widen triple).2.2.val < 2
    then some (adjacent (widen triple)) else none).map (fun o => (o,(),FourCost.zero)) = _
  rw [ite_eq_left small]
  rfl

/-- The restricted method fails on a legal ternary input. -/
theorem binaryOnly_not_total : ¬ TotalAt (BinaryOnly (Continuation := Empty)).interp () () () := by
  intro total
  obtain ⟨_,_,_,run,_⟩ := total.2 (2,0,0)
  change none = some _ at run
  contradiction

private theorem unitMethod_noNode
    {a : Task} {p₀ : ∀ _ : Unit, Port a}
    {C : PortCandidate FourCost Continuation p₀ (id : Unit → Unit) Unit Unit (fun _ => Unit)}
    (bad : ¬ TotalAt C.interp () () ()) {tags finTags live next finNext child s k log}
    {L : Limit FourCost (fun _ : Unit => a.Input) (Demand.node (C := Continuation) tags finTags live next finNext child)}
    {c : At (.node tags finTags live next finNext child) → FourCost}
    {p : Prescription Unit (fun _ => Unit) (Demand.node (C := Continuation) tags finTags live next finNext child)} :
    ¬ PassNode orderedCost (compile C) (.node tags finTags live next finNext child) L c p s k log := by
  intro pass
  obtain ⟨r,_,_,all⟩ := passNode_total orderedCost C pass
  obtain ⟨t,ht⟩ := live
  cases r
  cases t
  have total := all () ht
  cases p.2.1 () ht
  exact bad total

/-- Binary examples do not allow the constant method to pass a demand node. -/
theorem ones_noNode {tags finTags live next finNext child state charge log}
    {limit : Limit FourCost (fun _ : Unit => adjacentParity.Input) (Demand.node (C := Continuation) tags finTags live next finNext child)}
    {fee : At (.node tags finTags live next finNext child) → FourCost}
    {plan : Prescription Unit (fun _ : Unit => Unit) (Demand.node (C := Continuation) tags finTags live next finNext child)} :
    ¬ PassNode orderedCost (compile Ones) (.node tags finTags live next finNext child) limit fee plan state charge log :=
  unitMethod_noNode (C := Ones (Continuation := Continuation)) ones_not_total

/-- Correctness on the binary subdomain does not pass a ternary demand node. -/
theorem binaryOnly_noNode {tags finTags live next finNext child state charge log}
    {limit : Limit FourCost (fun _ : Unit => adjacentParityLarger.Input) (Demand.node (C := Continuation) tags finTags live next finNext child)}
    {fee : At (.node tags finTags live next finNext child) → FourCost}
    {plan : Prescription Unit (fun _ : Unit => Unit) (Demand.node (C := Continuation) tags finTags live next finNext child)} :
    ¬ PassNode orderedCost (compile BinaryOnly) (.node tags finTags live next finNext child) limit fee plan state charge log :=
  unitMethod_noNode (C := BinaryOnly (Continuation := Continuation)) binaryOnly_not_total

namespace OffPlan

/-- The initial, detour, and assessment-ready states. -/
inductive Stage | entry | detour | ready

private def task : Task := ⟨Bool,Unit,⟨false⟩,fun _ _ => True,fun _ => ⟨(),trivial⟩⟩

private def learn : Stage → Unit → Option (Stage × FourCost)
  | .entry, _ => some (.ready,FourCost.lesson (nq 1))
  | .detour, _ => some (.ready,FourCost.lesson (nq 2))
  | .ready, _ => none

/-- A partial method can detour before the candidate takes its lesson. -/
def course : PortCandidate FourCost Empty (fun _ : Unit => identityPort task)
    (id : Unit → Unit) Unit Stage (fun _ => Bool) where
  interp :=
    { use := fun _ _ _ => True
      run := fun s _ f i => match s, f, i with
        | .entry, false, true => some ((),.detour,FourCost.zero)
        | .ready, true, _ => some ((),.ready,FourCost.zero)
        | _, _, _ => none }
  init _ := .entry
  front s a := ∃ out, learn s a = some out
  learn := learn
  learn_front _ _ _ _ h := ⟨_,h⟩
  allowed _ _ _ := True
  fee _ _ _ _ := FourCost.zero

/-- License only the assessment method while keeping the same lessons and interpreter runs. -/
def filtered : PortCandidate FourCost Empty (fun _ : Unit => identityPort task)
    (id : Unit → Unit) Unit Stage (fun _ => Bool) :=
  { course with interp := { course.interp with use := fun _ _ method => method = true } }

private def starts (_ : Unit) := True
private def unlimited : Limit FourCost (fun _ : Unit => Bool) (single (Continuation := Empty)) := fun _ _ _ => True

/-- The off-plan method takes the detour on a single input. -/
theorem partial_attempt :
    call course.interp .entry () false true = some (.detour,FourCost.zero) ∧
    call course.interp .entry () false false = none := by
  exact ⟨(exact_call course.interp).mpr ⟨trivial,(),rfl,trivial⟩, by simp [call,course,identityPort,id]⟩

/-- The detour is reachable under the peak-one cap. -/
theorem detour_reachable : Reach orderedCost peakBound (compile course) () (nq 1) .detour :=
  .step .start ⟨FourCost.zero, (by change FourCost.zero.peak ≤ nq 1; decide),
    .inr ⟨(), false, true, partial_attempt.1⟩⟩

/-- A one-lesson plan delivers the assessment without a peak cap. -/
theorem faithful_delivers : Deliver orderedCost (compile course) starts single unlimited := by
  intro x _
  refine ⟨plan [()] true,trivial,fun _ _ => ⟨?_,by simp⟩⟩
  refine ⟨.ready,FourCost.lesson (nq 1),?_,fun _ _ _ => ⟨.ready,FourCost.zero,?_,by simp [unlimited],fun _ impossible => impossible.elim⟩⟩
  · change some (Stage.ready,(FourCost.zero.add FourCost.zero).add (FourCost.lesson (nq 1))) = _
    rw [FourCost.zero_add,FourCost.zero_add]
  · exact (exact_call course.interp).mpr ⟨trivial,(),rfl,trivial⟩

/-- The reachable detour makes that lesson unsafe under the peak-one cap. -/
theorem faithful_rejects : ¬ Pass orderedCost peakBound (compile course) starts single unlimited (some (nq 1)) := by
  intro pass
  obtain ⟨p,_,plays⟩ := pass () ⟨(),trivial,rfl⟩
  obtain ⟨node,ready⟩ := plays ⟨(),trivial⟩ rfl
  cases as : p.1 with
  | nil =>
    obtain ⟨r, z, fold, calls⟩ := node
    rw [as] at fold
    change some (Stage.entry,FourCost.zero.add FourCost.zero) = some (r,z) at fold
    cases fold
    obtain ⟨_,_,run,_⟩ := calls () rfl false
    obtain ⟨_,eq,_⟩ := ((exact_call course.interp).mp run).2
    cases f : p.2.1 () rfl <;> simp [course,identityPort,id,f] at eq
  | cons a tail =>
    have used : Uses a single p := .inl (as ▸ List.mem_cons_self)
    obtain ⟨r,k,run,peak⟩ := ready (nq 1) rfl a .detour used detour_reachable ⟨_,rfl⟩
    change some (Stage.ready,FourCost.lesson (nq 2)) = some (r,k) at run
    cases run
    exact (by decide : ¬ (FourCost.lesson (nq 2)).peak ≤ nq 1) peak

private theorem filtered_safe :
    SafeFrom (StepBound orderedCost peakBound (compile filtered) (nq 1)) (· ≠ Stage.detour) (filtered.init ()) := by
  refine ⟨(· ≠ Stage.detour), Stage.noConfusion, ?_, fun _ h => h⟩
  rintro s r _ ⟨k,_,action⟩
  rcases action with ⟨a,_,run⟩ | ⟨t,f,i,run⟩
  · change learn s a = some (r,k) at run
    cases s <;> cases run <;> exact Stage.noConfusion
  · obtain ⟨licensed, _, ran, _⟩ := (exact_call filtered.interp).mp run
    change f = true at licensed
    subst f
    cases s <;> cases ran <;> exact Stage.noConfusion

/-- Restricting method availability removes the detour and changes the capped result. -/
theorem filtered_passes : Pass orderedCost peakBound (compile filtered) starts single unlimited (some (nq 1)) := by
  intro x _
  refine ⟨plan [()] true,trivial,fun ⟨e,_⟩ _ => ⟨?_,?_⟩⟩
  · refine ⟨.ready,FourCost.lesson (nq 1),?_,fun _ _ _ => ⟨.ready,FourCost.zero,?_,?_,fun _ impossible => impossible.elim⟩⟩
    · change some (Stage.ready,(FourCost.zero.add FourCost.zero).add (FourCost.lesson (nq 1))) = _
      rw [FourCost.zero_add,FourCost.zero_add]
    · exact (exact_call filtered.interp).mpr ⟨rfl, (), rfl, trivial⟩
    · exact ⟨trivial,fun _ eq => by
        cases eq
        change ((FourCost.lesson (nq 1)).add FourCost.zero).peak ≤ nq 1
        decide +kernel⟩
  · intro b eq a s _ reached opened
    cases eq
    cases e
    cases s with
    | entry =>
      exact ⟨.ready, FourCost.lesson (nq 1), rfl, by
        change (FourCost.lesson (nq 1)).peak ≤ nq 1
        decide⟩
    | detour => exact ((safeFrom_iff_reach orderedCost peakBound (compile filtered)).mp filtered_safe _ reached rfl).elim
    | ready => obtain ⟨_,run⟩ := opened; cases run

/-- Filtering the off-plan method removes an initially available transition at every cost. -/
theorem oracle_gap : OracleGap orderedCost course filtered := by
  refine ⟨(), (), false, true, .detour, FourCost.zero, partial_attempt.1, ?_⟩
  rintro ⟨method, _, _, called, _⟩
  obtain ⟨licensed, _, ran, _⟩ := (exact_call filtered.interp).mp called
  change method = true at licensed
  subst method
  contradiction

end OffPlan

/-- The two greetings used in the translation control. -/
inductive Greeting | hello | goodMorning

/-- Translate a greeting into an accepted Spanish phrase. -/
def translate : Task where
  Input := Greeting
  Output := String
  inhabited := ⟨.hello⟩
  accepts
    | .hello, s => s = "hola"
    | .goodMorning, s => s = "buenos días" ∨ s = "buen día"
  total
    | .hello => ⟨"hola",rfl⟩
    | .goodMorning => ⟨"buen día",.inr rfl⟩

private def punctuate (s : String) := "¡" ++ s ++ "!"

/-- Add Spanish exclamation punctuation to a phrase. -/
def exclaim : Task :=
  ⟨String,String,⟨""⟩,fun s o => o = punctuate s,fun s => ⟨punctuate s,rfl⟩⟩

private def greetingGoal (i : Greeting) (o : String) :=
  ∃ s, translate.accepts i s ∧ exclaim.accepts s o

/-- Punctuation composes with every total implementation of the translation. -/
theorem exclaim_any_translate {S : Type} (first : Step FourCost S Greeting String)
    (realizes : ∀ state input, ∃ translated nextState charge,
      first state input = some (translated,nextState,charge) ∧ translate.accepts input translated)
    (state : S) (input : Greeting) :
    ∃ translated nextState charge, first state input = some (translated,nextState,charge) ∧
      compose costMonoid first (fun nextState translated => some (punctuate translated,nextState,FourCost.workOnly (nq 1))) state input =
        some (punctuate translated,nextState,charge.add (FourCost.workOnly (nq 1))) ∧ greetingGoal input (punctuate translated) := by
  obtain ⟨m,r,k,z,w,u,run,next,composed,goal⟩ :=
    compose_sound costMonoid first (fun w x => some (punctuate x,w,FourCost.workOnly (nq 1)))
      (fun _ _ => True) (fun _ _ => True) (fun _ i m _ => translate.accepts i m)
      (fun _ m o _ => exclaim.accepts m o) (fun _ i o _ => greetingGoal i o)
      (fun s i _ => realizes s i) (fun r m _ => ⟨punctuate m,r,FourCost.workOnly (nq 1),rfl,rfl⟩)
      (fun _ _ m _ _ hm => ⟨trivial,fun _ _ ho => ⟨m,hm,ho⟩⟩) (state := state) (input := input) trivial
  cases next
  exact ⟨m,r,k,run,composed,goal⟩

private abbrev pluralDomain (m : String) := m = "hola" ∨ m = "buenos días"

private def pluralOnly : Step FourCost Unit String String := fun s m =>
  if m = "hola" ∨ m = "buenos días" then some (punctuate m,s,FourCost.workOnly (nq 1)) else none

/-- The narrow punctuation step declines an accepted singular translation. -/
theorem plural_rejects_singular :
    translate.accepts .goodMorning "buen día" ∧ ¬ pluralDomain "buen día" ∧
      pluralOnly () "buen día" = none :=
  ⟨.inr rfl,by change ¬ ("buen día" = "hola" ∨ "buen día" = "buenos días"); decide,rfl⟩

/-- The full translation contract does not imply the narrow punctuation domain. -/
theorem plural_contract_link_fails :
    ¬ ∀ input translated, translate.accepts input translated → pluralDomain translated :=
  fun link => plural_rejects_singular.2.1 (link .goodMorning "buen día" plural_rejects_singular.1)

private def pluralChoice : Greeting → String
  | .hello => "hola"
  | .goodMorning => "buenos días"

private def pluralTranslate : Step FourCost Unit Greeting String :=
  fun s i => some (pluralChoice i,s,FourCost.workOnly (nq 1))

private def H₁ (_ : Unit) (i : Greeting) (m : String) (_ : Unit) := m = pluralChoice i

/-- Selecting accepted translations inside the narrow domain restores composition. -/
theorem plural_refined_composition (input : Greeting) :
    ∃ output charge, compose costMonoid pluralTranslate pluralOnly () input = some (output,(),charge) ∧ greetingGoal input output := by
  obtain ⟨_,_,k,o,w,u,_,_,run,goal⟩ :=
    compose_sound costMonoid pluralTranslate pluralOnly (fun _ _ => True) (fun _ => pluralDomain) H₁
      (fun _ m o _ => exclaim.accepts m o) (fun _ i o _ => greetingGoal i o)
      (fun s i _ => ⟨pluralChoice i,s,FourCost.workOnly (nq 1),rfl,rfl⟩)
      (fun r m hm => ⟨punctuate m,r,FourCost.workOnly (nq 1),by
        change (if pluralDomain m then _ else _) = _
        rw [ite_eq_left hm],rfl⟩)
      (by
        intro _ i m _ _ hm
        change m = pluralChoice i at hm
        subst m
        cases i
        · exact ⟨.inl rfl,fun _ _ h => ⟨"hola",rfl,h⟩⟩
        · exact ⟨.inr rfl,fun _ _ h => ⟨"buenos días",.inl rfl,h⟩⟩)
      (state := ()) (input := input) trivial
  cases w
  exact ⟨o,k.add u,run,goal⟩

namespace Multiplication

/-- An eight-bit modular integer. -/
abbrev Byte := Fin 256

private def zeroAttempt (a : Byte) : Option Unit × Unit × FourCost :=
  (if a = 0 then some () else none,(),FourCost.workOnly (nq 3))

private def emitZero (_ _ : Unit) : Option Byte × Unit × FourCost :=
  (some 0,(),FourCost.workOnly (nq 1))

private def generalProduct (a b : Byte) (_ : Unit) : Option (Byte × Unit × FourCost) :=
  some (a*b,(),FourCost.workOnly (nq 5))

/-- Try the zero shortcut and otherwise run general modular multiplication. -/
def multiply (a b : Byte) := recover costMonoid (zeroAttempt a) emitZero (generalProduct a b)

/-- The accepted multiplication shortcut charges four units of work. -/
theorem zero_bill {a : Byte} (b : Byte) (zero : a = 0) :
    multiply a b = some (0,(),FourCost.workOnly (nq 4)) := by
  change recover costMonoid (zeroAttempt a) emitZero (generalProduct a b) = _
  rw [show zeroAttempt a = (some (),(),FourCost.workOnly (nq 3)) by simp [zeroAttempt,zero]]
  rw [recover_accept costMonoid (generalProduct a b) (check := emitZero)
    (guess := ()) (nextState := ()) (nextCharge := FourCost.workOnly (nq 1)) rfl]
  simp only [costMonoid, FourCost.add, FourCost.workOnly]
  congr 4 <;> decide +kernel

/-- Declining the shortcut and multiplying generally charges eight units of work. -/
theorem nonzero_bill {a : Byte} (b : Byte) (nonzero : a ≠ 0) :
    multiply a b = some (a*b,(),FourCost.workOnly (nq 8)) := by
  change recover costMonoid (zeroAttempt a) emitZero (generalProduct a b) = _
  rw [show zeroAttempt a = (none,(),FourCost.workOnly (nq 3)) by simp [zeroAttempt,nonzero]]
  rw [recover_decline costMonoid emitZero (fallback := generalProduct a b)
    (nextState := ()) (fallbackAnswer := a*b) (finalState := ()) (nextCharge := FourCost.workOnly (nq 5)) rfl]
  simp only [costMonoid, FourCost.add, FourCost.workOnly]
  congr 4 <;> decide +kernel

/-- Both multiplication branches return the correct modular product. -/
theorem multiply_correct (a b : Byte) : ∃ k, multiply a b = some (a*b,(),k) := by
  have accept (y r k) (accepted : screen costMonoid (zeroAttempt a) emitZero = (some y,r,k)) :
      y = a*b := by
    by_cases h : a = 0
    · subst a
      change (some 0,(),(FourCost.workOnly (nq 3)).add (FourCost.workOnly (nq 1))) = (some y,r,k) at accepted
      cases accepted
      apply Fin.ext
      change 0 = (0 * b.val) % 256
      simp
    · simp [zeroAttempt,h,screen] at accepted
  obtain ⟨y,w,k,run,correct,_⟩ := recover_sound costMonoid (zeroAttempt a) emitZero (generalProduct a b)
    (fun y (_ : Unit) => y = a*b) accept (fun _ _ _ => ⟨a*b,(),FourCost.workOnly (nq 5),rfl,rfl⟩)
  cases w
  exact ⟨k,correct ▸ run⟩

end Multiplication

namespace ThreeBranch

/-- Record the attempt, check, and the two possible fallback entry histories. -/
inductive Stage | attempted | checked | fallbackAfterAttempt | fallbackAfterCheck

private def makeAttempt (guess : Option Bool) : Option Bool × Stage × FourCost :=
  (guess,.attempted,FourCost.workOnly (nq 1))

private def checkGuess (_ : Stage) (guess : Bool) : Option Bool × Stage × FourCost :=
  (if guess then some true else none,.checked,FourCost.workOnly (nq 2))

private def runFallback : Stage → Option (Bool × Stage × FourCost)
  | .attempted => some (true,.fallbackAfterAttempt,FourCost.workOnly (nq 4))
  | .checked => some (true,.fallbackAfterCheck,FourCost.workOnly (nq 4))
  | _ => none

/-- Run recovery on an absent, accepted, or rejected guess. -/
def run (guess : Option Bool) := recover costMonoid (makeAttempt guess) checkGuess runFallback

/-- Declining the guess skips the check and falls back from the attempt state. -/
theorem decline :
    run none = some (true,.fallbackAfterAttempt,(FourCost.workOnly (nq 1)).add (FourCost.workOnly (nq 4))) :=
  recover_decline costMonoid checkGuess rfl

/-- Accepting the guess returns the checked answer and charges two operations. -/
theorem accept :
    run (some true) = some (true,.checked,(FourCost.workOnly (nq 1)).add (FourCost.workOnly (nq 2))) :=
  recover_accept costMonoid runFallback (check := checkGuess) (nextState := .attempted) (guess := true) rfl

/-- Rejecting the guess falls back from the checked state and charges three operations. -/
theorem reject :
    run (some false) =
      some (true,.fallbackAfterCheck,((FourCost.workOnly (nq 1)).add (FourCost.workOnly (nq 2))).add (FourCost.workOnly (nq 4))) :=
  recover_reject costMonoid (check := checkGuess) (fallback := runFallback) (nextState := .attempted) (guess := false)
    (checkedState := .checked) rfl rfl

/-- The rejection path returns the intended answer and fallback state. -/
theorem reject_sound : ∃ total, run (some false) = some (true,.fallbackAfterCheck,total) := by
  obtain ⟨y,w,total,ran,⟨rfl,rfl⟩,_⟩ :=
    recover_sound costMonoid (makeAttempt (some false)) checkGuess runFallback
      (fun y w => y = true ∧ w = .fallbackAfterCheck)
      (by intro y r k eq; cases eq)
      (by intro r k eq; cases eq; exact ⟨true,.fallbackAfterCheck,FourCost.workOnly (nq 4),rfl,rfl,rfl⟩)
  exact ⟨total,ran⟩

end ThreeBranch

private def singleton : Task :=
  ⟨Unit,Nat,⟨()⟩,fun _ o => o = 1,fun _ => ⟨1,rfl⟩⟩

private def unwritable : Port singleton := ⟨Unit,Unit,id,fun _ => (0 : Nat)⟩

/-- A total abstract task can require an answer outside the readout range. -/
theorem abstract_answer_not_writable :
    (∀ i, ∃ o, singleton.accepts i o) ∧ ¬ ∃ f : unwritable.Display → unwritable.Submission,
      ∀ i, singleton.accepts i (unwritable.readout (f (unwritable.display i))) := by
  refine ⟨singleton.total,fun h => ?_⟩
  obtain ⟨y,hy⟩ := (fibres unwritable).mp h ()
  have impossible : (0 : Nat) = 1 := hy () rfl
  contradiction

/-- The three inputs and outputs of the collapsed display control. -/
inductive Color | red | blue | green

private def colors : Color → Color → Prop
  | .red, o => o = .red ∨ o = .blue
  | .blue, o => o = .blue ∨ o = .green
  | .green, o => o = .red ∨ o = .green

private def colorTask : Task where
  Input := Color
  Output := Color
  inhabited := ⟨.red⟩
  accepts := colors
  total
    | .red => ⟨.red,.inl rfl⟩
    | .blue => ⟨.blue,.inl rfl⟩
    | .green => ⟨.green,.inr rfl⟩

private def collapsed : Port colorTask := ⟨Unit,Color,fun _ => (),id⟩

/-- Every pair of color inputs shares an accepted output. -/
theorem colors_pairwise : ∀ i j, ∃ o, colors i o ∧ colors j o := by
  intro i j
  cases i <;> cases j <;>
    first | (refine ⟨.red,?_⟩; simp [colors]; done)
          | (refine ⟨.blue,?_⟩; simp [colors]; done)
          | (refine ⟨.green,?_⟩; simp [colors]; done)

/-- No output satisfies the full three-input display fibre. -/
theorem collapsed_impossible : ¬ ∃ f : Unit → Color, ∀ i, colors i (f ()) := by
  intro h
  obtain ⟨o,okay⟩ := (fibres collapsed).mp h ()
  have red := okay .red rfl
  have blue := okay .blue rfl
  have green := okay .green rfl
  cases o <;> simp_all [collapsed,colorTask,colors]

private def addition : Task :=
  ⟨Nat × Nat,Nat,⟨(0,0)⟩,fun i o => o = i.1 + i.2,fun i => ⟨i.1+i.2,rfl⟩⟩

private def omitAddend : Port addition := ⟨Nat,Nat,Prod.fst,id⟩

/-- A display that omits the second addend admits no addition solver. -/
theorem omitted_addend_impossible : ¬ ∃ f : Nat → Nat, ∀ a b, f a = a+b := by
  intro h
  have solver : ∃ f : omitAddend.Display → omitAddend.Submission,
      ∀ i, addition.accepts i (omitAddend.readout (f (omitAddend.display i))) :=
    ⟨h.choose,fun i => h.choose_spec i.1 i.2⟩
  obtain ⟨o,okay⟩ := (fibres omitAddend).mp solver (0 : Nat)
  have h0 : Eq (α := Nat) (omitAddend.readout o) 0 := okay ((0,0) : Nat × Nat) rfl
  have h1 : Eq (α := Nat) (omitAddend.readout o) 1 := okay ((0,1) : Nat × Nat) rfl
  omega

namespace BijectionGap

/-- A word of fixed length with independently observable bit positions. -/
abbrev Bits (n : Nat) := Fin n → Bool

/-- Exclusive-or of all the bits in a word. -/
def parity : {n : Nat} → Bits n → Bool
  | 0, _ => false
  | n+1, word => Bool.xor (word 0) (parity (fun i : Fin n => word i.succ))

/-- Replace the first bit with parity and retain the remaining coordinates. -/
def scramble (word : Bits (n+1)) : Bits (n+1) :=
  Fin.cases (parity word) (fun i => word i.succ)

/-- The scrambled display has parity equal to the original first bit. -/
theorem parity_scramble (word : Bits (n+1)) : parity (scramble word) = word 0 := by
  change Bool.xor (parity word) (parity (fun i : Fin n => word i.succ)) = word 0
  rw [parity]
  cases word 0 <;> cases parity (fun i : Fin n => word i.succ) <;> rfl

/-- Applying the display scrambling twice recovers the original word. -/
theorem scramble_involutive (word : Bits (n+1)) : scramble (scramble word) = word := by
  funext i
  induction i using Fin.cases with
  | zero => exact parity_scramble word
  | succ j => rfl

/-- Flipping a single bit flips the parity and leaves all other bits fixed. -/
theorem parity_sensitive (word : Bits n) (j : Fin n) :
    ∃ other : Bits n, (∀ i, i ≠ j → other i = word i) ∧ parity other = !parity word := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      refine ⟨Fin.cases (!word 0) (fun i => word i.succ), ?_, ?_⟩
      · intro i neq
        induction i using Fin.cases with
        | zero => exact (neq rfl).elim
        | succ i => rfl
      · simp only [parity, Fin.cases_zero, Fin.cases_succ]
        cases word 0 <;> cases parity (fun i : Fin n => word i.succ) <;> rfl
    | succ j =>
      obtain ⟨tail,same,flip⟩ := ih (fun i => word i.succ) j
      refine ⟨Fin.cases (word 0) tail, ?_, ?_⟩
      · intro i neq
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact same i (fun eq => neq (congrArg Fin.succ eq))
      · simp only [parity, Fin.cases_zero, Fin.cases_succ, flip]
        cases word 0 <;> cases parity (fun i : Fin n => word i.succ) <;> rfl

/-- Read the first coordinate of a fixed-length nonempty bit word. -/
def firstBit (n : Nat) : Task :=
  ⟨Bits (n+1),Bool,⟨fun _ => false⟩,fun i o => o = i 0,fun i => ⟨i 0,rfl⟩⟩

/-- Display a word through the parity-encoding bijection for the first-bit task. -/
def parityPort (n : Nat) : Port (firstBit n) :=
  ⟨Bits (n+1),Bool,scramble,id⟩

/-- The identity and scrambled displays each have exactly one preimage per word. -/
theorem bijective_displays (n : Nat) :
    (∀ x : Bits (n+1), ∃ i : Bits (n+1), (identityPort (firstBit n)).display i = x ∧
      ∀ j, (identityPort (firstBit n)).display j = x → j = i) ∧
    (∀ x : Bits (n+1), ∃ i : Bits (n+1), (parityPort n).display i = x ∧
      ∀ j, (parityPort n).display j = x → j = i) := by
  constructor
  · intro x
    exact ⟨x,rfl,fun _ eq => eq⟩
  · intro x
    refine ⟨scramble x,scramble_involutive x,fun i eq => ?_⟩
    change scramble i = x at eq
    exact (scramble_involutive i).symm.trans (congrArg scramble eq)

/-- Reading the parity of the scrambled display solves the first-bit task. -/
theorem parity_port_realizes (word : Bits (n+1)) :
    (firstBit n).accepts word ((parityPort n).readout (parity ((parityPort n).display word))) :=
  parity_scramble word

/-- The inspected coordinates on a terminating run must determine its answer
among all displays. With the bijection, every displayed word is possible. -/
theorem parity_requires_every_bit (solve : Bits (n+1) → Bool)
    (correct : ∀ i, (firstBit n).accepts i ((parityPort n).readout (solve ((parityPort n).display i))))
    (word : Bits (n+1)) (seen : Fin (n+1) → Prop)
    (determined : ∀ other, (∀ j, seen j → other j = word j) → solve other = solve word) :
    ∀ j, seen j := by
  classical
  have answer (x : Bits (n+1)) : solve x = parity x := by
    have h := correct (scramble x)
    change solve (scramble (scramble x)) = parity x at h
    simpa only [scramble_involutive] using h
  intro j
  apply Classical.byContradiction
  intro missing
  obtain ⟨other,same,flip⟩ := parity_sensitive word j
  have eq := determined other (fun i read => same i (fun h => missing (h ▸ read)))
  rw [answer other,answer word,flip] at eq
  cases h : parity word <;> simp [h] at eq

/-- The identity display can be solved by reading its first coordinate alone. -/
theorem identity_head_suffices :
    ∃ solve : Bits (n+1) → Bool,
      (∀ w, (firstBit n).accepts w ((identityPort (firstBit n)).readout
        (solve ((identityPort (firstBit n)).display w)))) ∧
      ∀ w w', (∀ k, k = 0 → w k = w' k) → solve w = solve w' :=
  ⟨fun w => w 0,fun _ => rfl,fun _ _ same => same 0 rfl⟩

/-- A correct observation-restricted solver must inspect the first coordinate. -/
theorem identity_head_required (solve : Bits (n+1) → Bool)
    (correct : ∀ w, (firstBit n).accepts w ((identityPort (firstBit n)).readout
      (solve ((identityPort (firstBit n)).display w))))
    (word : Bits (n+1)) (seen : Fin (n+1) → Prop)
    (determined : ∀ other, (∀ j, seen j → other j = word j) → solve other = solve word) :
    seen 0 := by
  classical
  apply Classical.byContradiction
  intro missing
  let other : Bits (n+1) := Fin.cases (!word 0) (fun i => word i.succ)
  have eq := determined other (by
    intro j read
    induction j using Fin.cases with
    | zero => exact (missing read).elim
    | succ j => rfl)
  have answer (w : Bits (n+1)) : solve w = w 0 := correct w
  rw [answer other,answer word] at eq
  change (!(word 0)) = word 0 at eq
  cases h : word 0 <;> simp [h] at eq

end BijectionGap

namespace Reversal

/-- A word of four modular bits for the reversal task. -/
abbrev Word := Bit × Bit × Bit × Bit

private def reverseWord (i : Word) : Word := (i.2.2.2,i.2.2.1,i.2.1,i.1)

/-- Return the four input bits in reverse order. -/
def reversal : Task :=
  ⟨Word,Word,⟨(0,0,0,0)⟩,fun i o => o = reverseWord i,fun i => ⟨reverseWord i,rfl⟩⟩

/-- The array and stack methods receive the same display and submission interface. -/
def frozenPort : Port reversal := identityPort reversal

private def arrayIn (i : Word) : Array Bit := #[i.1,i.2.1,i.2.2.1,i.2.2.2]
private def arrayCore (cells : Array Bit) : Array Bit :=
  (cells.swapIfInBounds 0 3).swapIfInBounds 1 2
private def arrayOut (cells : Array Bit) : Word :=
  (cells[0]!,cells[1]!,cells[2]!,cells[3]!)

private def stackIn (i : Word) : List Bit := [i.1,i.2.1,i.2.2.1,i.2.2.2]
private def stackCore (input : List Bit) : List Bit :=
  input.foldl (fun stack bit => bit :: stack) []
private def stackOut : List Bit → Word
  | a :: b :: c :: d :: _ => (a,b,c,d)
  | _ => (0,0,0,0)

/-- The array and stack implementations of reversal. -/
inductive Method | array | stack deriving DecidableEq

private def reversalBill (u : NQ) : FourCost := { FourCost.workOnly u with mem := nq 6 }

-- arrayBill and stackBill are stipulated trace bills at the task-contract layer.
private def arrayBill : FourCost := reversalBill (nq 20)
private def stackBill : FourCost := reversalBill (nq 12)

private def traceStep {X Y : Type} (f : X → Y) (bill : FourCost) : Step FourCost Bool X Y :=
  fun s x => some (f x,s,bill)

private def reversalStep {X : Type} (load : Word → X) (execute : X → X)
    (unload : X → Word) (coreBill : FourCost) : Step FourCost Bool Word Word :=
  convert costMonoid (ports := fun _ : Unit => frozenPort) (tag := ())
    (traceStep load (FourCost.workOnly (nq 4))) (traceStep execute coreBill) (traceStep unload (FourCost.workOnly (nq 4)))

private theorem reversal_step {X : Type} (load : Word → X) (execute : X → X)
    (unload : X → Word) (coreBill : FourCost)
    (correct : ∀ i, unload (execute (load i)) = reverseWord i) (s : Bool) (i : Word) :
    reversalStep load execute unload coreBill s i =
      some (reverseWord i,s,((FourCost.workOnly (nq 4)).add coreBill).add (FourCost.workOnly (nq 4))) := by
  obtain ⟨x,r,k,y,w,u,z,final,fee,ei,ec,eo,ran,ok⟩ :=
    convert_sound costMonoid (ports := fun _ : Unit => frozenPort) (tag := ())
      (traceStep load (FourCost.workOnly (nq 4))) (traceStep execute coreBill) (traceStep unload (FourCost.workOnly (nq 4)))
      (fun _ x y _ => y = execute x) s i
      ⟨load i,s,FourCost.workOnly (nq 4),rfl⟩
      (fun x r _ _ => ⟨execute x,r,coreBill,rfl,rfl⟩)
      (by
        intro x r k y w input solved
        change some (load i,s,FourCost.workOnly (nq 4)) = some (x,r,k) at input
        cases input
        exact ⟨unload y,w,FourCost.workOnly (nq 4),rfl,solved ▸ correct i⟩)
  change z = reverseWord i at ok
  change some (load i,s,FourCost.workOnly (nq 4)) = some (x,r,k) at ei
  cases ei
  cases ec
  cases eo
  exact ok ▸ ran

private def arrayStep := reversalStep arrayIn arrayCore arrayOut (reversalBill (nq 12))
private def stackStep := reversalStep stackIn stackCore stackOut (reversalBill (nq 4))

/-- Run the chosen implementation through its input and output conversions. -/
def runReversal (state : Bool) (_ : Unit) (method : Method) (word : Word) : Option (Word × Bool × FourCost) :=
  match method with
  | .array => arrayStep state word
  | .stack => stackStep state word

private def methodBill : Method → FourCost
  | .array => arrayBill
  | .stack => stackBill

/-- Each method returns the reversal with its full stipulated trace bill. -/
theorem reversal_run (state : Bool) (method : Method) (word : Word) :
    runReversal state () method word = some (reverseWord word,state,methodBill method) := by
  cases method with
  | array =>
    change arrayStep state word = some (reverseWord word,state,arrayBill)
    unfold arrayStep
    rw [reversal_step _ _ _ _ (fun _ => rfl)]
    unfold arrayBill reversalBill FourCost.add FourCost.workOnly
    congr 4 <;> decide +kernel
  | stack =>
    change stackStep state word = some (reverseWord word,state,stackBill)
    unfold stackStep
    rw [reversal_step _ _ _ _ (fun _ => rfl)]
    unfold stackBill reversalBill FourCost.add FourCost.workOnly
    congr 4 <;> decide +kernel

private def course (taught : Method) :
    PortCandidate FourCost Continuation (fun _ : Unit => frozenPort) (id : Unit → Unit) Unit Bool (fun _ => Method) where
  interp :=
    { use := fun s _ f => s = true ∧ f = taught
      run := runReversal }
  init _ := false
  front s _ := s = false
  learn s _ := if s then none else some (true,FourCost.lesson (nq 1))
  learn_front s _ _ _ h := by cases s <;> first | rfl | contradiction
  allowed _ _ _ := True
  fee _ _ _ _ := FourCost.zero

/-- Teach the array reversal method in one lesson. -/
def ArrayCourse {Continuation : Type} := course (Continuation := Continuation) .array

/-- Teach the stack reversal method in one lesson. -/
def StackCourse {Continuation : Type} := course (Continuation := Continuation) .stack

private theorem course_call {taught : Method} {s tag f r k} {i : Word} :
    call (course (Continuation := Empty) taught).interp s tag f i = some (r,k) ↔
      s = true ∧ f = taught ∧ r = s ∧ k = methodBill taught := by
  cases tag
  constructor
  · intro called
    obtain ⟨⟨state,rfl⟩,y,run,_⟩ := (exact_call (course (Continuation := Empty) taught).interp (input := i)).mp called
    change runReversal s () f i = some (y,r,k) at run
    rw [reversal_run] at run
    cases run
    exact ⟨state,rfl,rfl,rfl⟩
  · rintro ⟨state,rfl,eq,rfl⟩
    subst r
    exact (exact_call (course (Continuation := Empty) f).interp (input := i)).mpr
      ⟨⟨state,rfl⟩,reverseWord i,reversal_run s f i,rfl⟩

private theorem bills_order : stackBill.le arrayBill := by
  exact ⟨by decide,by decide,by decide +kernel,by decide⟩

/-- Replacing the array method with the stack method preserves passing under every downward limit. -/
theorem stack_inclusion {cohort} {demand : Demand Unit Continuation} {limit peakLimit} (down : Downward orderedCost limit)
    (pass : Pass orderedCost peakBound (compile ArrayCourse) cohort demand limit peakLimit) :
    Pass orderedCost peakBound (compile StackCourse) cohort demand limit peakLimit := by
  apply pass_transport_blocks orderedCost peakBound (sourceOps := compile ArrayCourse) (targetOps := compile StackCourse)
    (fun _ => reversal.inhabited) (fun _ _ => Method.stack)
    (within := fun _ => True) (relatedStates := Eq) (lessonBlock := fun a => [a]) (chargeRel := FourCost.le)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by intro h l k k' le check; exact ⟨down h l le check.1, fun a eq => FourCost.peakBound.fits_le le (check.2 a eq)⟩)
    FourCost.add_le_add ?_ ?_ (fun _ _ => rfl) (FourCost.le_refl _) ?_ pass
  · intro s s' a r u k z equal learn _ le
    subst s'
    cases s
    · change some (true,FourCost.lesson (nq 1)) = some (r,u) at learn
      cases learn
      exact ⟨true, z.add (FourCost.lesson (nq 1)), rfl, rfl, FourCost.add_le_add le (FourCost.le_refl _)⟩
    · contradiction
  · intro s s' t f i r u equal run _
    subst s'
    obtain ⟨trained, _, state, rfl⟩ := (course_call (taught := .array)).mp run
    exact ⟨r, stackBill, (course_call (taught := .stack)).mpr ⟨trained,rfl,state,rfl⟩,
      rfl, bills_order⟩
  · intro x _ p _ plays
    refine ⟨trivial, fun _ => FourCost.le_refl _, fun e he hx a eq => ?_⟩
    refine ⟨fun _ => True, trivial, fun _ _ _ _ => trivial, ?_⟩
    intro s _ v used opened
    have used' := (uses_map id id (fun _ => rfl) (fun _ => rfl) (fun _ _ => Method.stack) v demand p).mp used
    obtain ⟨r,k,learn,peak⟩ := (plays e he hx).2 a eq v false used' .start rfl
    change s = false at opened
    subst s
    exact ⟨r,k,learn,peak⟩

private def starts (_ : Unit) := True
private def workTwelve : Limit FourCost (fun _ : Unit => Word) (single (Continuation := Continuation)) := fun _ _ k => k.work ≤ nq 12

private theorem workTwelve_down : Downward orderedCost (workTwelve (Continuation := Continuation)) :=
  by
  intro _ _ _ _ le limit
  exact Rat.le_trans le.2.2.1 limit

private theorem reversal_leaf (taught : Method) (L : Limit FourCost (fun _ : Unit => Word) (single (Continuation := Continuation))) :
    Pass orderedCost peakBound (compile (course taught)) starts (single (Continuation := Continuation)) L none ↔
      ∀ i : Word, L .root [⟨(),i⟩] ((FourCost.lesson (nq 1)).add (methodBill taught)) := by
  constructor
  · intro pass i
    obtain ⟨p,_,plays⟩ := pass () ⟨(),trivial,rfl⟩
    obtain ⟨⟨r,z,fold,calls⟩,_⟩ := plays ⟨(),trivial⟩ rfl
    obtain ⟨w,u,run,check,_⟩ := calls () rfl i
    obtain ⟨rfl,_,_,rfl⟩ := (course_call (taught := taught)).mp run
    change Study orderedCost (compile (course taught)) p.1 false (FourCost.zero.add FourCost.zero) =
      some (true,z) at fold
    rw [FourCost.zero_add] at fold
    cases lessons : p.1 with
    | nil => simp [lessons,Study] at fold
    | cons a tail =>
      rw [lessons] at fold
      change Study orderedCost (compile (course taught)) tail true (FourCost.zero.add (FourCost.lesson (nq 1))) =
        some (true,z) at fold
      rw [FourCost.zero_add] at fold
      cases tail with
      | nil => cases fold; exact check.1
      | cons b rest => contradiction
  · intro check x _
    refine ⟨plan [()] taught,trivial,fun _ _ => ⟨?_,by simp⟩⟩
    refine ⟨true,FourCost.lesson (nq 1),?_,fun t _ i => ?_⟩
    · change some (true,(FourCost.zero.add FourCost.zero).add (FourCost.lesson (nq 1))) = _
      rw [FourCost.zero_add,FourCost.zero_add]
    · cases t
      exact ⟨true,methodBill taught,
        (course_call (taught := taught)).mpr ⟨rfl,rfl,rfl,rfl⟩,
        ⟨check i, by simp⟩, fun _ impossible => impossible.elim⟩

/-- A downward work cap of twelve separates the stack course from the array course. -/
theorem reversal_separator :
    Pass orderedCost peakBound (compile StackCourse) starts (single (Continuation := Continuation)) workTwelve none ∧
      ¬ Pass orderedCost peakBound (compile ArrayCourse) starts (single (Continuation := Continuation)) workTwelve none := by
  refine ⟨(reversal_leaf .stack workTwelve).mpr (fun _ => by
    change ((FourCost.lesson (nq 1)).add stackBill).work ≤ nq 12
    decide +kernel), ?_⟩
  intro pass
  exact (by decide +kernel : ¬ ((FourCost.lesson (nq 1)).add arrayBill).work ≤ nq 12)
    ((reversal_leaf .array workTwelve).mp pass (0,0,0,0))

private def workExactlyTwenty : Limit FourCost (fun _ : Unit => Word) (single (Continuation := Continuation)) :=
  fun _ _ k => k.work = nq 20

/-- The exact work-twenty test reverses the comparison and fails downward closure. -/
theorem reversal_nondownward_contrast :
    ¬ Downward orderedCost (workExactlyTwenty (Continuation := Continuation)) ∧
      Pass orderedCost peakBound (compile ArrayCourse) starts (single (Continuation := Continuation)) workExactlyTwenty none ∧
      ¬ Pass orderedCost peakBound (compile StackCourse) starts (single (Continuation := Continuation)) workExactlyTwenty none := by
  refine ⟨?_, (reversal_leaf .array workExactlyTwenty).mpr (fun _ => by
    change ((FourCost.lesson (nq 1)).add arrayBill).work = nq 20
    decide +kernel), ?_⟩
  · intro down
    exact (by decide +kernel : stackBill.work ≠ nq 20)
      (down .root [] bills_order (by decide +kernel : arrayBill.work = nq 20))
  · intro pass
    exact (by decide +kernel : ((FourCost.lesson (nq 1)).add stackBill).work ≠ nq 20)
      ((reversal_leaf .stack workExactlyTwenty).mp pass (0,0,0,0))

/-- The stack course strictly dominates the array course over admitted tests. -/
theorem stack_strictly_dominates_array :
    PortStrictDominates orderedCost peakBound (StackCourse (Continuation := Continuation)) ArrayCourse (Admitted orderedCost) :=
  ⟨fun ⟨_, _, _, _⟩ ⟨admitted, passed⟩ => ⟨admitted, stack_inclusion admitted.2 passed⟩,
    ⟨starts, single, workTwelve, none⟩,
    ⟨⟨⟨(), trivial⟩, workTwelve_down⟩, reversal_separator.1⟩,
    fun failed => reversal_separator.2 failed.2⟩

end Reversal

end Contracts.Controls
