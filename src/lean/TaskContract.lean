import Comparison
open Comparison

/-! Task admission and shared-port comparison for T1–T3. -/

namespace Contracts

structure Task where
  I : Type
  O : Type
  inhabited : Nonempty I
  R : I → O → Prop
  total : ∀ i, ∃ o, R i o
structure Port (a : Task) where
  X : Type
  Y : Type
  display : a.I → X
  readout : Y → a.O
variable {T S E U V : Type} {A : T → Task} {M : T → Type}
structure Interpreter (P : ∀ t, Port (A t)) (S : Type) (M : T → Type) where
  use : S → (t : T) → M t → Prop
  run : S → (t : T) → M t → (P t).X → Option ((P t).Y × S × Cost)
variable {P : ∀ t, Port (A t)} (v : Interpreter P S M)
open Classical in
noncomputable def call (s : S) (t : T) (f : M t) (i : (A t).I) : Option (S × Cost) :=
  if v.use s t f then
    match v.run s t f ((P t).display i) with
    | some (y,r,k) => if (A t).R i ((P t).readout y) then some (r,k) else none
    | none => none
  else none
theorem exact_call {s t f i r k} :
    call v s t f i = some (r,k) ↔ v.use s t f ∧ ∃ y,
      v.run s t f ((P t).display i) = some (y,r,k) ∧ (A t).R i ((P t).readout y) := by
  unfold call
  split <;> grind
def TotalAt (s : S) (t : T) (f : M t) :=
  v.use s t f ∧ ∀ i, ∃ y r k, v.run s t f ((P t).display i) = some (y,r,k) ∧
    (A t).R i ((P t).readout y)
open Classical in
theorem total_call (all : ∀ s t f, v.use s t f → TotalAt v s t f) (s t f i) :
    call v s t f i = if v.use s t f then
      (v.run s t f ((P t).display i)).map Prod.snd else none := by
  by_cases lic : v.use s t f
  · obtain ⟨y,r,k,run,ok⟩ := (all s t f lic).2 i
    simp [call, lic, run, ok]
  · simp [call, lic]

structure PortCandidate (P : ∀ t, Port (A t)) (view : E → U) (V S : Type) (M : T → Type) where
  interp : Interpreter P S M
  init : E → S
  front : S → V → Prop
  learn : S → V → Option (S × Cost)
  learn_front : ∀ s a r k, learn s a = some (r,k) → front s a
  allowed : U → (q : Demand T) → Prescription V M q → Prop
  fee : U → (q : Demand T) → Prescription V M q → Path → Cost
variable {view : E → U} (C : PortCandidate P view V S M)
noncomputable def compile : Ops view V S (fun t => (A t).I) M :=
  ⟨C.init, C.front, C.learn, C.learn_front, call C.interp, C.allowed, C.fee⟩
def PortDominates {V' S' : Type} (D : PortCandidate P view V' S' M) (C : PortCandidate P view V S M)
    (tests : (E → Prop) → Demand T → Limit (fun t => (A t).I) → Option NQ → Prop) :=
  ∀ H q L bound, tests H q L bound → Pass (compile C) H q L bound → Pass (compile D) H q L bound
variable {tests : (E → Prop) → Demand T → Limit (fun t => (A t).I) → Option NQ → Prop}

def PortStrictDominates {V' S' : Type} (D : PortCandidate P view V' S' M)
    (C : PortCandidate P view V S M)
    (tests : (E → Prop) → Demand T → Limit (fun t => (A t).I) → Option NQ → Prop) :=
  PortDominates D C tests ∧ ∃ H q L bound, tests H q L bound ∧
    Pass (compile D) H q L bound ∧ ¬ Pass (compile C) H q L bound

theorem portDominates_refl : PortDominates C C tests := fun _ _ _ _ _ h => h

theorem portDominates_trans {V' S' V'' S'' : Type}
    {B : PortCandidate P view V S M} {C : PortCandidate P view V' S' M}
    {D : PortCandidate P view V'' S'' M} (hd : PortDominates D C tests)
    (hc : PortDominates C B tests) : PortDominates D B tests :=
  fun H q L b test pass => hd H q L b test (hc H q L b test pass)

theorem portStrictDominates_irrefl : ¬ PortStrictDominates C C tests :=
  fun ⟨_, _, _, _, _, _, pass, fail⟩ => fail pass

theorem portStrictDominates_trans {V' S' V'' S'' : Type}
    {B : PortCandidate P view V S M} {C : PortCandidate P view V' S' M}
    {D : PortCandidate P view V'' S'' M} (hd : PortStrictDominates D C tests)
    (hc : PortStrictDominates C B tests) : PortStrictDominates D B tests := by
  obtain ⟨H,q,L,b,test,pass,fail⟩ := hd.2
  exact ⟨portDominates_trans hd.1 hc.1, H,q,L,b,test,pass,
    fun h => fail (hc.1 H q L b test h)⟩

theorem passNode_total {L c n tags d child h s k log}
    {p : Prescription V M (.node n tags d child)}
    (pass : PassNode (compile C) L c (.node n tags d child) p h s k log) :
    ∃ r z, Study (compile C) p.1 s (k.add (c h)) = some (r,z) ∧
      ∀ j, TotalAt C.interp r (tags j) (p.2.1 j) := by
  obtain ⟨r,z,fold,calls⟩ := pass
  refine ⟨r,z,fold,fun j => ?_⟩
  obtain ⟨i₀⟩ := (A (tags j)).inhabited
  obtain ⟨_,_,eq,_⟩ := calls j i₀
  refine ⟨((exact_call C.interp).mp eq).1,fun i => ?_⟩
  obtain ⟨r',u,run,_⟩ := calls j i
  obtain ⟨y,out,ok⟩ := ((exact_call C.interp).mp run).2
  exact ⟨y,r',u,out,ok⟩
theorem pass_total {H L bound n tags d child}
    (pass : Pass (compile C) H (.node n tags d child) L bound) :
    ∀ x, (∃ e, H e ∧ view e = x) →
      ∃ p : Prescription V M (.node n tags d child), C.allowed x _ p ∧
        ∀ e, H e → view e = x →
          ∃ r z, Study (compile C) p.1 (C.init e) (Cost.zero.add (C.fee x _ p [])) =
            some (r,z) ∧ ∀ j, TotalAt C.interp r (tags j) (p.2.1 j) := by
  intro x occupied
  obtain ⟨p,allowed,plays⟩ := pass x occupied
  exact ⟨p,allowed,fun e he hx => passNode_total C (plays e he hx).1⟩

theorem reach_restriction_iff {I : T → Type} (o restricted : Ops view V S I M)
    (init : restricted.init = o.init) (front : restricted.front = o.front)
    (learn : restricted.learn = o.learn)
    (sub : ∀ s t f i r k, restricted.call s t f i = some (r,k) →
      o.call s t f i = some (r,k)) :
    (∀ e b s, Reach o e b s ↔ Reach restricted e b s) ↔
    (∀ e b s t f i r k, Reach restricted e b s → k.l ≤ b →
      o.call s t f i = some (r,k) → restricted.call s t f i ≠ some (r,k) →
      Reach restricted e b r) := by
  classical
  constructor
  · intro equal e b s t f i r k reached fits run _
    exact (equal e b r).mp (.step ((equal e b s).mpr reached) fits (.inr ⟨t,f,i,run⟩))
  · intro closed e b s
    constructor
    · intro reached
      induction reached with
      | start => rw [← init]; exact .start
      | @step s r k _ fits action ih =>
        rcases action with ⟨a,opened,studied⟩ | ⟨t,f,i,run⟩
        · exact .step ih fits (.inl ⟨a,front.symm ▸ opened,learn.symm ▸ studied⟩)
        · by_cases kept : restricted.call s t f i = some (r,k)
          · exact .step ih fits (.inr ⟨t,f,i,kept⟩)
          · exact closed e b s t f i r k ih fits run kept
    · intro reached
      induction reached with
      | start => rw [init]; exact .start
      | step _ fits action ih =>
        rcases action with ⟨a,opened,studied⟩ | ⟨t,f,i,run⟩
        · exact .step ih fits (.inl ⟨a,front ▸ opened,learn ▸ studied⟩)
        · exact .step ih fits (.inr ⟨t,f,i,sub _ _ _ _ _ _ run⟩)

theorem fibres {a : Task} (p : Port a) :
    (∃ f : p.X → p.Y, ∀ i, a.R i (p.readout (f (p.display i)))) ↔
    ∀ x, ∃ y, ∀ i, p.display i = x → a.R i (p.readout y) := by
  constructor
  · exact fun ⟨f,hf⟩ x => ⟨f x, fun i h => h ▸ hf i⟩
  · exact fun h => ⟨fun x => (h x).choose, fun i => (h (p.display i)).choose_spec i rfl⟩

theorem fibres_range_iff {a : Task} (p : Port a) :
    (∀ x, ∃ y, ∀ i, p.display i = x → a.R i (p.readout y)) ↔
    (∀ x, (∃ i, p.display i = x) → ∃ y, ∀ i, p.display i = x → a.R i (p.readout y)) := by
  classical
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  by_cases reached : ∃ i, p.display i = x
  · exact h x reached
  · obtain ⟨i₀⟩ := a.inhabited
    obtain ⟨y,_⟩ := h (p.display i₀) ⟨i₀,rfl⟩
    exact ⟨y,fun i eq => (reached ⟨i,eq⟩).elim⟩

variable {X Y Z Proposal : Type}
abbrev Step (S X Y : Type) := S → X → Option (Y × S × Cost)
def composeStep (first : Step S X Y) (second : Step S Y Z) : Step S X Z := fun s x =>
  (first s x).bind fun (y,r,k) => (second r y).map fun (z,w,u) => (z,w,k.add u)
theorem compose_sound (first : Step S X Y) (second : Step S Y Z)
    (Entry : S → X → Prop) (D₂ : S → Y → Prop) (H₁ : S → X → Y → S → Prop)
    (H₂ : S → Y → Z → S → Prop) (Goal : S → X → Z → S → Prop)
    (one : ∀ s x, Entry s x → ∃ y r k, first s x = some (y,r,k) ∧ H₁ s x y r)
    (two : ∀ r y, D₂ r y → ∃ z w u, second r y = some (z,w,u) ∧ H₂ r y z w)
    (link : ∀ s x y r, Entry s x → H₁ s x y r → D₂ r y ∧ ∀ z w, H₂ r y z w → Goal s x z w)
    {s x} (start : Entry s x) :
    ∃ y r k z w u, first s x = some (y,r,k) ∧ second r y = some (z,w,u) ∧
      composeStep first second s x = some (z,w,k.add u) ∧ Goal s x z w := by
  obtain ⟨y,r,k,e₁,h₁⟩ := one s x start
  obtain ⟨domain,done⟩ := link s x y r start h₁
  obtain ⟨z,w,u,e₂,h₂⟩ := two r y domain
  exact ⟨y,r,k,z,w,u,e₁,e₂,by simp [composeStep,e₁,e₂],done z w h₂⟩

theorem pure_compose_necessary {I M O : Type}
    {R₁ : I → M → Prop} {R₂ : M → O → Prop} {R : I → O → Prop}
    (first : ∀ i, ∃ m, R₁ i m) (second : ∀ m, ∃ o, R₂ m o)
    (sound : ∀ (f : I → M) (g : M → O), (∀ i, R₁ i (f i)) → (∀ m, R₂ m (g m)) → ∀ i, R i (g (f i))) :
    ∀ i m o, R₁ i m → R₂ m o → R i o := by
  classical
  intro i m o hm ho
  let f := fun x => if x = i then m else (first x).choose
  let g := fun y => if y = m then o else (second y).choose
  have hf (x) : R₁ x (f x) := by
    by_cases h : x = i
    · simpa [f,h] using hm
    · simpa [f,h] using (first x).choose_spec
  have hg (y) : R₂ y (g y) := by
    by_cases h : y = m
    · simpa [g,h] using ho
    · simpa [g,h] using (second y).choose_spec
  simpa [f,g] using sound f g hf hg i

variable (attempt : Option Proposal × S × Cost) (check : S → Proposal → Option Y × S × Cost)
def screen : Option Y × S × Cost :=
  match attempt with
  | (none,r,k) => (none,r,k)
  | (some guess,r,k) => let (out,w,u) := check r guess; (out,w,k.add u)
variable (fallback : S → Option (Y × S × Cost))
def recover : Option (Y × S × Cost) :=
  match screen attempt check with
  | (some y,r,k) => some (y,r,k)
  | (none,r,k) => (fallback r).map fun (z,w,u) => (z,w,k.add u)
theorem recover_sound (Goal : Y → S → Prop)
    (accept : ∀ y r k, screen attempt check = (some y,r,k) → Goal y r)
    (retry : ∀ r k, screen attempt check = (none,r,k) →
      ∃ z w u, fallback r = some (z,w,u) ∧ Goal z w) :
    ∃ y w total, recover attempt check fallback = some (y,w,total) ∧ Goal y w ∧
      (screen attempt check = (some y,w,total) ∨ ∃ r k u,
        screen attempt check = (none,r,k) ∧ fallback r = some (y,w,u) ∧ total = k.add u) := by
  obtain ⟨out,r,k,h⟩ : ∃ out r k, screen attempt check = (out,r,k) := ⟨_,_,_,rfl⟩
  cases out with
  | some y => exact ⟨y,r,k,by simp [recover,h],accept y r k h,.inl h⟩
  | none =>
    obtain ⟨z,w,u,eq,ok⟩ := retry r k h
    exact ⟨z,w,k.add u,by simp [recover,h,eq],ok,.inr ⟨r,k,u,h,eq,rfl⟩⟩

theorem recover_decline (check : S → Proposal → Option Y × S × Cost)
    {fallback : S → Option (Y × S × Cost)} {r z w k u}
    (run : fallback r = some (z,w,u)) :
    recover (none,r,k) check fallback = some (z,w,k.add u) := by
  simp [recover,screen,run]

theorem recover_accept {check : S → Proposal → Option Y × S × Cost}
    (fallback : S → Option (Y × S × Cost)) {guess r y w k u}
    (run : check r guess = (some y,w,u)) :
    recover (some guess,r,k) check fallback = some (y,w,k.add u) := by
  simp [recover,screen,run]

theorem recover_reject {check : S → Proposal → Option Y × S × Cost}
    {fallback : S → Option (Y × S × Cost)} {guess r w z final k u fee}
    (run : check r guess = (none,w,u)) (retry : fallback w = some (z,final,fee)) :
    recover (some guess,r,k) check fallback = some (z,final,(k.add u).add fee) := by
  simp [recover,screen,run,retry]

variable {t : T} (conv_in : Step S (P t).X X) (core : Step S X Y) (conv_out : Step S Y (P t).Y)
def convert := composeStep (composeStep conv_in core) conv_out
theorem convert_sound (J : S → X → Y → S → Prop) (s : S) (i : (A t).I)
    (input : ∃ x r k, conv_in s ((P t).display i) = some (x,r,k))
    (solve : ∀ x r k, conv_in s ((P t).display i) = some (x,r,k) →
      ∃ y w u, core r x = some (y,w,u) ∧ J r x y w)
    (output : ∀ x r k y w, conv_in s ((P t).display i) = some (x,r,k) → J r x y w →
      ∃ z final fee, conv_out w y = some (z,final,fee) ∧ (A t).R i ((P t).readout z)) :
    ∃ x r k y w u z final fee, conv_in s ((P t).display i) = some (x,r,k) ∧
      core r x = some (y,w,u) ∧ conv_out w y = some (z,final,fee) ∧
      convert conv_in core conv_out s ((P t).display i) = some (z,final,(k.add u).add fee) ∧
      (A t).R i ((P t).readout z) := by
  obtain ⟨x,r,k,ei⟩ := input
  obtain ⟨y,w,u,ec,hj⟩ := solve x r k ei
  obtain ⟨z,final,fee,eo,ok⟩ := output x r k y w ei hj
  exact ⟨x,r,k,y,w,u,z,final,fee,ei,ec,eo,by simp [convert,composeStep,ei,ec,eo],ok⟩

namespace Controls

local instance (a b : NQ) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

private def nq (r : Rat) (h : 0 ≤ r := by decide) : NQ := ⟨r,h⟩
private def work (u : NQ) : Cost := { Cost.zero with u }
private def lesson (l : NQ) : Cost := { Cost.zero with p := nq 1, l }

private def identityPort (a : Task) : Port a := ⟨a.I,a.O,id,id⟩

private def single : Demand Unit :=
  .node 0 (fun _ => ()) (fun _ => 0) (fun _ j => j.elim0)

private def plan {M : Unit → Type} (as : List Unit) (f : M ()) :
    Prescription Unit M single := (as,fun _ => f,fun _ j => j.elim0)

theorem always_failing_noNode {L c n tags d child h s k log}
    {p : Prescription V M (.node n tags d child)}
    (fails : ∀ r j x, C.interp.run r (tags j) (p.2.1 j) x = none) :
    ¬ PassNode (compile C) L c (.node n tags d child) p h s k log := by
  intro pass
  obtain ⟨r,_,_,all⟩ := passNode_total C pass
  let j : Fin (n+1) := 0
  obtain ⟨i⟩ := (A (tags j)).inhabited
  obtain ⟨y,w,u,run,_⟩ := (all j).2 i
  rw [fails r j] at run
  contradiction

abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
abbrev Bit := Fin 2

private def adjacent {n : Nat} (i : Triple n) : Bit × Bit :=
  (Fin.ofNat 2 (i.1.val + i.2.1.val), Fin.ofNat 2 (i.2.1.val + i.2.2.val))

def X1 : Task :=
  ⟨Triple 2, Bit × Bit, ⟨(0,0,0)⟩, fun i o => o = adjacent i, fun i => ⟨adjacent i,rfl⟩⟩

def X1Larger : Task :=
  ⟨Triple 3, Bit × Bit, ⟨(0,0,0)⟩, fun i o => o = adjacent i, fun i => ⟨adjacent i,rfl⟩⟩

private def writer (a : Task) (write : a.I → Option a.O) :
    PortCandidate (fun _ : Unit => identityPort a) (id : Unit → Unit) Unit Unit (fun _ => Unit) where
  interp := ⟨fun _ _ _ => True, fun _ _ _ i => (write i).map fun o => (o,(),Cost.zero)⟩
  init := id
  front _ _ := False
  learn _ _ := none
  learn_front _ _ _ _ h := by contradiction
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

def Ones := writer X1 (fun _ => some (1,1))

def BinaryOnly := writer X1Larger fun i =>
  if i.1.val < 2 ∧ i.2.1.val < 2 ∧ i.2.2.val < 2 then some (adjacent i) else none

theorem ones_examples :
    call Ones.interp () () () (0,1,0) = some ((),Cost.zero) ∧
    call Ones.interp () () () (1,0,1) = some ((),Cost.zero) := by
  constructor <;> exact (exact_call Ones.interp).mpr ⟨trivial,(1,1),rfl,rfl⟩

theorem ones_not_total : ¬ TotalAt Ones.interp () () () := by
  intro total
  obtain ⟨y,r,k,run,ok⟩ := total.2 (0,0,0)
  change some ((1,1),(),Cost.zero) = some (y,r,k) at run
  cases run
  exact (by decide : (1,1) ≠ adjacent ((0,0,0) : Triple 2)) ok

private def widen (i : Triple 2) : Triple 3 :=
  (i.1.castLE (by decide), i.2.1.castLE (by decide), i.2.2.castLE (by decide))

theorem binaryOnly_binary (i : Triple 2) :
    call BinaryOnly.interp () () () (widen i) = some ((),Cost.zero) := by
  refine (exact_call BinaryOnly.interp).mpr ⟨trivial,adjacent (widen i),?_,rfl⟩
  have small : (widen i).1.val < 2 ∧ (widen i).2.1.val < 2 ∧ (widen i).2.2.val < 2 :=
    ⟨i.1.isLt,i.2.1.isLt,i.2.2.isLt⟩
  change (if (widen i).1.val < 2 ∧ (widen i).2.1.val < 2 ∧ (widen i).2.2.val < 2
    then some (adjacent (widen i)) else none).map (fun o => (o,(),Cost.zero)) = _
  rw [ite_eq_left small]
  rfl

theorem binaryOnly_not_total : ¬ TotalAt BinaryOnly.interp () () () := by
  intro total
  obtain ⟨_,_,_,run,_⟩ := total.2 (2,0,0)
  change none = some _ at run
  contradiction

private theorem unitMethod_noNode
    {a : Task} {p₀ : ∀ _ : Unit, Port a}
    {C : PortCandidate p₀ (id : Unit → Unit) Unit Unit (fun _ => Unit)}
    (bad : ¬ TotalAt C.interp () () ()) {L c n tags d child h s k log}
    {p : Prescription Unit (fun _ => Unit) (.node n tags d child)} :
    ¬ PassNode (compile C) L c (.node n tags d child) p h s k log := by
  intro pass
  obtain ⟨r,_,_,all⟩ := passNode_total C pass
  have total := all 0
  cases r
  cases tags 0
  cases p.2.1 0
  exact bad total

theorem ones_noNode {L c n tags d child h s k log}
    {p : Prescription Unit (fun _ : Unit => Unit) (.node n tags d child)} :
    ¬ PassNode (compile Ones) L c (.node n tags d child) p h s k log :=
  unitMethod_noNode ones_not_total

theorem binaryOnly_noNode {L c n tags d child h s k log}
    {p : Prescription Unit (fun _ : Unit => Unit) (.node n tags d child)} :
    ¬ PassNode (compile BinaryOnly) L c (.node n tags d child) p h s k log :=
  unitMethod_noNode binaryOnly_not_total

namespace OffPlan

inductive Stage | entry | detour | ready

private def task : Task := ⟨Bool,Unit,⟨false⟩,fun _ _ => True,fun _ => ⟨(),trivial⟩⟩

private def learn : Stage → Unit → Option (Stage × Cost)
  | .entry, _ => some (.ready,lesson (nq 1))
  | .detour, _ => some (.ready,lesson (nq 2))
  | .ready, _ => none

def course : PortCandidate (fun _ : Unit => identityPort task)
    (id : Unit → Unit) Unit Stage (fun _ => Bool) where
  interp :=
    { use := fun _ _ _ => True
      run := fun s _ f i => match s, f, i with
        | .entry, false, true => some ((),.detour,Cost.zero)
        | .ready, true, _ => some ((),.ready,Cost.zero)
        | _, _, _ => none }
  init _ := .entry
  front s a := ∃ out, learn s a = some out
  learn := learn
  learn_front _ _ _ _ h := ⟨_,h⟩
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

noncomputable def filtered : Ops (id : Unit → Unit) Unit Stage (fun _ : Unit => Bool) (fun _ => Bool) :=
  { compile course with call := fun s t f i => if f then call course.interp s t f i else none }

private def starts (_ : Unit) := True
private def unlimited : Limit (fun _ : Unit => Bool) := fun _ _ _ => True

theorem partial_attempt :
    call course.interp .entry () false true = some (.detour,Cost.zero) ∧
    call course.interp .entry () false false = none := by
  exact ⟨(exact_call course.interp).mpr ⟨trivial,(),rfl,trivial⟩, by simp [call,course,identityPort,id]⟩

theorem detour_reachable : Reach (compile course) () (nq 1) .detour :=
  .step .start (by decide) (.inr ⟨(),false,true,partial_attempt.1⟩)

theorem faithful_delivers : Deliver (compile course) starts single unlimited := by
  intro x _
  refine ⟨plan [()] true,trivial,fun _ _ _ => ⟨?_,by simp⟩⟩
  refine ⟨.ready,lesson (nq 1),?_,fun _ _ => ⟨.ready,Cost.zero,?_,by simp [unlimited],fun j => j.elim0⟩⟩
  · change some (Stage.ready,(Cost.zero.add Cost.zero).add (lesson (nq 1))) = _
    rw [Cost.zero_add,Cost.zero_add]
  · exact (exact_call course.interp).mpr ⟨trivial,(),rfl,trivial⟩

theorem faithful_rejects : ¬ Pass (compile course) starts single unlimited (some (nq 1)) := by
  intro pass
  obtain ⟨p,_,plays⟩ := pass () ⟨(),trivial,rfl⟩
  obtain ⟨node,ready⟩ := plays () trivial rfl
  cases as : p.1 with
  | nil =>
    obtain ⟨r, z, fold, calls⟩ := node
    rw [as] at fold
    change some (Stage.entry,Cost.zero.add Cost.zero) = some (r,z) at fold
    cases fold
    obtain ⟨_,_,run,_⟩ := calls 0 false
    obtain ⟨_,eq,_⟩ := ((exact_call course.interp).mp run).2
    cases f : p.2.1 0 <;> simp [course,identityPort,id,f] at eq
  | cons a tail =>
    have used : Uses a single p := .inl (as ▸ List.mem_cons_self)
    obtain ⟨r,k,run,peak⟩ := ready (nq 1) rfl a used .detour detour_reachable ⟨_,rfl⟩
    change some (Stage.ready,lesson (nq 2)) = some (r,k) at run
    cases run
    exact (by decide : ¬ (lesson (nq 2)).l ≤ nq 1) peak

private theorem filtered_no_detour {s} (reached : Reach filtered () (nq 1) s) :
    s ≠ .detour := by
  induction reached with
  | start => exact Stage.noConfusion
  | @step s r k _ _ action ih =>
    rcases action with ⟨a,_,run⟩ | ⟨t,f,i,run⟩
    · change learn s a = some (r,k) at run
      cases s <;> cases run <;> exact Stage.noConfusion
    · change (if f then call course.interp s t f i else none) = some (r,k) at run
      cases f
      · contradiction
      · obtain ⟨_,eq,_⟩ := ((exact_call course.interp).mp run).2
        cases s <;> cases eq <;> exact Stage.noConfusion

theorem filtered_passes : Pass filtered starts single unlimited (some (nq 1)) := by
  intro x _
  refine ⟨plan [()] true,trivial,fun e _ _ => ⟨?_,?_⟩⟩
  · refine ⟨.ready,lesson (nq 1),?_,fun _ i => ⟨.ready,Cost.zero,?_,?_,fun j => j.elim0⟩⟩
    · change some (Stage.ready,(Cost.zero.add Cost.zero).add (lesson (nq 1))) = _
      rw [Cost.zero_add,Cost.zero_add]
    · exact (exact_call course.interp).mpr ⟨trivial,(),rfl,trivial⟩
    · exact ⟨trivial,fun _ eq => by cases eq; decide +kernel⟩
  · intro b eq a _ s reached opened
    cases eq
    cases e
    cases s with
    | entry => exact ⟨.ready,lesson (nq 1),rfl,by decide⟩
    | detour => exact (filtered_no_detour reached rfl).elim
    | ready => obtain ⟨_,run⟩ := opened; cases run

end OffPlan

inductive Greeting | hello | goodMorning

def translate : Task where
  I := Greeting
  O := String
  inhabited := ⟨.hello⟩
  R
    | .hello, s => s = "hola"
    | .goodMorning, s => s = "buenos días" ∨ s = "buen día"
  total
    | .hello => ⟨"hola",rfl⟩
    | .goodMorning => ⟨"buen día",.inr rfl⟩

private def punctuate (s : String) := "¡" ++ s ++ "!"

def exclaim : Task :=
  ⟨String,String,⟨""⟩,fun s o => o = punctuate s,fun s => ⟨punctuate s,rfl⟩⟩

private def greetingGoal (i : Greeting) (o : String) :=
  ∃ s, translate.R i s ∧ exclaim.R s o

theorem exclaim_any_translate {S : Type} (first : Step S Greeting String)
    (realizes : ∀ s i, ∃ m r k, first s i = some (m,r,k) ∧ translate.R i m)
    (s : S) (i : Greeting) :
    ∃ m r k, first s i = some (m,r,k) ∧
      composeStep first (fun w x => some (punctuate x,w,work (nq 1))) s i =
        some (punctuate m,r,k.add (work (nq 1))) ∧ greetingGoal i (punctuate m) := by
  obtain ⟨m,r,k,z,w,u,run,next,composed,goal⟩ :=
    compose_sound first (fun w x => some (punctuate x,w,work (nq 1)))
      (fun _ _ => True) (fun _ _ => True) (fun _ i m _ => translate.R i m)
      (fun _ m o _ => exclaim.R m o) (fun _ i o _ => greetingGoal i o)
      (fun s i _ => realizes s i) (fun r m _ => ⟨punctuate m,r,work (nq 1),rfl,rfl⟩)
      (fun _ _ m _ _ hm => ⟨trivial,fun _ _ ho => ⟨m,hm,ho⟩⟩) (s := s) (x := i) trivial
  cases next
  exact ⟨m,r,k,run,composed,goal⟩

private abbrev pluralDomain (m : String) := m = "hola" ∨ m = "buenos días"

private def pluralOnly : Step Unit String String := fun s m =>
  if m = "hola" ∨ m = "buenos días" then some (punctuate m,s,work (nq 1)) else none

theorem plural_rejects_singular :
    translate.R .goodMorning "buen día" ∧ ¬ pluralDomain "buen día" ∧
      pluralOnly () "buen día" = none :=
  ⟨.inr rfl,by change ¬ ("buen día" = "hola" ∨ "buen día" = "buenos días"); decide,rfl⟩

theorem plural_contract_link_fails :
    ¬ ∀ i m, translate.R i m → pluralDomain m :=
  fun link => plural_rejects_singular.2.1 (link .goodMorning "buen día" plural_rejects_singular.1)

private def pluralChoice : Greeting → String
  | .hello => "hola"
  | .goodMorning => "buenos días"

private def pluralTranslate : Step Unit Greeting String :=
  fun s i => some (pluralChoice i,s,work (nq 1))

private def H₁ (_ : Unit) (i : Greeting) (m : String) (_ : Unit) := m = pluralChoice i

theorem plural_refined_composition (i : Greeting) :
    ∃ o k, composeStep pluralTranslate pluralOnly () i = some (o,(),k) ∧ greetingGoal i o := by
  obtain ⟨_,_,k,o,w,u,_,_,run,goal⟩ :=
    compose_sound pluralTranslate pluralOnly (fun _ _ => True) (fun _ => pluralDomain) H₁
      (fun _ m o _ => exclaim.R m o) (fun _ i o _ => greetingGoal i o)
      (fun s i _ => ⟨pluralChoice i,s,work (nq 1),rfl,rfl⟩)
      (fun r m hm => ⟨punctuate m,r,work (nq 1),by
        change (if pluralDomain m then _ else _) = _
        rw [ite_eq_left hm],rfl⟩)
      (by
        intro _ i m _ _ hm
        change m = pluralChoice i at hm
        subst m
        cases i
        · exact ⟨.inl rfl,fun _ _ h => ⟨"hola",rfl,h⟩⟩
        · exact ⟨.inr rfl,fun _ _ h => ⟨"buenos días",.inl rfl,h⟩⟩)
      (s := ()) (x := i) trivial
  cases w
  exact ⟨o,k.add u,run,goal⟩

namespace Multiplication

abbrev Byte := Fin 256

private def zeroAttempt (a : Byte) : Option Unit × Unit × Cost :=
  (if a = 0 then some () else none,(),work (nq 3))

private def emitZero (_ _ : Unit) : Option Byte × Unit × Cost :=
  (some 0,(),work (nq 1))

private def generalProduct (a b : Byte) (_ : Unit) : Option (Byte × Unit × Cost) :=
  some (a*b,(),work (nq 5))

def multiply (a b : Byte) := recover (zeroAttempt a) emitZero (generalProduct a b)

theorem zero_bill {a : Byte} (b : Byte) (zero : a = 0) :
    multiply a b = some (0,(),work (nq 4)) := by
  change recover (zeroAttempt a) emitZero (generalProduct a b) = _
  rw [show zeroAttempt a = (some (),(),work (nq 3)) by simp [zeroAttempt,zero]]
  rw [recover_accept (generalProduct a b) (check := emitZero)
    (guess := ()) (r := ()) (u := work (nq 1)) rfl]
  unfold Cost.add work
  congr 4 <;> decide +kernel

theorem nonzero_bill {a : Byte} (b : Byte) (nonzero : a ≠ 0) :
    multiply a b = some (a*b,(),work (nq 8)) := by
  change recover (zeroAttempt a) emitZero (generalProduct a b) = _
  rw [show zeroAttempt a = (none,(),work (nq 3)) by simp [zeroAttempt,nonzero]]
  rw [recover_decline emitZero (fallback := generalProduct a b)
    (r := ()) (z := a*b) (w := ()) (u := work (nq 5)) rfl]
  unfold Cost.add work
  congr 4 <;> decide +kernel

theorem multiply_correct (a b : Byte) : ∃ k, multiply a b = some (a*b,(),k) := by
  have accept (y r k) (accepted : screen (zeroAttempt a) emitZero = (some y,r,k)) :
      y = a*b := by
    by_cases h : a = 0
    · subst a
      change (some 0,(),(work (nq 3)).add (work (nq 1))) = (some y,r,k) at accepted
      cases accepted
      apply Fin.ext
      change 0 = (0 * b.val) % 256
      simp
    · simp [zeroAttempt,h,screen] at accepted
  obtain ⟨y,w,k,run,correct,_⟩ := recover_sound (zeroAttempt a) emitZero (generalProduct a b)
    (fun y (_ : Unit) => y = a*b) accept (fun _ _ _ => ⟨a*b,(),work (nq 5),rfl,rfl⟩)
  cases w
  exact ⟨k,correct ▸ run⟩

end Multiplication

namespace ThreeBranch

inductive Stage | attempted | checked | fallbackAfterAttempt | fallbackAfterCheck

private def makeAttempt (guess : Option Bool) : Option Bool × Stage × Cost :=
  (guess,.attempted,work (nq 1))

private def checkGuess (_ : Stage) (guess : Bool) : Option Bool × Stage × Cost :=
  (if guess then some true else none,.checked,work (nq 2))

private def runFallback : Stage → Option (Bool × Stage × Cost)
  | .attempted => some (true,.fallbackAfterAttempt,work (nq 4))
  | .checked => some (true,.fallbackAfterCheck,work (nq 4))
  | _ => none

def run (guess : Option Bool) := recover (makeAttempt guess) checkGuess runFallback

theorem decline :
    run none = some (true,.fallbackAfterAttempt,(work (nq 1)).add (work (nq 4))) :=
  recover_decline checkGuess rfl

theorem accept :
    run (some true) = some (true,.checked,(work (nq 1)).add (work (nq 2))) :=
  recover_accept runFallback (check := checkGuess) (r := .attempted) (guess := true) rfl

theorem reject :
    run (some false) =
      some (true,.fallbackAfterCheck,((work (nq 1)).add (work (nq 2))).add (work (nq 4))) :=
  recover_reject (check := checkGuess) (fallback := runFallback) (r := .attempted) (guess := false)
    (w := .checked) rfl rfl

theorem reject_sound : ∃ total, run (some false) = some (true,.fallbackAfterCheck,total) := by
  obtain ⟨y,w,total,ran,⟨rfl,rfl⟩,_⟩ :=
    recover_sound (makeAttempt (some false)) checkGuess runFallback
      (fun y w => y = true ∧ w = .fallbackAfterCheck)
      (by intro y r k eq; cases eq)
      (by intro r k eq; cases eq; exact ⟨true,.fallbackAfterCheck,work (nq 4),rfl,rfl,rfl⟩)
  exact ⟨total,ran⟩

end ThreeBranch

private def singleton : Task :=
  ⟨Unit,Nat,⟨()⟩,fun _ o => o = 1,fun _ => ⟨1,rfl⟩⟩

private def unwritable : Port singleton := ⟨Unit,Unit,id,fun _ => (0 : Nat)⟩

theorem abstract_answer_not_writable :
    (∀ i, ∃ o, singleton.R i o) ∧ ¬ ∃ f : unwritable.X → unwritable.Y,
      ∀ i, singleton.R i (unwritable.readout (f (unwritable.display i))) := by
  refine ⟨singleton.total,fun h => ?_⟩
  obtain ⟨y,hy⟩ := (fibres unwritable).mp h ()
  have impossible : (0 : Nat) = 1 := hy () rfl
  contradiction

inductive Color | red | blue | green

private def colors : Color → Color → Prop
  | .red, o => o = .red ∨ o = .blue
  | .blue, o => o = .blue ∨ o = .green
  | .green, o => o = .red ∨ o = .green

private def colorTask : Task where
  I := Color
  O := Color
  inhabited := ⟨.red⟩
  R := colors
  total
    | .red => ⟨.red,.inl rfl⟩
    | .blue => ⟨.blue,.inl rfl⟩
    | .green => ⟨.green,.inr rfl⟩

private def collapsed : Port colorTask := ⟨Unit,Color,fun _ => (),id⟩

theorem colors_pairwise : ∀ i j, ∃ o, colors i o ∧ colors j o := by
  intro i j
  cases i <;> cases j <;>
    first | (refine ⟨.red,?_⟩; simp [colors]; done)
          | (refine ⟨.blue,?_⟩; simp [colors]; done)
          | (refine ⟨.green,?_⟩; simp [colors]; done)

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

theorem omitted_addend_impossible : ¬ ∃ f : Nat → Nat, ∀ a b, f a = a+b := by
  intro h
  have solver : ∃ f : omitAddend.X → omitAddend.Y,
      ∀ i, addition.R i (omitAddend.readout (f (omitAddend.display i))) :=
    ⟨h.choose,fun i => h.choose_spec i.1 i.2⟩
  obtain ⟨o,okay⟩ := (fibres omitAddend).mp solver (0 : Nat)
  have h0 : Eq (α := Nat) (omitAddend.readout o) 0 := okay ((0,0) : Nat × Nat) rfl
  have h1 : Eq (α := Nat) (omitAddend.readout o) 1 := okay ((0,1) : Nat × Nat) rfl
  omega

namespace BijectionGap

abbrev Bits (n : Nat) := Fin n → Bool

def parity : {n : Nat} → Bits n → Bool
  | 0, _ => false
  | n+1, word => Bool.xor (word 0) (parity (fun i : Fin n => word i.succ))

def scramble (word : Bits (n+1)) : Bits (n+1) :=
  Fin.cases (parity word) (fun i => word i.succ)

theorem parity_scramble (word : Bits (n+1)) : parity (scramble word) = word 0 := by
  change Bool.xor (parity word) (parity (fun i : Fin n => word i.succ)) = word 0
  rw [parity]
  cases word 0 <;> cases parity (fun i : Fin n => word i.succ) <;> rfl

theorem scramble_involutive (word : Bits (n+1)) : scramble (scramble word) = word := by
  funext i
  induction i using Fin.cases with
  | zero => exact parity_scramble word
  | succ j => rfl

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

def firstBit (n : Nat) : Task :=
  ⟨Bits (n+1),Bool,⟨fun _ => false⟩,fun i o => o = i 0,fun i => ⟨i 0,rfl⟩⟩

def parityPort (n : Nat) : Port (firstBit n) :=
  ⟨Bits (n+1),Bool,scramble,id⟩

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

theorem parity_port_realizes (word : Bits (n+1)) :
    (firstBit n).R word ((parityPort n).readout (parity ((parityPort n).display word))) :=
  parity_scramble word

/-- The inspected coordinates on a terminating run must determine its answer
among all displays. With the bijection, every displayed word is possible. -/
theorem parity_requires_every_bit (solve : Bits (n+1) → Bool)
    (correct : ∀ i, (firstBit n).R i ((parityPort n).readout (solve ((parityPort n).display i))))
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

theorem identity_head_suffices :
    ∃ solve : Bits (n+1) → Bool,
      (∀ w, (firstBit n).R w ((identityPort (firstBit n)).readout
        (solve ((identityPort (firstBit n)).display w)))) ∧
      ∀ w w', (∀ k, k = 0 → w k = w' k) → solve w = solve w' :=
  ⟨fun w => w 0,fun _ => rfl,fun _ _ same => same 0 rfl⟩

theorem identity_head_required (solve : Bits (n+1) → Bool)
    (correct : ∀ w, (firstBit n).R w ((identityPort (firstBit n)).readout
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

abbrev Word := Bit × Bit × Bit × Bit

private def reverseWord (i : Word) : Word := (i.2.2.2,i.2.2.1,i.2.1,i.1)

def reversal : Task :=
  ⟨Word,Word,⟨(0,0,0,0)⟩,fun i o => o = reverseWord i,fun i => ⟨reverseWord i,rfl⟩⟩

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

inductive Method | array | stack deriving DecidableEq

private def reversalBill (u : NQ) : Cost := { work u with m := nq 6 }

-- arrayBill and stackBill are stipulated C1 trace bills pending C1 operational semantics.
private def arrayBill : Cost := reversalBill (nq 20)
private def stackBill : Cost := reversalBill (nq 12)

private def traceStep {X Y : Type} (f : X → Y) (bill : Cost) : Step Bool X Y :=
  fun s x => some (f x,s,bill)

private def reversalStep {X : Type} (load : Word → X) (execute : X → X)
    (unload : X → Word) (coreBill : Cost) : Step Bool Word Word :=
  convert (P := fun _ : Unit => frozenPort) (t := ())
    (traceStep load (work (nq 4))) (traceStep execute coreBill) (traceStep unload (work (nq 4)))

private theorem reversal_step {X : Type} (load : Word → X) (execute : X → X)
    (unload : X → Word) (coreBill : Cost)
    (correct : ∀ i, unload (execute (load i)) = reverseWord i) (s : Bool) (i : Word) :
    reversalStep load execute unload coreBill s i =
      some (reverseWord i,s,((work (nq 4)).add coreBill).add (work (nq 4))) := by
  obtain ⟨x,r,k,y,w,u,z,final,fee,ei,ec,eo,ran,ok⟩ :=
    convert_sound (P := fun _ : Unit => frozenPort) (t := ())
      (traceStep load (work (nq 4))) (traceStep execute coreBill) (traceStep unload (work (nq 4)))
      (fun _ x y _ => y = execute x) s i
      ⟨load i,s,work (nq 4),rfl⟩
      (fun x r _ _ => ⟨execute x,r,coreBill,rfl,rfl⟩)
      (by
        intro x r k y w input solved
        change some (load i,s,work (nq 4)) = some (x,r,k) at input
        cases input
        exact ⟨unload y,w,work (nq 4),rfl,solved ▸ correct i⟩)
  change z = reverseWord i at ok
  change some (load i,s,work (nq 4)) = some (x,r,k) at ei
  cases ei
  cases ec
  cases eo
  exact ok ▸ ran

private def arrayStep := reversalStep arrayIn arrayCore arrayOut (reversalBill (nq 12))
private def stackStep := reversalStep stackIn stackCore stackOut (reversalBill (nq 4))

def runReversal (s : Bool) (_ : Unit) (f : Method) (i : Word) : Option (Word × Bool × Cost) :=
  match f with
  | .array => arrayStep s i
  | .stack => stackStep s i

private def methodBill : Method → Cost
  | .array => arrayBill
  | .stack => stackBill

theorem reversal_run (s : Bool) (f : Method) (i : Word) :
    runReversal s () f i = some (reverseWord i,s,methodBill f) := by
  cases f with
  | array =>
    change arrayStep s i = some (reverseWord i,s,arrayBill)
    unfold arrayStep
    rw [reversal_step _ _ _ _ (fun _ => rfl)]
    unfold arrayBill reversalBill Cost.add work
    congr 4 <;> decide +kernel
  | stack =>
    change stackStep s i = some (reverseWord i,s,stackBill)
    unfold stackStep
    rw [reversal_step _ _ _ _ (fun _ => rfl)]
    unfold stackBill reversalBill Cost.add work
    congr 4 <;> decide +kernel

private def course (taught : Method) :
    PortCandidate (fun _ : Unit => frozenPort) (id : Unit → Unit) Unit Bool (fun _ => Method) where
  interp :=
    { use := fun s _ f => s = true ∧ f = taught
      run := runReversal }
  init _ := false
  front s _ := s = false
  learn s _ := if s then none else some (true,lesson (nq 1))
  learn_front s _ _ _ h := by cases s <;> first | rfl | contradiction
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

def ArrayCourse := course .array
def StackCourse := course .stack

private theorem course_call {taught : Method} {s tag f r k} {i : Word} :
    call (course taught).interp s tag f i = some (r,k) ↔
      s = true ∧ f = taught ∧ r = s ∧ k = methodBill taught := by
  cases tag
  constructor
  · intro called
    obtain ⟨⟨state,rfl⟩,y,run,_⟩ := (exact_call (course taught).interp (i := i)).mp called
    change runReversal s () f i = some (y,r,k) at run
    rw [reversal_run] at run
    cases run
    exact ⟨state,rfl,rfl,rfl⟩
  · rintro ⟨state,rfl,eq,rfl⟩
    subst r
    exact (exact_call (course f).interp (i := i)).mpr
      ⟨⟨state,rfl⟩,reverseWord i,reversal_run s f i,rfl⟩

private def stackPlan : (q : Demand Unit) →
    Prescription Unit (fun _ => Method) q → Prescription Unit (fun _ => Method) q
  | .node _ _ _ child, (as,_,next) =>
    (as,fun _ => .stack,fun i j => stackPlan (child i j) (next i j))

private theorem stack_uses (q : Demand Unit) (p : Prescription Unit (fun _ => Method) q)
    {a} (used : Uses a q (stackPlan q p)) : Uses a q p := by
  induction q with
  | node n tags d child ih =>
    rcases used with mem | ⟨i,j,next⟩
    · exact .inl mem
    · exact .inr ⟨i,j,ih i j _ next⟩

private theorem study_cost {as s k k' r z'} (le : k'.le k)
    (fold : Study (compile StackCourse) as s k' = some (r,z')) :
    ∃ z, Study (compile ArrayCourse) as s k = some (r,z) ∧ z'.le z := by
  induction as generalizing s k k' with
  | nil =>
    cases fold
    exact ⟨k,rfl,le⟩
  | cons a as ih =>
    cases s
    · change Study (compile StackCourse) as true (k'.add (lesson (nq 1))) = _ at fold
      exact ih (Cost.add_le_add le (Cost.le_refl _)) fold
    · contradiction

private theorem stack_runs {L c q p h s k k' log}
    (pass : PassNode (compile ArrayCourse) L c q p h s k log) :
    PassNode (compile StackCourse) (fun _ _ _ => True) c q (stackPlan q p) h s k' log := by
  induction q generalizing h s k k' log with
  | node n tags d child ih =>
    obtain ⟨r,z,fold,calls⟩ := pass
    have replay : ∀ as s k k' r z,
        Study (compile ArrayCourse) as s k = some (r,z) →
        ∃ z', Study (compile StackCourse) as s k' = some (r,z') := by
      intro as s k k' r z folded
      induction as generalizing s k k' with
      | nil => cases folded; exact ⟨k',rfl⟩
      | cons a as ih =>
        cases s
        · exact ih true (k.add (lesson (nq 1))) (k'.add (lesson (nq 1))) folded
        · contradiction
    obtain ⟨z',fold'⟩ := replay p.1 s (k.add (c h)) (k'.add (c h)) r z fold
    refine ⟨r,z',fold',fun i x => ?_⟩
    obtain ⟨w,u,ran,_,children⟩ := calls i x
    have got := (course_call (taught := .array)).mp
      (show call ArrayCourse.interp r () (p.2.1 i) x = some (w,u) from ran)
    have ran' : call StackCourse.interp r () .stack x = some (w,stackBill) :=
      (course_call (taught := .stack)).mpr ⟨got.1,rfl,got.2.2.1,rfl⟩
    exact ⟨w,stackBill,ran',trivial,fun j => ih i j (children j)⟩

private theorem bills_order : stackBill.le arrayBill := by
  exact ⟨by decide,by decide,by decide +kernel,by decide⟩

private theorem stack_checks {L c q p h s k k' log h' log' total}
    (pass : PassNode (compile ArrayCourse) L c q p h s k log) (le : k'.le k)
    (check : CheckAt (compile StackCourse) c q (stackPlan q p) h s k' log h' log' total) :
    ∃ bill, CheckAt (compile ArrayCourse) c q p h s k log h' log' bill ∧ total.le bill := by
  induction q generalizing h s k k' log h' log' total with
  | node n tags d child ih =>
    obtain ⟨r,z,fold,calls⟩ := pass
    cases check with
    | here skl skr =>
      rename_i input i
      obtain ⟨_,matched,cost⟩ := study_cost (Cost.add_le_add le (Cost.le_refl _)) skl
      change Study (compile ArrayCourse) p.1 s (k.add (c h)) = _ at matched
      rw [fold] at matched
      cases matched
      obtain ⟨w,u,arl,_,_⟩ := calls i input
      have ar := (course_call (taught := .array)).mp arl
      have sk := (course_call (taught := .stack)).mp skr
      obtain ⟨_,_,_,rfl⟩ := ar
      obtain ⟨_,_,_,rfl⟩ := sk
      exact ⟨_,.here fold arl,Cost.add_le_add cost bills_order⟩
    | later skl skr next =>
      rename_i input i j
      obtain ⟨_,matched,cost⟩ := study_cost (Cost.add_le_add le (Cost.le_refl _)) skl
      change Study (compile ArrayCourse) p.1 s (k.add (c h)) = _ at matched
      rw [fold] at matched
      cases matched
      obtain ⟨w,u,arl,_,children⟩ := calls i input
      have ar := (course_call (taught := .array)).mp arl
      have sk := (course_call (taught := .stack)).mp skr
      obtain ⟨_,_,rfl,rfl⟩ := ar
      obtain ⟨_,_,rfl,rfl⟩ := sk
      obtain ⟨bill,matched,below⟩ := ih i j (children j) (Cost.add_le_add cost bills_order) next
      exact ⟨bill,.later fold arl matched,below⟩

theorem stack_inclusion {H q L b} (down : Downward L)
    (pass : Pass (compile ArrayCourse) H q L b) : Pass (compile StackCourse) H q L b := by
  apply pass_transport (o₁ := compile ArrayCourse) (o₂ := compile StackCourse) down ?_ pass
  intro x _ p _ plays
  refine ⟨stackPlan q p,trivial,fun e he hx => ?_⟩
  obtain ⟨node,ready⟩ := plays e he hx
  refine ⟨stack_runs node,fun _ _ _ => stack_checks node (Cost.le_refl _),?_⟩
  intro a eq v used s _ opened
  have start := ready a eq v (stack_uses q p used) false .start rfl
  obtain ⟨r,k,learn,peak⟩ := start
  change s = false at opened
  subst s
  exact ⟨r,k,learn,peak⟩

private def starts (_ : Unit) := True
private def workTwelve : Limit (fun _ : Unit => Word) := fun _ _ k => k.u ≤ nq 12

private theorem workTwelve_down : Downward workTwelve :=
  by
  intro _ _ _ _ le limit
  exact Rat.le_trans le.2.2.1 limit

theorem reversal_separator :
    Pass (compile StackCourse) starts single workTwelve none ∧
      ¬ Pass (compile ArrayCourse) starts single workTwelve none := by
  constructor
  · intro x _
    refine ⟨plan [()] .stack,trivial,fun _ _ _ => ⟨?_,by simp⟩⟩
    refine ⟨true,lesson (nq 1),?_,fun _ i => ⟨true,stackBill,?_,?_,fun j => j.elim0⟩⟩
    · change some (true,(Cost.zero.add Cost.zero).add (lesson (nq 1))) = _
      rw [Cost.zero_add,Cost.zero_add]
    · exact (course_call (taught := .stack)).mpr ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨by change ((lesson (nq 1)).add stackBill).u ≤ nq 12; decide +kernel,by simp⟩
  · intro pass
    obtain ⟨p,_,plays⟩ := pass () ⟨(),trivial,rfl⟩
    obtain ⟨⟨r,z,_,calls⟩,_⟩ := plays () trivial rfl
    obtain ⟨w,u,run,check,_⟩ := calls 0 (0,0,0,0)
    have bill := ((course_call (taught := .array)).mp run).2.2.2
    have enough := Rat.le_trans (Cost.le_add_right z u).2.2.1 check.1
    rw [bill] at enough
    exact (by decide +kernel : ¬ arrayBill.u ≤ nq 12) enough

theorem stack_strictDominates_array :
    PortStrictDominates StackCourse ArrayCourse (fun _ _ L _ => Downward L) :=
  ⟨fun _ _ _ _ => stack_inclusion, starts,single,workTwelve,none,workTwelve_down,
    reversal_separator.1,reversal_separator.2⟩

end Reversal

end Controls
end Contracts
