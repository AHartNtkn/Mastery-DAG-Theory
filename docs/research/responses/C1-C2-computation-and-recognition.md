**Decision C1–C2 research response (Rev 3 — fresh-audited ACCEPT)**

# What did the learner have to decide?

> **About an earlier comparison.** This analyzes Lean definitions that have since been removed or cut down. The present comparison is in [InkDAG.lean](../../../src/lean/InkDAG.lean). “Current” and “existing” below refer to the earlier definitions, so check a claim against the present ones before relying on it.

## 1. Intended distinctions

**C1.** Admit a method by exhibiting its execution under a common operational model. The evidence for output, effects and price must be the same run. **C2.** Specify which choice the prompt has already made. If the learner owes the choice, put it inside the procedure. **M1–M5.** Justify which operations can become routine, what was learned and what it cost to acquire. Correctness alone settles none of those prices ([modeling boundaries §2](../results/modeling-boundaries.md)).

Recommendation for [the register](archive/dag-improvement-issues.md) under [the charter](../charter.md) — keep [J1](J1-cross-dag-comparison-outcome.md) and [T1–T3](T1-T3-task-contracts-and-interfaces.md) unchanged. Demand operational evidence for their parameters. The machines below are small examples of that evidence. No claim about measured human effort follows.

## 2. Choices that change the answer

| Rival | Separating case | Decision |
|---|---|---|
| Any function of the display, even an effective one | A single host-language conditional can evaluate an entire search before emitting its first recorded instruction. | Require legal access and accounted computation down to an independently fixed basis. |
| Same final answer suffices for privacy | Read hidden credit to choose fast or slow code for the same answer. | Compare action prefixes, including stops and queries. |
| Separate tags for all cases | A timetable can route to the left or right lamp before the switch is inspected. | Use one mixed tag when routing is owed. |
| Always add a recognition surcharge | A single routine may solve both cases without classifying them. Even the lamp problem permits skipping the switch when both lamps are dark. | Charge actual operations. Prove necessity from the access model. |
| Take the maximum of isolated space bills | Copying two unary strokes then three needs five retained strokes plus the final test bit. Isolated peaks are three and four. | Measure the second piece in the first piece's live context. |

## 3. Operational contract

### General hypotheses

Fix these data across candidates in each comparison world. Separate a mathematical account of possible runs from a claim that an implementation realizes it.

1. **Effective basis.** Give finite descriptions of procedures, data representations, initial resources, legal actions, access modes, services and terminal forms. Mounting may attach supplied media by handle. Any nontrivial preparation must run as metered steps. Each reachable configuration has a finite representation. Supply uniform effective local rules on those representations, with their actual work exposed to the common meter. A compound instruction needs a cost-preserving expansion or an independently justified primitive/service contract covering the whole operation at the relevant sizes. No unbounded unit word by default. Include access to constants, instructions, dictionaries and advice. A partial computation may run forever. Its finite prefixes must still be generated effectively. Neither the external relation nor termination need be decidable by the learner.
2. **Information.** Write a configuration as persistent state s, fixed display x, call-local fixture l mounted from (s,x), and resident controller data w (including control location, retained answers and accessible scratch). Fix code f and public tag t before the instance. Start w at the prescribed entry, with handles to the permitted sources. At each step choose an action by the same deterministic rule δ(t,f,w). A read of x or obs(s) requests an allowed field through that rule. The response and the current resident data determine the next controller data. Meter both choice and update, expanding any nonprimitive processing. A history in a proof confers no ability to reread it. Tools receive only legally constructed queries and permitted public data. No hidden i, start e, grading result, proof, evaluator log, price, elapsed time or balance is a branch input. A permitted physical signal requires an explicit observation action and provenance independent of the private grader.
3. **Determinacy.** For the strong initial-observation guarantee require public congruence. Related physical configurations (equal public observations and display, equal resident data at entry) under the same action have equal public responses and successor resident data, and related physical successors. Match continuation with continuation, crash with crash, and halt with halt submitting exactly the same y. Include service state in this condition. Hidden updates and prices can differ. It suffices to preserve a relation containing all required initial pairs and implying equality of available observations. Compare executions of the same code, with licensing checked outside. If a paid diagnostic can reveal a previously hidden difference, only the equal-public-prefix law holds after entry up to the first differing response. That wider J1 experiment cannot claim identical complete traces from initial equality. Use the strong condition here. A disclosure changing the available task information requires revisiting the port.
4. **Meter.** On every transition j derive nonnegative rational preparation work pⱼ, execution work uⱼ, instantaneous demand lⱼ and maximum simultaneous live footprint mⱼ from the action, actual resources and its physical context. Require a uniform terminating meter computing these entries from finite transition data and fixed effective parameters, including any private physical facts it uses. A price of one or two according to whether an arbitrary encoded program halts violates this condition even if never disclosed. Include initial and terminal occupancy, transient allocations and releases, even for otherwise empty returns. For a finite trace τ use

   K(τ) = (Σ pⱼ, max lⱼ, Σ uⱼ, max mⱼ), with empty maxima zero.

   Specify measurement units, externally provided storage and the accounting boundary. Count live caller and callee cells together, sharing a physical cell once. Include saved continuations, partial output, progress, retained cues, query/reply buffers and conversions. Charge reading, constructing, sending, awaiting where relevant, receiving and checking tool results. Include service work/space or identify the externally assisted experiment and its explicit tariff. Demand is measured in the whole simultaneous context too. It need not equal either work or space. Keep persistent working data in subsequent contexts until released. A learning action includes its preparation, admission and practice. Ordinary calls here have p = 0. Charge necessary method selection there, with assignment production and navigation charged once where actually performed under J1.
5. **Residual cost.** Specify a common positive work floor ε per elementary deliberate control/access event in the chosen units, or prove a corresponding growing bound for blocks. Cover recognition, tests of applicability, dispatch, search progress, stopping checks, communication and coordination even when fused. For example require work ≥ εN for N such elementary events in any finite prefix, and positive measured space for each live storage unit. Require an unbounded search to entail unbounded metered progress, including inside services claimed as internal. Zero-direct-work steps cannot conceal unbounded computation. One sufficient discipline bounds their uninterrupted runs by a common constant between paid steps, including at both ends. These are effort hypotheses for the requested protection. Positivity of each individual price alone admits the summable schedule 2⁻ʲ.
6. **Projection.** For every licensed s,t,f and display x require

   run(s,t,f,x) = some(y,r,k) ⇔ ∃ finite legal terminal trace τ from (s,t,f,x) submitting y in r with k = K(τ).

   Use the actual deterministic execution, including any initialization, on both sides. Failure or divergence gives none. This is a graph specification, with no executable timeout inferred from Option. Take use(s,t,f) iff f ∈ Useₜ(B(e) ∪ L(s)). A hidden licensing test gates admission and cannot serve as a probe for fallback. Actual dependency checks and any public availability tests cost work. Preserve e and completed credits on calls, with L(r) ⊆ L(s). Apply the common baseline law and J1's separate earning condition on learning. Give every available method its real behavior even away from prescribed states.

By induction, equal public entries give equal deliberate actions, then equal responses and related successors, hence identical control and submission on every finite return, or matching nonreturn. Private prices are write-only to the evaluator. By [exact_call](../../../src/lean/TaskContract.lean), inserting the projection gives exactly licensed returning traces accepted by R, including individual successes of imperfect solvers. Thus the same steps generate off-plan Reach at every peak. At prescribed nodes passNode_total still requires full-domain success. No admission proof or cheap totality test is supplied by the projection itself.

**Composition.** Split a real trace at a handoff. Sums and maxima give K(αβ) = K(α).add(K(β)) by partition, provided β starts in the actual resulting context. Carry workspace in the internal Step state, projecting to S only at the outer boundary. For compose_sound include the handoff, for convert_sound both transports, and for recover_sound the attempt, any screening, dispatch and actual fallback, each exactly once. A returned decline can transfer control. Divergence cannot. A bounded attempt needs a paid stopping mechanism. Restoring a consumed input, write permission or workspace requires a legal operation. An outer failed call creates no J1 successor, so repeated attempts belong inside one call if recovery is owed.

### Lean 4.35.0 blueprint

Freeze one `basis i` per port for the whole comparison, including across courses. It owns mounting, the access channel, physical effects and the meter. Bind both courses to that same family when constructing their interpreters. A method supplies only a `Program`, with its own control type `State i f`. The interpreter fixes that program before receiving the display. The type permits different experimental worlds. Comparing two independently chosen bases would require separate justification.

`Basis.step` feeds the same accessed operand and pre-state to execution and pricing. Only execution produces replies and successors. `reprice` carries each run across arbitrary meter replacement, preserving every public event, terminal status and physical state. Apply it in both directions. Changing the learner state itself needs the additional `Public` law. `localAccess` compares single steps with equal accessed data at a fixed configuration. Its use across displays also requires matching fixtures.

The two synchronized lists in `Run` record public traffic and private charges. The controller cannot inspect either log. A cut retains its exact control location. A terminal step either crashes or submits. `toInterpreter` uses classical choice for the partial graph of submission and projects away the final fixture. The meter cannot inspect method-local control state. Admission therefore requires evidence that each reachable `act` and `upd` fits the charged operation, or an expansion into metered steps. An arbitrary Lean function could otherwise hide a search. Effective local rules, finite representations, control budgets and provenance remain experiment obligations. The three bases below use unit demand and no services.

```lean
import Comparison
import TaskContract
open Comparison Contracts
namespace Computation
variable {S L X Y Z W A B O : Type}

def traceCost (ks : List Cost) := ks.foldr Cost.add Cost.zero
theorem traceCost_append (a b : List Cost) :
    traceCost (a ++ b) = (traceCost a).add (traceCost b) := by
  induction a <;> simp_all [traceCost, Cost.zero_add, Cost.add_assoc]

-- inl is a reply, inr none a crash, inr (some y) a submission.
abbrev Signal (B Y : Type) := Sum B (Option Y)
structure Basis (S L X Y A B : Type) where
  Input : Type
  mount : S → X → L
  access : X → A → Input
  exec : Input → S → L → A → Signal B Y × S × L
  meter : Input → S → L → A → Cost
structure Program (W A B : Type) where
  entry : W
  act : W → A
  upd : W → B → W

variable (D : Basis S L X Y A B) (P : Program W A B)
def Basis.step (x : X) (c : S × L) (a : A) :=
  let i := D.access x a
  let z := D.exec i c.1 c.2 a
  (z.1,z.2,D.meter i c.1 c.2 a)
theorem localAccess {x y : X} (c : S × L) (a : A) (h : D.access x a = D.access y a) :
    D.step x c a = D.step y c a := by rw [Basis.step,Basis.step,h]
inductive Run (x : X) : W → S × L → List (A × Signal B Y) → Sum W (Option Y) →
    S × L → List Cost → Prop
  | cut {w c} : Run x w c [] (.inl w) c []
  | stop {w c y r k} : D.step x c (P.act w) = (.inr y,r,k) →
      Run x w c [(P.act w,.inr y)] (.inr y) r [k]
  | more {w c b u k es z r ks} : D.step x c (P.act w) = (.inl b,u,k) →
      Run x (P.upd w b) u es z r ks → Run x w c ((P.act w,.inl b)::es) z r (k::ks)
variable {D P} {x x' : X} {w : W} {c d r v : S × L} {es fs : List (A × Signal B Y)}
  {z z' : Sum W (Option Y)} {ks ls : List Cost}
theorem inlineBill {u} (h : Run D P x w c es (.inl u) d ks)
    (g : Run D P x u d fs z r ls) :
    Run D P x w c (es ++ fs) z r (ks ++ ls) ∧
    traceCost (ks ++ ls) = (traceCost ks).add (traceCost ls) := by
  refine ⟨?_,traceCost_append ..⟩
  generalize e : Sum.inl u = a at h
  induction h with
  | cut => cases e; exact g
  | stop => contradiction
  | more step _ ih => exact .more step (ih g e)
theorem prefixLaw (h : Run D P x w c es z r ks) (g : Run D P x' w d fs z' v ls)
    (len : es.length = fs.length)
    (same : es.dropLast.map Prod.snd = fs.dropLast.map Prod.snd) :
    es.map Prod.fst = fs.map Prod.fst := by
  induction h generalizing d fs z' v ls with
  | cut => cases g <;> simp_all
  | stop => cases g <;> simp_all
  | @more _ _ _ _ _ as _ _ _ _ _ ih =>
    cases g with
    | @more _ _ _ _ _ bs => cases as <;> cases bs <;> simp_all <;> grind
    | _ => simp_all

structure Public (D : Basis S L X Y A B) (obs : S → O) (R : S → S → Prop) : Prop where
  view : ∀ {s t}, R s t → obs s = obs t
  mount : ∀ {s t}, R s t → ∀ x, D.mount s x = D.mount t x
  law : ∀ {s t}, R s t → ∀ i l a,
    let p := D.exec i s l a
    let q := D.exec i t l a
    p.1 = q.1 ∧ R p.2.1 q.2.1 ∧ p.2.2 = q.2.2
theorem publicTrace {obs : S → O} {R} (p : Public D obs R) {s t l}
    (rel : R s t) (h : Run D P x w (s,l) es z r ks) :
    ∃ v ls, Run D P x w (t,l) es z (v,r.2) ls ∧ R r.1 v := by
  generalize e : (s,l) = c at h
  induction h generalizing s t l with
  | cut => cases e; exact ⟨_,_,.cut,rel⟩
  | @stop w c y r k step =>
    subst c
    have a := p.law rel (D.access x (P.act w)) l (P.act w)
    simp only [Basis.step,Prod.mk.injEq] at step
    dsimp only at a
    rw [step.1,step.2.1] at a
    exact ⟨_,_,.stop (by simp only [Basis.step,← a.1,a.2.2]; rfl),a.2.1⟩
  | @more w c b u k es z r ks step _ ih =>
    subst c
    have a := p.law rel (D.access x (P.act w)) l (P.act w)
    simp only [Basis.step,Prod.mk.injEq] at step
    dsimp only at a
    rw [step.1,step.2.1] at a
    obtain ⟨_,_,g,j⟩ := ih a.2.1 (l := u.2) rfl
    exact ⟨_,_,.more (by simp only [Basis.step,← a.1,a.2.2]; rfl) g,j⟩
theorem reprice (h : Run D P x w c es z r ks) (m : D.Input → S → L → A → Cost) :
    ∃ ls, Run {D with meter := m} P x w c es z r ls := by
  induction h with
  | cut => exact ⟨_,.cut⟩
  | stop e =>
    simp only [Basis.step,Prod.mk.injEq] at e
    exact ⟨_,.stop (by simp only [Basis.step,e.1,e.2.1]; rfl)⟩
  | more e _ ih =>
    obtain ⟨_,g⟩ := ih
    simp only [Basis.step,Prod.mk.injEq] at e
    exact ⟨_,.more (by simp only [Basis.step,e.1,e.2.1]; rfl) g⟩
theorem uniqueRun {y y'} (h : Run D P x w c es (.inr y) r ks)
    (g : Run D P x w c fs (.inr y') v ls) : y = y' ∧ r = v ∧ ks = ls := by
  generalize e : Sum.inr y = a at h
  induction h generalizing fs v ls <;> cases g <;> grind
section
variable {T : Type} {F : T → Task} {ports : ∀ i, Port (F i)} {M : T → Type}
  (basis : ∀ i, Basis S L (ports i).X (ports i).Y A B)
  {State : ∀ i, M i → Type} (code : ∀ i f, Program (State i f) A B)
  (use : S → (i : T) → M i → Prop)
def Returns (s : S) (i) (f : M i) (x : (ports i).X) (out : (ports i).Y × S × Cost) :=
  ∃ es ks l, Run (basis i) (code i f) x (code i f).entry (s,(basis i).mount s x)
    es (.inr (some out.1)) (out.2.1,l) ks ∧ out.2.2 = traceCost ks
open Classical in
noncomputable def toInterpreter : Interpreter ports S M :=
  ⟨use, fun s i f x => if h : ∃ o, Returns basis code s i f x o then some h.choose else none⟩
theorem exact_run {s i f x y r k} :
    (toInterpreter basis code use).run s i f x = some (y,r,k) ↔
    ∃ es ks l, Run (basis i) (code i f) x (code i f).entry (s,(basis i).mount s x)
      es (.inr (some y)) (r,l) ks ∧ k = traceCost ks := by
  change _ ↔ Returns basis code s i f x (y,r,k)
  simp only [toInterpreter]
  split
  · next h =>
    constructor
    · intro e
      exact Option.some.inj e ▸ h.choose_spec
    · rintro ⟨_,_,_,a,b⟩
      obtain ⟨_,_,_,c,d⟩ := h.choose_spec
      have := uniqueRun a c
      grind
  · grind
theorem transport {obs : S → O} {R} {s t i f x y r k}
    (p : Public (basis i) obs R) (rel : R s t)
    (h : (toInterpreter basis code use).run s i f x = some (y,r,k)) :
    ∃ v k', (toInterpreter basis code use).run t i f x = some (y,v,k') ∧ R r v := by
  obtain ⟨_,_,_,g,_⟩ := (exact_run ..).mp h
  obtain ⟨v,ls,j,a⟩ := publicTrace p rel g
  rw [p.mount rel] at j
  exact ⟨v,_,(exact_run ..).mpr ⟨_,_,_,j,rfl⟩,a⟩
theorem publicRun {obs : S → O} {R} {s t i} (f : M i) (x : (ports i).X) (y : (ports i).Y)
    (p : Public (basis i) obs R) (rel : R s t) :
    (∃ r k, (toInterpreter basis code use).run s i f x = some (y,r,k)) ↔
    (∃ v k', (toInterpreter basis code use).run t i f x = some (y,v,k')) := by
  have rev : Public (basis i) obs (fun a b => R b a) :=
    ⟨fun h => (p.view h).symm,fun h x => (p.mount h x).symm,fun h j l a =>
      let g := p.law h j l a
      ⟨g.1.symm,g.2.1,g.2.2.symm⟩⟩
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,_,g,_⟩ := transport basis code use p rel h
    exact ⟨_,_,g⟩
  · rintro ⟨_,_,h⟩
    obtain ⟨_,_,g,_⟩ := transport basis code use rev rel h
    exact ⟨_,_,g⟩
theorem fixedBill {obs : S → O} {R} {s t i f x y r k}
    (p : Public (basis i) obs R) (rel : R s t)
    (actual : ∃ z, (toInterpreter basis code use).run s i f x = some (z,r,k)) :
    (toInterpreter basis code use).run s i f x = some (y,r,k) ↔
    ∃ v k', (toInterpreter basis code use).run t i f x = some (y,v,k') ∧ R r v := by
  refine ⟨transport basis code use p rel,?_⟩
  rintro ⟨v,k',g,_⟩
  obtain ⟨z,h⟩ := actual
  obtain ⟨_,_,j,_⟩ := transport basis code use p rel h
  rw [g] at j
  cases j
  exact h
end

-- Index the current leading silent gap as well as the deliberate count.
inductive Paid (ε : Rat) (B : Nat) : Nat → Nat → List Cost → Prop
  | nil : Paid ε B 0 0 []
  | silent {i n ks k} : i < B → 0 ≤ k.u.val → Paid ε B i n ks → Paid ε B (i+1) n (k::ks)
  | pay {i n ks k} : ε ≤ k.u.val → Paid ε B i n ks → Paid ε B 0 (n+1) (k::ks)
theorem discounted {ε : Rat} {k : Cost} (res direct credit : NQ) (cap : credit.val ≤ 1)
    (floor : ε ≤ res.val) (law : k.u.val = res.val + (1-credit.val)*direct.val) :
    ε ≤ k.u.val := by
  have := Rat.mul_nonneg (show 0 ≤ 1-credit.val by grind) direct.property
  grind
theorem residual {ε : Rat} {B i n} (h : Paid ε B i n ks) :
    ε * n ≤ (traceCost ks).u.val ∧ i ≤ B ∧ ks.length ≤ n+B*n+i := by
  induction h with
  | nil => simp [traceCost, Cost.zero]
  | @silent i n ks k _ hk _ ih =>
    refine ⟨?_,by omega,by rw [List.length_cons]; omega⟩
    change _ ≤ k.u.val + (traceCost ks).u.val
    grind
  | @pay i n ks k hk _ ih =>
    refine ⟨?_,Nat.zero_le _,by rw [Nat.mul_succ,List.length_cons]; omega⟩
    change _ ≤ k.u.val + (traceCost ks).u.val
    rw [Rat.natCast_add, Rat.mul_add]
    grind

def q (n : Nat) : NQ := ⟨n, by exact_mod_cast Nat.zero_le n⟩
def cell (u m : Nat) : Cost := ⟨q 0,q 1,q u,q m⟩
theorem stack {m p : Nat} (h : m ≤ p) (u v : Nat) :
    (cell u m).add (cell v p) = cell (u+v) p := by
  have e : max (q m) (q p) = q p := by
    apply Subtype.ext
    change max (m : Rat) (p : Rat) = _
    rw [Rat.max_def, ite_eq_left (Rat.natCast_le_natCast.mpr h)]
    rfl
  unfold Cost.add cell
  rw [e]
  congr 1
  · exact Subtype.ext (Rat.zero_add 0)
  · exact Subtype.ext (Rat.natCast_add u v).symm

def hiddenView (_ : Bool) := ()
def related (_ _ : Bool) := True
namespace Latch
def task : Task := ⟨Unit,Bool,inferInstance,fun _ b => b = true,fun _ => ⟨_,rfl⟩⟩
def port (_ : Unit) : Port task := ⟨Unit,Bool,id,id⟩
def latch (_ : Unit) : Basis Bool Unit Unit Bool Bool Bool :=
  ⟨Unit,fun _ _ => (),fun _ _ => (),fun _ s _ a =>
    if a then (.inr (some true),s,()) else (.inl true,!s,()),
    fun _ s _ a => cell (if a || s then 1 else 2) 1⟩
def code (_ _ : Unit) : Program Bool Bool Bool := ⟨false,id,fun _ b => b⟩
def use (_ : Bool) (_ _ : Unit) := True
noncomputable def judge := toInterpreter (ports := port) (M := fun _ => Unit)
  (State := fun _ _ => Bool) latch code use
theorem privacy : Public (latch ()) hiddenView related :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ a => by cases a <;> exact ⟨rfl,trivial,rfl⟩⟩
theorem hidden :
    ∃ es ks ls r v, Run (latch ()) (code () ()) () false (false,()) es (.inr (some true)) (r,()) ks ∧
      Run (latch ()) (code () ()) () false (true,()) es (.inr (some true)) (v,()) ls ∧
      judge.run false () () () = some (true,r,traceCost ks) ∧
      judge.run true () () () = some (true,v,traceCost ls) ∧ r ≠ v ∧ traceCost ks ≠ traceCost ls := by
  have h : Run (latch ()) (code () ()) () false (false,())
      [(false,.inl true),(true,.inr (some true))] (.inr (some true)) (true,()) [cell 2 1,cell 1 1] :=
    .more rfl (.stop rfl)
  have g : Run (latch ()) (code () ()) () false (true,())
      [(false,.inl true),(true,.inr (some true))] (.inr (some true)) (false,()) [cell 1 1,cell 1 1] :=
    .more rfl (.stop rfl)
  have a : judge.run false () () () = some (true,true,traceCost [cell 2 1,cell 1 1]) :=
    (exact_run ..).mpr ⟨_,_,_,h,rfl⟩
  obtain ⟨v,k,b⟩ := (publicRun (ports := port) (M := fun _ => Unit) (State := fun _ _ => Bool)
    latch code use () () true privacy (show related false true from trivial)).mp ⟨_,_,a⟩
  obtain ⟨_,_,_,j,e⟩ := (exact_run ..).mp b
  obtain ⟨_,rv,ke⟩ := uniqueRun j g
  have : v = false := congrArg Prod.fst rv
  subst v
  rw [e,ke] at b
  refine ⟨_,_,_,_,_,h,g,a,b,by decide,?_⟩
  intro eq
  exact absurd (congrArg (fun c => c.u.val) eq) (by decide +kernel)
end Latch

namespace Unary
inductive Phase where
  | test | turn (more last : Bool) | push | finish
open Phase
abbrev Config := Nat × Option Nat × Nat
abbrev Input := Nat × Nat
def task : Task := ⟨Input,Nat,inferInstance,fun x y => y = x.1+x.2,fun _ => ⟨_,rfl⟩⟩
def port (_ : Unit) : Port task := ⟨Input,Nat,id,id⟩
def credit (s : Bool) := if s then 1 else 0
def price (s : Bool) := 0 + (1-credit s)*1
def copier (_ : Unit) : Basis Bool Config Input Nat Phase Phase :=
  ⟨Unit,fun _ (a,b) => (a,some b,0),fun _ _ => (),fun _ s (n,t,d) a =>
    match a with
    | test => match n with
      | 0 => (.inl (turn false t.isNone),s,t.getD 0,none,d)
      | m+1 => (.inl (turn true false),s,m,t,d)
    | turn more last => (.inl (if more then push else if last then finish else test),s,n,t,d)
    | push => (.inl test,s,n,t,d+1)
    | finish => (.inr (some d),s,0,none,0),
    fun _ s l a => cell (match a with | push => price s | _ => 1) (l.2.2+1)⟩
def code (_ _ : Unit) : Program Phase Phase Phase := ⟨test,id,fun _ b => b⟩
def use (_ : Bool) (_ _ : Unit) := True
noncomputable def judge := toInterpreter (ports := port) (M := fun _ => Unit)
  (State := fun _ _ => Phase) copier code use
theorem privacy : Public (copier ()) hiddenView related := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,?_⟩
  rintro s t _ _ ⟨n,l,d⟩ a
  cases a <;> cases n <;> exact ⟨rfl,trivial,rfl⟩
theorem pushLaw (s : Bool) (d : Nat) : 0 ≤ (cell (price s) (d+1)).u.val :=
  discounted (q 0) (q 1) (q (credit s)) (by cases s <;> decide +kernel)
    Rat.le_refl (by change ((price s : Nat) : Rat) = _; cases s <;> decide +kernel)
def Done (s : Bool) (x : Input) (a : Phase) (l : Config) (y u m n : Nat) :=
  ∃ es ks, Run (copier ()) (code () ()) x a (s,l) es (.inr (some y)) (s,0,none,0) ks ∧
    traceCost ks = cell u m ∧ Paid 1 1 0 n ks
theorem tape {s : Bool} {x : Input} {d y u m n : Nat} (a : Nat) (t : Option Nat) (fits : d+a+1 ≤ m)
    (tail : Done s x (if t.isNone then finish else test) (t.getD 0,none,d+a) y u m n) :
    Done s x test (a,t,d) y ((2+price s)*a+2+u) m (2*a+2+n) := by
  induction a generalizing d with
  | zero =>
    obtain ⟨_,_,h,e,g⟩ := tail
    refine ⟨_,_,.more rfl (.more rfl h),?_,?_⟩
    · simp only [traceCost,List.foldr_cons] at e ⊢
      dsimp [copier,code]
      rw [e,stack fits,stack fits]
      congr 1 <;> omega
    · rw [show 2*0+2+n = n+1+1 by omega]
      exact .pay Rat.le_refl (.pay Rat.le_refl g)
  | succ a ih =>
    rw [show d+(a+1) = d+1+a by omega] at tail
    obtain ⟨_,_,h,e,g⟩ := ih (d := d+1) (by omega) tail
    refine ⟨_,_,.more rfl (.more rfl (.more rfl h)),?_,?_⟩
    · simp only [traceCost,List.foldr_cons] at e ⊢
      dsimp [copier,code]
      have le : d+1 ≤ m := by omega
      rw [e,stack le,stack le,stack le,Nat.mul_succ]
      congr 1 <;> omega
    · rw [show 2*(a+1)+2+n = 2*a+2+n+1+1 by omega]
      exact .pay Rat.le_refl (.pay Rat.le_refl (.silent (by decide) (pushLaw s d) g))
theorem addition (s : Bool) (a b : Nat) :
    Done s (a,b) test (a,some b,0) (a+b) ((2+price s)*(a+b)+5) (a+b+1) (2*(a+b)+5) := by
  have last : Done s (a,b) finish (0,none,a+b) (a+b) 1 (a+b+1) 1 :=
    ⟨_,_,.stop rfl,by exact Cost.add_zero _,.pay Rat.le_refl .nil⟩
  have second := tape b none (by omega) last
  rw [← Nat.zero_add a] at second
  have first := tape a (some b) (by omega) second
  rw [Nat.mul_add,Nat.mul_add 2 a b]
  simp only [Nat.zero_add] at first
  grind
def bill (s : Bool) (a b : Nat) := cell ((2+price s)*(a+b)+5) (a+b+1)
theorem result (s : Bool) (a b : Nat) :
    judge.run s () () (a,b) = some (a+b,s,bill s a b) := by
  obtain ⟨_,_,h,e,_⟩ := addition s a b
  exact (exact_run ..).mpr ⟨_,_,_,h,e.symm⟩
theorem total (s : Bool) : TotalAt judge s () () :=
  ⟨trivial,fun (a,b) => ⟨_,_,_,result s a b,rfl⟩⟩
theorem shared (a b : Nat) :
    ∃ es ks ls, Run (copier ()) (code () ()) (a,b) test (false,a,some b,0)
        es (.inr (some (a+b))) (false,0,none,0) ks ∧
      Run (copier ()) (code () ()) (a,b) test (true,a,some b,0)
        es (.inr (some (a+b))) (true,0,none,0) ls ∧
      traceCost ks = cell (3*(a+b)+5) (a+b+1) ∧
      traceCost ls = cell (2*(a+b)+5) (a+b+1) := by
  obtain ⟨_,_,h,e,_⟩ := addition false a b
  obtain ⟨_,_,g,d,_⟩ := addition true a b
  obtain ⟨v,ls,j,_⟩ := publicTrace privacy (show related false true from trivial) h
  obtain ⟨_,rv,ke⟩ := uniqueRun j g
  have : v = true := congrArg Prod.fst rv
  subst v
  exact ⟨_,_,_,h,j,e,ke ▸ d⟩
theorem automatic (a b : Nat) :
    ∃ k, judge.run true () () (a,b) = some (a+b,true,k) ∧
      ((2*(a+b)+5 : Nat) : Rat) ≤ k.u.val ∧ k.m = q (a+b+1) := by
  obtain ⟨_,_,h,e,g⟩ := addition true a b
  refine ⟨_,(exact_run ..).mpr ⟨_,_,_,h,rfl⟩,?_,by rw [e]; rfl⟩
  simpa only [Rat.one_mul] using (residual g).1
theorem isolated (a : Nat) : Done false (a,0) test (a,none,0) a (3*a+2+1) (a+1) (2*a+2+1) := by
  have last : Done false (a,0) finish (0,none,0+a) a 1 (a+1) 1 := by
    rw [Nat.zero_add]
    exact ⟨_,_,.stop rfl,Cost.add_zero _,.pay Rat.le_refl .nil⟩
  exact tape (d := 0) a none (by omega) last
theorem context :
    Done false (2,0) test (2,none,0) 2 9 3 7 ∧
    Done false (3,0) test (3,none,0) 3 12 4 9 ∧
    judge.run false () () (2,3) = some ((5 : Nat),false,cell 20 6) ∧ 6 > max 3 4 :=
  ⟨isolated 2,isolated 3,result false 2 3,by decide⟩

theorem firstCopy (s : Bool) (x : Input) (a b d : Nat) :
    ∃ es ks, Run (copier ()) (code () ()) x test (s,a,some b,d)
      es (.inl test) (s,b,none,d+a) ks := by
  induction a generalizing d with
  | zero => exact ⟨_,_,.more rfl (.more rfl .cut)⟩
  | succ a ih =>
    rw [show d+(a+1) = d+1+a by omega]
    obtain ⟨_,_,h⟩ := ih (d+1)
    exact ⟨_,_,.more rfl (.more rfl (.more rfl h))⟩
theorem wrapper (s : Bool) (a b : Nat) :
    ∃ es fs ks ls,
      Run (copier ()) (code () ()) (a,b) test (s,a,some b,0) es (.inl test) (s,b,none,a) ks ∧
      Run (copier ()) (code () ()) (a,b) test (s,b,none,a) fs (.inr (some (a+b))) (s,0,none,0) ls ∧
      Run (copier ()) (code () ()) (a,b) test (s,a,some b,0) (es ++ fs)
        (.inr (some (a+b))) (s,0,none,0) (ks ++ ls) ∧
      judge.run s () () (a,b) = some (a+b,s,(traceCost ks).add (traceCost ls)) := by
  obtain ⟨_,_,h⟩ := firstCopy s (a,b) a b 0
  rw [Nat.zero_add] at h
  have last : Done s (a,b) finish (0,none,a+b) (a+b) 1 (a+b+1) 1 :=
    ⟨_,_,.stop rfl,Cost.add_zero _,.pay Rat.le_refl .nil⟩
  obtain ⟨_,_,g,_,_⟩ := tape b none (by omega) last
  obtain ⟨j,e⟩ := inlineBill h g
  exact ⟨_,_,_,_,h,g,j,(exact_run ..).mpr ⟨_,_,_,j,e.symm⟩⟩
end Unary
namespace Lamps
abbrev Panel := Bool × Bool × Bool
inductive Field where | switch | left | right deriving DecidableEq
open Field
def readBit (x : Panel) : Field → Bool
  | switch => x.1 | left => x.2.1 | right => x.2.2
inductive Tag where | prompt (f : Bool) | mixed
open Tag
def goal (t : Tag) (x : Panel) := if (match t with
  | prompt b => b | mixed => x.1) then x.2.2 else x.2.1
def task (t : Tag) : Task := ⟨Panel,Bool,inferInstance,fun x b => b = goal t x,fun _ => ⟨_,rfl⟩⟩
def port (t : Tag) : Port (task t) := ⟨Panel,Bool,id,id⟩
inductive Tree where
  | emit (b : Bool)
  | ask (f : Field) (yes no : Tree)
open Tree
inductive Action where
  | sample (f : Field)
  | write (b : Bool)
open Action
def access (x : Panel) : Action → Bool
  | sample f => readBit x f
  | write _ => false
def fee (s bit : Bool) : Action → Nat
  | sample switch => if s && bit then 4 else 2
  | sample _ => if s then 2 else 3
  | write _ => 1
def basis (_ : Tag) : Basis Bool Unit Panel Bool Action Bool :=
  ⟨Bool,fun _ _ => (),access,fun bit s _ a => match a with
    | sample _ => (.inl bit,s,())
    | write b => (.inr (some b),s,()),
    fun bit s _ a => cell (fee s bit a) 1⟩
def code (_ : Tag) (f : Tree) : Program Tree Action Bool :=
  ⟨f,fun w => match w with
    | emit b => write b
    | ask g _ _ => sample g,
    fun w b => match w with
    | emit d => emit d
    | ask _ y n => if b then y else n⟩
def use (_ : Bool) (_ : Tag) (_ : Tree) := True
noncomputable def judge := toInterpreter (ports := port) (M := fun _ => Tree)
  (State := fun _ _ => Tree) basis code use
theorem privacy (t) : Public (basis t) hiddenView related :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ a => by cases a <;> exact ⟨rfl,trivial,rfl⟩⟩
abbrev Event := Action × Signal Bool Bool
variable {s r : Bool} {t : Tag} {f w' : Tree} {x x' : Panel} {y : Bool}
  {es : List Event} {u : Bool × Unit}
theorem correct : TotalAt judge s t f ↔ ∀ x : Panel, ∃ es ks u,
    Run (basis t) (code t f) x f (s,()) es (.inr (some (goal t x))) u ks := by
  constructor
  · intro h x
    obtain ⟨y,r,k,g,e⟩ := h.2 x
    change y = goal t x at e
    subst y
    obtain ⟨_,_,_,j,_⟩ := (exact_run ..).mp g
    exact ⟨_,_,_,j⟩
  · intro h
    refine ⟨trivial,fun x => ?_⟩
    obtain ⟨_,_,⟨r,l⟩,g⟩ := h x
    exact ⟨goal t x,r,_,(exact_run ..).mpr ⟨_,_,_,g,rfl⟩,rfl⟩
theorem transfer (h : TotalAt judge s t f) (r : Bool) : TotalAt judge r t f := by
  refine ⟨trivial,fun x => ?_⟩
  obtain ⟨y,_,_,g,e⟩ := h.2 x
  obtain ⟨_,_,j⟩ := (publicRun (ports := port) (M := fun _ => Tree) (State := fun _ _ => Tree)
    basis code use f (i := t) (port t |>.display x) y (privacy t)
    (show related s r from trivial)).mp ⟨_,_,g⟩
  exact ⟨_,_,_,j,e⟩

def hit (x x' : Panel) (es : List Event) :=
  es.any fun e => access x e.1 != access x' e.1
theorem replay {z} {c : Bool × Unit}
    (h : Run (basis t) (code t f) x w' c es z u ks) (miss : hit x x' es = false) :
    Run (basis t) (code t f) x' w' c es z u ks := by
  induction h with
  | cut => exact .cut
  | stop step =>
    simp [hit] at miss
    rw [localAccess (basis t) (x := x) (y := x') _ _ miss] at step
    exact .stop step
  | more step _ ih =>
    simp only [hit,List.any_cons,Bool.or_eq_false_iff, bne_eq_false_iff_eq] at miss
    rw [localAccess (basis t) (x := x) (y := x') _ _ miss.1] at step
    exact .more step (ih miss.2)
theorem needs (all : TotalAt judge s t f)
    (h : Run (basis t) (code t f) x f (s,()) es (.inr (some y)) u ks)
    (d : goal t x ≠ goal t x') : hit x x' es = true := by
  obtain ⟨_,_,_,g⟩ := correct.mp all x
  obtain ⟨_,_,_,j⟩ := correct.mp all x'
  cases e : hit x x' es with
  | true => rfl
  | false =>
    have a := replay h e
    exact False.elim (d (Option.some.inj ((uniqueRun g h).1.trans (uniqueRun a j).1)))

def weight (x x' : Panel) (p : Nat) (a : Action) :=
  if access x a != access x' a then p else 0
def due (x x' : Panel) (p : Nat) (es : List Event) := if hit x x' es then p else 0
theorem charge (x x' : Panel) (p : Nat) (e : Event) (es : List Event) :
    due x x' p (e::es) ≤ weight x x' p e.1 + due x x' p es := by
  simp only [weight,due,hit,List.any_cons]
  grind
theorem bound {a b : Panel} {p q : Nat} {l : Unit}
    (h : Run (basis t) (code t f) x w' (s,l) es (.inr (some y)) u ks)
    (tariff : ∀ g, weight x a p (sample g) + weight x b q (sample g) ≤
      fee s (readBit x g) (sample g)) :
    ((1 + due x a p es + due x b q es : Nat) : Rat) ≤ (traceCost ks).u.val := by
  generalize e : Sum.inr (some y) = z at h
  generalize d : (s,l) = c at h
  induction h generalizing l with
  | cut => contradiction
  | @stop w c o r k step =>
    subst c
    cases w with
    | ask => simp [Basis.step,basis,code] at step
    | emit v =>
      have hk := (congrArg (fun z => z.2.2) step)
      change cell 1 1 = k at hk
      subst k
      rw [show traceCost [cell 1 1] = cell 1 1 from Cost.add_zero _]
      exact Rat.le_refl
  | @more w c bit r k es z v ks step _ ih =>
    subst c
    cases w with
    | emit => simp [Basis.step,basis,code] at step
    | ask g yes no =>
      change (Sum.inl (readBit x g),(s,()),cell (fee s (readBit x g) (sample g)) 1) =
        (Sum.inl bit,r,k) at step
      simp only [Prod.mk.injEq] at step
      obtain ⟨_,rfl,rfl⟩ := step
      have tail := ih e (l := ()) rfl
      let ev : Event := (sample g,.inl bit)
      have ca := charge x a p ev es
      have cb := charge x b q ev es
      have cost : weight x a p ev.1 + weight x b q ev.1 ≤ fee s (readBit x g) (sample g) := tariff g
      have le : 1 + due x a p (ev::es) + due x b q (ev::es) ≤
          fee s (readBit x g) (sample g) + (1 + due x a p es + due x b q es) := by omega
      apply Rat.le_trans (Rat.natCast_le_natCast.mpr le)
      rw [Rat.natCast_add]
      exact (Rat.add_le_add_left).mpr tail
theorem lower (all : TotalAt judge s t f) (c a b : Bool) {k}
    (run : judge.run s t f (c,a,b) = some (y,r,k)) :
    3 ≤ k.u.val ∧ (t = mixed → a ≠ b → (if s && c then 7 else if s then 5 else 6) ≤ k.u.val) := by
  obtain ⟨es,ks,l,h,rfl⟩ := (exact_run ..).mp run
  have lamps := needs (x := (c,a,b)) (x' := (c,!a,!b)) all h
    (by cases t <;> simp [goal] <;> split <;> simp)
  constructor
  · have j := bound (a := (c,!a,!b)) (b := (c,a,b)) (p := 2) (q := 0) h
      (by intro g; cases g <;> cases s <;> cases c <;> cases a <;> cases b <;> decide)
    simp only [due,lamps,ite_true,ite_self] at j
    exact j
  intro ht ne
  subst t
  have sw := needs (x := (c,a,b)) (x' := (!c,a,b)) all h
    (by cases c <;> simp [goal,ne,Ne.symm ne])
  have j := bound (a := (c,!a,!b)) (b := (!c,a,b))
    (p := if s then 2 else 3) (q := if s && c then 4 else 2) h
    (by intro g; cases g <;> cases s <;> cases c <;> cases a <;> cases b <;> decide)
  simp only [due,lamps,sw,ite_true] at j
  cases s <;> cases c <;> exact j
def lamp (b : Bool) := ask (if b then right else left) (emit true) (emit false)
def policy : Tag → Tree
  | prompt b => lamp b
  | mixed => ask switch (lamp true) (lamp false)
def work (s : Bool) (t : Tag) (c : Bool) : Nat :=
  match t with
  | prompt _ => if s then 3 else 4
  | mixed => if s then if c then 7 else 5 else 6
theorem interference (s : Bool) (t : Tag) (c a b : Bool) :
    judge.run s t (policy t) (c,a,b) = some (goal t (c,a,b),s,cell (work s t c) 1) := by
  apply (exact_run ..).mpr
  cases t with
  | prompt d =>
    cases d <;> cases a <;> cases b <;>
      refine ⟨_,_,_,.more rfl (.stop rfl),?_⟩ <;>
      dsimp [basis,code,policy,lamp,access,readBit,fee,traceCost] <;>
      rw [Cost.add_zero,stack (Nat.le_refl 1)] <;> cases s <;> rfl
  | mixed =>
    cases c <;> cases a <;> cases b <;>
      refine ⟨_,_,_,.more rfl (.more rfl (.stop rfl)),?_⟩ <;>
      dsimp [basis,code,policy,lamp,access,readBit,fee,traceCost] <;>
      rw [Cost.add_zero,stack (Nat.le_refl 1),stack (Nat.le_refl 1)] <;> cases s <;> rfl
theorem solves (s t) : TotalAt judge s t (policy t) := by
  refine ⟨trivial,?_⟩
  rintro ⟨c,a,b⟩
  exact ⟨_,_,_,interference s t c a b,rfl⟩
theorem collapsed : ¬ ∃ g : Bool × Bool → Bool, ∀ c a b, g (a,b) = goal mixed (c,a,b) := by
  rintro ⟨g,h⟩
  have bad : false = true := (h false false true).symm.trans (h true false true)
  contradiction
def Worst (s : Bool) (f : Tree) (n : Nat) :=
  TotalAt judge s mixed f ∧ ∀ x : Panel, ∃ y r k,
    judge.run s mixed f x = some (y,r,k) ∧ k.u.val ≤ n
theorem optimum (s : Bool) :
    Worst s (policy mixed) (if s then 7 else 6) ∧
    ∀ f, TotalAt judge s mixed f → ∃ y r k,
      judge.run s mixed f (true,false,true) = some (y,r,k) ∧
      ((if s then 7 else 6 : Nat) : Rat) ≤ k.u.val := by
  constructor
  · refine ⟨solves s mixed,?_⟩
    rintro ⟨c,a,b⟩
    exact ⟨_,_,_,interference s mixed c a b,by cases s <;> cases c <;> decide +kernel⟩
  intro f all
  obtain ⟨y,r,k,h,_⟩ := all.2 (true,false,true)
  have j := (lower all true false true h).2 rfl (by decide)
  exact ⟨_,_,_,h,by cases s <;> exact j⟩

theorem mixedFive (all : TotalAt judge s mixed f) (c a b : Bool) (d : a ≠ b) {k}
    (h : judge.run s mixed f (c,a,b) = some (y,r,k)) : 5 ≤ k.u.val := by
  have j := (lower all c a b h).2 rfl d
  cases s <;> cases c <;> exact Rat.le_trans (by decide +kernel) j

theorem routing {z z' : Tree ⊕ Option Bool} {fs : List Event} {v : Bool × Unit}
    (h : Run (basis t) (code t f) x f (s,()) es z u ks)
    (g : Run (basis t) (code t f) x' f (r,()) fs z' v ls)
    (len : es.length = fs.length)
    (answers : es.dropLast.map Prod.snd = fs.dropLast.map Prod.snd) :
    hit x x' es = hit x x' fs := by
  have actions := prefixLaw h g len answers
  let diff := fun a => access x a != access x' a
  change es.any (diff ∘ Prod.fst) = fs.any (diff ∘ Prod.fst)
  rw [← List.any_map,← List.any_map,actions]
end Lamps
end Computation
```

## 4. Theorems and controls

### 1. Observation and hidden starts

For equal-length prefixes, `prefixLaw` needs matching replies only through the penultimate step. It covers the action eliciting the first differing diagnostic. For instance `Lamps.routing` proves that these prefixes probe the same distinguishing fields in the sense that either both encounter a difference between the panels or neither does.

`Public` requires equal mounted fixtures and matching signals and local updates on related starts. The experiment must show that **every required initial pair belongs to R**. Equality alone misses distinct hidden starts. All three controls relate every pair of Booleans and expose unit. `publicTrace` preserves the public list and status on each finite derivation. Reversing the relation gives matching finite stops in either direction, even without symmetry. This rules out divergence on only one side.

`uniqueRun` determines submission, successor and charges. `exact_run` connects the interpreter to the submitting trace in both directions, including incorrect submissions. `transport` matches each exact return with a related successor. `publicRun` gives the output equivalence with private results existentially quantified. For fixed source successor and bill, `fixedBill` proves the equivalence given evidence that the source actually returns that pair. This hypothesis matters. In `Latch.hidden` both starts read true and submit true. The private latch toggles and the false start pays three versus two from true. Matching the true start alone would certify even a proposed zero bill for the false start if the reverse implication had no source evidence.

An attempted cheat is to compute the answer in obs before execution. Independence from the fresh instance, a fixed source inventory and charged access are essential. Equality under identical observations alone cannot reject an observation that already contains the answer.

### 2. Exact work and live space on an infinite domain

The addition task has identity port on input pairs and natural outputs. `mount` attaches the two supplied one-way unary streams as `(a,some b,0)`. Only mastery persists. Zero and successor represent an end marker and a stroke. The controller has no length instruction. The second handle takes over on the first end marker.

The phase is finite control. A test consumes one token, a turn dispatches on the flag, and a push converts the flag slot into a buffer stroke. The stream selector and supplied sequential heads are external to variable workspace. The end flag stays live through the final ownership transfer. Thus all four steps use the actual buffer length d plus one bit slot at peak. The transition to the empty fixture hands the unary buffer itself to the caller. These costs describe this physical representation, independently of Lean allocation.

`tape` works backward from a continuation whose peak covers the last test. Copying n strokes increases the buffer by n and adds (2+p)n+2 work at push price p (a local price, distinct from preparation). `addition` composes the two copies and the transfer. For all a,b including zero, `result` gives the actual interpreter return and `total` proves full-domain success in each state. `shared` exhibits one public trace with output a+b and two bills. With n = a+b these are (0,1,3n+5,n+1) before training and (0,1,2n+5,n+1) after. At (2,3), `context` gives work 20 and peak six. Starting the same copier with one tape and an empty buffer, `isolated` gives peaks three and four for two and three strokes. No uniform work cap exists.

### 3. Recognition and competition

All three tags use the same eight panels. Left and right prompts specify the lamp independently of the visible switch. One mixed tag asks for the selected lamp. The same tree must serve all displays at that tag. Two separately scheduled prompts would supply the choice even in one node. Each question samples one field and branches, and every leaf writes a literal. The sample occupies one bit, reused for writing. Supply fixed finite control for the seven nodes of the exhibited route. The work argument permits arbitrary finite trees.

**Necessity.** `correct` unfolds full-domain success into actual runs. By `replay`, an unchanged sequence of accessed bits allows the identical run on another panel. Thus `needs` forces a distinguishing read for each alternative with a different answer. Flipping both lamps forces a lamp read. With unequal lamps, flipping the switch separately forces a switch read. `bound` charges these two obligations once each when their combined weight at each action fits the tariff. The terminal write contributes one more. `lower` and `mixedFive` give at least three for any prompt and five for mixed unequal lamps. `collapsed` rules out a decoder with only the lamps.

**Interference.** Consider a panel operated by a hand that has practiced a left-first response. Training makes discrimination routine on either lamp, leaving one access unit in place of two. The frozen tariff bundles sampling and dispatch into one question. Switch questions cost two units plus two for a trained right cue, representing compulsory correction of a left-first response. Even identical subtrees incur that dispatch. The meter stipulates the coupling directly. The controller observes only the bit. The physical explanation and tariff require independent evidence in an application.

| Correct policy | Before training | After training |
|---|---:|---:|
| Either prompt | 4 | 3 |
| Mixed, switch left | 6 | 5 |
| Mixed, switch right | 6 | 7 |

`solves` and `interference` check the policy on every panel. `transfer` carries totality between training states by public output equivalence. **The optimal mixed worst case rises from six to seven.** On (true,false,true) every total tree owes a lamp, the right switch cue and a write. These cost 3+2+1 before and 2+4+1 after. `optimum` pairs those universal lower bounds with matching policy ceilings. This result concerns finite trees over precisely this access channel and tariff.

Straight-line code, terminating loops and adaptive code face the same obligation. A method may compute a common answer directly or use paid guards, intermediate results, tool replies or checked proposals. It must cover the entire prescribed domain with the same executable policy. No requirement to classify first, and no general lower bound of one explicit branch for models allowing branchless data flow.

### 4. Automatic checks do not make search free

`discounted` proves the per-event floor for nonnegative rational residual, direct work and credit with credit at most one. For the copier, `pushLaw` applies it to a push with residual zero, direct work one and Boolean credit. Each test, turn and transfer separately supplies the unit floor to `Paid.pay`. `residual` sums it for any marked trace. The work inequality alone needs no gap bound. To obtain growth with elapsed steps, take ε > 0. The checked witness also tracks the leading silent gap i. Each payment resets it and each silent extension requires room under B. The same induction gives i ≤ B and length ≤ N+BN+i, so a wholly silent prefix has length at most B. Matching the markings to the actual deliberate operations remains a basis obligation. For the copier only pushes go uncounted, with B = 1. `automatic` applies the theorem at ε = 1 and push price zero, retaining at least 2(a+b)+5 work and exactly a+b+1 cells.

Scan a one-way sequence of n negative candidates followed by end, storing the current test result in one bit. Even granting free local predicate evaluation, each step still consumes a token and dispatches on the result, including the final end decision. With unit read and branch this costs at least 2(n+1) and needs at least one cell on this machine. A positive match may stop early. If progress instead requires a private index, count its live representation too. The general growing-bound hypothesis rules out hiding the whole traversal behind a discounted repetition. No claim that every search problem requires enumeration follows.

### 5. Wrappers and tables

`firstCopy` cuts at the second tape with `a` strokes retained. `wrapper` exhibits both pieces and their concatenation for all inputs and both mastery states. `inlineBill` joins the two runs at the identical phase and fixture, then `traceCost_append` gives exactly the interpreter bill. Inlining or naming the same contextual event stream preserves its bill. Real wrapper operations must appear in the stream. A candidate cannot extend the basis, substitute a fabricated trace, recover by calling R, or declare a new discounted event. A finite table can be a perfectly effective method. Charge its actual construction or justified acquisition, addressing, probing, storage where resident, decoding and output. No linear lookup lower bound follows for a machine allowing random access. A decision tree can also encode the table in its branches.

## 5. Strongest remaining attacks

* **Who supplies the basis?** A common primitive returning the task answer, a free public dictionary or a precomputed activation bit can satisfy observational determinism. A fixed interpreter can consistently underprice them. Require independent provenance and service evidence. A service doing the whole job measures assisted performance. Without evidence, withhold the corresponding unaided or acquisition claim.
* **Space can migrate into code.** The panel result measures scratch under fixed control, excluding the immutable tree. An enormous unrolled controller can retain history through its location. Comparing arbitrary such implementations needs a common finite control allowance or charges for resident control addresses and code access, plus acquisition accounting for program information. The one-cell observation cannot certify unrestricted compactness. The unary loop uses fixed control independent of input length.
* **Faithfulness is a proof obligation.** An arbitrary physical rule could emit a single write after hidden computation. The closed syntax and evaluation equations are doing substantive work here. A deployed implementation needs correspondence for actual operations, termination, storage and effects. Neither the Lean type Interpreter nor a final output test certifies those facts. Learning laws remain separate.
* **Information can change over time.** Equal initial views alone cannot force equal later public histories when diagnostics reveal different facts. Nor does a correct call prove that subsequent readiness is preserved. Keep state effects in the trace and recheck continuations and off-plan peaks.

## 6. Handoff

For each actual event j, give the common law its operation and arguments, context, earned resources A(s) = B(e) ∪ L(s), and any justified history. One admissible parameterization is uⱼ = residualⱼ + (1−creditⱼ) directⱼ with credit in [0,1], zero without matching evidence. Apply credit only to the eligible component. Preserve the residual bound, measure demand separately and recompute storage from the actual live representation. A different algorithm or compressed representation requires a different legal trace. Hidden credit can alter a bill without supplying a branch bit. Deliberate adaptation requires observable evidence. This formula illustrates an interface, with no additive savings assumption across skills.

| Owner | Required decision or evidence |
|---|---|
| M1 | Identify eligible operations, retained control costs and justified chunk boundaries. Attack whole-program declarations and preloaded tables. |
| M2 | Justify identity and transfer across aliases, inlining, specializations and distinct resource needs. Equal outputs alone give no such evidence. |
| M3 | Establish Earn from actual practice and facts. Handle duplication, overlap and history. Calls cannot grant new learned resources. |
| M4–M5 | Price acquisition, repetition, stored information and real opportunity boundaries independently of headings. Recover genuine access points. |
| P1 | Compare invocation, savings under withdrawal within the same method, and necessity over all licensed replacements at the readiness bound. |
| P2 | Retain alternative sufficient preparations and attainable next choices. Two incomparable minima need more than a single compulsory predecessor list. |
| P3 | Specify optional bypass, compulsory competition and history dependence. To prove monotonicity exhibit surviving policies with no worse contextual charges, effects and required readiness. |

The next blocking question is M1. What independent evidence warrants treating a sequence as routine while preserving the information, coordination and acquisition obligations that its execution actually entails?
