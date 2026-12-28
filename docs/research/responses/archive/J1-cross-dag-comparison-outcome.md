**Decision J1 research response (Rev 6 — fresh-audited ACCEPT)**

# What can a learner rely on across different mastery DAGs?

> **Archived.** This compares DAGs by what a learner can do on tasks. DAGs are compared by the effort of learning them, and tasks only say what a DAG has to cover. The definitions and scripts discussed here have been removed.

## 1. Protect the assigned lessons

**Recommend Selected.** Can I demonstrate A by Friday, then prepare for whichever of B and C I am assigned? Can I trust the course whenever it opens a lesson on my timetable, even if I have studied other material within my peak limit? Compare ordinary delivery and delivery with this additional promise. Each public starting view gets its own timetable. The goals and limits are external. No comparison matches lesson names across courses.

This protects against premature permission even when the timetable itself orders the lessons well. It lets another learner take a harder optional route. It gives no guarantee of recovery after wandering, or of safe browsing outside the assignment. Section 5 proves why a judgment about which other routes are presented as suitable needs evidence about that presentation.

## 2. Minimal abstract interface

Fix a common experiment. Types below can live in Lean's Type, predicates in Prop.

* Starts $e:E$ have public view $v:E→X$, verified baseline resources $B(e)$ and specified nonempty test cohorts $H⊆E$ with finitely many views each. A hidden-start test includes the whole uncertainty class.
* External tags $t:T$ have nonempty types $I_t,O_t$, relation $R_t:I_t→O_t→Prop$ satisfying $∀i,∃o,R_t(i,o)$, fixed display $d_t:I_t→X_t$ and interpretation $r_t:Y_t→O_t$. Only acceptance matters here. Include required explanations in outputs. Use a mixed task for unprompted recognition.
* $K$ has four nonnegative rational coordinates $(p,l,u,m)$ for preparation work, peak study difficulty, execution work and peak space. Order coordinatewise. Define $⊕$ by sum, max, sum, max respectively. Thus $0⊕x=x=x⊕0$, $(x⊕y)⊕z=x⊕(y⊕z)$ and $x≤x',y≤y'⇒x⊕y≤x'⊕y'$ by the scalar laws. No monotonicity of future abilities or costs in mastery is assumed.

### Candidate and common interpretation

Fix $Body$ and a public observation family $O:\mathrm{Type}→\mathrm{Type}$ before choosing a candidate. Use vertices for independently assignable study opportunities, identifying aliases before evaluation (§5). A candidate supplies finite vertices $V$, bodies $b:V→Body$, an acyclic relation $D$, finite families $\mathcal P_a$ of subsets of the set of all strict $D^+$-predecessors, and effective Boolean guards $G_a:O(V)→Bool$. Here $D^+$ is nonempty path reachability. A state $s:S$ records hidden start $e(s)$, credited or completed set $M(s)⊆V$, and sufficient history. The common interpreter supplies public observations $obs:S→O(V)$ including $M$, with identical entry observations for equal views in a course. Set
$$
 F(s)=\{a∉M(s)\mid G_a(obs(s))=true ∧ ∃P∈\mathcal P_a,\ P⊆M(s)\}.
$$
The basic case has true guards and one set per vertex consisting of all strict $D^+$-predecessors. In the enriched case $D$ only constrains the direction of dependencies. No implicit conjunction. Entry $s₀(e)$ has start $e$ and independently verified credits. Require $∀a∈M(s₀(e)),∃P∈\mathcal P_a,P⊆M(s₀(e))$. This is ideal closure in the basic case. In topological order it supplies structural witnesses for each credit, allowing $\{X,T\}$ when either X or Y suffices for T. Guards govern new admissions. Prior credit is separately justified, with any historical evidence required by its interpretation. Hidden credit cannot be posted publicly without an observation.

Use common types of resources and effective methods $Method_t$. The following partial functions are deterministic given their arguments. `none` denotes failure, including nontermination.

1. $learn:S→V→Option(S×K)$ succeeds only on $F(s)$, adds exactly $a$ to $M$ and charges the whole opportunity including required practice, obtaining its observations and checking its admission gate (guard and prerequisite checks). The common law interprets the actual preparation and body.
2. $L(s)$ records resources earned by completed bodies. Require $L(s₀(e))⊆B(e)$ and $L(s')⊆L(s)∪Earn(s,b(a),s')$ on learning, with $Earn$ independently justified by the practice law. On every returning $run_t$ require $M(s')=M(s)$ and $L(s')⊆L(s)$. All transitions preserve $e$. Write $A(s)=B(e)∪L(s)$. A common family $Use_t(A)⊆Method_t$ licenses effective methods with justified dependencies in $A$. With baseline resources alone require exactly the common baseline methods and baseline execution semantics given the same outside history. If no baseline solver is provided for $t$, take $Use_t(B(e))=∅$. No course-specific entry code or free table. Enrollment cannot grant resources or change the state except through listed lessons and calls.
3. $run_t:S→Method_t→X_t→Option(Y_t×S×K)$ interprets a licensed method. A call on $i$ succeeds exactly when licensed and returning $(y,s',k)$ on $d_t(i)$ with $R_t(i,r_t(y))$. Internal dispatch is charged. Identical displays from the same state give identical results. The state argument is for semantics. Require the public observation law above throughout execution. Every deliberate control choice inside a body or method must factor through the public action, displayed data and observations so far (equal records imply equal choices). Physical effects and costs may differ. New information requires an accounted observation. No direct read of evaluator state. Require faithful realization including recognition, tools, conversions, storage and coordination. An arbitrary Lean function need not be effective.

For each $e$ and nonnegative rational peak $b$, define $Reach_e^b:S→Prop$ inductively with precisely these constructors.

* $Reach_e^b(s₀(e))$.
* From $Reach_e^b(s)$, $a∈F(s)$ and $learn(s,a)=some(s',k)$ with $k.l≤b$ infer $Reach_e^b(s')$.
* From $Reach_e^b(s)$, $t:T$, $i:I_t$, $f∈Use_t(A(s))$, $run_t(s,f,d_t(i))=some(y,s',k)$ and $R_t(i,r_t(y))$ with $k.l≤b$ infer $Reach_e^b(s')$.

Include off-plan prefixes. This is physical reach by individual actions. Enrollment and timetable fees are separate, confer no state change and are absent from free exploration. No preparatory search or gate work necessary for an individual action may be shifted into those fees. Successful calls can change interference or observations. Failure terminates a play. The reach relation ranges over actual individual successes, even for methods that fail on other inputs. On empty V, entry gives $L⊆B(e)$, the lesson case is impossible, and the call case follows by subset transitivity. Thus $A=B(e)$ and only baseline execution is possible. The empty-course induction also holds without a peak restriction by ignoring both peak premises. The candidate cannot supply its own semantics.

### Demands and prescriptions

A demand is a finite nonempty tree. Each node has a nonempty finite set of distinct tags. Prepare once, then the examiner picks one tag and any valid instance. After its demonstration the examiner announces one of a nonempty finite list of children for that tag, each stop or another node. The tree is public at enrollment. Child indices represent external assignments only. Thus A with children B and C permits further preparation after disclosure. A bundle $\{B,C\}$ requires readiness before tag disclosure.

At each node $h$ fix a predicate $L_h(j,k)$ on external input log $j:List(Σt,I_t)$ and **cumulative** $k:K$ after demonstration, satisfying $∀j,k,k',k'≤k→L_h(j,k)→L_h(j,k')$. True is allowed. Limits can select among preassigned offers at enrollment. No evaluator balance or limit function is supplied during execution.

Write $h$ for the path of previous tag-position and child-index pairs, empty at the root. A prescription $π$ for the public tree $q$ and initial view is a finite tree of the same shape with a finite lesson list and one method per tag at each node. Identical public prefixes in the demand share a single prescription prefix. No choice of lists or methods from instances, costs or hidden priors. This slice allows stateful execution and restricts replanning to public assignments.

Require a common admissibility predicate $Allowed(C,x,q,π)$ and node charge $c(C,x,q,π,h)∈K$ for obtaining and following the prescription, where $C$ is the interpreted candidate and $x$ the view. Only public course data, tree shape with tags and view are available, with no access to evaluator limits, hidden facts or answers. The set of offers and each offer's price are independent of the limits. Require renaming invariance and dependence on basic edges only through closure. Charge timetable setup once at the root and subsequent selection at use, including any scans of other gates needed to select. Count each operation once. Gate evaluation within a method belongs to its call. The mathematical predicate $F$ itself performs no paid action. The beneficiary here can enroll in a preassigned timetable. Exhibit the finite timetable and justify its costs. If planning is owed require charged effective production from public data as part of admissibility. Existence alone provides no cheap search theorem.

Define $PassNode(h,s,k,j)$ for fixed prescription and view by tree recursion.

* Add $c_h$, then fold the lesson list by $learn$ accumulating with $⊕$. Empty list is identity. Any failure fails the node. Write $(s_*,k_*)$ for success.
* For **every** offered $t$ require the prescribed $f_t∈Use_t(A(s_*))$. For **every** $i:I_t$ require a successful call with result $(y,s',z)$, then $L_h(j',k')$ for $j'=j\mathbin{++}[(t,i)]$, $k'=k_*⊕z$, and for **every** child index require $PassNode(child,s',k',j')$. Stop is true.

$Deliver$ means $∃(π_x)_{x∈v(H)},∀e∈H$, the prescription at $v(e)$ is allowed and passes at $(root,s₀(e),0,[])$.

## 3. Decision and rivals

Write $Lessons(π_x)$ for the union of the lesson lists at all nodes of that **one** timetable. Put
$$
Ready_C(e,b,π_x) := ∀a∈Lessons(π_x),∀s,\ Reach_e^b(s)→a∈F(s)→
∃s',k,\ learn(s,a)=some(s',k)∧k.l≤b .
$$
Inspect the **source** of an invitation. Its destination need never be reachable within the bound. This includes invitations before the scheduled day, on other branches, and after interference. A closed gate promises nothing. A failed open lesson violates the promise.

* **Assigned** checks delivery alone.
* **Selected** in qualified mode at $a$ checks delivery under $L'_h(j,k):=L_h(j,k)∧k.l≤a$ and requires $Ready_C(e,a,π_{v(e)})$ for every $e∈H$ on the same witness. Ordinary mode is just delivery.
* **Exposed** additionally checks every open lesson actually presented as suitable for this assignment, using independent observations (§5). It agrees with Selected when exactly the scheduled material carries that assurance. Checking the entire catalog instead fails Control 12 even without interference, since independent W is open at entry.

Broad tests include ordinary mode and qualified mode for each $b$ with arbitrary downward limits. For **hard peak** $b$, restrict $Q$ for Selected and Exposed to qualified tests at `some b`. For Assigned conjoin $k.l≤b$ to every node limit.

Every play prefix of a timetable passing at `some a` ends in $Reach_e^a$. Each node admits a demonstration since $n+1≥1$ and each $I_t$ is nonempty. By nonnegativity and max accumulation, the cumulative peak through that demonstration bounds each fee, lesson and call so far, so each fits $a$. Induct from entry along the prefix. Fees leave the state unchanged, successful lessons start on the frontier, and licensed accepting calls give the other reach step.

Weakening limits at fixed mode and bound preserves a witness since neither its execution nor readiness consults limits. Increasing $b$ can expand reach. If W costs 12 in peak and raises an open lesson from 1 to 14, that sole route can qualify at 11 and fail at 12. Compare each bound directly.

**View factorization.** For $H_x=\{e∈H:v(e)=x\}$ a test passes iff it passes on each nonempty $H_x$. Restrict a witness, or choose one witness per occupied view and combine. This uses the stated view-local offers and fees, fixed interpretation and no cross-view capacity constraint. It does not permit splitting a hidden class.

Fix the family $Q$ before comparing. Write $P_C$ for the passed tests and $D≽C$ iff $P_C⊆P_D$. A strict win requires proper inclusion, a tie equality, incomparability a witness in each difference. Abstain when evidence fails to settle the verdict. Report unmet compulsory goals separately. Broad preservation equivalently transfers each ordinary delivery and includes the set of qualified bounds for each fixed $(H,q,L)$, by partitioning tests by mode. No single minimum (lower threshold) represents these sets.

### Lean 4 blueprint

The block takes well-formed data as hypotheses. `Ops` is the common interpreter instantiated on one candidate, indexed by the shared experiment map `view`. All candidates use the same concrete cost algebra. `Ops.call` returns precisely the licensed accepting transitions, hiding the response after checking it. The interpreter, validity laws (including finiteness, acyclicity and distinct tags), and task proofs are obligations outside these signatures. Child count zero means stop. When stop and continuations coexist, the stop adds only True after the same check and can be elided, with offers and fees indexed by this normalized tree. Paths use tag positions and child indices. Instantiate $Q$ with the chosen tests, $W$ with inhabited compatible worlds, and the predicates with their actual passes. `Certified` states strict improvement.

```lean
import Std
abbrev NQ := {r : Rat // 0 ≤ r}
structure Cost where
  p : NQ
  l : NQ
  u : NQ
  m : NQ
def Cost.zero : Cost :=
  let z : NQ := ⟨0, by decide⟩
  ⟨z, z, z, z⟩
def Cost.add (x y : Cost) : Cost :=
  ⟨⟨x.p.val + y.p.val, Rat.add_nonneg x.p.property y.p.property⟩, max x.l y.l,
   ⟨x.u.val + y.u.val, Rat.add_nonneg x.u.property y.u.property⟩, max x.m y.m⟩
def Cost.le (x y : Cost) : Prop :=
  x.p ≤ y.p ∧ x.l ≤ y.l ∧ x.u ≤ y.u ∧ x.m ≤ y.m
structure Candidate (O : Type → Type) (Body : Type) where
  V : Type
  D : V → V → Prop
  G : V → O V → Bool
  P : V → List (List V)
  body : V → Body
variable {E X T V S : Type} {I M : T → Type}
inductive Demand (T : Type) where
  | node (n : Nat) (tag : Fin (n+1) → T) (d : Fin (n+1) → Nat)
      (child : (i : Fin (n+1)) → Fin (d i) → Demand T)
def Prescription (V : Type) (M : T → Type) : Demand T → Type
  | .node _ t _ q => List V × ((i : _) → M (t i)) ×
      ((i : _) → (j : _) → Prescription V M (q i j))
abbrev Path := List (Nat × Nat)
abbrev Limit (I : T → Type) := Path → List (Sigma I) → Cost → Prop
structure Ops (view : E → X) (V S : Type) (I M : T → Type) where
  init : E → S
  front : S → V → Prop
  learn : S → V → Option (S × Cost)
  learn_front : ∀ s a r k, learn s a = some (r, k) → front s a
  call : S → (t : T) → M t → I t → Option (S × Cost)
  allowed : X → (q : Demand T) → Prescription V M q → Prop
  fee : X → (q : Demand T) → Prescription V M q → Path → Cost
variable {view : E → X} (o : Ops view V S I M)
inductive Reach (e : E) (b : NQ) : S → Prop where
  | start : Reach e b (o.init e)
  | step {s s' : S} {k : Cost} : Reach e b s → k.l ≤ b →
      ((∃ a, o.front s a ∧ o.learn s a = some (s', k)) ∨
       (∃ t f i, o.call s t f i = some (s', k))) → Reach e b s'
def PassNode (L : Limit I) (c : Path → Cost) :
    (q : Demand T) → Prescription V M q → Path → S → Cost → List (Sigma I) → Prop
  | .node _ t _ q, (as, f, next), h, s, k, log =>
    ∃ r z, as.foldlM (fun (w : S × Cost) a => (o.learn w.1 a).map
      fun y => (y.1, Cost.add w.2 y.2)) (s, Cost.add k (c h)) = some (r,z) ∧
    ∀ i x, ∃ r' u, o.call r (t i) (f i) x = some (r',u) ∧
      let l := log ++ [⟨t i,x⟩]
      L h l (Cost.add z u) ∧ ∀ j, PassNode L c (q i j) (next i j)
        (h ++ [(i.val,j.val)]) r' (Cost.add z u) l
def Uses (a : V) : (q : Demand T) → Prescription V M q → Prop
  | .node _ _ _ q, (as, _, next) => a ∈ as ∨ ∃ i j, Uses a (q i j) (next i j)
def Ready (e : E) (b : NQ) (q : Demand T) (p : Prescription V M q) :=
  ∀ a, Uses a q p → ∀ s, Reach o e b s → o.front s a →
    ∃ r k, o.learn s a = some (r,k) ∧ k.l ≤ b
def Pass (H : E → Prop) (q : Demand T) (L : Limit I) (b : Option NQ) :=
  let L' : Limit I := fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a
  ∀ x, (∃ e, H e ∧ view e = x) → ∃ p, o.allowed x q p ∧
    ∀ e, H e → view e = x →
      PassNode o L' (o.fee x q p) q p [] (o.init e) Cost.zero [] ∧
      (∀ a, b = some a → Ready o e a q p)
def Deliver (H : E → Prop) (q : Demand T) (L : Limit I) := Pass o H q L none
def Dominates {Q : Type} (D C : Q → Prop) := ∀ t, C t → D t
infix:50 " ≽ " => Dominates
def Certified {W Q : Type} (D C : W → Q → Prop) :=
  Nonempty W ∧ ∀ w, (D w ≽ C w) ∧ ∃ t, D w t ∧ ¬ C w t
```

The table uses §4's exact experiments. A winner is strict, × means incomparable, = tie, ? abstention. “Same” repeats Assigned. Controls 2 and 3 include the stress cases repeated in 13 and 14.

| Control | Assigned | Selected |
|---|---|---|
| 1 G broad / hard 11 | independent / = | × / ordered |
| 2 unit B vs empty, blank / prior A | B / B | B / B |
| 3 split / smooth / append advanced (broad and hard 5) | split / smooth / longer and = | same |
| 4 X or Y vs X alone, novice / Y credit | = / two routes | same |
| 5 inert 10,000 / irrelevant cliff / optional parallel route to A / unreachable | = / = / = / = | same |
| 5 independent A+B vs A, unit / higher B / higher B capped below B but allowing A | union / union / = | same |
| 6 flexible / joint / sunk repair | flexible / joint / repair | same |
| 7 pool / swapped final / balanced vs extremes | D / = / × | same |
| 7 Direct vs Alternative broad / final equal-price bill at three | × / Alternative | same |
| 8 novice / hard one / experienced, Direct easier / experienced, Direct harder | × / Foundation / Direct / × | same |
| 9 bijection / closure / internal folding / headings alone without measurement | = / = / = / ? | same |
| 10 parity / greeting choices / addition / empty solver claim | Compare / = / addition / = | same |
| 11 interference / counts / gap / coupled | repair / ? / lower / lower | same |
| 12 G with independent or gated W, broad / hard 11 | independent / = | × / ordered |
| 13 prior A, B vs empty broad / hard zero / hard one | B / = / B | same |
| 14 append advanced 6, broad / hard 5 / hard 6 | longer / = / longer | same |
| A and B, acceleration broad / hard 5 / hard 6 | new / = / new | same |
| C, distinct views at one | pass | pass |
| D, G with interference broad / hard 11 | independent / = | × / ordered |

## 4. Proofs and separating experiments

**Operational lemma.** List induction gives exactly the completed lessons and their accumulated charge, with no successful result after a failed lesson. At a node the fold therefore fixes one preparation before the universal tag and input clauses. Each child receives precisely that call's resulting state, log and total. Tree induction gives success on every attempted play (counting a failed prefix as failure) with every check at its own node, and conversely by restricting successful plays to each branch (all choices nonempty). Weakening limits preserves passing. The same argument proves a transport rule. For each passing prescription family provide an allowed replacement family, uniform on views, succeeding on the same external plays with no larger cumulative costs at every demonstration. For Selected start with a qualifying witness and transfer its invitation bounds to the replacement. For instance, for each selected replacement invitation at a bounded reachable state, exhibit a corresponding original selected invitation at a bounded reachable state for the same start whose safety implies the new one's safety. Downward closure proves inclusion. This rule is sufficient, not necessary.

**Order.** Identity and composition of implication give a preorder. Mutual implication is equality of passing sets, giving a partial order on classes. Strict inclusion is irreflexive and transitive since an added member survives further inclusion. Restriction preserves weak inclusion. A lost test matters to a user valuing just its indicator. Inclusion is sufficient for every monotone valuation of the set. This argument does not select the beneficiaries.

**Control conventions.** Unless stated otherwise use one fresh start, no outside methods, unit work and peak per lesson, persistent repeatable unit calls with no effects, equal space, and exactly the stated unlocks. All legal finite timetables are available with selection included in the quoted totals, no extra charge. Costs are hypothetical complete measurements. Use all trees over the named tags unless a workload is specified. For persistent unlocks, copying a route or postponing its unnecessary lessons until needed is justified below by cumulative bounds. Unless specified, lesson charges are $(p,l,0,0)$, calls $(0,0,1,0)$ and $c_h=0$. Thus every indicated legal substitution is allowed at equal fees. When every opening succeeds at unit peak and study is required at entry, a passing timetable qualifies exactly at $b≥1$. The first invitation witnesses necessity and every opening fits. Empty lists make readiness vacuous. Calls and fees must still fit the peak.

**Extension and projection.** For old tests suppose every allowed successful old offer embeds uniformly by view, still allowed, with no larger cumulative charges and identical external plays. For each bound require that every newly reachable opening of a copied lesson on this offer is safe whenever that lesson was safe at all its old bounded openings. Then every old success transfers by the operational lemma. A sufficient check is to project each new bounded history to an old bounded history preserving those openings and outcomes. For equality also require transport back, only for passing offers in the comparison mode. At a hard peak an addition whose every first use exceeds the peak cannot occur in either a passing play or a bounded history. If old actions retain exactly their outcomes and openings, no extra calls become possible there, and offers using only old actions retain exactly their admissibility and fees, identity works both ways. This argument requires absence of new free effects.

When projecting by sublists, require the projected lists with the stated methods to be allowed, the projected action sequences to succeed with no greater folded charges between checks and the corresponding $c_h$ to be no greater, or prove the combined cumulative bound directly. Check safety of retained lessons in the destination too. No blanket sublist closure of licensing, admissibility or fee monotonicity is assumed. A setup discount conditional on taking both lessons could invalidate projection.

### 1 and 12. Witness G at two scales

Use the [reported loads](dag-improvement.md) conditionally. U and V teach their namesakes in one work unit each. U peaks at $10.5$ in either position. V peaks at $151/8=18.875$ first and $169/16=10.5625$ after U. Both orders complete when permitted. In the larger experiment W teaches a third task in one unit at peak 20, either independently or only after V, with no other effects.

Independent copies every Ordered timetable for Assigned. V by work one separates ordinarily. For Selected, every timetable delivering V uses V. In Independent its entry invitation exceeds 11, even if the timetable says U first. Ordered qualifies via U,V at work two and peak 10.5625. These opposite witnesses prove broad incomparability. On the joint UV bundle alone both require two lessons and U,V minimizes peak, so ordinary delivery ties and only the qualified separation remains. W changes neither witness.

At hard 11 no passing timetable includes W or V before U. Every passing Independent timetable thus runs unchanged in Ordered, whose U and V invitations all fit on bounded histories. This proves inclusion, strict for Selected by V. Independent still qualifies for U by U alone. Assigned ties by copying back. With U credited initially throughout and equal overhead the two orders coincide. The [issue register](dag-improvement-issues.md) X1 precludes inferring full-domain correctness from historical sheets.

**D.** Let independent W before V raise V's prepared peak to 11.1 in both courses. The prefix U,W has peak 20, so induction on reach at 11 excludes it and every other prefix containing W. The preceding witnesses and hard inclusions still apply. Ordinary copying still holds because identical histories incur identical interference. At bound 20, U,W really does expose V at 11.1. If W instead peaked at 11, this very history would defeat Ordered's qualification for V at 11.

### 2–4, 13 and 14. Coverage, decomposition and alternatives

With no baseline solver, empty passes nothing. A single B lesson with $(p,l)=(1,1)$ wins by B at work one. With a persistent prior A and independent B, every empty-course delivery is A-only and copies using empty lists at every bound. B separates broadly and at hard one. At hard zero neither course can study B, so they tie. Even if B also accelerates A, unchanged no-study offers preserve all old tests. For example take prior A at $u=2$ and learned A at $u=1$. A by $u=1$ gives another gain at one.

For T alone replace one $(1000,1000)$ lesson by two $(1,1)$ lessons in sequence. For smoothing replace the chain $(1,1),(1000,1000)$ by $(2,2),(2,2)$. Only completion unlocks T. First-call preparation drops respectively to $(2,1)$ and $(4,2)$ from $(1000,1000)$ and $(1001,1000)$. Repeat calls unchanged. The new work caps separate. In a required chain of constant peaks the first lesson exceeding $b$ has a reachable source via the earlier lessons. Thus qualification requires and suffices for the maximum to fit, proving transfer in both examples.

Take A at $(1,1)$ then B at $(1,5)$ and append C at $(1,6)$ after B. Each teaches its namesake. On old trees erase C, which affects no old call or opening. Conversely copy old lists, since interleaving C changes no old invitation. C by three separates broadly and at six. At hard five no C can occur and AB at two still passes on both sides.

For P2 let X or Y enable a further lesson T via $\mathcal P_T=\{\{X\},\{Y\}\}$. Only T confers an external call. From scratch every successful first demonstration costs at least two. Either course can always take X,T for two then repeat calls. Both have threshold one even along X,Y,T. Both X,T and Y,T work in the richer course. This proves a tie. With true guards a compulsory set contained in both singletons is empty and would admit T initially. Thus the gate distinction survives even when the comparison ties. If Y alone is already credited and the one-route course gives no equivalent credit, the two-route course wins at work one on that start.

With Y credit every first call still needs T. The two-route course can always take T alone, preserving all deliveries and unit qualifications. No penalty arises from a learner hypothetically clicking X as well. A rule demanding T within two arbitrary legal study choices would fail on X,Y and reward restricting access to X alone.

### 5. Clutter, cliffs and unions

* Add 10,000 inert independent lessons to unit A. Apply extension and projection, also if one peaks at 12 or fails whenever attempted. For the trap below use direct transport since its gate can close. A failed attempt cannot be in a passing family. An irrevocable dead end disabling still-needed A cannot help obtain A either. For a concrete trap let a public mastery flag permanently close the gate to unlearned A and leave learned A untouched. Successful A plans erase it, and remaining A invitations still have exactly unit peak. All tie. If actual inspection unavoidably costs one extra preparation unit before A with no offset, clean strictly wins by A at one and copying at lower cost.
* Add independent Z giving exactly A at $(1,12)$ alongside A at $(1,1)$. Match the first acquisition by ordinary A and omit duplicates. This weakly lowers all totals. Any qualified plan in the enlarged course selects an entry lesson of peak at least one, so the replacement qualifies. Conversely choose A throughout and its openings remain safe. Both rules tie, also if Z peaks at one. Section 5 gives the distinct verdict for observed unsafe advice.
* Independent A+B preserves both singleton courses by projection of histories. Each missing singleton separates and AB together costs two. With B at $(1,12)$ the union still wins over A broadly by B. At hard one B is impossible, giving equality with A. A permanently false gate preserving all offers and behavior gives an unreachable addition and a tie by identity. With basic gates and always successful lessons every vertex is reachable without a cap by linear extension.

### 6. Which future can still be met?

Use enriched guards for exclusive choices. Flexible teaches A then either B or C exclusively. Committed teaches either $A_B$ or $A_C$, each giving A and permitting only its indicated extension. Map either first lesson to A and copy the extension. This preserves every successful play and peak. A at one with children B and C each due by total two separates. A fixed first choice precludes one child.

One lesson giving both A and B dominates exclusive singleton lessons by mapping either to that lesson. The bundle demanding either immediately after the same preparation separates at one. Separate singleton successes miss it.

For sunk work, allow either early A at one with no extension or a disjoint route giving nothing at one and AB at two. Repair with A then AB (second lesson adds B). Map the early lesson to the first and the long route to the chain. Every old call remains available at equal cost. A due at one followed by B at two separates because the early choice cannot extend. Requiring AB at one fails on both, even if the examiner would happen to ask A.

### 7. Budgets and prices

* Use one unlock and one repeated task, considering one or two calls. The scalar execution charges indexed by first input 0 or 1 are respectively $(1,3)$ in D and $(3,3)$ in C. The second costs $(3,1)$ according to the remembered first input in both. D never costs more on a play. Totals $(4,4)$ versus $(6,4)$ separate at four.
* For A then B within ten preparation units take two chains with incremental work $(2,8)$ and $(8,2)$ and equal peaks. On this workload check only the final preparation cap, with identical calls. Both pass at ten and tie for all final caps. Both splits can even occur under one timetable if a hidden start changes charges. Separate fixed stage bounds covering both must sum to at least sixteen. If early A is protected as well, the first chain strictly wins by A at two, since every other demonstration can occur at equal or lower cumulative work. The table's swapped-final tie concerns the final cap only.
* For one task use a sole lesson with $(p,u)$ giving preparation and per-use work $(2,4)$ for Direct or $(8,1)$ for Alternative. With $n≥1$ calls separate caps on preparation and use favor opposite sides. For **final bill caps alone** at fixed usage and positive prices $a,b$, Alternative wins iff $8a+bn<2a+4bn$, equivalently $3bn>6a$. At equal prices Direct wins once, equality holds twice, Alternative wins three times. With intermediate bill caps at equal prices the three-use comparison is incomparable. Direct meets six at the first use against nine, Alternative meets eleven at the third against fourteen.
* For a single demonstration let permitted methods offer $(u,m)=(3,3)$ on one side and a choice of $(1,5),(5,1)$ on the other with equal preparation. Simultaneous caps $(3,3)$ and $(1,5)$ separate oppositely. The midpoint is the arithmetic mean, so the cheaper extreme costs at most the midpoint at any nonnegative linear prices. Adding the midpoint to the extremes strictly improves delivery at equal safety despite unchanged minimum linear bills.

### 8. Starts

Novice Direct reaches A at two and AB at eight with peak two, Foundation at three and five with peak one. Use two-lesson chains with each lesson at its stated course peak. A by two and AB by five separate oppositely. At peak one Direct cannot teach anything and Foundation wins. With A already credited and callable, take remaining B work one in Direct and three including bridging in Foundation. Let the respective residual peaks be $d,f>0$. For A alone no B is needed, so both retain all baseline qualifications. Every tree asking B requires that lesson somewhere, and it is open at entry at the corresponding residual peak. When $d≤f$, copying B and the A calls gives Direct dominance, strict by B at one, for instance $d=1,f=2$. When $d>f$, for instance retaining the novice peaks $2,1$, B by one still favors Direct and B at peak $f$ favors Foundation. A strict Direct verdict regardless of the residual peaks would violate preservation of actual peak budgets even for Assigned. Restricting to ordinary tests with only preparation work caps, Direct wins either way.

Under both rules two indistinguishable starts needing opposite first lessons with irrevocable failure on a wrong choice fail the joint cohort test by the single first list, even if each would pass in a separate known-start experiment. A paid diagnostic needs an explicit observation stage or a common effective operation doing the diagnosis internally with its full effects and cost. The present list language cannot branch on a private result.

### 9. Invariance with a measurement obligation

**J1 theorem.** For each cohort and tree suppose allowed offers correspond in both directions with identical play success and cumulative costs, lists transported by a vertex bijection, and identical sets of invitation outcomes (failure or peak) per start, bound and corresponding vertex on bounded histories. Then courses tie under both rules. Transport each witness. Its selected lessons correspond and equality of outcomes preserves each universal safety check.

A vertex renaming transporting bodies, gates, credits and the interpretation equivariantly has these properties by induction on reach derivations and then on the prescription. Basic transitive edges preserving closure leave gates and credit requirements unchanged. Identity applies when the other laws, including prices, depend on edges only through closure. Charging raw edges violates this premise.

Inside one unchanged opportunity with no intervening choice, credit, observation or fee, fold the same ordered substeps with state threaded through each. Composition of partial updates has the same first failure or final state under rebracketing. Associativity of $⊕$ gives identical charges including peak. Thus the interpreter's lesson transition is unchanged and identity applies. This proves zero-fee additive regrouping at fixed mastery boundaries.

**M4–M5 premise.** If printed headings cross actual opportunities, an independent assessor must establish that both presentations induce the same opportunities, observations, charges and gates, or prove another comparison. J1 has no boundary recovery procedure. Even agreement of total block costs need not preserve the invitation points. In [Decomposition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Decomposition.lean), squaring reported chunks with fee one gives 17 versus 10 on 4 versus 2+2. Linear work with fee one gives 5 versus 6. In general hiding a boundary saves exactly one positive fee under that rule. Neither calculation proves the premise. With genuine extra events and fixed fee $f$, the complete additive bill falls exactly when $after.sum+kf<before.sum$ for $k$ additional events. Access and peak still need separate checks.

### 10. Methods and task contracts

On two bits, disagreement equals parity since counts zero and two mean agreement and one means disagreement. Compare has $(p,l,u)=(3,2,2)$ versus Count-then-reduce $(4,3,3)$ with one lesson each. Substitution preserves all calls and lowers peak. Preparation three separates. A constant bit fails twice.

Use [Task.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Task.lean)'s greeting relation. Hello requires “hola”, good morning permits “buenos días” or “buen día”. Either fixed morning choice ties at equal costs and effects. For exclamation use the actual intermediate string as witness. For a guarantee using only the two relational contracts require $∀i,m,o,\ R₁(i,m)∧R₂(m,o)→R(i,o)$, applied to the two realized outputs. A narrower implementation may instead prove a narrower intermediate contract. Separately, with answer sets $\{a,b\},\{b,c\}$ on distinct displays, constant b ties the pair a,c at equal charges and effects. With one collapsed display only b works. Adding $\{a,c\}$ to that display makes the intersection empty, so no deterministic method works there. A common answer is necessary by identical displayed behavior, insufficient for cheap recovery.

For addition on $Nat×Nat$ display both arguments. One taught method repeatedly increments a copy of the first while decrementing a copy of the second to zero. The sum stays constant and the second strictly decreases. Charge copying, iteration and output. With no baseline solver this beats empty at an unrestricted numeric limit, even without a uniform finite execution cap. Dropping the second argument identifies $(0,0)$ and $(0,1)$ with conflicting answers. Leaking the sum or computing it in decoding changes the experiment. The prescribed method precedes $∀i$, so $∀i,∃f_i$ cannot establish a pass. With no lessons an unsupported solver assertion yields exactly the empty performance under the common law. An interpretation granting it special entry powers is inadmissible.

### 11. Interference and evidence

Let X unlock T and Y after X unlock independent U. T costs one at X and three at XY. Repair keeps it at one with all else equal. Copy every plan. If U costs one, the bundle $\{T,U\}$ requires both lessons but executes just one tag. Execution cap one separates since the worst costs are $\max(1,1)=1$ for Repair and $\max(3,1)=3$ otherwise. For U then T, cumulative execution cap two separates totals two and four. This makes the interference externally observable even at graduation. Without any reason to acquire Y and with equal qualifications the courses can tie by avoiding Y. Same mastered set need not imply same charge if XY and YX have different histories.

The independent target is actual successful demonstration by the stated learners following realizable assignments, within actual burdens and with the stated protection on real invitations. A model pass needs faithful implementation and upper evidence on all required plays. A delivery failure needs exclusion of **every** allowed assignment, for example by a necessary cost or incompatible branches. For Selected exclude every qualifying assignment. One unsafe invitation at a bounded reachable state suffices if every successful assignment for that view uses the lesson. A spurious modeled failure cannot certify a gain.

Let $W$ be the nonempty set of jointly possible interpretations consistent with the evidence, containing the actual world. Write $P_C^w$ for actual passing sets. A strict certificate for D requires
$$
 ∀w∈W,\quad P_C^w⊆P_D^w\quad∧\quad
 ∃q∈Q,\ q∈P_D^w\setminus P_C^w .
$$
Sufficient by membership, necessary for a verdict entailed by exactly this information since a contrary world has the same evidence. An overapproximation can force conservative abstention. Equality or two-sided separation must likewise hold throughout for a certified tie or incomparability. Otherwise abstain on the exact category. An actionable common gain requires $∃q,∀w$ in the difference. If decisions must also be made before model uncertainty resolves, require a common prescription across those worlds for the claimed delivery. Worldwise comparison alone gives neither uniformity.

For one unavoidable preparation block unlocking the same task, all else equal, with all integer drill caps, fewer drills strictly wins by copying every demonstration and separating at the smaller bill.

* In [Gaming.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Gaming.lean) count $m>0$ permits any total at least $m$ by placing excess in the first lesson. Independent hidden burdens allow either ordering or equality. Abstain. Any scalar assigning different scores to two counts would assert an unsafe strict direction, proving the countMustTie conclusion for aligned scores.
* $[7,9]$ versus $[11,14]$ certifies strict savings with common cap nine. Shared $k$ versus $k+1$ for unknown positive integer $k$ certifies strictness at cap $k$ in each world. For all such $k$ no fixed test separates throughout in this one-block experiment. Passing the cheaper course for every $k$ includes passing at $k+1$, exactly the dearer course's charges at $k$. Marginal overlap is inconclusive.

### Audit cases A–C

**A.** Use Control 14 with calls A at 1, B at 10, C at 1, and C also teaching A at $1/2$ execution work. For A followed by B impose $(p≤1,l≤5,u≤1)$ then $(p≤2,l≤5,u≤11)$. At hard five choose $[A]$ then $[B]$ with the original methods. Totals $(1,1,1,0)$ and $(2,5,11,0)$ meet the stated caps exactly in work and use. Every opening of either lesson fits. The accelerated root $[A,B,C]$ costs $(3,6,1/2,0)$ and fails both preparation caps there. Across all old tests copy the original prescriptions. C adds no interference even when reachable. At five projection is identity since neither C nor its method is available. At six and broadly C by three separates, as does A by $u=1/2$.

**B.** Cheap B at $(1,5)$ gives $u=10$, Mid B at $(4,5)$ gives $u=8$. Add Advanced at $(1,6)$ after Mid, giving C and fast B each at $u=1$. Cheap alone costs $(1,5,10,0)$ and qualifies at five under $p≤2,u≤10,l≤5$. Mid alone exceeds work and Mid,Advanced costs $(5,6,1,0)$. Old openings are constant and old plans copy at every bound. At five Advanced cannot occur, proving equality. At six and broadly B by $u=1$ separates since every old call costs at least eight. Likewise adding an independent alternative at $(1,8)$ alongside Basic at $(1,2)$ preserves every Basic test and ties below eight under hard caps. With identical calls it ties throughout by first-acquisition substitution as for Z. With a strictly faster call it gains the corresponding execution test at eight.

**C.** Start $e_1$ has no solver and takes A at $(1,1)$ with a unit call. Start $e_2$ has a zero-cost baseline A and would face $(1,10)$ for study. Use distinct views, the lesson and learned method for the first, empty list and baseline method for the second. Totals $(1,1,1,0)$ and zero both fit hard one. Only the first view selects A and all its openings there have peak one. Factorization proves the joint claim for every common test passed separately. With identical views and otherwise the same resources, a common list must include A for the first and then exceeds one for the second.

## 5. Dual tracks and the observation boundary

**Two real routes.** Add to Ordered a separate Direct lesson at $(1,18.875)$ teaching V at entry. Safe opens only after U at $(1,10.5625)$. Direct stays at its stated peak. All methods persist with the same call costs and no interference or extra fees. Copy every Ordered offer. Even after Direct the old openings are unchanged wherever present. Direct gives V by work one, so the dual course strictly wins broadly. At hard 11 it ties Ordered by identity on bounded histories and plays. Compared with Independent it strictly wins at 11 under Selected. It also wins broadly under Selected. Replace V taken first by Direct, V after U by Safe, consistently along each public branch. Every view using V in Independent already needs $b≥18.875$ to qualify, so both replacements fit. U alone is unchanged. The reverse fails on qualified V at 11. Assigned sees equal delivery between dual and Independent. Simulate the first V acquisition by Independent's V at that point (weakly cheaper after U), skipping any duplicate.

**Why lesson identity matters.** These two simulations prove equality of ordinary external feasibility for *every* tree and limit, including capped ones. Even Independent and Ordered agree on all ordinary hard-11 tests. Thus a rule factoring through those feasibility sets alone cannot give the Control 1 hard verdict. Selected explicitly observes which actual opportunity the learner is told to take and when it opens. Two links to one lesson with the same admission mechanism still denote one opportunity. Calling its post-U use “Safe” cannot change the entry check. A real second route requires an independently identifiable assignment and an enforced gate on that route. If learners cannot tell which link fulfills the assignment, no such separate guarantee is established. This is a measurement obligation under M4–M5. Accepting a new identifier as proof of a separate route permits gaming.

**Sharp limit.** Fix a bound and an observation map on before/after experiments. Require no loss of old tests on a class $A$ of optional additions, and loss of at least one on a class $B$ of unwanted shortcuts. There exists a binary decision about loss meeting these requirements using only the observations iff their images on $A$ and $B$ are disjoint. Necessity follows by applying the same decision to equal observations. For sufficiency mark precisely the image of $B$ as loss on the promised cases. This is information-theoretic, without a computability or preorder claim. For hard-peak test inclusion itself, equality of old and new feasible sets already rules out any loss.

If optionality covers every extension preserving the old route and adding only a higher-peak way to reach an existing task sooner, the dual example itself belongs to both classes when all direct shortcuts must be penalized. Even requiring faster **execution** gives an overlap when Direct also reduces $u$ from 1 to $1/2$. An honors course and a course pushing that shortcut at novices can have identical tasks, gates, effects, costs and feasible plays at **all** bounds. Their different advice is absent from these observations. Conversely audit cases A and B alone do not force this universal axiom. A rule observing unrestricted work and use could distinguish a preparation saving with unchanged use from a pure use saving. It cannot infer advice from that distinction, and penalizing the former would also penalize an honors route with precisely that saving.

**Exposed as a separate beneficiary.** Given independent evidence of a public recommendation $Show(C,x,q,π_x,obs(s),a)$, extend the antecedent “selected” in Ready to “selected or shown as suitable” at that state. Keep the same reach and delivery. Require view locality, invariance under actual opportunity renaming, fixed advice independent of limits, and charge necessary navigation. With only selected advice all controls follow verbatim, including A–D. More generally a Selected success survives iff some qualifying witness has no unsafe extra recommendation on its bounded histories, by expanding the conjunction. A separate honors opt-in outside the learner's recommendations preserves the dual tie at 11. If Direct is recommended at entry to every V assignment, with no extra advice elsewhere, Ordered wins at 11 by V and identity on all other passing plans. Broadly they are incomparable by that test and work one. Likewise if Z is recommended at entry for every A assignment, clean strictly wins by A at one and the projection in Control 5. For a gated accelerator, advice must coincide with an opening. In audit A, recommending C after A,B breaks readiness at five because that prefix fits and C peaks at six. Mentioning the closed C only at entry does not. Without exposure evidence report only Selected or use §4.11's world test for the stronger claim.

## 6. Downstream contract

| Decision | What must be supplied or proved |
|---|---|
| J2 | Fix bundle disclosure, branching and retained effects. Test joint calls and paid continuation from the same state. |
| J3 | Establish cohorts, public priors, verified credits, diagnosis and bridging costs. |
| J4 | Select workloads, safety scope, cumulative limits, units and prices before judging. Preserve reversals. |
| J5 | Justify actual coverage, realizability, coupled evidence and the uniformity required of certificates. |
| T1–T3 | Fix independent domains and relations, prove deployed total correctness and composition, audit access and conversions respectively. |
| C1–C2 | Realize the common effective operations and charges. Establish what selection, recognition and assignment production are actually available. |
| M1–M3 | Justify earned resources, procedural identity and transfer from actual practice, including duplicate credit and facts. |
| M4–M5 | Measure actual acquisition and peaks. Establish real boundaries, regrouping invariance and any subdivision bound. |
| P1–P3 | Separate use, help and necessity. Validate gates and attainable alternatives. Preserve history wherever interference requires it. |

The [order result](../../results/prerequisite-orders.md) supports the basic frontier. The [modeling boundaries](../../results/modeling-boundaries.md) explain the extra assumptions. This is a proposal for supplied DAGs under the [charter](../../charter.md), with proof sketches. The standalone blueprint elaborates under Lean 4.35.0. The theorems remain paper arguments. No adoption or empirical calibration is claimed.

