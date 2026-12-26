# F3 · Cue competition and heuristics as choice

**Draft for review.** A learner can know how to perform a procedure and still have to select it. Charge retrieval when the learner requests an independently learned procedure. Inside a running procedure the machine pays for the tests, moves and inferences it actually executes.

Consider moving a cursor just past the end of an arbitrary nonempty word. One lookahead shortcut saves **seven ticks** on every word of length at least five after paying for recognition and competition. It costs five extra ticks on shorter words. A second, smaller shortcut makes the best available execution worse even when the learner may change strategy. With three shortcuts the plain scan strictly dominates the entire larger course in the shared-port judge, including study and live costs. All verdicts start from empty mastery.

## What the experiment commits to

The task supplies only a `Task` and a `Port`. Fix the machine, prices and entrant convention in common. Compare supplied finite prerequisite orders. Each lesson teaches an independently retrievable program, identified by the actual machine program without author labels. Vertices enumerate a set without repetition. Mastery is a predicate on programs with equality by extension. List position has no priority significance.

**Cue resolution.** Use one interface class in this experiment. Every Ink program takes the same board, returns control with a board on success, and can be tried at the same cursor. The cue is an open request for the next board operation. All independently learned entries compete, including entries that would decline or get stuck here. There is no free inspection of ink, task tag, intended use or likely success to narrow the class. This deliberately coarse hypothesis predicts interference even between unrelated routines sharing that interface. The result covers one such repertoire. Applying it to a learner’s entire education would require independent evidence.

**Transfer.** A contiguous complete spelling transfers its direct bindings by `fluent_implies_easy` and Ink containment. Independently requesting a procedure requires having studied it. A substring creates no entry point. Thus equal automatic bindings alone do not identify two learning states. A learner who can retrieve a fragment separately has an additional operation available. Reordering the vertex enumeration creates no such operation.

**Curriculum commitment.** The question is what a learner can do on graduation. `Licensed` requires equality with the full vertex set. Starting empty, the learner must reach it via frontier lessons with the usual study charges. `Comparison.Pass` can choose their order and the subsequent method. It cannot waive a lesson. `exact_toPortCandidate_learn`, `ready_iff_front_fits`, `exact_toPortCandidate_call` and `totalAt_iff_solves` connect this interpretation to the existing judge. With a cap, readiness still quantifies over every reachable frontier for each used lesson. The concrete comparisons allow all study peaks and still measure their cost.

In a test allowing a learner to stop at any ideal, an independent optional addition can preserve each earlier plan and add new ones. No penalty assessed only on actual retrieval can force the learner to incur the cost of an unstudied option. Graduation belongs to the course comparison, never to the external task. It deliberately precludes intermediate assessments. No optimality claim about optional catalogues follows.

## Operational semantics

A method is a finite nonempty sequence of choices. Each choice gives a finite nonempty priority queue. The prescription fixes both before seeing the input. A queue can omit any entry or try it again on a changed board. Explicit decline advances along the queue. Commitment ends that choice and passes the board to the next choice. The last commitment supplies the submission. Exhaustion, a stuck inference or divergence fails. Acceptance is consulted only on the final submission. Classical extraction in `fire` selects the unique execution of a specified program, as proved by `fire_iff`. It cannot search for a successful method.

In the result pair, true means commit and false means decline. Both carry the actual display. A plain block commits. A guarded entry runs an arbitrary ordinary block, samples one relative cell and runs a second block on presence. Absence declines with the current ink and cursor. The preparation may itself sweep an unbounded word. Returning to a previous position requires real moves. An empty successful continuation still commits. A failed block cannot emit a decline. The conditional transfer has its own spelling token. Its two-tick sample uses the same presence-test binding as a sweep with empty body at that offset. This is an explicit choice of binding identity. The test holds one slot. Both branches pay the trace up to the decision.

The method language supplies sequencing and priority. Every data-dependent branch comes from machine execution. The model charges performed operations and selection, with no separate price for storing a prescription. It permits arbitrarily long finite prescriptions.

## Law 6 and the scope of the ceiling

For a successful method let \(v\) be its number of choices, \(N\) the number of learned entries, \(r>0\) the rival price and \(W\) the tick price times the sum of machine ticks including every decline. Each choice resolves one request among all \(N\) entries. Advancing within its precommitted order incurs real guard work without another retrieval decision. The assessment coordinate is

\[
T=W+r(N-1)v.
\]

The ordered cost adds investment and time and takes maxima of study peak and execution live load. It exposes no separate raw-work coordinate. A downward test can ignore time, but cannot discount selection while imposing a raw execution deadline. Live load remains independent. A time advantage alone never licenses a conclusion about all four coordinates.

* **Prompted study.** More mastery can only make bindings easier on a fixed outline. `prompted` proves the resulting order on study charges. In a lawful licensed execution each direct event comes from an attempted learned outline, hence its binding is already easy. Assessment charges physical ticks directly. Live load still uses `measure`.
* **Replay.** By `replay`, adding a fresh entry preserves the license of the same method at graduation and strictly increases its time. Execution does not read the DAG. A different method could do better. `beneficial` gives the exact break-even condition for two traces with nonnegative extra exposure. The work saving must exceed the rival price times the increase in \((N-1)v\).
* **All alternatives.** Suppose each rival run saves at most \(S\) physical work units, has at least \(k\) more entries and makes at least as many choices as the baseline. Applying `bounded_repertoire` to each gives \(T' + S \ge T + rkv\). Strict improvement requires \(rkv<S\). Equality permits a tie when both bounds are attained. For positive integral \(S\) at most \(\lfloor(S-1)/(rv)\rfloor\) additions can improve time. With zero savings no addition improves it. A route using fewer choices requires comparing actual exposure. A uniform bound over unbounded inputs needs a uniform saving argument.
* **Inlining boundary.** `no_competition_iff` proves that licensed assessment costs exactly its physical time iff the repertoire has one entry. This holds for every spelling, including a long chain of conditional sweeps. That chain pays its whole outline at study and every executed test at runtime. It can avoid retrieval competition entirely. Calling its internal branches separate rivals would require semantics identifying those decisions. The ceiling bounds independently retrievable entries under the stated savings and visit hypotheses. It cannot bound code size, internal cases or all possible courses solving a task.

## A word of arbitrary length

The input is any nonempty list over a two-glyph alphabet. Put its glyphs on consecutive cells starting at the origin, with every other cell blank. Start at the origin. Read out only the final cursor position. The required site is the first cell after the word. The display has no length field or auxiliary marks. No internal move, scan or intermediate result is required by the task.

Use unit prices except for a rival price of six, chosen to exhibit the threshold. A window of radius three permits an offset of three from the cursor. The procedures below are supplied course content. The machine admits arbitrary programs.

* \(G\) sweeps east while the current cell is occupied. Each iteration costs two ticks for the test, one to move and one to return. There is one final negative test. With \(n\) cells remaining the cost is \(B(n)=4n+2\).
* \(H_j\), for \(0\le j\le3\), first moves east. It tests the cell \(j\) steps ahead of the new position. If occupied it moves another \(j+1\) steps and sweeps as in \(G\). Otherwise it declines at the new position. Contiguity justifies crossing every skipped cell. `hit` and `miss` prove the exact runs starting at any natural cursor index, including after previous declines.

Try \(H_3\) then \(G\) in one queue. A hit covers five cells for seven ticks before the residual scan. The saving is \(20-7=13\). A miss takes three ticks and advances one cell, so the fallback costs \(B(n-1)\). This saves one physical tick. The same policy solves every input. The induction in `sweep_eval` supplies sufficient depth for each length separately.

| Edgeless curriculum | Policy | Time for lengths 1 through 4 | Time from length 5 |
| --- | --- | ---: | ---: |
| `base` · \(G\) | \(G\) | \(B\) | \(B\) |
| `quick` · add \(H_3\) | \(H_3,G\) | \(B+5\) | \(B-7\) |
| `extra` · add \(H_0\) | \(H_3,G\) | \(B+11\) | \(B-1\) |
| `crowded` · add \(H_1\) | \(H_3,G\) | \(B+17\) | \(B+5\) |

These are achieved times. The comparison must also rule out faster strategies on the losing side.

### Why the bound holds for every policy

Start with the first completed queue. A general scan pays \(B(n)\). On a hit \(H_j\) pays \(3+(j+1)+B(n-j-2)\), so its saving is \(3j+4\), at most thirteen. A decline is possible only with four or fewer cells left. It costs three and passes the actual new cursor along. Induction on the remaining queue gives at least \(2\min(4,n)\) ticks, sufficient to bound the decline case even with repeats and movement past the end. For the first three courses the same induction gives at least \(3n\) ticks when \(n\le4\). The only possible shortcut hit there is \(H_0\), costing \(4n-2\) for \(n\ge2\). Every completed queue contains an event holding at least one slot.

`queue_bound` proves these facts. `lower` uses the first queue’s trace, nonnegative tail costs and `bounded_repertoire` to cover **every** licensed successful sequence, with no restriction on repetition, order or number of choices. With \(k\) additional entries drawn from this family, time is at least \(B(n)+6k-13\). This bound is attained for long words with \(H_3\) first. Two additions can still improve by one tick. Three lose by at least five. `attains` verifies both cases and their all-input executions. The bound concerns these supplied programs. A different program could exploit the same contiguous word with repeated long strides and change the saving bound.

### What the judge proves

Use one entrant, one task tag, no continuation and no cap. `exam_iff` characterizes actual `Pass` for every populated cohort and every limit on this domain. One full study path and one method must work for every input. The limit sees the public input log and the sum of study and assessment charges. `complete` constructs a path from the empty state using attainability of the full ideal. `gap` imposes a deadline on one specified log while retaining correctness everywhere.

1. **Useful choice.** On a five-cell word `quick` takes 15 ticks where every `base` method needs at least 22. On a one-cell word `base` takes six and every `quick` method needs at least nine. `three_regimes` and `short_gap` prove separating exams in both directions. These courses are incomparable on all downward exams.
2. **Low leverage.** `quick` strictly dominates `extra` for all downward time-only exams. For short words \(4n+7<3n+12\). For long words the seven-tick saving beats the best possible one-tick saving. Even trying the small shortcut cannot reverse the loss. This is a `PortStrictDominates` result on a stated subclass of downward limits.
3. **Overload.** `base` strictly dominates `crowded` for **all** downward exams in this domain. The plain scan needs one live slot. Every successful rival needs at least one. The cold scan lesson costs no more in either study coordinate than any possible first lesson of `crowded`, and subsequent study cannot reduce cumulative charges. `wins` transports every passing exam and supplies a separating deadline. Consequently `crowded` cannot dominate `quick` either, since transitivity would contradict the five-cell separation.

## Limits and open questions

The class has one retrieval interface and explicit entry points. Which independently observable cues justify finer classes without giving the learner a free recognizer? Which data distinguish selection time from ordinary test time and the price of learning a prescription? How should a comparison preserving early access combine that requirement with a graduation guarantee? The proofs below assume no answers to these questions. They establish neither cognitive calibration nor a global optimum.

## Checked sources

Each block is a complete module named by its heading. Use a fresh directory containing the repository’s unchanged `Order.lean`, `Comparison.lean` and `TaskContract.lean` from `src/lean/`. Compile those three in that order, then the six blocks in order. For each module set `LEAN_PATH=.` and run `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 lean -DwarningAsError=true -o Name.olean Name.lean` with its module name. The first two blocks are the proposed source files. The others contain the comparison lemmas and application. Only this draft is intended for the repository.

### SkillModel.lean

```lean
import Order
import Comparison
import TaskContract

/-! Instrumented computations, acquisition in finite prerequisite orders, and task ports. -/

namespace SkillModel

open Order Contracts

/-- An interval's ticks, direct binding, shared slots, and private activation frames. -/
structure Moment (Key : Type) where
  ticks : Nat
  direct : Option Key
  shared : Nat
  attention : List (List Key)

/-- The successive intervals of an execution or a written outline. -/
abbrev Trace (Key : Type) := List (Moment Key)

/-- Keep the caller's slots and private frame live throughout the child trace. -/
def suspend {Key : Type} (slots : Nat) (keys : List Key) (trace : Trace Key) : Trace Key :=
  trace.map fun moment =>
    { moment with shared := slots + moment.shared, attention := keys :: moment.attention }

/-- A program's static accounting, token spelling, and successful executions. -/
structure Computation (Display Program Key Token : Type) where
  outline : Program → Trace Key
  spelling : Program → List Token
  run : Program → Display → (Display × Bool) → Trace Key → Prop

variable {Display Program Key Token : Type}

/-- Execution is deterministic and outlined, with transferable, paid direct bindings. -/
structure Lawful (computation : Computation Display Program Key Token) : Prop where
  unique : ∀ program input output trace otherOutput otherTrace,
    computation.run program input output trace →
    computation.run program input otherOutput otherTrace →
    output = otherOutput ∧ trace = otherTrace
  paid : ∀ program input output trace, computation.run program input (output, false) trace →
    ∃ moment ∈ trace, 0 < moment.ticks
  accounted : ∀ program input output trace, computation.run program input output trace →
    ∀ moment ∈ trace, moment ∈ computation.outline program
  containment : ∀ source target prefixTokens suffixTokens,
    computation.spelling target = prefixTokens ++ computation.spelling source ++ suffixTokens →
    ∀ moment ∈ computation.outline source, ∀ key, moment.direct = some key →
      ∃ outerMoment ∈ computation.outline target, outerMoment.direct = some key
  positive_ticks : ∀ program moment, moment ∈ computation.outline program →
    moment.direct.isSome → moment.ticks > 0

/-- Positive prices for physical work, bindings, holdings, and cue rivals. -/
structure Weights where
  tick : Nat
  bind : Nat
  slot : Nat
  focus : Nat
  rival : Nat
  positive : tick > 0 ∧ bind > 0 ∧ slot > 0 ∧ focus > 0 ∧ rival > 0

/-- Work and simultaneous live load for one activity. -/
structure Effort where
  work : Nat
  live : Nat

/-- Cumulative study investment and peak, and assessment time and load. -/
structure SkillCost where
  investment : Nat
  peak : Nat
  time : Nat
  live : Nat

namespace SkillCost

/-- The charge for an empty sequence. -/
def zero : SkillCost := ⟨0, 0, 0, 0⟩

/-- Time accumulates, while concurrent load takes the larger peak. -/
def add (first second : SkillCost) : SkillCost :=
  ⟨first.investment + second.investment, max first.peak second.peak,
    first.time + second.time, max first.live second.live⟩

/-- Every coordinate of the first charge fits the corresponding bound. -/
def le (first second : SkillCost) : Prop :=
  first.investment ≤ second.investment ∧ first.peak ≤ second.peak ∧
    first.time ≤ second.time ∧ first.live ≤ second.live

/-- Study contributes investment and study peak. -/
def studyCharge (effort : Effort) : SkillCost := ⟨effort.work, effort.live, 0, 0⟩

/-- The additive and peak coordinates form a coordinatewise ordered cost. -/
def orderedCost : OrderedCost SkillCost where
  zero := zero
  add := add
  zero_add := by rintro ⟨_, _, _, _⟩; simp [zero, add]
  add_zero := by rintro ⟨_, _, _, _⟩; simp [zero, add]
  add_assoc := by intros; simp [add, Nat.add_assoc, Nat.max_assoc]
  le := le
  le_refl := by intro; simp [le]
  le_trans := by
    rintro _ _ _ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩
    exact ⟨Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›,
      Nat.le_trans ‹_› ‹_›⟩
  add_le_add := by
    rintro _ _ _ _ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩
    dsimp [le, add]
    exact ⟨Nat.add_le_add ‹_› ‹_›, by omega, Nat.add_le_add ‹_› ‹_›,
      by omega⟩
  zero_le := by intro; simp [le, zero]

/-- A lesson cap bounds the study peak coordinate. -/
def peakBound : PeakBound orderedCost Nat where
  fits charge bound := charge.peak ≤ bound
  fits_le smaller within := Nat.le_trans smaller.2.1 within

end SkillCost

/-- The set of currently mastered programs. -/
abbrev MasteryState (Program : Type) := Program → Prop

variable (computation : Computation Display Program Key Token) (weights : Weights)

/-- A key is automatic when a mastered outline contains it as a direct binding. -/
def easy (mastered : MasteryState Program) (key : Key) : Prop :=
  ∃ program, mastered program ∧ ∃ moment ∈ computation.outline program, moment.direct = some key

open Classical in
/-- A cold key requires one deliberate binding. -/
noncomputable def cold (mastered : MasteryState Program) (key : Key) : Nat :=
  if easy computation mastered key then 0 else 1

noncomputable def momentWork (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
  weights.tick * moment.ticks + weights.bind * (moment.direct.map (cold computation mastered)).getD 0

open Classical in
noncomputable def momentLive (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
  weights.slot * moment.shared + weights.focus *
    (moment.attention.map fun frame => (frame.eraseDups.map (cold computation mastered)).sum).sum

/-- Sum interval work and take the largest simultaneous load, deduplicating within each frame. -/
noncomputable def measure (mastered : MasteryState Program) (trace : Trace Key) : Effort :=
  ⟨(trace.map (momentWork computation weights mastered)).sum,
    trace.foldr (fun moment peak => max (momentLive computation weights mastered moment) peak) 0⟩

/-- A fluent program is a nonempty whole spelling within a mastered program. -/
def fluent (mastered : MasteryState Program) (program : Program) : Prop :=
  computation.spelling program ≠ [] ∧ ∃ carrier, mastered carrier ∧
    ∃ prefixTokens suffixTokens,
      computation.spelling carrier = prefixTokens ++ computation.spelling program ++ suffixTokens

/-- Growing mastery preserves fluent programs. -/
theorem fluent_mono {earlier later : MasteryState Program} {program : Program}
    (grows : ∀ candidate, earlier candidate → later candidate) (known : fluent computation earlier program) :
    fluent computation later program := by
  obtain ⟨nonempty, carrier, mastered, fragment⟩ := known
  exact ⟨nonempty, carrier, grows carrier mastered, fragment⟩

/-- A nonempty fragment of a fluent program is fluent. -/
theorem fluent_trans {mastered : MasteryState Program} {inner outer : Program}
    {prefixTokens suffixTokens : List Token} (nonempty : computation.spelling inner ≠ [])
    (fragment : computation.spelling outer = prefixTokens ++ computation.spelling inner ++ suffixTokens)
    (known : fluent computation mastered outer) :
    fluent computation mastered inner := by
  obtain ⟨_, carrier, learned, outerPrefix, outerSuffix, spelling⟩ := known
  refine ⟨nonempty, carrier, learned, outerPrefix ++ prefixTokens, suffixTokens ++ outerSuffix, ?_⟩
  simp [spelling, fragment, List.append_assoc]

/-- Growing mastery preserves automatic bindings. -/
theorem easy_mono {earlier later : MasteryState Program} {key : Key}
    (grows : ∀ program, earlier program → later program) (known : easy computation earlier key) :
    easy computation later key := by
  obtain ⟨program, mastered, evidence⟩ := known
  exact ⟨program, grows program mastered, evidence⟩

private theorem sum_map_mono {Item : Type} (items : List Item) {lower upper : Item → Nat}
    (below : ∀ item, lower item ≤ upper item) :
    (items.map lower).sum ≤ (items.map upper).sum := by
  induction items with
  | nil => simp
  | cons item rest ih => simpa using Nat.add_le_add (below item) ih

/-- Growing mastery cannot increase work or live load on a fixed trace. -/
theorem measure_antitone {earlier later : MasteryState Program}
    (grows : ∀ program, earlier program → later program) (trace : Trace Key) :
    (measure computation weights later trace).work ≤ (measure computation weights earlier trace).work ∧
    (measure computation weights later trace).live ≤ (measure computation weights earlier trace).live := by
  classical
  have coldBelow key : cold computation later key ≤ cold computation earlier key := by
    by_cases known : easy computation earlier key
    · simp [cold, known, easy_mono computation grows known]
    · simp [cold, known]; split <;> omega
  have workBelow (moment : Moment Key) :
      momentWork computation weights later moment ≤ momentWork computation weights earlier moment := by
    unfold momentWork
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases direct : moment.direct with
    | none => simp
    | some key => simpa using coldBelow key
  have liveBelow (moment : Moment Key) :
      momentLive computation weights later moment ≤ momentLive computation weights earlier moment := by
    unfold momentLive
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact sum_map_mono _ (fun frame => sum_map_mono frame.eraseDups coldBelow)
  refine ⟨sum_map_mono trace workBelow, ?_⟩
  induction trace with
  | nil => simp [measure]
  | cons moment rest ih =>
    have below := liveBelow moment
    simp only [measure, List.foldr_cons] at ih ⊢
    omega

/-- Lawful containment makes every direct key of a fluent fragment automatic. -/
theorem fluent_implies_easy (law : Lawful computation) {mastered : MasteryState Program}
    {program : Program} {moment : Moment Key} {key : Key}
    (known : fluent computation mastered program) (member : moment ∈ computation.outline program)
    (direct : moment.direct = some key) : easy computation mastered key := by
  obtain ⟨_, carrier, learned, prefixTokens, suffixTokens, spelling⟩ := known
  exact ⟨carrier, learned, law.containment program carrier prefixTokens suffixTokens spelling moment member key direct⟩

private theorem live_le_iff (mastered : MasteryState Program) (trace : Trace Key) (bound : Nat) :
    (measure computation weights mastered trace).live ≤ bound ↔
      ∀ moment ∈ trace, momentLive computation weights mastered moment ≤ bound := by
  induction trace with
  | nil => simp [measure]
  | cons moment rest ih =>
    simp only [measure, List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

/-- Every successful run fits within the written outline's live load. -/
theorem execution_live_le_outline_live (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {input : Display} {output : Display × Bool} {trace : Trace Key}
    (executed : computation.run program input output trace) :
    (measure computation weights mastered trace).live ≤
      (measure computation weights mastered (computation.outline program)).live := by
  apply (live_le_iff computation weights mastered trace _).mpr
  intro moment member
  exact (live_le_iff computation weights mastered _ _).mp (Nat.le_refl _) moment
    (law.accounted program input output trace executed moment member)

private theorem member_le_sum_map {Item : Type} {items : List Item} {item : Item}
    (member : item ∈ items) (value : Item → Nat) : value item ≤ (items.map value).sum := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · simp
    · have below := ih member
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Any direct key in a lawful outline forces at least one physical tick's work. -/
theorem direct_work_lower_bound (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {moment : Moment Key} {key : Key}
    (member : moment ∈ computation.outline program) (direct : moment.direct = some key) :
    weights.tick ≤ (measure computation weights mastered (computation.outline program)).work := by
  have ticks := law.positive_ticks program moment member (by simp [direct])
  calc
    weights.tick = weights.tick * 1 := by simp
    _ ≤ weights.tick * moment.ticks := Nat.mul_le_mul_left _ ticks
    _ ≤ momentWork computation weights mastered moment := Nat.le_add_right _ _
    _ ≤ _ := member_le_sum_map member _

/-- A direct binding incurs positive work even when it is automatic. -/
theorem direct_work_pos (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {moment : Moment Key} {key : Key}
    (member : moment ∈ computation.outline program) (direct : moment.direct = some key) :
    0 < (measure computation weights mastered (computation.outline program)).work := by
  exact Nat.lt_of_lt_of_le weights.positive.1
    (direct_work_lower_bound computation weights law mastered member direct)

/-- A finite strict prerequisite order over nonempty programs. -/
structure MasteryDAG (computation : Computation Display Program Key Token) where
  vertices : List Program
  nodup : vertices.Nodup
  nonempty : ∀ program ∈ vertices, computation.spelling program ≠ []
  before : Program → Program → Prop
  ends : ∀ first second, before first second → first ∈ vertices ∧ second ∈ vertices
  irrefl : ∀ program, ¬ before program program
  trans : ∀ first middle second, before first middle → before middle second → before first second

variable {computation} (dag : MasteryDAG computation)

/-- A mastery ideal contains only vertices and includes all their prerequisites. -/
def Ideal (mastered : MasteryState Program) : Prop :=
  (∀ program, mastered program → program ∈ dag.vertices) ∧
    ∀ first second, dag.before first second → mastered second → mastered first

/-- Every program in an ideal is fluent in that state. -/
theorem ideal_mastered_fluent {mastered : MasteryState Program} {program : Program}
    (ideal : Ideal dag mastered) (known : mastered program) :
    fluent computation mastered program := by
  exact ⟨dag.nonempty program (ideal.1 program known), program, known, [], [], by simp⟩

/-- An unmastered vertex is offered once all its predecessors are mastered. -/
def Front (mastered : MasteryState Program) (program : Program) : Prop :=
  program ∈ dag.vertices ∧ ¬ mastered program ∧ ∀ prior, dag.before prior program → mastered prior

/-- Add a single program to mastery. -/
def gain (mastered : MasteryState Program) (program : Program) : MasteryState Program :=
  fun candidate => mastered candidate ∨ candidate = program

/-- A cover is a strict prerequisite pair without an intervening vertex. -/
def Cover (first second : Program) : Prop :=
  dag.before first second ∧ ¬ ∃ middle, dag.before first middle ∧ dag.before middle second

variable (computation)

/-- Learning a program pays for its entire written outline. -/
noncomputable def study (mastered : MasteryState Program) (program : Program) : Effort :=
  measure computation weights mastered (computation.outline program)

/-- The study load fits the given cap. -/
def Fits (mastered : MasteryState Program) (program : Program) (cap : Nat) : Prop :=
  (study computation weights mastered program).live ≤ cap

variable {computation}

/-- At an enabling cap the target fits with all its predecessors, exceeds the cap when the
cover prerequisite is omitted, and every predecessor fits with its own predecessors. -/
def EnablesPeak (prereq target : Program) : Prop :=
  let prior := fun item => dag.before item target
  Cover dag prereq target ∧
  ∃ cap, Fits computation weights prior target cap ∧
    ¬ Fits computation weights (fun item => prior item ∧ item ≠ prereq) target cap ∧
    ∀ ancestor, dag.before ancestor target →
      Fits computation weights (fun item => dag.before item ancestor) ancestor cap

/-- Mastery obtainable by finitely many additions from the empty state. -/
inductive Attain (step : MasteryState Program → Program → Prop) : MasteryState Program → Prop where
  | start : Attain step (fun _ => False)
  | step {mastered program} : Attain step mastered → step mastered program →
      Attain step (gain mastered program)

private theorem gain_ideal {mastered : MasteryState Program} {program : Program}
    (ideal : Ideal dag mastered) (front : Front dag mastered program) :
    Ideal dag (gain mastered program) := by
  constructor
  · rintro item (known | rfl)
    · exact ideal.1 item known
    · exact front.1
  · rintro first second before (known | rfl)
    · exact Or.inl (ideal.2 first second before known)
    · exact Or.inl (front.2.2 first before)

private theorem maximal_member (items : List Program) (nonempty : items ≠ []) :
    ∃ last ∈ items, ∀ other ∈ items, ¬ dag.before last other := by
  classical
  induction items with
  | nil => exact (nonempty rfl).elim
  | cons head tail ih =>
    by_cases empty : tail = []
    · subst tail
      exact ⟨head, by simp, by simpa using dag.irrefl head⟩
    · obtain ⟨last, member, maximal⟩ := ih empty
      by_cases beforeHead : dag.before last head
      · refine ⟨head, by simp, ?_⟩
        intro other belongs
        rcases List.mem_cons.mp belongs with rfl | inTail
        · exact dag.irrefl _
        · exact fun before => maximal other inTail (dag.trans _ _ _ beforeHead before)
      · refine ⟨last, List.mem_cons_of_mem _ member, ?_⟩
        intro other belongs
        rcases List.mem_cons.mp belongs with rfl | inTail
        · exact beforeHead
        · exact maximal other inTail

private theorem filter_shorter {items : List Program} {item : Program} {keep : Program → Bool}
    (member : item ∈ items) (drops : keep item = false) :
    (items.filter keep).length < items.length := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · simpa [drops] using Nat.lt_succ_of_le (List.length_filter_le keep tail)
    · have shorter := ih inTail
      simp only [List.filter_cons, List.length_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

/-- The attainable mastery states are exactly the ideals of the finite prerequisite order. -/
theorem attain_front_iff_ideal {mastered : MasteryState Program} :
    Attain (Front dag) mastered ↔ Ideal dag mastered := by
  constructor
  · intro attained
    induction attained with
    | start => exact ⟨fun _ impossible => impossible.elim, fun _ _ _ impossible => impossible.elim⟩
    | step _ front ih => exact gain_ideal dag ih front
  · classical
    have enumerate (size : Nat) (items : List Program) (length : items.length = size)
        (state : MasteryState Program) (ideal : Ideal dag state)
        (lists : ∀ item, item ∈ items ↔ state item) : Attain (Front dag) state := by
      induction size using Nat.strongRecOn generalizing items state with
      | ind size ih =>
        by_cases empty : items = []
        · have stateEmpty : state = fun _ => False := by
            funext item
            exact propext (by simpa [empty] using (lists item).symm)
          rw [stateEmpty]
          exact .start
        · obtain ⟨last, member, maximal⟩ := maximal_member dag items empty
          let earlier : MasteryState Program := fun item => state item ∧ item ≠ last
          let remaining := items.filter fun item => decide (item ≠ last)
          have earlierIdeal : Ideal dag earlier :=
            ⟨fun item known => ideal.1 item known.1, fun first second before known =>
              ⟨ideal.2 first second before known.1, fun same =>
                maximal second ((lists second).mpr known.1) (same ▸ before)⟩⟩
          have earlierFront : Front dag earlier last :=
            ⟨ideal.1 last ((lists last).mp member), fun known => known.2 rfl,
              fun prior before => ⟨ideal.2 prior last before ((lists last).mp member),
                fun same => dag.irrefl last (same ▸ before)⟩⟩
          have shorter : remaining.length < size := by
            rw [← length]
            exact filter_shorter member (by simp)
          have reached := ih remaining.length shorter remaining rfl earlier earlierIdeal
            (fun item => by simp [remaining, earlier, lists])
          have restored : gain earlier last = state := by
            funext item
            apply propext
            change (state item ∧ item ≠ last ∨ item = last) ↔ state item
            have learned := (lists last).mp member
            by_cases same : item = last <;> simp_all
          exact restored ▸ Attain.step reached earlierFront
    intro ideal
    let items := dag.vertices.filter fun item => decide (mastered item)
    exact enumerate items.length items rfl mastered ideal
      (fun item => by simp [items, and_iff_right_of_imp (ideal.1 item)])

/-- A frontier lesson that fits with its prerequisites also fits with the current mastery. -/
theorem front_fits_of_prior_fits {mastered : MasteryState Program} {program : Program} {cap : Nat}
    (front : Front dag mastered program)
    (fits : Fits computation weights (fun item => dag.before item program) program cap) :
    Fits computation weights mastered program cap :=
  Nat.le_trans (measure_antitone computation weights front.2.2 _).2 fits

/-- An ideal is reachable under a cap if each lesson fits with its predecessors. -/
theorem attain_fits_of_cone_fits {goal : MasteryState Program} {cap : Nat}
    (ideal : Ideal dag goal)
    (coneFits : ∀ item, goal item →
      Fits computation weights (fun ancestor => dag.before ancestor item) item cap) :
    Attain (fun mastered program => Front dag mastered program ∧
      Fits computation weights mastered program cap) goal := by
  have attained := (attain_front_iff_ideal dag).mpr ideal
  clear ideal
  induction attained with
  | start => exact .start
  | step _ front ih =>
    exact .step (ih (fun item known => coneFits item (.inl known)))
      ⟨front, front_fits_of_prior_fits weights dag front (coneFits _ (.inr rfl))⟩

/-- The same enabling cap reaches both prerequisite states and the state that adds the target. -/
theorem enablesPeak_reachable {prereq target : Program} (enabled : EnablesPeak weights dag prereq target) :
    let prior := fun item => dag.before item target
    let without := fun item => prior item ∧ item ≠ prereq
    ∃ cap, Fits computation weights prior target cap ∧
      ¬ Fits computation weights without target cap ∧
      (∀ ancestor, prior ancestor →
        Fits computation weights (fun item => dag.before item ancestor) ancestor cap) ∧
      let step := fun mastered program => Front dag mastered program ∧ Fits computation weights mastered program cap
      Attain step without ∧ Attain step prior ∧ Attain step (gain prior target) := by
  obtain ⟨cover, cap, targetFits, withoutFails, coneFits⟩ := enabled
  have priorIdeal : Ideal dag (fun item => dag.before item target) :=
    ⟨fun item before => (dag.ends item target before).1,
      fun first second before prior => dag.trans first second target before prior⟩
  have withoutIdeal : Ideal dag (fun item => dag.before item target ∧ item ≠ prereq) := by
    refine ⟨fun item known => priorIdeal.1 item known.1, ?_⟩
    rintro first second before ⟨prior, _⟩
    refine ⟨priorIdeal.2 first second before prior, ?_⟩
    rintro rfl
    exact cover.2 ⟨second, before, prior⟩
  have priorReached := attain_fits_of_cone_fits weights dag priorIdeal coneFits
  have targetFront : Front dag (fun item => dag.before item target) target :=
    ⟨(dag.ends prereq target cover.1).2, dag.irrefl target, fun _ before => before⟩
  exact ⟨cap, targetFits, withoutFails, coneFits,
    attain_fits_of_cone_fits weights dag withoutIdeal (fun item known => coneFits item known.1),
    priorReached, .step priorReached ⟨targetFront, targetFits⟩⟩

/-- A frontier study transition gains the lesson and charges its outline effort. -/
def studyStep (mastered : MasteryState Program) (program : Program)
    (nextState : MasteryState Program) (effort : Effort) : Prop :=
  Ideal dag mastered ∧ Front dag mastered program ∧
    nextState = gain mastered program ∧ effort = study computation weights mastered program

/-- A sequence of open calls, each with its own priority order. -/
abbrev Method (Program : Type) := List (List Program)

def full : MasteryState Program := fun p => p ∈ dag.vertices

/-- Graduation requires the entire taught repertoire. -/
def Licensed (s : MasteryState Program) (m : Method Program) : Prop :=
  s = full dag ∧ m ≠ [] ∧ ∀ queue ∈ m, queue ≠ [] ∧ ∀ p ∈ queue, s p

variable (computation)

open Classical in
noncomputable def fire (p : Program) (x : Display) : Option ((Display × Bool) × Trace Key) :=
  if h : ∃ z : (Display × Bool) × Trace Key, computation.run p x z.1 z.2
  then some h.choose else none

theorem fire_iff (law : Lawful computation) (p : Program) (x : Display)
    (y : Display × Bool) (t : Trace Key) :
    fire computation p x = some (y,t) ↔ computation.run p x y t := by
  unfold fire
  split
  · rename_i h
    constructor
    · intro e
      have a := h.choose_spec
      rwa [Option.some.inj e] at a
    · intro r
      obtain ⟨a,b⟩ := law.unique _ _ _ _ _ _ h.choose_spec r
      exact congrArg some (Prod.ext a b)
  · rename_i h
    exact iff_of_false (by simp) (fun r => h ⟨(y,t),r⟩)

/-- A decline passes on the actual display and retains every interval. -/
noncomputable def attempt : List Program → Display → Option (Display × Trace Key)
  | [], _ => none
  | p :: ps, x => do
    let ((y,commit),t) ← fire computation p x
    if commit then return (y,t)
    else
      let (z,u) ← attempt ps y
      return (z,t ++ u)

noncomputable def play : Method Program → Display → Option (Display × Trace Key)
  | [], x => some (x,[])
  | queue :: rest, x => do
    let (y,t) ← attempt computation queue x
    let (z,u) ← play rest y
    return (z,t ++ u)

def Solves {Input Output : Type} (task : Task Input Output) (port : Port task Display Display)
    (method : Method Program) : Prop :=
  ∀ input, ∃ output trace, play computation method (port.display input) = some (output,trace) ∧
    task.accepts input (port.readout output)

variable {computation}

noncomputable def assessCost (m : Method Program) (trace : Trace Key) : SkillCost :=
  ⟨0, 0, weights.tick * (trace.map Moment.ticks).sum +
    weights.rival * (dag.vertices.length - 1) * m.length,
    (measure computation weights (full dag) trace).live⟩

theorem live_eq_slots (m : Method Program) (trace : Trace Key)
    (hot : ∀ e ∈ trace, ∀ frame ∈ e.attention, ∀ k ∈ frame, easy computation (full dag) k) :
    (assessCost weights dag m trace).live =
      trace.foldr (fun e peak => max (weights.slot * e.shared) peak) 0 := by
  classical
  have vanish {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
      (l.map f).sum = 0 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
  simp only [assessCost, measure]
  induction trace with
  | nil => rfl
  | cons e t ih =>
    have same : momentLive computation weights (full dag) e = weights.slot * e.shared := by
      unfold momentLive
      rw [vanish e.attention _ ?_, Nat.mul_zero, Nat.add_zero]
      intro frame hf
      apply vanish
      intro k hk
      simp [cold, hot e List.mem_cons_self frame hf k (List.mem_eraseDups.mp hk)]
    simp only [List.foldr_cons, same, ih (fun a ha => hot a (List.mem_cons_of_mem _ ha))]

section Ports

variable {Tag Entrant : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (ports : ∀ tag, Port (tasks tag) Display Display)

noncomputable def toInterpreter :
    Interpreter SkillCost ports (MasteryState Program) (fun _ => Method Program) where
  use mastered _ method := Licensed dag mastered method
  run _ _ method display := (play computation method display).map fun (output, trace) =>
    (output, assessCost weights dag method trace)

open Classical in
/-- Compile the prerequisite order and interpreter at shared ports, with empty mastery by default. -/
noncomputable def toPortCandidate (init : Entrant → MasteryState Program := fun _ _ => False) :
    PortCandidate SkillCost ports Entrant Program (MasteryState Program) (fun _ => Method Program) where
  interp := toInterpreter weights dag ports
  init := init
  front := Front dag
  learn mastered program :=
    if Ideal dag mastered ∧ Front dag mastered program then
      some (gain mastered program, SkillCost.studyCharge (study computation weights mastered program))
    else none
  learn_front := by
    intro mastered program nextState charge learned
    split at learned
    · rename_i available
      exact available.2
    · cases learned

/-- A compiled lesson transition is exactly an available study step with its study charge. -/
theorem exact_toPortCandidate_learn (init : Entrant → MasteryState Program)
    {mastered nextState : MasteryState Program} {program : Program} {charge : SkillCost} :
    (compile (toPortCandidate weights dag ports init)).learn mastered program =
      some (nextState, charge) ↔
      ∃ effort, studyStep weights dag mastered program nextState effort ∧
        charge = SkillCost.studyCharge effort := by
  classical
  change (if Ideal dag mastered ∧ Front dag mastered program then _ else none) = _ ↔ _
  split
  · rename_i available
    constructor
    · intro learned
      obtain ⟨sameState, sameCharge⟩ := Prod.mk.inj (Option.some.inj learned)
      exact ⟨_, ⟨available.1, available.2, sameState.symm, rfl⟩, sameCharge.symm⟩
    · rintro ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩
      rfl
  · rename_i unavailable
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, ⟨ideal, frontier, _, _⟩, _⟩
    exact unavailable ⟨ideal, frontier⟩

theorem exact_toPortCandidate_call (init : Entrant → MasteryState Program)
    {mastered : MasteryState Program} {tag : Tag} {method : Method Program}
    {input : Input tag} {charge : SkillCost} :
    (compile (toPortCandidate weights dag ports init)).call mastered tag method input =
      some charge ↔
      Licensed dag mastered method ∧ ∃ output trace,
        play computation method ((ports tag).display input) = some (output,trace) ∧
        (tasks tag).accepts input ((ports tag).readout output) ∧
        charge = assessCost weights dag method trace := by
  change call (toInterpreter weights dag ports) mastered tag method input = some charge ↔ _
  rw [exact_call]
  cases h : play computation method ((ports tag).display input) with
  | none => simp [toInterpreter,h]
  | some z =>
    obtain ⟨out,tr⟩ := z
    simp [toInterpreter,h, and_assoc]
    grind

/-- For an ideal entrant, readiness is precisely peak fit at each reachable prescribed frontier. -/
theorem ready_iff_front_fits {Continuation : Type} (init : Entrant → MasteryState Program)
    (entry : Entrant) (initialIdeal : Ideal dag (init entry)) (cap : Nat)
    (demand : Comparison.Demand Tag Continuation)
    (plan : Comparison.Prescription Program (fun _ => Method Program) demand) :
    let ops := compile (toPortCandidate weights dag ports init)
    Comparison.Ready SkillCost.orderedCost SkillCost.peakBound ops entry cap demand plan ↔
      ∀ program mastered, Comparison.Uses program demand plan →
        Comparison.Reach SkillCost.orderedCost SkillCost.peakBound ops entry cap mastered →
        Front dag mastered program → Fits computation weights mastered program cap := by
  dsimp only
  have reachedIdeal {mastered : MasteryState Program}
      (reached : Comparison.Reach SkillCost.orderedCost SkillCost.peakBound
        (compile (toPortCandidate weights dag ports init)) entry cap mastered) :
      Ideal dag mastered := by
    unfold Comparison.Reach at reached
    cases reached with
    | start => exact initialIdeal
    | step _ transition =>
      obtain ⟨program, charge, _, _, learned⟩ := transition
      obtain ⟨effort, ⟨ideal, frontier, rfl, _⟩, _⟩ :=
        (exact_toPortCandidate_learn weights dag ports init).mp learned
      exact gain_ideal dag ideal frontier
  constructor
  · intro ready program mastered used reached frontier
    obtain ⟨nextState, charge, learned, fits⟩ := ready program mastered used reached frontier
    obtain ⟨effort, ⟨_, _, _, rfl⟩, rfl⟩ :=
      (exact_toPortCandidate_learn weights dag ports init).mp learned
    exact fits
  · intro fits program mastered used reached frontier
    exact ⟨_, _, (exact_toPortCandidate_learn weights dag ports init).mpr
      ⟨_, ⟨reachedIdeal reached, frontier, rfl, rfl⟩, rfl⟩, fits program mastered used reached frontier⟩

theorem totalAt_iff_solves {mastered : MasteryState Program} {tag : Tag} {method : Method Program} :
    TotalAt (toInterpreter weights dag ports) mastered tag method ↔
      Licensed dag mastered method ∧ Solves computation (tasks tag) (ports tag) method := by
  constructor
  · rintro ⟨lic, runs⟩
    refine ⟨lic, fun input => ?_⟩
    obtain ⟨output, charge, run, ok⟩ := runs input
    obtain ⟨⟨y,t⟩, execution, same⟩ := Option.map_eq_some_iff.mp run
    exact ⟨y,t,execution, (Prod.mk.inj same).1.symm ▸ ok⟩
  · rintro ⟨lic, solves⟩
    refine ⟨lic, fun input => ?_⟩
    obtain ⟨output,t,run,ok⟩ := solves input
    exact ⟨output,_, Option.map_eq_some_iff.mpr ⟨(output,t),run,rfl⟩,ok⟩

end Ports

section Competition

variable {a b : MasteryDAG computation} {x y z : Display}
    {m n : Method Program} {t u : Trace Key}

theorem prompted {s s' : MasteryState Program} (grows : ∀ p, s p → s' p) (p : Program) :
    SkillCost.orderedCost.le (SkillCost.studyCharge (study computation weights s' p))
      (SkillCost.studyCharge (study computation weights s p)) := by
  have h := measure_antitone computation weights grows (computation.outline p)
  exact ⟨h.1,h.2,Nat.le_refl _,Nat.le_refl _⟩

theorem paid_decline (law : Lawful computation) {p : Program} {ps : List Program}
    (declined : fire computation p x = some ((y,false),t))
    (continued : attempt computation ps y = some (z,u)) :
    attempt computation (p :: ps) x = some (z,t ++ u) ∧
      (u.map Moment.ticks).sum < ((t ++ u).map Moment.ticks).sum := by
  obtain ⟨e,h,pos⟩ := law.paid _ _ _ _ ((fire_iff computation law _ _ _ _).mp declined)
  have le := member_le_sum_map h Moment.ticks
  exact ⟨by simp [attempt,declined,continued], by simp [List.sum_append]; omega⟩

private theorem occupied (lic : Licensed dag (full dag) m) : 0 < dag.vertices.length := by
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ lic.2.1
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (lic.2.2 q hq).1
  exact List.length_pos_of_mem ((lic.2.2 q hq).2 p hp)

theorem no_competition_iff (lic : Licensed dag (full dag) m) (trace : Trace Key) :
    (assessCost weights dag m trace).time = weights.tick * (trace.map Moment.ticks).sum ↔
      dag.vertices.length = 1 := by
  have h := occupied dag lic
  have v := List.length_pos_iff.mpr lic.2.1
  have r := weights.positive.2.2.2.2
  simp only [assessCost, Nat.add_eq_left, Nat.mul_eq_zero]
  omega

theorem replay (grows : a.vertices ⊆ b.vertices) (lic : Licensed a (full a) m)
    {p : Program} (fresh : p ∈ b.vertices) (absent : p ∉ a.vertices) (trace : Trace Key) :
    Licensed b (full b) m ∧
    (assessCost weights a m trace).time < (assessCost weights b m trace).time ∧
    ¬ SkillCost.orderedCost.le (assessCost weights b m trace) (assessCost weights a m trace) := by
  have h := occupied a lic
  have v := List.length_pos_iff.mpr lic.2.1
  have sub : p :: a.vertices ⊆ b.vertices := List.cons_subset.mpr ⟨fresh,grows⟩
  have lt := (List.nodup_cons.mpr ⟨absent,a.nodup⟩).length_le_of_subset sub
  rw [List.length_cons] at lt
  have slower : (assessCost weights a m trace).time < (assessCost weights b m trace).time :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (by omega) weights.positive.2.2.2.2) v) _
  exact ⟨⟨rfl, lic.2.1, fun q hq => ⟨(lic.2.2 q hq).1, fun p hp =>
    grows ((lic.2.2 q hq).2 p hp)⟩⟩, slower, fun le => Nat.not_le.mpr slower le.2.2.1⟩

/-- Break-even including changes in the number of open calls. -/
theorem beneficial {extra : Nat}
    (count : (b.vertices.length - 1) * n.length = (a.vertices.length - 1) * m.length + extra) :
    (assessCost weights b n u).time < (assessCost weights a m t).time ↔
      weights.tick * (u.map Moment.ticks).sum + weights.rival * extra <
      weights.tick * (t.map Moment.ticks).sum := by
  simp only [assessCost, Nat.mul_assoc, count, Nat.mul_add]
  omega

/-- Apply to every alternative satisfying the indicated savings and visit bounds. -/
theorem bounded_repertoire (old : Licensed a (full a) m)
    {k S : Nat} (gap : a.vertices.length + k ≤ b.vertices.length)
    (visits : m.length ≤ n.length)
    (saves : weights.tick * (t.map Moment.ticks).sum ≤ weights.tick * (u.map Moment.ticks).sum + S) :
    (assessCost weights a m t).time + weights.rival * k * m.length ≤
      (assessCost weights b n u).time + S ∧
    (S < weights.rival * k * m.length →
      (assessCost weights a m t).time < (assessCost weights b n u).time ∧
      ¬ SkillCost.orderedCost.le (assessCost weights b n u) (assessCost weights a m t)) := by
  have pos := occupied a old
  have h : a.vertices.length - 1 + k ≤ b.vertices.length - 1 := by omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left weights.rival h) visits
  rw [Nat.mul_add, Nat.add_mul] at bound
  simp only [assessCost]
  refine ⟨by omega, fun strict => ⟨by omega, ?_⟩⟩
  intro le
  have bad := le.2.2.1
  dsimp only at bad
  omega

private def Outlined (trace : Trace Key) : Prop :=
  ∀ e ∈ trace, ∃ p ∈ dag.vertices, e ∈ computation.outline p

private theorem attempt_outlined (law : Lawful computation) {q : List Program}
    (known : ∀ p ∈ q, full dag p)
    (run : attempt computation q x = some (y,t)) : Outlined dag t := by
  induction q generalizing x t with
  | nil => simp [attempt] at run
  | cons p ps ih =>
    rw [attempt] at run
    obtain ⟨⟨⟨v,b⟩,tr⟩,fireEq,next⟩ := Option.bind_eq_some_iff.mp run
    have first : Outlined dag tr := fun e he =>
      ⟨p,known _ List.mem_cons_self,law.accounted _ _ _ _
        ((fire_iff _ law _ _ _ _).mp fireEq) e he⟩
    cases b
    · obtain ⟨⟨z,u⟩,rest,same⟩ := Option.bind_eq_some_iff.mp next
      cases same
      have last := ih (fun q hq => known q (List.mem_cons_of_mem p hq)) rest
      exact fun e he => (List.mem_append.mp he).elim (first e) (last e)
    · cases next
      exact first

private theorem play_outlined (law : Lawful computation)
    (known : ∀ q ∈ m, ∀ p ∈ q, full dag p)
    (run : play computation m x = some (y,t)) : Outlined dag t := by
  induction m generalizing x t with
  | nil => cases run; simp [Outlined]
  | cons q qs ih =>
    rw [play] at run
    obtain ⟨⟨v,tr⟩,head,next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨z,u⟩,rest,same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    have first := attempt_outlined dag law (known q List.mem_cons_self) head
    have last := ih (fun q' hq => known q' (List.mem_cons_of_mem q hq)) rest
    exact fun e he => (List.mem_append.mp he).elim (first e) (last e)

/-- Every direct binding in a licensed trace is automatic, even during failed guards. -/
theorem assessment_time (law : Lawful computation) (lic : Licensed dag (full dag) m)
    (run : play computation m x = some (y,t)) :
    (assessCost weights dag m t).time = (measure computation weights (full dag) t).work +
      weights.rival * (dag.vertices.length - 1) * m.length := by
  have cover := play_outlined dag law (fun q hq => (lic.2.2 q hq).2) run
  clear run
  simp only [assessCost, measure, Nat.add_left_inj]
  induction t with
  | nil => simp
  | cons e tr ih =>
    have same : momentWork computation weights (full dag) e = weights.tick * e.ticks := by
      unfold momentWork
      cases h : e.direct with
      | none => simp
      | some k =>
        obtain ⟨p,hp,he⟩ := cover e List.mem_cons_self
        have known : easy computation (full dag) k := ⟨p,hp,e,he,h⟩
        simp [cold,known]
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, same,
      ih (fun a h => cover a (List.mem_cons_of_mem _ h))]

end Competition
end SkillModel
```

### InkMachine.lean

```lean
import SkillModel

/-! Local inference and scoped sweeps on an oriented integer grid. -/

namespace Ink

open SkillModel

/-- A site on the oriented integer grid. -/
abbrev Site := Int × Int

/-- Bounds on the glyph alphabet, local window, table arity, and row count. -/
structure Limits where
  glyphs : Nat
  radius : Nat
  arity : Nat
  rows : Nat

variable {limits : Limits}

/-- A glyph within the fixed alphabet. -/
abbrev Glyph (limits : Limits) := Fin limits.glyphs

/-- A site relative to the cursor within the square local window. -/
abbrev Offset (limits : Limits) :=
  {offset : Site // offset.1.natAbs ≤ limits.radius ∧ offset.2.natAbs ≤ limits.radius}

/-- The visible ink and the current cursor position. -/
structure Board (limits : Limits) where
  ink : Site → Option (Glyph limits)
  pos : Site

/-- Translate a site by a relative offset. -/
def shift (site offset : Site) : Site := (site.1 + offset.1, site.2 + offset.2)

/-- Read the ink at an offset from the cursor. -/
def sample (board : Board limits) (offset : Offset limits) : Option (Glyph limits) :=
  board.ink (shift board.pos offset.val)

/-- A bounded, canonical local relation with a designated target column. -/
structure Table (limits : Limits) where
  target : Offset limits
  inputs : List (Offset limits)
  ordered : inputs.Pairwise (fun first second =>
    first.val.1 < second.val.1 ∨ (first.val.1 = second.val.1 ∧ first.val.2 < second.val.2))
  distinct : (target :: inputs).Nodup
  small : inputs.length + 1 ≤ limits.arity
  rows : List (Glyph limits × List (Glyph limits))
  bounded : rows.length ≤ limits.rows
  proper : rows.Pairwise (fun first second => (first.1 :: first.2) < (second.1 :: second.2)) ∧
    ∀ row ∈ rows, row.2.length = inputs.length

/-- Each sampled operand must match its column or be blank. -/
def agrees (samples : List (Option (Glyph limits))) (columns : List (Glyph limits)) : Bool :=
  (samples.zip columns).all fun (observed, glyph) => observed.isNone || observed == some glyph

/-- A nonempty list proposes a result only when all its entries agree. -/
def unanimous {Value : Type} [DecidableEq Value] : List Value → Option Value
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

/-- Fill a fresh target when the supported rows unanimously determine its glyph. -/
def fill (table : Table limits) (board : Board limits) : Option (Board limits) := do
  guard (sample board table.target).isNone
  let samples := table.inputs.map (sample board)
  let support := table.rows.filter fun row => agrees samples row.2
  let glyph ← unanimous (support.map Prod.fst)
  let target := shift board.pos table.target.val
  return { board with ink := fun site => if site = target then some glyph else board.ink site }

/-- One compass step of Manhattan length one. -/
abbrev UnitStep := {step : Site // step.1.natAbs + step.2.natAbs = 1}

/-- A block of movement, local inference, and guarded body calls. -/
inductive Code (limits : Limits) where
  | stop
  | move (step : UnitStep) (rest : Code limits)
  | inferAt (table : Table limits) (rest : Code limits)
  | sweep (guardOffset : Offset limits) (body rest : Code limits)

/-- An accounting interval keyed by a local instruction. -/
abbrev Event (limits : Limits) := Moment (Code limits)

/-- Movement takes one tick with no binding or held slot. -/
def walk : Event limits := ⟨1, none, 0, []⟩

/-- Inference samples the ports, scans every row, and deposits the resulting glyph. -/
def lookup (table : Table limits) : Event limits :=
  let ports := table.inputs.length + 1
  let key := Code.inferAt table .stop
  ⟨ports + ports * table.rows.length + 1, some key, ports, [[key]]⟩

/-- A guard samples and dispatches while holding the sampled status. -/
def test (guardOffset : Offset limits) (body : Code limits) : Event limits :=
  let key := Code.sweep guardOffset body .stop
  ⟨2, some key, 1, [[key]]⟩

/-- A body runs with its caller's return slot and guard binding still live. -/
def inside (guardOffset : Offset limits) (body : Code limits) (trace : Trace (Code limits)) :
    Trace (Code limits) :=
  suspend 1 [Code.sweep guardOffset body .stop] trace

/-- Returning takes one tick and retains the guard binding through the transfer. -/
def resumeAt (guardOffset : Offset limits) (body : Code limits) : Event limits :=
  ⟨1, none, 1, [[Code.sweep guardOffset body .stop]]⟩

/-- The written outline visits each body once and accounts for its suspended caller. -/
def outline : Code limits → Trace (Code limits)
  | .stop => []
  | .move _ rest => walk :: outline rest
  | .inferAt table rest => lookup table :: outline rest
  | .sweep offset body rest =>
    test offset body :: (inside offset body (outline body) ++ resumeAt offset body :: outline rest)

/-- Instruction tokens with explicit delimiters for each sweep body. -/
inductive Token (limits : Limits) where
  | move (step : UnitStep)
  | rule (table : Table limits)
  | enter (guardOffset : Offset limits)
  | leave
  | probe (offset : Offset limits)

/-- Expand a block into its complete token spelling. -/
def tokens : Code limits → List (Token limits)
  | .stop => []
  | .move step rest => .move step :: tokens rest
  | .inferAt table rest => .rule table :: tokens rest
  | .sweep offset body rest => .enter offset :: (tokens body ++ .leave :: tokens rest)

/-- Evaluate with a recursion-depth budget, retesting sweeps at the returned cursor. -/
def eval : Nat → Code limits → Board limits → Option (Board limits × Trace (Code limits))
  | 0, _, _ => none
  | _ + 1, .stop, board => some (board, [])
  | fuel + 1, .move step rest, board => do
    let (output, trace) ← eval fuel rest { board with pos := shift board.pos step.val }
    return (output, walk :: trace)
  | fuel + 1, .inferAt table rest, board => do
    let updated ← fill table board
    let (output, trace) ← eval fuel rest updated
    return (output, lookup table :: trace)
  | fuel + 1, .sweep offset body rest, board => do
    if (sample board offset).isSome then
      let (returned, bodyTrace) ← eval fuel body board
      let (output, trace) ← eval fuel (.sweep offset body rest) returned
      return (output, test offset body :: (inside offset body bodyTrace ++ resumeAt offset body :: trace))
    else
      let (output, trace) ← eval fuel rest board
      return (output, test offset body :: trace)

/-- Increasing the recursion-depth budget preserves every successful result and trace. -/
theorem eval_stable {fuel extra : Nat} (enough : fuel ≤ extra)
    {code : Code limits} {input output : Board limits} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some (output, trace)) :
    eval extra code input = some (output, trace) := by
  induction fuel generalizing extra code input output trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases extra with
    | zero => omega
    | succ extra =>
      have stableChild := @ih extra (by omega)
      cases code <;> simp only [eval, bind, Option.bind, pure] at ran ⊢
      all_goals repeat' split at ran
      all_goals simp_all <;> grind

/-- Every interval of a successful evaluation occurs in the program's written outline. -/
theorem eval_included {fuel : Nat} {code : Code limits}
    {input output : Board limits} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some (output, trace)) :
    ∀ moment ∈ trace, moment ∈ outline code := by
  induction fuel generalizing code input output trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases code <;> simp only [eval, bind, Option.bind, pure] at ran
    all_goals repeat' split at ran
    all_goals simp_all [outline, inside, suspend] <;> grind [outline, inside, suspend]

private def depthStep : Token limits → Int
  | .enter _ => 1
  | .leave => -1
  | _ => 0

private def depthChange (spelling : List (Token limits)) : Int :=
  (spelling.map depthStep).sum

private theorem depth_append (first second : List (Token limits)) :
    depthChange (first ++ second) = depthChange first + depthChange second := by
  simp [depthChange, List.sum_append]

private theorem tokens_balanced (code : Code limits) :
    depthChange (tokens code) = 0 ∧
      ∀ prefixTokens suffixTokens, tokens code = prefixTokens ++ suffixTokens →
        0 ≤ depthChange prefixTokens := by
  induction code with
  | stop =>
    refine ⟨rfl, ?_⟩
    intro prefixTokens suffixTokens spelling
    simp [tokens] at spelling
    simp [spelling.1, depthChange]
  | move step rest ih =>
    refine ⟨by simpa [tokens, depthChange, depthStep] using ih.1, ?_⟩
    intro prefixTokens suffixTokens spelling
    cases prefixTokens with
    | nil => exact Int.le_refl 0
    | cons head prefixTokens =>
      simp only [tokens, List.cons_append, List.cons.injEq] at spelling
      obtain ⟨rfl, remaining⟩ := spelling
      simpa [depthChange, depthStep] using ih.2 _ _ remaining
  | inferAt table rest ih =>
    refine ⟨by simpa [tokens, depthChange, depthStep] using ih.1, ?_⟩
    intro prefixTokens suffixTokens spelling
    cases prefixTokens with
    | nil => exact Int.le_refl 0
    | cons head prefixTokens =>
      simp only [tokens, List.cons_append, List.cons.injEq] at spelling
      obtain ⟨rfl, remaining⟩ := spelling
      simpa [depthChange, depthStep] using ih.2 _ _ remaining
  | sweep offset body rest bodyBalanced restBalanced =>
    have closed : depthChange (Token.leave :: tokens rest) = -1 := by
      simpa [depthChange, depthStep] using congrArg (fun depth : Int => -1 + depth) restBalanced.1
    have entered (tail : List (Token limits)) :
        depthChange (.enter offset :: tail) = 1 + depthChange tail := rfl
    refine ⟨by rw [tokens, entered, depth_append, bodyBalanced.1, closed]; decide, ?_⟩
    intro prefixTokens suffixTokens spelling
    cases prefixTokens with
    | nil => exact Int.le_refl 0
    | cons head prefixTokens =>
      simp only [tokens, List.cons_append, List.cons.injEq] at spelling
      obtain ⟨rfl, remaining⟩ := spelling
      rw [entered]
      rcases List.append_eq_append_iff.mp remaining with ⟨extra, rfl, leftover⟩ | ⟨extra, bodySplit, _⟩
      · cases extra with
        | nil => simp [bodyBalanced.1]
        | cons token extra =>
          obtain ⟨rfl, tail⟩ := List.cons.inj leftover
          have nonnegative := restBalanced.2 _ _ tail
          rw [depth_append, bodyBalanced.1]
          change 0 ≤ 1 + (0 + (-1 + depthChange extra))
          omega
      · have nonnegative := bodyBalanced.2 _ _ bodySplit
        omega

-- The part of a balanced body after a prefix cannot offset the enclosing return.
private theorem fragment_before_leave {source : Code limits}
    {remaining tail suffixTokens : List (Token limits)} (depth : depthChange remaining ≤ 0)
    (spelling : remaining ++ .leave :: tail = tokens source ++ suffixTokens) :
    ∃ leftover, remaining = tokens source ++ leftover := by
  rcases List.append_eq_append_iff.mp spelling with ⟨extra, sourceEq, leftover⟩ | ⟨extra, same, _⟩
  · cases extra with
    | nil => exact ⟨[], by simpa using sourceEq.symm⟩
    | cons token extra =>
      obtain ⟨rfl, _⟩ := List.cons.inj leftover
      have nonnegative := (tokens_balanced source).2 (remaining ++ [.leave]) extra
        (by simpa [List.append_assoc] using sourceEq)
      rw [depth_append] at nonnegative
      change 0 ≤ depthChange remaining + (-1) at nonnegative
      omega
  · exact ⟨extra, same⟩

private theorem delimited_eq {first second : Code limits}
    {firstTail secondTail : List (Token limits)}
    (spelling : tokens first ++ .leave :: firstTail = tokens second ++ .leave :: secondTail) :
    tokens first = tokens second ∧ firstTail = secondTail := by
  obtain ⟨leftover, shorter⟩ := fragment_before_leave (by simp [(tokens_balanced first).1]) spelling
  obtain ⟨other, longer⟩ := fragment_before_leave (by simp [(tokens_balanced second).1]) spelling.symm
  have shorterLength := congrArg List.length shorter
  have longerLength := congrArg List.length longer
  simp only [List.length_append] at shorterLength longerLength
  have empty : leftover = [] := List.length_eq_zero_iff.mp (by omega)
  have bodies : tokens first = tokens second := by simpa [empty] using shorter
  rw [bodies] at spelling
  exact ⟨bodies, (List.cons.inj (List.append_cancel_left spelling)).2⟩

/-- The token spelling uniquely determines the code. -/
theorem tokens_injective {first second : Code limits}
    (spelling : tokens first = tokens second) : first = second := by
  induction first generalizing second with
  | stop => cases second <;> simp_all [tokens]
  | move step rest ih =>
    cases second <;> simp [tokens] at spelling ⊢
    exact ⟨spelling.1, ih spelling.2⟩
  | inferAt table rest ih =>
    cases second <;> simp [tokens] at spelling ⊢
    exact ⟨spelling.1, ih spelling.2⟩
  | sweep offset body rest bodyIH restIH =>
    cases second with
    | sweep otherOffset otherBody otherRest =>
      obtain ⟨sameHead, delimited⟩ := List.cons.inj spelling
      have sameOffset := Token.enter.inj sameHead
      subst otherOffset
      obtain ⟨bodies, rests⟩ := delimited_eq delimited
      rw [bodyIH bodies, restIH rests]
    | stop | move | inferAt => simp [tokens] at spelling

private def HasDirect (key code : Code limits) : Prop :=
  ∃ moment ∈ outline code, moment.direct = some key

private theorem direct_move {key rest : Code limits} {step : UnitStep} :
    HasDirect key (.move step rest) ↔ HasDirect key rest := by
  simp [HasDirect, outline, walk]

private theorem direct_infer {key rest : Code limits} {table : Table limits} :
    HasDirect key (.inferAt table rest) ↔ Code.inferAt table .stop = key ∨ HasDirect key rest := by
  simp [HasDirect, outline, lookup]

private theorem direct_sweep {key body rest : Code limits} {offset : Offset limits} :
    HasDirect key (.sweep offset body rest) ↔
      Code.sweep offset body .stop = key ∨ HasDirect key body ∨ HasDirect key rest := by
  constructor
  · rintro ⟨moment, member, direct⟩
    rcases List.mem_cons.mp member with rfl | afterTest
    · exact Or.inl (Option.some.inj direct)
    · rcases List.mem_append.mp afterTest with inBody | afterBody
      · obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp inBody
        exact Or.inr (Or.inl ⟨child, childMember, direct⟩)
      · rcases List.mem_cons.mp afterBody with rfl | inRest
        · simp [resumeAt] at direct
        · exact Or.inr (Or.inr ⟨moment, inRest, direct⟩)
  · rintro (rfl | ⟨child, member, direct⟩ | ⟨moment, member, direct⟩)
    · exact ⟨test offset body, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem member)), direct⟩
    · exact ⟨moment, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ member)), direct⟩

private theorem fragment_direct {source target key : Code limits}
    {prefixTokens suffixTokens : List (Token limits)}
    (spelling : tokens target = prefixTokens ++ tokens source ++ suffixTokens)
    (direct : HasDirect key source) : HasDirect key target := by
  induction target generalizing source prefixTokens suffixTokens with
  | stop =>
    cases source <;> simp_all [tokens, HasDirect, outline]
  | move step rest ih =>
    apply direct_move.mpr
    cases prefixTokens with
    | cons head prefixTokens =>
      exact ih (List.cons.inj spelling).2 direct
    | nil =>
      cases source with
      | stop => simp [HasDirect, outline] at direct
      | move sourceStep sourceRest =>
        exact ih (prefixTokens := []) (List.cons.inj spelling).2 (direct_move.mp direct)
      | inferAt | sweep => simp [tokens] at spelling
  | inferAt table rest ih =>
    apply direct_infer.mpr
    cases prefixTokens with
    | cons head prefixTokens =>
      exact Or.inr (ih (List.cons.inj spelling).2 direct)
    | nil =>
      cases source with
      | stop => simp [HasDirect, outline] at direct
      | inferAt sourceTable sourceRest =>
        obtain ⟨sameHead, sameRest⟩ := List.cons.inj spelling
        have sameTable : table = sourceTable := Token.rule.inj sameHead
        subst sourceTable
        rcases direct_infer.mp direct with localKey | inRest
        · exact Or.inl localKey
        · exact Or.inr (ih (prefixTokens := []) sameRest inRest)
      | move | sweep => simp [tokens] at spelling
  | sweep offset body rest bodyIH restIH =>
    apply direct_sweep.mpr
    cases prefixTokens with
    | nil =>
      cases source with
      | stop => simp [HasDirect, outline] at direct
      | sweep sourceOffset sourceBody sourceRest =>
        have delimited : Token.enter offset :: (tokens body ++ .leave :: tokens rest) =
            .enter sourceOffset :: (tokens sourceBody ++ .leave :: (tokens sourceRest ++ suffixTokens)) := by
          simpa [tokens, List.append_assoc] using spelling
        obtain ⟨sameHead, sameTail⟩ := List.cons.inj delimited
        have sameOffset : offset = sourceOffset := Token.enter.inj sameHead
        obtain ⟨sameBody, sameRest⟩ := delimited_eq sameTail
        subst sourceOffset
        have sameCode := tokens_injective sameBody
        subst sourceBody
        rcases direct_sweep.mp direct with localKey | inBody | inRest
        · exact Or.inl localKey
        · exact Or.inr (Or.inl inBody)
        · exact Or.inr (Or.inr (restIH (prefixTokens := []) sameRest inRest))
      | move | inferAt => simp [tokens] at spelling
    | cons head prefixTokens =>
      have splitAtHead : tokens body ++ .leave :: tokens rest =
          prefixTokens ++ (tokens source ++ suffixTokens) := by
        have tail : tokens body ++ .leave :: tokens rest =
            (prefixTokens ++ tokens source) ++ suffixTokens := (List.cons.inj spelling).2
        rw [List.append_assoc] at tail
        exact tail
      rcases List.append_eq_append_iff.mp splitAtHead with
        ⟨extra, rfl, afterBody⟩ | ⟨remaining, bodySplit, afterPrefix⟩
      · cases extra with
        | nil =>
          have contained := fragment_before_leave (remaining := []) (Int.le_refl 0) afterBody
          obtain ⟨leftover, empty⟩ := contained
          cases source <;> simp_all [tokens, HasDirect, outline]
        | cons token extra =>
          obtain ⟨_, afterLeave⟩ := List.cons.inj afterBody
          exact Or.inr (Or.inr (restIH (prefixTokens := extra) (by rw [List.append_assoc]; exact afterLeave) direct))
      · have depth := (tokens_balanced body).1
        rw [bodySplit, depth_append] at depth
        have nonnegative := (tokens_balanced body).2 _ _ bodySplit
        obtain ⟨leftover, fragment⟩ := fragment_before_leave (by omega) afterPrefix.symm
        exact Or.inr (Or.inl (bodyIH (suffixTokens := leftover)
          (by rw [bodySplit, fragment, List.append_assoc]) direct))

/-- A complete token fragment transfers each of its direct keys to the containing outline. -/
theorem tokens_sublist_direct {source target : Code limits} {prefixTokens suffixTokens : List (Token limits)}
    (spelling : tokens target = prefixTokens ++ tokens source ++ suffixTokens)
    (moment : Event limits) (member : moment ∈ outline source)
    (key : Code limits) (direct : moment.direct = some key) :
    ∃ outerMoment ∈ outline target, outerMoment.direct = some key :=
  fragment_direct spelling ⟨moment, member, direct⟩

/-- Every outlined interval with a direct binding charges a positive number of ticks. -/
theorem outline_positive_ticks (code : Code limits) (moment : Event limits)
    (member : moment ∈ outline code) (direct : moment.direct.isSome) : moment.ticks > 0 := by
  induction code generalizing moment with
  | stop => simp [outline] at member
  | move step rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [walk] at direct
    · exact ih moment inRest direct
  | inferAt table rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [lookup]
    · exact ih moment inRest direct
  | sweep offset body rest bodyIH restIH =>
    rcases List.mem_cons.mp member with rfl | afterTest
    · simp [test]
    · rcases List.mem_append.mp afterTest with inBody | afterBody
      · obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp inBody
        exact bodyIH child childMember direct
      · rcases List.mem_cons.mp afterBody with rfl | inRest
        · simp [resumeAt] at direct
        · exact restIH moment inRest direct

/-- One optional conditional transfer between two ordinary blocks. -/
inductive Program (limits : Limits) where
  | plain (code : Code limits)
  | guarded (prepare : Code limits) (offset : Offset limits) (body : Code limits)

def probe (offset : Offset limits) : Event limits := test offset .stop

def Program.outline : Program limits → Trace (Code limits)
  | .plain code => Ink.outline code
  | .guarded prepare offset body => Ink.outline prepare ++ probe offset :: Ink.outline body

def Program.spelling : Program limits → List (Token limits)
  | .plain code => tokens code
  | .guarded prepare offset body => tokens prepare ++ .probe offset :: tokens body

def Program.run (program : Program limits) (input : Board limits) (output : Board limits × Bool)
    (trace : Trace (Code limits)) : Prop :=
  match program with
  | .plain code => output.2 = true ∧ ∃ fuel, eval fuel code input = some (output.1, trace)
  | .guarded prepare offset body =>
    ∃ fuel middle pre, eval fuel prepare input = some (middle, pre) ∧
      if (sample middle offset).isSome then
        ∃ more post, eval more body middle = some (output.1, post) ∧ output.2 = true ∧
          trace = pre ++ probe offset :: post
      else output = (middle, false) ∧ trace = pre ++ [probe offset]

def machine (limits : Limits) :
    Computation (Board limits) (Program limits) (Code limits) (Token limits) where
  outline := Program.outline
  spelling := Program.spelling
  run := Program.run

private theorem eval_unique {code : Code limits} {input left right : Board limits}
    {fuel otherFuel : Nat} {xs ys : Trace (Code limits)}
    (first : eval fuel code input = some (left, xs))
    (second : eval otherFuel code input = some (right, ys)) :
    left = right ∧ xs = ys := by
  have same := (eval_stable (Nat.le_max_left fuel otherFuel) first).symm.trans
    (eval_stable (Nat.le_max_right fuel otherFuel) second)
  exact Prod.mk.inj (Option.some.inj same)

private theorem no_probe (code : Code limits) (offset : Offset limits) :
    Token.probe offset ∉ tokens code := by
  induction code <;> simp_all [tokens]

private theorem split_probe {left right part a b : List (Token limits)}
    {offset : Offset limits}
    (eq : left ++ .probe offset :: right = a ++ part ++ b)
    (absent : Token.probe offset ∉ part) :
    (∃ x y, left = x ++ part ++ y) ∨ (∃ x y, right = x ++ part ++ y) := by
  rw [List.append_assoc] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, _, e⟩ | ⟨rest, e, f⟩
  · cases rest with
    | nil =>
      cases part with
      | nil => exact .inr ⟨[], right, rfl⟩
      | cons head tail =>
        have h := (List.cons.inj e).1
        exact (absent (by simp [h])).elim
    | cons head tail => exact .inr ⟨tail, b, by rw [List.append_assoc]; exact (List.cons.inj e).2⟩
  · rcases List.append_eq_append_iff.mp f with ⟨extra, h, _⟩ | ⟨extra, h, _⟩
    · exact .inl ⟨a, extra, by simp [e, h, List.append_assoc]⟩
    · cases extra with
      | nil => exact .inl ⟨a, [], by simp [e, h]⟩
      | cons head tail => simp_all

private theorem block_transfer {source : Code limits} {target : Program limits}
    {a b : List (Token limits)} {key : Code limits}
    (spelling : target.spelling = a ++ tokens source ++ b) (direct : HasDirect key source) :
    ∃ moment ∈ target.outline, moment.direct = some key := by
  cases target with
  | plain code => exact fragment_direct spelling direct
  | guarded prepare offset body =>
    rcases split_probe spelling (no_probe source offset) with ⟨x,y,h⟩ | ⟨x,y,h⟩
    · obtain ⟨m, hm, d⟩ := fragment_direct h direct
      exact ⟨m, List.mem_append_left _ hm, d⟩
    · obtain ⟨m, hm, d⟩ := fragment_direct h direct
      exact ⟨m, List.mem_append_right _ (List.mem_cons_of_mem _ hm), d⟩

theorem lawful (limits : Limits) : Lawful (machine limits) := by
  constructor
  · rintro program input ⟨left, a⟩ xs ⟨right, b⟩ ys
    cases program <;> simp only [machine, Program.run]
    · rintro ⟨rfl, _, e⟩ ⟨rfl, _, f⟩
      simpa using eval_unique e f
    · rintro ⟨_, _, _, e, h⟩ ⟨_, _, _, f, j⟩
      obtain ⟨rfl, rfl⟩ := eval_unique e f
      split at h <;> rename_i cond <;> simp only [cond, ↓reduceIte] at j
      · obtain ⟨_, _, x, rfl, rfl⟩ := h
        obtain ⟨_, _, y, rfl, rfl⟩ := j
        obtain ⟨rfl, rfl⟩ := eval_unique x y
        exact ⟨rfl, rfl⟩
      · exact ⟨h.1.trans j.1.symm, h.2.trans j.2.symm⟩
  · rintro program input output trace h
    cases program with
    | plain => cases h.1
    | guarded prepare offset body =>
      obtain ⟨_, _, _, _, h⟩ := h
      split at h
      · obtain ⟨_, _, _, bad, _⟩ := h
        cases bad
      · exact ⟨probe offset, by simp [h.2], Nat.zero_lt_succ _⟩
  · intro program input output trace h m hm
    cases program with
    | plain => exact eval_included h.2.choose_spec m hm
    | guarded prepare offset body =>
      obtain ⟨_, _, _, e, h⟩ := h
      apply List.mem_append.mpr
      split at h
      · obtain ⟨_, _, f, _, rfl⟩ := h
        rcases List.mem_append.mp hm with pre | post
        · exact .inl (eval_included e m pre)
        · exact .inr (List.mem_cons.mpr ((List.mem_cons.mp post).imp_right (eval_included f m)))
      · rw [h.2] at hm
        rcases List.mem_append.mp hm with pre | post
        · exact .inl (eval_included e m pre)
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp post)))
  · intro source target a b spelling m hm key d
    change target.spelling = a ++ source.spelling ++ b at spelling
    cases source with
    | plain code => exact block_transfer spelling ⟨m, hm, d⟩
    | guarded prepare offset body =>
      change target.spelling = a ++ (tokens prepare ++ .probe offset :: tokens body) ++ b at spelling
      rcases List.mem_append.mp hm with pre | post
      · exact block_transfer (source := prepare) (a := a)
          (b := .probe offset :: (tokens body ++ b))
          (by simp [spelling, List.append_assoc]) ⟨m, pre, d⟩
      rcases List.mem_cons.mp post with rfl | mem
      · have present : Token.probe offset ∈ target.spelling := by simp [spelling]
        cases target with
        | plain code => exact (no_probe code offset present).elim
        | guarded _ other _ =>
          simp only [Program.spelling, List.mem_append, List.mem_cons, no_probe,
            false_or, or_false, Token.probe.injEq] at present
          subst other
          exact ⟨probe offset, List.mem_append_right _ List.mem_cons_self, d⟩
      · exact block_transfer (source := body) (a := a ++ tokens prepare ++ [.probe offset])
          (b := b) (by simp [spelling, List.append_assoc]) ⟨m, mem, d⟩
  · intro program m hm direct
    cases program with
    | plain code => exact outline_positive_ticks code m hm direct
    | guarded prepare offset body =>
      rcases List.mem_append.mp hm with pre | post
      · exact outline_positive_ticks prepare m pre direct
      rcases List.mem_cons.mp post with rfl | mem
      · exact Nat.zero_lt_succ _
      · exact outline_positive_ticks body m mem direct

end Ink
```

### Judge.lean

```lean
import SkillModel

namespace SkillModel
open Contracts Comparison SkillCost

variable {D P K T I O : Type} {c : Computation D P K T}
  (w : Weights) {t : Task I O} (port : Port t D D) (a b : MasteryDAG c)

def Executes (m : Method P) (i : I) (z : SkillCost) : Prop :=
  Licensed a (full a) m ∧ ∃ y tr, play c m (port.display i) = some (y,tr) ∧
    t.accepts i (port.readout y) ∧ z = assessCost w a m tr

def exams (cohort : Unit → Prop) (demand : Demand Unit Empty)
    (limit : Limit SkillCost (fun _ => I) demand) (cap : Option Nat) : Prop :=
  Admitted orderedCost cohort demand limit ∧ cap = none

def timeExams (cohort : Unit → Prop) (demand : Demand Unit Empty)
    (limit : Limit SkillCost (fun _ => I) demand) (cap : Option Nat) : Prop :=
  (∃ entry, cohort entry) ∧ cap = none ∧
    ∀ pos log {z k : SkillCost}, k.time ≤ z.time → limit pos log z → limit pos log k

noncomputable def course :=
  toPortCandidate w a (tasks := fun _ : Unit => t) (fun _ => port) (fun _ : Unit => fun _ => False)

def Wins : Prop :=
  PortStrictDominates orderedCost peakBound (view := id) (course w port a) (course w port b) exams

def WinsTime : Prop :=
  PortStrictDominates orderedCost peakBound (view := id) (course w port a) (course w port b) timeExams

def Separates : Prop :=
  ¬ PortDominates orderedCost peakBound (view := id) (course w port b) (course w port a) exams

private def Earned (k : SkillCost) : Prop :=
  ∃ lessons, Study orderedCost (compile (course w port a)) lessons (fun _ => False)
    zero = some (full a, k)

private theorem complete : ∃ k, Earned w port a k ∧ k.time = 0 := by
  have reach (s : MasteryState P) (path : Attain (Front a) s) :
      ∃ k lessons, Study orderedCost (compile (course w port a)) lessons (fun _ => False)
        zero = some (s, k) ∧ k.time = 0 := by
    induction path with
    | start => exact ⟨zero, [], rfl, rfl⟩
    | @step s p path front ih =>
      obtain ⟨k, ls, ran, hk⟩ := ih
      let price := studyCharge (study c w s p)
      have learned : (compile (course w port a)).learn s p = some (gain s p, price) :=
        (exact_toPortCandidate_learn w a (tasks := fun _ : Unit => t)
          (fun _ => port) (fun _ : Unit => fun _ => False)).mpr
          ⟨_, ⟨(attain_front_iff_ideal a).mp path, front, rfl, rfl⟩, rfl⟩
      refine ⟨add k price, ls ++ [p], ?_, by simp [add, hk, price, studyCharge]⟩
      unfold Study at ran ⊢
      rw [List.foldlM_append, ran]
      change Study orderedCost (compile (course w port a)) [p] s k = _
      rw [study_cons, learned]
      rfl
  obtain ⟨k, ls, ran, hk⟩ := reach (full a) ((attain_front_iff_ideal a).mpr
    ⟨fun _ h => h, fun p q pq _ => (a.ends p q pq).1⟩)
  exact ⟨k, ⟨ls, ran⟩, hk⟩

private theorem singleton {p : P} (single : a.vertices = [p]) :
    Earned w port a (studyCharge (study c w (fun _ => False) p)) := by
  have front : Front a (fun _ => False) p := by
    refine ⟨by simp [single], id, fun q h => ?_⟩
    have eq : q = p := by simpa [single] using (a.ends q p h).1
    exact a.irrefl p (eq ▸ h)
  have learned : (compile (course w port a)).learn (fun _ => False) p =
      some (full a, studyCharge (study c w (fun _ => False) p)) := by
    apply (exact_toPortCandidate_learn w a (tasks := fun _ : Unit => t)
      (fun _ => port) (fun _ : Unit => fun _ => False)).mpr
    refine ⟨_, ⟨⟨fun _ h => h.elim, fun _ _ _ h => h⟩, front, ?_, rfl⟩, rfl⟩
    funext q
    simp [full, single, gain]
  refine ⟨[p], ?_⟩
  rw [study_cons, learned]
  simp [study_nil, orderedCost, add, zero]

private theorem first_price {k : SkillCost} {m : Method P}
    (paid : Earned w port a k) (lic : Licensed a (full a) m) :
    ∃ q ∈ a.vertices, SkillCost.le (studyCharge (study c w (fun _ => False) q)) k := by
  obtain ⟨ls, ran⟩ := paid
  cases ls with
  | nil =>
    have same := (Prod.mk.inj (Option.some.inj ran)).1
    obtain ⟨queue, hq⟩ := List.exists_mem_of_ne_nil _ lic.2.1
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (lic.2.2 queue hq).1
    have known := (lic.2.2 queue hq).2 p hp
    rw [← same] at known
    exact known.elim
  | cons q ls =>
    rw [study_cons] at ran
    cases h : (compile (course w port a)).learn (fun _ => False) q with
    | none => simp [h] at ran
    | some r =>
      obtain ⟨s, z⟩ := r
      rw [h] at ran
      obtain ⟨_, ⟨_, front, _, rfl⟩, rfl⟩ :=
        (exact_toPortCandidate_learn w a (tasks := fun _ : Unit => t)
          (fun _ => port) (fun _ : Unit => fun _ => False)).mp h
      exact ⟨q, front.1, orderedCost.le_trans (orderedCost.le_add_right _ _)
        (study_le orderedCost (compile (course w port a)) ran)⟩

private theorem exam_iff {cohort} {demand : Demand Unit Empty} {limit}
    (occupied : ∃ entry, cohort entry) :
    Pass orderedCost peakBound (view := id) (compile (course w port a)) cohort demand limit none ↔
    ∃ k m, Earned w port a k ∧ ∀ i, ∃ z, Executes w port a m i z ∧
      limit .root [⟨(), i⟩] (add k z) := by
  obtain ⟨⟨⟩, member⟩ := occupied
  cases demand with
  | node tags live next child =>
    obtain ⟨⟨⟩, offered⟩ := live
    constructor
    · intro pass
      obtain ⟨plan, works⟩ := pass () ⟨(), member, rfl⟩
      obtain ⟨s, k, ran, calls⟩ := (works ⟨(), member⟩ rfl).1
      obtain ⟨i⟩ := t.inhabited
      obtain ⟨_, call, _⟩ := calls () offered i
      have eq := ((exact_toPortCandidate_call w a (tasks := fun _ : Unit => t)
        (fun _ => port) (fun _ : Unit => fun _ => False)).mp call).1.1
      subst s
      refine ⟨k, plan.2.1 () offered, ⟨plan.1, ran⟩, fun j => ?_⟩
      obtain ⟨z, call', check, _⟩ := calls () offered j
      exact ⟨z, (exact_toPortCandidate_call w a (tasks := fun _ : Unit => t)
        (fun _ => port) (fun _ : Unit => fun _ => False)).mp call', check.1⟩
    · rintro ⟨k, m, ⟨ls, ran⟩, calls⟩ _ _
      refine ⟨(ls, fun _ _ => m, fun _ _ branch => nomatch branch), fun _ _ =>
        ⟨⟨full a, k, ran, ?_⟩, fun _ impossible => nomatch impossible⟩⟩
      rintro ⟨⟩ _ i
      obtain ⟨z, call, check⟩ := calls i
      exact ⟨z, (exact_toPortCandidate_call w a (tasks := fun _ : Unit => t)
        (fun _ => port) (fun _ : Unit => fun _ => False)).mpr call,
        ⟨check, fun _ impossible => nomatch impossible⟩, fun branch => nomatch branch⟩

private theorem gap {m : Method P} {cost : I → SkillCost}
    (runs : ∀ i, Executes w port a m i (cost i)) (i : I)
    (faster : ∀ n z, Executes w port b n i z → (cost i).time < z.time) :
    ∃ limit : Limit SkillCost (fun _ : Unit => I) (.leaf ()),
      timeExams (fun _ => True) _ limit none ∧
      Pass orderedCost peakBound (view := id) (compile (course w port a)) (fun _ => True)
        _ limit none ∧
      ¬ Pass orderedCost peakBound (view := id) (compile (course w port b)) (fun _ => True)
        _ limit none := by
  have occ : ∃ _ : Unit, True := ⟨(), trivial⟩
  refine ⟨fun _ log z => log = [⟨(), i⟩] → z.time ≤ (cost i).time,
    ⟨occ, rfl, fun _ _ _ _ h good e => Nat.le_trans h (good e)⟩, ?_, ?_⟩
  · obtain ⟨k, earned, hk⟩ := complete w port a
    refine (exam_iff w port a occ).mpr ⟨k, m, earned, fun j => ⟨cost j, runs j, ?_⟩⟩
    intro eq
    have same : j = i := congrArg (fun x : Sigma (fun _ : Unit => I) => x.2) (List.cons.inj eq).1
    simp [add, hk, same]
  · intro pass
    obtain ⟨k, n, _, calls⟩ := (exam_iff w port b occ).mp pass
    obtain ⟨z, run, check⟩ := calls i
    exact (Nat.not_le_of_lt (faster n z run)) (Nat.le_trans (Nat.le_add_left _ _) (check rfl))

private theorem time_admitted {cohort demand limit cap} (h : timeExams (I := I) cohort demand limit cap) :
    exams cohort demand limit cap := by
  exact ⟨⟨h.1, fun _ _ _ _ le => h.2.2 _ _ le.2.2.1⟩, h.2.1⟩

theorem separates {m : Method P} {cost : I → SkillCost}
    (runs : ∀ i, Executes w port a m i (cost i)) (i : I)
    (faster : ∀ n z, Executes w port b n i z → (cost i).time < z.time) :
    Separates w port a b := by
  intro dom
  obtain ⟨limit, exam, pass, fail⟩ := gap w port a b runs i faster
  exact fail (dom ⟨_, _, limit, none⟩ ⟨time_admitted exam, pass⟩).2

theorem wins_time {m : Method P} {cost : I → SkillCost}
    (runs : ∀ i, Executes w port a m i (cost i))
    (beats : ∀ i n z, Executes w port b n i z → (cost i).time < z.time) :
    WinsTime w port a b := by
  constructor
  · rintro ⟨cohort, demand, limit, cap⟩ ⟨exam, pass⟩
    refine ⟨exam, ?_⟩
    obtain ⟨occ, rfl, down⟩ := exam
    obtain ⟨k, n, _, calls⟩ := (exam_iff w port b occ).mp pass
    obtain ⟨j, earned, zeroTime⟩ := complete w port a
    refine (exam_iff w port a occ).mpr ⟨j, m, earned, fun i => ?_⟩
    obtain ⟨z, run, check⟩ := calls i
    refine ⟨cost i, runs i, down _ _ ?_ check⟩
    simp only [add, zeroTime, Nat.zero_add]
    exact Nat.le_trans (Nat.le_of_lt (beats i n z run)) (Nat.le_add_left _ _)
  · obtain ⟨i⟩ := t.inhabited
    obtain ⟨limit, exam, pass, fail⟩ := gap w port a b runs i (beats i)
    exact ⟨⟨_, _, limit, none⟩, ⟨exam, pass⟩, fun h => fail h.2⟩

theorem wins {p : P} {m : Method P} {cost : I → SkillCost}
    (single : a.vertices = [p])
    (cheapest : ∀ q ∈ b.vertices, SkillCost.le (studyCharge (study c w (fun _ => False) p))
      (studyCharge (study c w (fun _ => False) q)))
    (runs : ∀ i, Executes w port a m i (cost i))
    (beats : ∀ i n z, Executes w port b n i z →
      (cost i).time < z.time ∧ (cost i).live ≤ z.live) : Wins w port a b := by
  obtain ⟨i⟩ := t.inhabited
  constructor
  · rintro ⟨cohort, demand, limit, cap⟩ ⟨exam, pass⟩
    refine ⟨exam, ?_⟩
    obtain ⟨⟨occ, down⟩, rfl⟩ := exam
    obtain ⟨k, n, paid, calls⟩ := (exam_iff w port b occ).mp pass
    obtain ⟨_, run, _⟩ := calls i
    obtain ⟨q, hq, le⟩ := first_price w port b paid run.1
    refine (exam_iff w port a occ).mpr ⟨_, m, singleton w port a single, fun j => ?_⟩
    obtain ⟨z, exec, check⟩ := calls j
    obtain ⟨fast, live⟩ := beats j n z exec
    refine ⟨cost j, runs j, down _ _ (orderedCost.add_le_add
      (orderedCost.le_trans (cheapest q hq) le) ?_) check⟩
    obtain ⟨_, _, _, _, _, eq⟩ := runs j
    exact ⟨by rw [eq]; exact Nat.zero_le _, by rw [eq]; exact Nat.zero_le _, Nat.le_of_lt fast, live⟩
  · obtain ⟨limit, exam, pass, fail⟩ := gap w port a b runs i
      (fun n z run => (beats i n z run).1)
    exact ⟨⟨_, _, limit, none⟩, ⟨time_admitted exam, pass⟩, fun h => fail h.2⟩

end SkillModel
```

### Scan.lean

```lean
import InkMachine

namespace Ink.Scan
open SkillModel

variable {l : Limits}

def east : UnitStep := ⟨(1, 0), by decide⟩
def here : Offset l := ⟨(0, 0), by simp⟩
def step : Code l := .move east .stop
def sweep : Code l := .sweep here step .stop

def board (word : List (Glyph l)) (i : Nat) : Board l where
  ink site := if 0 ≤ site.1 ∧ site.2 = 0 then word[site.1.toNat]? else none
  pos := (i, 0)

def scanTrace : Nat → Trace (Code l)
  | 0 => [test here step]
  | n+1 => test here step :: (inside here step [walk] ++ resumeAt here step :: scanTrace n)

private theorem advance (word : List (Glyph l)) (i : Nat) :
    {board word i with pos := shift (board word i).pos east.val} = board word (i+1) := by
  simp [board, shift, east]

private theorem sweep_eval (word : List (Glyph l)) (n i : Nat)
    (remaining : word.length - i = n) :
    eval (n+2) sweep (board word i) =
      some (board word (max i word.length), scanTrace n) := by
  induction n generalizing i with
  | zero =>
    have empty : sample (board word i) here = none := by
      simp [sample, board, shift, here]
      omega
    rw [show max i word.length = i by omega]
    simp [sweep, eval, empty, scanTrace]
  | succ n ih =>
    have visible : (sample (board word i) here).isSome = true := by
      simp [sample, board, shift, here]
      omega
    have child := ih (i+1) (by omega)
    rw [show max (i+1) word.length = max i word.length by omega] at child
    change eval (n+2+1) (.sweep here step .stop) _ = _
    rw [eval, ite_eq_left visible]
    have moved : eval (n+2) step (board word i) = some (board word (i+1), [walk]) := by
      simp [step, eval, advance]
    unfold sweep at child
    simp only [moved, bind, Option.bind, pure, child, scanTrace]

theorem run_sweep (word : List (Glyph l)) (i : Nat) :
    ∃ fuel, eval fuel sweep (board word i) =
      some (board word (max i word.length), scanTrace (word.length - i)) := by
  exact ⟨_, sweep_eval word _ i rfl⟩

def L : Limits := ⟨2, 3, 2, 2⟩
def ahead (k : Fin 4) : Offset L := ⟨((k.val : Int), 0), by
  simp [L]
  omega⟩

def stride : Nat → Code L
  | 0 => sweep
  | n+1 => .move east (stride n)

def shortcut (k : Fin 4) : Program L := .guarded step (ahead k) (stride (k.val+1))

private theorem run_stride (word : List (Glyph L)) (n i : Nat) :
    ∃ fuel, eval fuel (stride n) (board word i) =
      some (board word (max (i+n) word.length),
        List.replicate n walk ++ scanTrace (word.length - (i+n))) := by
  induction n generalizing i with
  | zero => simpa [stride] using run_sweep word i
  | succ n ih =>
    obtain ⟨fuel, h⟩ := ih (i+1)
    rw [show i+1+n = i+n.succ by omega] at h
    exact ⟨fuel+1, by simp [stride, eval, advance, h, List.replicate_succ]⟩

private theorem sees (word : List (Glyph L)) (i : Nat) (k : Fin 4) :
    (sample (board word (i+1)) (ahead k)).isSome = true ↔ i+k.val+2 ≤ word.length := by
  simp [sample, board, shift, ahead]
  rw [ite_eq_left (by omega)]
  simp
  omega

theorem hit (word : List (Glyph L)) (i : Nat) (k : Fin 4) (h : i+k.val+2 ≤ word.length) :
    (machine L).run (shortcut k) (board word i) (board word word.length, true)
      (walk :: probe (ahead k) ::
        (List.replicate (k.val+1) walk ++ scanTrace (word.length - (i+k.val+2)))) := by
  refine ⟨2, board word (i+1), [walk], by simp [step, eval, advance], ?_⟩
  rw [ite_eq_left ((sees word i k).mpr h)]
  obtain ⟨fuel, run⟩ := run_stride word (k.val+1) (i+1)
  rw [show i+1+(k.val+1) = i+k.val+2 by omega, Nat.max_eq_right h] at run
  exact ⟨fuel, _, run, rfl, rfl⟩

theorem miss (word : List (Glyph L)) (i : Nat) (k : Fin 4) (h : word.length < i+k.val+2) :
    (machine L).run (shortcut k) (board word i) (board word (i+1), false)
      [walk, probe (ahead k)] := by
  refine ⟨2, board word (i+1), [walk], by simp [step, eval, advance], ?_⟩
  rw [ite_eq_right (mt (sees word i k).mp (Nat.not_le.mpr h))]
  exact ⟨rfl, rfl⟩

theorem scan_ticks (n : Nat) :
    ((scanTrace (l := L) n).map Moment.ticks).sum = 4*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [scanTrace, inside, suspend, test, walk, resumeAt] at ih ⊢
    omega

end Ink.Scan
```

### Witness.lean

```lean
import Judge
import Scan

namespace Ink.Scan
open SkillModel Contracts

abbrev Word := {xs : List (Glyph L) // 0 < xs.length}

def task : Task Word Site where
  inhabited := ⟨⟨[⟨0,by decide⟩], by decide⟩⟩
  accepts x pos := pos = ((x.val.length : Int), 0)
  total _ := ⟨_, rfl⟩

def port : Port task (Board L) (Board L) :=
  ⟨fun x => board x.val 0, Board.pos⟩

def price : Weights := ⟨1,1,1,1,6,by decide⟩
def general : Program L := .plain sweep
abbrev Course := MasteryDAG (machine L)

private def unordered (ps : List (Program L)) (unique : ps.Nodup)
    (paid : ∀ p ∈ ps, (machine L).spelling p ≠ []) : Course where
  vertices := ps
  nodup := unique
  nonempty := paid
  before _ _ := False
  ends _ _ h := h.elim
  irrefl _ := id
  trans _ _ _ h := h.elim

def base := unordered [general] (by simp) (by simp [machine, general, Program.spelling, sweep, tokens])
def quick := unordered [general, shortcut 3]
  (by simp [general, shortcut, ahead] <;> intros <;> omega)
  (by simp [machine, general, Program.spelling, sweep, tokens, shortcut, step])
def extra := unordered [general, shortcut 3, shortcut 0]
  (by simp [general, shortcut, ahead] <;> intros <;> omega)
  (by simp [machine, general, Program.spelling, sweep, tokens, shortcut, step])
def crowded := unordered [general, shortcut 3, shortcut 0, shortcut 1]
  (by simp [general, shortcut, ahead] <;> intros <;> omega)
  (by simp [machine, general, Program.spelling, sweep, tokens, shortcut, step])
abbrev Events := Trace (Code L)
def ticks (t : Events) := (t.map Moment.ticks).sum

theorem run_general (xs : List (Glyph L)) (i : Nat) :
    fire (machine L) general (board xs i) =
      some ((board xs (max i xs.length), true), scanTrace (xs.length - i)) := by
  exact (fire_iff _ (lawful L) _ _ _ _).mpr ⟨rfl, run_sweep xs i⟩

theorem scan_live (n : Nat) :
    (measure (machine L) price (full base) (scanTrace n)).live = 1 := by
  have known : easy (machine L) (full base) (Code.sweep here step .stop) :=
    ⟨general,List.mem_cons_self, test here step,List.mem_cons_self,rfl⟩
  change (assessCost price base [[general]] (scanTrace n)).live = 1
  rw [live_eq_slots]
  · induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scanTrace, inside, suspend, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.foldr_cons, ih]
      rfl
  · induction n with
    | zero => simp [scanTrace, test, known]
    | succ n ih =>
      simp [scanTrace, inside, suspend, walk, resumeAt, test, known] at ih ⊢
      exact ih

def ordinary (x : Word) : SkillCost := ⟨0,0,4*x.val.length+2,1⟩

theorem ordinary_run (x : Word) :
    Executes price port base [[general]] x (ordinary x) := by
  refine ⟨⟨rfl, by simp, by simp [full,base,unordered]⟩,board x.val x.val.length,
    scanTrace x.val.length,?_,rfl,?_⟩
  · change play (machine L) [[general]] (board x.val 0) = _
    simp [play,attempt,run_general]
  · have h := scan_live x.val.length
    unfold assessCost
    rw [h,scan_ticks]
    simp [base,unordered,price,ordinary]

def route (n : Nat) : Events :=
  if 5 ≤ n then walk :: probe (ahead 3) :: (List.replicate 4 walk ++ scanTrace (n-5))
  else walk :: probe (ahead 3) :: scanTrace (n-1)

noncomputable def fastCost (d : Course) (x : Word) :=
  assessCost price d [[shortcut 3, general]] (route x.val.length)

theorem shortcut_run (d : Course) (hg : general ∈ d.vertices)
    (hh : shortcut 3 ∈ d.vertices) (x : Word) :
    Executes price port d [[shortcut 3, general]] x (fastCost d x) := by
  refine ⟨⟨rfl,by simp,by simp [full,hg,hh]⟩,board x.val x.val.length,
    route x.val.length,?_,rfl,rfl⟩
  change play (machine L) [[shortcut 3,general]] (board x.val 0) = _
  by_cases long : 5 ≤ x.val.length
  · have h := (fire_iff _ (lawful L) _ _ _ _).mpr (hit x.val 0 3 long)
    change fire (machine L) (shortcut 3) (board x.val 0) = some
      ((board x.val x.val.length,true),walk :: probe (ahead 3) ::
        (List.replicate 4 walk ++ scanTrace (x.val.length-5))) at h
    simp [play,attempt,h,route,long]
  · have h := (fire_iff _ (lawful L) _ _ _ _).mpr (miss x.val 0 3 (Nat.lt_of_not_ge long))
    simp [play,attempt,h,route,long,run_general,Nat.max_eq_right x.property]

theorem route_time (d : Course) (x : Word) :
    (fastCost d x).time =
      (if 5 ≤ x.val.length then 4*x.val.length+2-13 else 4*x.val.length+1)
      + 6*(d.vertices.length-1) := by
  have pos := x.property
  unfold fastCost assessCost
  by_cases long : 5 ≤ x.val.length
  · simp [route,long,scan_ticks,walk,probe,test,price]
    omega
  · simp [route,long,scan_ticks,walk,probe,test,price]
    omega

end Ink.Scan
```

### Verdict.lean

```lean
import Witness

namespace Ink.Scan
open SkillModel

/-- A successful queue pays at least for its first commitment and preceding declines. -/
theorem queue_bound (xs : List (Glyph L)) (q : List (Program L)) (i : Nat)
    (y : Board L) (t : Events)
    (allowed : ∀ p ∈ q, p = general ∨ ∃ k, p = shortcut k)
    (run : attempt (machine L) q (board xs i) = some (y,t)) :
    (∃ e ∈ t, 1 ≤ e.shared) ∧
    2*(min 4 (xs.length-i)) ≤ ticks t ∧
    4*(xs.length-i)+2 ≤ ticks t + 13 ∧
    ((∀ p ∈ q, p = general ∨ p = shortcut 3 ∨ p = shortcut 0) →
      xs.length-i ≤ 4 → 3*(xs.length-i) ≤ ticks t) ∧
    ((∀ p ∈ q, p = general) → 4*(xs.length-i)+2 ≤ ticks t) := by
  induction q generalizing i t with
  | nil => simp [attempt] at run
  | cons p q ih =>
    have tail := fun z hz => allowed z (List.mem_cons_of_mem p hz)
    rcases allowed p List.mem_cons_self with rfl | ⟨k,rfl⟩
    · simp [attempt, run_general] at run
      rw [← run.2]
      constructor
      · refine ⟨test here step, ?_, Nat.le_refl 1⟩
        cases xs.length - i <;> simp [scanTrace]
      · rw [ticks, scan_ticks]
        omega
    have notGeneral : shortcut k ≠ general := by simp [shortcut, general]
    by_cases h : i+k.val+2 ≤ xs.length
    · have fired := (fire_iff _ (lawful L) _ _ _ _).mpr (hit xs i k h)
      simp [attempt, fired] at run
      rw [← run.2]
      refine ⟨⟨probe (ahead k), by simp, Nat.le_refl 1⟩, ?_⟩
      simp only [ticks, List.map_cons, List.map_append, List.map_replicate, List.sum_cons,
        List.sum_append, List.sum_replicate_nat, scan_ticks, walk, probe, test]
      refine ⟨by omega, by omega, ?_, fun all => (notGeneral (all _ List.mem_cons_self)).elim⟩
      intro all short
      have head := all _ List.mem_cons_self
      simp [shortcut, general, ahead] at head
      omega
    · have fired := (fire_iff _ (lawful L) _ _ _ _).mpr (miss xs i k (by omega))
      simp only [attempt, fired, bind, Option.bind, Bool.false_eq_true, ↓reduceIte, pure] at run
      cases next : attempt (machine L) q (board xs (i+1)) with
      | none => simp [next] at run
      | some pair =>
        obtain ⟨z, u⟩ := pair
        rw [next] at run
        cases run
        obtain ⟨_, low, _, small, _⟩ := ih _ _ tail next
        change _ ∧ 2 * _ ≤ 1+(2+ticks u) ∧ _ ≤ 1+(2+ticks u)+13 ∧
          (_ → _ → _ ≤ 1+(2+ticks u)) ∧ _
        refine ⟨⟨probe (ahead k), by simp, Nat.le_refl 1⟩, by omega, by omega, ?_,
          fun all => (notGeneral (all _ List.mem_cons_self)).elim⟩
        intro all short
        have bound := small (fun p hp => all p (List.mem_cons_of_mem _ hp)) (by omega)
        omega

theorem lower (d : Course)
    (allowed : ∀ p ∈ d.vertices, p = general ∨ ∃ k, p = shortcut k)
    (x : Word) (m : Method (Program L)) (z : SkillCost)
    (run : Executes price port d m x z) :
    1 ≤ z.live ∧
    (ordinary x).time + 6*(d.vertices.length-1) ≤ z.time + 13 ∧
    ((∀ p ∈ d.vertices, p = general ∨ p = shortcut 3 ∨ p = shortcut 0) →
      x.val.length ≤ 4 → 3*x.val.length + 6*(d.vertices.length-1) ≤ z.time) ∧
    ((∀ p ∈ d.vertices, p = general) → (ordinary x).time ≤ z.time) := by
  obtain ⟨lic,y,t,played,_,rfl⟩ := run
  cases m with
  | nil => exact (lic.2.1 rfl).elim
  | cons q rest =>
    change play (machine L) (q :: rest) (board x.val 0) = _ at played
    rw [play] at played
    cases h : attempt (machine L) q (board x.val 0) with
    | none => simp [h] at played
    | some first =>
      obtain ⟨mid,u⟩ := first
      cases tail : play (machine L) rest mid with
      | none => simp [h,tail] at played
      | some last =>
        obtain ⟨out,v⟩ := last
        simp [h,tail] at played
        obtain ⟨rfl,rfl⟩ := played
        have sub : q ⊆ d.vertices := (lic.2.2 q List.mem_cons_self).2
        obtain ⟨⟨e,mem,shared⟩,_,saves,short,slow⟩ :=
          queue_bound x.val q 0 mid u (fun p hp => allowed p (sub hp)) h
        simp only [Nat.sub_zero] at saves short slow
        have live (l : Events) (he : e ∈ l) :
            1 ≤ (SkillModel.measure (machine L) price (full d) l).live := by
          induction l with
          | nil => cases he
          | cons a l ih =>
            rcases List.mem_cons.mp he with rfl | h'
            · apply Nat.le_trans _ (Nat.le_max_left _ _)
              apply Nat.le_trans _ (Nat.le_add_right _ _)
              simpa [price] using shared
            · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)
        refine ⟨live _ (List.mem_append_left _ mem), ?_, ?_, ?_⟩
        · have pos := List.length_pos_of_mem
            (sub (List.exists_mem_of_ne_nil _ (lic.2.2 q List.mem_cons_self).1).choose_spec)
          have bound := bounded_repertoire price (ordinary_run x).1 (b := d)
            (n := q :: rest) (t := scanTrace x.val.length) (u := u ++ v)
            (k := d.vertices.length - 1) (S := 13)
            (by change 1 + _ ≤ _; omega) (by simp)
            (by simp [price,scan_ticks,List.sum_append]; unfold ticks at saves; omega)
          have one : base.vertices.length = 1 := rfl
          simpa [assessCost,one,scan_ticks,price,ordinary] using bound.1
        · intro someShort small
          have low := short (fun p hp => someShort p (sub hp)) small
          unfold ticks at low
          simp only [assessCost, price, List.map_append, List.sum_append,
            List.length_cons, Nat.mul_succ, Nat.one_mul]
          omega
        · intro plain
          have low := slow (fun p hp => plain p (sub hp))
          unfold ticks at low
          simp only [ordinary, assessCost, price, List.map_append, List.sum_append, Nat.one_mul]
          omega

theorem cheapest (q : Program L) (hq : q ∈ crowded.vertices) :
    SkillCost.le (SkillCost.studyCharge (study (machine L) price (fun _ => False) general))
      (SkillCost.studyCharge (study (machine L) price (fun _ => False) q)) := by
  change q ∈ [general,shortcut 3,shortcut 0,shortcut 1] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact SkillCost.orderedCost.le_refl _
  all_goals
    simp [SkillCost.le, SkillCost.studyCharge, study, SkillModel.measure, momentWork, momentLive, cold,
      easy, price, machine, Program.outline, general, shortcut, step, sweep, outline,
      inside, suspend, probe, test, walk, resumeAt, stride]
    exact Nat.le_max_right _ _

theorem three_regimes :
    Separates price port quick base ∧ WinsTime price port quick extra ∧
    Wins price port base crowded := by
  have fast := shortcut_run quick List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have size : quick.vertices.length = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · let x : Word := ⟨List.replicate 5 ⟨0,by decide⟩, by simp⟩
    apply separates price port quick base fast x
    intro n z run
    have only : ∀ p ∈ base.vertices, p = general := by
      change ∀ p ∈ [general], _
      simp
    have slow := (lower base (fun p h => .inl (only p h)) x n z run).2.2.2 only
    apply Nat.lt_of_lt_of_le _ slow
    rw [route_time, size]
    decide
  · apply wins_time price port quick extra fast
    intro x n z run
    have choices : ∀ p ∈ extra.vertices, p = general ∨ p = shortcut 3 ∨ p = shortcut 0 := by
      change ∀ p ∈ [general,shortcut 3,shortcut 0], _
      simp
    have bound := lower extra (by
      intro p hp
      rcases choices p hp with h | h | h
      · exact .inl h
      · exact .inr ⟨3,h⟩
      · exact .inr ⟨0,h⟩) x n z run
    have long := bound.2.1
    have short := bound.2.2.1 choices
    have count : extra.vertices.length = 3 := rfl
    rw [count] at long short
    dsimp only [ordinary] at long
    rw [route_time, size]
    split <;> omega
  · apply wins price port base crowded (p := general) rfl cheapest ordinary_run
    intro x n z run
    have bound := lower crowded (by
      intro p hp
      change p ∈ [general,shortcut 3,shortcut 0,shortcut 1] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h | h | h | h
      · exact .inl h
      · exact .inr ⟨3,h⟩
      · exact .inr ⟨0,h⟩
      · exact .inr ⟨1,h⟩) x n z run
    have count : crowded.vertices.length = 4 := rfl
    have slower := bound.2.1
    rw [count] at slower
    exact ⟨by omega, bound.1⟩

theorem short_gap : Separates price port base quick := by
  let x : Word := ⟨[⟨0,by decide⟩], by decide⟩
  apply separates price port base quick ordinary_run x
  intro n z run
  have choices : ∀ p ∈ quick.vertices, p = general ∨ p = shortcut 3 := by
    change ∀ p ∈ [general,shortcut 3], _
    simp
  have bound := lower quick (by
    intro p hp
    rcases choices p hp with h | h
    · exact .inl h
    · exact .inr ⟨3,h⟩) x n z run
  have short := bound.2.2.1 (fun p hp => (choices p hp).imp_right Or.inl) (by decide)
  exact Nat.lt_of_lt_of_le (by decide) short

theorem attains (x : Word) :
    Executes price port extra [[shortcut 3,general]] x (fastCost extra x) ∧
    Executes price port crowded [[shortcut 3,general]] x (fastCost crowded x) ∧
    (5 ≤ x.val.length →
      (fastCost extra x).time = 4*x.val.length+1 ∧
      (fastCost crowded x).time = 4*x.val.length+7) := by
  refine ⟨shortcut_run extra List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) x,
    shortcut_run crowded List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) x,
    fun long => ?_⟩
  have a : extra.vertices.length = 3 := rfl
  have b : crowded.vertices.length = 4 := rfl
  rw [route_time, route_time, a, b, ite_eq_left long]
  omega

end Ink.Scan
```
