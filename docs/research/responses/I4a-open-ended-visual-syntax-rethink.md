**Draft — pending orchestrator & fresh adversarial audit**

# I4a. What can a glance establish?

**Recommendation.** Give the reader a persistent two-dimensional sheet, a few movable points of attention and a small, exact vocabulary of observations. Let a glance establish **local spatial evidence**. Let a learned relation establish **what the evidence belongs to**. The dividing test is whether two inscriptions can agree throughout the view and require different answers. If so, the reader must acquire more evidence or rely on a separately proved restriction of the presentation.

The consequential choice for the DAG is where to put the work of finding structure. If a mark already points to its enclosing expression, there is no opportunity to discover a reusable way to trace a boundary. If every glance requires building a symbolic description of the whole page, that construction can become everyone's most valuable prerequisite by accident. I would optimize over readers of the same visible sheet and let the traces decide whether, for example, following a guide is worth teaching separately.

This is a proposed class of instruments for the [brief](../open/I4a-open-ended-visual-syntax-rethink.md). The perceptual thresholds and costs below are modeling inputs. None is a measured law of vision.

## 1. Diagnosis

[H1 §§1–4, 6](H1-weak-constraint-relational-language.md) gets three important things right.

* Public occurrences are opaque and distinct from private terms. A flat public path can already have both directions and both ends as entries. Reading a label leaves the path intact. Even a private immutable tree shares subterms. Projecting a field need not copy anything.
* A relation, the directions in which its boxes can propagate, and success within caps are three different claims. A unique answer can still leave a reader stuck. This distinction is essential for ambiguous layouts.
* Exact projection through local inference, separate admission against the response condition, and separate provenance of the presentation are all needed. A perfectly sound interpreter can read a hint planted by a renderer.

The trouble is **who establishes accessibility**. Six slots bound degree. They say nothing about whether a slot crosses a page, jumps to a matching delimiter or implements a search index. Two child slots suffice to navigate a precomputed balanced index by successive bits. Conversely a single entry with successor only makes the other end expensive. A private cons spine makes extending its far end expensive if the original must survive. Those are consequences of particular representations. H1 alone implies neither cost for written strings.

Likewise H1's attention items bound simultaneous interpreter work. A thousand saved references on wires can still act like a thousand perfectly recoverable eye positions. Paying for fields and dispatches does not explain how a reader finds the corresponding marks again. Finally, a table scan is an implementation of support propagation. Its unsuccessful row tests need not be separate acts of recall.

The brief's equal-end principle makes sense under reflection of an isolated display with neutral initial attention. It fails as a universal claim about an already fixated reader, occlusion, or finding the ends of an unidentified subexpression. Symmetry does not imply constant total work. I take the distortions described in the brief as the comparison target and make no independent claims about I1.

## 2. A small visual interface

### What is given

Fix a finite alphabet of visible marks, blank, an oriented rectangular field of unit sites and a bound on its area. A site can hold one mark. A line occupies sites along its length. A gap occupies blank sites. The frame is visible. Use this class for discrete, suitably spaced inscriptions. Overlaps, faint strokes, arbitrary rotations and recognition of glyphs from light are outside the claim. Unit sites specify resolution for the analyst. The reader receives no numbers, coordinate comparisons, distances, addresses or user-defined links.

Freeze the transcription, orientation, spacing, margins and working space before learning. Require an independent check both that the sheet faithfully presents the public subject and that every visible distinction is licensed by the presentation. In particular, changing a hidden witness while holding the public presentation fixed must leave **every blank and mark** fixed. A one-site indentation can encode a verdict. Invariance under hidden changes alone also permits computing a verdict from the public question and drawing it. Audit the rendering rule against the allowed notation itself, including which choices it makes among equivalent spellings. Without such a contract there is no general test for innocent whitespace.

### What can be attended

A world $s=(D,f_1,\ldots,f_b)$ consists of the sheet and a fixed positive number $b$ of focus positions, each on the sheet or parked. Start all parked. Only one position is inspected or changed by an elementary action. The following is one concrete profile, with $q=3$ as an illustrative bound. Fix $q$ small independently of sheet size.

| Action | Exact rule |
|---|---|
| Orient | Place a chosen focus at the first occupied site in one of four row sweeps, choosing vertical and horizontal signs independently. Park on empty. Inspect the entire sheet in the chosen order, retaining only the first hit. Also allow direct placement at a specified frame corner. |
| Look | Read the mark or blank at a focus. Parked gives a distinct idle result. |
| Glance | Inspect the centered $3\times3$ window clipped to the field. Return the frame mask and, for at most $q$ occupied sites, their relative places and marks. Above $q$ return only the frame mask and a crowding flag. |
| Track | Move one site in a named cardinal direction. A blocked step reports the frame and stays put. A step touching blank requires a deliberate alignment action in addition to the movement. |
| Coordinate attention | Copy one focus into another, park one, or test coincidence of two active foci. No comparison of distant rows or columns. |
| Write | Place one specified mark at a focused blank site. Report occupied and leave the sheet unchanged on collision. |

The glance is centered on the tracker, including when it rests on blank. For actions requiring an active argument, idle takes priority and leaves the world unchanged. Copy permits a parked source. Return success for changes without another indicated result. Glance can stream its bounded result in fixed window order with unused slots explicitly empty. Charge the full window even on overflow. Fix a finite coding using small products and tags, with decomposition by ordinary boxes. There is no alphabet of arbitrary learned patches. A crowded glance cannot name even three preferred objects. A subsequent focused look can isolate one. All these results concern the **current** ink.

Orientation is a conservative way to model the advantage of seeing an outer silhouette. One attentional choice includes a paid perceptual sweep. On a single line either extreme costs exactly the same. There is no instruction for “the extreme of this constituent.” A constant-time version would need a physical assumption such as a fixed-size field with parallel detectors, or an explicitly maintained index. Do not infer either from symmetry. Frame corners and local motion alone suffice to visit every site, including on an empty sheet.

The alignment convention deliberately models **the cost of maintaining precision**, not a probability of error. Along continuous ink a reader can track cheaply. Across $g$ intervening blanks a straight traversal must repeatedly re-establish position. A reader may instead detour along a guide, write intermediate marks where allowed, or search again from a landmark. Dense unrelated ink can also support cheap movement. It cannot certify which route to take. If an experiment requires actual loss of alignment, this deterministic idealization is too weak. It guarantees exact short corrections for a price. A free exact ray through arbitrary gaps would erase the distinction entirely.

Local views can show opposite sides of a stroke, a short aligned pair or a small enclosure. Global inside is a different proposition. For example, define outside by a four-neighbor blank path to the frame. Opening one remote site of a surrounding loop can change that proposition while leaving the local view unchanged. Tracing, searching or exploiting a proved format promise is real work. Deeper nesting creates more boundaries to cross and potentially more open associations to record. Depth by itself need not make reading one exposed mark harder.

### Why this geometry

Incidence alone survives transformations that can stretch a tiny gap into a vast one. Even a planar embedding with cyclic orders can preserve every adjacency while spreading a drawing apart. Neither supplies a scale for crowding or drift. A scene graph with preselected objects and containment edges goes too far in the other direction. It can settle the remote opening example at the first look. The useful structure here is oriented neighborhood, separation at a fixed resolution and persistent occupancy. A rectangular field is a simple realization with unusually easy auditing. Its biases include axis preference, sensitivity to spacing and a cost for empty margins. These must be held fixed in comparisons or explicitly varied as part of the research question.

## 3. Making the restrictions real

### One physical history, relational reasoning about it

Use the pure H1 fragment on atoms, enums and private trees. For this interface the sole public input is an initial world. No parallel public occurrence channel, reference leaves, address literals or world-valued answers. Give each action $a$ the ordinary mathematical graph

$$
V_a(s,u,v,s') \iff (v,s')=\delta_a(s,u),
$$

where $u$ contains the finite controls and any mark being written, and $v$ is the observation. The table above defines total transitions on well-typed worlds. Results such as occupied and crowded are positive observations. Failure to finish a search is never an observation.

Thread one **linear** world pair through an effectful definition. In every arm, its input, successive fresh intermediate worlds and output form one syntactically ordered path through all visual actions and effectful calls. Permit an empty path by identity. Each intermediate has one producer and one consumer. Apply the same check at entry, binding the initial world and existentially hiding the final one. No world guards, ordinary equality, storage in data, duplication, splitting, recursive bypass or export. A split may call only pure definitions. Private wires can cross the path freely. A selected arm expands to another path. This is a local formation check even for recursive definitions.

Operationally an action waits for the incoming token and ground controls, checks or binds its result, then passes the token. Effectful calls expand only with the token and forced guard. An empty path forwards the token. Other boxes retain H1's fair paid queue discipline within the available budget. A blocked visual action cannot be overtaken by another eye or pen action. A successful root must have finished the path as well as H1's ordinary success checks. The unique token permits a single physical sheet. Writing changes one blank in place. Old worlds are logical bound variables with no reader left, so no snapshots are needed. A correction uses fresh space. A full field confers no implicit extension. If the response requires a separate full spelling, charge its entire emission as in H1. Ink on the work surface confers no automatic output credit.

**Bidirectionality.** Grounding the physical source of an observation is essential. Binding a label cannot conjure the place where it occurs. Once observations are on wires, equality, constructor decomposition and table support operate in either direction, even with interleaved later information. For movement between two *already held* sites, a successful east step from a copy of the first followed by coincidence with the second tests exactly the converse west relation from the second. Either endpoint can generate the other with a spare focus. A stationary frame failure must be distinguished from success. A glance can be checked against a supplied pattern or supply it. Many-to-one readings need an explicit search to find preimages. Reversing a writing history is outside the promise. If bidirectionality requires a prebound observation to select an arbitrary matching position at the cost of a look, it conflicts with bounded access.

**Preservation.** Interpret effectful clauses by H1's guarded least fixed points with the two extra world arguments. In the projected root conjunction retain the binding of the current token to its world. For a ground action the local elimination is exactly

$$
\exists s'\,[V_a(s,u,v,s')\land B(s',v)]
\ \iff\ v=v_0\land B(s_0',v_0),
\qquad (v_0,s_0')=\delta_a(s,u).
$$

Here $s,u$ are fixed and all other uses of $v$ must respect the same binding. A mismatch proves emptiness. Linearity ensures that no residual conjunct can inspect the consumed world. Empty paths substitute identity. Forced unfolding preserves the relation and pure splits retain H1's closed-child argument. Induction at committed boundaries therefore gives $G_{s'}=G_s$ in H1's notation for machine states, and the same semantic intersection and shrinking binding overapproximation on the pinned answer. Meter exhaustion mid-action aborts the run without a logical conclusion. This proves no completeness, termination or correctness of the chosen entry specification. Require H1's separate universal answer and bounded-success obligations on the admitted class.

**Runtime firewall.** Fix sheet, profile, program and initial state. Pair two runs by their queue order, physical ink, focus positions, private records and meter values. Every transition, including an unsuccessful probe, uses only paired fields and fixed syntax. Allocation order extends the pairing. Induction gives identical observations, costs and stops under every change of hidden interpretation or verifier. This argument depends on excluding external callbacks, adaptive rendering and hidden initialization. It cannot replace the provenance audit in §2.

### A realizable meter

Here is a deliberately conservative serial implementation for the existence claim. It makes explicit a choice that can dominate feasibility. H1's numerical profile cannot simply be carried over.

* **Attention $A$.** Reserve $b$ physical trackers, including parked ones. Charge every other live elementary register, including a scanning head, cursor, flag, symbol, bounded counter, control state, temporary position and each suspended scope. Declare register layouts for the fixed interpreter and reject a profile below their maximum simultaneous use plus $b$. For example a glance can buffer $q$ pairs of mark and small offset, a mask, a window cursor, an overflow bit and a count. Stream or spill further values to charged storage. The sweep head is temporary and may transfer only the prescribed first hit. Programs cannot save a tracker in a data cell.
* **Space $P$.** Count peak fields for all sites including blanks, focus records, scratch, private H1 stores, queues, stacks, allocator state and complete output, including transients. Fix a word width sufficient for the declared bounds and charge multiword quantities by their actual widths. Reject overflow. Visible scratch marks persist. Reclaim private records only by the paid lifetime rules. Private records are a model of external symbolic bookkeeping, not more visual landmarks.
* **Time $T$.** For a concrete bound use unit ticks per elementary register operation, comparison, branch, field transfer and single head step, including failed and repeated work. Use fixed finite control and a serial work tape for private records. Resolve any record reference by walking from the tape origin, paying the return as well. Read program data by the same convention on a separate read-only tape. No indirect unit-time load. The visual instrument has its $b$ local heads. A window uses a bounded walk and return. Orient uses a separate serial sweep with a reset to the frame and a paid transfer of the chosen position (a fixed hardware operation restricted to this result), charging one traversal of the whole field in either direction plus fixed setup. This transfer and corner placement are the only global placements besides copying an active tracker. Implement a blank crossing by a second paid check of the endpoints. Charge initialization, all H1 machinery and emission. Fix the elementary instruction schedule before comparing implementations. This is an alternative to H1's abstract tick tariff.
* **Library $L$.** Charge the full finite H1 encoding with an extended opcode and sort directory, including every control literal, guard, helper, learned pattern, table and answer constructor. For example reserve one byte per visual opcode and one auxiliary byte for a direction or focus pair under fixed small bounds, with typed wire operands as in H1. Reject unrepresentable settings. Bind the instrument, alphabet codes and pricing rules once across the pool. Any candidate-specific decoder belongs in the image.

Thus neither the queue nor a tree of saved directions supplies a cheap lookup. A reader can build a private index by reading and recording ink. It pays to build and traverse that index and still cannot use a stored number as a focus. Serial bookkeeping is a feasibility witness, with potentially severe slowdown. Its tape travel should not be interpreted as eye travel or silently included in a claim of human calibration.

## 4. Two tests that distinguish the proposal

**A. An isolated row.** Put $n$ marks between blank margins in a one-row field of width $N$. Orient from either side and look. Both use $N$ site inspections and one focal read. With the focus retained, moving outward and writing costs one local step, its alignment check and one write, independent of $n$. A singleton gives coincident ends. On an empty field both orientations park. On a flush boundary the blocked step prevents extension there. On a cons spine with first mark at the root the opposite read takes $n-1$ tail projections and persistent append rebuilds the spine. A doubly linked H1 path with two entries can tie the reads, but the presentation must justify those entries.

There is also a genuine lower bound. Take a full one-row field and two strings differing only in the mark at site $k$, numbered from one. Every orientation lands at an end, the sweep exposes no interior labels, and writes cannot change ink. After $m$ unit tracking steps every active focus is within $m$ sites of some end, by induction including copies. A glance extends reach by at most one. Thus distinguishing the strings requires at least

$$
\max(0,\min(k-1,n-k)-1)
$$

tracking steps, even if $k$ is supplied separately. Stored symbols and private control cannot distinguish equal observation histories. This is a worst-case interior bound across growing profiles, independent of the sweep cost. It does not cover a marked target with a separate visible route.

**B. Two aligned marks.** Put $x$ above $y$ in an interior column at a known fixed separation with $g\ge1$ intervening sites. Start focused at $x$. Compare a blank gap with a continuous vertical stroke filling the gap. The direct downward route takes $g+1$ steps in both cases and respectively $g+1$ and zero extra alignment checks. With movement priced at one and alignment at two, the travel contributions are $3(g+1)$ and $g+1$ before repetition or mastery. These are route costs, not lower bounds over alternative searches. An H1 slot from $x$ to $y$ would hide the entire difference.

For a concrete reusable relation let the two observed symbols be private atoms $a,b,c$ after explicit decoding, with allowed pairs $(a,b),(b,c),(c,a)$. Reading the top as $b$ forces the bottom to $c$. Reading the bottom as $c$ forces the top to $b$ by the very same support calculation. If both are printed, check both. If the target is a designated blank, a separate action can write the forced mark there. Neither the stroke nor the table locates the target by meaning. A displaced bottom mark leaves the reader looking at blank and requires a different search or a failed format check.

## 5. What the DAG should price

Keep [H3 §§1–4](H3-coupled-mastery-dag-over-h1-h2.md)'s separation of deployment and lesson load. Change the cognitive event alphabet explicitly. Neither H3's current key validation nor its existing replay record suffices unchanged.

1. Keep ordinary nonvisual procedural events. Charge a visual dispatch once for choosing the action, then charge its actual perceptual work separately. Record inspected sites, local moves, alignment checks, focal transfers and writes in order, including failed attempts. A sweep has one selection and area-many cheap inspections. Use small positive rational prices for perceptual samples and higher prices for deliberate alignment and composition. Internal serial tape traffic contributes to deployment. An explicit procedural operation on private data still incurs its procedural event.
2. Keep a table dequeue as one retrieval attempt. For a nonempty support of size $h$, emit one evidence event per surviving row in canonical order with base weight $w_{\rm fact}/h$ each. For zero support emit a single failure event with no fact grant. Charge the entire physical scan to $T$. This prices a supported retrieval at fixed total evidence weight before repetition, preserves the identity of every practiced fact and divides familiarity credit among ambiguous supports. It assumes that the bounded table acts as one associative memory. It does **not** supply a list of alternatives to the program. Deliberately exploring alternatives requires further computation. Large diffuse supports are a potential source of underpricing. Freeze table caps and test sensitivity to this assumption.
3. Attach samples to the installing invocation and retrieval evidence to H3's scan leaf. Keep site familiarity on eligible procedural dequeues only, and fact familiarity on the matching row's evidence only. Whole-subtree grants still include all events. Extend the replay record with ordered action outcomes and sample counts by kind, or replay them from the sheet. Retain the support bitmap, including empty support. Verify against fresh execution. No charge may depend on the proposed ancestors.

For example, with unit retrieval and evidence weights, $\alpha=0$ and $\rho=1/8$, a unique hit costs $2$ cold, $9/8$ with just that fact familiar and an available slot, and $1/4$ with full scan mastery and a slot. These numbers hold for one row or 200. If two rows survive and only one is familiar, the middle cost is $2-7/16=25/16$. Ten unit deliberate acts cost ten cold. Storing and scanning the larger table still costs more. Equal recall price is a hypothesis about retrieval, not a proof that all facts are equally easy to learn.

**Exactness.** Fix traces before pricing. For event $e$ use $t_e=b_e k_e^{-\alpha}$ with rational nonnegative $b_e$ as above and ranks in the restricted exercise by site, mask and kind. The support size changes a coefficient, never a rank as a function of preparation. Keep H3's rational exponent, discount, slot budgets and maximum per-event saving. The existing subtree recurrence applies because each own offer affects disjoint events from child offers unless it covers the entire subtree, in which case it dominates them. For $M\subseteq N$ any feasible allocation under $M$ remains feasible under $N$ with weakly greater savings. Consequently

$$
C(x\mid N)\le C(x\mid M),\qquad
\max_{x\in s} C(x\mid N)\le\max_{x\in s} C(x\mid M).
$$

The new rational coefficients fit H3's exact rank-sum comparisons. Recompute each strict cover by omitting its source with the other ancestors retained. No strict decrease follows merely from seeing a guide or sharing a table. Repetition and mastery never relax a physical cap. This proves pricing compatibility for the revised trace contract. It does not show that human effort follows the selected prices.

## 6. A search that can actually be bounded

Uniform learning needs a restriction stronger than finite bytes. Separate the size of the reader from the length of the page it can traverse. Here is a constructive first search class. It requires only whole-response training tests, no supplied trajectories, parse trees or task identifiers at runtime.

Fix a small finite set of typed action and pure-box forms from the interface, a register bound, and a bound $d$ on **distinct controller states**, including helper bodies. For this first class, use only fixed finite scalar registers and no unbounded register values. A state selects one instruction with register operands and a successor, or one binary test with two successors, or halt with output. Include literal construction, finite result tests and bounded typed output construction. Count every permitted table with its contents as a separate form. Use finite register names and the fixed public alphabet. Generate only well-typed transitions. Lower reachable states to named tail calls with live registers and a linear world pair, branching by H1 guards. Require every cycle to pass a genuine guard, all arities and arm sizes to fit, and the resulting image to pass formation, progress on the corpus and all caps. A state consuming an observation may branch on that result in the next state. A loop following ink until a frame or blank thus needs constant syntax at all lengths. This class does not express every relational network.

Let $F$ bound the number of instruction forms **after** choosing operands, constants and test variants but before choosing successor states. For $i$ states there are at most $(Fi^2)^i$ labeled controllers with entry fixed. Generate by first encounter of an undefined state, introducing at most one fresh name at a time in successor order. This covers each reachable graph up to renaming by induction on that traversal. Share a partial program across all runs. Branch on its first demanded missing instruction, replaying with the actual metered semantics. Prune a fixed failing prefix only if independent of every completion. In particular, code layout, formation and timing can change at completion. The safe baseline is to complete all reachable syntax and check each exact image. Never identify states merely because they agree on current outputs. Two equal answers can leave different ink, budgets or future grants.

For $m$ occurrences and a fixed lowering convention the worst-case number of interpreter ticks for full training replays is at most

$$
mT\sum_{i=1}^{d}(Fi^2)^i
$$

plus generation, formation, whole-output testing and downstream optimization. This bound is linear in corpus size at fixed profile and controller parameters, with no enumeration of page partitions or paths of length $T$. It is exponential in description size and can be useless even at moderate $d$. A small falsifiable starting case is to enumerate straight sequences of at most four instructions from twelve fully instantiated choices, with fixed initial registers and final output convention, at most $1+12+144+1728+20736=22621$ proposals before typing. This can discover short observation routines. It cannot establish that a realistic reader fits four instructions. For loops use the state bound above, publish the actual proposal count, work limit and coverage, and report an incomplete search as such.

**A useful exact reduction.** Consider readers whose final operation maps an observed enum tuple to one answer atom through a single unknown functional table. Require that its input is ground before lookup, with no other uses of the table and no other constraints on the answer. For each candidate reader, group training occurrences by the observed tuple. Within each group intersect the sets of atoms accepted by the whole-response tests, trying every atom offline. An empty intersection rules out that reader for this class. Otherwise one choice per group gives a consistent partial function, provided the distinct keys fit the row cap. Necessity follows because identical keys force identical answers. Sufficiency for response agreement follows by substitution. With $e$ answer atoms this takes at most $me$ tests per reader, even when there are exponentially many possible tables. Singleton intersections determine the observed rows uniquely. Omit unobserved keys for this training construction. Check the encoded image, actual scheduling, caps and any broader admission claim separately. Choosing one of several admissible tables gives no optimization guarantee over the others.

For wider search, mine bounded connected fragments of successful or partial traces by H1 §6's typed boundary rule, preserving world order and exposing both ends of any contiguous visual segment. Reuse only after replay. Bound fragment size, proposals and total work explicitly. This is a proposal method without a completeness claim. Freeze and independently replay the entire successful pool on all training occurrences before H3. Hold independent evaluation outside every choice. An optimality certificate concerns the verified pool and lesson catalogue only.

**Obstruction.** Even an instrument that reads a bounded binary inscription perfectly cannot infer an arbitrary unseen output bit. Two admissible rules can agree on every observed inscription and differ there. More sharply, on $r$ distinguishable inputs with independent binary targets, any fixed-length description family realizing all assignments needs at least $r$ bits by counting. With an opaque whole-response equality test for a single unknown $r$-bit spelling, every failed query can exclude just one spelling. In the worst case identifying it takes at least $2^r-1$ queries even with unlimited visual ability. This last bound assumes black-box tests and all spellings realizable. It says nothing comparable about structured rules with informative evidence. A universal promise of efficient exact synthesis from the stipulated tests would therefore be false.

## 7. Decision boundary

I would advance the bounded visual interface to a comparison of learned readers. Hold the public relation fixed and vary reflection, spacing, grouping and guide continuity through independently licensed renderings. Demand the same correct answers in both supported directions, audit the actual visual paths and caps, and compare the hardest exercises and strict cover margins under declared prices. In particular, check whether a supposed alignment skill still buys anything when a reader can simply reorient from another edge. If the sweep dominates every lesson or the winning graph depends only on blank margins, the cost model has failed its intended use even if preservation holds.

The strongest claim here is conditional. A fixed local instrument with paid global orientation can give symmetric ends, persistent extension, bounded recognition and genuinely spatial work while keeping exact relational inference and monotone lesson prices. For small fixed readers, the proposal count is independent of page length. Per-run cost still depends on the clock bound. The scale at which useful readers can be learned, the validity of the perceptual prices and the quality of the resulting mastery order remain empirical questions. No implementation or measured learning result is claimed.
