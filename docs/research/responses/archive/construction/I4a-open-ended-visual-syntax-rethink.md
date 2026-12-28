**Settled I4a research baseline (Rev 3, audited by orchestrator & fresh adversarial reviewer)**

# I4a. Revision 3 — What can a glance establish?

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Recommendation.** Give the reader a persistent two-dimensional sheet, a few movable points of attention and a small, exact vocabulary of observations. Let a glance establish **local spatial evidence**. Let a learned relation establish **what the evidence belongs to**. The dividing test is whether two inscriptions can agree throughout the view and require different answers. If so, the reader must acquire more evidence or rely on a separately proved restriction of the presentation.

The consequential choice for the DAG is where to put the work of finding structure. If a mark already points to its enclosing expression, there is no opportunity to discover a reusable way to trace a boundary. If every glance requires building a symbolic description of the whole page, that construction can become everyone's most valuable prerequisite by accident. I would optimize over readers of the same visible sheet and let the traces decide whether, for example, following a guide is worth teaching separately.

This is a proposed class of instruments for the [brief](../briefs/I4a-open-ended-visual-syntax-rethink.md). The perceptual thresholds and costs below are modeling inputs. None is a measured law of vision.

## 1. Diagnosis

[H1 §§1–4, 6](H1-weak-constraint-relational-language.md) gets three important things right.

* Public occurrences are opaque and distinct from private terms. A flat public path can already have both directions and both ends as entries. Reading a label leaves the path intact. Even a private immutable tree shares subterms. Projecting a field need not copy anything.
* A relation, the directions in which its boxes can propagate, and success within caps are three different claims. A unique answer can still leave a reader stuck. This distinction is essential for ambiguous layouts.
* Exact projection through local inference, separate admission against the response condition, and separate provenance of the presentation are all needed. A perfectly sound interpreter can read a hint planted by a renderer.

The trouble is **who establishes accessibility**. Six slots bound degree. They say nothing about whether a slot crosses a page, jumps to a matching delimiter or implements a search index. Two child slots suffice to navigate a precomputed balanced index by successive bits. Conversely a single entry with successor only makes the other end expensive. A private cons spine makes extending its far end expensive if the original must survive. Those are consequences of particular representations. H1 alone implies neither cost for written strings.

Likewise H1's attention items bound simultaneous interpreter work. A thousand saved references on wires can still act like a thousand perfectly recoverable eye positions. Paying for fields and dispatches does not explain how a reader finds the corresponding marks again. Finally, a table scan is an implementation of support propagation. Its unsuccessful row tests need not be separate acts of recall.

The brief's equal-end principle makes sense under reflection of an isolated display with neutral initial attention. It fails as a universal claim about an already fixated reader, occlusion, or finding the ends of an unidentified subexpression. Symmetry does not imply constant total work. [I1 §§1–3](I1-external-paper-focus-and-cognitive-semantics.md) already solves a stronger problem for a **given word**. Both boundaries are supplied, and two extensions can coexist without invalidating earlier foci. Keep that model when those boundaries and persistent alternatives are justified. A sheet can contain several plausible lines, and a pen changes what other eyes see. Here the reader has to find the line, and keeping two spellings requires space for both.

## 2. A small visual interface

### What is given

Fix a finite alphabet of visible marks, blank, an oriented rectangular field of unit sites and a bound on its area. A site can hold one mark. A line occupies sites along its length. A gap occupies blank sites. The frame is visible. Use this class for discrete, suitably spaced inscriptions. Overlaps, faint strokes, arbitrary rotations and recognition of glyphs from light are outside the claim. Unit sites specify resolution for the analyst. The reader receives no numbers, coordinate comparisons, distances, addresses or user-defined links.

Freeze the transcription, orientation, spacing, margins and working space before learning. Require an independent check both that the sheet faithfully presents the public subject and that every visible distinction is licensed by the presentation. In particular, changing a hidden witness while holding the public presentation fixed must leave **every blank and mark** fixed. A one-site indentation can encode a verdict. Invariance under hidden changes alone also permits computing a verdict from the public question and drawing it. Audit the rendering rule against the allowed notation itself, including which choices it makes among equivalent spellings. Without such a contract there is no general test for innocent whitespace.

### What can be attended

A world $s=(D,f_1,\ldots,f_b)$ consists of the current field and $1\le b\le 4$ trackers, initially parked. An active tracker holds one site. Fix the following instrument across candidates. The small concrete alphabet makes the layout and search counts below reproducible. Its letters have no built-in relations.

* `Ink` has ordinals in order `a, b, c, horizontal, vertical, blank, idle, frame, hidden`. Only the first six occur on paper. The two strokes are visibly distinct marks with horizontal and vertical axes. `Status` is `ok, idle, frame, occupied, yes, no`. `View` is `clear, crowded, idle`.
* Each visual box has ports **incoming world, outgoing world, then the data ports below in order**. Tracker choices, corners and directions are static instruction fields. A parked argument yields idle without effect for Look, Track, Write, coincidence and Glance. A Write still waits for its data operand. Only an actual mark is legal to write. For a total graph on Ink, give other arguments the distinct Status `invalid` appended after `no`, with idle taking precedence.

| Action | Data ports and transition |
|---|---|
| Orient | One Boolean result. Start at a named corner along either inward axis. Probe that boundary line from the corner through the first occupied site inclusive, or through the opposite edge. Transfer the tracker to the hit and return true, or park and return false. |
| Corner | One Status. Place at a chosen corner and return ok. |
| Look | One Ink. Return the site content. |
| Glance | One View followed by five Ink results in order center, north, east, south, west. Use the rule below. |
| Track | One Status. Move one site along a chosen cardinal direction and return ok. On blockage stay and return frame. |
| Copy, Park, Coincide | One Status. Copy the source position including parked, or park the destination, returning ok. Coincide returns yes or no on two active positions. |
| Write | Ink input then Status. Fill a blank and return ok. An occupied destination stays unchanged and returns occupied. |

For Glance, a parked tracker gives idle and five idle fields. Otherwise read the whole cross, using frame outside. Let $n$ count marks among the five. Return crowded if $n>3$ **or** the center is marked and both neighbors on either axis are marked. On crowding replace every in-field result, including blanks, by hidden. Otherwise return clear and the actual five fields. This uses exactly eight ports with no packed pattern identifier. Every output may be tested separately or bound in the same firing.

In a full horizontal string of length $n\ge 3$, exactly $n-2$ centers crowd. The two ends give the center and its inward neighbor. In a row of pairs separated by single blanks every mark has a clear view. A glance at the first member reads both. For example, the middle of `abc` yields crowded, hidden, frame, hidden, frame, hidden on a one-row sheet. In `ab c` the same center yields clear, b, frame, blank, frame, a. A deliberate reader can always isolate one mark by Look. Grouping affects the availability of simultaneous evidence, with no mandatory surcharge on a strategy that reads only one at a time.

Orient uses the visible frame as its guide. Unrelated rows cost nothing. Near-side blanks **on that ray** cost samples, and intervening ink stops the search even when irrelevant. An interior line requires local acquisition. Equal ends hold for a flush line or equal margins, and reflection swaps the two costs for arbitrary margins. Even an empty sheet is traversable from a corner.

For Track, count a successful edge as guided exactly when at least one endpoint is a stroke parallel to travel. Every other successful step requires a deliberate registration check, including motion through solid lettering. A real parallel stroke helps even if it belongs to something else. Deciding relevance would require an oracle. The model guarantees exact unit corrections for a price, with no primitive for comparing the alignment of distant marks. This is a **registered lattice** hypothesis. Sheets that collapse to the same cells are indistinguishable by induction on the actions. A task depending on subcell alignment therefore fails admission. Long unguided motion costs repeated corrections, but there is no stochastic drift or claim of faithful behavior below the selected scale.

Local views can show opposite sides of a stroke or a short aligned pair. The cross alone cannot decide general enclosure. For example, define outside by a four-neighbor blank path to the frame. Opening one remote site of a surrounding loop can change that proposition while leaving the local view unchanged. Tracing, searching or exploiting a proved format promise is real work. Deeper nesting creates more boundaries to cross and potentially more open associations to record. Depth by itself need not make reading one exposed mark harder.

### Why this geometry

Incidence alone survives transformations that can stretch a tiny gap into a vast one. Even a planar embedding with cyclic orders can preserve every adjacency while spreading a drawing apart. Neither supplies a scale for crowding or drift. A scene graph with preselected objects and containment edges goes too far in the other direction. It can settle the remote opening example at the first look. The useful structure here is oriented neighborhood, separation at a fixed resolution and persistent occupancy. A rectangular field is a simple realization with unusually easy auditing. Its biases include axis preference, sensitivity to spacing and a cost for empty margins. These must be held fixed in comparisons or explicitly varied as part of the research question.

## 3. Making the restrictions real

### One physical history, relational reasoning about it

Use H1 on finite enums with literals, equality, tables and guarded calls. For this interface the sole public input is an initial world. No parallel public occurrence channel, reference leaves, address literals or world-valued answers. Give each action $a$ the ordinary mathematical graph

$$
V_a(s,u,v,s') \iff (v,s')=\delta_a(s,u),
$$

where $u$ contains the finite controls and any mark being written, and $v$ is the observation. The table above defines total transitions on well-typed worlds. Results such as occupied and crowded are positive observations. Failure to finish a search is never an observation.

Thread one **linear** world pair through an effectful definition. In every arm, its input, successive fresh intermediate worlds and output form one syntactically ordered path through all visual actions and effectful calls. Permit an empty path by identity. Each intermediate has one producer and one consumer. Apply the same check at entry, binding the initial world and existentially hiding the final one. No world guards, ordinary equality, storage in data, duplication, splitting, recursive bypass or export. Private wires can cross the path freely. A selected arm expands to another path. This is a local formation check even for recursive definitions.

Count bit $i$ from zero at the first port. Snapshot the ground mask **before** every dequeue, including every wake. The sole live world is a token on one cell. An output world starts unknown, and a consumed token cannot wake a second reader. Effectful heads use both world ports first, including entry, then ordinary wires. Mask the head at invocation, before substitution. Forwarding an empty path means identifying its endpoints at expansion, transferring readiness and waking waiting uses once. In the concrete profile below each effectful arm has a nonempty path, so no such identification is needed.

Operationally an action waits for the incoming token and ground controls, checks or binds its result, then passes the token. Sleep retains the linked box and emits only the attempt. On enable, complete the observation, check data in order, retire on success and publish refinements to waiting boxes in port order, outgoing token first. Use H1's deduplicated FIFO, including initial installs in body order and no requeue of a retiring box. A mismatch stops at clash. The sheet need never be rolled back since there are no speculative physical branches. Effectful calls expand only with the token and forced guard. An empty path forwards the token. Other boxes retain H1's fair paid queue discipline within the available budget. A blocked visual action cannot be overtaken by another eye or pen action. A successful root must have finished the path as well as H1's ordinary success checks. The unique token permits a single physical sheet. Writing changes one blank in place. Old worlds are logical bound variables with no reader left, so no snapshots are needed. A correction uses fresh space. A full field confers no implicit extension. If the response requires a separate full spelling, charge its entire emission as in H1. Ink on the work surface confers no automatic output credit.

**Bidirectionality.** Grounding the physical source of an observation is essential. Binding a label cannot conjure the place where it occurs. Once observations are on wires, equality and table support operate in either direction, even with interleaved later information. For movement between two *already held* sites, a successful east step from a copy of the first followed by coincidence with the second tests exactly the converse west relation from the second. Either endpoint can generate the other with a spare focus. A stationary frame failure must be distinguished from success. A glance can be checked against a supplied pattern or supply it. Many-to-one readings need an explicit search to find preimages. Reversing a writing history is outside the promise. If bidirectionality requires a prebound observation to select an arbitrary matching position at the cost of a look, it conflicts with bounded access.

**Preservation.** Interpret effectful clauses by H1's guarded least fixed points with the two extra world arguments. In the projected root conjunction retain the binding of the current token to its world. For a ground action the local elimination is exactly

$$
\exists s'\,[V_a(s,u,v,s')\land B(s',v)]
\ \iff\ v=v_0\land B(s_0',v_0),
\qquad (v_0,s_0')=\delta_a(s,u).
$$

Here $s,u$ are fixed and all other uses of $v$ must respect the same binding. A mismatch proves emptiness. Linearity ensures that no residual conjunct can inspect the consumed world. Empty paths substitute identity. Forced unfolding preserves the relation, and each pure refinement is H1’s local consequence or equivalence. Induction at committed boundaries therefore gives $G_{s'}=G_s$ in H1's notation for machine states, and the same semantic intersection and shrinking binding overapproximation on the pinned answer. Meter exhaustion mid-action aborts the run without a logical conclusion. This proves no completeness, termination or correctness of the chosen entry specification. Require H1's separate universal answer and bounded-success obligations on the admitted class.

**Runtime firewall.** Fix sheet, profile, program and initial state. Pair two runs by their queue order, physical ink, focus positions, private records and meter values. Every transition, including an unsuccessful probe, uses only paired fields and fixed syntax. Allocation order extends the pairing. Induction gives identical observations, costs and stops under every change of hidden interpretation or verifier. This argument depends on excluding external callbacks, adaptive rendering and hidden initialization. It cannot replace the provenance audit in §2.

### Deployment profile

Adopt [H1 §4](H1-weak-constraint-relational-language.md)'s **local record tariff** and byte packing with the following explicit changes. The fixed interpreter may follow its own queue, incidence, field and code handles. It cannot turn program data into addresses. This is a bounded machine with local wiring, an explicit hardware assumption. All data-dependent searches pay for each visited item. The clock excludes the incidental distance between two private records on a particular tape. It still includes every installation, wake, lookup, scan and reclamation, so a large table can lose on deployment alone.

* **Attention $A$.** Reserve $b$ trackers, one temporary ray head and eight working items even when idle. The eight are a box cursor, two iteration cursors, two values, a flag, a counter and a phase. Stream table columns and visual offsets through these, keeping the bounded result on paper. No split stack or private trees in this profile.
* **Paper $P$.** Count 64-bit fields. Reserve the full field of $N$ sites, $b$ tracker fields, one output field and a fixed 64-field controller block. Its four banks of 16 hold registers and meters including the ray head, queue and allocator roots with interface pins, substitutions or guard scratch in successive phases, and local results including table first row plus disagreement bits or the five Glance samples. Restrict each arm to 16 wires including formals, one substitution field each. Use one tagged field per value or position. The World cell holds readiness only. Require all indices, counters and coordinates to fit the fixed widths, rejecting overflow. Add peak simultaneous H1 records at eight fields per cell, twelve per box and eight per port, including duplicates. Use H1's block allocator. Keep a replacing call and its operands through the entire installation, then reclaim it. Pin the three entry cells to final disposal. Use one enum answer. Offline traces are write-only to an external verifier, inaccessible during execution.
* **Library $L$.** Count bits. In the H1 layout use predefined sorts 0 through 4 for World, Ink, Bool, Status and View. Private enums start at 5. Retain H1 opcodes 0, 1, 6 and 7 for equality, literal, table and call. Reject other H1 opcodes. Use visual opcodes 9 through 17 in the action order above, counting Copy, Park and Coincide separately. Auxiliary byte bits 0–1 select the first tracker, 2–3 the second for a pair, 4–5 the direction (north, east, south, west), 6–7 the corner (NW, NE, SE, SW). Copy takes source first. Require zero unused bits and reject invalid choices. Require a nonempty path in each effectful arm. The predefined instrument is common, with no candidate-specific vocabulary outside the image.
* **Time $T$.** Start with $N$ ticks to load the cells and $b$ to park the trackers. The fixed controller reset is included in the first load. Apply H1's tariff including alias tests and inverse visits. One World cell costs the same as one enum cell. A token consumption needs no wake. Charge ordinary install, dispatch and retirement for the entry sentinel, with ordinary guard selection. Emit the answer for 24 ticks and reclaim all cells. No separate physical row discount. Count the following additional units at one tick **each**, in listed order, only for enabled operations. Each unit includes its local decision and bounded cursor update.

| Operation | Additional ordered units |
|---|---|
| Orient | One SET at the chosen corner, one SAMPLE per site, one STEP between successive probes, one TRANSFER including park on miss. A ray visiting $j$ sites costs $2j+1$ ticks. The head is then released. |
| Corner, Copy, Park | One TRANSFER. |
| Look, Coincide | One SAMPLE. |
| Glance | Five SAMPLEs in port order, including frame tests. The fixed local stencil includes classification on the fifth. |
| Track | Two SAMPLEs for origin and destination including frame. On success add ALIGN if unguided, then STEP. |
| Write | One SAMPLE for valid ink, then one DEPOSIT on success. |

Idle or invalid results have no extra units. These are the only placements and transfers. In particular a ray cannot start at an arbitrary stored location. Physical access to the cross assumes fixed local detectors. For a box of arity $r$ the ordinary fees are unchanged whether or not attention was active.

## 4. What spatial work remains?

**An isolated row.** Between equal margins of $g$ blanks, either Orient to the first mark takes $2g+3$ extra ticks. A retained end supports outward Track and Write at a blank for a fixed charge independent of length. A flush end blocks that extension. On a cons spine the far end takes $n-1$ projections and persistent append rebuilds the spine. Two justified H1 entries or a supplied I1 word already solve the boundary read.

On a full single row, consider two strings differing only at site $k$ from the left, with both alternatives ordinary letters. Orient and Corner land at ends, and writes cannot change marks. After $m$ Track steps all active trackers lie within $m$ steps of some end, including after copies. Local observations reach at most one step farther. Distinguishing the two strings therefore takes at least

$$
\max(0,\min(k-1,n-k)-1)
$$

Track steps, even if $k$ is known privately. Neither controller memory nor the orientation tariff affects the proof.

**Across a gap.** Between two letters with $g\ge1$ intervening sites in their column, a direct descent takes $g+1$ steps. Each step samples twice and moves once. Blank space, letters and transverse strokes all require $g+1$ additional ALIGNs. A column of vertical strokes requires zero. This is a cost comparison for those routes. A detour, a different starting point or writing guides can change the best route. A supplied H1 link could obscure the whole difference.

## 5. Preparation requires evidence

Use [I1 §5](I1-external-paper-focus-and-cognitive-semantics.md)'s support charge. Separate **practicing a decision procedure** from **retrieving a particular fact**, including under a mastered enclosing procedure. Otherwise two runs with identical structural descriptions can silently transfer every nested lookup.

1. Price each dequeue once at one, including ENTRY, attempts that sleep, wakes and clashes. Use ENTRY for the sentinel and the opcode name otherwise. Each attached unit name is a separate rank kind. Attach §3's ordered units immediately after the visual attempt at the same site, owner and pre-mask. ALIGN and DEPOSIT cost one each, other units $1/8$. Keep H3's site exposure on non-table body attempts, including a sleep, with savings of $(1-\rho)t_e/2$ on those attempts. Half savings on an attached unit require actual exposure to the triple (canonical site, owner depth, attached unit kind). A blocked Track cannot teach ALIGN, and a Write to an occupied site cannot teach DEPOSIT. No sentinel familiarity.
2. A TABLE attempt and one ROW per surviving row in sorted order form a single scan leaf. Each costs one before repetition. With $h$ survivors after alias filtering the cold cost at $\alpha=0$ is $1+h$. Empty support clashes. **Only a nonzero mask with exactly one survivor** qualifies. A qualifying scan contributes its canonical table and row as a fact. Only qualifying scans at lesson roots grant scan automaticity, keyed by table, mask **and row**. Union facts over all qualifying scans in the exercises, including wakes. A fully supplied successful tuple is a check of that one fact.
3. Separate the pricing forest into the invocation tree of non-table events and individual scan leaves. Keep every scan in all enclosing exercises and structural profiles. Add to each H3 procedural description the finite set of (canonical site, attached unit kind) pairs actually executed in the entire invocation subtree. For Orient(NW,E) → Track(E) → Look, only `a..` reaches ALIGN at the Track site, so `..a` and `a..` have distinct descriptions. An exact match ensures the granting lesson root exercised every target unit kind at its site, even if counts differ. The grant covers every non-table event in the subtree. It never covers scans. A scan uses its own local table-mode slot, even inside an automatic invocation. A qualifying target with the exact scan grant saves $(1-\rho)t_e$ on both request and row, or with just the fact saves this amount on the row alone. Other scans have no discount offers. Thus no invocation grant, site match or mode coincidence can pay for an unpracticed row. This explicitly changes [H3 §§2–4](H3-coupled-mastery-dag-over-h1-h2.md)'s coverage and certificate rules.

**Bound on transfer.** From any collection of exercises the number of distinct fact grants is at most the number of qualifying attempts. Each maps to a singleton, and every discounted scan needs its own row in that union. A thousand repetitions at mask zero contribute the empty set, even with aliases or a singleton table. A 200-survivor request costs 201 before discounts and confers no grants. A lesson consisting entirely of such scans has empty offers everywhere. It cannot pass any outgoing strict-cover test. A caller may still teach genuine procedural work and a later informed wake may teach its one fact. The bound is on distinct row evidence, irrespective of rank, price and number of future uses. It does not certify that an input cue is pedagogically useful.

**Exact pricing.** Retain H3's catalogue, the extended procedural descriptions above, caps per local mode, root-only description grants, and maximum saving per event. Record each dequeue's site, owner and mask, TABLE match bitmap and visual enabled flag, outcome and ordered unit kinds, all checked by fresh execution. This recovers both qualification and occurrence order. Restrict to each exercise before ranking from one by (site, mask, kind). Set $t_e=w_e k_e^{-\alpha}$ with rational $0\le\alpha<1$, $0<\rho\le1$. Use H3's exact rank arithmetic. Recompute the budget-vector recurrence on the procedural tree, then combine the separate scan offers under their table budgets. The event sets are disjoint, and a whole invocation saves the maximum $(1-\rho)t_e$ on each covered event, so no nested procedural offer can improve it. Induction on this forest gives the exact maximum. For $M\subseteq N$, every allocation feasible under $M$ is still feasible under $N$ with weakly greater savings. In particular qualification is trace-fixed. Hence

$$
C(x\mid N)\le C(x\mid M),\qquad
L_v(N)=\max_{x\in v}C(x\mid N)\le L_v(M).
$$

For each cover omit only its source from the target's full ancestor set and require a strict rise in this maximum. A lower price never relaxes a physical cap.

## 6. Learning paths that branch

Consider a finite class of **readers**, measured separately from the relations applied to what they read. One tracker, no writes. Begin with any of the eight Orients. A zero-state reader returns Look. Otherwise start in state 1 of one or two states. Test the current Look against one atom chosen from the six possible site contents, shared across states. The two outcomes in each state independently choose either return the current Ink or Track in any cardinal direction and enter any state. A blocked step stays put. Parked Look is idle and follows the unequal branch. No training label chooses the start, test, direction or stop.

Generate the ordered transition arrays first, omitting syntactically unreachable states and arrays without a return. This loses no successful reader up to trimming. For one state there are $5^2-4^2=9$ arrays per start and test. For two there are $9^4$ raw arrays. Subtract $5^2 9^2$ with no edge from 1 to 2 and $8^4$ with no return. Add back $4^2 8^2$ in the intersection. Thus the complete enumeration, counting syntactic duplicates of behavior, has

$$
8+8\cdot6\cdot9+8\cdot6\cdot1464=70{,}712
$$

proposals. At a fixed size this counts **all** successors and tests allowed here. The count excludes Glance, Write, multiple trackers, arbitrary helper discovery and general guarded H1 libraries.

For instance choose the top row from the left, test blank, advance east in state 1 on ink, turn south into state 2 on blank, then advance south on blank and return on ink. On every finite sheet with a nonempty first top run followed by a blank and a mark somewhere below that blank, this returns the first such mark. The number of sites to the first blank decreases by one until the turn, and then the distance to the first mark decreases by one until return. Neither run length is bounded by the syntax. With no mark below, the bottom self-loop fails. The reader thus learns from a class containing genuine two-dimensional searches, with progress hypotheses that can be falsified.

**Lowering and work.** Put Orient then Look in entry, then call the first guarded definition with the world pair, observed Ink and result. Each definition has the chosen atom arm then else. A motion arm installs Track, Look and the next guarded call in that order with fresh intermediate worlds and status. A return arm performs Look into the result again to finish the nonempty path, paying for it. No intervening write or motion can change the value. Omit unreachable definitions. Every cycle passes a guard. Each run uses only the one current world and H1's paid cells. The finite semantic walk repeats or stops within $2(N+1)$ distinct state-position pairs, counting parked. Repeating a pair forces an infinite walk because the sheet is fixed. Rejecting such cycles is sound. For $m$ training sheets of area at most $N$, at most $70{,}712m(2N+3)$ state visits suffice for this functional screen, plus at most $N$ initial probes per reader per sheet. A final exact metered replay costs at most $70{,}712mT$ ticks for one image per reader, excluding generation, formation, whole-response tests and DAG selection. These are work bounds, not measured throughput.

For a terminal unknown functional table with ground reader result as key, one atom as answer and no other uses, try every answer offline and intersect accepted sets within each observed key. Empty intersection proves inconsistency. Otherwise one row per distinct key suffices for response agreement if the table fits, by substitution. This takes at most $me$ tests per reader for $e$ answer atoms. A unique intersection at each key fixes the observed rows. For ambiguous intersections, one deterministic choice gives a proposal only. Enumerating every assignment multiplies the replay bound by the product of the intersection sizes. Unobserved keys are unconstrained. The reasoning works also when the table is installed early but has no other influence on the reader. Verify actual FIFO progress separately.

This is a restricted proposal source for the [H1 §6](H1-weak-constraint-relational-language.md) interface to H2. Canonicalize reachable typed syntax, share identical readers by calls with the linear world boundary exposed, and replay after every change of wiring, factoring or mode. Count additional combinations separately. Use [I1 §6](I1-external-paper-focus-and-cognitive-semantics.md)'s distinction between coverage of atomic facts and structural generalization. Admit only full verified images on all training occurrences, freeze the pool before H3 and keep independent evaluation out of every choice. No claim of efficient general synthesis, calibrated perception or implemented search follows.

## 7. Complete abstract run and prerequisite decision

**Obligation and fitting.** Use a single required task $V$ with three equally listed one-row prompts, each once. A dot denotes one blank.

| Sheet | Required single Ink |
|---|---|
| `.aba.` | b |
| `.bba.` | c |
| `.cba.` | a |

Take the zero-state reader starting NW east. Grouping the three singleton response sets by first hit gives $F=\{(a,b),(b,c),(c,a)\}$ in sorted order. This is also a testable hypothesis on all one-row sheets whose first ink is a letter. The first-hit rule and a unique row prove the response on that family if the specification is the indicated cyclic successor of the first letter. Only the three displayed prompts enter the price. The inverse lookup with the second column given as c forces b in the first by the same support rule. Both bound checks reject a wrong pair. This claims neither inference of a unique general law from three examples nor inverse location of a mark.

**Image.** Use a singleton verified pool to isolate the effect of preparation. Entry has head $(s,o,y)$ of sorts World, World, Ink, with $s$ ready, $o$ hidden and $y$ the pinned answer. The sole true arm installs in this order

$$
F(x,y),\quad \mathrm{Orient}_{\mathrm{NW},E}(s,t,z),\quad
\mathrm{Look}(t,o,x).
$$

Here $z$ is Boolean. Formal indices are $0,1,2$, then locals $x,t,z$ are $3,4,5$. Use tracker zero. With no private declarations, one table and one definition, header and directory cost $4+4$ bytes. The table at offset 8 costs $1+2+1+3=7$ bytes. The definition at offset 15 has five bytes through arm count, five for the arm header and $\lceil(3\cdot16+8\cdot5)/8\rceil=11$ for boxes. Thus $L=36$ bytes or 288 bits. All signatures and wires fit. This order deliberately exercises the potentially dangerous early request.

**FIFO replay.** The entry sentinel at mask 1 selects the arm. TABLE at mask 0 sees bitmap 111, no column unanimous. It stays linked without enqueuing itself. Orient at mask 1 visits blank then the first letter, publishing $t$ and true. Look is already queued. Look at mask 1 publishes $o$ and $x$, waking TABLE once. TABLE at mask 1 sees respectively bitmap 001, 010 or 100 (row zero on the right), binds $y$ and retires. All boxes have retired and the world path has finished. Each response is ground and accepted.

**Resources.** Use limits $(A,P,T,L)=(10,256,1200,320)$ in items, fields, ticks and bits. With one tracker the reserve is $A=10$. The peak occurs with the entry still present and the three boxes installed. Six cells, four boxes and eleven ports give

$$
P=5+1+1+64+6\cdot8+4\cdot12+11\cdot8=255.
$$

No larger transient occurs. For arity $r$, install including alias tests costs $20+16r+r(r-1)$, dispatch $16+8r$, retirement $16+12r$. Here is the entire clock on each prompt.

| Work | Ticks |
|---|---:|
| Load and park | $5+1=6$ |
| Six cell allocations and six releases | $12\cdot16=192$ |
| Entry, Orient and Look, each installed, dequeued and retired once | $3(74+40+52)=498$ |
| One true guard | $8$ |
| TABLE, one install, two dequeues, one retirement | $54+64+40=158$ |
| Six physical row probes | $6(4+16\cdot2)=216$ |
| Inverse visits on $t$ and $x$, including the queued test | $2\cdot12=24$ |
| Orient SET, SAMPLE, STEP, SAMPLE, TRANSFER and Look SAMPLE | $6$ |
| Emit one atom | $24$ |
| **Total** | **1,132** |

**Lessons and covers.** Use $\alpha=0$, $\rho=1/8$, one slot per local mode and §5 weights. With no recursion there are no cuts. Besides $V$ the catalogue contains the table-mode lessons $Z$ for mask 0 and $U$ for mask 1. Each has three scan exercises. Cold maxima are $L_Z=4$ and $L_U=2$. The three task runs tie at

$$
L_V(\varnothing)=1+4+(1+5/8)+(1+1/8)+2=39/4.
$$

$Z$ teaches no facts or automatic scans. $U$ includes three separately cued retrievals and grants each exact row in mode 1. Applying one such grant per task exercise changes the final two units to $1/4$. A matching fact alone from another mode would give $9/8$. Hence

$$
L_V(\{Z\})=39/4,\qquad L_V(\{U\})=L_V(\{Z,U\})=8.
$$

With both proposed parents, omitting $Z$ gives $8=8$ and fails strictness. Omitting $U$ gives $39/4>8$, a margin of $7/4$. Also $L_U(\{Z\})=2$, so $Z$ cannot enter as a prerequisite of $U$. The early request remains fully charged even when the task is prepared.

Set the ceiling and comfort level to 8 and all objective coefficients to one, measuring image size in bits. The only feasible order selects $U$ and $V$ with $U\to V$. The ceiling forces preparation, $Z$ cannot help, and every optional lesson must reach $V$ via strict covers. Deployment is $288+3\cdot1132+255=3939$ and the two stages and one edge give $J=3942$. This decision is exact for the specified singleton pool. A different image could schedule the same relation more economically. In particular the example gives no reason to prefer an early request in a search over schedules.
