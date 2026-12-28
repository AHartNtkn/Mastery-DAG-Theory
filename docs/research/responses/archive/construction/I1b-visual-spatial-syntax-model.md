**Draft — pending orchestrator & fresh adversarial audit**

# I1b. What a visible alignment buys

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Recommendation.** Stage C as an optional extension of [I1](I1-external-paper-focus-and-cognitive-semantics.md). Keep its exact line operations. Add one kind of inscription, a bounded field of visibly registered slots, and one internal focus sort. Use [H1](H1-weak-constraint-relational-language.md) constructors for visible composition. Learn the path through the field. Never supply that path as part of registration.

The decisive test is to slide one of two short inscriptions sideways within a ruled frame. The two words stay the same. The vertical pairs change. Any deterministic machine given just the two words and the same stack tag has identical runs on the two displays. It cannot even specify a single-valued answer that distinguishes them. A padded word per row or explicit links can restore the distinction. Conversely, on dense equal-width lines registered at the right, two right ends already suffice. There is no general speedup theorem for adding a second dimension.

This is a proposal for a class of inscriptions and a tariff. The threshold, attention convention and prices are assumptions. They make predictions about relative work under a model, without establishing empirical laws or specifying how automaticity is acquired.

## 1. Three possible contracts

### A. Words, actual hierarchy and supplied links

Use I1 End, Start, Move and paid Seek on words, constructor decomposition for a bar with two children, and directional LINK on public occurrences. End and Move propagate in both orientations. LINK from an unknown source waits. An enclosure can expose its immediate contents at a single constructor firing. A pair of residual words remembers two independent positions cheaply. A sparse diagram with the requisite public slots can be excellent for reading.

A word alone has no cross-line registration. A graph can express one, but its links must be public, within the slot bound and read-only. Independent output strips give cheap persistent growth at exposed ends. Writing in the middle of an existing strip requires an explicit reconstruction or a separate representation of changes. Even an arbitrary long link costs one observation. Without a restriction on what counts as a local visual link this models a supplied pointer, with no account of drift. A inherits I1's proofs and finite image directly. It gives I2 few directions and clear decreasing residuals. Requiring it to invent synchronized scans through padding can make a simple visible relation expensive to discover.

### B. An ordered incidence canvas

Take finite sorts of mark occurrences, sites, oriented axes (segments, lines with a finite displayed portion, or rays) and regions. Each axis has a repetition-free ordered list of incident sites. Several axes may share a site. Betweenness is strict order in either orientation, adjacency is consecutive incidence, and boundaries have explicit ordered sides and region membership. Store an open or inked state per site. Placement relates two versions differing at one focused open site. It preserves every incidence. Creating a new intersection would require a separate construction with checked order on **every** affected axis.

This handles a fan of rays through one junction and an oblique transversal without inventing a rectangular reading order. A defensible runtime would expose only focused incidence-list ends and steps, axis ends and steps, local side transitions and placement. At a junction scan the local fan to select a continuation. Verify betweenness by walking from a known witness along a chosen axis. Pay for empty intervals as well as marks. A long unguided interval needs visible intermediate sites or has no direct crossing. Spend paper on each occurrence of incidence, each order list, region boundary, cursor and version. Bound active handles and stream comparisons as in §4. Positive costs and a finite image suffice for termination by cap. Ground local projections and persistent placement have the same preservation argument as C. Inverse incidence with several witnesses must retain the constraint or explicitly enumerate and pay. A primitive that returns the first satisfying intersection of arbitrary predicates would conceal a search.

There are two distinct liabilities. First, a finite abstract incidence structure need not be a drawing. Requiring an actual drawing needs independent provenance and realization evidence. Inferring new collinearities, deciding realizability or completing missing intersections cannot be a free runtime service. Second, even given a drawing, at each of $h$ junctions with $b$ available continuations there can be $b^h$ walks before factoring. This counts walks, not a lower bound on every learner. Limiting direction names alone does not bound the fan. B earns its cost when such junctions matter. It offers little extra for blocks at the price of another witness-selection problem for I2.

### C. Registered blocks

Factor a recurring incidence pattern out of B. Each site in a panel belongs to exactly one row and one column. Each pair meets exactly once. The two orders agree across parallel tracks. Thus the next site in a direction is partial and unique, with a unique reverse. In particular the two paths around an elementary square agree wherever both exist. No matching, line selection or intersection search remains. Outside a panel, visible grouping determines which immediate pieces can be opened. An arbitrary crossing, staggered freehand alignment with no reliable tracks, or a junction of unbounded degree is outside this contract. Encoding one as a very large padded rectangle can also fail the paper cap.

The gain over A is a common movable position and a local write at that position. The loss relative to B is genuine geometric scope. Relative to A there is also an extra synthesis choice at each step and a potentially severe space cost for vacant sites. Use C only where the extra structure is independently present. Compare images on a common signature and response obligation before drawing any conclusion about a mastery order.

## 2. Objects, provenance and invariance

Use the following grammar of presentations, instantiated as a finite productive signature. The names of group constructors are illustrative.

~~~text
block ::= Word(S) | Panel(S) | Beside(block,block) | Stack(block,block)
        | Bar(block,block) | Frame(block)
~~~

Use tagged leaf variants where a common recursive tree sort is needed. Beside and Stack mean visibly separated siblings, Bar orders upper then lower, Frame distinguishes inside from the surrounding context. The parent and siblings stay available on ordinary wires at ordinary cost. No implicit parent search. Grouping must be visible at every node. A binary association of an unbroken run is inadmissible. A plain run is a word. A stack by itself grants no correspondence.

A panel is a nonempty finite ordered set of rows times a nonempty finite ordered set of columns, with a total labelling by $S$ plus a distinct vacancy $\square$. Use one public finite enum $S$ per panel type with 1 to 9 ink atoms and a corresponding cell enum $E$ with vacancy first followed by those atoms. Use $E$ on read and write ports, disallow vacancy as written ink. Equivalently the declaration need only reference $E$ of size 2 through 10. Each vacancy is a real writable place. A protected or nonexistent place cannot be represented by vacancy. Fixed guides may be represented by ordinary distinct ink when actually printed. They occupy space.

A registered stack of strips is one panel. For common left or right edges, superpose corresponding successive **visible slots** from that edge. For landmark alignment, identify the indicated printed tracks at a visible common guide and continue by adjacency on each side. Take the union of the resulting track ranges and require the full rectangle of slots to exist, including any exposed margins. For example the runs occupying columns 1–3 and 2–4 of a four-track frame have one vacancy on opposite ends. The track numbers here explain the object. They are unavailable to a program. Horizontal concatenation of registered bands uses the transposed rule. Assembly describes the public inscription, never a runtime zip of independently supplied words. New grouped outputs can be built by constructors. New registered ink requires existing space. Open-ended growth remains available on words.

Require a fixed public transcription independent of the question's solution, with a two-way check on subject, visible presentation and allowed response as in H1 §3. It must recover the ordered sites, vacancies, group boundaries and registration from the display alone and reproduce exactly those distinctions on rendering. Expose all such tracks uniformly. If two plausible registrations differ, do not choose one by answer fit. Withhold panel admission until the presentation disambiguates. In particular a renderer cannot insert padding by semantic correspondence, add an answer-shaped pattern of holes, select one of several repeated symbols as a guide, or pre-group the seventeenth position. A large blank gap without visible registration is a break between blocks. It cannot be collapsed to one adjacent step. Physical density beyond the declared distinctions is outside the abstraction.

**Invariance.** An isomorphism preserves the oriented orders, incidences, labels, sides and constructor tree. It transports corners to corners, consecutive pairs to consecutive pairs and open sites to open sites. Induction on the operations below therefore transports every trace up to private renaming, with equal charges. This covers projective changes of view preserving the displayed chart and orders. It assumes neither a metric nor invariance under a projectivity that sends a track through infinity and changes its order. A change that destroys perceptible grouping changes the input.

**Exact line inclusion.** Take the subgrammar without panels and retain I1's full sort family, including empty words, Label words, gap foci and both persistent End equations. The embedding is identity on declarations, boxes, answers, schedules and charges. No new sort bytes are obligatory. On a nonempty eligible word the occupied one-row picture sends symbol $i$ to the site between gaps $i$ and $i+1$. Start then inward Move reads the corresponding corner, successive Moves read consecutive sites, and reversal exchanges the ends. Trimming restricts that interval, extension adds an exterior site. A fixed rectangle alone could neither model the empty interval nor supply indefinite exterior sites. The line component is essential. There is no runtime cast between these presentations.

## 3. The local relations

Write $Q$ for a panel sort, $F$ for its Spot sort and $K$ for a fixed four-atom enum with meanings one, two, three, crowded. A spot is $(q,p)$ with $p$ a site of **that value** $q$. It is an internal ground value like I1 Focus. It may occur on local wires and private heads only, never in a tree, literal, public interface or table. Panels may occur as public values and tree fields. Neither panels nor spots are table keys. There is no program-visible address, offset, ordinal operation, cursor literal, version identifier or detachable position. All sorts are inhabited. Even a single open site gives a panel and a spot.

Choose $k=3$. Let $d$ range over L,R,U,D, $\bar d$ be its opposite, and $c$ range over the four combinations UL, UR, DL, DR. Write $N_d$ for one immediate track step, undefined off the panel. Let $\ell_d(p)$ count sites from $p$ **inclusive** to that edge. These are semantic definitions only.

| Relation and port order | Exact tuples | Enabled propagation |
|---|---|---|
| Corner$_c(q,f)$ | $f=(q,c(q))$ | From $q$ form the spot. From $f$ check corner and recover $q$. |
| Step$_d(f,g)$ | $f=(q,p),\ g=(q,N_d(p))$ | From either spot use $d$ or $\bar d$ respectively. |
| See$(f,e)$ | $e=q(p)$ for $f=(q,p)$ | From $f$ read or check one cell, including vacancy. |
| Span$_d(f,t)$ | $t=\ell_d(p)$ for $\ell_d(p)\le3$, crowded otherwise | From $f$ report or check this one category. |
| Fill$(f,e,g)$ | $f=(q,p),\ q(p)=\square,\ e\ne\square,\ g=(q[p\mapsto e],p)$ | From $f,e$ check and write. From $g$ alone recover the ink and the unique predecessor with that site open. |

Span observes the remaining **slots**, including blanks. It neither counts scattered ink nor returns a tuple of symbols. One means the edge is here. A vertical glance at adjacent marks is See, Step, See, with one shift and no deliberate correspondence decision. Corners give immediate access to either end of either outer track and all four extremes. A side of a bar is an immediate constructor field. There is no direct edge projection from an arbitrary interior site across an unmarked expanse. A distinguished internal landmark requires grouping or a paid scan. No repeated-symbol search is implicit.

Use I1 dequeue masks and H1 ordered joins. Prefer the left source in the table when both directions are enabled. For inverse Fill inspect the destination first, fail on vacancy, then propose the predecessor and symbol in port order. A forward vacancy symbol, occupied source, invalid required corner or off-edge step in an enabled operation clashes. Otherwise propose only nonsource ports, constructing each descriptor upon reaching that port. Check even bound destinations extensionally. Stop at the first conflict. Sleep with the relation intact if neither mode is enabled. A successful enabled box retires. A singleton category guard is an ordinary enum partition with else. Use no new guard.

**Bidirectionality and the write boundary.** For each fixed $d$, Step is a partial bijection with inverse Step in the opposite direction. Corner is a bijection onto its corner subset. Fill bijects open focused values paired with ink onto occupied focused values. Reopening the designated cell and recording its former ink is both a left and a right inverse, regardless of the other cells. This is relational reconstruction, not evidence of the page's actual history. In particular a known occupied input can be used to infer a different earlier page. Every extant value stays unchanged. If answers must preserve input ink, require the final extension property independently, or prove it by a forward-only chain from the input. Do not infer it from arbitrary equations admitting inverse use. See and Span generally have many preimages. They constrain either direction, without generating a page from a symbol. For example a prebound target ink and an unknown predecessor are checked by inverse Fill, while a prebound category alone leaves Span asleep. Whole programs need separate progress proofs for each promised mask.

### Crowding and anchors

A spot is a fixation. Keep one working fixation during a local observation or move, at most two during transfer or comparison. A saved spot on paper is inert. Reactivating it requires a ground port read in a paid dispatch. There is no simultaneous operation over an array of saved anchors. For the cognitive projection charge one **anchor acquisition** on every enabled spatial dispatch reading a source spot, even if just produced, plus one for a second supplied spot actually compared. Corner from a panel pays its own orienting action. This conservative convention avoids inferring continuity from unrelated FIFO events. The I1 gap tariff remains as specified there.

A visible guide can create a new public group boundary. Within a panel every intervening track, even a blank one, costs a step and a reacquisition. With $h$ nested frames, entering the innermost child costs $h$ projections. Thus distance and nesting incur repeated alignment work even when no decision changes. This deterministic penalty models the need to re-anchor, without a probabilistic error law. A guide that merely supplies ink helps recognition on arrival, with no teleportation.

**Reach lemma.** For an isolated panel input with no initially supplied spots, after $s$ Step firings every spot reachable by successful propagation is at grid distance at most $s$ from some corner in its own geometry. Induct on first ground production. Corner starts at distance zero, Step changes distance by at most one, either Fill preserves position, and copying, unfolding and passing to a child supply no new site. A bound check never creates a remote witness. Consequently accessing a site whose minimum corner distance is $r$ requires at least $r$ steps along its ancestry. A saved anchor can amortize a return only after paying for its acquisition. In a one-row run of length $n$, position 17 from the left requires at least $\min(16,n-17)$ steps for direct inspection. The asymptotic claim concerns a variable interior index. For a fixed numeral 16 steps are of course constant. Span cannot return the seventeenth symbol. Whole-value comparisons and output may visit it, but pay for the traversed content and return no spot. This is a locality bound on access, not a claim that every predicate of a page requires visiting every site.

## 4. A finite machine and its price

Keep $(A,P,T,L)=(8,262144,2^{31},32768)$ in attention items, 64-bit fields, ticks and bits. Use [I1 §3](I1-external-paper-focus-and-cognitive-semantics.md) and H1 §4 for all inherited actions, including failed attempts, incidence, frame disposal and output. The following additional abstract tariff is one reproducible upper-budget design, not measured hardware timing.

**Image.** Add two-byte sort records (4,E) for Panel and (5,Q) for Spot, unique per parameter. Use a designated ordinary charged four-atom enum for $K$ (first such enum in a fixed public prefix when Span is enabled, with meanings fixed by the dialect). Require that prefix choice before learning. In order use opcodes 19–22 for Corner in UL, UR, DL, DR order, 23–26 for Step in L,R,U,D order, 27 for See, 28–31 for Span in step order, 32 for Fill. Auxiliary names the Spot sort. Follow all referenced sorts including implicit $K$ in canonical traversal and retain its semantic role in the signature. Use ordinary packed ports and charge every sort, directory, arm and padding bit. Reject ambiguous types, bad references and extra data. No alignment program, template or constants hide in an auxiliary byte.

**Storage.** Reuse I1's eleven-stage directory at private row-major addresses starting at zero. Store root, height and width in a four-field descriptor. A spot uses four fields for descriptor handle, row and column. Each initial site including vacancy costs four fields. Validate positive dimensions and check the product against remaining storage by division before multiplication. A live panel has fewer than $2^{16}$ sites, so standard bounded integer operations on its private offsets suffice. There is no sparse infinite plane. Import consumes the explicit stream in order. A changed site takes a new mark, copied directory path and descriptor as in I1, plus a fresh spot. Keep all panel and spot records until termination, including allocations in failed branches. No mutable alias, deferred free walk or host interning discount.

| Extra local work | Ticks | Fields |
|---|---:|---:|
| Import descriptor, then each site | 16 each | 4 each |
| Corner selection or check, Step bounds and displacement, or Span classification | 8 per attempt when enabled | 0 |
| Materialize a spot when proposed | 16 | 4 |
| See or inspect old site for Fill | 44 | 0 |
| Successful Fill change in either direction, excluding inspection and spot | 280 | 136 |
| Panel or spot comparison setup, including shape and any site check | 16 | 4 temporary |
| Compare each site pair through first mismatch | 92 | 0 |
| Emit height, width, then each site | 24 each dimension, 68 each site | H1 packed output |

For Fill always inspect before checking ink. A fresh-result write thus costs 340 ticks and 140 fields. Step and forward Corner with a fresh spot cost 24 each. Inverse Corner returns the existing panel handle. Compare shapes and any positions first, then stream in row-major order even on shared handles. Tree leaves pay the ordinary comparison visit too. Emit the dimensions in place of a leaf token, with a four-field temporary cursor when nested as for I1. Release comparison scratch before continuing. No output via a handle.

**Attention witness.** Use the H1 hold for the dispatch continuation. For neighbor geometry use the spot, page descriptor, two indices, direction and temporary. Compute one bound at a time. For a read replace the indices by a flat index and use the I1 directory loop. For path copying use old and new page handles, flat index, stage, slot and transferred value. Save the new descriptor in the hold as in I1, reread the source port to populate the spot. Always reserve a four-field temporary spill for **inverse** Fill on a nonvacant destination before reconstruction, storing the recovered atom, and charge 16 ticks including release to avoid rereading. For comparisons spill the two handles and common index in the charged block. Each loop uses at most six working items including active foci. Each of at most two suspended splits reserves one more. A pin, pending box or saved position consumes paper. No pin adds a working register.

**Finite bound theorem.** On the stated machine every admitted image fits $L$, and every execution reaches an H1 stop or exhaustion with no counter exceeding its cap. Indeed test the image before entry, space before every allocation and remaining ticks before each priced action, using subtraction checks. The storage invariant bounds every index. The above schedules bound attention. For $m$ imported panels containing $N$ sites, $v$ completed version changes and $u$ other materialized spots, retained panel storage alone is at least

$$
4m+4N+140v+4u.
$$

Also meter partial work, all simultaneous H1 and I1 records, spills, comparisons and packed output. For example 1,873 changes alone exceed $P$. Every loop iteration has a positive tariff or is part of a fixed bounded local schedule. This includes recursive installation, traversal of a shared tree's unfolding and an unsuccessful scan. Thus an infinite computation would exceed $T$. Exhaustion cannot serve as a branch result. Constant local cost holds at fixed address width for fresh results, excluding independent content checks, wake lists and serialization. It does not imply that arbitrary size panels fit.

### Cognitive projection and preparation

Keep I1 §5 prices and validation. Add perceptual kinds CORNER, STEP, SEE, SPAN, ANCHOR and PANEL_PAIR at $1/8$ each, and deliberate FILL at 1 in **both** directions. Charge the opcode once per dequeue including sleep and clash. Add the acquisitions specified above and one PANEL_PAIR per compared site pair. Checking a corner by inverse use also requires its source anchor. The Fill vacancy inspection is included in FILL. All dispatch and paper costs still apply. Record the actual ordered extra kinds per dequeue as runs of (one-byte kind, positive shortest unsigned base-128 count), prefixed by the run count, coalescing adjacent equal kinds. Preserve the order relative to I1 comparisons by using this ordered attachment stream for all perceptual attachments in the extended dialect. Keep TABLE support bitmaps. Validate by replay, charging offline trace storage separately.

Under [H3 §§2–4](H3-coupled-mastery-dag-over-h1-h2.md) each attachment inherits owner, canonical site and dequeue mask, with its own kind for repetition. Use I1's site familiarity, whole coverage and capped allocation exactly once. A longer path can change both event ranks and recursive lesson depth. For fixed exercise and frozen prices, increasing preparation preserves every feasible allocation and weakly increases its offers, so the maximum saving cannot fall. This gives monotone load, with no automatic strict prerequisite. An alignment operation is a site in a learned definition. It is not a lesson supplied by this dialect.

## 5. Soundness

**Preservation theorem.** For every well-formed extended library, structurally valid input and committed transition, take H1 §3 projections with the new ground values, relations and full answer spelling. Then

$$
G_{s'}=G_s,\qquad
\Omega\cap\gamma(s')=\Omega\cap\gamma(s),\qquad
\gamma(s')\subseteq\widehat\gamma(s')\subseteq\widehat\gamma(s).
$$

**Proof.** Import realizes the declared product with one label per site. A successful step preserves track membership in the unchanged direction and checks the other bound. A directory change copies precisely the selected path. By induction from its leaf to the root all other translations agree, and no previous root changes. The reverse change has the same invariant. Thus all ground representations, including those in suspended frames, denote the stated immutable values. Shape, position and the complete paired stream decide extensional equality exactly.

For each enabled relation the chosen sources determine all proposed values by §3. Every satisfying valuation must have those values. A failed domain check has no such valuation. Sequential joins therefore preserve the solution set even when destinations alias sources or each other. For example Step with identical ports cannot succeed, and Fill with identical spots cannot preserve the old vacancy. After all checks, the bindings imply the retired equation. Sleeping, queuing and uncommitted machine work make no logical change.

Interpret positive clauses by the simultaneous least fixed point in each stratum. Fresh existential unfolding at a forced guard preserves it. Isolated consistent locals project away by inhabitation. No new split witness sort is introduced. Each child starts with the exact ground-argument disjunct and cannot affect a parent value. Induct from the innermost frame. Clash proves that disjunct false, clear completion proves it true, and a stuck arm retains the original disjunct. One success or all refutations decide the existential, including against a bound false result. Otherwise the split stays. This proves exact root equality. Apply the fixed realization map and use monotonic refinement of the pinned root bindings for the remaining claims. Abort is outside this inference. $\square$

**Runtime Firewall Theorem.** Fix dialect, public signature, raw presentation, library and caps. Varying hidden interpretations, task promises, expected answers, semantic validators, training history or mastery leaves execution, physical charges, trace and stop unchanged. With fixed projection prices the cold stream is also unchanged. Preparation can change its downstream price.

**Proof.** Pair allocations in order, initially pairing corresponding raw fields. All enabled tests use only paired values, fixed directions and finite syntax, queue state or counters. Private index calculations agree. Even comparisons of shared values follow the same extensional schedule. Each microstep makes the same test, charge, allocation or failure and extends the pairing. Frame disposal preserves it. Induction proves the claim. Trace projection has no return channel. No opcode observes an address, supplies an index, consults a predicate during a scan, reads a cost or exports a child spot. $\square$

Neither theorem certifies the origin of a guide. A display whose only empty cell encodes an answer can pass both. Admission still needs §2 provenance, an inhabited entry relation, correctness of **every** generated spelling across the permitted realizations, and bounded successful execution on the promised domain. The machine permits bounded sequential external memory, including multiple saved versions. Its restriction is on how a site is addressed and paid for.

## 6. Walkthrough 1 — two observations, two writes

Let $E=(\square,a,b)$ and use the complete opaque four-row relation

~~~text
x y | s z
a a | a a
a b | b a
b a | b a
b b | a b
~~~

Only the two ink atoms occur on input strips. For every $n\ge1$ require both new rows in display order. On a supplied panel require the entire completed panel including unchanged source rows. On separate strips require the pair of new rows. These spellings have the same derived information on this dense family, with different serialization costs. For example, processing from the right gives

~~~text
open    □ □ □ □       scratch    b a a b
upper   a b a b       upper      a b a b
lower   b b a a       lower      b b a a
open    □ □ □ □       result     a b a a
~~~

Use the following ordered networks. A direction alone abbreviates a Step from the previous spot to a fresh spot. See leaves that spot in use, Fill advances to its fresh version. Every intermediate wire is private. All definitions use true except the indicated partitions.

~~~text
W(q,o) = CornerUR(q,f), S(f,o)
S(f,o) = D, See(x), D, See(y), R(x,y,s,z), D, Fill(z),
         U, U, U, Fill(s), SpanL(g,t), J(t,g,o)
J(t,g,o) [one]  = CornerUL(o,g)
         [else] = StepL(g,h), S(h,o)
~~~

Here $g$ is the result of the second Fill. At the rightmost column one down-step connects the two observations of $b,a$. The next step reaches the vacancy below. Writing $a$ there changes no source. Three upward steps return to the upper vacancy. Writing $b$ there preserves the lower write because it uses the new version. Span sees crowded, then three, two, one on successive columns. The final inverse Corner exposes the completed page. No cursor is reset by matching a symbol.

After $i$ columns precisely the rightmost $i$ pairs of vacancies have their required ink. The next focus is at the top of the next column if one exists. The four cases of R and the persistent update invariant prove the induction step. Span one ends exactly at $i=n$. Installation order gives each box its sources before first dispatch. Thus the network progresses for every stated size subject to caps. It has no rule for arbitrary ragged or partially filled input.

### Strong line and tree controls

Use the same E and R. In A use two residual words and two left-growing answers. In the tree control use $N()$ and $C(E,U)$ for list sort $U$. Pair has two fields of the appropriate sequence sort. Constructors have root first.

~~~text
A:
W(x,y,o) = Empty(e), S(x,y,e,e,o)
S(x,y,u,v,o) [nonempty(x)] = EndR(x,i,p), EndR(y,j,q), R(i,j,s,z),
                              EndL(r,s,u), EndL(t,z,v), S(p,q,r,t,o)
             [empty(x)]    = Empty(y), Pair(o,u,v)

H1:
W(x,y,o) = S(x,y,u,v), Pair(o,u,v)
S(x,y,u,v) [x:C] = C(x,i,p), C(y,j,q), R(i,j,s,z), S(p,q,r,t),
                   C(u,s,r), C(v,z,t)
           [x:N] = N(y), u=x, v=x
~~~

A consumes right ends. The H1 control consumes left ends because these independent pairs commute across columns. It need not perform repeated last-element queries. Induction on unconsumed length proves both outputs. In H1 the enclosing Pair sleeps once and each pending answer constructor sleeps once before its recursive tail arrives. In A the common empty accumulator can be shared because extensions are persistent.

### Ledger

Use singleton exercises, $\alpha=0,\rho=1/8$, default prices and the **same** supported-fact projection for all three. Prepared means only R at mask 3 is fully automatic, with cap $c$. In each row subtract $7\min(n,c)/4$ from cold. Physical row ticks remain $4(4+16\cdot4)n=272n$. These are analytical counts, with machine components separated from totals.

| Network | Cold load | Cold at $n=4$ | Prepared at $n=c=4$ | Image bytes |
|---|---:|---:|---:|---:|
| C | $(70n+9)/8$ | 36.125 | 29.125 | 131 |
| A | $(42n+33)/8$ | 25.125 | 18.125 | 101 |
| H1 with common prices | $9n+7$ | 43 | 36 | 107 |

* C has entry and $2n$ calls to S and J, $2n$ retrieval units and $2n$ writes. The $7n-1$ steps, two corners, $2n$ reads and $n$ spans give $10n+1$ perceptual actions. There are $12n$ source acquisitions including writes and final corner. Thus the extra travel is visible in the bill.
* A has entry, Empty build, initial S, terminal Empty inspection and Pair, then two inspections, two writes, one retrieval with its fact and one recursive call per column. H1 has entry, initial S, Pair twice and three terminal actions. Each column adds two projections, a two-unit retrieval, one call and four builder dispatches.
* For image verification use the H1 packed arm rule. Header, sorts, directory and table together cost respectively 34, 33 and 37 bytes in C, A and H1. R takes 14 bytes, six for its signature and count and eight for 16 nibbles. C definition sizes are $(16,55,26)$. In W the two binary boxes use 52 bits, hence $2+2+5+7=16$ bytes. C's S uses nine binary boxes, R and three ternary boxes. J uses a binary corner or two binary boxes. A and H1 definition sizes are $(18,50)$ and $(19,51)$ respectively.

All three schedules need six active machine items and no suspended scope. C retains $4+324n$ panel fields through emission, from one descriptor, $4n$ raw sites, $7n$ plain spots and $2n$ writes. A retains $12+288n$ word fields from two inputs, one empty, two residuals and two extensions per column. Their respective local ticks including import but excluding table, network and output are $24+1008n$ and $52+712n$. For C add $48+272n$ for the full panel output. A emits a Pair visit and two words for $72+136n$. H1 has two raw chains and allocates two two-field nodes per pair (20 ticks each), plus the Pair. Its output visits $4n+3$ occurrences at 24 ticks each. It can reclaim nodes but also retains pending boxes proportional to depth. No equality of these partial ledgers with whole-machine peaks is implied.

For a reproducible whole-machine check on C, put $B_r=52+36r+r(r-1)$ as in I1 §7. Besides the local, table and output ticks above, pay 32 for pinned cells and

$$
(2B_2+8+44)
+n(10B_2+B_4+3B_3+8+13\cdot44+36)
+(n-1)(B_3+16+2B_2+44)
+(B_3+8+B_2).
$$

The four groups are W, S, continuing J and final J. For each fresh local, 44 covers allocation, reclamation and one downstream incidence visit. Each observed spot feeds both See and a Step, and the second Fill feeds both Span and J. The extra 36 per S covers those three visits. Total ticks are $4612n+230$, or 18,678 at width four. A conservative peak bound is $4+324n+2048+4\lceil(4n+2)/3\rceil$ fields. The allowance covers the machine and pins, simultaneous caller and installed arm (at most 14 boxes at 44 fields each), at most 32 local cells, hold and substitutions. There are no outstanding continuations across S calls. These bounds certify the displayed run. They are not a maximum supported size.

**When is the extra panel work useful?** Shift the lower strip by a visible open track, or give the reader a previously acquired interior spot and require an annotation above that particular pair. The same two-step vertical path still reads the registered sites. A word-only solution now needs the offset information and synchronization, or a changed representation. For a pre-existing long output with one open interior cell, an End-only reconstruction from the nearer end must expose the vacancy and restore the intervening symbols. With only that word initially available and distinct intervening content to preserve, there is no interior End update. A focused Fill changes one site. Acquiring the focus may itself dominate. On the original dense sweep A is the better cold choice at these prices.

## 7. Walkthrough 2 — a bar, nested frames and a crowded run

Take a visibly delimited object

~~~text
       Frame(Frame(... Frame(Leaf(a a ... a b a ... a)) ...))
       ───────────────────────────────────────────────────────
                        Leaf(b a a b)
~~~

The top has $h$ visible frames. Its leaf is a one-row panel of $n$ occupied sites, with first $b$ at position $j<n$ from the left. Allow either ink immediately after it. The query asks for that next ink. The bottom is an independent leaf. All examples promise the hit and successor. The order of the two children is public even when their widths differ. No cross-bar registration follows.

A boundary query on the lower right needs only Bar projection, Leaf projection, CornerDR and See after entry. Cold cost $1+2+1/8+2/8=27/8$, independent of $h,n$ and the lower width after import. The top-left query enters each frame separately. To see the full crowded case, use

~~~text
W(r,o) = Bar(r,u,l), N(u,o)
N(u,o) [Frame] = Frame(u,v), N(v,o)
       [Leaf]  = Leaf(u,q), CornerUL(q,f), X(f,o)
       [else]  = Bar(u,v,w), N(v,o)
X(f,o) = See(f,e), Y(e,f,o)
Y(e,f,o) [b]    = StepR(f,g), See(g,o)
         [else] = StepR(f,g), X(g,o)
~~~

The extra Bar arm makes the partition exhaustive for the recursive block type. It follows upper children, with no such extra bar in this family. Every $X$ starts at the first unexamined site. A mismatch advances one site. A hit reads exactly its successor. Induction on the frames and then on the remaining distance proves progress and correctness on the promise. Without the promise the last crossing can clash. Nothing inside a failed crossing decides absence by timeout.

With $h=5,n=35,j=17$, the first three slots from the left cannot tell where the target is. In fact every tested rightward Span through the hit would still report crowded. Repeated $a$ blocks offer no named landmark. The successor in the middle is 17 steps from either corner. Grouping the suffix as a genuinely visible separate child changes the access problem. An inferred cut based on the answer would violate provenance.

| Top query at default cold prices | Cost | At $h=5,j=17$ |
|---|---:|---:|
| C, panel path above | $4+2h+3/8+5j/2$ | 56.875 |
| A, same tree with word leaf, StartL, literal $b$, SeekL, MoveL | $4+2h+2+2/8+j/8$ | 18.375 |
| H1, same tree with list leaf, X projects a cons, Y branches and either calls X on tail or projects successor | $4+2h+3j+1$ | 66 |

Entry, Bar, N and Leaf cost four and each frame adds projection and call. C adds one corner, $j$ calls each to X and Y, $j+1$ observations and $j$ steps including their anchors. A uses one deliberate target literal and one deliberate scan, with each crossing still paid. The H1 version spends two calls and a projection per tested head plus one final projection. For the bottom boundary a word EndR costs just $1/8$ after the common three units. A left-headed list instead requires traversal unless its representation supplies that end.

For C the path after Leaf consumes $24+24j+44(j+1)$ local ticks and $4(j+1)$ retained fields. A consumes $16+32+44j+60$ local word ticks, the three persistent results of Start, Seek and Move (12 retained fields in total), and four temporary fields during Seek. H1 consumes $j+1$ constructor projections and $2j$ calls after Leaf, with ordinary node storage and no focus allocation. These exclude import, network bookkeeping and emission. Each control uses a constant image independent of $h,n,j$ and six active items. Increasing $h$ adds real input nodes, guard checks and calls, even though the tail calls need no nesting stack. A full spelling, if requested, would have to pay for all branches. This example argues for using I1 directly on a plain run inside C. A general panel scan is an expensive substitute for its specialized literal Seek.

## 8. What I2 should actually search

Freeze the public signature and dialect at the presentation boundary. In the line profile retain I1 exactly. In the registered profile expose **five additional relation families, fourteen opcode choices per Spot sort**. These are four corners, four unit steps, one cell observation, four capped spans and one focused change. Their full port orders and enabled masks follow §3. The orientation is chosen by groundness, never by a separately learned direction program. Keep the H1 language of typed wiring, equality, literals, constructors, supplied observations, finite tables, guarded calls and lower splits, and I1's line and link operations. Ordinary constructor firing handles grouping. Do not search for a renderer, alignment tolerance, path predicate, per-exercise coordinate, common-axis oracle, column routine or table keyed by a picture.

This is a minimal **functional interface for the proposed costs**, not an independence theorem about opcode encodings. Corner introduces and exports rooted access. Step changes position without requiring a label. See can read a stationary vacancy. Span gives a positive edge test and small-extent observation without trying a potentially clashing step. Fill alone produces a changed panel. In particular inverse Fill on known ink is a more expensive way to learn a symbol and fails on vacancy. A split that stalls on a missing witness is not a general boundary test. No extra primitive for axis intersection, simultaneous multi-read or delimiter matching is needed.

A concrete bounded proposal pass can work as follows.

1. Extend typed partial clauses in canonical first-use wire order. For a ready panel try its four corners. For a ready spot try four moves, four spans, See, compatible inverse corners and inverse Fill, and forward Fill with an available cell atom. Include fresh outputs and type-compatible existing wires, including aliases. Calls can pass a spot or a version on to the next clause. Retain ordinary relational candidates that may start asleep in the wider enumeration.
2. For a single fresh walk of length $d$ from a panel, at most $4\cdot4^d$ direction strings precede observations. With $m$ exposed spot wires, the number of choices for the next single-source move is at most $4m$. Fill also chooses an ink wire. These bounds concern local proposals only. For example at depth two there are at most 64 corner-and-motion paths per starting panel, irrespective of its area. An arbitrary endpoint pair on $N$ sites would already offer $N^2$ choices. New direction strings do grow exponentially. Use a declared finite description or work budget and report its exhaustion. A short productive walk is a proposal bias, never a completeness argument for arbitrary programs.
3. Factor repeated typed fragments into private relations with explicit frontier wires. Test a proposed recursive call against a decreasing measure such as the remaining track to a fixed edge, or a proper visible child. In §6 the descent occurs from one S entry to the next, despite intermediate upward and downward motion. In §7 it is child descent followed by strictly fewer sites to the right. These measures are proof witnesses outside the runtime. Neither a loop nor its traversal direction is a supplied skill.
4. Keep equality keys extensional, including shape, all labels and relative site. Do not identify two trajectories solely because their observed symbols match. Even opposite steps that cancel geometrically may fail at an edge, spend resources or change the teaching trace. Replay each candidate with the full FIFO, support scans, every occurrence and whole-response checks. Separate unknown atomic facts from traversal errors, clashes, stalls and cap failures. Freeze the pool and prices before H3 selection. Independent evaluations never choose a direction, grouping or budget.

The finite image bound permits exhaustive enumeration in principle. It says little about useful search time. Restricting the proposal pass to short paths can miss a long detour, a delayed inverse use or a necessary intermediate write. Report a restricted pool as such. Test discoverability with mirror presentations, displaced visible tracks, competing repeated landmarks, unseen widths and depths, and new combinations of covered facts. Include a negative control with identical line spellings and different public registration. A learner that succeeds there using only the two spellings has received extra information somewhere.

**Decision for the next stage.** Keep the line profile as the first search space. Enable the registered module as a single signature-level choice when visible two-axis structure or writable interior locations matter. For a fair within-pool comparison use a single public presentation throughout, for example letting both candidate networks read the same registered sites before comparing different traversals. The paired-spelling controls above diagnose costs across representations. They cannot be mixed as interchangeable entries in one H3 pool. Require a demonstrated improvement in feasible coverage or the coupled objective on the intended presentations before wider adoption. The proofs justify a bounded language. They do not establish search yield, calibrated human prices or an optimal mastery DAG.
