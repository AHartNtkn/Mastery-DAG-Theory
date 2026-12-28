**Tentative solution (unapproved working baseline; Revision 1 audited by orchestrator) · Baseline e76340a**

# R2a. Reversible moves on a working equation

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

A skill can prove an equality once per invocation. Its client can use that equality at an occurrence on either side of a working equation.
Unfusing a spider and fusing the resulting pair can be successive calls, each returning to the same client.
The question for preparation is which smaller proofs pay for themselves **inside the definition** of another skill.

## 1. Peer transitions

Fix an admissible [R0](R0-non-cheating-theory-input.md) triple, a finite checked prefix and a finite [R1a](R1a-derived-skills-and-coupled-library-learning.md) library with its factorizations.
Take the current equation $e:u=v$ by receipt in the prefix, initially by reflexivity if needed.
Keep the sources, primitive log, occurrence store, names and literal receipt multimap of [R1b §2](R1b-cold-start-discovery.md).
Carry the whole prefix forward. A rewrite cycle normally returns to a **term**, with more evidence than before.

**Origin.** Use equality exports of lifted solution pieces, including intermediate equalities.
The library can come from R1b successes followed by R1a extraction. Neither success on particular seeds nor selection of every useful piece follows from R2a.
Also allow raw instances of every witness-free equational law, with its literal premises. These are R0 actions, with no preparation credit.
An empty library still exposes those laws. No direction table, recognizer, procedure or edge enters the triple.

For each equation port $j$ of a graph $s$ offering $l=r$, take the following uses.

* Use $l\to r$ citing $j$. Also offer $r\to l$, adding one explicit symmetry, unless the graph already exports that reversed template. In that case use its own port.
* Do the same for a raw law. Keep the printed orientation for primitive replay. No preference between mathematical directions follows from the printing.
* A directed use is keyed by the entire R1a §1 graph with the cited port and symmetry choice marked, modulo isomorphism preserving the marks.
  This retains law IDs, imports, support and alias partitions, probes, ordered operands, paths, bindings and effects. Use the analogous law key for raw steps.
  Marking selects an operation on an export. The graph alone is the skill prepared once. Arguments, concrete receipt IDs, location, history and remaining budget are application data.

**Class.** Require all equality exports of each participating graph to use external parameters only, with no local names or handles in those terms.
For every orientation require each term slot to occur in a literal import or the matched side, or to have a finite effectively enumerable set of writable terms at its exact sort and support.
Apply this condition to the universal variables of each raw witness-free equational law too, using the available resources in place of a prescribed support.
This includes ground tables, identities carrying their variables on both sides and variables supplied only by guards.
A free variable ranging over arbitrary words on the unmatched side would violate the hypothesis. A step bound alone would then leave even the first layer potentially infinite.

**Observation and choice.** Use this exhaustive successor construction independently at each prefix.

1. Enumerate both sides of $e$ and all typed tree paths, including the roots. Inspect only explicit symbols and resource IDs.
   A pointer meaning is opaque apart from explicit arguments. To work inside a public spelling first read, follow and cite defining equations as in R0 §2.
   No traversal through a class representative, equality test on hidden trees, reassociation or diagram deformation is implicit.
2. Generate every subset of available handles and name tokens matching a library resource multiset, including the empty focus when applicable.
   At each focus retrieve the entire R1a §3 bucket. Try every typed bijection and every injection of import classes into literal prefix receipts.
   Match shared slots consistently and check exact resource partitions and supports. Perform guard probes privately in dependency order.
   Test still unbound slots for writability by R1a's finite sort/support closure, leaving them symbolic. Count passing **graphs** before testing rewrite locations.
3. For every passing partial assignment (one per successful bijection and receipt tuple), try all its directed uses at every location of the right sort.
   Match the source literally, binding remaining pattern slots. For raw laws match premises to literal receipts with replacement and match the source likewise.
   In both cases enumerate all residual term choices by the class hypothesis.
   Check each actual binding for sort, literal agreement at every use and, for graph slots, exact declared support. Writability alone cannot certify the chosen term.
   Keep separate positions, citations and assignments even when their conclusions agree. No novelty test, global visited set or size-decrease filter applies.
4. For each success fork the prefix. Replay the entire chosen graph in its checked order, publishing cached probes once at their vertices, or instantiate the raw law.
   Keep all outputs. Take the indicated symmetry if required. Substitute once in $e$ at the chosen side and path, citing both receipts.
   Make this last receipt current. Discard other trials' private observations. Allocate fresh IDs locally to the branch.

Thus replacing $l$ by $r$ inside $u=C[l]$ gives $C[r]=v$. The same construction works on the right.
All members of a reciprocal pair are available whenever **their own** guards, bindings and occurrences match.
The opposite use of a particular export can repeat its proof. It need not undo other effects or reconstruct missing evidence.
This relation over checked prefixes differs from R1b §§3–4's discovery agenda. Trigger suppression, focus proposals, redundancy and winner selection there can miss legal peer steps.

**Price the search.** Retain R1a's $r_i=\rho+\sum_{s\in M_i}(bp_s+eg_s)+da_i$ per retrieved focus, including failed guards.
Here $p_s$ counts resource and term slots, $g_s$ imports and external probes, $a_i$ successful skills once each.
Pay the first two terms before guarding and the last before dispatch filtering. Charge raw actions outside calls, including symmetry and substitution, at $c$ each.
Log the expanded primitive count separately. Nested work in a mastered call incurs no second execution price.

R1a prices coordination at a supplied focus. For exploration add one search tick for each visited term position, generated focus, attempted bijection,
receipt lookup and tuple tried, probe attempted, directed source test at a position, residual choice tried and successor emitted, including failures.
For raw laws charge the corresponding scans and trials too. Enumerate finite alternatives explicitly, charging each candidate before checking it.
Count common scans once per expanded tree node and actions in each emitted branch. These are event counts, with no claim of constant bit cost.
Keep these search counts separate from the training objective $J$. A cap below counts **outer steps**, so a wide scan can still be expensive.

## 2. Guarantees and preparation

**Replay.** Every path extends the starting R0 derivation. The guard supplies exactly the resources required by the R1a replay lemma.
Instantiate in topological order, preserving sharing and fresh binders. Every realization extends for every legal sequence of joint choices.
The port now proves the literal replacement, possibly after symmetry. One indicated substitution preserves the claim in every realization. Induct on path length.
This yields proof receipts. Obtaining a represented answer still requires its spelling and goal proof.

**Exact truncation.** Form the rooted tree of all such steps through depth $K\in\mathbb N$, retaining every prefix.
Each node has finite explicit syntax, resources and receipts. The finite graph trials terminate, and matching fixes each slot it encounters by a literal subterm.
Only finite residual products remain. Each replay adds finitely many vertices, with fresh names canonical up to renaming. Induction on depth gives finiteness.
Conversely every legal step appears because its location, resource map, injection and term bindings occur in the scans. Induct again for all traces of length at most $K$.

For $K_1<K_2$, pruning the second tree below depth $K_1$ gives the first, including action wires and use keys up to fresh renaming.
Indeed at identical prefixes the successor construction sees identical data and uses no budget information.
Even at different prefixes a common move retains exactly its marked graph, guard, effect and application rule. No skill is indexed by fuel.
The smaller cap can lose continuations, longer returns, endpoints and answers. It changes total work and which nodes are expanded.
It preserves every shorter trace and its local work on shared expansions. It gives no normalization, unbounded decision, search-efficiency or retraining guarantee.

**Preparation.** Use exactly the R1a §3 references $s\to t$ in selected definitions.
Strictly smaller expanded size at each child proves acyclicity. For a minimum with its tie break, or after the stated inlining cleanup, each retained reference satisfies
$R_\ell<D_s-h$ by the one-level inlining comparison, with $R_\ell$ the maximum invocation price at its actual unfoldings.
If the reserve covered the entire residual preparation, exposing those instructions would cost at most that much and save a reference.
This justification concerns a selected factoring. Neither the order of calls in a run nor a return to the same term supplies it.
R3 can use the fixed graph keys, marked transitions, bounded traces with charges and independently supported preparation edges.

## 3. Checked ZX fragment

Use the [E5 §2](../../E5-euclid-zx-and-adversarial-domains.md#2-zx-calculus) conventions for [spiders and bialgebra, §§3–4](https://arxiv.org/pdf/2012.13966).
A sort $D_{mn}$ represents maps from $m$ to $n$ qubits, $1\le m,n\le4$.
Take ordered binary composition $AB$ (first $A$, then $B$) and tensor $A\otimes B$ at every matching width within these bounds, indexed by their types.
Use these constants, with phase indices $j=0,1,2,3$ modulo four and angles $j\pi/2$ modulo $2\pi$.

* $I,S,P,T:D_{11}$ are the four unary Z spiders in order, $\operatorname{diag}(1,i^j)$. Thus $I$ is the identity.
* $D:D_{12}$ is the phaseless Z copy, $M:D_{21}$ the phaseless X merge, $V:D_{22}$ the swap.

Use **equality up to nonzero complex scalar**, zero equivalent only to zero. This is a congruence for tensor and composition.
Public spellings are unquotiented typed trees, each constructor interpreted by the corresponding operation applied once to each child.
Write $H=(D\otimes D)((I\otimes(V\otimes I))(M\otimes M))$ as a textual abbreviation only.
Use precisely the following equations, with variables of sort $D_{11}$.

$$
TT=P,\qquad SS=P,\qquad I=ST,\qquad H=MD,\qquad
(xy)z=x(yz),\qquad Ix=x .
$$

The first three are one-wire fusions by phase addition. These are the primitive phase pairs of this basis, without a hidden mod-four evaluation rule.
For bits $a,b$, $M|ab\rangle=2^{-1/2}|a\oplus b\rangle$ by expanding the two X basis vectors.
The ordered middle tensor sends $aabb$ to $abab$. Thus $H$ gives $|cc\rangle/2$ and $MD$ gives $|cc\rangle/\sqrt2$ for $c=a\oplus b$.
Exact scalar equality would fail. These computations justify the laws externally. No matrix oracle operates in a trace.

**Request.** Compose two raw $D_{22}$ circuits $a,b$ into a quarter-turn gate set, returning $w:D_{22}$ without $P$, with $[a][b]=[w]$.
The one local exclusion rules out the half-turn gate directly available on input. Replacing every $P$ by $TT$ proves totality.
Every width in the range embeds in a two-wire request via $D,M$, padding and composition. Thus the raw grammar reaches all constructors.
The exclusion bites on $P\otimes I$ and the goal distinguishes $V$ from $I\otimes I$ on identity inputs.

For R0 §3 independence, use additive integers on $D_{11}$ with $I=0$. Assign $(S,T,P)$ respectively $(1,-1,2),(1,-1,-2),(1,1,2)$ to violate just the first, second or third law.
Constant-zero product with $I=P=0,S=1$ separates left identity. For associativity use four distinct constants, left identity, the three displayed products and all other products $I$.
Then $(ST)S=S$ while $S(TS)=I$. Take singleton other sorts and constant remaining operations.
For bialgebra take only $D_{22}$ two-valued, making the two outer composition signatures in $H,MD$ different constants. All models here use total operations.

**Replay convention for both checks.** At each field read the root, follow its children left to right, cite the defining equation, recursively decode each child and substitute it once on the right in order.
For answers form postorder without sharing, emitting names as variable leaves, then decode the actual new occurrences the same way.
Write $\epsilon$ for the root, $1,2$ for ordered children. All arrows below substitute on the right of the running equation.
Outside calls use a fresh law instance and symmetry exactly when opposed. Count only peer steps against $K$.

**Five solution slices.** Set $b=V$. Decode $a,b$ in order, use one two-operand congruence to get $[a][b]=a b$ with the explicit trees on the right.
Prove the indicated local equality, substitute once at the given path, then join by transitivity to the symmetric answer decoding.

| $a$ | local equality used | path | $w$ | R0 vertices |
|---|---|---|---|---:|
| $(SP)\otimes I$ | $SP=T$ | 11 | $(T\otimes I)V$ | 59 |
| $P\otimes I$ | $P=TT$ | 11 | $((TT)\otimes I)V$ | 51 |
| $P\otimes I$ | $P=SS$ | 11 | $((SS)\otimes I)V$ | 51 |
| $(ST)\otimes I$ | $ST=I$ | 11 | $(I\otimes I)V$ | 49 |
| $MD$ | $MD=H$ | 1 | $HV$ | 91 |

The last choice replaces a one-wire bottleneck with a four-wire parallel layer. Its reverse saves width. Neither implementation is compulsory.
For each of the last four rows take the law then symmetry. For the first start with reflexivity of $SP$ and perform

$$
SP\xrightarrow{2} S(TT)\xrightarrow{\epsilon}(ST)T
 \xrightarrow{1}IT\xrightarrow{\epsilon}T .
$$

Use $TT=P$, associativity at $(S,T,T)$, $I=ST$ all reversed, then left identity at $T$. This costs $1+3+3+3+2=12$ vertices.
Among the raw rules no size-nonincreasing first rewrite applies to $SP$. Growth is needed to reach **this** local result with that basis.
The second split $P\to SS$ is also legal. No leg partition is variable in this one-wire fragment.

**Factoring check.** Use ten unit-weight copies per row, $c=\lambda=h=\rho=1$ and $b=e=d=1/16$ as prices in both examples.
Take the recurring two-vertex cones at the four symmetry receipts as $F_T,F_S,C,B$ respectively and the 12-vertex cone as $W$.
The repeated ordered sites lift literally with no ports for inputs. They have no transitivity joins to realign and each contraction leaves a single exit to the substitution.
Factor the matching $F_T,C$ sites inside $W$. Keep all other instructions raw.
These are feasible R1a §3 covers checked against the raw benchmark and single-reference inlining. They illustrate local support, with no claim that greedy mining selects this cover or that repeated samples ensure generalization.

All five graphs pass at the empty focus before location tests, giving $r=21/16$.
The small definitions each cost 3, $D_W=9+2r$, and the 50 outer calls cost $50r$. Hence affected $J=21+52r=357/4$ versus 200 raw.
Including common work gives $2899.25$ versus $3010$. Each small-call inlining costs $2-r=11/16$ extra, each $W$ inlining $8+r$ extra.
The only edges are $F_T\to W$ and $C\to W$, each with reserve $21/16<2$. Both have standalone uses.
Peer uses of the two ports share one preparation. No reference goes from a direction to its reverse.

**Caps 2 and 4.** From the decoded composition repeat each round trip twice, taking just its first two steps at cap 2.
Use the symmetry port then the law port of the **same** two-action graph on each trip.

| Starting region | path | graph | full trip |
|---|---|---|---|
| $P$ inside $SP$ | 112 | $F_T$ | $P\to TT\to P$ |
| $P$ inside $SP$ | 112 | $F_S$ | $P\to SS\to P$ |
| $MD$ | 1 | $B$ | $MD\to H\to MD$ |

For the first two rows the path is absolute, inside $(SP)\otimes I$ in the left operand of composition.
Just on the three nodes of $SP$, the two phase graphs require $2\cdot2\cdot3=12$ directed tests, with ten misses.
Replacing $I\otimes(V\otimes I)$ by $(I\otimes V)\otimes I$ in $H$ fails the literal reverse test despite identical action on ordered bits.
Also run the four-step growth path in place, prefixing each relative path by 11. Use $F_T$, raw, $C$, raw.
Cap 2 reaches $(ST)T$ on that path, cap 4 reaches $T$. A separate single use of $W$ already reaches $T$ at either cap and replays all twelve internal actions.

## 4. Checked guarded algebra

Use one sort with $1$, multiplication, total inverse and predicate $\mathrm{Unit}$. Take exactly

$$
1x=x,\qquad (xy)z=x(yz),\qquad \mathrm{Unit}(x)\Longrightarrow xx^{-1}=1 .
$$

Real multiplication with inverse zero at zero and nonzero units realizes the laws. Public terms use the functions literally.
Prompt names $g,b$ with given $\mathrm{Unit}(g)$ and a raw input $x$, requesting a raw $y$ with $g[y]=[x]$.
Every input admits $g^{-1}x$ by associativity, guarded cancellation and left identity.
The given excludes $g=0$ and the goal separates outputs 0 and 1 when $g=x=1$.
For independence take no units and respectively first projection on two points or a nonassociative left-unital product as in §3.
For the third law use ordinary reals with zero falsely counted as a unit.

Decode $x=(gg^{-1})b$ and continue its equation on the right, writing $X=(gg^{-1})b$.

$$
X\xrightarrow{\epsilon}1X\xrightarrow{1}(gg^{-1})X
 \xrightarrow{\epsilon}g(g^{-1}X)\xrightarrow{221}g(g^{-1}(1b))
 \xrightarrow{22}g(g^{-1}b).
$$

Use reversed left identity, reversed cancellation, associativity, forward cancellation and left identity, both guard citations pointing to the same given.
Form and decode $y=g^{-1}b$. Congruence gives $g[y]=g(g^{-1}b)$, then join to the reversed chain. This takes 55 vertices.

In ten copies lift the second step's law and symmetry. The external name and its one literal import give $(p,g_s)=(1,1)$.
The fourth step in training stays raw. The one flat definition costs 3, each call $19/16$, hence affected $J=119/8$ versus 20 and full $J=544.875$ versus 550.
Inlining costs $13/16$ extra per site. There is no definition edge.
At exploration use that graph at **both** steps 2 and 4, selecting the symmetry and law ports respectively.
The two singleton name foci incur two bijections and two guard lookups, with prices $19/16$ at $g$ and $18/16$ at $b$.
Even expanding the constant 1 must find the citation. $\mathrm{Unit}(b)$ fails for lack of a receipt, regardless of possible real assignments.
At caps 3 and 5 the common prefix ends at $g(g^{-1}X)$. The larger cap also exposes the cancellation and final simplification on this path.

**Verification scope.** In-memory checks at the stated baseline used the repository's R0 kernel and fresh replay, R1a alignment, lifting, guard trials, expansion and repricing.
For the named paths the smaller-cap prefixes agreed in serialized graphs, ports, citations, positions and primitive histories.
The checks exercised the indicated covers and paths. The all-branches guarantee follows from §2. No Wake discovery or full-tree performance result is asserted.
