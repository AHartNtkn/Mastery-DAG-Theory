**Settled I5 research baseline (Rev 5, audited by orchestrator & fresh adversarial reviewer)**

# I5 · One sheet, reversible facts and joint skill invention · Revision 5

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Proposal.** Search for a teachable decomposition of the whole workload. Opening a practice changes which marks it is worth writing. Changing those marks changes which practice can be taught. In §5 the best separate decisions both skip scratch work. A joint cost bound predicts the benefit of a common relation before fitting its rows. In §6 the search also chooses where to walk and which port to fill.

## 1. A single sheet and a local strategy

Fix a finite glyph alphabet, a separate blank, an oriented rectangular grid and finite bounds. A task specifies a public prompt notation and answer region. Each case supplies the entire initial sheet and the required final contents of that region, blanks included. The judge checks it only after execution. Unjudged scratch occupies real space. Require the rendering, including padding, to follow the public notation independently of the solution. A renderer that puts a verdict in a margin has already done the work. For a finite theory take every required case, retaining multiplicities. For a sample the guarantee covers that sample alone.

**State and motion.** Start once at a fixed frame corner. The state between actions consists of the sheet, one focus and a position in a finite written schedule. Fix a rectangular window of relative offsets containing the origin, a port cap $k$ and a fixed number of action and guard sites independent of sheet size. Every sample is relative to the focus. Only a frame test may inspect whether an adjacent site exists without sampling ink. An attempted off-sheet read or step fails. No coordinate, dimension or iteration index is available as data.

**Control by axis.** A block is a finite sequence of writes, unit compass steps, binary choices between blocks, sweeps of blocks and explicit `exit` instructions inside sweeps. A test checks a frame edge, blankness, cell equality or literal equality. Cell equality compares two sampled values over the full cell domain of glyphs plus blank (two blanks are equal and a blank differs from every glyph), while literal equality compares a sampled value with a non-blank glyph literal because blankness has its own test. Its chosen arm may contain the entire remaining strategy. An `exit` skips the rest of the innermost sweep, including its pending forward frame test and advance. Continue immediately after that sweep at the current focus. There are no calls, saved positions or computed jumps. Bound the whole syntax tree including both arms.

A sweep takes one axis for its own advance. Execute its body here. Unless it exits, advance one unit in the stated direction and repeat. Choose in the header whether to test the forward frame and finish at the edge before advancing, or to require the step. **Within the body only the remaining axes are available for motion**, including in both arms of a choice. Reads and deposits still use the full window. Thus a south sweep can walk east and back on each row. Nothing restores the focus. The next row starts directly below wherever the body finished.

Each continuing visit increases the directed coordinate by one, since body motion preserves it. Each axis can be bound only once along a nesting path. Consequently on an $m\times n$ sheet a fixed schedule performs $O(mn)$ elementary events for fixed table and window caps. With no nesting, each static site executes at most $\max(m,n)$ times, giving only $O(m+n)$ events. Even a single deposit per output site then rules out copying arbitrary rectangles as both dimensions grow. These are bounds across increasing physical budgets. The schedule and attention stay fixed. Locality still permits memorization on small sheets.

**One kind of writing.** Select an ordered tuple of $1\ldots k$ distinct sites in the window and a finite set $R$ of glyph tuples of that arity. Sample every port. Require exactly one blank $j$. For observed tuple $u$ take

$$
S_R(u)=\{r\in R:\ r_i=u_i\text{ for every }i\ne j\},\qquad m=|S_R(u)|.
$$

Only $m=1$ permits a deposit, of the missing glyph at $j$. Otherwise fail, even if a global solver could resolve the tie. For example, even parity on every three of four unknown bits forces all four to zero by subtracting equations, yet supplies no legal first retrieval. A singleton unary row plants a constant. Intermediate results are ordinary deposits available to later samples. There is no erasure. Identify equal relations by ordered columns and row set. Each direction needs its own uniqueness check.

Reserve one focus and $\max(2,k)$ glyph slots, reusing the vacant slot for the candidate. Fixed control includes a hole selector, guard outcome for the current arm, schedule position, row cursor and match counter bounded by the table cap. Scan one row at a time against the sampled slots. Clear local data after the action. Bound area including blanks, peak occupied sites including initial ink, window extent, slots, table sizes, description and ticks. A large sheet does not grant a larger reach.

**Attaining the area bound.** On an $m\times 2n$ sheet alternate a source bit and a vacant answer cell in each row. Copy all $mn$ bits. From the northwest corner sweep south. At each visit sweep east, filling each blank from its west neighbor by $R=\{00,11\}$, then sweep west with an empty body. By induction the east sweep sees every pair in order and the west sweep ends at the left edge. The south step therefore starts the same problem on the next row. Exactly $mn$ writes are necessary and sufficient. The two slots and two-cell window suffice. Array indices below implement the focus and frame. The controller sees only local observations.

```python
from itertools import product

def copy(sheet):
    i = j = writes = steps = 0
    while True:
        while True:
            if sheet[i][j] == ".":
                assert j > 0
                bit, = [b for a,b in ("00","11") if a == sheet[i][j-1]]
                sheet[i][j] = bit
                writes += 1
            if j+1 == len(sheet[i]):
                break
            j += 1
            steps += 1
        while j:
            j -= 1
            steps += 1
        if i+1 == len(sheet):
            return writes, steps
        i += 1
        steps += 1

for m,n in product((1,2,7,23), (1,3,8,31)):
    rows = ["".join(str((i+j+i*j)%2) for j in range(n)) for i in range(m)]
    sheet = [list("".join(b+"." for b in row)) for row in rows]
    assert copy(sheet) == (m*n, 2*m*(2*n-1)+m-1)
    assert all("".join(line) == "".join(b*2 for b in row)
               for line,row in zip(sheet,rows))
```

## 2. Two prices for the same work

**Static description $L$.** Count each external signature’s syntax tree once, including unreachable code.

| Written element | Units |
|---|---|
| Write | 1 including the relation choice, plus 1 per ordered port offset |
| Unit step | 1 including direction |
| Sweep | 1 for the header including direction, end convention and implicit advance, plus the body once |
| Guard | 1 including test kind, plus the operands below and the full cost of both arms |
| Guard operands | 1 per direction, offset or literal. Frame uses one direction, blankness one offset, cell equality two offsets and literal equality one offset plus one non-blank glyph literal |
| Explicit `exit` | 1 |
| Stored tables | 1 per row glyph, hence $a\lvert R\rvert$ for each distinct arity-$a$ table across all schedules |

Each offset is one relative site, including the origin. Entry, public geometry, sequencing, block boundaries and empty blocks add zero. These are vocabulary units under fixed caps.

**Execution.** Sum only events actually attempted, stopping at the first failure. Each request pays afresh.

| Event | Machine ticks | Cold cognitive cost |
|---|---:|---:|
| Entry at the starting focus | 1 | 1 |
| Sample one offset | 1 | $1/8$ |
| Retrieval after exactly one sampled blank | $1+\lvert R\rvert$ | $1+m$ |
| Deposit after unique support | 1 | 1 |
| Guard decision selecting an arm | 1 | 1 |
| Frame test, guard or structural | 1 | $1/8$ |
| Unit step, written or implicit, including bounds check | 1 | $1/8$ |
| Explicit `exit` | 0 | 0 |

A write samples all ports in order, checks for one blank, retrieves and deposits. A non-frame guard samples its offsets in written order then decides. A frame guard tests then decides, costing 2 ticks and $9/8$. On normal body completion a frame-checked sweep tests forward **without a guard decision**. At the edge this test alone ends the sweep, otherwise a step follows. A required-step sweep just steps. An explicit `exit` bypasses both test and step. Headers, literal access, blank counting, control transfers and termination add no further cost.

With 100 stored rows and one support, retrieval alone takes 101 ticks and costs two cognitive units. Zero and two supports cost one and three respectively and both fail. This is the [§5 retrieval convention](I1-external-paper-focus-and-cognitive-semantics.md#5-pricing-the-observed-work). Misses consume machine time only.

## 3. One optimization over ink, practices and prerequisites

**Dispatch.** The theory fixes external prompt signatures before search. All cases of a common public board format distinguished by marks on the sheet, including operation glyphs, have **one schedule and one task vertex**. A sampled guard can choose different continuing blocks. Pay for the test, store both blocks and charge the executed path. Neither a case label, an answer mask nor the judge can select code. Separate schedules are admissible only for genuinely distinct external requests declared as separate task types, for example different questions independently communicated to the solver about the same data. Reclassifying visible glyphs or partitioning by desired answer is inadmissible. The legitimacy of that external interface is a semantic input.

**Variables.** Choose jointly the schedules, table identities and rows, hence the scratch histories, plus practice vertices and a partial order on them and the required task vertices. Require every stored row to be used in some required run. Replay every case with the final shared tables under all physical caps. No target feedback during execution. Require each optional vertex to precede a task.

Choose eligible practice lengths in advance. There are two scales of the same work.

* A single writing action can be practiced by relation and hole. Its exercises include **all** uses in that direction, with the actual placements. This assumes that pointing out the ports suffices to transfer fluent sampling across placements. It never discounts travel to those ports.
* A longer spatial practice is a contiguous stretch of the unrolled script. Count one position per whole write (relation, ordered offsets and hole), unit step (direction only, including implicit advances), guard (kind, operands and outcome), structural frame test (direction and result) or explicit `exit` (even at zero cost). Each write includes its samples, retrieval and deposit. Each guard includes its samples or frame test and its decision. A structural edge result ends the sweep in that same position. Entry, headers, iteration boundaries and other control transfers add no positions. Group by identical position sequences, including overlaps, before comparing sampled glyphs.

Require witnesses on at least two distinct public prompts (external signature and initial sheet). Multiplicities and even disjoint repeats within one run cannot establish sharing alone. Once eligible, rehearse all occurrences. Each exercise begins with one charged entry at its actual focus on its actual pre-action sheet and replays the fragment. A task exercise is a complete run.

**Grants and breadth.** For each vertex $v$, mastery grants two sets collected over all its exercises.

* $\mathcal{P}_v$ contains the distinct whole patterns. A single-action practice matches by relation, hole and supported row, independent of placement. For a spatial practice or task use the entire unrolled fragment or task body, respectively, with the ordered sampled values at every position, including blanks. Match these patterns against contiguous stretches by exact equality, ignoring absolute position and unsampled surroundings. A match covers every constituent event except entry, which always remains deliberate.
* $F_v$ contains every distinct pair $(R,r)$ where row $r$ uniquely supported a write in an exercise. A fact covers only the support unit of retrieval (the $m$ term on success), across holes and placements of that same relation.

Set $B_v=|\mathcal{P}_v|+|F_v|$. Charge once per demonstrated pattern and once per demonstrated fact in each vertex, including fluent review. Repeated uses of a fact within the vertex count once even across different patterns or holes. A single task run sweeping 1,000 distinct rows of one table grants one pattern and 1,000 facts, so $B_{\rm task}=1{,}001$.

Fix rational $H\ge 0$ and $0<\rho<1$. Let $M$ be a set of earlier vertices. For pricing, split a successful retrieval into a base unit and a support unit. An event or unit is covered if any grant in $M$ covers it. Price it once at fraction $\rho$ if covered and full price otherwise. This assumes unlimited reuse within the physical caps. With cold weights $w_e$ define

$$
C(x\mid M)=\sum_{e\in x} w_e[1-(1-\rho)\mathbf1_{\text{covered by }M}(e)],
\qquad h_v(M)=\max_{x\in v} C(x\mid M).
$$

Write $M_v$ for strict ancestors and $E$ for covers. Require $h_v(M_v)\le H$ and $h_v(M_v\setminus\{u\})>h_v(M_v)$ for each cover $u\to v$. Removing a maximal ancestor leaves an attainable down-set. More grants only lower costs. Every topological order thus suffices, although other preparations can suffice too. For instance two distinct practices covering the same expensive event could each unlock a task. A chosen order records one sufficient preparation and collapses alternatives. To recover all feasible next steps one must evaluate the ceiling on actual mastered sets. Strict improvement need not mean indispensability for passing $H$.

Minimize over **all these variables together**, with fixed nonnegative rational prices and threshold $c$,

$$
J=bL+t\sum_x T_x+p\max_x P_x+s|V|+e|E|
  +\alpha\sum_{v\in V}B_v+\gamma\sum_{v\in V}(h_v(M_v)-c)_+ .
$$

Here $x$ ranges over required runs and $P$ is area. Write the teaching charge per vertex as $s+\alpha B_v+\gamma(h_v-c)_+$. The working-memory proxy $H$ caps deliberate work on **each** exercise. The hinge prices the hardest remaining exercise per lesson. Use $\alpha>0$ to price breadth independently. With fixed arity and one support per query, a single-action practice of 100 rows has the same cold peak as one of four but costs $192\alpha$ more in breadth (96 more patterns and 96 more facts). A table stored once in $L$ can require several directions to be taught. Conversely, many placements can exercise one pattern. Counting breadth also on tasks prevents hiding a large repertoire by declining to open a practice. The stage and edge prices discourage fragmentation. Description and ticks charge storage and deployment even after mastery.

This preserves public answers and a realizable order under an assumed transfer rule. Derivations with equal observations and prices can tie. The weights and practice lengths are parameters. §5 isolates the effect of each teaching price, including the comparison at $\alpha=0$.

**Constructive search.** Branch on partial joint solutions. Keep unfinished task bodies, shared unknown tables, possible practice boundaries and order constraints in the same branch. Begin with an empty design, using any feasible joint completion as an upper bound. At a forced expensive or repeated stretch, branch on which occurrences to teach together, including none. A shared action imposes common table and hole constraints on as yet unwritten code. A shared passage also unifies relative movements and tests. Permit replacing one difficult action by several linked through blank sites by branching on body length and offsets before fixing its rows. Explore the worst ceiling excess first, then the largest potential aggregate hinge saving net of teaching cost. These priorities may order branches only.

1. Bound each branch using unavoidable description, ticks, stages and covers. A provisional edge can cease to be a cover when a practice is inserted. Count only guaranteed cover costs. For each forced exercise prefix charge entry plus at least $\rho$ times the cold work observed after entry, taking maxima within vertices. Charge full cost where no admissible ancestor can help. For breadth count only patterns and facts already forced distinct within each vertex, or use zero. Ignore unknown future work. Prune if even this preparation violates $H$, if the order cycles, or if the resulting lower bound cannot improve the incumbent. An unresolved sharing choice must receive the most favorable possible sharing in the bound. §5 derives a sharper instance.
2. Extend the next unknown instruction or practice constraint, trying all legal placements, ties to existing tables and fresh tables. Simulate each prompt up to the next uncertainty. At an unsupported one-hole request try each glyph and insert the resulting tuple consistently across tasks. A second support for any earlier request kills the branch. Observed guards select actual continuations. Compare the complete answer at termination. Use the answer only to reject inconsistent choices, equivalently forcing the unique value at a known final answer write. With no value guards occupancy can reject layouts early. Otherwise propagate occupancy only along determined paths.
3. Complete remaining choices including all eligible practice subsets and acyclic orders consistent with the branch. Replay and recompute the objective exactly. Keep the best. Include branches without a proposed sharing constraint and with every legal script so that a poor early diagnosis cannot force a decomposition.

Under finite caps and a finite corpus this terminates. Follow any feasible solution through its script and order choices. At a new request its actual row is available or can be inserted, and no later insertion in that solution can contradict it. Every row eventually appears by the use requirement. Induction on actions gives the same boards and hence the same practice opportunities. Valid lower bounds cannot discard a strictly better completion. Conversely final replay and the order tests witness feasibility. Exhaustion gives the optimum or infeasibility for this class. A time limit gives only an incumbent and the minimum outstanding bound, if tracked.

For $G$ joint script and table-sharing patterns under the caps, alphabet size $d$ and table arities $a_i$, at most $K=\sum_i a_i d^{a_i-1}$ one-hole keys occur per pattern. With fixed simulation order there are at most $d^K$ value leaves. For $q$ possible vertices a crude further factor is $2^q3^{\binom q2}$ for selection and pairwise order choices. These count distinct completions before pruning, assuming each decision is made once. Replay is linear in corpus size for fixed caps and fixed graph, with bounded scans and fragment lengths. Small windows alone do little to control $G$, latent ink or the order factor. No practical scaling or hardness claim follows.

## 4. Demo A · Four stacked rows, one focus

Use rows for two operands, carry and answer. Reserve one leading blank column for overflow. Begin at the upper right, seed the carry there with zero, then sweep west. Exit when the second row is blank. At each other column use the same three occupied sites and a fourth site for either the answer below or the next carry one column left. In reverse the first operand is blank and the low answer bits are given. The first action reconstructs the missing operand bit before the carry action. Copy the final carry into the leading answer cell. The leading answer is produced in both directions.

These tables are specified for the execution test. The sum relation has even parity, so any three entries determine the fourth. The carry is the majority of the three bits. If $a+b+c=s+2c'$ in each column, multiplying by place value and summing cancels the interior carries. This proves the addition invariant and recovery for consistent reverse inputs. It does not make majority uniquely invertible.

At width $n$ the window is four by two, attention is one focus plus four slots, area $4(n+1)$ and final ink $4n+2$. Entry, seed, final guard and copy take 13 ticks. Each active column takes two guard ticks, two 14-tick actions and a step. Cold cost is $17/2+33n/4$. The following standalone Python check exercised 2,728 runs through width five. At width four it printed `.1011/.0110/11100/10001` in row order. The checker tests the tick cap on completed traces since ticks only increase. Both directions end with identical scratch.

```python
from itertools import product
from fractions import Fraction as F

bits = list(product(range(2), repeat=3))
S = [x+(sum(x)%2,) for x in bits]
C = [x+(sum(x)//2,) for x in bits]
def supports(R,u):
    return [r for r in R if all(x=="." or x==str(y) for x,y in zip(u,r))]

assert [len(supports(C,u)) for u in (".010",".000",".001")]==[1,2,0]

def sweep(rows,limit=200):
    B = list(map(list,rows))
    n = len(B[0])-1
    p,T,W = n,1,F(1)
    def put(R,sites):
        nonlocal T,W
        assert len(sites)<=4 and len(set(sites))==len(sites)
        assert all(0<=i<4 and -1<=d<=0 and p+d>=0 for i,d in sites)
        u = [B[i][p+d] for i,d in sites]
        assert u.count(".")==1
        matches = supports(R,u)
        T += len(u)+1+len(R)
        W += F(len(u),8)+1+len(matches)
        r, = matches
        j = u.index(".")
        i,d = sites[j]
        B[i][p+d] = str(r[j])
        T += 1
        W += 1
    put([(0,)],[(2,0)])
    while True:
        T += 2
        W += F(9,8)
        if B[1][p]==".":
            break
        ports = [(0,0),(1,0),(2,0)]
        put(S,ports+[(3,0)])
        put(C,ports+[(2,-1)])
        assert p>0
        p -= 1
        T += 1
        W += F(1,8)
    put([(0,0),(1,1)],[(2,0),(3,0)])
    assert T==13+31*n and W==F(17,2)+F(33,4)*n
    if T > limit:
        raise OverflowError
    return list(map("".join,B))

for n in range(1,6):
    for a,b in product(map("".join,product("01",repeat=n)),repeat=2):
        out = f"{int(a,2)+int(b,2):0{n+1}b}"
        empty = "."*(n+1)
        forward = sweep(["."+a,"."+b,empty,empty])
        reverse = sweep([empty,"."+b,empty,"."+out[1:]])
        assert forward==reverse and forward[3]==out and reverse[0]=="."+a
        assert sum(row.count(".") for row in forward)==2
example = [".1011",".0110",".....","....."]
print("/".join(sweep(example,137)))
for rows in (example, [".....",".0110",".....",".0001"]):
    try:
        sweep(rows,136)
    except OverflowError:
        continue
    raise AssertionError("over budget")
```

## 5. Demo B · When two tasks justify inventing a relation

Fix a five-by-one window on a five-cell vertical sheet. The prompt down the column is $(a,b,\square,c,\square)$ with binary glyphs. Only the last cell is judged. The theory poses two externally spoken questions about each identical sheet, with the eight answers per question in lexicographic order below. Their targets conflict on some identical inputs. Without an external question or an additional visible mark this problem is infeasible. No scratch value, relation or grouping is given.

Use a small exhaustive subproblem. Allow either a single write from the three inputs or a two-write reduction of any pair to the vacant interior cell followed by combining it with the remaining input. Use top-to-bottom input order then the vacant port. Permit independent or shared tables. Eligible optional practices are single actions. Fix $H=9/2$, $\rho=1/8$, $c=1$, $b=t=e=1$, $p=0$, $s=35$ and $\gamma=48$. These illustrative prices make deployment and teaching compete.

**Price the invention before fitting it.** Every input matters to each answer, checked by bit flips below. A direct table needs eight rows. The two direct tables differ. Each first reduction must take both bit values, so the second action also encounters all four pairs. Consequently every ternary table has four rows and every use site exercises the whole table across its task.

| Per task | Schedule units | Table units | Ticks per case | Cold load including entry |
|---|---:|---:|---:|---:|
| Direct | 5 | 32 | 15 | $1+7/2$ |
| Two writes | 8 | at least 12, shareable | 19 | $1+2(27/8)$ |

A direct practice duplicates the task body. Its own cold hinge equals the original task hinge, so adding it cannot pay. No other body can transfer to a direct task. Before breadth each direct task therefore contributes at least $D=37+120+35+\gamma(7/2)$.

For $m>0$ split tasks, even one cold action plus one fully fluent action costs $1+(27/8)(1+\rho)>H$. The earliest split task needs a preceding ternary practice. The earliest such practice costs $1+27/8$ cold. Every split task needs at least one incoming cover and pays at least $1+2\rho(27/8)$ prepared. Even granting perfect sharing, the $m$ tasks together cost at least

$$
8m+12+152m+35(m+1)+m+\gamma(27/8)(1+2m\rho).
$$

This accounts for any order, including task-to-task teaching. First set $\alpha=0$. For one task the bound is $891/2>360$. Thus even an isolated optimizer allowed its own preparation rationally skips every split. For two tasks with $\gamma=0$ it is $439>384$. With $\gamma=48$ it is **682**, below the direct total of 720. Equality requires a single table.

Every task observes all three input bits, giving eight patterns. A direct task adds eight facts. A split task adds four facts per distinct table it uses, even if it calls that table twice. Each ternary practice adds four patterns and four facts. Thus breadth adds $16\alpha$ per direct task and at least $(12m+8)\alpha$ for $m>0$ split tasks with preparation. At $m=2$ the shared fork and direct pair each pay $32\alpha$. At $\alpha=1$ the comparison is **714 against 752**. The fork leads by 38 for every $\alpha\ge0$.

**Exact search within these restrictions.** For each ternary table consider any minimal user in the chosen order. Without a preceding practice of that table one call is entirely cold, violating $H$. Thus every user has that practice as an ancestor by descent. Since its grant covers every call to this table, a task between practice and user cannot further lower the user's peak. Nor can distinct ternary practices teach one another. Strict withdrawal therefore gives precisely the edges from each distinct table practice to its users. Each such edge passes withdrawal. Direct practices can be skipped by dominance. This proves the order reduction for all fits, including mixed plans. The code checks all groupings and table pairs even when the bound alone settles the comparison.

```python
from fractions import Fraction as F
from itertools import product

X = list(product(range(2), repeat=3))
Y = [(0,0,0,0,1,0,0,0), (0,0,0,0,1,1,0,1)]
H, rho = F(9,2), F(1,8)
w = F(27,8)
assert Y[0] != Y[1] and 1+2*rho*w <= H < 1+(1+rho)*w
assert 1+w <= H == 1+F(7,2)

def fits(y):
    assert all(any(y[i]!=y[i^bit] for i in range(8)) for bit in (1,2,4))
    yield ()  # direct table given by zip(X,y)
    tables = list(product(range(2), repeat=4))
    for i,j in ((0,1),(0,3),(1,3)):
        k, = {0,1,3}-{i,j}
        u,v = sorted((k,2))
        for f,g in product(tables, repeat=2):
            for (a,b,c),z in zip(X,y):
                sheet = [a,b,None,c,None]
                sheet[2] = f[2*sheet[i]+sheet[j]]
                sheet[4] = g[2*sheet[u]+sheet[v]]
                if sheet[4] != z:
                    break
            else:
                yield ((i,j),f,g)

def score(plan, gamma=48, alpha=1):
    splits = [set(p[1:]) for p in plan if p]
    m = len(splits)
    d = len(plan)-m
    r = len(set().union(*splits))
    edges = sum(map(len,splits))
    L = 37*d + 8*m + 12*r
    ticks = 8*(15*d+19*m)
    peaks = F(7,2)*d + w*(r+2*rho*m)
    breadth = 16*d + 8*m + 4*edges + 8*r
    return (L+ticks+35*(d+m+r)+edges + gamma*peaks
            + alpha*breadth)

A,B = map(list,map(fits,Y))
assert (len(A),len(B)) == (7,3)
plans = list(product(A,B))
f = (0,0,1,0)
winner = (((0,1),f,f),((1,3),f,f))
for alpha in (0,1):
    assert all(min(score([p],48,alpha) for p in P)==360+16*alpha for P in (A,B))
    assert min(score(p,0,alpha) for p in plans)==384+32*alpha
    best,second = sorted((score(p,48,alpha),p) for p in plans)[:2]
    assert best == (682+32*alpha,winner)
    assert second == (720+32*alpha,((),()))
```

The inferred rows are $000,010,101,110$. Writing $f$ for the unique completion of the third port, the two runs compute $f(f(a,b),c)$ and $f(a,f(b,c))$. The first groups the top two marks, the other groups the second and fourth. The same relation is learned from whole answers. Neither its truth table nor a privileged pair enters the search. The practice has load $35/8$. Each task has load $59/32$, rising to $31/4$ without its sole parent. The fork attains the bound with $L=28$, 304 ticks over the corpus, 107 stage and edge units, and 243 hinge units.

At unit breadth the fork adds 24 task and eight practice obligations. Optimizing each question alone misses the fork, as does joint optimization with zero hinge price at either tested breadth price. The advantage depends on fluent transfer across placements. Geometry and port order here are restricted by hypothesis.

## 6. Demo C · Discovering where to walk, what to write and what to teach

The data below give whole seven-cell prompts and the entire one-cell answer at site 6 (zero-based). Start at the left end. Allow up to six unit steps in either direction and up to two writes, interleaved freely, without guards or sweeps. Use radius two, one to three ordered ports, binary ink and at most four rows per table. Seven occupied sites, three slots, 25 ticks per run and $L\le38$ suffice. Allow single-action practices. Use $H=5,\rho=1/8,c=1$, unit description, tick, edge and breadth prices, stage price 35, hinge price 48 and zero area price.

**Exhaustive search.** Enumerate foci and every legal port permutation. Between writes and from entry, shortest walks dominate detours because only writes can earn credit here. Trailing steps only cost more. Propagate sets of possible dependencies by union. Each input affects the answer by a witnessed bit flip. A missing dependency is fatal since the sheet occupancy and path are value-independent.

With at most two writes of fan-in at most two, reaching three inputs requires both writes to use two operands, the first result to vary, and the remaining independent input to enter the second write. Consequently both calls see all four keys on this complete cube. Try every assignment to the observed keys at each write. Four rows saturate the cap, so exactly equal fitted row sets share a table, even across holes. No larger shared union is possible. Each practice has eight different prompts as witnesses and grants four patterns and four facts. The task samples all three inputs and grants eight patterns plus four facts per distinct table, regardless of hole.

For each fit, enumerate every practice subset and order. With two practices both must precede the task, giving a fork or either chain. In sixty-fourths of a unit a write costs 216, falling to 27 with full transfer or by 56 with fact transfer alone. Every row is exercised, so these prices hold uniformly over cases. The code tests each cover by withdrawal.

```python
from itertools import permutations, product
from fractions import Fraction as F

cases = [(".0.0.0.",0), (".0.0.1.",1), (".0.1.0.",1), (".0.1.1.",0),
         (".1.0.0.",1), (".1.0.1.",0), (".1.1.0.",0), (".1.1.1.",1)]
goal = 6
inputs = {i for i,c in enumerate(cases[0][0]) if c != "."}
assert all(any(a[i]!=b[i] and u!=v and all(a[j]==b[j] for j in inputs-{i})
               for a,u in cases for b,v in cases) for i in inputs)

def layouts(deps, pos=0, steps=0, path=()):
    if goal in deps and deps[goal] == inputs:
        yield path, steps
    if len(path)==2 or goal in deps:
        return
    for q in range(7):
        n = steps + abs(pos-q)
        if n > 6:
            continue
        for k in (1,2,3):
            for ports in permutations(range(max(0,q-2),min(7,q+3)), k):
                gaps = [i for i in ports if i not in deps]
                if len(gaps)!=1:
                    continue
                h, = gaps
                d = set().union(*(deps[i] for i in ports if i!=h))
                yield from layouts({**deps,h:d}, q,n,path+((q,ports,ports.index(h)),))

def fits(path, boards, calls=()):
    if not path:
        if all(b[goal]==y for b,(_,y) in zip(boards,cases)):
            yield calls
        return
    _,ports,j = path[0]
    h = ports[j]
    keys = [tuple(b[i] for i in ports if i!=h) for b in boards]
    domain = sorted(set(keys))
    for values in product((0,1),repeat=len(domain)):
        f = dict(zip(domain,values))
        R = frozenset(x[:j]+(f[x],)+x[j:] for x in domain)
        yield from fits(path[1:],[{**b,h:f[x]} for b,x in zip(boards,keys)],calls+((R,j),))

def orders(calls):
    yield (), ()
    for a in set(calls):
        yield (a,), ((a,None),)
    if len(set(calls))==2:
        a,b = calls
        yield calls, ((a,None),(b,None))
        yield calls, ((a,b),(b,None))
        yield calls, ((b,a),(a,None))

def price(calls,n,P,E):
    # Ancestors of the task (None) are exactly P.
    def load(v,M):
        total = 64 + (8*n if v is None else 0)
        for R,j in (calls if v is None else (v,)):
            total += 27 if (R,j) in M else 216-56*any(S==R for S,_ in M)
        return total
    peak = 0
    for v in (*P,None):
        M = set(P) if v is None else {a for a,b in E if b==v}
        h = load(v,M)
        if h>320 or any(load(v,M-{a})==h for a,b in E if b==v):
            return None
        peak += h-64
    tables = len({R for R,j in calls})
    L = n+8+12*tables
    breadth = 8 + 4*tables + 8*len(P)
    return L + 8*(19+n) + 35*(1+len(P)) + len(E) + breadth + F(48*peak,64)

boards = [{i:int(a[i]) for i in inputs} for a,y in cases]
layouts_seen = fits_seen = scored = legal = 0
best = witness = distinct = None
for path,n in layouts({i:{i} for i in inputs}):
    layouts_seen += 1
    for calls in fits(path,boards):
        fits_seen += 1
        for P,E in orders(calls):
            scored += 1
            J = price(calls,n,P,E)
            if J is not None:
                legal += 1
                if len(set(calls)) > 1 and (distinct is None or J < distinct):
                    distinct = J
                if best is None or J < best:
                    best,witness = J,(path,calls,P,E)
print(layouts_seen,fits_seen,scored,legal,best,distinct,witness)
assert (best,distinct) == (F(1051,2),F(2501,4))
```

The search reached 432 layouts after dependency pruning, 864 exact fits and 4,032 order evaluations, of which 3,168 passed. Both first pairs $(1,3)$ and $(1,5)$ and both scratch sites 2 and 4 occur in fits. There is no time cutoff. The minimum is **$1051/2$**. One minimizer steps to focus 1, writes via sites $(1,2,3)$, walks three steps to focus 4 and writes via $(2,6,5)$. These absolute sites report the trace. The written offsets are $(0,1,2)$ and $(-2,2,1)$. Both calls use $000,011,101,110$ with the middle port vacant. Teach that direction once before the task. The practice peak is $35/8$ and the task peak is $75/32$, rising to $33/4$ without preparation. Description 24, ticks 184, stages and edge 71, breadth 20 (12 task and eight practice) and hinge $453/2$ give the stated total. The best fit requiring distinct (table, hole) pairs costs $2501/4$. Even with the same walks and ink, permuting the second call to $(2,5,6)$ preserves parity but changes the trained direction. A single practice then gives the other call only fact credit. This proves optimality for the stated straight-line class only.

## 7. What would falsify the proposal?

* Run every block with assertions enabled. For width four require 137 ticks and cold cost $83/2$. A 136-tick budget must reject either direction regardless of mastery. Replacing the sum query by a majority query with known inputs 0 and 1 and known output 0 forces the missing input to 0. With known inputs 0 and 0, output 0 gives two supports and output 1 gives none. Both must fail.
* Challenge the joint optimum with every allowed grouping, table identification and order. A feasible Demo B score below 682 at zero breadth price or 714 at unit price (with $\gamma=48$) refutes the bound. A cover that fails strict withdrawal, an unseen row credited as practiced, or a transfer requiring matching physical offsets under a different tariff invalidates use of that score for the changed setting.
* In Demo C replay the winning offsets relative to each visited focus. Changing the second hole must change what mastery covers even if all answers agree.
* Before claiming broader learnability, fix caps and a search budget and require recovery from complete prompt and answer pairs on an independent family needing interior travel and value-dependent exit. Include cases with identical prefixes and different stopping positions. Check all admitted inputs or prove a sweep invariant. Report truncation separately. Neither the specified sweep nor the small joint search establishes this result.
* Do not infer a unique intended strategy from fit. If all examples end before a distinguishing guard is reached, two continuations can agree on every observed board and disagree immediately afterward. Seek distinguishing prompts independently of selection. If success depends on a renderer supplying intermediate results or on overlooking physical or cognitive work, reject the construction for that interface.

This is a conditional optimum for a bounded representation and assumed prices. Whether its practice equivalences predict genuine transfer, and which preparations a chosen DAG leaves unrepresented, remain open.
