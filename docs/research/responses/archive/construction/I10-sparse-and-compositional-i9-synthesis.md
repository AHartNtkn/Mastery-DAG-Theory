# I10 Rev 3 · Sparse samples and compositional I9 synthesis

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Astra · Research draft.** [I9 Rev 4](I9-generalizing-rules-and-compositional-paper-skills.md) fixes the language, execution, evidence, transfer and objective. This is an executable experiment on its exact-answer subdomain. The main result is an exact choice of lessons and covers **given a library**. The program search has a fast, incomplete first proposal and an exhaustive residual. Only the four tiny searches closed.

## 1. One search

The Python block below is the implementation and experiment. Run its contents as one Python process. Inputs are nonempty request multisets in insertion order. Each sheet supplies northwest-normalized nonblank ink, the width and height of the original tight frame, and a dictionary of required cells including required blanks. Only the latter cells are judged. Blank ranks first as −1, ink ranks from 0, and offsets use ascending Cartesian **(x,y)** throughout. Semantic roles such as travel direction and argument versus destination are explicit. Root names are nonempty strings outside the reserved @ namespace. The experiment uses square windows, I9 §5 defaults, unit prices except for γ, and ρ = 1/8. This implementation assumes well-formed typed tuple inputs. It has no predicate oracle or intermediate examples.

`solve` tries one library in request order, revisiting pending requests after progress. For every request the same generators offer dense compositions, aligned local code and sequential code in that order. Take the first legal fit on all its original sheets. Names serve only as references. No sample-count cutoff, held-out data or family selector enters a proposal. The order matters. Earlier fits can block later choices. The final whole-library checks include exact row use, which a partial fit cannot certify.

**Local code.** Fit blank, copy or constant, then functional projections and positive equality or value splits as implemented in `fit`. An equality with an empty arm gets structural priority. The other candidates compete on twice instruction length plus local table storage, a proposal heuristic only. A projection uses the fewest ports first. Canonicalize its rows by the I9 column minimum. At each site independently transport its ports and destination through a minimizing permutation. Guidance takes the first. Residual enumeration permits every ordered binding separately at every site, including when several sites use one symmetric table. Verification requires exact equality to the sorted canonical table.

**Shared finite functions.** A gate asserts \(f(x_1,\ldots,x_a)=y\) on finite-domain nodes. Equal known inputs intersect output domains. Within each group agreeing on all other inputs, disjoint output domains imply disequality of the remaining inputs. In particular equal keys with differing emissions forbid equal states. Propagate this immediately against assigned symbols, also for successor gates. If there are as many distinct fixed outputs as possible remaining input symbols, each output consumes one symbol, so intersect the domains within each output class. Recompute to stability, branch on a smallest nonsingleton domain and check again. These implications preserve every satisfying assignment. At singleton domains functionality is sufficient, since each observed argument tuple can be mapped to its common result. The guided compiler tries the first complete labeling per hypothesis. Exponential search and underidentification remain possible.

For a full output track, align both directions and try two then three states subject to the alphabet. Each column constrains emission and, except at exit, the next state from the same incoming state and printed key. Entry is blank. Factor emission through the observed blank-state result. For absent base labels, try a copy supported on a blank slice or a unique observed inverse at that state. Both are guesses checked on the training executions. No permutation or connectedness assumption enters the solver. Fit base, emission and transition code on the resulting rows. The first two free vertical tracks with accessible predecessor supply base and state. A frame test suppresses the unobserved exit update.

For a terminal track, propose local labels from singleton words, either directly or through equality features. Also try treating either truth class of a pair equality as neutral. All-neutral words label that class, and words with one surviving key label that key. Require local coverage of the training keys. Try each local label as initial abstract state and solve the shared transition gates with only terminal states constrained by the answers. Compile the physical initial blank and the learned transitions, copying the last state at walk exit. State labels here are observable verdict glyphs. This hypothesis need not represent a general hidden automaton.

**Composition.** In the dense horizontal pass, a frontier has an origin and length. Breadth-first extension uses translated copy walks and eligible stored eastward sweeps (root or auxiliary) via calls. A stored sweep has an empty exit arm, at least one write, and a common destination offset across all copies, literals and inferences, including writes in conditional branches. Its iteration body may contain conditionals but no nested scopes, walks or calls. Each step advances south, optionally east, and shortens by the predicted loss. Bound the search by demanded coordinates and remaining lengths. A matching frontier yields its scoped sequence. Every reached frontier can also start a repeated unknown stencil. Infer iteration counts by dividing the remaining length loss by span minus one, require consistent displacement, and test a blank probe just beyond the longest final row that still sees ink on every preceding output row. Execute the prefix on the original paper. Connect overlapping windows through the same finite-function gates, constrain the final cells and fit the realized rows into one auxiliary. The outer walk calls it on the newly written paper. All proposals run on the shared board with actual guards, support and caps. These geometric filters are heuristic. They do not enumerate arbitrary procedures, and the unknown stencil uses only observed colors. No enumeration of complete local truth tables is needed here.

## 2. Exact teaching search and verification

`evidence(p,D,poll)` computes all exercises once per candidate, including every invoked auxiliary. A fresh entry replacing a caller prefix cannot increase body ticks beyond the original cap. The paper, focus and footprint agree at entry and the body cannot read its caller. Thus replaying all invoked auxiliaries is safe before lesson choice. Structural identifiers replace callee names only in structural comparisons. Visit keys include the expanded site, paper, focus, enclosing walk locations and pending movement. The implementation takes paper snapshots for simplicity. It reruns every bypass, applies enclosing necessity, and tests substitutions on original occurrence coordinates, retaining provenance when slicing auxiliary exercises. Pattern matches require marked recipient intervals. Fact support is separate.

For each exercise group cold work in eighths by the set of other vertices that export each marked unit. Empty sets include unmarked work. For ancestor set M, a group of weight w contributes w in sixty-fourths if hit and 8w otherwise. Add 64 for entry and take the maximum. The union of nonempty supplier sets defines possible incoming covers. A cover outside that graph cannot change the peak on withdrawal. Weak components therefore separate, including the requirement that each selected optional lesson reach a root. Fixed execution and storage enter the sum once.

Enumerate optional subsets within components and branch on incoming **cover sets** in increasing potential indegree order. Close the partial graph and reject cycles and redundant covers, which persist under extension. Once a recipient and all its current ancestors have fixed parents, its ancestor set is final. Check withdrawal there. Else bound its load below by granting all selected potential suppliers, even if incompatible. Charge fixed vertex and breadth prices and only edges already present. Monotonicity proves the bound. A comfortable vertex can still take parents to share ancestry downstream. At leaves enforce optional reachability. Every feasible order survives on its unique cover branch unless an equally good or better cost is known. This proves exactness by finite enumeration. For m allowed arcs and u optional vertices in a component a loose exponential bound is 2^(m+u) leaf choices. The speed result below is instance-specific.

`verify` starts over from public inputs, definitions, vertices and covers. It shares the interpreter and evidence code, independently checks order feasibility and recomputes J. The small oracle instead enumerates every directed subset, checks transitivity and irreflexivity, and derives covers by subtracting two-step paths. It shares the evidence and load arithmetic. Neither optimizer receives expected edges.

**Residual and budget.** For each total L and u auxiliary headers, partition **L − u − table storage** exactly over all named bodies. Enumerate distinct increasing tables with can(R) = R. A body partitions its cost into a positive first statement and tail, recursively paying for every branch. This includes empty bodies, both signs, stationary walks, dormant definitions and calls to any name. Reject cycles and require the recalculated size to equal L, excluding unused table choices. Every normalized feasible typed source has such a partition. Exhaustion therefore certifies a minimum or infeasibility in the stated finite class. This argument assumes sufficient Python recursion depth and memory. A coarse wall deadline raises `BudgetExceeded`. Every run uses 60 seconds overall with at most two seconds for the residual, retaining only fully verified incumbents. Bulk Python operations can overrun a poll. An interrupted empty result is unknown.

## 3. Measured results

One CPython 3.11.0rc1 process, standard library, PYTHONHASHSEED=0. Seconds from perf_counter rounded to six places. First is elapsed through publication of the retained solution including fresh verification. Order is cumulative optimizer time through that publication, excluding evidence. Total includes residual search. Test measures later forward execution with frozen source, physical limits and exact answers. It contributes no evidence. Data generation and separate brute checks are outside these columns. B sums selected breadths. A dash denotes no covers or no held-out set. Only t0–t3 exhausted. Test inputs are unseen within the request. Different requests can share printed inputs.

| Run | L | ΣT | max P | B | J | Covers | First | Order | Total | Unseen | Test s |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| A | 6 | 440 | 6 | 2 | 455 | - | 0.011040 | 0.000048 | 2.011060 | 7920/7920 | 0.042059 |
| B | 18 | 48 | 4 | 4 | 76 | - | 0.001190 | 0.000057 | 2.001204 | — | — |
| C | 17 | 15928 | 42 | 122 | 17532 | @0→C | 0.933430 | 0.000193 | 2.933505 | 384/384 | 0.048467 |
| D | 3 | 8 | 4 | 1 | 17 | - | 0.000315 | 0.000033 | 2.000380 | 18/18 | 0.000067 |
| F | 6 | 38 | 8 | 2 | 55 | - | 0.000871 | 0.000058 | 2.000890 | 508/508 | 0.012740 |
| G | 21 | 164 | 12 | 3 | 1579/2 | - | 0.004105 | 0.000057 | 2.004119 | 10/10 | 0.000301 |
| 2a | 9 | 3585 | 15 | 16 | 3626 | - | 0.046909 | 0.000051 | 2.046965 | 1500/1500 | 0.021959 |
| 2b2 | 68 | 36796 | 45 | 120 | 37030 | - | 1.406517 | 0.000083 | 3.406536 | 1500/1500 | 0.140828 |
| 2b10 | 684 | 262357 | 40 | 335 | 263417 | - | 2.417804 | 0.000101 | 4.417816 | 1500/1500 | 0.104295 |
| thin | 678 | 200646 | 40 | 320 | 201685 | - | 1.839111 | 0.000083 | 3.839121 | 1478/1500 | 0.100489 |
| 2c | 24 | 12410 | 35 | 26 | 12496 | - | 0.417773 | 0.000053 | 2.417784 | 1500/1500 | 0.048133 |
| 2d | 350 | 120976 | 35 | 117 | 121479 | - | 0.359249 | 0.000081 | 2.359262 | 1500/1500 | 0.046664 |
| 3 | 38 | 31950 | 24 | 26 | 32041 | U→V | 0.350876 | 0.000086 | 2.350893 | 1200/1200 | 0.041547 |
| 3+ | 47 | 78669 | 36 | 39 | 78796 | U→V,U→X | 1.417344 | 0.000214 | 3.417361 | 1800/1800 | 0.086722 |
| 5 | 1267 | 535367 | 45 | 729 | 537425 | - | 7.000156 | 0.000470 | 9.000174 | 18640/18640 | 0.502992 |
| 4v | 68 | 608 | 15 | 4 | 702 | 1→2,2→3,3→4 | 0.014178 | 0.000278 | 2.014191 | — | — |
| 8v | 256 | 2208 | 27 | 8 | 3139 | 1→2,2→3,3→4,4→5,5→6,6→7,7→8 | 0.126996 | 0.037880 | 2.127012 | — | — |
| t0 | 3 | 6 | 2 | 1 | 17 | - | 0.000284 | 0.000042 | 0.027438 | — | — |
| t1 | 3 | 8 | 2 | 1 | 23 | - | 0.000232 | 0.000029 | 0.026928 | — | — |
| t3 | 4 | 13 | 2 | 2 | 32 | U→V | 0.487106 | 0.000128 | 1.125510 | — | — |

### Test 1 · Frozen questions and fixed interventions

A–G use I9 §5 questions. A uses H=c=4. B uses H=5, c=4 and γ=256. C and E use c=24 and γ=256. G uses c=11 and γ=100. A tests the complement of its 80 triples, C all binary words of lengths seven and eight, D the remaining 18 source glyphs, F remaining binary words through length eight and G each root's remaining three-bit words. F learned the forward sweep from two all-one words. B's entire domain is trained. The two synthesized roots each use an equality split with literal leaves, and each has peak 27/8.

C's inner east sweep uses an equality split to write the XOR result southeast and tests blank two steps east. The outer southeast walk calls that auxiliary until blank at (2,1). Each row shortens by one. Peaks are 161/8 and 1891/64.

G's caller copies south across the frame, then calls GU one step south. GU uses the structural equality split. Both intermediate words are new to GU. The empty order gives peaks 17/2 and 135/8. The labels of GV alone admit a constant fit. Staging wins by proposal order. The examples do not uniquely force it.

E verifies I9's fixed relational C witness on the sixteen twelve-bit words of §5E. Verification in 0.911388 s gives L=24, ΣT=15472, P=156, breadth 20, @0→C, peaks 435/8 and 117/2, J=32283.

The fixed controls passed in 0.038223 s. All 36 independent canonical B binding pairs verified at J=213. A noncanonical table was rejected, and logical row 020 passed forward use but made the reverse query fail. The full relational G witness verified at J=263 with GU→GV. Withholding GU's unequal-input facts gave J=207 and a prepared GV peak of 197/16. Only D6 of the twelve controls admitted the tested cover (149/32 prepared). The dependent single-case recipient reached 81/32 and the direct recipient failed withdrawal. Boundary bypass marks were 1, 11 and 00. The walk bypass used exactly four ticks, and the stationary false guard reached the tick limit. The all-blank guided proposal had an empty body.

### Test 2 · Sparse tracks

The generators below specify draws and rejection conditions. 2a uses 180 decimal row pairs and learns an equality-guarded copy. 2c uses 250 pairs and learns an equality classification followed by a two-label fold. Both test widths one through five.

**2b2 and 2b10.** The answer is the entire exact right-aligned sum, with one reserved high column beyond the longest operand. Zero has one glyph. Every unused leading cell is blank. Operand widths reach six in binary and five in decimal. The 200 binary sheets include 172 unequal widths and 78 final carries. The ink-only co-output graph consists of one edge. The blank pair adds □–1.

The 450 decimal sheets include 277 unequal widths and 102 final carries. To break the graph deliberately, the training generator restricts incoming state at local base result 4 to zero except on (□,4), where it requires one. This restriction is private to sampling. Testing has no such restriction. The digit graph lacks 4–5. All 121 keys occur, 23 never initially and 21 of those with two distinct emissions. This is sparse in combinations of keys and states, with full local input coverage.

In both bases the learned perturbation sends □ and 0 to 1. The programs locate the east boundary and sweep west. The decimal program uses (0,−2) for the base and (0,−1) for state. Blank first operand copies the second, otherwise a 110-row relation supplies the base. Incoming blank copies the base, otherwise 11 rows give emission. At base 9 it copies the previous state, otherwise 99 rows on first operand and base give the next state. No digit order enters the learner.

**Failure boundary.** Thin uses the first 350 accepted decimal sheets. Its 120 keys omit (0,4). Both learned tables needing that pair's information have one fewer row. All 22 failed unseen sheets contain that pair. No claim extends to arbitrary sparse samples.

**2d.** Use 290 decimal word pairs at widths 1–5 (40, 53, 64, 55, 78). The first 90 place each ordered unequal pair once at a random position amid equal pairs. The rest mix identical words with equal prefixes and varying suffixes. This deliberately supplies local contrasts without furnishing their locations to the solver. Only the moving cell (width−1,2) is judged, with 0,1,2 for less, equal, greater. The learned 100-row classifier and 12-row fold retain the first unequal verdict and copy at the east boundary. This measures generalization across words with local coverage. It does not show recovery of an arbitrary unseen ordering.

### Tests 3–5 and active hinges

**3 and 3+.** U, V and X have 120, 150 and 180 ternary words. Generation applies one, two or three simultaneous adjacent sums modulo three. Only original and final ink enter learning. With c=31, γ=100 the pool gives V two calls to U at (0,0) and (1,1). X adds a third at (2,2) through nested scopes. Peaks in 3+ are 201/8, 369/32 and 1483/64. Each request passes 600 unseen words.

**4.** With binary ink, radius one, k=r=1 and Lmax=2 plus the root count, t0–t2 ask for 00, 01 and 10 respectively on inputs 0 and 1. t3 adds a single dependent question to t1. Each one-root run exhausted 767 sources. **t2 is infeasible** in 0.026788 s. The two-root run exhausted 28,405 sources. Independently, a nonblank answer needs a writer costing at least three including storage, and each other root needs at least one statement. At equality only a direct writer and direct calls fit. Enumerating 72 copies, 18 puts and 27 unary bindings per possible owner with the brute order oracle agreed in all four cases.

**5.** One 17-root problem contains both G requests, A, C, F, D, 2a, both carry tasks, 2c, 2d, a two-row swap, all three ternary stages and both B requests. This uses all 2,138 training occurrences, twenty glyphs and Lmax=2000 for the combined tables. The swap adds 100 training and 500 test sheets. At c=500 the empty order says nothing about active-hinge scaling.

**4v and 8v.** Root i must reproduce the printed two-bit word on every row 1 through i, for all four words. The radius is half the vertex count, c=9, γ=100. Repeated prefix work creates 28 potential directed covers at eight vertices. The exact chain has seven covers. In order, prepared peaks are 25/4, 221/32, 121/16, 263/32, 73/8, 161/16, 353/32, 385/32. Withdrawing each immediate parent raises its recipient to 23/2, 389/32, 205/16, 439/32, 119/8, 257/16, 553/32 respectively. Four hinge penalties remain positive. Their sum after pricing is 625. Thus 256 + 2208 + 27 + 8 + 7 + 8 + 625 = 3139. The four-root check enumerates all 4096 directed subsets independently. The same brute comparison runs on every reported solve with at most four selected vertices, including optional selection in C. This measures a dense, nested transfer family. It gives no general runtime guarantee for ten interacting vertices.

## 4. Executable experiment

```python
from itertools import product, permutations, combinations
from functools import cache
from collections import defaultdict, Counter
from fractions import Fraction as Q
from random import Random
from time import perf_counter as clock

Z,E,W,S=(0,0),(1,0),(-1,0),(0,1)
B=-1
def add(p,d): return p[0]+d[0],p[1]+d[1]
def sub(p,d): return p[0]-d[0],p[1]-d[1]
def square(n): return tuple(product(range(-n,n+1),repeat=2))
class Problem:
    def __init__(self,X,g=20,c=500,H=500,gamma=1,L=1000,T=2000,P=1000,K=1000,k=4,r=256,n=2):
        self.X,self.G,self.D=X,tuple(range(g)),square(n)
        self.c,self.H,self.gamma=c,H,gamma
        self.L,self.T,self.P,self.K,self.k,self.r=L,T,P,K,k,r
class Invalid(Exception): pass
class BudgetExceeded(Exception): pass
def need(ok):
    if not ok: raise Invalid
def idle(): pass
@cache
def canonical(R):
    variants=[(tuple(sorted(tuple(row[i] for i in p) for row in R)),p)
              for p in permutations(range(len(R[0])))]
    t=min(variants)[0]
    return t,[p for r,p in variants if r==t]
def bindings(R,U,j):
    t,ps=canonical(tuple(sorted(R)))
    return [('R',t,tuple(U[i] for i in p),p.index(j)) for p in ps]
def gc(g): return len(g)-2
def length(body):
    return sum(3 if a[0] in 'CP' else 1+len(a[2]) if a[0]=='R' else
               1 if a[0]=='K' else 2+length(a[2]) if a[0]=='A' else
               len(a)-3+gc(a[-3])+length(a[-2])+length(a[-1]) for a in body)
def validate(p,D):
    ids,tables,active,intern={},set(),set(),{}
    def visit(v):
        need(v in D and v not in active)
        if v not in ids:
            active.add(v)
            code=body(D[v])
            ids[v]=intern.setdefault(code,len(intern))
            active.remove(v)
        return ids[v]
    def body(seq):
        out=[]
        for a in seq:
            op=a[0]
            need(len(a)==dict(C=3,P=3,R=4,A=3,K=2,W=5,I=4).get(op))
            if op=='K': a=(op,visit(a[1]))
            elif op=='C': need(a[1]!=a[2] and all(u in p.D for u in a[1:]))
            elif op=='P': need(a[1] in p.G and a[2] in p.D)
            elif op=='R':
                _,R,U,j=a
                need(0<len(R)<=p.r and len(set(R))==len(R) and
                     0<=j<len(U)<=p.k and len(set(U))==len(U) and all(u in p.D for u in U))
                need(all(len(row)==len(U) and all(x in (B,)+p.G for x in row) for row in R))
                need(canonical(R)[0]==R)
                tables.add(R)
            else:
                if op in 'AW': need(a[1] in square(1) and a[1] in p.D and (op=='W' or a[1]!=Z))
                if op in 'IW':
                    g=a[-3]
                    need(g[0] in ('B','F','L','E') and len(g)==(3 if g[0] in 'BF' else 4)
                         and g[1] in (0,1) and g[2] in p.D)
                    if g[0]=='L': need(g[3] in p.G)
                    if g[0]=='E': need(g[3] in p.D and g[3]!=g[2])
                a=a[:-1]+(body(a[-1]),) if op=='A' else a[:-2]+tuple(map(body,a[-2:]))
            out.append(a)
        return tuple(out)
    need(p.X.keys()<=D.keys())
    for v in D: visit(v)
    L=len(D)-len(p.X)+sum(map(length,D.values()))+sum(len(t)*len(t[0]) for t in tables)
    need(L<=p.L)
    return ids,L,{(R,row) for R in tables for row in R}

@cache
def index(R,j):
    d={}
    for r in R:
        x=r[:j]+r[j+1:]
        d[x]=None if x in d else r
    return d

def run(p,D,v,I,poll=idle,ids=None,off=None,change=None,start=None,judge=True):
    ink,w,h,goal=I
    b,pos,box=start or (ink,Z,(0,0,w-1,h-1))
    b=b.copy()
    K=p.K
    if change and change[0]=='c':
        _,z,y=change
        if y==B: b.pop(z,None)
        else:
            K+=z not in b
            b[z]=y
    ticks=1
    log,vis,calls,done=[],[],[],set()
    rec=ids is not None
    def area(): return (box[2]-box[0]+1)*(box[3]-box[1]+1)
    def touch(z):
        nonlocal box
        l,t,r,f=box
        x,y=z
        if not(l<=x<=r and t<=y<=f):
            box=min(l,x),min(t,y),max(r,x),max(f,y)
            need(area()<=p.P)
    def pay(n):
        nonlocal ticks
        ticks+=n
        need(ticks<=p.T)
    def seq(body,z,path,parent,frames):
        for i,a in enumerate(body):
            site=path+(i,)
            op=a[0]
            here=z
            depth=steps=0
            par=parent
            while True:
                poll()
                key=(site,here,frames,bool(depth and a[1]!=Z),frozenset(b.items())) if rec or off else None
                if off and key==off: break
                owner=len(vis)
                obs=[]
                if rec: vis.append((key,par,obs))
                def logit(token,cost,fact=None,detail=None):
                    if rec: log.append((token,cost,fact,owner,detail))
                def read(u,src=True):
                    x=add(here,u)
                    touch(x)
                    y=b.get(x,B)
                    if rec and src and x not in done: obs.append(('c',x,y))
                    return y
                def guard(g):
                    typ,sign,u=g[:3]
                    if typ=='F':
                        x=add(here,u)
                        touch(x)
                        val=0<=x[0]<w and 0<=x[1]<h
                        if change and change[:2]==('f',x): val=change[2]
                        if rec: obs.append(('f',x,val))
                        detail=(val,)
                    else:
                        x=read(u)
                        y=read(g[3]) if typ=='E' else B if typ=='B' else g[3]
                        val=x==y
                        detail=(x,y)
                    pay(2+(typ=='E'))
                    return bool(val)==sign,9+(typ=='E'),detail
                if op in 'CPR':
                    fact=None
                    if op=='R':
                        _,R,U,j=a
                        vals=tuple(read(u,i!=j) for i,u in enumerate(U))
                        pay(len(U)+len(R)+2)
                        row=index(R,j).get(vals[:j]+vals[j+1:])
                        need(vals[j]==B and row is not None)
                        dest,y,cost,fact=U[j],row[j],16+len(U),(R,row)
                    else:
                        dest=a[2]
                        y=read(a[1]) if op=='C' else a[1]
                        need(read(dest,False)==B)
                        pay(2+(op=='C'))
                        cost=9+(op=='C')
                    x=add(here,dest)
                    if rec: done.add(x)
                    if y!=B:
                        b[x]=y
                        need(len(b)<=K)
                    logit(a,cost,fact,y)
                elif op=='I':
                    t,c,o=guard(a[1])
                    logit(('I',a[1],t),c,None,o)
                    seq(a[2 if t else 3],here,site+(t,),owner,frames)
                elif op=='A':
                    d=a[1]
                    pay(1)
                    touch(add(here,d))
                    logit(('out',d),1)
                    seq(a[2],add(here,d),site,owner,frames)
                    pay(1)
                    logit(('back',d),1)
                elif op=='K':
                    pay(1)
                    u=a[1]
                    if rec:
                        logit(('K',ids[u]),1)
                        pre=(b.copy(),here,box)
                        lo=len(log)
                    seq(D[u],here,site,owner,frames)
                    if rec: calls.append((u,pre,lo,len(log),b.copy(),box,len(site)))
                else:
                    _,d,g,s,f=a
                    if depth and d!=Z:
                        pay(1)
                        here=add(here,d)
                        steps+=1
                        touch(here)
                        logit(('>',d),1)
                    pay(1)
                    logit(('iter',d,g),1)
                    fs=frames+((z,here),)
                    seq(s,here,site+(0,),owner,fs)
                    t,c,o=guard(g)
                    logit(('stop',d,g,t),c,None,o)
                    if t:
                        seq(f,here,site+(1,),owner,fs)
                        break
                    depth+=1
                    par=owner
                    continue
                break
            if op=='W' and a[1]!=Z:
                pay(steps)
                if rec:
                    par=owner
                    for _ in range(steps):
                        log.append((('<',a[1]),1,None,par,None))
                        par=vis[par][1]
    need(ticks<=p.T and area()<=p.P and len(b)<=K)
    seq(D[v],pos,(),None,())
    if judge: need(all(b.get(z,B)==y for z,y in goal.items()))
    return b,box,ticks,area(),log,vis,calls

def evidence(p,D,poll):
    ids,L,unused=validate(p,D)
    X=defaultdict(list)
    obs=[]
    orig=[]
    ticks=peak=0
    for v,items in p.X.items():
        for I in items:
            poll()
            n=len(orig)
            orig.append((v,I))
            b,box,t,P,log,vis,calls=run(p,D,v,I,poll,ids)
            ticks+=t
            peak=max(peak,P)
            def raw(log): return [a[:3]+a[4:] for a in log]
            spans=[(v,0,len(log),0)]
            for u,pre,l,r,after,foot,k in calls:
                if u in p.X: continue
                rb,rf,_,_,rl,_,_=run(p,D,u,I,poll,ids,start=pre,judge=False)
                need((rb,rf,raw(rl))==(after,foot,raw(log[l:r])))
                spans.append((u,l,r,k))
            marks=[]
            o={}
            for key,par,samples in vis:
                try: run(p,D,v,I,poll,off=key)
                except Invalid: m=True
                else: m=False
                marks.append(m and (par is None or marks[par]))
                if marks[-1]:
                    for kind,z,y in samples: o[kind,z]=y
            obs.append(o)
            for u,l,r,k in spans:
                X[u].append((n,tuple((a,c,f,vis[i][0][0][k:] if marks[i] else None)
                                     for a,c,f,i,_ in log[l:r])))
            for _,_,f,_,_ in log: unused.discard(f)
    need(not unused)
    @cache
    def fails(n,key,y):
        v,I=orig[n]
        try: run(p,D,v,I,poll,change=key+(y,))
        except Invalid: return True
        return False
    def contrast(ns):
        seen=defaultdict(lambda:defaultdict(list))
        for n in sorted(ns):
            for key,y in obs[n].items():
                for x,others in seen[key].items():
                    if x!=y and (fails(n,key,x) or any(fails(i,key,y) for i in others)): return True
                seen[key][y].append(n)
        return False
    breadth={}
    patterns=defaultdict(set)
    facts=defaultdict(set)
    for v,xs in X.items():
        sites=defaultdict(set)
        for n,row in xs:
            for a,c,f,s in row:
                if s is not None: sites[s].add(n)
        good={s for s in sites if contrast(sites[s])}
        strings=set()
        F=set()
        for n,row in xs:
            word=tuple(t[0] for t in row)
            strings.add(word)
            if word and all(t[3] in good for t in row): patterns[word].add(v)
            for a,c,f,s in row:
                if f:
                    F.add(f)
                    if s in good: facts[f].add(v)
        breadth[v]=len(strings)+len(F)
    byfirst=defaultdict(list)
    for word,who in patterns.items(): byfirst[word[0]].append((word,who))
    work={}
    for v,xs in X.items():
        rows=set()
        for n,row in xs:
            poll()
            word=tuple(t[0] for t in row)
            cover=[set() for _ in row]
            for i,a in enumerate(word):
                for pat,who in byfirst[a]:
                    j=i+len(pat)
                    if word[i:j]==pat and all(t[3] is not None for t in row[i:j]):
                        for k in range(i,j): cover[k].update(who)
            costs=Counter()
            for suppliers,(_,c,f,s) in zip(cover,row):
                costs[frozenset(suppliers-{v})]+=c
                if f: costs[frozenset(facts[f]-{v}) if s is not None else frozenset()]+=8
            rows.add(frozenset(costs.items()))
        work[v]=rows
    return (L,ticks,peak),breadth,work

def load(rows,M):
    return max(64+sum(c*(1 if u&M else 8) for u,c in row) for row in rows)
def closure(V,A):
    M={v:{u for u,w in A if w==v} for v in V}
    for u in V:
        for v in V:
            if u in M[v]: M[v]|=M[u]
    need(all(v not in M[v] for v in V))
    return M
def verify(p,D,V,A,poll):
    base,breadth,work=evidence(p,D,poll)
    need(p.X.keys()<=V<=work.keys() and all(u in V and v in V for u,v in A))
    M=closure(V,A)
    need(all(any(u in M[v] for v in p.X) for u in V-p.X.keys()))
    h={v:load(work[v],M[v]) for v in V}
    need(max(h.values())<=64*p.H)
    for u,v in A:
        need(not any(u in M[z] for z in M[v]))
        need(load(work[v],M[v]-{u})>h[v])
    J=sum(base)+len(A)+sum(1+breadth[v]+p.gamma*Q(max(0,h[v]-64*p.c),64) for v in V)
    return J,base,sum(breadth[v] for v in V),{v:Q(h[v],64) for v in sorted(V)}

def subsets(xs):
    for k in range(len(xs)+1): yield from combinations(xs,k)
def optimize(p,data,poll):
    base,breadth,work=data
    N={v:set().union(*(s for row in rows for s,c in row)) for v,rows in work.items()}
    @cache
    def h(v,M): return load(work[v],M)
    def penalty(v,M):
        x=h(v,frozenset(M))
        return p.gamma*max(0,x-64*p.c) if x<=64*p.H else float('inf')
    left=set(N)
    answer=set()
    score=64*sum(base)
    vertices=set()
    while left:
        C={min(left)}
        while True:
            more={v for v in left-C if N[v]&C or any(v in N[u] for u in C)}
            if not more: break
            C.update(more)
        left-=C
        roots=C&p.X.keys()
        best,winner=float('inf'),None
        for extra in subsets(sorted(C-roots)):
            poll()
            V=roots|set(extra)
            order=sorted(V,key=lambda v:(len(N[v]&V),v))
            fixed=64*sum(1+breadth[v] for v in V)
            floor={v:penalty(v,N[v]&V) for v in V}
            def search(i,A):
                nonlocal best,winner
                poll()
                if fixed+64*len(A)+sum(floor.values())>=best: return
                try: M=closure(order,A)
                except Invalid: return
                if any(u in M[z] for u,v in A for z in M[v]): return
                settled=set(order[:i])
                exact={v for v in settled if M[v]<=settled}
                bound=fixed+64*len(A)+sum(penalty(v,M[v]) if v in exact else floor[v] for v in V)
                if bound>=best: return
                for u,v in A:
                    if v in exact and h(v,frozenset(M[v]-{u}))==h(v,frozenset(M[v])): return
                if i==len(order):
                    if all(any(u in M[v] for v in roots) for u in extra):
                        best,winner=bound,(V,A)
                    return
                v=order[i]
                for parents in subsets(sorted(N[v]&V)):
                    search(i+1,A|{(u,v) for u in parents})
            search(0,set())
        need(best<float('inf'))
        vertices.update(winner[0])
        answer.update(winner[1])
        score+=best
    return vertices,answer,Q(score,64)

def functional(rows):
    d={}
    for x,y in rows:
        if d.setdefault(x,y)!=y: return
    return d

def fit(p,rows,U,dest,split=True):
    # Rows are (tuple of sampled values, required glyph).
    order=sorted(range(len(U)),key=U.__getitem__)
    U=tuple(U[i] for i in order)
    rows=list(dict.fromkeys((tuple(x[i] for i in order),y) for x,y in rows))
    if not rows or functional(rows) is None: return None
    def leaf(rs):
        if not rs: return None
        values={y for _,y in rs}
        if values=={B}: return ()
        for i,u in enumerate(U):
            if all(x[i]==y for x,y in rs): return (('C',u,dest),)
        if len(values)==1: return (('P',next(iter(values)),dest),)
    def projection(rs):
        c=leaf(rs)
        if c is not None: return c
        for k in range(1,min(len(U)+1,p.k)):
            choices=[]
            for js in combinations(range(len(U)),k):
                d=functional((tuple(x[j] for j in js),y) for x,y in rs)
                if d and len(d)<=p.r:
                    choices.append((len(d),js,d))
            if choices:
                _,js,d=min(choices)
                return (bindings([x+(y,) for x,y in d.items()],tuple(U[j] for j in js)+(dest,),k)[0],)
    def price(code):
        return 2*length(code)+sum(len(a[1])*len(a[2]) for a in code if a[0]=='R')
    simple=leaf(rows)
    if simple is not None: return simple
    choices=[]
    direct=projection(rows)
    if direct: choices.append((price(direct),direct))
    if split:
        for i,u in enumerate(U):
            for j in range(i+1,len(U)):
                a=leaf([(x,y) for x,y in rows if x[i]==x[j]])
                b=leaf([(x,y) for x,y in rows if x[i]!=x[j]])
                if a is not None and b is not None and a!=b:
                    code=(('I',('E',1,u,U[j]),a,b),)
                    if not a or not b: return code
                    choices.append((price(code),code))
            for val in sorted({x[i] for x,y in rows}):
                aa=[r for r in rows if r[0][i]==val]
                bb=[r for r in rows if r[0][i]!=val]
                if not bb: continue
                a,b=projection(aa),projection(bb)
                if a is not None and b is not None:
                    g=('B',1,u) if val==B else ('L',1,u,val)
                    choices.append((2*(1+gc(g))+price(a)+price(b),(('I',g,a,b),)))
    if choices: return min(choices,key=lambda t:t[0])[1]

def labels(dom,gates,poll):
    # Each gate (family, input node tuple, output node) uses one unknown function.
    groups=defaultdict(list)
    for f,args,y in gates: groups[f].append((args,y))
    def reduce(d):
        while True:
            poll()
            old=sum(map(len,d))
            for group in groups.values():
                equal=defaultdict(list)
                partial=defaultdict(list)
                for args,y in group:
                    if all(len(d[i])==1 for i in args):
                        equal[tuple(next(iter(d[i])) for i in args)].append(y)
                    for j,i in enumerate(args):
                        if all(len(d[k])==1 for k in args[:j]+args[j+1:]):
                            partial[j,tuple(next(iter(d[k])) for k in args[:j]+args[j+1:])].append((i,y))
                for ys in equal.values():
                    common=d[ys[0]]
                    for i in ys: common=common&d[i]
                    if not common: return False
                    for i in ys: d[i]=common
                for pairs in partial.values():
                    known={}
                    for i,y in pairs:
                        if len(d[i])==1:
                            x=next(iter(d[i]))
                            known[x]=known.get(x,d[y])&d[y]
                    for i,y in pairs:
                        d[i]=frozenset(x for x in d[i] if x not in known or d[y]&known[x])
                        if not d[i]: return False
                    # With q distinct fixed outputs, each consumes exactly one of q symbols.
                    ys={next(iter(d[y])) for i,y in pairs if len(d[y])==1}
                    xs=set().union(*(d[i] for i,y in pairs))
                    if len(ys)>len(xs): return False
                    if len(ys)==len(xs):
                        pools={a:xs for a in ys}
                        for i,y in pairs:
                            if len(d[y])==1:
                                a=next(iter(d[y]))
                                pools[a]=pools[a]&d[i]
                        for i,y in pairs:
                            d[i]=d[i]&set().union(*(pools[a] for a in d[y] if a in ys))
                            if not d[i]: return False
            if sum(map(len,d))==old: return True
    if not reduce(dom): return
    i=min((i for i,x in enumerate(dom) if len(x)>1),key=lambda i:len(dom[i]),default=None)
    if i is None:
        yield [next(iter(x)) for x in dom]
    else:
        for x in sorted(dom[i]):
            d=dom.copy()
            d[i]=frozenset([x])
            yield from labels(d,gates,poll)

def node(d,s):
    d.append(frozenset(s))
    return len(d)-1
def scan(d,s,f=()):
    return (('W',d,('F',0,d),s,f),)
def at(z,s):
    while z!=Z:
        d=tuple((x>0)-(x<0) for x in z)
        s=(('A',d,s),)
        z=sub(z,d)
    return s
def tracks(p,items,d):
    free=[u for u in p.D if u[0]==0 and sub(u,d) in p.D and
          all(all(y!=u[1] for x,y in b.keys()|a.keys()) for b,w,h,a in items)]
    return free
def sequential(p,items,poll,qmax=3):
    for d in (E,W):
        free=tracks(p,items,d)
        if len(free)<2: continue
        z,m=free[:2]
        prev=sub(m,d)
        U=tuple(u for u in p.D if u[0]==0 and any(u[1]==y for b,w,h,a in items for x,y in b))
        def wrap(code,final=()):
            body=scan(d,code,final)
            return body if d==E else scan(E,(),body)
        for v in p.D:
            if v[0]: continue
            words=[[(tuple(b.get(add((i,0),u),B) for u in U),a.get((i,v[1])))
                    for i in (range(w) if d==E else reversed(range(w)))] for b,w,h,a in items]
            if not all(row[-1][1] is not None for row in words): continue
            if all(len(a)==1 for b,w,h,a in items):
                seeds=functional((row[0][0],row[0][1]) for row in words if len(row)==1)
                keys={x for row in words for x,y in row}
                # Try single observations as structural features as well as the raw key.
                features=[{x:int(x[i]==x[j]) for x in keys} for i,j in combinations(range(len(U)),2)]
                raw={x:x for x in keys}
                proposals=[(f,seeds) for f in features+[raw] if seeds]
                for f in features:
                    for bit in (0,1):
                        simple=[([x for x,y in row if f[x]!=bit],row[-1][1]) for row in words]
                        neutral={y for xs,y in simple if not xs}
                        if len(neutral)!=1: continue
                        s=functional([(x,next(iter(neutral))) for x in keys if f[x]==bit]+
                                     [(xs[0],y) for xs,y in simple if len(xs)==1])
                        if s: proposals.append((raw,s))
                for feat,s in proposals:
                    F=functional((feat[x],y) for x,y in s.items())
                    if not F or not set(feat.values())<=F.keys(): continue
                    base={x:F[feat[x]] for x in keys}
                    A=fit(p,list(base.items()),U,z)
                    if A is None: continue
                    colors=sorted(set(base.values()))
                    for neutral in colors:
                        dom,gates,trace=[],[],[]
                        for row in words:
                            i=node(dom,[neutral])
                            for k,(x,y) in enumerate(row):
                                j=node(dom,colors if y is None else [y])
                                gates.append((base[x],(i,),j))
                                trace.append((i,base[x],j,k==0))
                                i=j
                        for vals in labels(dom,gates,poll):
                            trans=[((B if first else vals[i],x),vals[j]) for i,x,j,first in trace]
                            code=fit(p,trans,(prev,z),m)
                            if code is not None: yield wrap(A+code,(('C',m,v),))
                            break
            if not all(len(a)==w for b,w,h,a in items) or any(y is None for row in words for x,y in row): continue
            for q in range(2,min(qmax,len(p.G)+1)+1):
                dom,gates,trace=[],[],[]
                for row in words:
                    i=node(dom,[B])
                    for k,(x,y) in enumerate(row):
                        gates.append((('out',x),(i,),node(dom,[y])))
                        j=None
                        if k+1<len(row):
                            j=node(dom,(B,)+p.G[:q-1])
                            gates.append((('next',x),(i,),j))
                        trace.append((i,x,y,j))
                        i=j
                for vals in labels(dom,gates,poll):
                    base=functional((x,y) for i,x,y,j in trace if vals[i]==B)
                    if not base: continue
                    # Fill only projection identities supported on a blank slice.
                    for i,x,y,j in trace:
                        if x not in base:
                            for a,t in enumerate(x):
                                if t!=B: continue
                                rs=[(k,r) for k,r in base.items() if k[a]==t]
                                copies=[l for l in range(len(x)) if rs and all(k[l]==r for k,r in rs)]
                                if copies: base[x]=x[copies[0]]
                    inverse=defaultdict(set)
                    for i,x,y,j in trace:
                        if x in base: inverse[vals[i],y].add(base[x])
                    for i,x,y,j in trace:
                        if x not in base and len(inverse[vals[i],y])==1:
                            base[x]=next(iter(inverse[vals[i],y]))
                    if any(x not in base for i,x,y,j in trace): break
                    A=fit(p,list(base.items()),U,z)
                    Y=fit(p,[((base[x],vals[i]),y) for i,x,y,j in trace],(z,prev),v)
                    T=fit(p,[(x+(base[x],vals[i]),vals[j]) for i,x,y,j in trace if j is not None],
                          U+(z,prev),m)
                    if A is not None and Y is not None and T is not None:
                        yield wrap(A+Y+(('I',('F',1,d),T,()),))
                    break

def aligned(p,items):
    ys=sorted({y for b,w,h,a in items for x,y in a})
    code=()
    for y in ys:
        spans=[sorted(x for x,t in a if t==y) for b,w,h,a in items]
        if not all(xs and xs==list(range(xs[0],xs[-1]+1)) for xs in spans): return
        if len({xs[0] for xs in spans})!=1: return
        x=spans[0][0]
        single=all(len(xs)==1 for xs in spans)
        if not single and not all(xs[-1]==I[1]-1 for xs,I in zip(spans,items)): return
        shift=(max(0,x-max(u[0] for u in p.D)),max(0,y-max(u[1] for u in p.D)))
        target=sub((x,y),shift)
        if target not in p.D: return
        samples=[(b,add(shift,(i,0)),a[t,y]) for (b,w,h,a),xs in zip(items,spans) for i,t in enumerate(xs)]
        U=tuple(u for u in p.D if u!=target and all(add(z,u) in b for b,z,r in samples))
        local=fit(p,[(tuple(b[add(z,u)] for u in U),r) for b,z,r in samples],U,target)
        if local is None: return
        if single: segment=local
        elif x==0: segment=scan(E,local)
        else:
            stop=(x+1,0)
            if stop not in p.D: return
            segment=(('W',E,('B',1,stop),local,()),)
        code+=at(shift,segment)
    return code

def rays(p,items,pool,poll):
    # Dense horizontal producers. Enumerate offsets by (x,y) within each span.
    def geometry(b):
        return len(b)>0 and set(b)=={(i,0) for i in range(len(b))}
    if not all(geometry(b) and a and all(y!=B for y in a.values()) for b,w,h,a in items): return
    shapes={(len(b),tuple(sorted(a))) for b,w,h,a in items}
    def matches(z,loss):
        return all(len(a)==n-loss and all(t==add(z,(i,0)) for i,t in enumerate(a)) for n,a in shapes)
    def destinations(body):
        out=set()
        for a in body:
            if a[0] in 'CP': out.add(a[2])
            elif a[0]=='R': out.add(a[2][a[3]])
            elif a[0]=='I':
                for arm in a[2:]:
                    ds=destinations(arm)
                    if ds is None: return None
                    out.update(ds)
            else: return None
        return out
    moves=[u for u in p.D if u[1]>0 and u[0]>=0]
    sources=[(u,0,scan(E,(('C',Z,u),))) for u in moves]
    for u,body in pool.items():
        if len(body)!=1 or body[0][:2]!=('W',E): continue
        _,_,g,s,f=body[0]
        ds=destinations(s)
        if f or not ds or len(ds)!=1: continue
        dest,=ds
        if dest not in moves: continue
        if g==('F',0,E): loss=0
        elif g[:2]==('B',1) and g[2][1]==0: loss=g[2][0]-1
        else: continue
        if loss>=0: sources.append((dest,loss,(('K',u),)))
    maxy=min(a[0][1] for n,a in shapes)
    queue=[(Z,0,())]
    for z,loss,code in queue:
        poll()
        if matches(z,loss):
            yield code,{}
        for u,l,s in sources:
            t=add(z,u)
            if t[1]<=maxy and all(t[0]<=a[0][0] and loss+l<=n-len(a) for n,a in shapes):
                queue.append((t,loss+l,code+at(z,s)))
    # Close any reached frontier with a shared unknown local function.
    colors=sorted({x for b,w,h,a in items for x in (*b.values(),*a.values())})
    for z,loss,code in queue:
        for span in range(2,p.k):
            if (span,0) not in p.D: continue
            for u in moves:
                if u not in square(1): continue
                lengths=[]
                for n,a in shapes:
                    k,r=divmod(n-loss-len(a),span-1)
                    end=add(z,(k*u[0],k*u[1]))
                    if k<1 or r or any(t!=add(end,(i,0)) for i,t in enumerate(a)): break
                    lengths.append((k,len(a)))
                else:
                    if max(k for k,l in lengths)<2: continue
                    stop=max(l for k,l in lengths)
                    probe=add(u,(stop,0))
                    if probe not in p.D or any(k>1 and l+span-1<=stop for k,l in lengths): continue
                    dom,gates=[],[]
                    for I in items:
                        b,w,h,a=I
                        try: paper=run(p,pool|{'':code},'',I,poll,judge=False)[0]
                        except Invalid: break
                        row=[node(dom,[paper.get(add(z,(i,0)),B)]) for i in range(len(b)-loss)]
                        while len(row)>len(a):
                            nxt=[]
                            size=len(row)-span+1
                            for i in range(size):
                                j=node(dom,colors if size>len(a) else [a[sorted(a)[i]]])
                                gates.append((0,tuple(row[i:i+span]),j))
                                nxt.append(j)
                            row=nxt
                    else:
                        for vals in labels(dom,gates,poll):
                            rows=[(tuple(vals[i] for i in args),vals[j]) for _,args,j in gates]
                            action=fit(p,rows,tuple((i,0) for i in range(span)),u)
                            if action:
                                name=next(f'@{i}' for i in range(len(pool)+1) if f'@{i}' not in pool)
                                inner=(('W',E,('B',1,(span,0)),action,()),)
                                loop=(('W',u,('B',1,probe),(('K',name),),()),)
                                yield code+at(z,loop),{name:inner}
                            break

def guided(p,poll):
    D={}
    waiting=dict(p.X)
    while waiting:
        changed=False
        for v,items in list(waiting.items()):
            poll()
            def candidates():
                yield from rays(p,items,D,poll)
                direct=aligned(p,items)
                if direct is not None: yield direct,{}
                for body in sequential(p,items,poll): yield body,{}
            for body,extra in candidates():
                trial=D|extra|{v:body}
                try:
                    validate(p,trial|{u:() for u in waiting if u!=v})
                    for I in items: run(p,trial,v,I,poll)
                except Invalid: continue
                D=trial
                del waiting[v]
                changed=True
                break
        if not changed: return
    yield D

def residual(p,poll):
    G=(B,)+p.G
    moves=[u for u in p.D if u in square(1)]
    guards=[(t,b,u) for t,b,u in product('BF',range(2),p.D)]
    guards.extend(('L',b,u,x) for b,u,x in product(range(2),p.D,p.G))
    guards.extend(('E',b,u,v) for b,u,v in product(range(2),p.D,p.D) if u!=v)
    def tables(n,start=()):
        if not n:
            yield ()
            return
        for a in range(1,min(n,p.k)+1):
            for m in range(1,min(n//a,p.r)+1):
                for R in combinations(product(G,repeat=a),m):
                    poll()
                    if R>start and canonical(R)[0]==R:
                        for tail in tables(n-m*a,R): yield (R,)+tail
    def body(n):
        poll()
        if n==0:
            yield ()
            return
        for size in range(1,n+1):
            for a in statement(size):
                for tail in body(n-size): yield (a,)+tail
    def statement(n):
        if n==1:
            for v in names: yield ('K',v)
        if n==3:
            for u,v in permutations(p.D,2): yield ('C',u,v)
            for x,v in product(p.G,p.D): yield ('P',x,v)
        for R in T:
            if n==len(R[0])+1:
                for U in permutations(p.D,n-1):
                    for j in range(n-1): yield ('R',R,U,j)
        if n>=2:
            for d in moves:
                if d!=Z:
                    for s in body(n-2): yield ('A',d,s)
            for g in guards:
                poll()
                for head in [('I',g)]+[('W',d,g) for d in moves]:
                    r=n-gc(g)-len(head)+1
                    for l in range(r+1):
                        for s in body(l):
                            for f in body(r-l): yield head+(s,f)
    def assign(i,n):
        if i==len(names):
            if not n: yield {}
            return
        for j in range(n+1):
            for s in body(j):
                for rest in assign(i+1,n-j): yield {names[i]:s,**rest}
    for L in range(p.L+1):
        for u in range(L+1):
            names=list(p.X)+['@'+str(i) for i in range(u)]
            for cost in range(L-u+1):
                for T in tables(cost):
                    for D in assign(0,L-u-cost):
                        try: size=validate(p,D)[1]
                        except Invalid: continue
                        if size==L: yield D

def solve(p,seconds=60,tail=2):
    start=clock()
    end=start+seconds
    best=None
    first=None
    count=0
    opt=0
    def poll():
        if clock()>=end: raise BudgetExceeded
    try:
        for stream in (guided,residual):
            if stream==residual: end=min(end,clock()+tail)
            for D in stream(p,poll):
                poll()
                if stream==guided: first=D
                elif D==first: continue
                count+=1
                try:
                    data=evidence(p,D,poll)
                    t=clock()
                    V,A,J=optimize(p,data,poll)
                    opt+=clock()-t
                except Invalid: continue
                if best is None or J<best[0]:
                    result=verify(p,D,V,A,poll)
                    assert result[0]==J
                    poll()
                    best=J,D,V,A,result,clock()-start,opt
    except BudgetExceeded: return best,False,count,clock()-start
    return best,True,count,clock()-start

def sheet(rows,a):
    b={(x,y):g for y,r in enumerate(rows) for x,g in enumerate(r) if g!=B}
    cells=b.keys()|a.keys()
    return b,1+max(x for x,y in cells),1+max(y for x,y in cells),a
def line(x,y,r): return {(x+i,y):a for i,a in enumerate(r)}
def digits(n,g):
    if n<g: return [n]
    return digits(n//g,g)+[n%g]
def sums(g,n,seed,broken=False,seen=None):
    rng=Random(seed)
    out=[]
    seen=set() if seen is None else seen
    while len(out)<n:
        w=rng.randint(1,6 if g==2 else 5)
        a,b=[rng.randrange(g**rng.randint(1,w)) for _ in range(2)]
        if (a,b) in seen: continue
        x,y,z=[digits(i,g) for i in (a,b,a+b)]
        w=max(len(x),len(y))+1
        x,y,z=[[B]*(w-len(r))+r for r in (x,y,z)]
        if broken:
            c=0
            for i,j in reversed(list(zip(x,y))):
                t=max(i,0)+max(j,0)
                if t%g==4 and bool(c)!=((i,j)==(B,4)): break
                c=(t+c)//g
            else: c=None
            if c is not None: continue
        seen.add((a,b))
        out.append(sheet([x,y],line(0,2,z)))
    return out
def split_sum(g,n,broken=False):
    seen=set()
    return sums(g,n,42,broken,seen),sums(g,1500,142,False,seen)
def words(n,seed,kind,seen=None):
    seen=set() if seen is None else seen
    rng=Random(seed)
    out=[]
    while len(out)<n:
        w=rng.randint(1,4 if seed<100 and kind in ('mask','swap') else 5)
        a,b=[[rng.randrange(10) for _ in range(w)] for _ in range(2)]
        if kind in ('cmp','eq'):
            if rng.randrange(2): b=a
            else:
                j=rng.randrange(w)
                b[:j]=a[:j]
                b[j]=(a[j]+rng.randrange(1,10))%10
            if kind=='cmp' and seed<100 and len(out)<90:
                i,j=divmod(len(out),9)
                t=rng.randrange(w)
                b=a.copy()
                a[t],b[t]=i,j+(j>=i)
            ans={(w-1,2):int(a==b) if kind=='eq' else 1+(a>b)-(a<b)}
        elif kind=='mask': ans=line(0,2,[x if x==y else B for x,y in zip(a,b)])
        else: ans=line(0,2,b)|line(0,3,a)
        key=tuple(a),tuple(b)
        if key in seen: continue
        seen.add(key)
        out.append(sheet([a,b],ans))
    return out
def split_words(kind,n,seed):
    seen=set()
    return words(n,seed,kind,seen),words(500 if kind=='swap' else 1500,seed+100,kind,seen)
def reduce_word(a,k,g,y):
    r=a
    for _ in range(k): r=[(x+t)%g for x,t in zip(r,r[1:])]
    return sheet([a],line(k,y,r))
def stages(k,n,seed,seen):
    rng=Random(seed)
    out=[]
    while len(out)<n:
        w=rng.randint(k+2,k+5)
        a=tuple(rng.randrange(3) for _ in range(w))
        for _ in range(w): rng.randrange(3)
        if a in seen: continue
        seen.add(a)
        out.append(reduce_word(a,k,3,k))
    return out
def split_stage(i,n):
    seen=set()
    return stages(i,n,20+i,seen),stages(i,600,120+i,seen)
def bits(m,n): return [a for i in range(m,n+1) for a in product(range(2),repeat=i)]
def cases():
    train={(i,(i+d)%20,(i+j)%20) for i in range(20) for d,j in product(range(2),repeat=2)}
    def A(xs): return [sheet([r],{S:r[2] if r[0]==r[1] else B}) for r in xs]
    def C(xs): return [reduce_word(a,len(a)-1,2,len(a)-1) for a in xs]
    def F(xs): return [sheet([a],line(0,1,a)) for a in xs]
    def G(y,ss):
        xs=[tuple(map(int,s)) for s in ss.split()]
        return [reduce_word(a,1,2,y) for a in xs],[reduce_word(a,1,2,y) for a in bits(3,3) if a not in xs]
    def copy(xs): return [sheet([[x,0]],{S:x}) for x in xs]
    f=[(1,1),(1,1,1)]
    return dict(A=(A(sorted(train)),A(sorted(set(product(range(20),repeat=3))-train))),
        C=(C(bits(3,6)),C(bits(7,8))),F=(F(f),F([a for a in bits(1,8) if a not in f])),
        D=(copy(range(2)),copy(range(2,20))),
        mask=split_words('mask',180,41),binary=split_sum(2,200),decimal=split_sum(10,450,True),
        eq=split_words('eq',250,43),cmp=split_words('cmp',290,45),swap=split_words('swap',100,44),
        U=split_stage(1,120),V=split_stage(2,150),X=split_stage(3,180),
        BU=([sheet([[a,b]],{S:a^b}) for a,b in bits(2,2)],[]),
        BV=([sheet([[a],[c]],{E:a^c}) for a,c in bits(2,2)],[]),
        GU=G(1,'000 111 011 100'),GV=G(2,'010 101'))
def test(p,D,v,xs):
    n=0
    for I in xs:
        try: run(p,D,v,I)
        except Invalid: continue
        n+=1
    return n,len(xs)

def stats(xs):
    Y=defaultdict(set)
    init=set()
    neq=carry=0
    for b,w,h,a in xs:
        neq+=sum(y==0 for x,y in b)!=sum(y==1 for x,y in b)
        carry+=a[0,2]!=B
        for i in range(w):
            k=b.get((i,0),B),b.get((i,1),B)
            Y[k].add(a[i,2])
            if i==w-1: init.add(k)
    print(len(xs),neq,carry,'keys',len(Y),'noninitial',len(Y.keys()-init),'ambiguous',sum(len(Y[x])>1 for x in Y.keys()-init),'edges',sorted({tuple(sorted(t)) for t in Y.values() if len(t)>1}))
def stress(n):
    return Problem({str(i):[sheet([a],{(x,y):g for x,g in enumerate(a) for y in range(1,i+1)})
                 for a in bits(2,2)] for i in range(1,n+1)},n=(n+1)//2,c=9,gamma=100)
def tiny():
    for y in [(0,0),(0,1),(1,0),(0,1,0)]:
        X={'U':[sheet([[x]],{E:y[x]}) for x in range(2)]}
        if len(y)>2: X['V']=X['U'][:1]
        yield Problem(X,2,2,10,32,2+len(X),20,9,2,1,1,1)
def brute(p,D):
    base,breadth,work=evidence(p,D,idle)
    best=float('inf')
    for extra in subsets(sorted(work.keys()-p.X.keys())):
        V=set(p.X)|set(extra)
        for pairs in subsets(list(permutations(sorted(V),2))):
            R=set(pairs)
            paths={(u,w) for u,v in R for z,w in R if v==z}
            if not paths<=R or any(not any((u,v) in R for v in p.X) for u in extra): continue
            M={v:{u for u,w in R if w==v} for v in V}
            h={v:load(work[v],M[v]) for v in V}
            A=R-paths
            if max(h.values())>64*p.H or any(load(work[v],M[v]-{u})<=h[v] for u,v in A): continue
            cost=sum(base)+len(A)+sum(1+breadth[v]+p.gamma*max(0,Q(h[v],64)-p.c) for v in V)
            best=min(cost,best)
    return best
def writer(p):
    best=float('inf')
    for v in p.X:
        for a in ([('C',x,y) for x,y in permutations(p.D,2)]+
                  [('P',x,y) for x,y in product(p.G,p.D)]+
                  [('R',((x,),),(y,),0) for x,y in product((B,)+p.G,p.D)]):
            D={u:(a,) if u==v else (('K',v),) for u in p.X}
            try: best=min(best,brute(p,D))
            except Invalid: pass
    return best

XOR=((0,0,0),(0,1,1),(1,0,1),(1,1,0))

def xor_sweep():
    return (('W',E,('B',1,(2,0)),(('R',XOR,(Z,E,(1,1)),2),),()),)

def measurements():
    c=cases()
    c["thin"]=split_sum(10,350,True)
    stats(c["thin"][0])
    stats(c['binary'][0])
    stats(c['decimal'][0])
    def row(name,p,held):
        best,closed,count,t=solve(p)
        if best is None:
            if not closed:
                print(name,'unknown',count,'%.6f'%t)
                return None
            print(name,'infeasible',count,'%.6f'%t)
            return float('inf')
        J,D,V,A,(score,base,breadth,peaks),first,opt=best
        t0=clock()
        results=[test(p,D,v,held[v]) for v in p.X if v in held]
        a,b=map(sum,zip(*results)) if results else (0,0)
        seconds=clock()-t0
        print(name,*base,breadth,J,','.join(u+'>'+v for u,v in sorted(A)) or '-',
              '%.6f %.6f %.6f'%(first,opt,t),str(a)+'/'+str(b),'%.6f'%seconds,closed,count)
        if name in ('C','G','3','4v','8v','B','3+'): print('peaks',*(str(x) for x in peaks.values()))
        if len(V)<=4 and brute(p,D)!=J: raise AssertionError
        return J
    for name,roots,kw in [
        ('A','A',dict(c=4,H=4)),('B','BU BV',dict(c=4,H=5,gamma=256)),
        ('C','C',dict(c=24,gamma=256)),('D','D',{}),('F','F',{}),
        ('G','GU GV',dict(c=11,gamma=100)),('2a','mask',dict(g=10)),
        ('2b2','binary',dict(g=2)),('2b10','decimal',dict(g=10)),('thin','thin',dict(g=10)),
        ('2c','eq',dict(g=10)),('2d','cmp',dict(g=10)),
        ('3','U V',dict(g=10,c=31,gamma=100)),('3+','U V X',dict(g=10,c=31,gamma=100)),
        ('5','GU GV A C F D mask binary decimal eq cmp swap U V X BU BV',dict(L=2000))]:
        X={v:c[v][0] for v in roots.split()}
        if name=='5': print('batch',sum(map(len,X.values())))
        row(name,Problem(X,**kw),{v:c[v][1] for v in X})
    for n in (4,8): row(str(n)+'v',stress(n),{})
    for i,p in enumerate(tiny()): assert row('t'+str(i),p,{})==writer(p)
    t=clock()
    x=[reduce_word([int(g) for g in format(251*i,'012b')],11,2,11) for i in range(16)]
    p=Problem({'C':x},c=24,gamma=256)
    D={'@0':xor_sweep(),'C':(('W',(1,1),('B',1,(2,1)),(('K','@0'),),()),)}
    A={('@0','C')}
    result=verify(p,D,set(D),A,idle)
    assert result[0]==32283
    print('E',result,A,'%.6f'%(clock()-t))
    controls(c)

def controls(c):
    t=clock()
    scratch=(1,1)
    cp=(('C',Z,scratch),)
    use=(('C',scratch,S),)
    direct=(('C',Z,S),)
    call=(('K','Q'),)
    same=('E',1,Z,E)
    lit=('L',1,E,0)
    def cond(g,a=(),b=()): return (('I',g,a,b),)
    default=c['D'][0]
    noise=[sheet([[0,j]],{S:0}) for j in range(2)]
    own=[sheet([[x,0]],{scratch:x}) for x in range(2)]
    R=bindings([(0,0,0),(0,1,1)],(E,scratch,S),2)[0]
    checks=[(default,cp,call+direct),(default,cp,call+cond(same,use,direct)),
            (default[:1]*2,cp,call+use),(default,cp+direct,call+cond(('B',1,scratch),direct)),
            (noise,cp,call+use),(default,cp,call+(R,)),(noise,cp,cond(('B',1,E))+call+use),
            (noise,cp,cond(lit,call,call)+use),
            (noise,cp,(('C',E,(2,0)),)+cond(('E',1,E,(2,0)),call)+use),
            (noise,cp,cond(lit,cond(lit,call),call)+use),
            (own,cp+use,cp+use),(default,cp,call+use),(default[:1],cp,call+use),
            (default[:1],cp,call+direct)]
    def rejects(f):
        try: f()
        except Invalid: return True
        return False
    for i,(xs,q,d) in enumerate(checks,1):
        X={'D':xs}
        if i>=11: X['Q']=default if i==11 else own[:1] if i==12 else own
        p=Problem(X)
        D={'D':d,'Q':q}
        f=lambda:verify(p,D,set(D),{('Q','D')},idle)
        assert rejects(f)==(i not in (6,13))
        if i in (6,13): assert f()[3]['D']==Q(149 if i==6 else 81,32)
    D={'GU':xor_sweep(),'GV':scan(E,direct)+at(S,(('K','GU'),))}
    p=Problem({v:c[v][0] for v in D},c=11,gamma=100)
    A={('GU','GV')}
    assert verify(p,D,set(D),A,idle)[0]==263
    p=Problem({'GU':c['GU'][0][:2],'GV':c['GV'][0]})
    J,_,_,h=verify(p,D,set(D),A,idle)
    assert J==207 and h['GV']==Q(197,16)
    p=Problem({v:c[v][0] for v in ('BU','BV')},c=4,H=5,gamma=256)
    opts=[bindings(XOR,(Z,E,S),j) for j in (2,1)]
    assert all(len(x)==6 for x in opts)
    A={('BU','BV')}
    for u,v in product(*opts):
        assert verify(p,{'BU':(u,),'BV':(v,)},set(p.X),A,idle)[0]==213
    assert rejects(lambda:verify(p,{'BU':(('R',XOR[::-1],(Z,E,S),2),),'BV':(v,)},set(p.X),A,idle))
    rows=XOR+((0,2,0),)
    d={'BU':(bindings(rows,(Z,E,S),2)[0],),'BV':(bindings(rows,(Z,E,S),1)[0],)}
    xs=c['BU'][0]+[sheet([[0,2]],{S:0})]
    verify(Problem({'BU':xs}),d,{'BU'},set(),idle)
    assert rejects(lambda:run(p,d,'BV',c['BV'][0][0]))
    assert rejects(lambda:verify(Problem({'BU':xs,'BV':c['BV'][0]}),d,set(d),set(),idle))
    blank=Problem({'r':[sheet([[0]],{S:B})]})
    assert list(guided(blank,idle))==[{'r':()}]
    I=sheet([[0,1]],{})
    p=Problem({'r':[I]})
    D={'r':scan(E,())}
    second=run(p,D,'r',I,ids={})[5][1][0]
    p.T=4  # Entry, initial iteration and frame guard only.
    assert run(p,D,'r',I,off=second)[2]==p.T
    empty=Problem({'r':[sheet([[0]],{})]},L=0)
    assert solve(empty)[1] and solve(empty,seconds=0)[:2]==(None,False)
    I=sheet([],{S:1})  # A blank public input cell at Z is part of the frame.
    p=Problem({'r':[I]},T=20000)
    put=(('P',1,S),)
    for body,expect in [(put,[1]),((('W',Z,('L',1,S,1),put,()),),[1,1]),
                        (put+cond(('B',1,S),cond(('B',1,Z))+put),[0,0])]:
        D={'r':body}
        vis=run(p,D,'r',I,ids={})[5]
        assert [rejects(lambda:run(p,D,'r',I,off=k)) for k,_,_ in vis]==expect
    assert rejects(lambda:run(p,{'r':(('W',Z,('L',1,S,1),(),()),)},'r',I))
    print('controls OK %.6f'%(clock()-t))

measurements()
```
