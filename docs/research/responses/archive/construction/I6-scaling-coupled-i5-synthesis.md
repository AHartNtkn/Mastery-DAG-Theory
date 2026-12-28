**Settled I6 research baseline (Rev 2, audited by orchestrator & fresh adversarial reviewer)**

# I6 · Scaling coupled I5 synthesis · Revision 2

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Recommendation.** Search for the cheapest repair of a specific failure in a joint design. Keep one partial I5 program per public signature, with unresolved writes, shared row constraints and proposed prerequisites in the same state. Give the first feasible design priority over closing a bound. Then spend search on the most expensive remaining exercises. The input supplies tasks, physical and syntax limits, eligible lengths and prices. It supplies no skills, scratch labels, groupings or edges.

The experiments below support trying this architecture. They establish fast discovery on bounded probes, incompatible sharing and a conditional optimum on a growing family. The general anytime loop remains a research proposal. Challenge the decomposition itself if another approach yields better verified designs at equal elapsed time.

## 1 · What actually ran out

The following are the supplied measurements on the frozen prototype. The appendix reports new runs separately.

| Search boundary | Observation | Where the work goes |
|---|---|---|
| `_schedules` | Zero schedules in 50,000 nodes on 20 stacked boards with arities (1,4,4,2), zero in 200,000 on nested copy, no timely incumbent for (3,2,2) dispatch | The generator tracks occupancy, but commits to ordered ports inside unfinished blocks. Many prefixes differ only in what they sample before anyone knows whether the walk can even visit the answers. The flip test is disabled with guards. |
| `_partitions` | 2, 15, 203 at 2, 4, 6 sites, 1,480+ seen at 8. Both 8 and 12 tasks timed out at 11.5 s without an incumbent. | Sharing is tried first. For equal arities, every equivalence relation is available before a single conflicting key is examined. Each partition rebuilds fitting work. Bell totals are 4,140 and 4,213,597 at 8 and 12. The latter is the size of the search space. |
| `optimal_dag` | 1,480 nodes in 0.03 s at 6, 22,343 in 0.33 s at 8, unfinished at 200,000 in 3.6 s at 12 | Cached ancestor sets suppress repeated states. Many different down-sets still induce the same prices. The search considers optional vertices and incoming antichains even when a ceiling argument forces the preparation. |
| `solve` | Seconds per partition already on small boards as the alphabet grows | Judged deposits are forced. A new scratch key can branch over every glyph. Search resumes at the interrupted case, repeats its prefix and may revisit the entire suffix across siblings. Final row growth also changes the scan price of earlier uses. |

These are costs of a search order. Neither Bell growth nor the bound $d^K$ proves an intrinsic lower bound for synthesis. Real ambiguity survives even perfect indexing. Two latent keys never seen with a common downstream context may admit both a merger and a separation, with different effects on transfer. Unknown scratch-dependent guards can even change the visits. No evidence here requires changing I5. In particular, equal forward behavior on observed inputs cannot license a union that makes an observed reverse query ambiguous.

## 2 · One repair loop

Keep [I5 §§1–3](I5-unified-board-and-bidirectional-relations.md) literally, including the one-blank rule, physical caps, all required occurrences, two-prompt eligibility, union coverage, breadth and strict withdrawal. Use its exact $J$. The judge constrains synthesis only. Execution sees one sheet and the public entry point.

### State and scheduling

A search node holds one partial block per signature (open continuations, port domains and table sites), per-case focus, sweep stack, sheet and trace prefix, and local clusters of sites tentatively using the same relation. Keep row variables, queried projection indices and their dependent reads and guards with each cluster. For completed schedules retain the global execution, component membership, candidate practices, covers, ancestor sets, peak witnesses and lower bounds. Partial traces give obligations and conditional bounds only. Complete a tentative design to measure its actual graph cost.

Run two queues. Start with a bounded fast pass, then alternate one bounded repair expansion with one FIFO residual expansion, yielding even inside fitting and graph search. Append unfinished continuations and children, skipping an empty queue. In each finite repair batch address uncovered answers and ceiling violations first (largest excess first), then the largest predicted net hinge saving from transfer, then local table merges or splits. Finish the batch before admitting new priorities. Try shared directions, aligned spatial fragments and joint refactorings through a reachable blank across several signatures, including private alternatives. Recheck tied maxima across every exercise. If even $1+\rho(C_{\rm cold}-1)>H$, reopen the work itself. Rank feasible completions by full $J$, including scan growth, breadth, stages and covers.

### Two waves, one exhaustion test

**Wave 1 (fast anytime).** Aim for a verified incumbent in milliseconds on small inputs. Generate control skeletons with write slots in `forms`, including explicit `Step`. Unroll `visits` with focus changes, frame checks and provisional guard outcomes. Try fixed holes by intersecting legal deposit offsets and then available source offsets across visits. Prefer writes live backwards from judged cells, delay port permutations and try response-profile coding first. These are ordering decisions only. The appendix concentrates on this wave and can skip proposals within it.

**Wave 2 (full residual frontier).** Seed the FIFO with the entire configured I5 search, allowing overlap with Wave 1. Enumerate admissible controls, ordered ports, table identities, glyph assignments and orders. Carry one common ordered tuple per static write, requiring exactly one blank **per visit**, potentially in different columns. Propagate every explicit `Step` and sweep movement through subsequent focus and access checks. Retain incidental sweep deposits. Evaluate `BlankTest`, `CellEqTest` and `LitEqTest` on current occupancy and ink, forking unresolved outcomes with constraints. Prune only contradictions or proved lower bounds, such as unavoidable syntax, stages and optimistic fluent work with maximal sharing. Never prune the full grammar by dynamic write liveness, fixed-hole intersection or initial-ink tests without a dominance proof for that exact subproblem. The independent audit supplied these counterexamples.

| Restriction challenged | Feasible witness | $J$ |
|---|---|---:|
| Every visit must feed a judged cell | Two-cell vertical sweep, only bottom judged | $205/8$ |
| Fixed hole | Bidirectional copy on `0.` and `.0` | $97/4$ |
| Initial ink | Scratch-dependent `BlankTest` and `CellEqTest`, respectively | $67/2$, $285/8$ |
| Sweep-only motion | Explicit `Step` | $155/8$ |

At each complete candidate—whether from Wave 1, Wave 2, or any repair—check both the configured `SearchSpace` grammar restrictions and independent frozen `verify` before admitting it as an incumbent (including `distinct_solution`) or using it as an upper bound. With `track_distinct=True` also retain the cheapest verified `distinct_solution` using multiple (relation, hole) pairs and its tasks. Cut by cost only when no applicable record can improve, treating a missing record as infinity. Interruption returns both records where requested (possibly empty), their tasks and `exhausted=False`. Only genuine exhaustion of Wave 2 including outstanding assignment and DAG continuations permits `exhausted=True`. Neither Wave 1 nor a repair fixed point certifies it.

### Fit uses and negotiate identities locally

A deposit introduces one glyph variable. Link later reads to that variable. For each tentative table keep the completed tuples contributed by its uses and an index for every **queried** projection (all columns except the hole). A ground query forces one value across all its occurrences. On first query check the projection against every existing row. A new row must preserve unique support at every earlier queried projection, including other holes. Unqueried projections may be ambiguous. When joining tables check the whole union, propagate equalities and reprice all scans. On conflict try distinct identities or reopen the conflicting deposits. Equal final ordered row sets always identify one relation. Keep only used rows.

For an isolated deterministic factorization $y=g(f(k),c)$ require fixed query directions, complete producer-key $k$ × consumer-context $c$ coverage, unrestricted hidden labels within the alphabet and no conflicting forced table ties, reverse queries or extra consumers. Distinct response vectors $(y(k,c))_c$ require distinct labels by determinism. One label per vector suffices by lookup at $c$ if the alphabet fits. This proves a minimum label count for that factorization alone. Use coding as a trial witness generator subject to full replay. A failed trial never certifies infeasibility. A first success never exhausts a branch where other assignments can improve sharing or DAG cost. In the residual search propagate forced keys to a fixed point, then branch over every allowed value of an unresolved key, waking dependent uses.

### Refresh after an edit

Replay all cases of every changed signature and every user of an old or new affected relation, including earlier calls whose scans change. Follow resulting changes through scratch reads, guards, visits and cluster unions until stable. The simplest implementation for complete proposals reruns `joint_execution` globally. Recollect every occurrence of each affected action and spatial window, distinct (signature, initial board) witnesses, eligibility, exercises, patterns, facts and breadth. Recheck global row use, caps, description, ticks and area. Rebuild incident coverage in both directions including newly eligible vertices. Resolve every affected old and new component, including splits and joins. Recompute closures, peaks, withdrawal and practice ancestry for all affected descendants. Reprice physical and component bounds from their current premises. A graph-only edit can reuse execution and coverage. Keep the unedited residual siblings independently searchable.

### Component algorithm for fixed schedules

Build `optimal_dag`'s `possible[i]` on the single global execution over all tasks and **all** eligible optional practices, even unselected ones. Include $j\ne i$ if any exercise of $i$ has a positive-weight whole position or a fact unit covered by $j$. Symmetrize and take connected components. Every strict cover stays inside one component since withdrawing its source alone must change a peak. Thus feasible orders restrict to feasible component orders and their disjoint union is feasible. Skip taskless components. Sum component minima and pay global physical cost once. Never recollect practices on a task subset.

For small components run the frozen order recursion on the induced vertex data starting at zero graph cost. Append each unplaced task or practice with each antichain of already placed possible parents. Take the parents and all their ancestors, union their grants, check ceiling and strict withdrawal, then add stage, breadth, cover and hinge charges. When all tasks are placed require each selected practice to precede a task by reachability. Minimize over these leaves. Bound remaining tasks by mandatory stage and breadth, optimistic hinge with all possible grants and one cover for each cold violation.

For large components seed with affordable roots and try parent sets relieving tied maxima together. Reoptimize neighborhoods of practices, users and incident covers with the exterior fixed, checking the entire union by replay. A simple LP bound uses fractional vertex selections in $[0,1]$ fixed to one for tasks, minimizing the sum of selection times stage, breadth and all-grants optimistic hinge plus mandatory cold-task cover costs. For each cold-violating task require the sum of possible parent selections at least one. Every legal order induces a feasible selection. Use only certified lower bounds (or the elementary task floor). Interleave the unrestricted component recursion to close the gap. Report `exact=False` if any component remains unexhausted, even at neighborhood convergence. Lack of a local witness leaves feasibility open. Dense interactions remain a scaling risk.

## 3 · What ran

One local invocation of `/usr/bin/python3 -B -W error`, standard library and the four frozen modules. Times include search and exact `verify()`, excluding imports, fixture construction and independent width checks. All runs used the entire stated corpus. Counts below are complete control proposals and layouts sent to fitting, **different units** from generator nodes.

| Whole-board input | Controls / fits | Seconds | Verified $J$ |
|---|---:|---:|---:|
| Demo A, 20 forward boards, NE, only bottom row judged | 97 / 41 | 0.668 | 1528 |
| One signature, eight marker boards | 44 / 3 | 0.008 | 807/4 |
| Nine rectangles, up to three sweeps, nesting two, one guard and one write | 10,116 / 10 | 0.958 | 12107/8 |
| Ten glyphs, all 1,000 triples, two ternary writes | 1 / 3 | 0.376 | 851263/4 |

The first pass uses sorted inputs, a fixed final hole, live writes, frame-checked sweeps, optional forward edge exits and selected observable tests. It infers the distribution of writes across blocks, directions, targets, sources and rows. It tries one table per site with equal final relations identified, then uses frozen `optimal_dag` on these small single tasks. The multi-task probe below exercises the reverse influence of preparation on synthesis. These checks isolate mechanisms. The grammars differ from the original measurements. The original marker and multi-task corpora were unspecified. Those checks use explicit synthetic probes.

* **Stacked sweep.** Under the measured arities the first fit seeds zero, walks west, exits at the frame, writes majority one column left and parity below, then copies the final carry. Its four tables have 1, 8, 8 and 2 rows. With the schedule frozen, all 1,344 forward boards of widths 3–5 passed. No reverse cases entered selection.
* **Dispatch.** On `mxy..` judge the final bit as XOR for A and its complement for B. The (3,2,2) search found a shared scratch XOR before `LitEqTest` on the marker, then identity or complement. The test sees one public signature.
* **Rectangle.** On alternating filled and empty columns the walk advances east, returns north and conditionally sweeps south copying from the west. The search tried blank tests at either window site. This independently finds a traversal different from the row walk in I5.
* **Large alphabet.** On `xyz..` judge $(x+3y+z)\bmod 10$. The learner sees strings. It found 10 response classes for 100 producer keys, giving two tables of 100 used rows each. The successful layout needed no scratch guesses. This tests a latent relation, leaving ten-symbol recurrent inference open.

### A coupled test with 31 selected vertices

For each of 12, 20 and 30 externally requested predicates use identical boards containing the full five-bit cube and two blanks. Judge only the last cell. Each request asks whether one specified bit is set and two others are clear. Different requests disagree on some identical sheets. Only prompt-answer pairs enter inference. Flips find the three essential sites.

Allow their sorted direct write or any pair followed by combining its result with the third bit, in either input order, through the sole scratch blank. Allow arbitrary tables and sharing, final holes and action practices only. Set $s=35,t=1/4$, with other defaults except as shown. Times cover all three settings together.

| Tasks | $H=9/2,\gamma=0$ | $H=35/8,\gamma=0$ | $H=35/8,\gamma=48$ | Seconds |
|---:|---:|---:|---:|---:|
| 12 | 2176 | 2551 | 3199 | 0.192 |
| 20 | 3616 | 4215 | 5187 | 0.322 |
| 30 | 5376 | 6295 | 7672 | 0.454 |

**Why the graph determines what gets fitted.** A direct action costs $9/2$ with entry. At the tighter ceiling even the earliest direct task or direct practice would fail. Ternary work grants it nothing. Each split encounters all four keys at both calls by essentiality and the full cube. One cold call alongside one fluent call still costs $1+(27/8)(1+1/8)>9/2$. For each table, a minimal user without its practice among its ancestors therefore fails. Every user needs that practice. Once present, no intervening task improves the fully covered calls. Distinct final-hole practices cannot teach each other. This forces exactly the practice-to-user covers.

For $m>0$ split tasks their contribution including tables and preparation is at least

$$
208m+55+\gamma(27/8)(1+m/4).
$$

Per task count 8 syntax, $32\cdot19/4$ deployment, 35 stage, one edge and at least 12 breadth. Add at least 12 storage and a practice costing 35 plus 8 breadth. The hinge counts one cold practice and two fluent calls per task. A single compatible relation attains the floor here, as checked by the joint search below. This settles the tight cases without enumerating partitions or orders.

At the loose ceiling and zero hinge a direct task costs 176 before storage. All sorted directs together need at most three 32-unit tables. A mixed plan adds at least $32m+55+32>96$ above $176n$, and all splits cost still more than the direct plan for these sizes. Thus the direct root set wins. As a separate hinge control the same routine on I5 Demo B (transposed to a row with physical input order preserved) at $t=1,H=9/2$ switches from 416 with zero hinge to the verified shared fork at 714 with $\gamma=48$ (direct 752). These reductions rely on full key coverage. They do not justify selecting a star for arbitrary tasks.

### Incompatible sharing

Start with direct roots. Reopen the tasks for split fitting if a cold direct exceeds $H$ or the sum of positive potential savings exceeds one practice plus storage. Bound each saving above by charging the direct its entire table and granting the split a single already taught table. This controls the trial only. The loose zero-hinge controls stay direct without fitting splits. Both the tight ceiling and the high hinge trigger joint refitting in the corresponding runs.

For each reopened request enumerate placements and all 16 binary producer functions. Infer the consumer rows from the answers and retain each consistent set of required relations, including two different tables in one task. Full key coverage makes compatibility equality of ordered row sets. One placement per set suffices for this trial under the forced practice argument. Each extra table within a split task adds four facts and one cover. At $t=1/4$ and 32 prompts the prepared task thus costs $208+27\gamma/32$ or five more for two tables. Each distinct taught relation costs $55+27\gamma/8$ once including storage.

Try opening each compatible set or closing one active relation, reassigning **all** tasks to affordable available fits and charging direct storage once per table in request order. Prefer fewer ceiling violations, then lower joint cost. Accept the best strict improvement and repeat. This greedy choice can miss profitable simultaneous changes. The graph uses only the practiced relations each task actually calls. Directs stay roots in these trials. Replay verifies the entire price and order. The mixed run claims no optimum.

* On the eight three-bit prompts per request, parity (XOR) and conjunction (AND) at $H=35/8,\gamma=0$ needed separate preparations. Two practices and two covers give $2(56+38+55)=298$ in 4 ms. Adding $a\mathbin{\mathrm{XOR}}(b\mathbin{\mathrm{AND}}c)$ made the third task use both practices, giving four covers at $397$.
* On five bits take the first six lexicographic triples each for parity, conjunction and disjunction, plus two complementary singletons on the first triple (true only on 100, or its complement). At $H=9/2,\gamma=48$ the 20 requests took 0.133 s. Three practices each served six tasks. The two singletons stayed direct. The verified total was $18(248.5)+3(217)+2(376)=5876$. Only the fixture and assertions know those groups.

## 4 · Decision gates for integration

* Reproduce these witnesses from tasks alone and pass frozen replay, with no input schedule, table, practice or graph. Proposed first gate on the same host is a verified incumbent within 5 seconds per probe across five runs each. Record time to first and best, peak violations, $J$ terms, visited branches and truncation. Require the restricted optima above and I5 B and C controls. Repeat the original frozen measurements on their exact inputs and settings before claiming matched speedups.
* Widen control to the full configured grammar. Test changing holes, scratch-dependent dispatch, inconsistent reverse unions and ties whose scan growth breaks a previous tick cap. Check small exhaustive cases against `optimal_dag`, including overlapping spatial practices, task ancestors and tied worst exercises. A false infeasibility or an invalid bound rejects the pruning rule.
* Freeze a mixed 15–30+ task workload before tuning, including incompatible sharing groups, recurrent ten-glyph keys and a connected graph where the single-practice bound is unattainable. Compare at equal budgets with and without graph-driven reopening. Require verified improvements in time to feasibility or best $J$ at fixed time, with all failures reported. Publish gaps only against valid lower bounds or exhausted controls. Use independent prompts only after selection. If the gain depends on a prescribed traversal, a privileged partition or the uniform fork, reject the general scaling claim.

<details>
<summary>Executable appendix · run from the repository root in one Python process</summary>

Pipe this block to `/usr/bin/python3 -B -W error`. The temporary in-memory package loads only the four specified modules. The search routines below implement restricted trials only. They assume the stated probes with initially vacant, nonblank-required answers. Their restricted proposals are always checked by I5.

```python
import sys, types
pkg = sys.modules['i5'] = types.ModuleType('i5')
pkg.__path__ = ['src/mastery_dag/i5']
from i5.board import *
from i5.dag import *
from i5.machine import run
from i5.synthesize import _walk, _sites, _corner, _add, _ink
from itertools import product, combinations
from time import perf_counter
from fractions import Fraction as F


# First wave: write slots, structural sweeps, edge exits and observable splits.
def forms(w,s,g,dirs,tests,steps=0):
    if steps:
        for block in forms(w,s,g,dirs,tests,steps-1):
            for i in range(len(block)+1):
                for d in dirs:
                    yield block[:i]+(Step(d),)+block[i:]
        return
    if not w+s+g:
        yield ()
        return
    if w:
        for tail in forms(w-1,s,g,dirs,tests):
            yield (Write((),None),)+tail
    for i in range(w+1):
        for j in range(s+1):
            if s>j:
                for d in dirs:
                    rest=[r for r in dirs if bool(DIRECTIONS[d][0])!=bool(DIRECTIONS[r][0])]
                    for h in range(g+1):
                        for b in forms(i,j,h,rest,tests):
                            for t in forms(w-i,s-j-1,g-h,dirs,tests):
                                yield (Sweep(d,True,b),)+t
                            if g>h:
                                for t in forms(w-i,s-j-1,g-h-1,dirs,tests):
                                    yield (Sweep(d,False,(Guard(FrameTest(d),(),(Exit(),)),)+b),)+t
            if g and i:
                for k in range(w-i+1):
                    for a in forms(i,j,0,dirs,tests):
                        for b in forms(k,0,0,dirs,tests):
                            for t in forms(w-i-k,s-j,g-1,dirs,tests):
                                for test in tests:
                                    yield (Guard(test,a,b),)+t

def visits(block,case,corner):
    B=case.board
    p=_corner(B,corner)
    out=[]
    def walk(seq):
        nonlocal p
        for op in seq:
            if isinstance(op,Write): out.append((id(op),p))
            elif isinstance(op,Step):
                p=_add(p,DIRECTIONS[op.direction])
                if not B.contains(p): raise IndexError
            elif isinstance(op,Exit): return True
            elif isinstance(op,Sweep):
                while not walk(op.body):
                    q=_add(p,DIRECTIONS[op.direction])
                    if not B.contains(q):
                        if op.check_frame: break
                        raise IndexError
                    p=q
            else:
                t=op.test
                if isinstance(t,FrameTest): yes=B.contains(_add(p,DIRECTIONS[t.direction]))
                else:
                    r,c=q=_add(p,t.offset1 if isinstance(t,CellEqTest) else t.offset)
                    if not B.contains(q): raise IndexError
                    if isinstance(t,CellEqTest):
                        u,v=h=_add(p,t.offset2)
                        if not B.contains(h): raise IndexError
                        yes=B.rows[r][c]==B.rows[u][v]
                    else: yes=B.rows[r][c]==getattr(t,'literal',None)
                if walk(op.then_block if yes else op.else_block): return True
    walk(block)
    return out

def layouts(paths,ids,offsets,k,arities):
    def place(hole,common):
        log=[]
        for path,B,Y,board in paths:
            B=B.copy()
            for a,p in path:
                src={u:B[_add(p,u)] for u in offsets if _add(p,u) in B}
                common[a]=common[a].intersection(src)
                if len(common[a])+1<arity[a]: return
                if a not in hole:
                    for o in offsets:
                        if o not in src and board.contains(_add(p,o)):
                            yield from place({**hole,a:o},common.copy())
                    return
                q=_add(p,hole[a])
                if q in B or not board.contains(q): return
                B[q]=Y.get(q,len(log))
                log.append((a,src,B[q],q in Y))
            if not Y.keys()<=B.keys(): return
        if len(hole)!=len(ids): return
        choices=[]
        for i in ids:
            sizes=[arity[i]] if arities else range(1,k+1)
            choices.append([p+(hole[i],) for n in sizes
                            for p in combinations(sorted(common[i]),n-1)])
        for ports in product(*choices):
            P=dict(zip(ids,ports))
            calls=[(a,tuple(src[o] for o in P[a][:-1]),x) for a,src,x,_ in log]
            live={x for _,_,x,judged in log if judged}
            for _,key,x in reversed(calls):
                if x in live: live.update(key)
            if all(x in live for _,_,x in calls): yield P,calls
    arity=dict(zip(ids,arities or [1]*len(ids)))
    yield from place({},{a:set(offsets) for a in ids})


def fit(calls,D):
    # Only last holes. Force all ground keys before choosing one free row.
    def solve(todo,R,V):
        while True:
            pending=[]
            n=len(V)
            for a,key,x in todo:
                u=tuple(V.get(i,i) for i in key)
                if any(type(i)==int for i in u): pending.append((a,key,x)); continue
                y=V.get(x,x)
                if type(y)==str:
                    if R.setdefault((a,u),y)!=y: return
                elif (a,u) in R: V[x]=R[a,u]
                else: pending.append((a,key,x))
            if not pending: return R
            todo=pending
            if len(V)==n:
                for a,key,x in todo:
                    u=tuple(V.get(i,i) for i in key)
                    if all(type(i)==str for i in u):
                        if (a,u) in R:
                            V[x]=R[a,u]
                            break
                        for y in D:
                            ans=solve(todo,{**R,(a,u):y},V.copy())
                            if ans: return ans
                        return
    # Try a code for equal response profiles across a single hidden layer.
    hidden={x:(a,u) for a,u,x in calls if type(x)==int}
    profiles={key:set() for key in hidden.values()}
    if hidden and all(type(i)==str for _,u in profiles for i in u):
        for a,u,x in calls:
            for i in u:
                if i in hidden and sum(type(j)==int for j in u)==1:
                    profiles[hidden[i]].add((a,u.index(i),tuple(j for j in u if j!=i),x))
        labels={}
        seed={key:labels.setdefault(frozenset(p),len(labels)) for key,p in profiles.items()}
        if len(labels)<=len(D):
            ans=solve(calls,{key:D[j] for key,j in seed.items()},{})
            if ans:
                print("profile fit",len(seed),len(labels))
                return ans
    return solve(calls,{},{})

def search(task,C,D,W,S,G,tests,arities=None,steps=0):
    t=perf_counter()
    f=l=0
    for s in range(S+1):
        for g in range(G+1):
            for b in forms(W,s,g,DIRECTIONS,tests,steps):
                f+=1
                ids=[id(i) for i in _walk(b) if isinstance(i,Write)]
                try:
                    paths=[(visits(b,c,task.start_corner),{p:c.board.rows[p[0]][p[1]] for p in _ink(c.board)},
                            dict(zip(c.answer_region,c.expected)),c.board) for c in task.cases]
                except IndexError: continue
                if any(len(path)<len(Y) for path,_,Y,_ in paths): continue
                for P,calls in layouts(paths,ids,_sites(C),C.k,arities):
                    l+=1
                    R=fit(calls,D)
                    if R:
                        tables={a:Relation(frozenset(u+(y,) for (i,u),y in R.items() if i==a)) for a in ids}
                        def fill(seq):
                            return tuple(Write(P[id(i)],tables[id(i)]) if isinstance(i,Write)
                              else Sweep(i.direction,i.check_frame,fill(i.body)) if isinstance(i,Sweep)
                              else Guard(i.test,fill(i.then_block),fill(i.else_block)) if isinstance(i,Guard)
                              else i for i in seq)
                        sol=optimal_dag([task],{'q':fill(b)},C,Prices())
                        if sol:
                            assert verify([task],sol,C,Prices())
                            print(f,l,sol.J,perf_counter()-t,list(P.values()),[len(r.rows) for r in tables.values()])
                            return sol
    raise AssertionError


def task(cases,corner='NW'): return TaskSpec('q','q',corner,tuple(cases))
step_task=task([TaskCase(Board.from_strings('0.'),((0,1),),('0',))])
stepped=search(step_task,Caps((0,0,-1,0),2),'01',1,0,0,[],(2,),steps=1)
assert stepped.J==F(155,8) and stepped.schedules['q'][0]==Step('E')

def add(n,a,b):
    e='.'*(n+1)
    return TaskCase(Board.from_strings('.'+a,'.'+b,e,e),tuple((3,i) for i in range(n+1)),tuple(format(int(a,2)+int(b,2),'0%db'%(n+1))))
A=task([add(n,''.join(a),''.join(b)) for n in (1,2) for a in product('01',repeat=n) for b in product('01',repeat=n)],'NE')
winner=search(A,Caps((0,3,-1,0)), '01',4,1,1,[],(1,4,4,2))
seed,loop,copy=winner.schedules['q']
assert loop.direction=='W' and seed.relation==Relation.from_strings('0')
assert copy.relation==Relation.from_strings('00','11')
for w in loop.body[1:]:
    for a,b,c,y in w.relation.rows:
        total=sum(map(int,(a,b,c)))
        assert int(y)==(total//2 if w.ports[-1]==(2,-1) else total%2)
for n in (3,4,5):
    for x,y in product(range(2**n),repeat=2):
        case=add(n,format(x,'0%db'%n),format(y,'0%db'%n))
        trace=run(winner.schedules['q'],case.board,'NE',Caps((0,3,-1,0)))
        assert not trace.error and case.accepts(trace.board)

def one(x,y): return TaskCase(Board.from_strings(x+'..'),((0,len(x)+1),),(str(y),))
B=task([one(m+str(x)+str(y),x^y^(m=='B')) for m in 'AB' for x,y in product(range(2),repeat=2)])
C=Caps((0,0,0,4),3)
m=search(B,C,'01AB',3,0,1,[LitEqTest(o,v) for o in _sites(C) for v in '01AB'],(3,2,2))
w,g=m.schedules['q']
assert isinstance(w,Write) and isinstance(g.test,LitEqTest) and g.test.offset==(0,0)


assert w.ports[-1]==(0,3) and all(arm[0].ports==((0,3),(0,4)) for arm in (g.then_block,g.else_block))

def rect(m,n):
    b=Board.from_strings(*[''.join(str((i+j+i*j)%2)+'.' for j in range(n)) for i in range(m)])
    Y=tuple((i,2*j+1) for i in range(m) for j in range(n))
    return TaskCase(b,Y,tuple(b.rows[i][j-1] for i,j in Y))
R=task([rect(m,n) for m,n in product((1,2,7),(1,3,8))])
rectsol=search(R,Caps((0,0,-1,0),2),'01',1,3,1,[BlankTest((0,i)) for i in (0,-1)])

D='0123456789'
Q=task([one(str(x)+str(y)+str(z),((x+3*y)%10+z)%10) for x,y,z in product(range(10),repeat=3)])
dec=search(Q,C,D,2,0,0,[],(3,3))
assert all(len(w.relation.rows)==100 for w in dec.schedules['q'])

from itertools import permutations
X=list(product('01',repeat=5))
def request(i,a,b,c):
    return TaskSpec(str(i),str(i),'NW',tuple(TaskCase(Board.from_strings(''.join(x)+'..'),((0,6),),
        (str(int(x[a]=='1' and x[b]==x[c]=='0')),)) for x in X))
T=[request(i,a,b,c) for i,(a,b,c) in enumerate((a,b,c) for a in range(5)
    for b,c in combinations(sorted(set(range(5))-{a}),2))]
C=Caps(window=(0,0,0,6),alphabet=frozenset('01'))
def joint(T,H,g,t=F(1,4),ordered=False):
    # Complete binary cubes, three essential inputs, final holes and action practices.
    P=Prices(s=35,t=t,gamma=g,H=H)
    assert F(35,8)<=H<=F(9,2)
    direct=H>=F(9,2)
    opening=55+g*F(27,8)
    costs={}
    for task in T:
        n=len(task.cases)
        costs[task.signature]={0:56+15*n*t+g*F(7,2),
            1:56+19*n*t+g*F(27,32),2:61+19*n*t+g*F(27,32)}
    # Reopen directs if cold roots fail or optimistic savings can fund a practice.
    reopen=not direct or sum(max(0,c[0]+32-c[1]) for c in costs.values())>opening
    keys=list(product('01',repeat=2))
    tables=[Relation(frozenset(k+(v,) for k,v in zip(keys,bits)))
            for bits in product('01',repeat=4)]
    def write(I,R): return Write(tuple((0,i) for i in I),R)
    choices={}
    for task in T:
        out=task.cases[0].answer_region[0][1]
        Y={c.board.rows[0]:c.expected[0] for c in task.cases}
        sheet=next(iter(Y))
        scratch,=[i for i,v in enumerate(sheet) if v is None and i!=out]
        I=tuple(i for i,v in enumerate(sheet) if v is not None and
                len({(x[:i]+x[i+1:],y) for x,y in Y.items()})>len(Y)//2)
        assert len(I)==3
        rows=frozenset(tuple(x[i] for i in I)+(y,) for x,y in Y.items())
        assert len(rows)==8
        options={frozenset():(write(I+(out,),Relation(rows)),)}
        choices[task.signature]=options
        if not reopen: continue
        for a,b,c in permutations(I):
            if ordered and a>b: continue
            samples={(x[a],x[b],x[c],y) for x,y in Y.items()}
            for R in tables:
                f={(i,j):v for i,j,v in R.rows}
                for u,v in ((scratch,c),(c,scratch)):
                    if ordered and u>v: continue
                    used=frozenset((f[i,j],k,y) if u==scratch else (k,f[i,j],y)
                                   for i,j,k,y in samples)
                    if len(used)==4 and len({r[:2] for r in used})==4:
                        Q=Relation(used)
                        options.setdefault(frozenset((R,Q)),
                            (write((a,b,scratch),R),write((u,v,out),Q)))
    # Rank a joint edit by remaining violations, then the cost of its forced fork(s).
    def repair(pool):
        S={}
        paid=set()
        users=set()
        total=0
        for k,options in choices.items():
            feasible=[r for r in options if r and r<=pool]
            if direct or not feasible: feasible.append(frozenset())
            r=min(feasible,key=lambda r: costs[k][len(r)]+
                  (32 if not r and options[r][0].relation not in paid else 0))
            S[k]=options[r]
            if not r: paid.add(S[k][0].relation)
            users.update(r)
            total+=costs[k][len(r)]
        violations=sum(len(b)==1 and not direct for b in S.values())
        return (violations,total+32*len(paid)+opening*len(users)),S,frozenset(users)
    moves=list(dict.fromkeys(r for opts in choices.values() for r in opts if r))
    state=repair(frozenset())
    while True:
        rank,S,pool=state
        trials=[pool|r for r in moves if not r<=pool]+[pool-{r} for r in tables if r in pool]
        best=min((repair(a) for a in trials),key=lambda z:z[0],default=state)
        if best[0]>=rank: break
        state=best
    assert not rank[0]
    E=joint_execution(T,S,C)
    K=frozenset(a for a in E.practices if a[1] in pool)
    edges=frozenset((a,k) for a in K for k,b in S.items() if any(w.relation==a[1] for w in b))
    z=Solution(S,K,edges,rank[1])
    assert verify(T,z,C,P)
    return z

start=perf_counter()
pair=[TaskSpec(str(i),str(i),'NW',tuple(one(''.join(x),y)
      for x,y in zip(product('01',repeat=3),bits)))
      for i,bits in enumerate(('01101001','00000001'))]
z=joint(pair,F(35,8),0)
assert (z.J,len(z.practices),len(z.edges))==(298,2,2)
print('pair',z.J,perf_counter()-start)

extra=TaskSpec('2','2','NW',tuple(one(a+b+c,str(int(a)^(int(b)&int(c))))
      for a,b,c in product('01',repeat=3)))
z=joint(pair+[extra],F(35,8),0)
assert (z.J,len(z.practices),len(z.edges))==(397,2,4)
assert {r for r,k in z.edges if k=='2'}==z.practices

def mixed():
    for bits,count in [('01101001',6),('00000001',6),('01111111',6),('00001000',1),('11110111',1)]:
        for I in list(combinations(range(5),3))[:count]:
            yield tuple(one(''.join(x),bits[int(''.join(x[i] for i in I),2)]) for x in X)
M=[TaskSpec(str(i),str(i),'NW',cases) for i,cases in enumerate(mixed())]
start=perf_counter()
z=joint(M,F(9,2),48)
elapsed=perf_counter()-start
print('mixed',len(M),z.J,len(z.practices),len(z.edges),elapsed)
assert (len(M),len(z.practices),len(z.edges),sum(len(b)==1 for b in z.schedules.values()))==(20,3,18,2)
assert z.J==5876 and {frozenset(k for a,k in z.edges if a==r) for r in z.practices}=={
    frozenset(str(i) for i in range(j,j+6)) for j in (0,6,12)}
assert elapsed<2
for n,expected in [(12,[2176,2551,3199]),(20,[3616,4215,5187]),(30,[5376,6295,7672])]:
    start=perf_counter()
    runs=[joint(T[:n],h,g) for h,g in [(F(9,2),0),(F(35,8),0),(F(35,8),48)]]
    assert [z.J for z in runs]==expected
    scores=[(z.J,len(z.edges)) for z in runs]
    assert [e for _,e in scores]==[0,n,n]
    print(n,scores,perf_counter()-start)
U=[TaskSpec(str(i),str(i),'NW',tuple(TaskCase(Board.from_strings(a+b+'.'+c+'.'),((0,4),),(v,))
   for (a,b,c),v in zip(product('01',repeat=3),y))) for i,y in enumerate(('00001000','00001101'))]
control=[(z.J,len(z.edges)) for z in (joint(U,F(9,2),g,1,ordered=True) for g in (0,48))]
assert control==[(416,0),(714,2)]
print(control)
```

</details>
