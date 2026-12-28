# I8 Rev 2 · Coupled I7 synthesis and scaling

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft for decision.** Search jointly for programs, relations and a teaching order under [I7 Rev 4](I7-open-paper-blanks-and-hierarchical-skills.md).
Use observable regularities to find an early feasible curriculum. Keep a complete search running to bound what a better curriculum could save.
The appendix demonstrates both on finite explicit answers. Only the small exhaustive comparisons establish optimality.

## Inputs and evidence

Each public request supplies a nonempty multiset of rectangular prompts and required final contents at designated positions in the frame.
A period denotes literal blank, including off the printed sheet. All cases of a request share one root. Start at the northwest corner.
The caller supplies the alphabet, relative window, allowed arities, common resource and syntax caps, rational prices, ceiling and comfort threshold.
No procedure, intermediate track, case split, lesson or sequence of arities is supplied. Legitimacy of the external questions remains a hypothesis.

Both searches submit ordinary I7 code. Recompute every original run, call interval, single bypass, export, match and teaching cost.
A marked visit needs evidence through its entire enclosure. Credit also requires marks at that site on distinct printed sheets.
Whole strings cover contiguous matches. Facts cover just the support unit of the same canonical row. Entry stays cold.
For selected vertices $V$, covers $E$ and ancestor sets $M_v$, minimize

$$J=bL+t\sum_x T_x+p\max_x P_x+s|V|+e|E|+\alpha\sum_v B_v+\gamma\sum_v(h_v(M_v)-c)_+.$$

Only external runs pay physical execution costs. Every selected peak must respect $H$. Withdrawal of each incoming cover must strictly raise the peak.
Bypass measures dependence on the implementation. An otherwise useless copy can earn credit if its absence changes a later branch.

## Guided search

Separate travel from deposits. Start with the unchanged board, then try stationary work, straight approaches, sweeps and nested walks.
An empty checked sweep moves to an edge, so a productive pass can start there even when widths differ.
For each walk intersect the translated answer regions with the window over all visits. Try offsets whose translates tile each region once.
Replay earlier deposits. For each destination try source sets by size until equal observed tuples force equal outputs. Zero sources give a constant.
An empty body is a successful fit. A failed fit leaves the walk available for other proposals.

Fit a guard to separate two required ink masks, or infer a stopping rule from executions with at most one productive visit and an untouched tail.
In the latter case retain observations only through that visit. Split on frame, blank, literal or cell equality, favoring pure branches.
A continuing leaf does nothing. A stopping leaf fits writes and exits the innermost sweep. Replay checks the skipped suffix too.

On failed line fits, form words of joint observations at subsets of window offsets, including blanks. Reserve ports for the previous state and destination.
Let $f(w)$ be one terminal answer symbol. Give prefixes the same label when their observed vectors $(f(uz))_{z\in Z}$ coincide.
Try the empty continuation, all observed single symbols, and both together. Future-only tests let the current output also depend on the current input.
Distinct future responses force distinct states only for a deterministic factorization through that state and the subsequent symbols.
Require consistent transitions from (previous label or initial blank, symbol). Replay to predict frontier states where probes were missing.
Try free translated tracks, fitting deposits from local observations and consuming them immediately or on a return sweep.

Canonicalize relations over column permutations, carrying destinations and offsets along. Try relative alignments and unions of overlapping tables.
Extract contiguous blocks at any depth, even one occurrence or a whole loop. A call changes bypass evidence and may introduce a useful lesson.
Recompute the global consequences of each edit. A locally more expensive choice can pay through shared storage or peak relief.
These proposals are incomplete. Sparse continuations, additional hidden tracks and complex control can defeat them. No failed proposal excludes a residual branch.

## Complete search and interruption

Search by auxiliary count, including zero. Give definitions fresh names. Keep a stack of unfinished sequences, closing each or extending it by one legal header.
Generate both sweep modes, all tests and lexical exits, steps, writes and calls to any name. Check cycles and expanded axes even in dormant syntax.
For each new relation choose offsets in window order and any destination. Later sites may reuse any table of matching arity under every relative permutation.
Require distinct table identities to end in distinct canonical classes. The unified branch already includes every alignment, even for symmetric tables.
For each unsupported projection branch over blank and every glyph. Restart original executions on growth, so earlier scans are repriced and ambiguous queries fail.
Along a feasible run the correct row is present or available on demand. Every row has a first external use, so this recovers whole tables.
Transport all sites of a table by the same final column renaming. Only then score bypasses and teaching.

For fixed runs, connect two possible lessons or roots if either can discount positive work of the other.
Every cover lies within a component by strict withdrawal. Thus all paths and optional reachability do too, and component teaching prices add.
Append any unplaced vertex with any antichain of placed possible parents. Close under ancestry, test peak and withdrawals, and charge its full teaching contribution.
Stop when all roots are placed and require every chosen auxiliary to reach one. Every legal order has such a topological enumeration.
Guided pricing above four vertices per component tries orders and up to three parents. Residual pricing enumerates without that restriction.

One round advances a depth-first residual iterator stack once, then takes one guided edit if available. Residual exhaustion ends the search.
Every turn has finite work under finite caps. Time and work interruptions are cooperative, including inside diagnostics and pricing.
Each changed target needs a write, hence at least four ticks and $25/8$ cold work. Allow perfect transfer at $\rho$ on body work.
Use the resulting per-root peak floor for the hinge. Add entries, maximum frame, mandatory stages and one pattern per root.
Keep this parent bound plus auxiliary headers until the entire count stratum closes. Later strata cost at least as much in headers.
Within a branch also charge forced syntax and at least one row per distinct table. With fixed code grant all other suppliers and require an edge per cold ceiling violation.
Prune only against verified incumbents or infeasibility. Report the retained floor capped by the incumbent, or zero before the initial scan completes.
`solve` returns (incumbent, exhausted, lower bound). Exhaustion certifies optimality or, with no incumbent, infeasibility.
An interrupted empty result is inconclusive. The incumbent's `exact` flag concerns teaching for that fixed program alone.

## Limits and evidence

Even one stationary write contains Hitting Set when the window and arity vary. Print a zero vector requiring 0 and each set's incidence vector requiring 1 beside a blank destination.
Allow at most $k+1$ ports, polynomially generous resources and no other instructions. Distinguishing every positive from zero requires a hit in every set.
Conversely a hitting set gives a consistent lookup with at most one row per case. This says nothing about hardness at fixed arity four.
Enumeration can try $a!$ alignments, $(|G|+1)^K$ choices for $K$ fresh keys and $3^{\binom v2}$ pair orientations. Silent calls can expand exponentially.
The appendix charges full table scans even with a projection index. Exhaustion assumes sufficient memory and Python recursion depth for syntax, execution and orders.

The guided trials use 64 rounds, a five-by-three window and arities one through four. Alphabet, I7 prices and explicit witness caps vary.
A and its asymmetric ternary analogue share inverse tables at 938 and 560. B/C teach the common east sweep at 5546 under both description caps.
D teaches a conditional call at 89 and reaches 160 under the one-write cap. Both ten-glyph procedures pass all 10,000 width-four words apiece.
The suite also checks four guarded writes, nested rectangles, 16 mixed requests, unequal right-aligned widths and bidirectional ternary sweeps.
The empty program costs 6. Suffix parity costs 1527 with an empty east sweep. A2 writes prefix parity of paired inputs below the answer, then combines that track with the first input going west at 50285.
K costs 4901. It exits with 0 on the first mismatch and with 1 if equality holds through the final column. Each of these three programs benefits from one lesson.
A2 and K each pass all 1,024 unseen width-five pairs. These larger trials establish feasibility without a general quality guarantee.
The tiny oracle enumerates feasible write layouts, relations, bindings, calls and lesson choices directly and shares only the I7 judge.
Two varying outputs require two writes. Each reads a varying source and realizes a bijection. The residual optimum is $277/3$ with a taught auxiliary.

<details>
<summary>Executable appendix · run the single block with python3 -B -W error and assertions enabled</summary>

```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from fractions import Fraction as F
from time import perf_counter
from dataclasses import dataclass, replace

dirs=((0,1),(1,0),(0,-1),(-1,0))
def add(p,q): return p[0]+q[0],p[1]+q[1]

@dataclass(frozen=True)
class SearchSpace:
    G: str='01'
    window: tuple=tuple(product(range(5),range(-1,2)))
    write_arities: tuple=(1,2,3,4)
    max_writes: int=64
    max_sweeps: int=32
    max_guards: int=32
    max_steps: int=64
    max_calls: int=32
    max_defs: int=16 # auxiliaries
    rows: int=256
    L: int=4096
    area: int=256
    ink: int=256
    ticks: int=16384
    H: F=F(100)
    c: F=F(5)
    rho: F=F(1,8)
    s: F=F(1)
    gamma: F=F(8)
    b: F=F(1)
    t: F=F(1)
    p: F=F(1)
    e: F=F(1)
    alpha: F=F(1)

left=deadline=float("inf")

class Stop(Exception): pass
def poll():
    global left
    left-=1
    if left<0 or perf_counter()>deadline: raise Stop

def validate(T,C):
    prices=C.b,C.t,C.p,C.s,C.e,C.alpha,C.gamma
    if (not all(isinstance(x,(int,F)) for x in (*prices,C.c,C.H,C.rho))
        or min(prices)<=0 or min(C.c,C.H)<0 or not 0<C.rho<1):
        raise ValueError("invalid tariff")
    if not C.G or '.' in C.G or len(set(C.G))!=len(C.G):
        raise ValueError("invalid alphabet")
    def pair(q):
        return isinstance(q,tuple) and len(q)==2 and all(isinstance(i,int) for i in q)
    caps=(C.max_writes,C.max_sweeps,C.max_guards,C.max_steps,C.max_calls,C.max_defs,
          C.rows,C.L,C.area,C.ink,C.ticks)
    if (not all(isinstance(n,int) and n>=0 for n in caps)
        or not isinstance(C.write_arities,tuple) or not isinstance(C.window,tuple)
        or not all(isinstance(a,int) and a>0 for a in C.write_arities)
        or not all(pair(o) for o in metered(C.window)) or (0,0) not in C.window
        or len(set(C.window))!=len(C.window)):
        raise ValueError("invalid machine bounds")
    alphabet=set(C.G+'.')
    if not T or not all(isinstance(v,str) for v in metered(T)): raise ValueError("invalid requests")
    for cases in T.values():
        if not isinstance(cases,(tuple,list)) or not cases: raise ValueError("no prompts")
        for b,Y in metered(cases):
            if not isinstance(b,tuple) or not b or not b[0]: raise ValueError("invalid frame")
            h,w=len(b),len(b[0])
            for row in b:
                if not isinstance(row,str) or len(row)!=w or any(x not in alphabet for x in metered(row)):
                    raise ValueError("invalid printed sheet")
            for q,x in metered(Y.items()):
                if not pair(q) or not (0<=q[0]<h and 0<=q[1]<w) or x not in alphabet:
                    raise ValueError("invalid answer")

# tasks = dict[str,list[(tuple of printed row strings,dict[(r,c), char])]], '.' blank
# code = dict[str,tuple of ops], auxiliary names outside tasks
# ('w', tuple of offsets in canonical order, dest index, tuple of sorted row strings)
# ('s',direction pair,checked bool,body tuple), ('m',direction pair), ('x',), ('c',name)
# ('g',test,yes tuple,no tuple), test ('f',direction), ('b',offset), ('e',offset,offset), ('l',offset,char)
def bind(ports, rows):
    # last port solves, retain spatial order to break ties
    def option(p):
        poll()
        return (tuple(sorted(''.join(r[i] for i in p) for r in rows)),
                tuple(ports[i] for i in p),p.index(len(p)-1))
    R,P,j=min(map(option,permutations(range(len(ports)))))
    return ('w',P,j,R)

def description(T,code,C,symbolic=False):
    assert T.keys()<=code.keys() and len(code)-len(T)<=C.max_defs
    L=len(code)-len(T)
    axes,active,Rset,count={},set(),set(),Counter()
    W=set()
    for o in C.window:
        poll()
        W.add(o)
    def definition(v):
        if v not in axes:
            assert v in code and v not in active
            active.add(v)
            axes[v]=block(code[v],False)
            active.remove(v)
        return axes[v]
    def block(seq,loop):
        nonlocal L
        A=set()
        for op in seq:
            poll()
            k=op[0]
            count[k]+=1
            L+=1
            if k=='w':
                _,P,j,R=op
                a=len(P)
                assert a in C.write_arities and 0<=j<a and len(set(P))==a and set(P)<=W
                L+=a
                if symbolic: continue
                assert R and len(R[0])==a
                if R not in Rset:
                    assert 0<len(R)<=C.rows and len(set(R))==len(R)
                    for r in R:
                        poll()
                        assert len(r)==a and set(r)<=set(C.G+'.')
                    assert R==bind(P,R)[3]
                    Rset.add(R)
                    L+=a*len(R)
            elif k=='c':
                assert len(op)==2
                A.update(definition(op[1]))
            elif k=='g':
                _,test,y,n=op
                t,o,*z=test
                assert ((t=='f' and o in dirs and not z) or (o in W and
                    (t=='b' and not z or t=='e' and len(z)==1 and z[0] in W or
                     t=='l' and len(z)==1 and z[0] in set(C.G))))
                L+=len(test)-1
                A.update(block(y,loop)|block(n,loop))
            elif k in ('s','m'):
                d=op[1]
                assert d in dirs and (k!='m' or len(op)==2)
                axis=abs(d[0])
                if k=='s':
                    _,_,checked,body=op
                    B=block(body,True)
                    assert type(checked)==bool and axis not in B
                    A.update(B)
                A.add(axis)
            else: assert op==('x',) and loop
        return A
    for v in code: definition(v)
    for k,m in zip('wsgmc',(C.max_writes,C.max_sweeps,C.max_guards,C.max_steps,C.max_calls)):
        assert count[k]<=m
    assert L<=C.L
    return L,Rset

class Overrun(Exception): pass

def run(root,sheet,Y,code,C,skip=-1,limit=None,start=None,index=None,grow=None):
    if index is None: index={}
    h,w=len(sheet),len(sheet[0])
    if start is None:
        B,p,box={},(0,0),(0,h-1,0,w-1)
        for i,row in enumerate(sheet):
            for j,x in enumerate(row):
                poll()
                if x!='.': B[i,j]=x
    else: B,p,box=start
    ticks=0
    parents,sites,events,calls=[],[],[],[]
    def charge(n,q=None):
        nonlocal ticks,box,area
        ticks+=n
        a,b,c,d=box
        if q is not None:
            i,j=q
            a,b,c,d=box=min(i,a),max(i,b),min(j,c),max(j,d)
        area=(b-a+1)*(d-c+1)
        assert ticks<=C.ticks and area<=C.area and len(B)<=C.ink
    area=0
    charge(1)
    def sample(o):
        q=add(p,o)
        charge(1,q)
        return B.get(q,'.')
    def outside(d):
        charge(1)
        i,j=add(p,d)
        return not (0<=i<h and 0<=j<w)
    def visit(parent,path):
        poll()
        i=len(parents)
        if i==limit: raise Overrun
        parents.append(parent)
        sites.append(path)
        return i
    def move(i,d):
        nonlocal p
        p=add(p,d)
        charge(1,p)
        events.append((i,('m',d),1,None))
    def walk(seq,parent,path):
        for ix,op in enumerate(seq):
            site=path+(ix,)
            i=visit(parent,site)
            if i==skip: continue
            k=op[0]
            if k=='m': move(i,op[1])
            elif k=='w':
                _,P,j,R=op
                u=''.join(map(sample,P))
                assert u[j]=='.'
                if grow is not None: R=grow(R,j,u)
                if (R,j) not in index:
                    proj={}
                    for r in R:
                        poll()
                        key=r[:j]+r[j+1:]
                        proj[key]=None if key in proj else r
                    index[R,j]=proj
                row=index[R,j].get(u[:j]+u[j+1:])
                assert row is not None
                if row[j]!='.': B[add(p,P[j])]=row[j]
                charge(len(R)+2)
                events.append((i,(op,u,row),24+len(P),(R,row)))
            elif k=='g':
                _,test,y,n=op
                t,o,*z=test
                obs=(outside(o),) if t=='f' else (sample(o),sample(z[0])) if t=='e' else (sample(o),)
                ans=obs[0] if t=='f' else obs[0]==('.' if t=='b' else obs[1] if t=='e' else z[0])
                charge(1)
                events.append((i,(k,test,obs,ans),8+len(obs),None))
                if walk(y if ans else n,i,site+(ans,)): return True
            elif k=='s':
                _,d,checked,body=op
                while not walk(body,i,site):
                    if checked:
                        stop=outside(d)
                        events.append((i,('f',d,stop),1,None))
                        if stop: break
                    i=visit(i,site)
                    if i==skip: break
                    move(i,d)
            elif k=='c':
                v=op[1]
                lo=len(events)
                if start is None and skip<0 and grow is None:
                    before=B.copy(),p,box
                    base=ticks
                walk(code[v],i,site)
                if start is None and skip<0 and grow is None:
                    state,trace=run(v,sheet,Y,code,C,start=before,index=index)
                    assert state==(B,p,box,1+ticks-base)
                    assert trace==[e[1] for e in events[lo:]]
                    calls.append((v,i+1,len(parents),lo,len(events),len(site)))
            else:
                events.append((i,op,0,None))
                return True
    walk(code[root],None,())
    if start is not None: return (B,p,box,ticks),[e[1] for e in events]
    for q,x in Y.items():
        poll()
        assert B.get(q,'.')==x
    return ticks,area,parents,sites,events,calls

def compute(T,code,C):
    validate(T,C)
    L,tables=description(T,code,C)
    ticks=area=0
    X,marks=defaultdict(list),defaultdict(set)
    index={}
    for root,cases in T.items():
        for sheet,Y in cases:
            t,a,parents,sites,events,calls=run(root,sheet,Y,code,C,index=index)
            ticks+=t
            area=max(area,a)
            good=set()
            for i,parent in enumerate(parents):
                poll()
                try: run(root,sheet,Y,code,C,i,len(parents),index=index)
                except Overrun: pass
                except AssertionError:
                    if parent is None or parent in good: good.add(i)
            calls.append((root,0,len(parents),0,len(events),0))
            for v,l,r,b,e,d in calls:
                if d and v in T: continue
                for i in range(l,r):
                    poll()
                    if i in good: marks[v,sites[i][d:]].add(sheet)
                X[v].append([(pos,w,f,sites[i][d:] if i in good else None)
                             for i,pos,w,f in events[b:e]])
    B,patterns,facts,used={},defaultdict(set),defaultdict(set),set()
    for v,xs in X.items():
        P,U=set(),set()
        for x in xs:
            ok=True
            tau=tuple(pos for pos,*_ in x)
            P.add(tau)
            for pos,w,f,site in x:
                poll()
                if f: U.add(f)
                if w and len(marks[v,site])<2: ok=False
                elif f: facts[f].add(v)
            if ok and tau: patterns[tau].add(v)
        used.update(U)
        B[v]=len(P)+len(U)
    for R in tables:
        for r in R:
            poll()
            assert (R,r) in used
    lengths={len(u) for u in patterns}
    loads,possible=defaultdict(list),{v:set() for v in X}
    for v,xs in X.items():
        for x in xs:
            tau=tuple(pos for pos,*_ in x)
            whole=[set() for _ in x]
            for n in lengths:
                poll()
                for i in range(len(x)-n+1):
                    poll()
                    suppliers=patterns.get(tau[i:i+n])
                    if suppliers:
                        for j in range(i,i+n):
                            poll()
                            whole[j].update(suppliers)
            weights=Counter()
            for (_,w,f,_),S in zip(x,whole):
                poll()
                if not w: continue
                weights[frozenset(S)]+=w-8*bool(f)
                if f: weights[frozenset(S|facts[f])]+=8
            for S in weights: possible[v].update(S-{v})
            loads[v].append(weights)
    cache={}
    def h(v,M):
        key=v,frozenset(M)
        if key not in cache:
            peak=0
            for weights in loads[v]:
                poll()
                warm=cold=0
                for S,w in weights.items():
                    if S.isdisjoint(M): cold+=w
                    else: warm+=w
                peak=max(peak,1+F(cold+C.rho*warm,8))
            cache[key]=peak
        return cache[key]
    return L,ticks,area,B,h,possible

def verify(T,code,C,M):
    L,ticks,area,B,h,_=compute(T,code,C)
    assert T.keys()<=M.keys()<=B.keys()
    assert all(any(v in M[r] for r in T) for v in M.keys()-T.keys())
    J=C.b*L+C.t*ticks+C.p*area+C.s*len(M)
    for v,A in M.items():
        poll()
        assert v not in A and A<=M.keys() and all(M[u]<=A for u in A)
        parents=A.difference(*(M[u] for u in A))
        peak=h(v,A)
        assert peak<=C.H and all(h(v,A-{u})>peak for u in parents)
        J+=C.e*len(parents)+C.alpha*B[v]+C.gamma*max(0,peak-C.c)
    return F(J)

def metered(xs):
    for x in xs:
        poll()
        yield x

def read(b,p):
    i,j=p
    return b[i][j] if 0<=i<len(b) and 0<=j<len(b[0]) else '.'

def local_fit(records,C):
    if not records: return
    # A repeated static slot has one input set across all its visits.
    def write(d,prior):
        cols=sorted((o for o in metered(C.window) if o!=d),
                    key=lambda o:(o not in prior, abs(o[0])+abs(o[1])))
        for a in sorted(C.write_arities):
            if a>len(C.window): break
            for src in combinations(cols,a-1):
                poll()
                R={}
                for X,Y,_ in records:
                    poll()
                    key=''.join((Y if o in prior else X)[o] for o in src)
                    if R.setdefault(key,Y[d])!=Y[d] or len(R)>C.rows: break
                else:
                    return bind(src+(d,),[k+v for k,v in R.items()])
    targets=[d for d in records[0][1] if any(Y[d]!='.' for X,Y,_ in metered(records))]
    body=[]
    while targets:
        for d in targets:
            op=write(d,{w[1][w[2]] for w in body})
            if op:
                body.append(op)
                targets.remove(d)
                break
        else: return
    return tuple(body)

def tests(C):
    for d in dirs: yield ('f',d),lambda X,f:f[d]
    for o in C.window:
        yield ('b',o),lambda X,f:X[o]=='.'
        for a in reversed(C.G): yield ('l',o,a),lambda X,f:X[o]==a
    for o,p in combinations(C.window,2): yield ('e',o,p),lambda X,f:X[o]==X[p]

def dispatch(records,C):
    # Try to explain a changing set of required ink sites by a single test.
    masks={}
    for X,Y,F0 in records:
        poll()
        masks.setdefault(tuple(o for o in metered(Y) if Y[o]!='.'),[]).append((X,Y,F0))
        if len(masks)>2: return
    if len(masks)!=2 or not C.max_guards: return
    left,right=masks.values()
    for t,test in tests(C):
        poll()
        side=test(left[0][0],left[0][2])
        if all(test(x,f)==val for group,val in ((left,side),(right,not side))
               for x,y,f in metered(group)):
            a,b=[local_fit(g,C) for g in ((left,right) if side else (right,left))]
            if a is not None and b is not None: return (('g',t,a,b),)

def stopping(records,paths,C):
    # Retain visits through the first deposit, requiring a blank tail.
    def ink(record):
        return any(a!='.' for a in record[1].values())
    visits=[]
    it=iter(records)
    for path in paths:
        group=[next(it) for _ in metered(path)]
        stops=[i for i,rec in enumerate(group) if ink(rec)]
        if len(stops)>1: return
        visits.extend(group[:stops[0]+1] if stops else group)
    if len(visits)==len(records): return
    def tree(group,k):
        active=list(map(ink,metered(group)))
        if not any(active): return ()
        if all(active):
            body=local_fit(group,C)
            if body: return body+(('x',),)
            return
        if not k: return
        best=None
        for t,test in tests(C):
            arms=[[],[]]
            for rec in metered(group):
                arms[test(rec[0],rec[2])].append(rec)
            if not all(arms): continue
            score=max((len(arm) for arm in arms
                       if all(ink(r)==ink(arm[0]) for r in metered(arm))),default=0)
            if score and (not best or score>best[0]): best=score,t,arms
        if best:
            _,t,(no,yes)=best
            a,b=tree(yes,k-1),tree(no,k-1)
            if a is not None and b is not None: return (('g',t,a,b),)
    return tree(visits,C.max_guards)

def trace(paths,cases,offsets,C,extra=None,fused=None):
    records=[]
    for i,((b,Y),path) in enumerate(zip(cases,paths)):
        board={} if extra is None or fused is not None else extra[i].copy()
        for p in path:
            poll()
            if fused is not None:
                site=add(p,fused)
                board[site]=extra[i][site]
            X={}
            for o in C.window:
                poll()
                q=add(p,o)
                X[o]=board.get(q,read(b,q))
            if any(X[o]!='.' for o in metered(offsets)): return []
            values={o:Y[add(p,o)] for o in metered(offsets)}
            f={d:not(0<=add(p,d)[0]<len(b) and 0<=add(p,d)[1]<len(b[0])) for d in dirs}
            records.append((X,values,f))
            board.update((add(p,o),v) for o,v in values.items())
    return records

def codes(paths,cases,target,C):
    # Learn prefix states from a terminal observation and common continuations.
    cols=sorted(metered(C.window),key=lambda o:abs(o[0])+abs(o[1]))
    for size in range(1,min(len(cols),max(C.write_arities,default=0))-1):
        for src in combinations(cols,size):
            final={}
            sample=[]
            alphabet=set()
            for (b,Y),path in zip(cases,paths):
                w=tuple(tuple(read(b,add(p,o)) for o in src) for p in metered(path))
                sample.append(w)
                alphabet.update(w)
                y=Y[add(path[-1],target)]
                if final.setdefault(w,y)!=y: break
            else:
                # The current response may read the current symbol as well as state.
                future=tuple((a,) for a in sorted(alphabet))
                for probes in (((),),future,((),)+future):
                    labels={}
                    delta={}
                    label={():'.'}
                    for w in sorted(final,key=lambda x:(len(x),x)):
                        poll()
                        if not all(w+a in final for a in metered(probes)): continue
                        sig=tuple(final[w+a] for a in probes)
                        state=labels.setdefault(sig,len(labels))
                        if state>=len(C.G) or w[:-1] not in label: break
                        k=(label[w[:-1]],w[-1])
                        if delta.setdefault(k,C.G[state])!=C.G[state]: break
                        label[w]=C.G[state]
                    else:
                        states=[]
                        for w in sample:
                            s='.'
                            seq=[]
                            for a in metered(w):
                                s=delta.get((s,a))
                                if s is None: break
                                seq.append(s)
                            if len(seq)!=len(w): break
                            states.append(seq)
                        else: yield states

def hidden(paths,cases,targets,d,C):
    for t in targets:
        for states in codes(paths,cases,t,C):
            for o in C.window:
                poll()
                scratch=[]
                for (b,Y),path,seq in zip(cases,paths,states):
                    poll()
                    S={add(p,o):v for p,v in metered(zip(path,seq))}
                    if any(q in Y or read(b,q)!='.' for q in metered(S)): break
                    scratch.append(S)
                else:
                    prod=local_fit(trace(paths,[(b,S) for (b,Y),S in metered(zip(cases,scratch))],(o,),C),C)
                    if not prod: continue
                    use=local_fit(trace(paths,cases,targets,C,scratch,o),C)
                    if use: yield (('s',d,True,prod+use),)
                    rev=[path[::-1] for path in metered(paths)]
                    use=local_fit(trace(rev,cases,targets,C,scratch),C)
                    if use: yield (('s',d,True,prod),('s',(-d[0],-d[1]),True,use))

def path_for(b,p,d,e):
    def advance(p,a):
        if a:
            i,j=q=add(p,a)
            if 0<=i<len(b) and 0<=j<len(b[0]): return q
    path=[]
    while p:
        poll()
        path.append(p)
        if e:
            while (q:=advance(p,e)):
                poll()
                path.append(q)
                p=q
            while (q:=advance(p,(-e[0],-e[1]))):
                poll()
                p=q
        p=advance(p,d)
    return path

def wrap(body,d,e):
    if e: body=(('s',e,True,body),('s',(-e[0],-e[1]),True,()))
    return (('s',d,True,body),) if d else body

def propose(cases,C):
    if all(read(b,q)==v for b,Y in metered(cases) for q,v in metered(Y.items())):
        yield ()
        return
    single=[(None,None)]+[(d,None) for d in dirs if C.max_sweeps]
    nested=[(d,e) for d,e in product(dirs,repeat=2)
            if C.max_sweeps>=3 and bool(d[0])!=bool(e[0])]
    for n in range(C.max_steps+1):
        for walks in (single,nested):
            latent=[]
            for move in (dirs if n else ((0,0),)):
                start=(n*move[0],n*move[1])
                prefix=(('m',move),)*n
                straight=None
                routes=[(d,e,False) for d,e in walks]
                if C.max_sweeps>=2:
                    routes.extend((d,e,True) for d,e in walks if d and not e)
                for d,e,back in routes:
                    paths=[path_for(b,start,d,e) for b,Y in metered(cases)]
                    approach=prefix
                    if back:
                        if all(len(path)==1 for path in metered(paths)): continue
                        approach+=wrap((),d,None)
                        d=(-d[0],-d[1])
                        paths=[path_for(b,path[-1],d,None) for (b,Y),path in metered(zip(cases,paths))]
                    if d and all(len(path)==1 for path in metered(paths)): continue
                    targets=[]
                    for o in C.window:
                        poll()
                        if all(add(p,o) in Y for (_,Y),path in zip(cases,paths) for p in metered(path)):
                            targets.append(o)
                    if not targets or any(len(Y)!=len(path)*len(targets) or
                            {add(p,o) for p in path for o in metered(targets)}!=Y.keys()
                            for (_,Y),path in metered(zip(cases,paths))): continue
                    records=trace(paths,cases,targets,C)
                    if not records: continue
                    if d and not e and C.max_guards:
                        stop=stopping(records,paths,C)
                        if stop: yield approach+wrap(stop,d,e)
                    choice=dispatch(records,C)
                    if choice: yield approach+wrap(choice,d,e)
                    body=local_fit(records,C)
                    if body is not None and d: yield approach+wrap(body,d,e)
                    if body is not None and not d: straight=prefix+body
                    if d and not e and body is None: latent.append((approach,paths,targets,d))
                if straight is not None: yield straight
            for prefix,paths,targets,d in latent:
                for body in hidden(paths,cases,targets,d,C): yield prefix+body

def teach(T,C,data,complete=False):
    L,ticks,area,B,h,possible=data
    M={}
    exact=True
    sizes=[]
    todo=set(B)
    while todo:
        group={min(todo)}
        todo-=group
        while True:
            poll()
            more={v for v in todo if group & possible[v] or any(v in possible[u] for u in group)}
            if not more: break
            group.update(more)
            todo-=more
        roots=group.intersection(T)
        if not roots: continue
        sizes.append(len(group))
        best=None
        def append(A,v,k):
            supply=sorted(possible[v].intersection(A))
            for n in range(min(k,len(supply))+1):
                for pp in combinations(supply,n):
                    poll()
                    p=frozenset(pp)
                    above=frozenset().union(*(A[u] for u in p))
                    if above & p: continue
                    m=p|above
                    peak=h(v,m)
                    if peak<=C.H and all(h(v,m-{u})>peak for u in pp):
                        yield C.s+C.alpha*B[v]+C.e*n+C.gamma*max(0,peak-C.c),m
        def finish(A,cost):
            nonlocal best
            used=set().union(*(A[v] for v in roots))
            if A.keys()-roots<=used and (best is None or cost<best[0]):
                best=cost,A
        if complete or len(group)<=4:
            def visit(A,cost):
                if best and cost>=best[0]: return
                if roots<=A.keys():
                    finish(A,cost)
                    return
                for v in sorted(group-A.keys()):
                    for delta,m in append(A,v,len(A)):
                        visit({**A,v:m},cost+delta)
            visit({},0)
        else:
            exact=False
            def evaluate(seq):
                A={}
                cost=0
                for v in seq:
                    choice=min(append(A,v,3),key=lambda pair:pair[0],default=None)
                    if choice is None: return
                    delta,A[v]=choice
                    cost+=delta
                finish(A,cost)
            for vertices in (roots,group):
                order=sorted(vertices,key=lambda v:(v in roots,h(v,frozenset()),v))
                evaluate(order)
                for i,v in enumerate(order):
                    rest=order[:i]+order[i+1:]
                    for j in range(len(order)):
                        evaluate(rest[:j]+[v]+rest[j:])
        if best is None: return None
        M.update(best[1])
    return M,exact,sizes

def parts(block):
    for i,op in enumerate(block):
        for j in range(i+1,len(block)+1):
            poll()
            yield block[i:j]
        for sub in children(op): yield from parts(sub)

def children(op):
    return op[2:] if op[0]=='g' else op[3:] if op[0]=='s' else ()

def rewrite(block,part,change):
    out=[]
    while block:
        poll()
        if block[:len(part)]==part:
            out.extend(change)
            block=block[len(part):]
        else:
            op,block=block[0],block[1:]
            subs=children(op)
            if subs: op=op[:-len(subs)]+tuple(rewrite(b,part,change) for b in subs)
            out.append(op)
    return tuple(out)

def joins(code):
    writes=dict.fromkeys(p[0] for b in code.values() for p in parts(b)
                         if len(p)==1 and p[0][0]=='w')
    for a,b in combinations(writes,2):
        if len(a[1])!=len(b[1]): continue
        for p in permutations(range(len(b[1]))):
            poll()
            R=set(a[3])|{''.join(r[i] for i in p) for r in b[3]}
            if len(R)>=len(a[3])+len(b[3]): continue
            if a[3]==b[3] and len(R)>len(a[3]): continue
            if any(len({r[:j]+r[j+1:] for r in R})<len(R)
                   for j in (a[2],p.index(b[2]))): continue
            _,order,_,table=bind(tuple(range(len(p))),R)
            def align(w,perm):
                return ('w',tuple(w[1][i] for i in perm),perm.index(w[2]),table)
            x=align(a,order)
            y=align(b,tuple(p[i] for i in order))
            if (a,b)==(x,y): continue
            yield {v:rewrite(rewrite(body,(a,),(x,)),(b,),(y,)) for v,body in code.items()}

def instructions(C,names,remaining,loop,tables):
    # Header, marginal description (including first row), new table arities.
    if loop: yield ('x',),1,tables
    if remaining['m']:
        for d in dirs: yield ('m',d),1,tables
    if remaining['c']:
        for v in names: yield ('c',v),1,tables
    if remaining['s']:
        for d in dirs:
            for checked in (True,False): yield ('s',d,checked),1,tables
    if remaining['g']:
        for d in dirs: yield ('g',('f',d)),2,tables
        for o in C.window:
            yield ('g',('b',o)),2,tables
            for a in C.G: yield ('g',('l',o,a)),3,tables
            for p in C.window: yield ('g',('e',o,p)),3,tables
    if remaining['w'] and C.rows:
        for a in metered(C.write_arities):
            if a>len(C.window): continue
            for P in combinations(C.window,a):
                for j in range(a):
                    yield ('w',P,j,len(tables)),1+2*a,tables+(a,)
            for i,b in enumerate(tables):
                if b==a:
                    for P in permutations(C.window,a):
                        for j in range(a): yield ('w',P,j,i),1+a,tables

class Need(Exception): pass

def residual(T,C,floor,competitive,offer):
    def fill(code,rows,L):
        if L>C.L or not competitive(floor+C.b*L): return
        def lookup(i,j,u):
            for r in metered(rows[i]):
                if r[:j]+r[j+1:]==u[:j]+u[j+1:]: return rows[i]
            raise Need(i,j,u)
        try:
            for v,cases in T.items():
                for b,Y in cases: run(v,b,Y,code,C,grow=lookup)
        except Need as missing:
            i,j,u=missing.args
            if len(rows[i])<C.rows:
                for a in '.'+C.G:
                    R=rows[i]+(u[:j]+a+u[j+1:],)
                    yield fill(code,rows[:i]+(R,)+rows[i+1:],L+len(u)*bool(rows[i]))
            return
        except AssertionError:
            return
        if not all(rows): return
        bindings=[bind(tuple(range(len(R[0]))),R) for R in rows]
        if len({w[3] for w in bindings})!=len(rows): return
        def freeze(seq):
            for op in metered(seq):
                if op[0]=='w':
                    _,P,j,i=op
                    _,order,_,R=bindings[i]
                    yield ('w',tuple(P[k] for k in order),order.index(j),R)
                else:
                    sub=children(op)
                    yield op[:-len(sub)]+tuple(tuple(freeze(b)) for b in sub) if sub else op
        offer({v:tuple(freeze(b)) for v,b in code.items()},True)

    def extend(opened,code,remaining,tables,L):
        if L>C.L or not competitive(floor+C.b*L): return
        if not opened:
            try: description(T,code,C,symbolic=True)
            except AssertionError: return
            yield fill(code,((),)*len(tables),L)
            return
        # Close this sequence, or keep it open by adding one instruction.
        owner,seq,loop=opened[-1]
        stack=opened[:-1]
        if isinstance(owner,str):
            yield extend(stack,{**code,owner:seq},remaining,tables,L)
        elif owner[0]=='g' and len(owner)==2:
            yield extend(stack+((owner+(seq,),(),loop),),code,remaining,tables,L)
        else:
            parent,body,inside=stack[-1]
            yield extend(stack[:-1]+((parent,body+(owner+(seq,),),inside),),code,remaining,tables,L)
        if L==C.L: return
        for op,cost,new in instructions(C,names,remaining,loop,tables):
            k=op[0]
            if k in ('s','g'): frames=opened+((op,(),loop or k=='s'),)
            else: frames=stack+((owner,seq+(op,),loop),)
            counts=remaining.copy()
            counts[k]-=1
            yield extend(frames,code,counts,new,L+cost)

    counts=Counter(w=C.max_writes,s=C.max_sweeps,g=C.max_guards,m=C.max_steps,c=C.max_calls)
    names=list(T)
    name='@'
    for n in range(min(C.max_defs,C.L)+1):
        lower=floor+C.b*n
        if not competitive(lower): return
        frames=tuple((v,(),False) for v in reversed(names))
        stack=[extend(frames,{},counts,(),n)]
        while stack:
            poll()
            child=next(stack[-1],None)
            if child is None: stack.pop()
            else: stack.append(child)
            yield lower
        while name in names: name+='@'
        names.append(name)

def solve(T,C,seconds=60,nodes=10**8,rounds=None):
    global left,deadline
    left,deadline=nodes,perf_counter()+seconds
    record=None
    lower=F(0)
    def competitive(bound):
        return record is None or bound<record[0]
    def offer(code,complete=False):
        nonlocal record
        try: data=compute(T,code,C)
        except AssertionError: return None
        if complete:
            L,ticks,area,B,h,_=data
            bound=C.b*L+C.t*ticks+C.p*area
            for v in T:
                peak=h(v,B.keys()-{v})
                if peak>C.H: return
                bound+=C.s+C.alpha*B[v]+C.gamma*max(0,peak-C.c)+C.e*(h(v,())>C.H)
            if not competitive(bound): return
        result=teach(T,C,data,complete)
        if result:
            M,exact,sizes=result
            J=verify(T,code,C,M)
            if competitive(J): record=(J,code,M,exact,sizes,data[:3])
        return data
    def repair(code,focus=None):
        data=offer(code)
        yield
        counts=Counter(p for v,b in code.items() if not focus or v==focus for p in parts(b))
        name='@'
        while name in code: name+='@'
        for p,n in counts.most_common():
            if n==1 and data and all(data[4](v,())<=min(C.c,C.H)
                                    for v,b in code.items() if p in parts(b)): continue
            trial={u:rewrite(body,p,(('c',name),)) for u,body in code.items()}
            offer({**trial,name:p})
            yield
        return data
    def guided():
        streams={v:propose(cases,C) for v,cases in T.items()}
        code={v:next(stream,None) for v,stream in streams.items()}
        if None in code.values(): return
        data=yield from repair(code)
        for v in T:
            if data and data[4](v,())<=C.H: continue
            alt=next(streams[v],None)
            if alt is not None: yield from repair({**code,v:alt})
        if record and len(T)>1:
            _,current,M,*_=record
            priced=compute(T,current,C)[4]
            worst=max(T,key=lambda v:priced(v,M[v]))
            if priced(worst,M[worst])>C.c:
                yield from repair(current,worst)
        seen=set()
        for trial in joins(record[1] if record else code):
            key=tuple(trial.values())
            if key not in seen:
                seen.add(key)
                offer(trial)
                yield
    try:
        validate(T,C)
        area=ticks=0
        floor=F(0)
        for cases in T.values():
            peak=1
            for b,Y in metered(cases):
                missing=sum(read(b,q)!=a for q,a in metered(Y.items()))
                ticks+=1+4*missing
                area=max(area,len(b)*len(b[0]))
                peak=max(peak,1+C.rho*F(25*missing,8))
            floor+=C.s+C.alpha+C.gamma*max(0,peak-C.c)
        lower=floor+C.t*ticks+C.p*area
        search=residual(T,C,lower,competitive,offer)
        guide=guided()
        while rounds is None or rounds>0:
            if rounds is not None: rounds-=1
            bound=next(search,None)
            if bound is None: return record,True,record[0] if record else None
            lower=bound
            next(guide,None)
    except Stop:
        pass
    finally:
        left=deadline=float('inf')
    return record,False,min(lower,record[0]) if record else lower

def words(G,n):
    for i in range(1,n+1):
        yield from map(''.join,product(G,repeat=i))

def absence():
    T={'F':[],'R':[]}
    for x,y in product('01',words('01',2)):
        y=y.rjust(2,'.')
        z=(y[0] if x=='0' else {'0':'.','.':'0','1':'1'}[y[0]])+y[1]
        for v,i in [('F',2),('R',1)]:
            b=[x+'0',y,z]
            Y=dict(enumerate(b[i]))
            b[i]='..'
            T[v].append((tuple(b),{(i,j):a for j,a in Y.items()}))
    return T

def folded(G,n,q=0):
    for w in words(G,n):
        sums=[sum(map(int,w[:i+1])) for i in range(len(w))]
        yield (w,'.'*len(w)),{(1,i):str((sum(sums[i:])+q*(len(w)-i))%len(G))
                              for i in range(len(w))}

D=[((f+x,'..'),{(1,0):x if f=='1' else '.',(1,1):str(1-int(x))})
   for f,x in product('01',repeat=2)]
A=absence()
BC={v:list(folded('01',4,q)) for q,v in enumerate('UV')}
ten='0123456789'
big={'Z':list(folded(ten,3))}
small=SearchSpace()
middle=replace(small,H=30,c=17,gamma=128,s=100,L=56,area=18,ink=12,ticks=103)
tight=replace(small,H=6,c=6,gamma=128)
large=replace(small,G=ten)

def mixed():
    T={**A,**BC,'D':D}
    for op,fn in enumerate((int.__xor__,int.__and__,int.__or__)):
        for gap in range(2):
            T[f't{op}{gap}']=[((x+'.'*gap+y,'.'*(2+gap)),{(1,1):str(fn(int(x),int(y)))})
                            for x,y in product('01',repeat=2)]
        T[f's{op}']=[((x,y,'.'*len(x)),{(2,i):str(fn(int(a),int(b)))
                        for i,(a,b) in enumerate(zip(x,y))})
                      for x in words('01',3) for y in words('01',3) if len(x)==len(y)]
    for i in (0,2):
        T[f"extra{i}"]=[((x+"."+y,"..."),{(1,i):str(int(x)^int(y))}) for x,y in product("01",repeat=2)]
    return T

def flags():
    for w in words('01',4):
        Y={}
        for i,x in enumerate(w):
            for r in range(1,5):
                j=i+(-1 if r%2 else 1)
                Y[r,i]=((w[j] if 0<=j<len(w) else '0') if (r-1)//2==int(x) else '.')
        yield (w,)+('.'*len(w),)*4,Y

def projected(n):
    for w in words(ten,n):
        yield (w,'.'*len(w)),{(1,i):str(sum(map(int,w[:i+1]))%10//2)
                              for i in range(len(w))}
tiles={'tile':[(('.'*w,)*h,{(i,j):'.' if j==w-1 else '1'
                 for i,j in product(range(h),range(w))}) for h,w in product(range(1,5),repeat=2)]}

def writes(code):
    return [p[0] for b in code.values() for p in parts(b) if len(p)==1 and p[0][0]=='w']

blank={'blank':[((x,'.'),{(1,0):'.'}) for x in '01']}
B={'B':[((w,'.'*len(w)),{(1,i):str(sum(map(int,w[i:]))%2) for i in range(len(w))})
        for w in words('01',4)]}

def paired(n,comparison):
    for bits in product('01',repeat=2*n):
        x,y=''.join(bits[:n]),''.join(bits[n:])
        if comparison:
            i=next((j for j in range(n) if x[j]!=y[j]),n-1)
            z='.'*i+str(int(x==y))+'.'*(n-i-1)
        else:
            h=[sum(int(a)^int(b) for a,b in zip(x[:j+1],y[:j+1]))%2 for j in range(n)]
            z=''.join(str((sum(map(int,x[j:]))+sum(h[j:]))%2) for j in range(n))
        yield (x,y,'.'*n),{(2,i):a for i,a in enumerate(z)}

A2={'A2':[case for n in range(1,5) for case in paired(n,False)]}
comparison={'K':[case for n in range(1,5) for case in paired(n,True)]}

def aligned():
    for x,y in product(words('01',3),repeat=2):
        n=max(len(x),len(y))
        a,b=x.rjust(n,'.'),y.rjust(n,'.')
        z=''.join('.' if i=='.' or j=='.' else str(int(i)^int(j)) for i,j in zip(a,b))
        yield (a,b,'.'*n),{(2,i):v for i,v in enumerate(z)}

def dual():
    T={'u':[],'v':[]}
    for n in (1,2,3):
        for bits in product('012',repeat=2*n):
            x,y=''.join(bits[:n]),''.join(bits[n:])
            z=''.join(str((int(a)+int(b))%3) for a,b in zip(x,y))
            T['u'].append(((x,y,'.'*n),{(2,i):a for i,a in enumerate(z)}))
            T['v'].append(((z,'.'*n,x),{(1,i):a for i,a in enumerate(y)}))
    return T

def check(T,C=small):
    result,exhausted,lower=solve(T,C,rounds=64)
    assert result and not exhausted
    J,code,M,exact,sizes,physical=result
    assert lower<=J==verify(T,code,C,M)
    print(tuple(T),J,physical,lower,exact,sizes)
    return J,code,M

J,code,M=check(A,replace(small,s=100))
a,b=writes(code)
assert J==938 and a[3]==b[3] and len(a[3])==6 and a[2]!=b[2] and any(M.values())
for cap in (56,54):
    J,code,M=check(BC,replace(middle,L=cap))
    assert J==5546 and M['U']==M['V']=={'@'} and code['@'][0][0]=='s'
    w=code['@'][0][3][0]
    assert w[1][w[2]]==(2,0)
J,code,M=check({'D':D},tight)
assert J==89 and M['D']=={'@'} and code['D'][0][0]=='g'
assert sum(len(run('D',b,Y,code,tight)[-1]) for b,Y in D)==2
assert check({'D':D},replace(tight,max_writes=1))[0]==160
for T,source in [(big,lambda n:folded(ten,n)),({'Z':list(projected(3))},projected)]:
    J,code,M=check(T,large)
    w=writes(code)[0]
    assert len(w[3])==110 and w[1][w[2]]==(2,0)
    count=0
    for sheet,Y in source(4):
        if len(sheet[0])==4:
            run('Z',sheet,Y,code,large)
            count+=1
    assert count==10000
    print('all 10000 width-four answers passed')
J,code,M=check({'flags':list(flags())},small)
assert len(writes(code))==4 and any(p[0][0]=='g' for b in code.values() for p in parts(b))
J,code,M=check(tiles,small)
assert code['tile'][0][0]=='s' and code['tile'][0][3][0][0]=='s'
J,code,M=check(mixed(),small)
assert len({code['s'+str(i)][0][3][0][3] for i in range(3)})==3
assert all(code[f't{i}1'][0][0]=='m' and code[f't{i}0'][0][0]=='w' and
           code[f't{i}1'][-1][3]==code[f't{i}0'][0][3]==code[f's{i}'][0][3][0][3]
           for i in range(3))
assert M['F'] or M['R']
left,deadline=10000000,perf_counter()+30
K={'v':[((x,'.'),{(1,0):str(1-int(x))}) for x in '01']}
x,y,z=(0,0),(1,0),(2,0)
for o,i,j,peak in [(x,z,x,F(69,8)),(z,x,z,F(185,32))]:
    def inv(a): return (('w',(a,y),1,('01','10')),)
    program={'p':(('w',(x,z),1,('00','11')),),'v':(('c','p'),('g',('l',o,'1' if o==x else '0'),inv(i),inv(j)))}
    assert compute(K,program,tight)[4]('v',{'p'})==peak
print('controls passed')

# Interrupt inside board, window and diagnostic work.
def interrupted(f,n):
    global left,deadline
    left,deadline=n,perf_counter()+5
    try: f()
    except Stop:
        assert left==-1
        return
    raise AssertionError
interrupted(lambda:run('v',('0'*50000,),{}, {'v':()},small),100)
huge=replace(small,window=tuple((0,i) for i in range(50000)))
interrupted(lambda:next(propose(D,huge)),100)
interrupted(lambda:run('v',('0','.'),K['v'][0][1],program,tight,0,4),3)
left=deadline=float("inf")
assert solve(A,small,seconds=0)[:2]==(None,False)
partial,done,bound=solve(A,replace(small,s=100),nodes=20000)
assert partial and not done and bound<=partial[0]==verify(A,partial[1],replace(small,s=100),partial[2])
# Break A's destination symmetry and change spatial order too.
inverse={'a':[],'b':[]}
for x,y in product('012',repeat=2):
    z=str((int(x)+int(y))%3)
    inverse['a'].append(((x,y,'.'),{(2,0):z}))
    inverse['b'].append(((z,'.',x),{(1,0):y}))
J,code,M=check(inverse,replace(small,G='012',s=100,c=3))
a,b=writes(code)
assert J==560 and a[3]==b[3] and a[2]!=b[2] and a[1]!=b[1] and any(M.values())

J,code,M=check(blank)
assert J==6 and code=={'blank':()}
J,code,M=check(B)
assert J<=1601 and code['B'][0]==('s',dirs[0],True,()) and len(writes(code))==1
for T,stop in ((A2,False),(comparison,True)):
    J,code,M=check(T)
    root,=T
    if stop:
        assert J<=4904 and any(p==(('x',),) for b in code.values() for p in parts(b))
    else:
        assert len(code[root])==2 and all(op[0]=='s' for op in code[root])
        assert any(w[1][w[2]][0]>=3 for w in writes(code))
    count=0
    for b,Y in paired(5,stop):
        run(root,b,Y,code,small)
        count+=1
    assert count==1024
    print(root,count,'width-five answers passed')

check({"blank-symbol":[((x.replace("0","."),y,z),Y) for (x,y,z),Y in A2["A2"]]})
check({'D':list(aligned())})
J,code,M=check(dual(),replace(small,G='012',s=100,c=3))
a,b=writes(code)
assert a[3]==b[3] and a[2]!=b[2] and a[1]!=b[1] and any(M.values())
assert all(code[v][0][0]=='s' for v in ('u','v'))

for b,Y in [(['0'],{}),((),{}),(('',),{}),(('0','..'),{}),(('3',),{}),(('.',),{(0,0):'3'}),
            (('.',),{(-1,0):'.'}),(('.',),{(0,1):'.'})]:
    try: solve({'r':[(b,Y)]},small)
    except ValueError: pass
    else: raise AssertionError((b,Y))
for bad_T,bad_C in [({'r':iter([(('.',),{(0,0):'1'})])},small),
                    ({'r':[(('.',),{(0,0):'1'})]},replace(small,write_arities=iter((1,)))),
                    ({'r':[(('.',),{(0,0):'1'})]},replace(small,window=iter(((0,0),))))]:
    try: solve(bad_T,bad_C)
    except ValueError: pass
    else: raise AssertionError("accepted one-shot iterator")

# Two nonconstant target cells force two productive writes. Both map three
# distinct samples bijectively, so enumerate every permutation table up front.
x,y,z=(0,0),(1,0),(2,0)
tiny={'r':[((a,'.','.'),{x:a,y:b,z:a}) for a,b in zip('012','120')]}
limits=replace(small,G='012',window=(x,y,z),write_arities=(1,2),rows=3,L=14,max_defs=1,
               max_calls=1,max_writes=2,max_sweeps=0,max_steps=0,max_guards=0,
               H=5,c=4,b=F(3,2),t=F(4,3),p=F(7,5),s=F(2,3),e=F(3,4),alpha=F(2,5),gamma=1)
def brute():
    def choices(src,dst):
        for values in permutations('012'):
            R=tuple(a+b for a,b in zip('012',values))
            if R<=tuple(sorted(row[::-1] for row in R)):
                for ports in permutations((src,dst)):
                    yield ('w',ports,ports.index(dst),R)
    def layouts(seq):
        yield {'r':seq}
        yield {'r':seq,'a':()}
        yield {'r':seq,'a':(('c','r'),)}
        for i in range(3):
            for j in range(i,3):
                yield {'r':seq[:i]+(('c','a'),)+seq[j:],'a':seq[i:j]}
    for first,second in permutations((y,z)):
        for src in (x,first):
            for seq in product(choices(x,first),choices(src,second)):
                for code in layouts(seq):
                    for M in ({'r':set()},{'r':{'a'},'a':set()}):
                        try: yield verify(tiny,code,limits,M)
                        except AssertionError: pass

optimum=min(brute())
assert optimum==F(277,3)
partial,done,bound=solve(tiny,limits,rounds=10000)
assert not done and 0<bound<=optimum and (partial is None or optimum<=partial[0])
assert next(propose(tiny['r'],limits),None) is None
record,done,bound=solve(tiny,limits)
assert done and record and record[0]==bound==optimum==verify(tiny,record[1],limits,record[2])
a,b=writes(record[1])
assert len(record[2])==2 and a[3]==b[3] and a[2]!=b[2]
assert solve(tiny,replace(limits,L=13))==(None,True,None)
print('certified',optimum)
sparse={'r':[((a,'.'),{x:a,y:b}) for a,b in zip('01','.1')]}
single=replace(limits,G='01',window=(x,y),max_writes=1,max_calls=0,max_defs=0,L=7)
record,done,bound=solve(sparse,single)
assert done and record and record[0]==bound
assert any('.' in row for row in writes(record[1])[0][3])
impossible=replace(single,write_arities=(10**20,))
assert solve({'r':[(('.',),{x:'1'})]},impossible)==(None,True,None)
```

</details>
