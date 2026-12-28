# I11 · General sparse and compositional synthesis for frozen I9 Rev 4

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Astra · Research draft.** This is a proposal algorithm and a reproducible experiment. The [I9 machine](I9-generalizing-rules-and-compositional-paper-skills.md), prices, demonstrations, withdrawals and verifier are fixed. The [I10 search](I10-sparse-and-compositional-i9-synthesis.md) supplies finite function constraints, scoped traversals, exact order optimization and the exhaustive tail. Only guidance changes in memory.

**Result.** Five roots trained together yield the verified chain M → I → F and two isolated vertices C and D. All five pass 1,000 unseen sheets apiece. On the same 80 separator examples and the same 1,000 tests, D alone passes 925. Sharing a table can improve prediction even when it earns no teaching edge. A separate two-row calculation yields U → V through two calls on the same paper. These are feasible libraries with optimal orders conditional on the library. Only the tiny exhaustive runs certify global conclusions.

## 1. Construction

Given a frozen Problem, seek a single library for all original questions. Guidance observes printed ink, frame and required cells. Missing ink reads □, a required □ is an observation, and an unjudged cell supplies no output label. A guard on frame membership is distinct from an ink test. A fresh output cell can realize □ by doing nothing. Any conflict with actual paper, resources or predicates is decided by execution.

The common subproblem is a partial function from observations to one fresh write. A learned track, a decisive position and a direct local write differ in how they produce examples for that function. Reuse acts on the resulting relation, independently of which source produced it. The executable block fixes all tie orders. In pseudocode,

```text
D ← empty
while requests remain:
    for each pending root in input order:
        pool ← distinct canonical relations in D, in traversal order
        stream ← dense I10 rays, table-free aligned shortcut,
                 row plan, bounded translated call sequences,
                 aligned relational proposal, I10 sequential proposals
        take first candidate passing static validation with pending stubs
            and actual execution on every original sheet of this root
        on success extend D, restart pending scan
    if a complete pass makes no progress: end guidance without a proposal
evaluate complete D by evidence, optimize_order and fresh verify
continue unchanged residual search within remaining budget
```

An accepted partial program never calls a pending stub. No root receives a split by width, variant, operator or sample count. The aligned shortcut can exploit an immediate copy on a singleton answer. Its incomplete port filter has no veto over the new plan. A failed joint evidence check can still leave guidance without an incumbent. The outer solver retains its exact residual and interruption semantics.

### Local trees and relation matching

Take printed rows reachable at horizontal offset zero on **any** sheet. Sample all those ports on **every** column, then also try their unit horizontal neighbors in the window. For full rows try structural trees first, with both available horizontal frame probes. Mixed local fitting uses the central ports. A row must have a fresh accessible destination. Process rows in increasing vertical order, concatenate scoped programs, and reserve each scratch row written before planning the next. This covers full rows and one-cell endpoint verdicts. It does not infer arbitrary dependencies between answer rows.

For a fixed sample set index its distinct observations by bits. Each possible leaf has a success mask. Each guard has a truth mask. Test empty emission, copies and literals in that order. For remaining depth d, try each nonconstant blank, frame, equality or literal partition, recursively solving both children at d−1. Cache by subset and depth. Iterate depth from zero through h. This finds a minimum-depth structural fit on the given ports if one exists. Indeed a non-leaf solution either has a constant test that can be contracted on this subset or induces one of these partitions. Induction on d proves the claim. Minimal depth does not identify the intended extension on unseen cases.

When permitted, mixed fitting then tries a simple leaf, an existing relation, or a split with a simple positive arm and recursively fitted complement. Prefer larger simple slices. For comparison compute a direct functional projection minimizing input count, then row count, then port indices. If one exists, require a nonblank-test split to permit fewer input ports on its complement. Blank slices can pay for themselves by extending to unseen glyphs even without lowering dimension. Use the direct proposal if splitting fails. This greedy rule does not exhaust mixed trees.

For each stored canonical table T of arity k, try every destination j and ordered injection of k−1 other columns into available ports. Require the entire fiber at each observed key to be the singleton containing the requested result. Bind the fresh destination at j. A new table uses the first canonical transport of the chosen projection. There is no global invertibility assumption, table union, or inference of unobserved facts. Each stored row must execute somewhere in the joint training runs. Permuting a binding can reuse facts even where procedure tokens differ.

### Full rows with hidden state

Try east and west. A westward sweep starts at the end of an empty eastward walk. Use fresh vertical tracks outside the public frame with a reachable predecessor for state. For each direction try literal observations first. When blanks occur, also try each ink glyph as a common latent replacement for all blank outputs. For each hypothesis try q from 2 through the state budget, capped by the alphabet including blank.

```text
for each word, z₀ = □:
    E(xᵢ,zᵢ) = latent output at i
    A(xᵢ,zᵢ) = zᵢ₊₁ unless i is last
take first consistent labeling from solve_labels, if any
for H in input projections, completed state slices, then the unfactored case:
    if factored, require (H(x),z) ↦ latent output functional
    fit H and emission, or fit direct emission on (x,z)
    if replacing blanks, write raw emission to scratch and learn
        raw + horizontal ink + forward frame membership ↦ public output
    fit successor on x, optional H(x), z
    emit successor only if the next focus lies in frame
```

A slice starts with observed emissions at a fixed incoming state. For missing keys use a unique inverse image of a witnessed (state, emission) among known base values when available. Require coverage and recheck functionality. The direct option retains every input even if all state slices collapse. On training data the initial blank, deterministic emission and guarded update reproduce the chosen labels by induction. The output filter has its own training obligation. Horizontal context here governs the final write. Transition keys remain central. The common-fill hypothesis handles one suppressed glyph, not an arbitrary lossy channel.

### Endpoint verdicts

Enumerate either sign of pair equality, blank and literal guards as a neutral predicate, in both directions. For a fixed predicate let j be the first non-neutral position in scan order. All words with such a j constrain the same classifier by f(xⱼ) = final label, even if every later column differs. Reject conflicting keys, blank decisive labels and hypotheses without a unique witnessed all-neutral output. Fit only those decisive observations. Propagate □ through the neutral prefix, classify once, then copy the latched nonblank result. Induction gives the first event or the learned default. Reversing the direction selects the last event. If the requested endpoint is opposite the scan exit, a fresh return track carries the result back. The reported verdict tests exercise forward selection. This is a search over guarded event folds, with no learned order extrapolation from unseen pairs.

### Multi-stage calls and teaching

Enumerate sequences of solved definitions translated to origins in the window by scoped unit steps. Test in increasing call count up to the call budget, further capped by an explicit guidance sweep cap if given. Each call sees all ink left by earlier stages. There is no independent row buffer, prescribed intermediate target or assumed callee footprint. Actual execution checks collisions and restores focus. This admits different callees, repeated calls, nested scopes and multi-row results. It discovers finite chains. Learning an unbounded multi-row loop from a few chain lengths would additionally require inferring a legal displacement and a stopping guard. The dense I10 stencil loop remains available. No new variable-count multi-row loop result is claimed.

Only demonstrated work can lower a peak. For a fixed execution library the I10 search enumerates optional lessons and possible incoming covers from evidence. A non-supplier cannot pass strict withdrawal. Granting every selected supplier gives a lower bound by monotonicity, and settled down-sets have final peaks. Thus pruning preserves an optimum. Frozen verification independently recomputes the objective and tests removal of the immediate supplier while retaining its ancestors. Call order, proposal order and teaching order can all differ.

## 2. Measurements

CPython 3.11.0rc1, PYTHONHASHSEED=0. Seconds are one wall-clock observation per solve through fresh verification, rounded to milliseconds. Generation, subsequent instrumented checks, withdrawals and unseen runs are outside that timing. Each stress solve evaluated one complete library with 120 seconds allowed and zero residual seconds. Search budgets h = 3, q ≤ 3 and at most two translated calls are experimental hypothesis bounds. They never depend on training size or request identity. Radius 3, L ≤ 3000, other physical limits at paper defaults, c = 5, γ = 100, ρ = 1/8, H = 500 and all other prices one. L, T, P, B denote description, summed ticks, peak footprint and total selected breadth. Every stress vertex is a root. Each singleton has empty covers.

| Suite and roots | Alphabet | Train | L | T | P | B | J | Seconds | Exact unseen sheets |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1a A | 12 | 120 | 11 | 5092 | 21 | 34 | 7809 | 0.116 | 1000/1000 |
| 1b B | 12 | 400 | 26 | 20036 | 21 | 70 | 46483/2 | 0.662 | 1000/1000 |
| 2a F | 10 | 400 | 639 | 327133 | 60 | 489 | 687269/2 | 7.769 | 1000/1000 |
| 2b I | 10 | 400 | 638 | 319785 | 54 | 453 | 334206 | 6.434 | 1000/1000 |
| 2c M | 10 | 400 | 60 | 42495 | 48 | 88 | 98459/2 | 1.931 | 1000/1000 |
| 2d N | 10 | 400 | 97 | 74978 | 56 | 108 | 172755/2 | 6.939 | 1000/1000 |
| 3a C | 12 | 400 | 363 | 40767 | 42 | 135 | 87241/2 | 0.534 | 1000/1000 |
| 3b D | 12 | 400 | 363 | 42180 | 48 | 133 | 45425 | 0.749 | 1000/1000 |
| 4 F,I,M,C,D | 12 | 1680 | 1393 | 736046 | 60 | 1198 | 1555033/2 | 18.456 | 5000/5000 |
| 5 U,V | 10 | 520 | 319 | 296866 | 42 | 210 | 1209485/4 | 2.238 | 2000/2000 |

Test input pairs are distinct within each request and excluded from its training set. Runs reuse seeds across conditions. These counts cannot be added as independent replications. Initial exploratory runs used a different test seed offset of 1000. In particular B at 120 training sheets missed 20/1000 on a guard precedence ambiguity, an unconstrained hidden-output experiment on I missed 38/1000, and taking an independent relational fit ahead of calls on V missed 49/1000. The reported experiment uses the specified training sizes and offset 2000. These are developmental results on synthetic distributions.

**1. Structural programs.** Widths 2–6. A copies the top glyph exactly when the lower cell is ink and unequal. B copies the current top if the next lower cell is blank. Otherwise it inserts 11 for a next top of 0, leaves blank for repeated top glyphs in the remaining cases, and shifts the next top left elsewhere. The fitted trees have depths two and three, respectively, and no facts. B reads both (1,0) and (1,1). At a repeated zero the learned equality arm itself tests zero.

**2. State.** F has one high reserve column and right-aligned operand fields. Training excludes (□,3) and (□,7). Both are absent, and 100 unseen sheets contain at least one. The learned base copies the other port on either blank slice, otherwise querying 100 rows. Incoming blank copies the base. Incoming ink maps blank to 1 and uses a ten-row permutation on ink. For a nonterminal update, base 9 copies state, either blank input otherwise leaves state blank, and 90 rows handle the rest. Thus the missing pairs have a complete path even on carry-in. This relies on fitting both branches. Commutativity was never assumed.

I uses nonnegative differences with the upper operand spanning the width. Its 100-row base, ten-row reverse permutation and 90-row update feed a structural output filter. If the upper left neighbor is blank and the raw glyph is 0, leave the answer blank, otherwise copy. On this domain that neighbor test is equivalent to no preceding ink. Only the high cell can be suppressed. For example 1000 minus 999 renders □001. No claim covers arbitrary interior gaps or trimming a whole zero prefix.

M has a single marker 6 on the lower row. It emits 0 to the right, increments at the marker, propagates rollover across 9 and copies after rollover ends. The compiled direct emission compares the marker port with the incoming state. They are equal only when both are blank on reachable inputs. In the other cases it copies in the keep state and uses a ten-row permutation otherwise. The update is entirely structural. The three modes can give three different emissions on the same unmarked input, so factoring through the constant pre-marker output would lose information. N requires this process in both directions on separate answer rows. It learns a westward computation then an eastward one, with separate state rows −3 and −2 and one shared ten-row table.

**3. Decisive observations.** C uses widths 1–5. D inserts a matching internal separator 11 after the first cell, giving widths 3–6. The data alphabet has eleven ordered symbols. Each standalone sample deliberately covers all 110 ordered unequal ink pairs at decisive positions in words with at least two disagreements. Other words supply natural contrasts, right alignment and neutral examples. Only 31 and 4 distinct unequal ink pairs respectively occur as the sole disagreement. No singleton mismatch is forced. The learned neutral test is equality. Both blank-versus-ink cases are constant branches. Only unequal ink needs the 110-row table. Sparse word coverage here includes deliberate local coverage.

**4. Joint transfer.** F, I, M and C retain their training sheets. D gets 80 ordinary random sheets with 15 decisive unequal ink pairs, only three represented by single disagreements. The learned library contains exactly five distinct tables of sizes 100, 10, 90, 90 and 110. In canonical column order the 100-row destination changes from 2 in F to 0 in I. The permutation destination is 1 in F and M and 0 in I. C and D use the same classifier in the same direction. The matched D-only control uses those exact 80 sheets and the identical test set. Its 925/1000 versus 1000/1000 measures the benefit of access to the pool for this proposal order.

The exact cover set is {(M,I),(I,F)}. Prepared peaks in M,I,F,C,D order are 563/8, 537/4, 1187/8, 225/8 and 32. Withdrawing M at I gives 551/4. Withdrawing I at F while retaining M gives 615/4. Both strictly increase the peak. In particular shared retrieval alone does not imply strict improvement of the worst exercise.

**5. Two stages.** U learns (x,y) ↦ ((x+y) mod 10,x) columnwise into rows 2 and 3 with a 100-row inference sweep followed by a copy sweep. V receives only the original two rows and the twice-transformed answer in rows 4 and 5. Training sizes are 400 and 120. V is Call(U) followed by two nested south At scopes containing Call(U). The second invocation starts with exactly the first invocation's resulting paper. The check below inspects both entry foci on every V training sheet. The sole cover U → V leaves peaks 185/4 and 209/16. Withdrawal gives 369/4 at V.

## 3. Regression boundary and computational limits

The isolation boundary excludes the repository regression script. These are reconstructions from the permitted I9 and I10 texts against the actual frozen modules. They establish agreement on the listed cases. They cannot certify every assertion in an unread script.

| I9 or I10 case | J | Covers | Check |
|---|---:|---|---|
| A | 455 | ∅ | 7920/7920 |
| B | 76 | ∅ | whole domain trained |
| C | 17532 | @0 → C | 384/384 |
| D | 17 | ∅ | 18/18 |
| E | 32283 | @0 → C | fixed verifier witness, 0.705 s |
| F | 55 | ∅ | 508/508 |
| G | 1579/2 | ∅ | 4/4 and 6/6 |
| 4v | 702 | 1 → 2 → 3 → 4 | brute order agreement |
| 8v | 3139 | 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8 | 0.164 s |
| t0,t1,t2 | 17,23,infeasible | ∅ for feasible cases | 767 evaluations each |
| t3 | 32 | U → V | 28405 evaluations |

8v prepared peaks are 25/4, 221/32, 121/16, 263/32, 73/8, 161/16, 353/32 and 385/32. The corresponding parent withdrawals starting at vertex 2 give 23/2, 389/32, 205/16, 439/32, 119/8, 257/16 and 553/32. The four tiny searches exhausted and agreed with the separate writer and order enumeration. The fixed controls include all 36 symmetric B binding combinations, ambiguity rejection, bypass and stationarity checks, negative transfer cases, and the relational G and withholding interventions.

For n distinct samples and m tests, the structural cache has at most (h+1)2ⁿ subset-depth entries, each trying at most m partitions plus leaf checks. A k-column table over u candidate ports has at most k times the number of ordered selections of k−1 distinct ports. State labeling can branch exponentially in unconstrained positions. With a solved pool of size r, w origins and chain budget l, at most Σᵢ₌₁…ₗ (rw)ⁱ nonempty sequences are tried per pass. The implementation reruns prefixes and frozen evidence performs repeated diagnostic executions. Search is cooperative and individual Python operations can overrun a deadline. There is no scaling guarantee for large stencils, deep call trees or dense supplier graphs. First labelings, first row fits and first root fits can all foreclose feasible completions. The experiments establish no general sample complexity, unique identification or approximation ratio.

## 4. Executable specification

Run the single Python block from the repository root with `PYTHONHASHSEED=0 python -B` on standard input. It loads exactly the three frozen source files into isolated in-memory modules. The first embedded fragment supplies guidance. The following generators and checks are external to the solver. The final fragment adapts the I10 witness and oracle code. Abbreviated source output numbers tables by first encounter within a solve.

```python
import types,sys
for name in ('paper','verify','synthesize'):
 m=types.ModuleType('lab.'+name)
 sys.modules[m.__name__]=m
 m.__package__='lab'
 exec(open('src/mastery_dag/i9/'+name+'.py').read(),m.__dict__)
 globals()[name[0]]=m
exec(r'''
def facts(body):
    for a in body:
        if a[0]=='R': yield a[1]
        if a[0] in 'IWA':
            for child in a[2:] if a[0]=='I' else a[3:] if a[0]=='W' else a[2:]:
                yield from facts(child)

def tree(P,X,U,t,pool,poll,h,struct=False,F=()):
    M=functional(X)
    if not M: return
    X=list(M.items())
    N=(1<<len(X))-1
    def mask(f):
        return sum(1<<i for i,(x,y) in enumerate(X) if f(x,y))
    leaves=[(mask(lambda x,y:y is None),())]
    leaves.extend((mask(lambda x,y:x[i]==y),(('C',u,t),)) for i,u in enumerate(U))
    leaves.extend((mask(lambda x,y:y==g),(('P',g,t),)) for g in P.glyphs)
    guards=[]
    for i,u in enumerate(U):
        guards.append((('B',1,u),mask(lambda x,y:x[i] is None)))
    for i,u in enumerate(F,len(U)):
        guards.append((('F',1,u),mask(lambda x,y:x[i])))
    for i,j in combinations(range(len(U)),2):
        guards.append((('E',1,U[i],U[j]),mask(lambda x,y:x[i]==x[j])))
    for i,u in enumerate(U):
        for g in P.glyphs:
            guards.append((('L',1,u,g),mask(lambda x,y:x[i]==g)))
    guards=[(g,m) for g,m in guards if m and m!=N]
    @cache
    def leaf(A):
        return next((b for m,b in leaves if A&m==A),None)
    @cache
    def plain(A,d):
        poll()
        b=leaf(A)
        if b is not None or not d: return b
        for g,m in guards:
            Y=A&m
            if not Y or Y==A: continue
            l=plain(Y,d-1)
            if l is not None:
                r=plain(A^Y,d-1)
                if r is not None: return (('I',g,l,r),)
    for d in range(h+1):
        b=plain(N,d)
        if b is not None: return b
    if struct: return
    def mixed(A,d):
        poll()
        b=leaf(A)
        if b is not None: return b
        samples=[r for i,r in enumerate(X) if A>>i&1]
        for T in pool:
            for j in range(len(T[0])):
                idx=defaultdict(list)
                for r in T: idx[r[:j]+r[j+1:]].append(r[j])
                for I in permutations(range(len(U)),len(T[0])-1):
                    poll()
                    if all(idx[tuple(x[i] for i in I)]==[y] for x,y in samples):
                        w=tuple(U[i] for i in I)
                        return (('R',T,w[:j]+(t,)+w[j:],j),)
        choices=[]
        for k in range(1,min(len(U)+1,P.max_arity)):
            for I in combinations(range(len(U)),k):
                D=functional((tuple(x[i] for i in I),y) for x,y in samples)
                if D and len(D)<=P.max_rows: choices.append((len(D),I,D))
            if choices: break
        if d:
            splits=[]
            for g,m in guards:
                Y=A&m
                if Y and Y!=A and leaf(Y) is not None:
                    splits.append((-Y.bit_count(),g,Y))
            for _,g,Y in sorted(splits,key=lambda z:z[0]):
                if choices and g[0]!='B':
                    arity=len(min(choices)[1])
                    if not any(functional((tuple(x[i] for i in I),y)
                                for j,(x,y) in enumerate(X) if (A^Y)>>j&1)
                               for I in combinations(range(len(U)),arity-1)): continue
                b=mixed(A^Y,d-1)
                if b is not None: return (('I',g,leaf(Y),b),)
        if choices:
            _,I,D=min(choices)
            return (canonical_bindings([x+(y,) for x,y in D.items()],
                    tuple(U[i] for i in I)+(t,),len(I),P.glyphs)[0],)
    return mixed(N,h)
def track(P,items,U,t,d,b,a,pool,poll,h,qmax,free):
    prev=sub(a,d)
    rank={g:i for i,g in enumerate((None,)+P.glyphs)}
    words=[[(tuple(Q.ink.get((i,y)) for _,y in U),Q.answer[i,t[1]],Q,i)
            for i in (range(Q.width) if d==EAST else reversed(range(Q.width)))] for Q in items]
    def fitx(X,W,T): return tree(P,X,W,T,pool,poll,h)
    for fill in rank:
        masked=fill is not None
        if masked and (not free or not any(y is None for w in words for x,y,Q,i in w)): continue
        for q in range(2,min(len(rank),qmax)+1):
            domains,gates,tr=[],[],[]
            for w in words:
                z=node(domains,[None])
                for j,(x,y,Q,i) in enumerate(w):
                    if masked and y is None: y=fill
                    gates.append(((0,x),(z,),node(domains,[y])))
                    n=None
                    if j+1<len(w):
                        n=node(domains,(None,)+P.glyphs[:q-1])
                        gates.append(((1,x),(z,),n))
                    tr.append((x,Q.answer[i,t[1]],z,n,Q,i))
                    z=n
            L=next(solve_labels(domains,gates,poll,key=rank.get),None)
            if L is None: continue
            R=[(x,y,L[z],None if n is None else L[n],n is not None,Q,i)
               for x,y,z,n,Q,i in tr]
            known=[(x,fill if y is None else y,z) for x,y,z,*_ in R]
            bases=[{x:x[k] for x,*_ in R} for k in range(len(U))]
            for c in list(rank)[:q]:
                H={x:y for x,y,z in known if z==c}
                inv=defaultdict(set)
                for x,y,z in known:
                    if x in H: inv[z,y].add(H[x])
                for x,y,z in known:
                    if x not in H and len(inv[z,y])==1: H[x]=next(iter(inv[z,y]))
                if all(x in H for x,*_ in R): bases.append(H)
            for H in bases+[None]:
                W=U+(prev,)
                def key(x,z): return x+(z,)
                start=()
                if H is not None:
                    if functional(((H[x],z),y) for x,y,z in known) is None: continue
                    start=fitx(H.items(),U,b)
                    if start is None: continue
                    W=(b,prev)
                    def key(x,z): return (H[x],z)
                raw=free[0] if masked else t
                emit=fitx([(key(x,z),y) for x,y,z in known],W,raw)
                if emit is None: continue
                if masked:
                    ext=tuple((i,y) for i,y in P.window if i and (0,y) in U)
                    X=[]
                    for x,y,z,_,_,Q,i in R:
                        g=fill if y is None else y
                        X.append(((g,)+tuple(Q.ink.get((i+j,k)) for j,k in ext)
                                  +(Q.inside((i+d[0],0)),),y))
                    post=tree(P,X,(raw,)+ext,t,pool,poll,h,True,(d,))
                    if post is None: continue
                    emit+=post
                V=U+((b,) if H is not None else ())+(prev,)
                adv=fitx([(x+((H[x],) if H is not None else ())+(z,),n)
                          for x,y,z,n,more,Q,i in R if more],V,a)
                if adv is not None:
                    code=scan(d,start+emit+(('I',('F',1,d),adv,()),))
                    yield code if d==EAST else scan(EAST,(),code)
def rows11(P,items,pool,poll,h,qmax):
    if any(Q.answer is None for Q in items): return
    rows=sorted({y for Q in items for _,y in Q.answer})
    U=tuple(u for u in P.window if not u[0] and any(u[1]==y for Q in items for _,y in Q.ink))
    V=U+tuple(u for u in P.window if abs(u[0])==1 and (0,u[1]) in U)
    free=[u for u in P.window if not u[0] and all(not Q.inside(u) for Q in items)]
    code=()
    for y in rows:
        t=(0,y)
        if t not in P.window or t in U or EAST not in P.window: return
        full=all(all((i,y) in Q.answer for i in range(Q.width)) for Q in items)
        def candidates():
            if full:
                for ports in dict.fromkeys((U,V)):
                    F=tuple(d for d in (WEST,EAST) if d in P.window)
                    X=[(tuple(Q.ink.get((i+j,k)) for j,k in ports)
                        +tuple(Q.inside((i+j,0)) for j,_ in F),Q.answer[i,y])
                        for Q in items for i in range(Q.width)]
                    l=tree(P,X,ports,t,pool,poll,h,True,F)
                    if l is not None: yield scan(EAST,l) if l else ()
                X=[(x[:len(U)],z) for x,z in X]
                l=tree(P,X,U,t,pool,poll,h)
                if l is not None: yield scan(EAST,l)
            for d in (EAST,WEST):
                if d not in P.window: continue
                avail=[u for u in free if sub(u,d) in P.window]
                if not avail: continue
                a=avail[0]
                rest=[u for u in free if u!=a]
                if full and rest:
                    yield from track(P,items,U,t,d,rest[0],a,pool,poll,h,qmax,rest[1:])
                if full: continue
                ends=[e for e in (d,sub(ZERO,d)) if all(
                    (Q.width-1 if e==EAST else 0,y) in Q.answer and
                    sum(k==y for _,k in Q.answer)==1 for Q in items)]
                if not ends: continue
                e=ends[0]
                prev=sub(a,d)
                def tests():
                    for i,j in combinations(range(len(U)),2):
                        yield ('E',1,U[i],U[j]),lambda x:x[i]==x[j]
                    for i,u in enumerate(U):
                        yield ('B',1,u),lambda x:x[i] is None
                        for g in P.glyphs:
                            yield ('L',1,u,g),lambda x:x[i]==g
                def guards():
                    for guard,f in tests():
                        yield guard,f
                        yield (guard[0],0,*guard[2:]),lambda x:not f(x)
                for skip,neutral_at in guards():
                    poll()
                    X=[]; neutral=set()
                    for Q in items:
                        w=range(Q.width) if d==EAST else reversed(range(Q.width))
                        z=Q.answer[Q.width-1 if e==EAST else 0,y]
                        for k in w:
                            x=tuple(Q.ink.get((k,r)) for _,r in U)
                            if not neutral_at(x):
                                X.append((x,z))
                                break
                        else: neutral.add(z)
                    if len(neutral)!=1 or any(z is None for x,z in X): continue
                    l=tree(P,X,U,a,pool,poll,h)
                    if l is None: continue
                    step=(('I',('B',1,prev),(('I',skip,(),l),),(('C',prev,a),)),)
                    z=next(iter(neutral))
                    end=(('I',('B',1,a),() if z is None else (('P',z,t),),(('C',a,t),)),)
                    if e!=d:
                        if e not in P.window: continue
                        if not rest or add(rest[0],e) not in P.window: continue
                        r=rest[0]
                        end=(('C',a,r),)+scan(e,(('I',('F',1,e),(('C',r,add(r,e)),),()),),
                              (('I',('B',1,r),() if z is None else (('P',z,t),),(('C',r,t),)),))
                    w=scan(d,step,end)
                    yield w if d==EAST else scan(EAST,(),w)
        b=next(candidates(),None)
        if b is None: return
        code+=b
        free=[u for u in free if u not in used(b)]
    yield code

def used(b):
    out=set()
    for a in b:
        if a[0] in 'PC': out.add(a[2])
        if a[0]=='R': out.add(a[2][a[3]])
        if a[0] in 'IW': out.update(used(a[-2]),used(a[-1]))
    return out

def guided(problem,poll=idle,*,max_sweeps=None):
    P=problem
    call_limit=calls11 if max_sweeps is None else min(calls11,max_sweeps)
    D={}; pending=dict(P.requests)
    while pending:
        for root,items in pending.items():
            pool=dict.fromkeys(T for b in D.values() for T in facts(b))
            def trial():
                yield from rays(P,items,D,poll,max_sweeps=max_sweeps)
                local=aligned(P,items,poll)
                if local is not None and not any(facts(local)): yield local,{}
                for b in rows11(P,items,pool,poll,depth11,states11): yield b,{}
                if D:
                    queue=[((),0)]
                    for prefix,k in queue:
                        poll()
                        if k>=call_limit: continue
                        for name in D:
                            for u in P.window:
                                part=at(u,(('K',name),),P.window)
                                if part is None: continue
                                b=prefix+part
                                yield b,{}
                                if k+1<call_limit: queue.append((b,k+1))
                if local is not None and any(facts(local)): yield local,{}
                for b in sequential(P,items,poll): yield b,{}
            for b,extra in trial():
                T=D|extra|{root:b}
                try:
                    validate_library(P,{r:() for r in pending}|T,poll=poll)
                    for Q in items: run(P,T,root,Q,poll)
                except Invalid: continue
                D=T
                break
            else: continue
            del pending[root]
            break
        else: return
    yield D

depth11,states11,calls11=3,3,2
''',s.__dict__)
from random import Random
def gen(k,n,R,seen,train):
    out=[]
    while len(out)<n:
        w=R.randint(2,6)
        def row(g=10): return R.choices(range(g),k=w)
        def pad(a,m): return [None]*(m-len(a))+a
        def short(g): return pad(row(g)[R.randrange(w):],w)
        def line(y,c): return {(i,y):x for i,x in enumerate(c)}
        if k in 'AB':
            a,b=short(12),short(12)
            if k=='A': z=[x if y is not None and y!=x else None for x,y in zip(a,b)]
            else:
                a=row(12)
                z=[x if y is None else 11 if t==0 else None if x==t else t
                   for x,y,t in zip(a,b[1:]+[None],a[1:]+[None])]
            ans=line(2,z)
        if k in 'FI':
            w=R.randint(3,7)
            a,b=row(),row()
            if R.randrange(2): b=short(10)
            elif k=='F' and R.randrange(2): a=short(10)
            if a[0]==0 or b[0]==0: continue
            if k=='F':
                a,b=[None]+a,[None]+b
                w+=1
                if train and any(x is None and y in (3,7) for x,y in zip(a,b)): continue
            elif a< [x or 0 for x in b]: continue
            z=[]; c=0
            for x,y in reversed(list(zip(a,b))):
                c,g=divmod((x or 0)+(y or 0)*(1 if k=='F' else -1)+c,10)
                z.insert(0,g)
            if z[0]==0: z[0]=None
            ans=line(2,z)
        if k in 'MN':
            a=row(); b=[None]*w; b[R.randrange(w)]=6
            z=[]; c=None
            for x,y in reversed(list(zip(a,b))):
                if y is not None: c=1
                if c is None: g=0
                else: c,g=divmod(x+c,10)
                z.insert(0,g)
            ans=line(2,z)
            if k=='N':
                c=None; z=[]
                for x,y in zip(a,b):
                    if y is not None: c=1
                    if c is None: g=0
                    else: c,g=divmod(x+c,10)
                    z.append(g)
                ans.update(line(3,z))
        if k in 'UV':
            a,b=row(),row()
            x,y=a,b
            for _ in range(1 if k=='U' else 2):
                x,y=[(u+t)%10 for u,t in zip(x,y)],x
            r=2 if k=='U' else 4
            ans=line(r,x)|line(r+1,y)
        if k in 'CD':
            w=R.randint(1 if k=='C' else 2,5)
            a,b=row(11),row(11)
            if train and len(out)<110:
                if w<2: continue
                i,j=divmod(len(out),10)
                m=R.randrange(w-1)
                b[:m]=a[:m]
                a[m],b[m]=i,j+(j>=i)
                if a[m+1:]==b[m+1:]: continue
            else:
                if R.randrange(4)==0: b=a.copy()
                else:
                    if R.randrange(2): b=short(11)
                    else: a=short(11)
            z=next((0 if x is None or y is not None and x<y else 2 for x,y in zip(a,b) if x!=y),1)
            if k=='D':
                a.insert(1,11); b.insert(1,11); w+=1
            ans={(w-1,2):z}
        key=(tuple(a),tuple(b))
        if key in seen: continue
        seen.add(key)
        ink={u:g for u,g in (line(0,a)|line(1,b)).items() if g is not None}
        out.append(p.Question(ink,w,1+max(y for _,y in ans),ans))
    return out

def suite(keys,g):
    X={}; test={}
    for k in keys:
        seen=set()
        thin=k=="D" and len(keys)>1
        n=80 if thin else 120 if k in 'AV' else 400
        X[k]=gen(k,n,Random(ord(k)),seen,not thin)
        test[k]=seen
    P=p.Problem(X,tuple(range(g)),p.square(3),p.Prices(c=5,gamma=100),max_length=3000)
    res=s.solve(P,seconds=120,residual_seconds=0)
    print(keys,res.elapsed,res.evaluated)
    assert res.incumbent
    J,D,V,E,check=res.incumbent
    print(check,sorted(E))
    def actions(body):
        for a in body:
            yield a
            if a[0] in 'IW':
                yield from actions(a[-2])
                yield from actions(a[-1])
            if a[0]=='A': yield from actions(a[2])
    bindings={k:{(a[1],a[3]) for a in actions(D[k]) if a[0]=='R'} for k in keys}
    if keys in ('A','B'): assert not bindings[keys]
    if keys=='FIMCD':
        assert any(T==R and j!=i and len(T)==100 for T,j in bindings['F'] for R,i in bindings['I'])
        assert any(T==R and j!=i and len(T)==10 and (T,j) in bindings['M']
                   for T,j in bindings['F'] for R,i in bindings['I'])
        assert bindings['C']==bindings['D'] and bindings['D']
        assert E=={('M','I'),('I','F')}
    if keys=='UV':
        assert E=={('U','V')}
        ids=p.validate_library(P,D)[0]
        for Q in X['V']:
            calls=v.run(P,D,'V',Q,ids=ids).calls
            assert [(c[0],c[1][1]) for c in calls]==[('U',(0,0)),('U',(0,2))]
            assert calls[0][4]==calls[1][1][0]
    for k in keys:
        test[k]=gen(k,1000,Random(2000+ord(k)),test[k],False)
    for k,L in X.items():
        pairs=[[(Q.ink.get((i,0)),Q.ink.get((i,1))) for i in range(Q.width)] for Q in L]
        if k=="F":
            print("missing",{(None,i) for i in range(10)}-set(sum(pairs,[])),sum(any(Q.ink.get((i,0)) is None and Q.ink.get((i,1)) in (3,7) for i in range(Q.width)) for Q in test[k]))
        if k in "CD":
            diffs=[[r for r in w if r[0]!=r[1]] for w in pairs]
            print(k,"decisive",len({w[0] for w in diffs if w and None not in w[0]}),"single",len({w[0] for w in diffs if len(w)==1 and None not in w[0]}),"widths",sorted({len(w) for w in pairs}))
    idx={}
    def short(a):
        if isinstance(a,tuple):
            if len(a)==4 and a[0]=='R':
                T=a[1]
                return ('R',idx.setdefault(T,len(idx)),len(T),*a[2:])
            return tuple(map(short,a))
        return a
    for k in keys:
        b=D[k]
        print(k,short(b))
        fail=[]
        for Q in test[k]:
            try: v.run(P,D,k,Q)
            except p.Invalid: fail.append(Q)
        print(k,'fail',len(fail),fail[:1])
        assert not fail
    if E:
        W=v.evidence(P,D)[2]; A=v.closure(V,E)
        for u,r in sorted(E): print(u,r,v.load(W[r],A[r]-{u},P.prices.rho))
    if keys=="FIMCD":
        solo=p.Problem({'D':X['D']},P.glyphs,P.window,P.prices,max_length=P.max_length)
        model=s.solve(solo,seconds=120,residual_seconds=0).incumbent
        assert model
        hits=0
        for Q in test['D']:
            try: v.run(solo,model.definitions,'D',Q)
            except p.Invalid: continue
            hits+=1
        print('D alone',hits,short(model.definitions['D']))

for keys in ('A','B','F','I','M','N','C','D','FIMCD','UV'):
    suite(keys,10 if keys in ('F','I','M','N','UV') else 12)
exec(r'''
from itertools import permutations,product
from time import perf_counter as clock
from fractions import Fraction as Q
from dataclasses import replace
Z,E,W,S,B=p.ZERO,p.EAST,p.WEST,p.SOUTH,p.BLANK
paper=p
verify,run,evidence,load=v.verify,v.run,v.evidence,v.load
subsets,scan,idle,Invalid=s.subsets,s.scan,p.idle,p.Invalid
def at(z,body): return s.at(z,body,p.square(2))
def bindings(rows,ports,j): return paper.canonical_bindings(rows,ports,j,tuple(range(20)))
def Problem(X,g=20,c=500,H=500,gamma=1,L=1000,T=2000,P=1000,K=1000,k=4,r=256,n=2):
    return paper.Problem(X,tuple(range(g)),paper.square(n),paper.Prices(c=c,H=H,gamma=gamma),L,T,P,K,k,r)
def sheet(rows,a):
    b={(x,y):g for y,r in enumerate(rows) for x,g in enumerate(r) if g!=B}
    cells=b.keys()|a.keys()
    return paper.Question(b,1+max(x for x,y in cells),1+max(y for x,y in cells),a)
def line(x,y,r): return {(x+i,y):a for i,a in enumerate(r)}
def reduce_word(a,k,g,y):
    r=a
    for _ in range(k): r=[(x+t)%g for x,t in zip(r,r[1:])]
    return sheet([a],line(k,y,r))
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
    for extra in subsets(sorted(work.keys()-p.requests.keys())):
        V=set(p.requests)|set(extra)
        for pairs in subsets(list(permutations(sorted(V),2))):
            R=set(pairs)
            paths={(u,w) for u,v in R for z,w in R if v==z}
            if not paths<=R or any(not any((u,v) in R for v in p.requests) for u in extra): continue
            M={v:{u for u,w in R if w==v} for v in V}
            h={v:load(work[v],M[v],p.prices.rho) for v in V}
            A=R-paths
            if max(h.values())>p.prices.H or any(load(work[v],M[v]-{u},p.prices.rho)<=h[v] for u,v in A): continue
            cost=sum(base)+len(A)+sum(1+breadth[v]+p.prices.gamma*max(0,h[v]-p.prices.c) for v in V)
            best=min(cost,best)
    return best
def writer(p):
    best=float('inf')
    for v in p.requests:
        for a in ([('C',x,y) for x,y in permutations(p.window,2)]+
                  [('P',x,y) for x,y in product(p.glyphs,p.window)]+
                  [('R',((x,),),(y,),0) for x,y in product((B,)+p.glyphs,p.window)]):
            D={u:(a,) if u==v else (('K',v),) for u in p.requests}
            try: best=min(best,brute(p,D))
            except Invalid: pass
    return best

XOR=((0,0,0),(0,1,1),(1,0,1),(1,1,0))

def xor_sweep():
    return (('W',E,('B',1,(2,0)),(('R',XOR,(Z,E,(1,1)),2),),()),)

def measurements():
    c=cases()
    def row(name,p,held):
        result=s.solve(p,residual_seconds=60 if name.startswith("t") else 0)
        print(name,result.exhausted,result.evaluated,round(result.elapsed,5),end=" ")
        if name.startswith("t"): assert result.exhausted
        if result.incumbent is None:
            assert result.exhausted and name=="t2"
            print("infeasible")
            return float("inf")
        J,D,V,A,(score,base,breadth,peaks)=result.incumbent
        results=[test(p,D,u,held[u]) for u in p.requests if u in held]
        print(J,base,breadth,sorted(A),peaks,results)
        assert all(a==b for a,b in results)
        if len(V)<=4: assert brute(p,D)==J
        if name=="8v":
            assert J==3139 and A=={(str(i),str(i+1)) for i in range(1,8)}
            work=evidence(p,D)[2]
            print("withdrawals",[str(load(work[str(i)],{str(j) for j in range(1,i-1)},p.prices.rho)) for i in range(2,9)])
        return J
    for name,roots,kw in [
        ('A','A',dict(c=4,H=4)),('B','BU BV',dict(c=4,H=5,gamma=256)),
        ('C','C',dict(c=24,gamma=256)),('D','D',{}),('F','F',{}),
        ('G','GU GV',dict(c=11,gamma=100))]:
        X={u:c[u][0] for u in roots.split()}
        assert row(name,Problem(X,**kw),{u:c[u][1] for u in X})==dict(A=455,B=76,C=17532,D=17,F=55,G=Q(1579,2))[name]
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
        assert verify(p,{'BU':(u,),'BV':(v,)},set(p.requests),A,idle)[0]==213
    assert rejects(lambda:verify(p,{'BU':(('R',XOR[::-1],(Z,E,S),2),),'BV':(v,)},set(p.requests),A,idle))
    rows=XOR+((0,2,0),)
    d={'BU':(bindings(rows,(Z,E,S),2)[0],),'BV':(bindings(rows,(Z,E,S),1)[0],)}
    xs=c['BU'][0]+[sheet([[0,2]],{S:0})]
    verify(Problem({'BU':xs}),d,{'BU'},set(),idle)
    assert rejects(lambda:run(p,d,'BV',c['BV'][0][0]))
    assert rejects(lambda:verify(Problem({'BU':xs,'BV':c['BV'][0]}),d,set(d),set(),idle))
    blank=Problem({'r':[sheet([[0]],{S:B})]})
    assert list(s.guided(blank,idle))==[{'r':()}]
    I=sheet([[0,1]],{})
    p=Problem({'r':[I]})
    D={'r':scan(E,())}
    second=run(p,D,'r',I,ids={})[5][1][0]
    p=replace(p,max_ticks=4)  # Entry, initial iteration and frame guard only.
    assert run(p,D,'r',I,off=second)[2]==p.max_ticks
    empty=Problem({'r':[sheet([[0]],{})]},L=0)
    zero=s.solve(empty,seconds=0)
    assert s.solve(empty).exhausted and zero.incumbent is None and not zero.exhausted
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
''',dict(p=p,v=v,s=s))
```
