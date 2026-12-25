"""I7 Rev 4 and I8 Rev 2 verification on finite, domain-agnostic requests."""

from dataclasses import fields, replace
from fractions import Fraction as F
from itertools import combinations, permutations, product
from statistics import median
from time import perf_counter

from mastery_dag.i7 import (
    EAST, NORTH, SOUTH, WEST, BlankTest, Call, EqualTest, Exit, FrameTest, Guard,
    InvalidOrder, InvalidProgram, LiteralTest, Prices, RunFailure, SearchSpace, Step,
    Sweep, TaskCase, VisitLimit, Write,
    analyze, bind, canonical_table, description, peak_load, run, solve, verify,
)
from mastery_dag.i7.dag import Evidence, teaching_order
from mastery_dag.i7.machine import Budget, Interrupted, _budget
from mastery_dag.i7.synthesize import parts, propose

dirs = EAST, SOUTH, WEST, NORTH
price_fields = {field.name for field in fields(Prices)}


def configure(space, **settings):
    prices = replace(space.prices, **{k: v for k, v in settings.items() if k in price_fields})
    return replace(space, prices=prices, **{k: v for k, v in settings.items() if k not in price_fields})


def outcome(tasks, space, **budget):
    result = solve(tasks, space, **budget)
    return result.incumbent, result.exhausted, result.bound


def execute(root, sheet, answer, code, space, **kwargs):
    return run(root, TaskCase(sheet, answer), code, space, **kwargs)


def unseen(root, cases, code, space):
    count = 0
    for sheet, answer in cases:
        execute(root, sheet, answer, code, space)
        count += 1
    print(root, count, "unseen cases passed")
    return count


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
middle=configure(small,H=30,c=17,gamma=128,s=100,L=56,area=18,ink=12,ticks=103)
tight=configure(small,H=6,c=6,gamma=128)
large=configure(small,G=ten)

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
    start=perf_counter()
    result=solve(T,C,rounds=64)
    exhausted,lower=result.exhausted,result.bound
    result=result.incumbent
    assert result and not exhausted
    J,code,M,exact,sizes,physical=(result.J,result.code,result.ancestors,
                                   result.exact,result.components,result.physical)
    assert lower<=J==verify(T,code,C,M)
    print(tuple(T),J,physical,lower,exact,sizes, f'{perf_counter()-start:.3f}s', flush=True)
    return J,code,M

J,code,M=check(A,configure(small,s=100))
a,b=writes(code)
assert J==938 and a[3]==b[3] and len(a[3])==6 and a[2]!=b[2] and any(M.values())
for cap in (56,54):
    J,code,M=check(BC,configure(middle,L=cap))
    assert J==5546 and M['U']==M['V']=={'@'} and code['@'][0][0]=='s'
    w=code['@'][0][3][0]
    assert w[1][w[2]]==(2,0)
    evidence=analyze(BC,code,middle)
    def width_four_peak(name):
        return peak_load(evidence.loads[name], M[name], middle.prices.rho)
    assert (width_four_peak('@'),width_four_peak('U'),width_four_peak('V')) == (
        F(123,8),F(875,64),F(1099,64))
    assert evidence.breadth=={'@':36,'U':36,'V':42}
    for name, answer in (('U','010'),('V','111')):
        case=TaskCase(('101','...'),{(1,j):glyph for j,glyph in enumerate(answer)})
        executed=run(name,case,code,middle)
        assert executed.area==15 and executed.ticks==77 and executed.peak_ink==9
        assert ''.join(executed.board[2,j] for j in range(3))=='110'
J,code,M=check({'D':D},tight)
assert J==89 and M['D']=={'@'} and code['D'][0][0]=='g'
assert len(analyze({'D':D},code,tight).loads['@'])==2
assert check({'D':D},configure(tight,max_writes=1))[0]==160
for T,source in [(big,lambda n:folded(ten,n)),({'Z':list(projected(3))},projected)]:
    J,code,M=check(T,large)
    w=writes(code)[0]
    assert len(w[3])==110 and w[1][w[2]]==(2,0)
    count=0
    for sheet,Y in source(4):
        if len(sheet[0])==4:
            execute('Z',sheet,Y,code,large)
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

# Break A's destination symmetry and change spatial order too.
inverse={'a':[],'b':[]}
for x,y in product('012',repeat=2):
    z=str((int(x)+int(y))%3)
    inverse['a'].append(((x,y,'.'),{(2,0):z}))
    inverse['b'].append(((z,'.',x),{(1,0):y}))
J,code,M=check(inverse,configure(small,G='012',s=100,c=3))
a,b=writes(code)
assert J==560 and a[3]==b[3] and a[2]!=b[2] and a[1]!=b[1] and any(M.values())

J,code,M=check(blank)
assert J==6 and code=={'blank':()}
J,code,M=check(B)
assert J<=1527 and code['B'][0]==('s',dirs[0],True,()) and len(writes(code))==1
for T,stop in ((A2,False),(comparison,True)):
    J,code,M=check(T)
    root,=T
    if stop:
        assert J<=4901 and any(p==(('x',),) for b in code.values() for p in parts(b))
    else:
        assert J<=50285
        assert len(code[root])==2 and all(op[0]=='s' for op in code[root])
        assert any(w[1][w[2]][0]>=3 for w in writes(code))
    count=0
    for b,Y in paired(5,stop):
        execute(root,b,Y,code,small)
        count+=1
    assert count==1024
    print(root,count,'width-five answers passed')

def blank_encoded(cases):
    for (x,y,z),Y in cases:
        yield (x.replace("0","."),y,z),Y

J,code,M=check({"blank-symbol":list(blank_encoded(A2["A2"]))})
assert J<=50373
assert unseen("blank-symbol",blank_encoded(paired(5,False)),code,small)==1024
check({'D':list(aligned())})
J,code,M=check(dual(),configure(small,G='012',s=100,c=3))
a,b=writes(code)
assert a[3]==b[3] and a[2]!=b[2] and a[1]!=b[1] and any(M.values())
assert all(code[v][0][0]=='s' for v in ('u','v'))

for b,Y in [(['0'],{}),((),{}),(('',),{}),(('0','..'),{}),(('3',),{}),(('.',),{(0,0):'3'}),
            (('.',),{(-1,0):'.'}),(('.',),{(0,1):'.'})]:
    try: solve({'r':[(b,Y)]},small)
    except ValueError: pass
    else: raise AssertionError((b,Y))
for bad_T,bad_C in [({'r':iter([(('.',),{(0,0):'1'})])},small),
                    ({'r':[(('.',),{(0,0):'1'})]},configure(small,write_arities=iter((1,)))),
                    ({'r':[(('.',),{(0,0):'1'})]},configure(small,window=iter(((0,0),))))]:
    try: solve(bad_T,bad_C)
    except ValueError: pass
    else: raise AssertionError("accepted one-shot iterator")

# Two nonconstant target cells force two productive writes. Both map three
# distinct samples bijectively, so enumerate every permutation table up front.
x,y,z=(0,0),(1,0),(2,0)
tiny={'r':[((a,'.','.'),{x:a,y:b,z:a}) for a,b in zip('012','120')]}
limits=configure(small,G='012',window=(x,y,z),write_arities=(1,2),rows=3,L=14,max_defs=1,
               max_calls=1,max_writes=2,max_sweeps=0,max_steps=0,max_guards=0,
               H=5,c=4,b=F(3,2),t=F(4,3),p=F(7,5),s=F(2,3),e=F(3,4),alpha=F(2,5),gamma=1)
def brute(tasks=tiny, space=limits):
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
                        try: yield verify(tasks,code,space,M)
                        except (InvalidOrder, InvalidProgram, RunFailure): pass

residual_start=perf_counter()
optimum=min(brute())
assert optimum==F(277,3)
partial,done,bound=outcome(tiny,limits,rounds=10000)
assert not done and 0<bound<=optimum and (partial is None or optimum<=partial.J)
record,done,bound=outcome(tiny,limits)
assert done and record and record.J==bound==optimum==verify(tiny,record.code,limits,record.ancestors)
a,b=writes(record.code)
assert len(record.ancestors)==2 and a[3]==b[3] and a[2]!=b[2]
assert outcome(tiny,configure(limits,L=13))==(None,True,None)
print('certified',optimum, f'{perf_counter()-residual_start:.3f}s')
sparse={'r':[((a,'.'),{x:a,y:b}) for a,b in zip('01','.1')]}
single=configure(limits,G='01',window=(x,y),max_writes=1,max_calls=0,max_defs=0,L=7)
record,done,bound=outcome(sparse,single)
assert done and record and record.J==bound==F(2069,60)
assert any('.' in row for row in writes(record.code)[0][3])
impossible=configure(single,write_arities=(10**20,))
assert outcome({'r':[(('.',),{x:'1'})]},impossible)==(None,True,None)



def verify_extra_exact_prices():
    # The additional rational checks use explicit tariff and multiplicity variants
    # of the finite oracle inputs. The oracle does not use residual search.
    variants = (
        (tiny, configure(limits, t=F(7, 8), p=F(131, 180), rho=F(1, 9), c=3), F(25709, 360)),
        ({'r': tiny['r'] * 3}, configure(limits, p=F(5177, 1440), c=F(7, 2)), F(2197, 10)),
    )
    for tasks, space, expected in variants:
        optimum = min(brute(tasks, space))
        result, done, bound = outcome(tasks, space)
        assert done and result.exact and result.J == bound == optimum == expected
        assert verify(tasks, result.code, space, result.ancestors) == expected
        print('certified', expected)

    def sparse_oracle(space):
        # At most two distinct rows can be used on two single-write prompts.
        alphabet = '.' + space.G
        for arity in space.write_arities:
            domain = tuple(map(''.join, product(alphabet, repeat=arity)))
            for ports in permutations(space.window, arity):
                for dest in range(arity):
                    for n in (1, 2):
                        for table in combinations(domain, n):
                            if table != canonical_table(table):
                                continue
                            code = {'r': (Write(ports, dest, table),)}
                            try:
                                yield verify(sparse, code, space, {'r': set()})
                            except (InvalidProgram, RunFailure, InvalidOrder):
                                pass

    for space, expected in ((single, F(2069, 60)),
                            (configure(single, t=5, p=F(23, 8)), F(2663, 30))):
        optimum = min(sparse_oracle(space))
        result, done, bound = outcome(sparse, space)
        assert done and result.exact and result.J == bound == optimum == expected
        assert any(row[write[2]] == '.' for write in writes(result.code) for row in write[3])
        print('certified sparse blank commit', expected)

def verify_flat_comparison():
    # The controlled rival grants spatially independent whole-write practice.
    cases = (
        ('U', ('A', 'A')), ('V', ('A', 'B')),
        ('A', ('A',)), ('B', ('B',)),
    )

    def load(name, ancestors):
        tables = dict(cases)[name]
        if name in 'AB':
            known = any(tables[0] in dict(cases)[other] for other in ancestors)
            return F(35, 8) - F(7, 8) * known
        count = len(tables) * 4
        cost = 1 + F(14, 8) + count * F(27, 8)
        for table in tables:
            if table in ancestors:
                cost -= 4 * F(7, 8) * F(27, 8)
            elif any(table in dict(cases)[other] for other in ancestors):
                cost -= 4 * F(7, 8)
        return cost

    minima = []
    for lessons in ('', 'A', 'B', 'AB'):
        vertices = 'UV' + lessons
        pairs = tuple(combinations(vertices, 2))
        scores = []
        for orientations in product((0, 1, -1), repeat=len(pairs)):
            earlier = {v: set() for v in vertices}
            for (a, b), direction in zip(pairs, orientations):
                if direction == 1:
                    earlier[b].add(a)
                elif direction == -1:
                    earlier[a].add(b)
            if any(not earlier[u] <= above for above in earlier.values() for u in above):
                continue
            if not set(lessons) <= earlier['U'] | earlier['V']:
                continue
            score = 56 + 5036 + 18 + 100 * len(vertices) + 78 + 12 * len(lessons)
            for v, above in earlier.items():
                parents = above.difference(*(earlier[u] for u in above))
                peak = load(v, above)
                if peak > 30 or any(load(v, above - {u}) <= peak for u in parents):
                    break
                score += len(parents) + 128 * max(0, peak - 17)
            else:
                scores.append(score)
        minima.append(min(scores))
    assert minima == [7757, 5622, 6358, 5615]
    print('C flat comparison', *minima)


def verify_conditional_controls():
    def load(data, name, ancestors=()):
        return peak_load(data.loads[name], ancestors, tight.prices.rho)

    f, x = (0, 0), (0, 1)
    a, b = (1, 0), (1, 1)
    uniform = {'D': [TaskCase((flag + digit, '..'), {a: flag if flag == '1' else '.',
                                                  b: str(1 - int(digit))})
                     for flag, digit in product('01', repeat=2)]}
    inverse = ('01', '10')
    program = {'D': (Guard(LiteralTest(f, '1'), (Call('Q'),)),
                     bind((x, b), inverse)), 'Q': (bind((a,), ('1',)),)}
    data = analyze(uniform, program, tight)
    assert len(data.loads['Q']) == 2 and data.breadth['Q'] == 2
    assert (load(data, 'Q'), load(data, 'D'), load(data, 'D', {'Q'})) == (
        F(33, 8), F(17, 2), F(369, 64))
    verify(uniform, program, tight, {'Q': set(), 'D': {'Q'}})

    x, a, scratch = (0, 0), (1, 0), (2, 0)
    tasks = {'D': [TaskCase((digit, '.'), {a: str(1 - int(digit))}) for digit in '01']}
    input_arm, scratch_arm = (Write((x, a), 1, inverse),), (Write((scratch, a), 1, inverse),)
    root = (Call('Q'), Guard(LiteralTest(x, '1'), scratch_arm, input_arm))
    variants = (
        (('0.', '11'), (), F(17, 4), F(69, 8), F(185, 32)),
        (('00', '11'), (), F(17, 4), F(69, 8), F(185, 32)),
        (('00', '11'), (Step(EAST), Step(WEST)), F(9, 2), F(71, 8), F(93, 16)),
        (('00', '11'), (Guard(LiteralTest(x, '0')),), F(43, 8), F(39, 4), F(379, 64)),
    )
    for rows, suffix, lesson, cold, hypothetical in variants:
        program = {'D': root, 'Q': (bind((x, scratch), rows),) + suffix}
        data = analyze(tasks, program, tight)
        assert load(data, 'Q') == lesson and load(data, 'D') == load(data, 'D', {'Q'}) == cold
        assert cold - (1 - tight.prices.rho) * (lesson - 1) == hypothetical
        rejects(InvalidOrder, lambda: verify(tasks, program, tight, {'Q': set(), 'D': {'Q'}}))
        # Relax the ceiling to isolate strict withdrawal from peak feasibility.
        relaxed = configure(tight, H=10)
        rejects(InvalidOrder, lambda: verify(tasks, program, relaxed, {'Q': set(), 'D': {'Q'}}))

    original = {'D': root, 'Q': (bind((x, scratch), ('00', '11')),)}
    changed = {**original, 'D': (Call('Q'), Guard(LiteralTest(scratch, '0'), input_arm, scratch_arm))}
    old, new = (analyze(tasks, code, tight) for code in (original, changed))
    assert old.physical == new.physical == (22, 30, 3)
    assert load(old, 'D') == load(new, 'D') == F(69, 8)
    assert (load(old, 'D', {'Q'}), load(new, 'D', {'Q'})) == (F(69, 8), F(185, 32))
    verify(tasks, changed, tight, {'Q': set(), 'D': {'Q'}})
    print('D uniform lesson, four controls and unchanged-cost guard countercontrol passed')


def verify_timed_sweeps():
    tariff = configure(small, H=140, c=140, gamma=1)
    tasks = {}
    code = {}
    for name, complement in (('copy', False), ('flip', True)):
        tasks[name] = [
            TaskCase((word,) + ('.' * 10,) * 4,
                     {(i, j): str(int(glyph) ^ (complement and i == 4))
                      for i in range(1, 5) for j, glyph in enumerate(word)})
            for word in ('0101010101', '1010101010')
        ]
        code[name] = (Sweep(EAST, body=tuple(
            bind(((i - 1, 0), (i, 0)), ('01', '10') if complement and i == 4 else ('00', '11'))
            for i in range(1, 5))),)
        for case in tasks[name]:
            execution = run(name, case, code, tariff)
            assert (len(execution.visits), len(execution.events), execution.ticks,
                    execution.area, execution.peak_ink) == (50, 59, 260, 50, 50)
            for skip in range(50):
                rejects(RunFailure, lambda: run(name, case, code, tariff, skip=skip, limit=50))
    evidence = analyze(tasks, code, tariff)
    assert evidence.breadth == {'copy': 4, 'flip': 6}
    assert peak_load(evidence.loads['flip'], set(), tariff.prices.rho) == F(1067, 8)
    assert peak_load(evidence.loads['flip'], {'copy'}, tariff.prices.rho) == F(857, 8)
    times = []
    for _ in range(31):
        start = perf_counter()
        assert verify(tasks, code, tariff, {'copy': set(), 'flip': {'copy'}}) == 1137
        times.append(perf_counter() - start)
    assert median(times) < 0.1
    print(f'E 1137, 200 diagnostics, verification median {1000 * median(times):.2f} ms '
          f'({1000 * min(times):.2f}–{1000 * max(times):.2f} ms)')


def rejects(error, operation):
    try:
        operation()
    except error:
        return
    raise AssertionError(f'expected {error.__name__}')


def verify_validation_boundaries():
    case = TaskCase(('.',), {})
    tasks, ancestors = {'r': [case]}, {'r': set()}
    for point in ((0.0, 1.0), (False, True)):
        for op in (Step(point), Sweep(point), Write((point,), 0, ('.',)),
                   Guard(FrameTest(point)), Guard(BlankTest(point)),
                   Guard(EqualTest(point, EAST)), Guard(EqualTest(EAST, point)),
                   Guard(LiteralTest(point, '0'))):
            rejects(ValueError, lambda: verify(tasks, {'r': (op,)}, small, ancestors))

    cap = 2**53
    space = replace(small, window=((0, 0), (0, cap)), area=cap)
    integer = {'r': (Guard(BlankTest((0, cap))),)}
    floating = {'r': (Guard(BlankTest((0, float(cap)))),)}
    rejects(RunFailure, lambda: verify(tasks, integer, space, ancestors))
    rejects(InvalidProgram, lambda: verify(tasks, floating, space, ancestors))

    tasks = {'a': [case], 'b': [case]}
    code = {'a': (), 'b': (Call('a'),)}
    rejects(ValueError, lambda: analyze(tasks, code, small, lessons={'a'}))
    auxiliary = analyze({'b': [case]}, code, small, lessons=iter(('a',)))
    assert auxiliary.breadth.keys() == {'a', 'b'}

    rejects(ValueError, lambda: canonical_table(('0', '1?')))
    rejects(ValueError, lambda: bind(((0, 0),), ('1?',)))
    for rows in ((), ('',), (0,)):
        rejects(ValueError, lambda: canonical_table(rows))
        rejects(ValueError, lambda: bind(((0, 0),), rows))

    tasks = {f'r{i}': [case] for i in range(1500)}
    names = frozenset(tasks)
    data = Evidence(0, 0, 0, {}, {}, {name: names - {name} for name in names})
    token = _budget.set(Budget(float('inf'), 0))
    try:
        start = perf_counter()
        rejects(Interrupted, lambda: teaching_order(tasks, small, data))
        elapsed = perf_counter() - start
        assert elapsed < 0.02, elapsed
    finally:
        _budget.reset(token)
    print(f'validation boundaries passed, dense interruption {elapsed * 1000:.3f} ms')


def verify_execution_and_budgets():
    root = {'r': (Sweep(EAST, body=(Exit(),)),)}
    one, two = TaskCase(('.',), {}), TaskCase(('..',), {})
    assert run('r', one, root, small).ticks == 1
    assert run('r', one, root, small, skip=1, limit=2).ticks == 2
    rejects(RunFailure, lambda: run('r', one, root, replace(small, ticks=1), skip=1, limit=2))
    rejects(VisitLimit, lambda: run('r', two, root, small, skip=1, limit=2))
    result = run('r', two, {'r': (Sweep(EAST),)}, small, skip=1, limit=2)
    assert result.focus == (0, 0) and result.ticks == 2

    cases = {'r': [one]}
    invalid = (
        {'r': (), 'a': (Call('b'),), 'b': (Call('a'),)},
        {'r': (), 'a': (Guard(BlankTest((0, 0)), no=(Exit(),)),)},
        {'r': (), 'a': (Sweep(EAST, body=(Sweep(WEST, body=(Exit(),)),)),)},
        {'r': (Sweep(EAST, body=(Call('a'),)),),
         'a': (Guard(BlankTest((0, 0)), no=(Step(WEST),)),)},
        {'r': (Sweep(EAST, body=(Call('a'),)),), 'a': (Exit(),)},
    )
    for code in invalid:
        rejects(InvalidProgram, lambda: description(cases, code, small))

    def interrupted(operation, limit):
        budget = Budget(limit, perf_counter() + 5)
        token = _budget.set(budget)
        try:
            rejects(Interrupted, operation)
            assert budget.remaining == -1
        finally:
            _budget.reset(token)

    board = TaskCase(('0' * 50_000,), {})
    interrupted(lambda: run('r', board, {'r': ()}, small), 100)
    huge = replace(small, window=tuple((0, i) for i in range(50_000)))
    interrupted(lambda: next(propose(D, huge)), 100)
    assert outcome(cases, huge, nodes=100) == (None, False, F(0))
    long = TaskCase(('.' * 50,), {})
    interrupted(lambda: run('r', long, {'r': (Sweep(EAST),)}, small, skip=49, limit=50), 75)
    assert outcome(A, small, seconds=0) == (None, False, F(0))
    tariff = configure(small, s=100)
    partial, done, bound = outcome(A, tariff, nodes=20_000)
    assert partial and not done and 0 < bound <= 938
    assert partial.J == verify(A, partial.code, tariff, partial.ancestors) == 938
    for prices in (Prices(b=0), Prices(rho=1), Prices(rho=0), Prices(c=-1), Prices(t=0.5)):
        rejects(ValueError, lambda: solve(cases, replace(small, prices=prices)))
    print('execution limits, dormant syntax, input validation and cooperative interruption passed')


def rightmost_matches(n):
    for bits in product('01', repeat=2 * n):
        x, y = ''.join(bits[:n]), ''.join(bits[n:])
        last = next((i for i in reversed(range(n)) if x[i] == y[i]), None)
        answer = {(2, i): '1' if last == i else '0' if last is None and i == 0 else '.'
                  for i in range(n)}
        yield TaskCase((x, y, '.' * n), answer)


verify_validation_boundaries()
verify_extra_exact_prices()
verify_flat_comparison()
verify_conditional_controls()
verify_timed_sweeps()
verify_execution_and_budgets()
J, code, M = check({'rightmost': [case for n in range(1, 5) for case in rightmost_matches(n)]})
assert J <= 7721 and code['rightmost'][0] == Sweep(EAST)
assert any(op == (Exit(),) for body in code.values() for op in parts(body))
assert unseen('rightmost', rightmost_matches(5), code, small) == 1024
