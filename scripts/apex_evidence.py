"""Independent C1 evidence for the audited G1 fitting and transfer populations."""
from functools import lru_cache
from itertools import product,permutations
from math import gcd, lcm
from mastery_dag.c123 import c4, c1
from reference_grade4 import grade4_c1 as g
from reference_grade4.grade4_c1 import Form, _fraction as f, _mixed as m

def graph(v):
    a=g.render(v)
    return c4._incidence(a.labels,a.links)

def cmp(a,b,t=g.LESS):
    return (t+(a>=b)+(a>b),)

def divs(n):
    a=Form(g.NIL,())
    for i in range(n,0,-1):
        if n%i==0:a=Form(g.CONS,(i,a))
    return a

def expand(n):
    if n<10:return n
    return Form(g.EXPR_ADD,(Form(g.EXPR_MUL,(expand(n//10),10)),n%10))

def witnesses(values, *, invariant=()):
    # Groups by the projection omitting a single independent variable.
    selected = set()
    for i in range(len(values[0][0])):
        seen={}
        for index, (x,y) in enumerate(values):
            k=x[:i]+x[i+1:]
            if k in seen:
                prior, answers = seen[k]
                if i in invariant or answers.isdisjoint(y):
                    selected.update((prior, index))
                    break
            seen.setdefault(k, (index, y))
        else:raise AssertionError(('no witness for field',i,values[0][0]))
    return selected

def rows(hold=False):
    tasks={}
    def add(name,tag,examples):
        family=g.BY_NAME[tag] if type(tag)==str else None
        if family:tag=family.tag
        rows=tasks[name]=[]
        vals=[]
        for *data,args,result in examples:
            x=graph(Form(tag,args))
            y=graph(result)
            if family and family.eligible(x):assert family.accepts(x,y),(name,args,result)
            rows.append((x,[y]))
            vals.append((data[0] if data else args,{y}))
        assert len(dict(rows))==len(rows),name
        try:witnesses(vals)
        except AssertionError as e:raise AssertionError(name,e)
    D=range(10)
    signs=((0,0),(0,1),(1,0),(7,8))
    if hold:
        A=list(product([10,23,57,87,99,100,201,309,489,598,709,999,1000,9876],[0,1,5,9,12,29,53,74,99,100,137,282,555,999,1001]))
        # Keep three-digit training cubes disjoint from both operands.
        A=[(a,b) for a,b in A if not (100<=a<300 and 100<=b<200)]
        S=[(a,b) for a,b in A if a>=b]
    else:
        A=list(product(D,repeat=2))+[(100+10*a+c,100+10*b+d) for a,b in product(D,repeat=2) for c,d in signs]
        A+=list(product([11,19,37,49,56,68,70,84,92,98],D))+list(product(D,[13,27,42,89]))
        S=[(a,b) for a,b in A if a>=b]+[(200+10*a+c,100+10*b+d) for a,b in product(D,repeat=2) for c,d in signs]
    add('Add','add',(((a,b),a+b) for a,b in A))
    add('Sub','subtract',(((a,b),a-b) for a,b in S))
    B=list(product([0,1,7,15,19,23,30,57,100,113,201],[18,24,39,107,123,214])) if hold else list(product(range(16),repeat=2))
    B+= [(b,a) for a,b in B if (b,a) not in B]
    add('Mul','multiply',(((a,b),a*b) for a,b in B))
    R=list(product([35,42,51,63,84,90,99,100,101,117,126,144,225,360],[3,4,7,9,12,15,21,33,105])) if hold else list(product(range(32),range(1,13)))
    add('DivRem','divide_remainder',(((a,b),Form(g.PAIR,divmod(a,b))) for a,b in R))
    E=product([3,6,9,13,15,21,28,32,50,100],[16,17,18,21,24,30,33,40,42,50]) if hold else product(range(1,16),range(16))
    add('ExactDiv','exact_divide',(((d,d*q),q) for d,q in E))
    add('Remainder',96,(((a,b),a%b) for a,b in R))
    P=list(product([18,24,36,45,55,60,72,99,102,120],[2,3,6,10,12,17,18,31,50,100])) if hold else list(product(range(1,17),repeat=2))
    add('GCF','gcf',(((a,b),gcd(a,b)) for a,b in P))
    add('LCM','lcm',(((a,b),lcm(a,b)) for a,b in P))
    add('Reduce','reduce_fraction',(((f(a,b),),f(a//gcd(a,b),b//gcd(a,b))) for a,b in P+[(0,b) for b in (range(17,26) if hold else range(1,17))]))
    add('IsFactor',97,(((b,a),(10+(a%b==0),)) for a,b in R))
    add('IsMultiple',98,(((a,b),(10+(a%b==0),)) for a,b in R))
    add('Divisors','divisors',(((a,),divs(a)) for a in (range(81,121) if hold else range(1,81))))
    add('Prime','prime120',(((a,),(10+g._prime(a),)) for a in (range(81,121) if hold else range(81))))
    add('Order','compare',(((a,b),cmp(a,b)) for a,b in A))
    for k,name,tag in [(10,'Round10','round10'),(100,'Round100',99)]:
        U=set(range(200))|{i*k+j for i in range(1,21) for j in [0,k//2-1,k//2,k-1]}|{i*k-1 for i in range(10,101,10)}
        V=(set(range(200,1000,7))|set(range(9950,10001,5)))-U
        add(name,tag,(((a,),((a+k//2)//k)*k) for a in sorted(V if hold else U)))
    U=range(80,145) if hold else range(80)
    for name,tag,k in [('Hours','hr_to_min',60),('Metres','m_to_cm',100),('km_to_m',100,1000)]:
        add(name,tag,(((a,),a*k) for a in U))
    def trees():
        T=(g.EXPR_ADD,g.EXPR_MUL)
        if hold:
            for a,b,c,d,s,t,u in product([12,101],[2,7],[3,8],[1,6],T,T,T):
                e=Form(s,(Form(t,(a,b)),Form(u,(c,d))))
                yield (a,b,c,d,s,t,u),(e,),g._expression_value(e)
        else:
            for a,b,c,s,t,i in product(range(4),range(4),range(4),T,T,range(2)):
                children=(a,Form(t,(b,c))) if not i else (c,Form(t,(a,b)))
                e=Form(s,children[::-1] if i else children)
                yield (a,b,c,s,t,i),(e,),g._expression_value(e)
    add('MixedExpr','mixed_expression',trees())
    U=list(range(300,1000,7))+list(range(1000,1030)) if hold else list(range(10,300))
    add('Expand','standard_to_expanded',(((n,),expand(n)) for n in U))
    add('Contract','expanded_to_standard',(((expand(n),),n) for n in U))
    add('Regroup','regroup',(((Form(g.COUNTS,(a,b)),),Form(g.COUNTS,(a-1,b+10))) for a,b in product([25,30,37,50,64,78,90,99,100,112] if hold else range(1,25),D)))
    U=[8,13,29,55,123] if hold else range(7)
    add('Add3',101,((a,sum(a)) for a in product(U,repeat=3)))
    U=[22,26,34,45,59,72,94,99,145,219,375] if hold else range(22)
    add('EstimateAdd',102,(((a,b),((a+5)//10+(b+5)//10)*10) for a,b in product(U,repeat=2)))
    F=list(product([0,2,6,9,11],[0,3,7,11],[12,17,21,31,100])) if hold else [(a,b,d) for d in range(2,11) for a,b in product(range(d),repeat=2)]
    add('FractionAdd','fraction_add',(((a,b,d),(f(a,d),f(b,d)),f(a+b,d)) for a,b,d in F))
    add('FractionSub',103,(((a+b,b,d),(f(a+b,d),f(b,d)),f(a,d)) for a,b,d in F))
    U=([1,7,12,20],[15,24,100]) if hold else (range(5),range(3,8))
    add('FractionCompare',104,(((a,b,c,d),(f(a,b),f(c,d)),cmp(a*d,c*b)) for a,b,c,d in product(*U,*U)))
    W=list(product([8,12,25,100,121],[0,1,3,7],[9,10,12,15,19])) if hold else [(w,n,d) for w,d in product(range(1,8),range(2,11)) for n in range(d)]
    add('MixedToImproper','mixed_to_improper',(((w,n,d),(m(w,n,d),),f(w*d+n,d)) for w,n,d in W))
    add('ImproperToMixed','improper_to_mixed',(((w*d+n,d),(f(w*d+n,d),),m(w,n,d)) for w,n,d in W))
    W=product([10,102],[0,6,9],[12,117],[1,7,10],[11,14,16]) if hold else product(range(1,4),[0,1,3,4],range(1,4),[0,1,3,4],[5,6,7])
    add('MixedAdd',105,(((w,n,z,k,d),(m(w,n,d),m(z,k,d)),m(w+z+(n+k)//d,(n+k)%d,d)) for w,n,z,k,d in W))
    def dec(s):return (0,g.POINT,*map(int,s))
    if hold:U=product(['003','010','100','123','321','555','600','777','890','999'],['0','01','10','123','321','56','599','60','777','899','999'])
    else:U=[(p+str(a),q+str(b)) for p,q in [('',''),('1','1'),('1','2'),('2','1')] for a,b in product(D,repeat=2)]+[(a,b) for i,j in product(D,D) for a,b in [(str(i),str(j)+'0'),(str(i)+'0',str(j))]]
    add('DecimalCompare',106,(((dec(a),dec(b)),cmp(a.ljust(3,'0'),b.ljust(3,'0'))) for a,b in U))
    add('DigitValue',107,(((n,int(d)),int(d)*10**i) for n in (range(302,500,3) if hold else range(10,200)) for i,d in enumerate(str(n)[::-1]) if str(n).count(d)==1))
    add('AngleClassify',108,(((a,),cmp(a,90,16)) for a in range(1,180) if (a%3==1)==hold))
    add('RectArea',109,(((a,b),a*b) for a,b in B if a*b))
    add('RectPerimeter',110,(((a,b),2*(a+b)) for a,b in B if a*b))
    wins=[w for w,ok in c4._intersection_trials() if ok]
    geom=tasks['Euclid I.1']=[]
    for names in permutations(range(112,123) if hold else range(80,96),2):
        raw=c4.geometry_prompt(c4.I1_TAG,names)
        geom.append((raw,[c4.geometry_answer(raw,w) for w in wins]))
    witnesses([(x.labels[1:],set(y)) for x,y in geom])
    return tasks

def call_law(name, tag):
    """Semantic laws on the wider typed envelopes needed by nested invocations."""
    family = g.BY_NAME.get(name)
    if family and name != "gcf":
        return family.accepts

    def accepts(raw, output):
        if raw.labels[raw.entries[0]] != tag:
            return False
        if name in {"Remainder", "gcf"}:
            form = g._read(raw, (tag, 2))
            if form is None:
                return False
            left, right = form.fields
            if type(left) is not int or type(right) is not int:
                return False
            if name == "gcf":
                return bool(left or right) and output == graph(gcd(left, right))
            return right > 0 and output == graph(left % right)
        if name == "DecimalCompare":
            form = g._read(raw, (tag, 2))
            if form is None or not all(isinstance(w, tuple) and w[:2] == (0, g.POINT)
                                       and set(w[2:]) <= set(range(10)) for w in form.fields):
                return False
            left, right = form.fields
            width = max(len(left), len(right))
            return output == graph(cmp(left + (0,) * (width - len(left)),
                                       right + (0,) * (width - len(right))))
        return False

    return accepts


def requests():
    """Send solved rows only to fitting and all rows to the independent verifier."""
    from mastery_dag.apex import Request
    from mastery_dag.apex.practice import raw_key

    fitted, held = rows(), rows(True)
    population = {}
    semantic = {"Add": "add", "Sub": "subtract", "Order": "compare",
                "Round10": "round10", "Mul": "multiply", "DivRem": "divide_remainder",
                "ExactDiv": "exact_divide", "GCF": "gcf"}
    for name, training in fitted.items():
        fitting = {raw_key(raw): tuple(map(raw_key, answers)) for raw, answers in training}
        transfer = {raw_key(raw): tuple(map(raw_key, answers)) for raw, answers in held[name]}
        assert fitting.keys().isdisjoint(transfer)
        all_answers = fitting | transfer

        def accepts(raw, output, known=all_answers):
            return output in known.get(raw, ())

        tag = training[0][0].labels[0]
        law = call_law(semantic.get(name, name), tag)
        # Public rows may exceed a task's deployment promise, while a called
        # controller must have an independently checked law at every binding.
        @lru_cache(maxsize=16384)
        def admitted(raw, output, law=law, accepts=accepts, known=all_answers):
            return accepts(raw, output) if raw in known else law(raw, output)

        population[name] = Request(tuple(transfer), accepts,
                                   solved=tuple(fitting.items()), call_accepts=admitted)
    return population


def grade_training():
    """Public fitting populations for benchmark families absent from the G1 grid."""
    def prime_prefix(bound):
        value = Form(g.NIL, ())
        for n in reversed(range(2, bound + 1)):
            if g._prime(n):
                value = Form(g.CONS, (n, value))
        return value

    fixed = tuple((n, d, (0, g.POINT, *((n,) if d == 10 else divmod(n, 10))))
                  for d in (10, 100) for n in range(d))
    source = {
        "fraction_times_whole": (((f(a, b), x), f(a * x, b)) for b in range(2, 11)
                                 for a, x in product(range(b), range(10))),
        "fraction_to_decimal": (((f(n, d),), decimal) for n, d, decimal in fixed),
        "decimal_to_fraction": (((decimal,), f(n, d)) for n, d, decimal in fixed),
        "primes_up_to": (((n,), prime_prefix(n)) for n in range(81)),
    }
    training = {}
    for name, witnesses in source.items():
        family = g.BY_NAME[name]
        cases = tuple((family.raw(*args), (graph(value),)) for args, value in witnesses)
        assert all(family.accepts(raw, answers[0]) for raw, answers in cases)
        training[name] = cases
    return training
