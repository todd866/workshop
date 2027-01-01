"""Event-triggered patch growth. Python 3.10+, standard library, assertions on."""
from collections import defaultdict
from fractions import Fraction as F
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations_with_replacement
from functools import cache
from math import lcm
import sys
with redirect_stdout(StringIO()):
    import clock_ray_toll as toll

T = "BHSR"
pairs = ["".join(u) for u in combinations_with_replacement(T,2)]
states = [p+t for p in pairs for t in ("",*T)]


def pair(a,b):
    return a+b if a+b in pairs else b+a


def paths(ab,fee,mask=0):
    a,b = ab
    rates = [F(x in "SR",2) for x in ab]
    plan = []
    for j,t in enumerate(ab):
        price = (236 if t in "HR" else 160) + (fee if t in "SR" else 0)
        plan.extend((lo,hi+100,j) for lo,hi in toll.boxes[price])
    plan.sort()
    if a == b:
        for j in range(len(plan)//2):
            if mask >> j & 1:
                plan[2*j],plan[2*j+1] = plan[2*j+1],plan[2*j]
    seq = ''.join("AB"[j] for l,r,j in plan)
    assert a == b or seq == toll.order(a,b,fee)
    tree = defaultdict(F)
    counts = defaultdict(F)

    def visit(n,paid,kids,w):
        if len(kids)==3 or n==len(plan):
            lo,hi,_ = plan[n-1]
            tree[lo,hi,"".join(ab[j] for j in kids)] += w
            counts[kids.count(0),kids.count(1)] += w
            return
        k = plan[n][2]
        busy = paid[0]|paid[1]
        choices = [u for u in (1,2,4) if not u&paid[k]]
        for d in choices:
            rate = rates[k] if d&busy else 0
            options = [(d,1-rate)]
            if rate:
                options += [(y,rate/(len(choices)-1)) for y in choices if y!=d]
            for dest,prob in options:
                p = list(paid)
                p[k] |= dest
                visit(n+1,p,kids if busy&dest else kids+[k],w*prob/len(choices))
    visit(0,[0,0],[],F(1))
    assert counts==toll.local_law(seq,rates) and sum(tree.values())==1
    return tree


def transitions(fee):
    trees={ab:paths(ab,fee) for ab in pairs}
    for t in T:
        for mask in range(8):
            assert paths(t+t,fee,mask) == trees[t+t]
    out={}
    for x in states:
        buf=x[2:]
        row=[]
        for (lo,hi,kids),p in trees[x[:2]].items():
            rest = kids[2:]+buf
            loc = pair(*kids[:2])
            children = (loc+rest,) if len(rest)<2 else (loc,pair(*rest))
            assert all(set(y)<=set(x) for y in children)
            row.append((lo,hi,p,children))
        out[x]=row
    return out


# Setup interval [delay, delay+0.01]. Rate numerators in units of 1e-5.
cases = [
    (1, 0, "S", 27000, 28200),
    (9, 0, "S", 24500, 25800),
    (1, 170000, "R", 11330, 11360),
    (9, 170000, "S", 10810, 10850),
    (1, 400000, "R", 6250, 6440),
    (9, 400000, "R", 6120, 6200),
]


@cache
def discount(rate, duration):
    lo, hi = toll.race.exp_bounds(F(rate*duration, 4*10**10))
    assert 0 < lo <= hi
    return lo**4, hi**4


def linear(rows):
    # Solve (I-A)v=1 for a small rational matrix. Candidate generation only.
    n=len(rows)
    m=[[F(i==j)-rows[i][j] for j in range(n)]+[F(1)] for i in range(n)]
    for i in range(n):
        d=m[i][i]
        assert d
        m[i]=[x/d for x in m[i]]
        for j in range(n):
            if j!=i:
                m[j]=[x-m[j][i]*y for x,y in zip(m[j],m[i])]
    return [row[-1] for row in m]


# Integer comparison certificates. Round each discount separately outwards.
GRID = 10**10
emit = "--lean" in sys.argv


def units(x):
    assert (x*10000).denominator == 1
    return int(x*10000)


def upper(tab, delay, win, rate):
    keep=[x for x in states if set(x)!={win}]
    assert len(keep)==48
    mat={}
    for x in keep:
        row=defaultdict(F)
        for lo,_,p,children in tab[x]:
            for y in children:
                if y in keep:
                    row[y]+=p*discount(rate,lo+delay)[1]
        mat[x]=row
    # Order by label set. Children never gain a new label.
    v={}
    for labels in sorted({''.join(sorted(set(x))) for x in keep},key=lambda x:(len(x),x)):
        keys=[x for x in keep if set(x)==set(labels)]
        block=[[mat[x].get(y,F(0)) for y in keys] for x in keys]
        w=linear(block)
        assert min(w)>0
        # Round provisional weights up to a common rational grid with slack.
        factor=2+max(sum(p*v[y] for y,p in mat[x].items() if y in v) for x in keys)
        for x,t in zip(keys,w):
            v[x]=F(int(t*factor*10000)+1,10000)
    # Recheck every row directly from the original outcome tree.
    ratios=[]
    for x in keep:
        lhs=sum(p*discount(rate,lo+delay)[1]*sum(v.get(y,0) for y in children)
                for lo,_,p,children in tab[x])
        assert lhs < v[x], (x,float(lhs/v[x]))
        den = lcm(*(p.denominator for _,_,p,_ in tab[x]))
        terms=[]
        for lo,_,p,children in tab[x]:
            factor = int(discount(rate,lo+delay)[1]*GRID)+1
            terms.append(f"{int(p*den)}*{factor}*(" +
                         "+".join(str(units(v.get(y,0))) for y in children)+")")
        if emit:
            print(f"-- {x}")
            print("example : 20000*("+"+".join(terms)+") < "
                  f"19999*{den}*{GRID}*{units(v[x])} := by decide")
        ratios.append(lhs/v[x])
    return max(ratios)


def lower(tab,delay,win,rate):
    # Two successful triples produce two empty-buffer copies. A short
    # harvest repeats the current buffer state. Use slowest allowed times.
    a=b=F(0)
    for lo,hi,p,children in tab[win*2]:
        val=p*discount(rate,hi+delay+1000)[0]
        if children==(win*2,):
            a+=val
        else:
            assert children==(win*3,)
            b+=val
    assert tab[win*3]==[(l,h,p,(win*3,) if c==(win*2,) else (win*2,win*2))
                        for l,h,p,c in tab[win*2]]
    assert 0<=a<1 and b>0
    M=2*(b/(1-a))**2
    assert M>F(10006,10000)
    if emit:
        na,nb = int(GRID*a), int(GRID*b)
        print(f"example : {na} < {GRID} ∧ 10006*({GRID}-{na})^2 < "
              f"20000*{nb}^2 := by decide")
    return M


def seed(tab,win):
    supported=[x for x in states if win in x and set(x)<=set("SR")]
    p={x:F(set(x)=={win}) for x in supported}
    for _ in range(3):
        # Follow just one child containing win, chosen after the release.
        p={x:sum(prob*max(p[y] for y in children if win in y)
                 for _,_,prob,children in tab[x]) for x in supported}
    assert min(p.values())>0
    return min(p.values())


if __name__=="__main__":
    for f in (1,9):
        table=transitions(f)
        for fee,d,w,u,l in cases:
            if fee!=f:
                continue
            assert u<l
            if emit:
                print(f"-- fee {f}, delay {d}, winner {w}, rates {u} and {l}")
            q=upper(table,d,w,u)
            assert q < F(19999,20000)
            M=lower(table,d,w,l)
            p=seed(table,w)
            if not emit:
                print(fee, d/100000, w, "rates",u,l,"max row",float(q),
                      "lower M",float(M),"seed",p)
