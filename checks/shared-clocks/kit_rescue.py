"""Directed integer bounds for noisy learning and finite birth/death copying."""
from fractions import Fraction as F
from math import prod, lcm, factorial
from itertools import product
from kit_mixer import tables

SCALE=10**18
WIDTHS=(15,13,11)
N=100
POST=16000
LIMIT=3000
BATCHES=(1,4,16)
SEEDS=(1,2,3,5,10)

def readouts():
    count=0
    for a,b in ((1,2),(2,3),(3,4),(2,5)):
        h=a*b
        for left,right in product(tables(a),tables(b)):
            target=abs(sum(left[::2])*sum(right[::2]))
            for i,j in product(range(2*a),range(2*b)):
                d=int(left[i]!=right[j])
                W=1-d+sum((left[(i+k)%(2*a)]!=right[(j+k)%(2*b)])==d for k in range(1,2*h))
                assert 1<=W<=2*h and abs(W+d-h)==target
                # An unswitched port can also learn the magnitude.
                raw=sum(left[(i+k)%(2*a)]==right[(j+k)%(2*b)] for k in range(2*h))
                assert abs(raw-h)==target
                for err in (-999,0,999):
                    assert 2*((abs(1000*(W+d-h)+err)+1000*(1-h%2))//2000)+h%2==target
                count+=1
    return count

def routes():
    # Enumerate every small fixed-start path, including all repeats.
    # Visiting every cell exactly once is equivalent to each row
    # being a permutation. The row is the centre residue.
    for m,a in ((4,2),(2,3)):
        valid=0
        for tail in product(range(a), repeat=m*a-1):
            path=(0,)+tail
            addresses={(t%m,2*j+(t%2)) for t,j in enumerate(path)}
            full=len(addresses)==m*a
            assert full==all(len(set(path[i::m]))==a for i in range(m))
            valid+=full
        assert valid==factorial(a-1)*factorial(a)**(m-1)
    count=1
    for a in (15,11):
        # Every site alternates. Compare two private routes to a
        # two-address path. The signal and first contact stay fixed.
        count*=factorial(a-1)*factorial(a)**25
        for parity in (0,1):
            for speed in (1,-1,0):
                seen=set()
                delivered=[]
                for t in range(26*a):
                    cell=(t%26, (parity+speed*t)%(2*a) if speed else (parity+t)%2)
                    d=(cell[0]-cell[1])%2
                    assert d==parity
                    delivered.append(int(cell not in seen and (t>0 or not d)))
                    seen.add(cell)
                n=26*a if speed else 26
                assert delivered==[1-parity]+[1]*(n-1)+[0]*(26*a-n)
    assert 2**1695<count<2**1696
    print("fixed-start route count, floor log2",count.bit_length()-1)

def proposals():
    for a in (1,3,5,7):
        for table in tables(a):
            u=sum(table[::2])
            wins=0
            for i,x in enumerate(table):
                if x<0:
                    continue
                for k,y in enumerate(table):
                    if y>0:
                        continue
                    v=u-2*(i%2==0)+2*(k%2==0)
                    if abs(v)>abs(u):
                        assert u*v>0 and abs(v)==abs(u)+2
                        wins+=1
            assert wins==((a-abs(u))//2)**2

def correct():
    # First address A at post zero. B is the same centre's next
    # address, 26 contacts later. Post one supplies the probe.
    for a in (15,11):
        for d,z in product((0,1), repeat=2):
            cells=[(t%26,(d+t)%(2*a)) for t in range(27)]
            first,last=cells[0],cells[-1]
            assert first[0]==last[0] and len(set(cells))==27
            bank=dict.fromkeys(cells,1)
            bank[first]=0
            if z:
                bank[first],bank[last]=bank[last],bank[first]
            y=(cells[1][0]+cells[1][1]+z)%2
            assert y==d^z
            for error in (0,1):
                act=y^d^error
                assert bank[first if act else last]==1-error
            assert bank[first if y else last]==1-d
            assert bank[last]==1-z
    # Randomised policies, plus a control where the raw wire signals
    # movement directly. Only the final cell is scored.
    for i in range(11):
        q=F(i,20)
        for p0,p1 in product((F(j,8) for j in range(9)),repeat=2):
            results=[]
            for use_baseline in (True,False):
                gain=F(0)
                for d,z in product((0,1),repeat=2):
                    y=(d^z) if use_baseline else z
                    act=(p0,p1)[y]
                    gain+=(q if z else 1-q)*(act if z else 1-act)/2
                results.append(gain)
            assert results[0]==1-q-(1-2*q)*(p0+p1)/2 <= 1-q
            if (p0,p1)==(0,1):
                assert results==[F(1,2),1]
    print("raw vs direct sensor comparisons",11*9*9)

def schedule(a,limit):
    # Distribution of time to full alternation, rounded down per transition.
    mass=[SCALE]+[0]*(a//2)
    yield 0
    for _ in range(limit):
        nxt=[0]*len(mass)
        for j,w in enumerate(mass):
            ways=(a//2-j)**2
            if ways:
                nxt[j+1]+=w*ways//(a*a)
            nxt[j]+=w*(a*a-ways)//(a*a)
        yield nxt[-1]-mass[-1]
        mass=nxt

def last_arrival(limit):
    # Disjoint tie-break by the first site completing at the last time.
    cum=[0]*3
    for pmf in zip(*(schedule(a,limit) for a in WIDTHS)):
        old=cum[:]
        cum=[x+y for x,y in zip(cum,pmf)]
        yield sum(prod(old[:i])*pmf[i]*prod(cum[i+1:]) for i in range(3))//SCALE**2

def rows(h,g,n,r):
    out=[]
    for k in range(1,n):
        p=F(k,n)
        u=F(h,2)+g/2-F(1,2)+(r+(1-r)*p)/4
        v=F(h,2)+(1-r)*p*g/2
        up=p*(1-p)*u/h
        down=p*(1-p)*v/h
        assert 0<up and 0<down and up+down<=1
        d=lcm(up.denominator,down.denominator)
        out.append((int(up*d),int(down*d),d))
    return out

def harmonic(row):
    weights=[F(1)]
    for a,b,d in row:
        weights.append(weights[-1]*F(b,a))
    z=sum(weights)
    result=[F(0)]
    for w in weights:
        result.append(result[-1]+w/z)
    assert result[-1]==1
    return result

def shift(x,y,z,t):
    a,b,d=t
    return (a*(z-y)+b*(x-y))//d

def fixed(v,row):
    return [0]+[y+shift(x,y,z,t) for x,y,z,t in zip(v,v[1:],v[2:],row)]+[SCALE]

def envelope(v,low,high):
    return [0]+[y+min(shift(x,y,z,l),shift(x,y,z,u))
                for x,y,z,l,u in zip(v,v[1:],v[2:],low,high)]+[SCALE]

def chain(h,n,r,post):
    low=rows(h,F(1,h)-F(1,2),n,r)
    high=rows(h,h-F(1,2),n,r)
    upper=harmonic(high)
    frozen=harmonic(low)
    for i,((a,b,d),(c,e,f)) in enumerate(zip(low,high),1):
        up=upper[i+1]-upper[i]
        down=upper[i]-upper[i-1]
        assert c*up==e*down and a*up<=b*down
    v=[0]*n+[SCALE]
    for _ in range(post):
        v=fixed(v,high)
    return low,high,upper,frozen,v

def bounds():
    chains=[chain(a*b,N,F(1,100),POST) for a,b in zip(WIDTHS,WIDTHS[1:])]
    # Conditional on the exogenous proposals, the two copying pools
    # are independent. Store the joint lower bound for each possible
    # number of pre-maturity updates. Never multiply averaged bounds.
    joint=[]
    for t in range(LIMIT+1):
        joint.append({k:prod(q[4][k] for q in chains) for k in SEEDS})
        if t<LIMIT:
            for j,(low,high,upper,frozen,v) in enumerate(chains):
                chains[j]=(low,high,upper,frozen,envelope(v,low,high))
    weights=list(last_arrival(LIMIT))
    assert SCALE>=sum(weights)>SCALE*999997//1000000 and min(weights)>=0
    print("covered times",float(F(sum(weights),SCALE)))
    print("seeds, lower for batches",BATCHES,", upper, frozen")
    # Strict lower bounds in units of 1/100000, for every reported batch size.
    thresholds={1:(6754,15386,20948),2:(20115,39478,49544),
                3:(34391,59497,70090),5:(58280,83182,90207),
                10:(87669,98242,99391)}
    for k in SEEDS:
        lo=[F(sum(w*joint[(t+b-1)//b][k] for t,w in enumerate(weights)),SCALE**3)
            for b in BATCHES]
        upper=prod(q[2][k] for q in chains)
        frozen=prod(q[3][k] for q in chains)
        assert all(frozen<x<=upper for x in lo)
        assert all(x>F(t,100000) for x,t in zip(lo,thresholds[k]))
        if k==1:
            assert lo[0]>F("0.06754") and upper<F("0.23762") and frozen<F("0.00004825")
        if k==5:
            assert lo[0]>F("0.5828") and upper<F("0.92354") and frozen<F("0.001251")
        if k==10:
            assert lo[0]>F("0.87669") and upper<F("0.99616") and frozen<F("0.005228")
        print(k,*map(float,[*lo,upper,frozen]))

if __name__=='__main__':
    print("starting pairs",readouts(),flush=True)
    routes()
    proposals()
    correct()
    bounds()
