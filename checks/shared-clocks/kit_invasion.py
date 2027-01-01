"""A single local switch invades through overlapping groups. Exact arithmetic."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

from kit_outage import BITS, WORK, run, sum_work

WORDS = tuple(product(BITS,repeat=4))
EVEN = (9968,10014,10340,9948,10556,10944)
ODD = (5152,5200,5528,5248,5856,6464)
BASE = 36864
FEE = 2048
CROSS = F(313,561)


def kind(w):
    k = sum(w)
    return k+int(k>2 or (k==2 and w[0]==w[2]))


def local_inputs():
    # Compare the fresh single-draw actuator, including its actual
    # expense, to the gate-free mean accounting of the earlier experiment.
    checked = 0
    for word in WORDS:
        for odd, table in enumerate((EVEN,ODD)):
            gross, pre, twice = F(0), 0, [0]*4
            for phase,b in product(WORDS,repeat=2):
                if sum(b)%2!=odd:
                    continue
                budget = tuple(4*x for x in b)
                gross += sum_work(phase,word,budget)
                startup = sum(WORK[x] for i,x in enumerate(phase) if x==phase[(i+1)%4])
                pre += startup
                for initial in product((-1,1),repeat=4):
                    q = []
                    for i,x in enumerate(phase):
                        diff = phase[(i+1)%4]-x
                        q.append(diff if word[i] or not diff else initial[i])
                    _,_,extra = run(tuple(q),phase,budget)
                    for i in range(4):
                        moved = q[i]!=0 and q[i]!=initial[i]
                        # The weight is twice the mean ticket count
                        # conditional on signs, stocks and latch settings.
                        twice[i] += 8+startup+extra-8*moved
                    checked += 1
            g = table[kind(word)]
            assert gross*16==g and pre==128*28
            assert all(t==2*(BASE+4*g-FEE*x) for t,x in zip(twice,word))
    print("phase, stock, switch and rule draws",checked)


def score(word,i,table):
    n = len(word)
    return BASE-FEE*word[i]+sum(
        table[kind(tuple(word[(i-r+s)%n] for s in range(4)))] for r in range(4))


def insert(word,i,d,k):
    # A reversible local operation, used here on a fresh blank.
    arr = list(word)
    blank = 0
    for j in range(k,0,-1):
        idx = (i+d*j)%len(arr)
        if j==k:
            blank = arr[idx]
        arr[idx] = arr[(idx-d)%len(arr)]
    before = arr.copy()
    for j in range(1,k):
        before[(i+d*j)%len(arr)] = arr[(i+d*(j+1))%len(arr)]
    before[(i+d*k)%len(arr)] = blank
    assert tuple(before)==word
    return tuple(arr)


def rates(word,k,table):
    # Enumerate directed proposals. Group them by the mixed bond each
    # crosses, testing multiplicities instead of assuming equal fronts.
    n = len(word)
    bonds = [j for j in range(n) if word[j]!=word[(j+1)%n]]
    assert len(bonds)==2
    local = {b:[0,0] for b in bonds}
    total = [0,0]
    for i,d in product(range(n),(-1,1)):
        nxt = insert(word,i,d,k)
        assert sum(nxt[j]!=nxt[j-1] for j in range(n))<=2
        change = sum(nxt)-sum(word)
        assert change==word[i]-word[(i+d*k)%n]
        if change:
            total[word[i]] += score(word,i,table)
    for b in bonds:
        for r in range(k):
            left, right = (b-r)%n, (b-r+k)%n
            for i,j in ((left,right),(right,left)):
                if word[i]!=word[j]:
                    local[b][word[i]] += score(word,i,table)
    assert local[bonds[0]]==local[bonds[1]]
    assert total==[2*x for x in local[bonds[0]]]
    assert min(total)>0
    return tuple(local[bonds[0]])


@cache
def zone(i,j,k,table):
    # Short minority at the left or right, otherwise two long domains.
    return rates((1,)*i+(0,)*j,k,table)


def limits(i,j,k,table):
    return zone(min(i,5),min(j,5),k,table)


def mixed(i,j,k,t):
    x,y = [limits(i,j,k,g) for g in (EVEN,ODD)]
    return tuple(a+(b-a)*t for a,b in zip(x,y))


def front_checks():
    checks = 0
    for n in range(10,25):
        for i in range(1,n):
            row = (1,)*i+(0,)*(n-i)
            for g,k in product((EVEN,ODD),(1,2)):
                assert rates(row,k,g)==limits(i,n-i,k,g)
                checks+=1
    for g in (EVEN,ODD):
        for k in (1,2):
            print("odd",g==ODD,"reach",k,"(down,up)",
                  [limits(i,10-i,k,g) for i in range(1,10)])
    for t in [F(i,100) for i in range(101)]+[CROSS,F(31,55)]:
        d,u = mixed(5,5,2,t)
        assert u-d == 1122*t-626
        d1,u1 = mixed(5,5,1,t)
        assert u1-d1 == 336*t-1072
        d0,u0 = mixed(1,9,2,t)
        assert d0>u0
    print("directed placement comparisons",checks)


def fixation(n,k,t):
    # Exact harmonic differences. The interior has N-9 identical ratios.
    def ratio(i):
        d,u = mixed(i,n-i,k,t)
        return d/u
    factor = total = F(1)
    for i in range(1,5):
        factor *= ratio(i)
        total += factor
    r = ratio(5)
    length = n-9
    power = r**length
    total += factor*(r*(power-1)/(r-1) if r!=1 else length)
    factor *= power
    for i in range(n-4,n):
        factor *= ratio(i)
        total += factor
    return 1/total, factor/total


def check_chain(n,k,t):
    # Solve by backward differences independently of the geometric sum.
    a,b = fixation(n,k,t)
    x,step = F(1),b
    for i in range(n-1,0,-1):
        d,u=mixed(i,n-i,k,t)
        x -= step
        step *= u/d
        assert 0<x<1
    assert x==a==step


def invasion():
    for k,t,n in product((1,2),(F(0),F(1,2),CROSS,F(14,25),F(1)),(10,11,17,64,129)):
        check_chain(n,k,t)
    for t in (F(0),F(1,2),CROSS,F(14,25),F(1)):
        for n in (64,1024,4096):
            a,b = fixation(n,2,t)
            print("odd",t,"n",n,"reader",float(a),"free",float(b),"times neutral",float(n*a))
    for t in (F(0),F(1),F(14,25)):
        d,u=mixed(5,5,2,t)
        if d<u:
            prefix = subtotal = F(1)
            for i in range(1,5):
                x,y=mixed(i,10-i,2,t)
                prefix *= x/y
                subtotal += prefix
            print("limit",t,float(1/(subtotal+prefix*d/(u-d))))
    even, odd = (fixation(4096,2,F(t))[0] for t in BITS)
    assert 15997105 < odd/even < 15997106
    assert 15 < odd*4096 < 16
    assert fixation(4096,2,F(14,25))[0]*4096 < 1
    print("4096 ratio", float(odd/even))


def stroke(q, x, c, b, size):
    pre = (-q if c else q)+b
    result = (1+(-pre if x else pre))%size
    back = (1-result if x else result-1)-b
    assert (-back if c else back)%size==q
    return result


def path(q, size, first, tape, offsets=(0,)*4):
    out = [q]
    for k,(c,b) in enumerate(zip(tape,offsets)):
        q = stroke(q, first^(k%2), c, b, size)
        out.append(q)
    return out


def rotor_checks():
    fixed = blind = 0
    for size in (5,8,12,20,28,36,44):
        for q,c,b,x in product(range(size),BITS,range(size),BITS):
            assert path(q,size,x,(c,)*4,(b,)*4)[-1]==q
            fixed += 1
        for q in range(size):
            for tape in WORDS:
                a,b = (path(q,size,x,tape) for x in BITS)
                assert len(set(a))+len(set(b))<=9
                blind += 1
            for x in BITS:
                last = 1-x
                predicted = tuple(1-(last^(k%2)) for k in range(4))
                assert path(q,size,x,predicted)==[(q+k)%size for k in range(5)]
                assert path(q,size,x,tuple(1-z for z in predicted))[2]==q
    # Two possible incoming phases, same position and same advance commands.
    tape = (0,1,1,1)
    paths = [path(3,20,x,tape) for x in BITS]
    assert sorted(len(set(p)) for p in paths)==[4,5]
    # An added independently programmed translation breaks the bound.
    example = next(offsets for offsets in product(range(4),repeat=4)
                   if all(len(set(path(3,20,x,tape,offsets)))==5 for x in BITS))
    print("four-stroke fixed controls",fixed,"paired blind tapes",blind)
    print("sharp blind paths",paths,"translation counterexample",example)

    periods = (5,7,9,11)
    length = prod(periods)
    for start in ((0,0,0,0),(3,17,28,42),(19,27,35,43)):
        active = passive = start
        masks,locked,phases = set(),set(),set()
        for t in range(4*length):
            if t%4==0:
                phases.add(active)
                masks.add(tuple(int(q<m) for q,m in zip(active,periods)))
                locked.add(passive)
                assert active==tuple((q+t)%(4*m) for q,m in zip(start,periods))
            x = 1-t%2
            active = tuple(stroke(q,x,x,0,4*m) for q,m in zip(active,periods))
            passive = tuple(stroke(q,x,0,0,4*m) for q,m in zip(passive,periods))
        assert active==passive==start and locked=={start}
        assert masks==set(WORDS) and len(phases)==length
    print("fixed public row sign, private phases",length,"actuator masks",len(masks))


def cue_checks():
    # One paid observation, no further input while the four commands run.
    scores = {t:tuple(len(set(path(3,20,x,t))) for x in BITS) for t in WORDS}
    assert scores[0,1,1,1]==(5,4) and scores[0,1,0,1]==(5,2)
    assert scores[1,0,0,0]==(4,5)
    def best(a,b):
        return max(a*u+b*v for u,v in scores.values())
    for i in range(51):
        p = F(50+i,100)
        assert best(p,1-p)==4+p
    count = 0
    for n in range(2,9):
        for reliability in (F(1,2),F(3,4),F(1)):
            # First n-1 shares are uniform. The final share gives noisy parity.
            words = tuple(product(BITS,repeat=n))
            laws = [{w:(reliability if sum(w)%2==x else 1-reliability)/2**(n-1)
                     for w in words} for x in BITS]
            assert all(sum(law.values())==1 for law in laws)
            for omit in range(n):
                for law in laws:
                    for w in words:
                        if w[omit]==0:
                            mate = w[:omit]+(1,)+w[omit+1:]
                            assert law[w]+law[mate]==F(1,2**(n-1))
            a,b = laws
            tv = sum(abs(a[w]-b[w]) for w in words)/2
            assert sum(best(a[w],b[w]) for w in words)/2==F(9,2)+tv/2==4+reliability
            count += 1
    print("posterior comparisons",51,"distributed cue channels",count)


if __name__=="__main__":
    local_inputs()
    front_checks()
    invasion()
    rotor_checks()
    cue_checks()
