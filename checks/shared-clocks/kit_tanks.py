"""Exact finite-fuel replay of the local drive, with no common income deadline."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, islice, product
from operator import itemgetter
from math import lcm

import kit_drive as K

SITES = range(4)
DEG = (1, 2, 2, 1)
ROLES = tuple(product((False, True), repeat=2))   # FF, FA, AF, AA
STARTS = tuple(product(range(3), repeat=3))
PERIOD = lcm(*(q for q, _ in K.LOADS))


def mature(x):
    return all(K.protected(e) and e[2] is not None for e in x)


def occupied(x, i):
    return sum(x[j][1] != K.EMPTY for j in (i-1, i) if 0 <= j < 3)


def launch(word, pair, gaps, idle=False):
    """Until no more work, or a full active path. Return local bills and pay."""
    x = tuple((d, 0, None) for d in gaps)
    rules = (False, *pair, False)
    cost, pay = [0]*4, [0]*4
    for n, (_, i, quadrant) in enumerate(word, 1):
        y, ok = K.fire(x, i, quadrant, mutate=rules[i])
        if ok:
            cost[i] += DEG[i] if idle else occupied(x,i)
            pay[i] += K.payout(x, y, i, quadrant, ok)
        x = y
        if mature(x) or all(e[1] == K.EMPTY for e in x):
            return n, x, tuple(cost), tuple(pay)
    raise AssertionError((pair, gaps, x))


def finish(x, caps, order=SITES):
    """Run to a maximal accepted word. No time, sectors or mutation needed."""
    caps = list(caps)
    pay = [0]*4
    while True:
        for i in order:
            if caps[i]:
                y, ok = K.fire(x, i, 0)
                if ok:
                    caps[i] -= 1
                    pay[i] += K.payout(x, y, i, 0, ok)
                    x = y
                    break
        else:
            return x, tuple(caps), tuple(pay)


def settle(rec, tanks, order=SITES):
    _, x, cost, pay = rec
    avail = tuple((u-v)//d for u, v, d in zip(tanks, cost, DEG))
    assert min(avail) >= 0
    if not mature(x):
        return pay
    _, _, earned = finish(x, avail, order)
    return tuple(a+b for a,b in zip(pay, earned))


def totals(runs, tanks):
    return [tuple(map(sum, zip(*(settle(rec, tanks) for rec in row))))
            for row in runs]


def coefficients(table):
    (_,a,b,_), (_,c,d,_), (_,e,f,_), (_,g,h,_) = table
    assert a == e and b == f
    return (d-b, g+h-c-b, d-c+a-b, c-g, d-h, c+d-g-h, h-b)


def grid(idle=False):
    word = list(islice(K.drive(), 900))
    return [[launch(word,pair,ds,idle) for ds in STARTS] for pair in ROLES]


@cache
def choices(x):
    out = []
    for i in SITES:
        y, ok = K.fire(x, i, 0)
        if ok:
            out.append((i,y,K.payout(x,y,i,0,True)))
    return out


@cache
def income(x, caps):
    for i, y, pay in choices(x):
        if caps[i]:
            sub = list(caps)
            sub[i] -= 1
            result = list(income(y, tuple(sub)))
            result[i] += pay
            return tuple(result)
    return (0,)*4


def compact(caps):
    # A leaf cannot get more than two moves ahead of its neighbour.
    l, w, v, u = caps
    return min(l,w+2),w,v,min(u,v+2)


def sweep(B, r0, r1):
    """Table at 0, then each interval (price, next_price]."""
    changes = {}
    table = []
    for role, (row, raw) in enumerate(zip(r0,r1)):
        total = [0]*4
        for (n,x,c,pay),(m,y,f,money) in zip(row,raw):
            assert (n,x,pay) == (m,y,money)
            assert all(a <= b <= B for a,b in zip(c,f))
            for i in SITES:
                total[i] += pay[i]
            if not mature(x):
                continue
            caps = [(B-a)//d for a,d in zip(c,DEG)]
            drops = {}
            for i,(a,b,d) in enumerate(zip(c,f,DEG)):
                if a < b:
                    for k in range((B-a)%d,b-a,d):
                        drops.setdefault(F(k,b-a),[]).append(i)
            before = income(x,compact(caps))
            for i in SITES:
                total[i] += before[i]
            for price, sites in sorted(drops.items()):
                for i in sites:
                    caps[i] -= 1
                after = income(x,compact(caps))
                delta = changes.setdefault(price,[[0]*4 for _ in ROLES])[role]
                for i in SITES:
                    assert after[i] <= before[i]
                    delta[i] += after[i]-before[i]
                before = after
            assert caps == [(B-b)//d for b,d in zip(f,DEG)]
        table.append(total)
    def snap():
        return [tuple(row) for row in table]
    yield None, snap()
    for price, delta in sorted(changes.items()):
        for role in range(4):
            for i in SITES:
                table[role][i] += delta[role][i]
        yield price, snap()

def local_cycle(load):
    """The full two-end cycle, starting at a funded tie."""
    q,k = load
    edge = (0, 7, (0,q-1))
    states = []
    for j in range(2*q):
        assert edge not in states
        states.append(edge)
        moves = [(side, K.contact(edge,side,load)) for side in (0,1)]
        [(i,(y,_))] = [m for m in moves if m[1][0] is not None]
        if j % 2 == 0:
            assert edge == (0,7,((-j//2*k)%q, q-1-((-j//2*k)%q)))
            assert i == (edge[2][0] < k)
        else:
            assert i == (edge[0] == 2)
        edge = y
    assert edge == states[0]
    return states


def steady():
    cycles = [local_cycle(load) for load in K.LOADS]
    states = set(product(*cycles))
    assert PERIOD == 30 and len(states) == 240
    pairs = 0
    for x in states:
        assert mature(x)
        actions = choices(x)
        assert actions
        for i,y,pay in actions:
            assert y in states
            for sector in range(4):
                assert K.fire(x,i,sector,mutate=False) == (y,True)
                assert pay == K.payout(x,y,i,sector,True)
            for j,z,other in actions:
                if i < j:
                    pairs += 1
                    assert i+1 < j
                    end,ok = K.fire(y,j,0)
                    assert ok and K.fire(z,i,0) == (end,True)
                    assert K.payout(z,end,i,0,True) == pay
                    assert K.payout(y,end,j,0,True) == other
        block = (x, (0,)*4, (180,420,336,144))
        assert finish(x,(PERIOD,)*4) == finish(x,(PERIOD,)*4,range(3,-1,-1)) == block
    # Dropping the funded condition invalidates the simple diamond proof.
    assert all(K.contact((0,3,None),i,K.LOADS[0])[0] for i in (0,1))
    print("mature states, distinct commuting pairs:",len(states),pairs)
    return states


def direct(word, tanks, price, role, gaps):
    """Physical offers and exact fuel. No switch to the order-free solver."""
    x = tuple((g,0,None) for g in gaps)
    rules = (False,*role,False)
    fuel = list(map(F,tanks))
    pay = [0]*4
    for _,i,sector in word:
        n = occupied(x,i)
        bill = n + (DEG[i]-n)*price
        if fuel[i] < bill:
            continue
        y,ok = K.fire(x,i,sector,mutate=rules[i])
        if not ok:
            continue
        fuel[i] -= bill
        pay[i] += K.payout(x,y,i,sector,True)
        x = y
        if all(e[1] == K.EMPTY for e in x):
            return tuple(pay)
        if mature(x) and all(fuel[j] < DEG[j] for j,_,_ in choices(x)):
            return tuple(pay)
    raise AssertionError("increase direct replay word")


def mix(r0,r1,t):
    return [[(n,x,tuple(u+(v-u)*t for u,v in zip(c,f)),p)
             for (n,x,c,p),(_,_,f,_) in zip(a,b)] for a,b in zip(r0,r1)]


def audit_launch(states,r0,r1):
    K.stability(F(16341,16),900)
    all0,all1 = sum(r0,[]), sum(r1,[])
    assert max(n for n,*_ in all0) == 579
    live = [{i for i,rec in enumerate(row) if mature(rec[1])} for row in r0]
    assert not live[0] and not live[2] and live[1] == live[3] and len(live[1]) == 15
    assert all(x in states or all(e[1] == K.EMPTY for e in x) for _,x,_,_ in all0)
    assert [max(max(r[2]) for r in runs) for runs in (all0,all1)] == [52,110]
    # Cost of a leaf is at most 23 (free vacancy) or 80 (all prices).
    # Thus B >= 52 or B >= 164 respectively leaves both leaves at least
    # floor(B/2)+2 moves, even if their neighbours have spent nothing.
    for bound,runs in ((23,all0),(80,all1)):
        assert all(max(rec[2][0],rec[2][3]) <= bound for rec in runs)
    print("launch words:",len(all0),"latest resolution: 579; full paths:",list(map(len,live)))


def independent(r0,r1):
    word = list(islice(K.drive(),4200))
    n = 0
    for B,t in ((52,F(0)),(110,F(35,37)),(110,F(18,19)),(110,F(1)),
                (116,F(1)),(125,F(3,5)),(184,F(1))):
        for role,row in zip(ROLES,mix(r0,r1,t)):
            for gaps,rec in zip(STARTS,row):
                pay = settle(rec,(B,)*4)
                assert pay == settle(rec,(B,)*4,range(3,-1,-1))
                assert pay == direct(word,(B,)*4,t,role,gaps)
                n += 1
    print("direct funded rotor runs:",n)


def audit_selection(r0,r1):
    # An exact breakpoint belongs to the previous interval. The first report
    # is price zero. A second report at zero describes the interval to its right.
    boundaries = [F(35,37), F(71,74), F(75,79), F(76,79), F(38,39), F(77,78)]
    adverse = []
    for B in range(52,112):
        t = totals(r0,(B,)*4)
        a,j,w,role,_,gain,other = coefficients(t)
        assert a>0 and j>0 and w<0 and role>0 and other>0 and gain
        assert sum(t[1]) < sum(t[3])
        if gain < 0:
            adverse.append(B)
    assert adverse == [63,87,99]
    count = 0
    region = []
    for B in range(110,224):
        first = True
        for left, t in sweep(B,r0,r1):
            count += 1
            a,j,w,role,_,gain,other = coefficients(t)
            assert t[0] == t[2] == (20,836,144,0)
            assert a>0 and w<0 and role>0 and other>0 and j != 0 and t[3][1]>0
            mixed = B < 116 and left is not None and left >= boundaries[B-110]
            assert (j<0) == mixed
            if mixed and first:
                assert left == boundaries[B-110]
                first = False
                region.append((B,str(left)))
            if left is None:
                assert t == totals(r0,(B,)*4)
            if B == 110:
                assert gain>0
                assert (sum(t[1])>sum(t[3])) == (left is not None and left>=F(9,79))
        assert t == totals(r1,(B,)*4)
        if B==110:
            assert t[1] == (4368,10372,6300,2426) and t[3] == (3036,6424,3613,1327)
            assert F(a,a-j) == F(6156,6635)
        if B==116:
            assert j==37
    assert count == 84132 and len(region)==6
    print("fuel/price cells:",count,"coexistence strictly above:",region)
    print("zero-cost budgets with lower seller output under specialisation:",adverse)


def allot(mode, a, b):
    switch = mode ^ a ^ b
    return (130-20*switch,110+20*switch,110+10*a,110+10*b)


def triple(full):
    word=list(islice(K.drive(),4200))
    laws=[[allot(p,a,b) for a,b in product((0,1),repeat=2)] for p in (0,1)]
    for k in (1,2):
        for indices in combinations(SITES,k):
            assert Counter(map(itemgetter(*indices),laws[0])) == Counter(map(itemgetter(*indices),laws[1]))
    assert Counter(map(sum,laws[0])) == Counter(map(sum,laws[1])) == {460:1,470:2,480:1}
    assert sorted(map(sorted,laws[0])) == sorted(map(sorted,laws[1]))
    assert set(map(itemgetter(1,2,3),laws[0])).isdisjoint(map(itemgetter(1,2,3),laws[1]))
    # Mix the laws equally. The three bits are now jointly uniform.
    assert Counter((int(w==130),int(v==120),int(u==120))
                   for law in laws for _,w,v,u in law) == Counter(product((0,1),repeat=3))
    rows = []
    for p,law in enumerate(laws):
        ts=[]
        for tanks in law:
            table=totals(full,tanks)
            ts.append(table)
            for role, row in zip(ROLES,full):
                for ds, rec in zip(STARTS,row):
                    assert direct(word,tanks,F(1),role,ds) == settle(rec,tanks)
        sums=[tuple(map(sum,zip(*t)))for t in zip(*ts)]
        rows.append(sums)
        a,j,w,*_=coefficients(sums)
        assert [row[1:3] for row in sums] == [
            (3344,576), (43528+144*p,26580+120*p),
            (3344,576), (27916+132*p,16144+120*p)]
        assert (a,j,w) == (26004+120*p,-44+108*p,-14180-24*p)
        if p == 0:
            assert F(a,a-j) == F(591,592)
        print("allocation law",p,"rare A, near all A, twice within:",a,j,w)
    print("additional direct allocation runs:",2*4*4*27)
    return rows


def inherit(rows):
    """Each ticket carries its seller rule and the group's allocation rule."""
    cases = 0
    for i,j in product(range(33),repeat=2):
        p,t = F(i,32), F(j,32)
        unit = (1-p,p)
        ticket = [[F(0),F(0)] for _ in range(2)]
        for mode,table in enumerate(rows):
            for (w,v),(_,s1,s2,_) in zip(ROLES,table):
                mass = (1-t,t)[mode]*unit[w]*unit[v]
                ticket[mode][w] += mass*s1
                ticket[mode][v] += mass*s2
        D = sum(map(sum,ticket))
        permit = sum(row[1] for row in ticket)
        odd = sum(ticket[1])
        assert 3920 <= D <= 70372
        assert permit-p*D == p*(1-p)*((26004+120*t)*(1-p)+(108*t-44)*p)
        assert odd-t*D == t*(1-t)*p*(264-12*p)
        assert (odd > t*D) == (0<t<1 and p>0)
        if t>=F(1,2):
            assert 0 <= 1-permit/D <= (1-10*p/70372)*(1-p)
            assert 0 <= 1-odd/D <= (1-10*p/70372)*(1-t)
        if not p:
            assert odd == t*D and not permit
        cases += 1
    print("exact inheritance checks:",cases)


if __name__ == "__main__":
    states = steady()
    zero, full = grid(),grid(True)
    audit_launch(states,zero,full)
    independent(zero,full)
    inherit(triple(full))
    audit_selection(zero,full)
