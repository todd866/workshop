"""Fresh disturbances, persistent signs, finite queues and loop closure."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

RULES = tuple(product((0, 1), repeat=4))
BITS = (0, 1)
RAW = (0, 1, 0, 1)
FLIP = (1, 0, 1, 0)
PREDICT = (1, 0, 0, 1)


def local(rule, d, x):
    # Unnormalised probabilities, total weight four. Fees in sixteenths.
    cases = []
    for z in BITS:
        action = rule[2*d + (x ^ z)]
        cost = 3 * (rule[:2] != rule[2:]) + 4*action
        cases.append((1 if z else 3, z, action, cost))
    raw = rule in (RAW, FLIP)
    residual = (x ^ (rule == FLIP)) if raw else None
    cap = 15-2*residual if raw else 14
    return cases, residual, cap


def contacts():
    modes = [local(*row) for row in product(RULES, BITS, BITS)]
    n = 0
    for (left, a, ca), (right, b, cb) in product(modes, repeat=2):
        work = 0
        for (u, z, p, c), (v, w, q, f) in product(left, right):
            bank = (0, 2)
            for swap in (z, w, p, q):
                if swap:
                    bank = bank[::-1]
            work += u*v*(16*bank[1]-c-f)
        bad = (a is None)+(b is None)
        diff = 32 if not bad and a != b else 0
        loss = 16*(ca+cb)-work
        assert loss >= 16*(bad+diff)
        if not bad:
            assert loss == 16*diff
        n += 1
    # Trial averaging: retained raw beats X only if the two raw labels
    # agree often enough. An isolated raw patch has two cross links.
    for length in range(1, 51):
        for i in range(101):
            agreement = F(i,100)
            raw = ((length-1)*(agreement-F(1,8))+F(3,8))/length
            predictor = (F(3,4)*(2*length-1)+F(1,4))/(2*length)
            assert (raw > predictor) == (8*(length-1)*agreement > 7*length-6)
    print("contacts",n,"patch comparisons",50*101)


def gate(a, b):
    # Twice the chance that the local post is served.
    if a == -1 or b == 1:
        return 0
    return 2 if a == -b else 1


def post(q, i, step=1):
    out = list(q)
    out[i-1] -= step
    out[i] += step
    return tuple(out)


def paths(start, neighbours):
    seen = {start}
    work = [start]
    while work:
        for q in neighbours[work.pop()]:
            if q not in seen:
                seen.add(q)
                work.append(q)
    return len(seen)


def population(n, h, k):
    if not abs(h) <= k <= n or (k-h)%2:
        return 0
    return comb(n,k)*comb(k,(k+h)//2)


def numerator(n, h, k):
    return 4*n*(n-1)+(4-6*n)*k+3*k*k-h*h


def available(n, h, bias=F(0)):
    # bias raises the chance of a mixed service (1,0), lowers (0,-1).
    mass = output = 0
    for k in range(abs(h), n+1, 2):
        count = population(n,h,k)
        mass += count
        output += count*(numerator(n,h,k)+4*bias*h*(n-k))
    return F(output,4*n*(n-1)*mass)


def queue_states():
    count = transitions = 0
    for n in range(3, 10):
        rows, backward = {}, {}
        weights, incoming = Counter(), Counter()
        biased, arriving, served = Counter(), Counter(), Counter()
        root, total, counts = {}, Counter(), Counter()
        for q in product((-1,0,1), repeat=n):
            h = sum(q)
            if h%2:
                continue
            root[h] = q
            rows[q], backward[q] = [], []
            counts[h] += 1
            count += 1
            for i in range(n):
                a,b = q[i-1],q[i]
                if gate(-a,-b):
                    backward[q].append(post(q,i,-1))
                rate = gate(a,b)
                if rate:
                    target = post(q,i)
                    assert sum(target)==h and all(-1<=j<=1 for j in target)
                    assert post(target,i,-1)==q
                    rows[q].append(target)
                    weights[q] += rate
                    incoming[target] += rate
                    total[h] += rate
                    # Out of ten attempts the mixed sides now take 9 or 1.
                    tilted = 10 if rate==2 else (9 if a==1 else 1)
                    biased[q] += tilted
                    arriving[target] += tilted
                    served[h] += tilted
                    transitions += 1
            assert bool(rows[q]) == (abs(h)<n)
        assert incoming==weights
        assert biased==arriving
        for h,q in root.items():
            assert paths(q,rows)==paths(q,backward)==counts[h]
            assert F(total[h],2*n*counts[h])==available(n,h)
            assert F(served[h],10*n*counts[h])==available(n,h,F(2,5))
    print("queue states",count,"posts",transitions)
    for n in range(3, 81):
        for h in range(0,n-1,2):
            assert available(n,h)>available(n,h+2)
    assert available(3,0)==F(3,7) and available(3,2)==F(1,6)
    assert available(6,2,F(2,5))==F(29,75)>F(18,47)==available(6,0)
    for n in (3,4,5,8,12,20):
        print("ring",n,"H 0, 2",available(n,0),available(n,2))
    for n in range(3,41):
        if available(n,2,F(2,5))>available(n,0):
            print("biased reversal", n, available(n,2,F(2,5)),available(n,0))
            break
    else:
        raise AssertionError("missing asymmetric counterexample")


def bias_threshold():
    # Each row counts length-m strings with given sum. Symmetry supplies
    # negative indices. The recurrence uses no service-rate formula.
    row = [1, 0, 0]
    small = [(1,0,0), (1,1,0), (3,2,1), (7,6,3), (19,16,10)]
    z = []
    last = []
    for m in range(1025):
        center, one, two = row[:3]
        z.append((center, one, two))
        if m < len(small):
            assert z[m] == small[m]
        assert (m+2)*(center-two) == 2*center+one
        if m:
            assert center-one == z[m-1][1]-z[m-1][2]
        if m <= 80:
            for h in range(m+1):
                assert row[h] == sum(population(m,h,k) for k in range(m+1))
        if m >= 3 and (m <= 80 or m in (100, 256, 1024)):
            # Uniformly sampled adjacent ordered pair, independently of
            # the occupancy-shell calculation in available().
            lo, mid = last
            def score(h, bias):
                return (F(3*lo[h]+mid[h], 2*row[h])
                        + bias*F(h*mid[h], (m-1)*row[h]))
            if m <= 80:
                for h in range(0,m+1,2):
                    assert score(h,F(1,10)) == available(m,h,F(1,10))
            if m in (40, 100, 256, 1024):
                for bias in (F(1,20),F(1,10),F(2,5)):
                    best = max(range(0,m+1,2), key=lambda h: score(h,bias))
                    print("best",m,"bias",bias,"H",best,"fraction",float(F(best,m)))
        last = (last+[row])[-2:]
        interior = [x+y+w for x,y,w in zip(row,row[1:],row[2:])]
        row = [center+2*one] + interior + [row[-2]+row[-1],0]

    for n in range(3,len(z)):
        def base(h):
            return F(3*z[n-2][h]+z[n-1][h], 2*z[n][h])
        slope = F(2*z[n-1][2], (n-1)*z[n][2])
        gap = base(0)-base(2)
        threshold = gap/slope
        assert slope > 0 and threshold > 0
        if n <= 80:
            assert base(0) == available(n,0) and base(2) == available(n,2)
            assert available(n,0,threshold) == available(n,2,threshold)
            assert available(n,2,F(1,2)) == base(2)+slope/2
        if n == 6:
            assert threshold == F(35,94)
        if n in (6, 10, 40, 100, 256, 1024):
            print("bias",n,"critical",float(threshold),"scaled",float(n*threshold))
    print("directional threshold identities through",len(z)-1)


def startup():
    tried = 0
    triangle = {0:set(), 2:set()}
    for n in range(3, 9):
        for phase in product(BITS, repeat=n):
            walls = [i for i in range(n) if phase[i]!=phase[(i+1)%n]]
            hist = Counter()
            for choice in product((-1,1), repeat=len(walls)):
                q = [0]*n
                for i,d in zip(walls,choice):
                    q[i]=d
                assert all((phase[i]^phase[(i+1)%n])==q[i]%2 for i in range(n))
                hist[sum(q)] += 1
                if n==3 and len(walls)==2:
                    units = F(0)
                    for i in range(n):
                        a, b = q[i-1], q[i]
                        # Next local raw sign after posting once at startup.
                        x = phase[i]^1
                        value = F(13 if x else 15,8)
                        units += F(gate(a,b),6)*((a==1)+(b==-1))*value
                    triangle[abs(sum(q))].add(units)
                tried += 1
            k=len(walls)
            assert hist=={2*j-k:comb(k,j) for j in range(k+1)}
    print("startup cases", tried)
    assert min(triangle[0]) >= F(13,24)
    assert max(triangle[2]) <= F(5,16)
    print("triangle minimum closed vs maximum winding", min(triangle[0]),max(triangle[2]))


def run(phase, shifts, choose):
    # One mailbox per side. Startup drops the right or left offer at
    # each phase boundary. Subsequent posts never drop an offer.
    n = len(phase)
    box = [[None,None] for _ in phase]
    count = [0]*n
    edges = {}

    def issue(i):
        k = count[i]
        for e, side in (((i-1)%n,1),(i,0)):
            if k==0 and shifts[e]==2*side-1:
                continue
            assert box[e][side] is None
            box[e][side] = (k, phase[i] ^ (k%2))
            if None not in box[e]:
                (left,a),(right,b) = box[e]
                assert a==b and right-left==shifts[e]
                assert (e,left) not in edges
                edges[e,left] = right
                box[e] = [None,None]
        count[i] += 1

    for i in range(n):
        issue(i)
    target = 2*n+5
    while min(count)<target:
        candidates = [i for i in range(n) if box[i-1][1] is None and box[i][0] is None]
        assert candidates and max(count)-min(count) <= 2*(n-1)
        issue(choose(candidates))
        assert sum(count)<=n*(target+2*n)
    # Carry a row of actual matching labels round the ring.
    for start in (n+1,n+2):
        label = start
        for i in range(n):
            label = edges[i,label]
        assert label == start+sum(shifts)
    return {k:v for k,v in edges.items() if k[1]<target-1}


def histories():
    cases=0
    for n in range(3,8):
        for shifts in product((-1,0,1),repeat=n):
            if sum(shifts)%2 or abs(sum(shifts))==n:
                continue
            p=[0]
            for s in shifts[:-1]:
                p.append(p[-1]^(s%2))
            assert run(p,shifts,min)==run(p,shifts,max)
            cases+=2
    print("actual mailbox runs",cases)


def marks():
    # Edges are named by the left post index, with right partner at k+s.
    # Equal labels erase disturbance in the work channel. Their combined
    # action still marks BOTH endpoints, once each.
    weights = Counter()
    for x,z,w in product(BITS, repeat=3):
        p,q = x^z,x^w
        assert (z^w^p^q)==0
        weights[p^q] += (1 if z else 3)*(1 if w else 3)
    assert weights=={0:20,1:12}
    checks = 0
    for n in range(3,6):
        for shifts in product((-1,0,1),repeat=n):
            if sum(shifts)%2:
                continue
            offsets=[0]
            for s in shifts[:-1]:
                offsets.append(offsets[-1]+s)
            nodes = [(i,offsets[i]+j) for j in range(2) for i in range(n)]
            masks=[]
            for i,k in nodes:
                masks.append({(i,k),((i-1)%n,k-shifts[i-1])})
            for subset in range(1,1<<(2*n)):
                boundary=set()
                for i,mask in enumerate(masks):
                    if subset>>i & 1:
                        boundary ^= mask
                whole = (1<<n)-1
                assert (not boundary)==(sum(shifts)==0 and subset in (whole,whole<<n,whole+(whole<<n)))
                assert not boundary or len(boundary)>=2
                checks += 1
    print("parity checks",checks)


if __name__ == "__main__":
    contacts()
    startup()
    queue_states()
    bias_threshold()
    histories()
    marks()
