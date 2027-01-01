"""Exact enumeration of order-free service, fuel settlements and inheritance."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product

MAIL = (-1, 0, 1)
BITS = (0, 1)


def tilt(row):
    return sum((len(row)-1-2*i)*x for i,x in enumerate(row))


def formula(row):
    odd = (len(row)+sum(row))%2
    phi = len(row)**2-sum(row)**2+2*tilt(row)
    assert (phi-odd)%4 == (phi+odd-2*row.count(0))%4 == 0
    return ((phi-odd)//4, (phi+odd-2*row.count(0))//4)


@cache
def finish(row):
    # Gather every distinct terminal path summary. Multiplicities count
    # different linear orders including the two posts that can meet at zero.
    n = len(row)
    results = set()
    paths = 0
    for i in range(1,n):
        a,b = row[i-1:i+1]
        if a < 0 or b > 0:
            continue
        after = row[:i-1]+(a-1,b+1)+row[i+1:]
        assert tuple((after[i-1]+1,after[i]-1)) == (a,b)
        (end, posts, receipts), num = finish(after)
        results.add((end, posts+1, receipts+(a==1)+(b==-1)))
        paths += num
    if not results:
        results.add((row,0,0))
        paths = 1
    assert len(results)==1
    end, posts, receipts = results.pop()
    assert (posts,receipts) == formula(row)
    assert end.count(0)==(n+sum(row))%2
    assert end==tuple(sorted(end)) and sum(row)==sum(end)
    return (end,posts,receipts),paths


def arcs(q, stops):
    for i,j in zip(stops, stops[1:]+(stops[0]+len(q),)):
        yield (q+q)[i:j]


def response(q, stops):
    runs = [finish(a)[0] for a in arcs(q,stops)]
    return sum(x[1] for x in runs), sum(x[2] for x in runs)


def balanced(q):
    it = iter((1,-1)*(len(q)//2+1))
    return tuple(next(it) if x else 0 for x in q)


def cyclic(q):
    return all(not x or x!=y for x,y in zip(q,q[1:]+q[:1]))


def service_checks():
    count = paths = 0
    for n in range(1,10):
        for q in product(MAIL,repeat=n):
            (_,_,r), num = finish(q)
            _,_,rev = finish(tuple(-x for x in q))[0]
            assert 2*(r+rev)==n*n-sum(q)**2+(n+sum(q))%2-2*q.count(0)
            count += 1
            paths += num
    print("arcs",count,"maximal orders",paths)
    rings = masks = 0
    for n in range(3,8):
        cuts = [tuple(i for i,b in enumerate(bits) if b)
                for bits in product(BITS,repeat=n) if any(bits)]
        for q in product(MAIL, repeat=n):
            if sum(q)%2:
                continue
            rings += 1
            k = n-q.count(0)
            ref = balanced(q)
            alternatives = tuple(x for x in q if x)
            single = [response(q,(j,)) for j in range(n)]
            expect = n*n//4 - sum(q)**2//4
            assert sum(v[0] for v in single)==n*expect
            assert sum(v[1] for v in single)==n*(expect+k//2-n//2)
            improved = False
            for stops in cuts:
                masks += 1
                tq = sum(tilt(a) for a in arcs(q,stops))
                tb = sum(tilt(a) for a in arcs(ref,stops))
                penalty = sum(sum(a)**2 - (sum(a)%2) for a in arcs(q,stops))
                delta = response(ref,stops)[1]-response(q,stops)[1]
                assert 4*delta == penalty+2*(tb-tq)
                assert penalty>=0
                if len(stops)==2 and penalty>0:
                    improved = True
            assert improved == (not cyclic(alternatives))
    print("rings",rings,"nonempty shortage masks",masks)
    assert response((1,1,-1,-1),(0,2))[1] == 0
    assert response((1,-1,1,-1),(0,2))[1] == 4
    assert response((-1,1,-1,1),(0,2))[1] == 0
    finish.cache_clear()


def pair_value(x):
    # Eighths of expected work, evaluated from the actual probe and
    # two-cell moves. Only an aligned contact is used after preparation.
    total = 0
    for z,w in product(BITS,repeat=2):
        a,b = x^z, x^w
        bank = (0,2)
        for swap in (z,w,a,b):
            if swap:
                bank = bank[::-1]
        assert bank == (0,2)
        total += (1 if z else 3)*(1 if w else 3)*(8*bank[1]-2*(a+b))
    assert total%16 == 0
    return total//16


WORK = tuple(pair_value(x) for x in BITS)
assert WORK == (15,13)


def legal(q, budget, i):
    return budget[i] and q[i-1]>=0 and q[i]<=0


@cache
def run(q, phase, budget):
    # Walk every enabled continuation, retaining the signs to calculate
    # the settlement receipts. Count visits by vertex as well as work.
    n = len(q)
    ends = set()
    for i in range(n):
        if not legal(q,budget,i):
            continue
        a,b = q[i-1],q[i]
        x = 1-phase[i]
        if a == 1:
            assert phase[i-1] == x
        if b == -1:
            assert phase[(i+1)%n] == x
        q1, ph1, bud1 = list(q), list(phase), list(budget)
        q1[i-1] -= 1
        q1[i] += 1
        ph1[i],bud1[i] = x,budget[i]-1
        end, remaining, paid = run(tuple(q1),tuple(ph1),tuple(bud1))
        ends.add((end,remaining,paid+WORK[x]*((a==1)+(b==-1))))
    if not ends:
        return q,budget,0
    assert len(ends)==1
    return ends.pop()


@cache
def static_counts(q, budget):
    # Greatest feasible profile from shortest paths. An all-forward
    # dependency cycle instead has no initial move at all.
    n = len(q)
    if abs(sum(q)) == n:
        return (0,)*n
    out = []
    for i in range(n):
        best = budget[i]
        right = left = 0
        for d in range(1,n):
            right += 1-q[(i+d-1)%n]
            left += 1+q[(i-d)%n]
            best = min(best, budget[(i+d)%n]+right, budget[(i-d)%n]+left)
        out.append(best)
    return tuple(out)


def sum_work(phase, choices, budget):
    signs = []
    for i,a in enumerate(choices):
        if phase[i]==phase[(i+1)%4]:
            signs.append((0,))
        elif abs(a) == 2:
            signs.append((a//2,))
        elif a:
            signs.append((a*(1-2*phase[i]),))
        else:
            signs.append((-1,1))
    total = 0
    for q in product(*signs):
        end, remaining, work = run(q,phase,budget)
        counts = static_counts(q,budget)
        assert counts == tuple(b-r for b,r in zip(budget,remaining))
        if choices == (1,)*4:
            assert all(q[i] == phase[(i+1)%4]-phase[i] for i in range(4))
        # An independent settlement calculation from the two post totals.
        from_edges = 0
        for i,s in enumerate(q):
            j = (i+1)%4
            left, right = counts[i]+(s==1), counts[j]+(s==-1)
            assert left-right == end[i]
            for k in range(min(left,right)):
                x = phase[i] ^ ((k+(s!=1))%2)
                assert x == phase[j] ^ ((k+(s!=-1))%2)
                from_edges += WORK[x]
        assert from_edges == work
        num = sum(budget)-sum(remaining)
        if not all(budget):
            stops = tuple(i for i,b in enumerate(budget) if not b)
            post_count, pairs = response(q,stops)
            assert num == post_count and 13*pairs<=work<=15*pairs
        assert sum(q)==sum(end)
        total += work
    return F(total,8*2**signs.count((-1,1)))


def readers(k):
    return sum(abs(x)==1 for x in k)


def selection(ret):
    # Every layout of paying readers and independent free riders.
    for k in product(BITS,repeat=4):
        gross = [7560,7607,7934,8206,8704][sum(k)]
        if sum(k)==2 and k[0]==k[2]:
            gross = 7598
        assert 2048*ret[k]==gross
    assert [max(v for k,v in ret.items() if readers(k)==m) for m in range(5)] == [
        F(511,128), F(3973,1024), F(2041,512), F(4103,1024), F(17,4)]
    assert ret[(-1,)*4]==F(65,16)
    # Random initial actuator orientation is independent of the two
    # starting phases. Charge a quarter only on an actual movement.
    moves = [int(a!=b and start!=(b-a)) for a,b in product(BITS,repeat=2)
             for start in (-1,1)]
    fee = F(sum(moves),4*len(moves))
    assert fee == F(1,16)
    winners = {k for k,v in ret.items() if v-readers(k)*fee>=4}
    assert winners=={(1,)*4}
    assert ret[(2,-2,2,-2)] == F(511,128)
    assert ret[(1,)*4]-4*fee-ret[(2,-2,2,-2)] == F(1,128)
    assert ret[(1,)*4]-4*2*fee < ret[(2,-2,2,-2)]
    for i in range(101):
        f = F(i,100)
        diff = 0
        for others in product(BITS,repeat=3):
            w = f**sum(others)*(1-f)**(3-sum(others))
            diff += w*(ret[(1,)+others]-ret[(0,)+others])/4
        m = 47+504*f+3*f**2-56*f**3
        assert diff==m/8192 and diff-fee<=F(-14,8192)
        for u in [F(465,1097),F(7,323)]+[F(j,100) for j in range(101)]:
            delta = (1-u)*diff+u*(ret[(1,)*4]-ret[(0,)*4])/4-fee
            assert (delta>0)==(u*(1144-m)>512-m)
            if (f,u) in ((0,F(465,1097)),(1,F(7,323))):
                assert delta==0
    # The conditioning matters. Two paying partners opposite each other
    # make joining individually profitable, even though random mixing loses.
    assert (ret[(1,1,0,1)]-ret[(0,1,0,1)])/4-fee == F(3,256)
    print("selection checks",101*103,"unique winner",winners)


def contest():
    # Extra local stock is either 0 or 4. Compare independent preparations
    # with the special case where opposite sites are short.
    masks = tuple(product((0,4),repeat=4))
    opposite = ((0,4,0,4),(4,0,4,0))
    ret = {}
    by_supply = {}
    for choice in product((-2,-1,0,1,2),repeat=4):
        scores = Counter()
        for phase in product(BITS, repeat=4):
            for budget in masks:
                scores[budget] += sum_work(phase,choice,budget)/16
        isolated = sum(scores[b] for b in opposite)/2
        expected = sum(F(21+a+b+7*a*b,64)
                       for a,b in zip(choice,choice[1:]+choice[:1]))
        if all(abs(a)<=1 for a in choice):
            assert isolated==expected
        ret[choice] = sum(scores.values())/16
        by_supply[choice] = scores
    for blind in ((2,-2,2,-2),(-2,2,-2,2)):
        a,b = by_supply[(1,)*4],by_supply[blind]
        assert a[(0,)*4]==b[(0,)*4]==0
        assert a[(4,)*4]==b[(4,)*4]==28
        assert sum(a[m]-b[m] for m in masks if len(set(m))==2)/14 - F(1,4) == F(5,112)
    for phase in product(BITS,repeat=4):
        q = tuple(phase[(i+1)%4]-phase[i] for i in range(4))
        assert static_counts(q,(4,)*4)==(4,)*4 and sum(q)==0
        for t in (1,2,3):
            row = [t+x for x in phase]
            assert all(1<=k<=4 and (p^(k%2))==t%2 for p,k in zip(phase,row))
            assert all(row[i]+q[i]==row[(i+1)%4] for i in range(4))
    print("mixed stock net gain",F(5,112),"all-full and all-empty net gain",F(-1,4))
    wire = (2,-2,2,-2)
    for k,scores in by_supply.items():
        if k==(1,)*4:
            continue
        assert ret[k]-F(readers(k),16)<=ret[wire]
        assert scores[(0,)*4]==0 and scores[(4,)*4]<=28
    laws = []
    for parity in BITS:
        support = [m for m in masks if m.count(4)%2==parity]
        for j in range(4):
            assert Counter(m[:j]+m[j+1:] for m in support)==Counter(product((0,4),repeat=3))
        law = {k:sum(v for m,v in scores.items() if m.count(4)%2==parity)/8
               - F(readers(k),16) for k,scores in by_supply.items()}
        laws.append(law)
        print("parity",parity,"C",law[(1,)*4],"fixed",law[wire],"best",max((v,k) for k,v in law.items()))
    even,odd = laws
    adaptive = (1,)*4
    assert (even[adaptive],odd[adaptive]) == (F(163,32),F(93,32))
    assert (even[wire],odd[wire]) == (F(329,64),F(91,32))
    for t in (F(0),F(3,7),F(1)):
        mixed = {k:(1-t)*even[k]+t*odd[k] for k in ret}
        winners = {k for k,w in mixed.items() if w==max(mixed.values())}
        print("odd probability",t,"winners",sorted(winners))
        wanted = {wire,tuple(-x for x in wire)} if t<=F(3,7) else set()
        if t>=F(3,7):
            wanted.add(adaptive)
        assert winners == wanted
    assert [sum(a[m]-b[m] for m in masks if m.count(4)==i)
            for i in range(5)] == [0,F(1,4),F(13,8),F(9,4),0]
    print("programmes",len(ret),"independent phase and stock draws",len(ret)*256)
    selection(ret)
    print("ring states",run.cache_info().currsize)


if __name__ == "__main__":
    contest()
    service_checks()
