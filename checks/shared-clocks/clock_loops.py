"""Clock loops. Integer path sums, rational thermal bounds and discrete local readout."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, prod, lcm
from decimal import Decimal as Dec, getcontext

getcontext().prec = 30


def dec(x):
    return Dec(x.numerator) / Dec(x.denominator)


def ring(p, length=74, broken=False, gamma=F(1, 4)):
    """One excitation on a 12-site decorated square. Four transverse bits.
    Start at fast vertex A. Visit C, B, D and A. Every third hop is local.
    Entries are scaled to integers. Return enclosures for the full moment.
    """
    nodes = (F(1), p, F(3, 4), p/2)
    scale = lcm(8*p.denominator, gamma.denominator)
    size = 12*16
    diagonal, links = [], []
    for k, x in enumerate(nodes):
        y = nodes[(k+1) % 4]
        diagonal.extend((2*(x-1), F(1), 2*(y-1)))
        first = (1 << k) if k % 2 == 0 else 0
        second = (1 << k) if k % 2 == 1 else 0
        links.extend(((x, first), (y, second), (0 if broken and k == 0 else y, 0)))
    rows = []
    for i in range(12):
        for t in range(16):
            entries = [(i, t, 2 - diagonal[i] + gamma*(4-2*t.bit_count()))]
            for j in (i-1, i+1):
                coeff, mask = links[min(i, j) % 12]
                entries.append((j % 12, t ^ mask, coeff))
            assert all(a >= 0 and (a*scale).denominator == 1 for _, _, a in entries)
            row = [(16*j+s, int(scale*a)) for j, s, a in entries if a]
            assert sum(v for _, v in row) <= 7*scale
            rows.append(row)
    # tr[Z_F (2I-H)^l] in the X basis. Bits are indexed by the F mask.
    traces = [[0]*16 for _ in range(length+1)]
    for start in range(size):
        row = {start: 1}
        for k in range(length+1):
            nxt = defaultdict(int)
            for stop, w in row.items():
                if stop//16 == start//16:
                    traces[k][start ^ stop] += w
                for j, b in rows[stop]:
                    nxt[j] += w*b
            row = nxt
    assert all(not any(line[1:15]) for line in traces)
    assert all(not line[15] for line in traces[:12])
    # 12 starts, two senses, sixteen initial transverse configurations.
    leading = 24*16*prod(a for a, _ in links)
    assert F(traces[12][15], scale**12) == leading
    def moment(mask):
        return sum(F(line[mask], scale**k*factorial(k)) for k, line in enumerate(traces))
    tail = F(size * 7**(length+1), factorial(length+1)) / (1-F(7, length+2))
    num, den = moment(15), moment(0)
    if broken:
        assert num == 0
        return F(0), tail/den
    assert num > 0
    lo, hi = num/(den+tail), (num+tail)/den
    assert hi-lo < lo/F(10**12)
    return lo, hi


def thermal_check():
    print("p         full sign moment        moment/p^6    relative enclosure width")
    for k in range(2, 9):
        p = F(1, 2**k)
        lo, hi = ring(p)
        print(f"{float(p):.8f} {dec(lo):.10E}      {dec(lo/p**6):.9E}   {dec((hi-lo)/lo):.2E}")
    _, eps = ring(F(1, 4), broken=True)
    print(f"Cut one station exchange: no returning full-flip paths through 74 hops, tail < {dec(eps):.2E}.")

def networks():
    """Exhaust all simple subgraphs of K_3,3 and all directed subsets."""
    edges = list(product(range(3), range(3, 6)))
    def degrees(f):
        return [sum(f[j] for j, e in enumerate(edges) if i in e) for i in range(6)]
    def forest(mask):
        labels = list(range(6))
        for j,(a,b) in enumerate(edges):
            if (mask >> j) & 1:
                a, b = labels[a], labels[b]
                if a == b:
                    return False
                labels = [a if k==b else k for k in labels]
        return True
    balanced = defaultdict(int)
    for f in product((-1, 0, 1), repeat=9):
        if not any(degrees(f)):
            balanced[sum((v != 0) << i for i, v in enumerate(f))] += 1
    y = F(1, 10)
    forests = 0
    for mask in range(512):
        d = degrees([(mask >> j) & 1 for j in range(9)])
        assert (mask in balanced) == all(x % 2 == 0 for x in d)
        terms = sum(n*y**s.bit_count() for s,n in balanced.items() if not s & ~mask)-1
        assert (terms == 0) == forest(mask)
        forests += forest(mask)
        x = mask.bit_count()*y*y
        r = min(x, (max(d)*y)**2)
        # exp(C)-1 ≤ C/(1-C), with C=xr/(1-r).
        cap = x*r/(1-r)
        assert 0 <= terms <= cap/(1-cap)
    print(f"All 512 subgraphs of K3,3, including {forests} forests, and 19683 signed subsets checked.")


def rectangles(m,n):
    return [(i*n+j,i*n+l,k*n+j,k*n+l) for i,k in combinations(range(m),2)
            for j,l in combinations(range(n),2)]

def phase_check():
    """Four-outcome equatorial POVM. Each edge difference, in quarter turns,
    has weight (1+2z cos(theta))/4 before local phase averaging."""
    co = [1,0,-1,0]
    for m,n in ((2,2),(2,3)):
        loops = rectangles(m,n)
        for zs in ([0]*(m*n), list(range(1,1+m*n))):
            norm = first = second = 0
            for angles in product(range(4), repeat=m*n):
                mass = prod(20+2*z*co[a] for z,a in zip(zs,angles))
                def score(y):
                    return sum(co[(y[i]-y[j]-y[k]+y[l])%4] for i,j,k,l in loops)
                val = score(angles)
                gauge = [(theta + (j//n)*3 - (j%n)*2)%4 for j,theta in enumerate(angles)]
                assert val == score(gauge)
                norm += mass
                first += val*mass
                second += val*val*mass
            assert norm == 80**(m*n)
            mean = sum(prod(F(zs[i],20) for i in loop) for loop in loops)
            assert F(first,norm) == mean
            assert F(second,norm)-mean**2 <= len(loops)*(1+4*(n-2)**2*F(max(zs),20)**6+
                                                          4*(n-2)*F(max(zs),20)**4)
    for n in range(2,13):
        loops = rectangles(n,n)
        for r in (1,2):
            assert sum(len(set(c)&set(loops[0]))==r for c in loops) == 4*(n-2)**(3-r)
    print("8704 four-outcome edge-phase vectors and rectangle overlaps for K2,2 through K12,12 checked.")

def cold(p, gamma, gap=F(2), det=F(1), max_power=20):
    """Integer interval enclosure by scaling and squaring. Restarting at
    different temperatures preserves Hamiltonian parameters."""
    nodes = (F(1), p, F(3, 4), p/2)
    energy, hops = [], []
    for k, r in enumerate(nodes):
        s = nodes[(k+1)%4]
        energy += [gap*(r-1), det, gap*(s-1)]
        hops += [(r, (1 << k) if k%2 == 0 else 0),
                 (s, (1 << k) if k%2 == 1 else 0), (s, 0)]
    # An excitation moving along the ring fixes bits by the path,
    # except for the choice of whether a complete turn has occurred.
    matrices = []
    scale = 2**72
    for initial in range(8):
        prefix = [initial]
        for _, flip in hops:
            prefix.append(prefix[-1] ^ flip)
        assert prefix[-1] == (initial ^ 15)
        B = [[0]*24 for _ in range(24)]
        for i in range(24):
            mask = prefix[i%12] ^ (15 if i>=12 else 0)
            y = (2 - energy[i%12] + gamma*(4-2*mask.bit_count()))*scale
            assert y.denominator == 1 and y >= 0
            B[i][i] = int(y)
            c = hops[i%12][0]*scale
            assert c.denominator == 1
            B[i][(i+1)%24] = B[(i+1)%24][i] = int(c)
        assert max(map(sum,B)) <= 7*scale
        matrices.append(B)
    unit = 1<<220
    def multiply(A, B, den, up):
        cols = list(zip(*B))
        bias = den-1 if up else 0
        return [[(sum(x*y for x,y in zip(row,col))+bias)//den for col in cols] for row in A]
    def start(B, up):
        eye = [[unit*int(i==k) for k in range(24)] for i in range(24)]
        val = eye
        for k in range(38,0,-1):
            tmp = multiply(val,B,scale*16*k,up)
            val = [[a+b for a,b in zip(x,y)] for x,y in zip(eye,tmp)]
        if up:
            tail = F(7,16)**39/factorial(39)/(1-F(7,16*40))
            extra = int(tail*unit)+1
            val = [[x+extra for x in row] for row in val]
        return val
    lo = [start(B,False) for B in matrices]
    hi = [start(B,True) for B in matrices]
    out = {}
    for power in range(-4,max_power+1):
        if power >= 0:
            def ratio_part(mats, step):
                return sum(row[(i+step)%24] for a in mats for i,row in enumerate(a))
            l = F(ratio_part(lo,12),ratio_part(hi,0))
            u = F(ratio_part(hi,12),ratio_part(lo,0))
            assert 0 < l <= u and u-l < F(1,10**25)
            out[2**power] = (l,u)
        if power == max_power:
            break
        # Same divisor for every sector and both endpoints.
        div = max(max(map(max, A)) for A in hi)
        lo = [multiply(A,A,div,False) for A in lo]
        hi = [multiply(A,A,div,True) for A in hi]
    return out


def cold_check():
    print("p, transverse energy, gap, detuning, sign moment at inverse temperatures 1,16,256,4096,32768,1048576")
    for p, gam, gap, det in [
            (F(1,4), F(1,4), F(2), F(1)),
            (F(1,4), F(1,2**14), F(2), F(1)),
            (F(1,4), F(1,2**20), F(2), F(1)),
            (F(1,8), F(1,2**20), F(2), F(1))]:
        table = cold(p,gam,gap,det)
        if p == F(1,4) and gam == F(1,2**20):
            lower, upper = table[2**20]
            assert F(99521298,10**8) < lower <= upper < F(995213,10**6)
            assert table[1][1] < F(3,10**14)
        if gap == 2 and gam >= F(1,2**14):
            lo, hi = ring(p, gamma=gam)
            assert table[1][0] <= hi and lo <= table[1][1]
        print(p, gam, gap, det, *(f"{dec(table[b][0]):.9E}" for b in (1,16,256,4096,32768,1048576)))


if __name__ == '__main__':
    thermal_check()
    cold_check()
    networks()
    phase_check()
