"""Finite and algebraic controls for KIT_FLEX.md. Python 3.10+, stdlib."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("run without -O")

# The layer positions are output counts, 0 through cap. Remaining inputs
# carry q labels, outputs p and paired layers r. Every edge has weight one
# before bounded modulation. Enumerate the complete microscopic graph.
def micro(cap=2):
    def words(m, n):
        return product(range(m), repeat=n)
    states = set()
    for x, y in product(range(cap+1), repeat=2):
        for ax, by, joint in product(words(5, x), words(2, cap-y), words(8, min(x, y))):
            states.add((x, y, ax, by, joint))

    def neighbors(s):
        x, y, ax, by, joint = s
        if x < cap:
            for a, k in product(range(5), words(8, int(x < y))):
                yield (x+1, y, ax+(a,), by, joint+k)
        if x:
            yield (x-1, y, ax[:-1], by, joint[:min(x-1, y)])
        if y < cap:
            for k in words(8, int(y < x)):
                yield (x, y+1, ax, by[:-1], joint+k)
        if y:
            for b in range(2):
                yield (x, y-1, ax, by+(b,), joint[:min(x, y-1)])

    graph = {s: set(neighbors(s)) for s in states}
    edges = 0
    for s, adj in graph.items():
        x, y = s[:2]
        deg = ((x < cap)*(40 if x < y else 5) + (x > 0)
               + (y < cap)*(8 if y < x else 1) + 2*(y > 0))
        assert len(adj) == deg and all(s in graph[u] for u in adj)
        edges += deg
    print("full microstates, undirected edges", len(states), edges//2)
    return len(states), edges//2


def excursion(p, q, t, u, r, k=None, l=None):
    # k,l are the positive and negative gap caps; None means unlimited.
    a, b, d, e = p+u, q+r*t, t+q, u+r*p
    assert a < b and d < e
    def series(z, m):
        return (1 if m is None else 1-z**m)/(1-z)
    x = a*series(Q(a, b), k)
    y = d*series(Q(d, e), l)
    return Q(r*p*t-q*u, 2)*(x/(a*b)+y/(d*e))/(x+y)


def rates():
    tested = wins = ties = losses = 0
    for p,q,t,u,r in product(range(1, 10), repeat=5):
        a, b, d, e = p+u, q+r*t, t+q, u+r*p
        if a >= b or d >= e:
            continue
        m = r*p*t-q*u
        soft = excursion(p,q,t,u,r)
        hard = excursion(p,q,t,u,r,1,1)
        assert soft == Q((p+t)*m, 2*((p+t)*m+(q+u)*((r+1)*p*t+p*q+t*u)))
        assert hard == Q(m*(b+e), 2*(a+d)*b*e)
        sign = m*(a*e-d*b)*(d*e-a*b)
        assert (soft > hard)-(soft < hard) == (sign > 0)-(sign < 0)
        if p == t and q == u:
            assert soft == hard
        tested += 1
        if m > 0:
            wins += soft > hard
            ties += soft == hard
            losses += soft < hard
    print("locked tuples, positive soft wins/ties/losses", tested, wins, ties, losses)
    assert (tested,wins,ties,losses) == (42140,21032,1206,16098)
    args = (5,1,1,2,8)
    V = [excursion(*args,k,k) for k in range(1, 51)]
    assert V[0] == Q(323,1134) and all(i < j for i,j in zip(V,V[1:]))
    s = excursion(*args)
    assert V[-1] < s == Q(19,64) < excursion(*args, None, 1)
    print("hard, flexible, asymmetric", V[0], s, excursion(*args,None,1))
    assert s-Q(4,9)+(s+Q(1,9))/2 == Q(65,1152)
    assert s-Q(4,9)+(s+Q(1,9))/3 == -Q(5,432)


# Adversarial feedback with no requirement that the forward and backward
# factors match. Extremising a ratio of affine functions needs only the
# vertices of the box (one variable at a time). All bounds round outward.
scale = 10**14
steps = (1,-1,-1,1)


@lru_cache(None)
def rows(mode, sign, contrast):
    p = 40 if sign < 0 and mode != "separate" else 5
    t = 8 if sign > 0 and mode != "separate" else 1
    ret = set()
    for corner in product((1000-contrast, 1000+contrast), repeat=4):
        w = tuple(a*b if mode != "hard" or sign*step <= 0 else 0
                  for a,b,step in zip((p,1,t,2),corner,steps))
        ret.add((*w,sum(w)))
    return tuple(ret)


def lower(mode, N, x, y, contrast):
    V = {d:0 for d in range(-N,N+1)}
    out = {}
    for k in range(1,N+1):
        R = min(N-k, 1) if mode == "hard" else N-k
        W = {}
        for d in range(-R,R+1):
            rise, fall = V.get(d+1,0), V.get(d-1,0)
            h,i,j,l = rise+x*scale, fall-x*scale, fall+y*scale, rise-y*scale
            W[d] = min((a*h+b*i+c*j+e*l)//z for a,b,c,e,z in
                       rows(mode, (d>0)-(d<0), contrast))
        V = W
        if k%2 == 0:
            out[k] = Q(V[0],scale*k)
    return out


def early(N, contrast):
    def bounds(mode,x,y):
        lo = lower(mode,N,x,y,contrast)
        hi = lower(mode,N,-x,-y,contrast)
        return {k:(lo[k],-hi[k]) for k in lo}
    soft, indep, hard = "soft","separate","hard"
    X, Y = bounds(soft,1,0), bounds(soft,0,1)
    H = bounds(hard,1,0)
    A, B = bounds(indep,1,0), bounds(indep,0,1)
    # Hard has the same receipt for either site after an even number of moves.
    margins = {}
    for f in (2,3):
        S,I = bounds(soft,f,1), bounds(indep,f,1)
        margins[f] = {k:((S[k][0]-I[k][1])/f, (S[k][1]-I[k][0])/f) for k in S}
    ok = []
    for k in X:
        if (X[k][1] < A[k][0] and B[k][1] < 0 < Y[k][0]
                and H[k][1] < min(X[k][0],Y[k][0])
                and margins[2][k][0] > 0 > margins[3][k][1]):
            ok.append(k)
        if k in (2,4,8,16,32,64,128,N):
            print("contrast", contrast, "n", k, "soft x,y, hard, margin2,3",
                  *(tuple(round(float(z),7) for z in c[k])
                    for c in (X,Y,H,margins[2],margins[3])))
    print("all ranking signs", len(ok), ok[:4], ok[-2:])
    if contrast == 0:
        assert H[2][0] <= Q(323,1134) <= H[2][1]
        assert X[2][0] > H[2][1] and Y[2][1] < H[2][0]
    yes = [k for k in X if margins[3][k][0] > 0]
    no = [k for k in X if margins[3][k][1] < 0]
    print("three founders positive through, negative from", max(yes), min(no))
    assert yes == list(range(2,max(yes)+1,2))
    assert no == list(range(min(no),N+1,2))
    assert 32 in yes and 64 in no
    assert (max(yes),min(no),min(ok)) == ((38,40,188) if contrast == 0 else (34,46,198))
    assert Q(66,100000) < margins[3][32][0] <= margins[3][32][1] < Q(281,100000)
    assert -Q(464,100000) < margins[3][64][0] <= margins[3][64][1] < -Q(250,100000)
    assert all(margins[2][k][0] > 0 and X[k][1]<A[k][0] and B[k][1]<0<Y[k][0]
               and X[k][0]>H[k][1] for k in X)
    assert ok and ok == list(range(min(ok),N+1,2))
    assert N >= 400
    return ok


if __name__ == "__main__":
    # Error allowances at the analytic handover to the finite check.
    err = Q(1,512) + Q(83*14,128*3*400) + Q(1,400)
    assert err < Q(19,64)-Q(323,1134)
    assert Q(3,2)*err < Q(65,1152)
    assert Q(4,3)*(Q(1,512)+Q(1,400))+Q(14,18*400) < Q(5,432)
    assert micro() == (2247,6486)
    rates()
    early(400, 0)
    early(400, 1)
