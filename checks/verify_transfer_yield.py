"""Exact enclosure of stationary capture. Floats only suggest trial shares."""
from fractions import Fraction as F
from verify_transfer_precharge import T, kernel, paths, intake


def capture(f, i, j):
    return sum(f**sum(a)*(1-f)**(3-sum(a))*sum(intake(i,j,a))/2 for a in paths)


def optimum(p):
    z = 10+6*p
    return [(4+p-p*p)/z, (1+p)*(3+p)/z, (3+p)/z]


def advantage(f, y):
    e, m, l = y
    p = 1-2*f
    return f*(3*e*m+(3+p)*e*l+(2+p)*m*l-p*(e+l))


def update(rows, y):
    return [sum(y[i]*y[j]*rows[i,j][t] for i,j in rows) for t in T]


def enclose(f, radius=F(0)):
    rows = {(i,j): kernel(i,j,f) for i in T for j in T}
    approx = {ij: list(map(float,row)) for ij,row in rows.items()}
    x = [1.,0.,0.]
    for _ in range(32):
        x = update(approx, x)
        x = [z/sum(x) for z in x]
    e,m = [F(round(z*10**12), 10**12) for z in x[:2]]
    y = [e,m,1-e-m]
    assert min(y) >= 0 and sum(y) == 1
    residual = sum(abs(a-b) for a,b in zip(y,update(rows,y)))/2
    bound = (32*residual+132*radius)/3
    gain = advantage(f,y)
    return gain-bound, gain+bound


def cover(lo, hi):
    a,b = enclose((lo+hi)/2,(hi-lo)/2)
    if a > 0:
        return 1, a
    assert b > 0 and hi-lo > F(1,10**8)
    n,x = cover(lo,(lo+hi)/2)
    m,y = cover((lo+hi)/2,hi)
    return n+m, min(x,y)


if __name__ == "__main__":
    for n in range(51):
        f = F(n,100)
        p = 1-2*f
        g = {(i,j):capture(f,i,j) for i in T for j in T}
        assert max(g.values()) == g[0,1] == g[0,2] == 4-f*(1-f)
        assert max(g[i,i] for i in T) == 4-2*f
        best = optimum(p)
        assert min(best) > 0 and sum(best) == 1
        for a in range(11):
            for b in range(11-a):
                y = [F(t,10) for t in (a,b,10-a-b)]
                ring = [0]*(2*a)+[1]*(2*b)+[2]*(20-2*a-2*b)
                paired = sum(g[ring[t],ring[t+10]] for t in range(10))/10
                observed = sum(y[i]*y[j]*g[i,j] for i,j in g)
                saved = sum(w*min(z,1-z)**2 for w,z in zip([2,1,1+p],y))
                assert paired-observed == f*saved
                u,v,w = [r-s for r,s in zip(y,best)]
                assert observed == 4-2*f+advantage(f,y)
                assert advantage(f,best)-advantage(f,y) == f*(2*u*u+v*v+(1+p)*w*w)
    print("3366 capture and regret checks")
    for order in (1,2,3,4,7,13,64):
        p = F(9,10)**order
        f = (1-p)/2
        a,b = enclose(f)
        assert b-a < F(1,10**8)
        assert b < 0 if order <= 3 else a > 0
        base = 4-2*f
        print(order, *(round(float(z),8) for z in
              (base, base+a, base+advantage(f,optimum(p)), 4-f*(1-f))))
    count, margin = cover((1-F(9,10)**4)/2, F(1,2))
    print(count, "intervals, minimum certified margin", float(margin))
