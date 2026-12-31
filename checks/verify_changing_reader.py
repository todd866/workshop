"""Exact stationary comparison of reflecting three-state counters."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from verify_three_observations import counts

a,b = counts(0),counts(468)
groups = Counter((a[w],b[w]) for w in a)
D = sum(a.values())
assert D == sum(b.values()) == 57122
assert groups == {(3913,3445):2,(3354,3822):8,(3744,3276):6}


def rates(assignment):
    return tuple(sum(k[i]*m[j] for k,m in zip(assignment,sorted(groups)))
                 for j in range(2) for i in range(2))


def solve(r, flip, den, raw=False, moves=False, edits=False):
    # Invert the symmetric environment transition. With bottom L, top H,
    # (up+down)L + down H + z(L-L') = down, and similarly at the top.
    # z = D*flip/(den-2*flip). Clear denominators before elimination.
    x,y,u,v = r
    n = den-2*flip
    z = D*flip
    assert n>0 and min(r)>0
    rows = [[n*(x+y)+z,n*y,-z,0,n*y],
            [n*x,n*(x+y)+z,0,-z,n*x],
            [-z,0,n*(u+v)+z,n*v,n*v],
            [0,-z,n*u,n*(u+v)+z,n*u]]
    # Fraction-free Gauss-Jordan elimination with exact divisions.
    last = 1
    for i in range(4):
        pivot = rows[i][i]
        assert pivot>0
        for j in range(4):
            if j==i:
                continue
            line = [pivot*s-rows[j][i]*t for s,t in zip(rows[j],rows[i])]
            assert all(k%last==0 for k in line)
            rows[j] = [k//last for k in line]
        last = pivot
    l,h,m,k = [row[-1] for row in rows]
    p,q = (l,last-l-h,h),(m,last-m-k,k)
    assert min(*p,*q)>=0
    def step(w,s,t):
        i,j,k = w
        return (i*(D-s)+j*t,i*s+j*(D-s-t)+k*t,j*s+k*(D-t))
    after = step(p,x,y),step(q,u,v)
    for i,w in enumerate((p,q)):
        assert all(w[j]*D*den == (den-flip)*after[i][j]+flip*after[1-i][j]
                   for j in range(3))
    # Against majority, switch split guesses or unanimous guesses where useful.
    gain = sum(max(0,1170*i-1638*j)+max(0,377*j-559*i) for i,j in zip(p,q))
    if moves or edits:
        # Only actual changes cost. Outward attempts at the ends hold.
        up = x*(last-h)+u*(last-k)
        down = y*(last-l)+v*(last-m)
        assert up == down
        if edits:
            return p,q,last,F(up+down,2*last*D)
        return F(gain,last*4394),F(up+down,2*last*D)
    if raw:
        assert n==1
        return [v for i,j in zip(p,q) for v in (1170*i-1638*j,377*j-559*i)]
    return F(gain,last*4394),F(1170*h-1638*k,last*4394)


def choices(n):
    return [(i,j) for i in range(n+1) for j in range(n-i+1)]


policies = list(product(*(choices(groups[g]) for g in sorted(groups))))
assert len(policies)==7560
# Omit one-direction counters (absorbing) and identify reflected chains.
pool = [rates(c) for c in policies if min(rates(c))>0 and c<=tuple((j,i) for i,j in c)]
old = (3744,10062,3276,11466)
assert old in pool
if __name__ == '__main__':
    print('active orientations',len(pool))
    for n in (0,1,5,10,20,30,40,50,100,250,490):
        best,r = max((solve(t,n,1000)[0],t) for t in pool)
        print(n, float(solve(old,n,1000)[1]),float(best),r)

    # Each determinant has degree at most two in z, as the added matrix
    # has only two independent rows. At flip=i and den=1+2*i, z=i*D.
    # Evaluate twice the numerator polynomial in t=z/D.
    def polys(r):
        for a,b,c in zip(*(solve(r,i,1+2*i,True) for i in range(3))):
            yield c-2*b+a,4*b-3*a-c,2*a

    def sign(poly, f, d):
        a,b,c = poly
        n = d-2*f
        return a*f*f + b*f*n + c*n*n

    grid = 10**9
    def bracket(r):
        lo,hi = 0,grid//2-1
        ps = list(polys(r))
        while hi-lo>1:
            mid = (lo+hi)//2
            if max(sign(p,mid,grid) for p in ps)>0:
                lo = mid
            else:
                hi = mid
        assert solve(r,lo,grid)[1]>0 and solve(r,hi,grid)[0]==0
        return lo,hi

    best = (3744,26832,3276,30576)
    assert best in pool and len(pool)==3611
    lo,hi = bracket(best)
    print('brackets per billion',bracket(old),(lo,hi))
    # A single witness throughout [0,lo]. For the upper bound each
    # comparison has a nonpositive value, derivative and curvature at hi.
    a,b,c = list(polys(best))[4]
    assert a<0 and c>0 and sign((a,b,c),lo,grid)>0
    for r in pool:
        for a,b,c in polys(r):
            assert a<=0 and 2*a*hi+b*(grid-2*hi)<=0
            assert sign((a,b,c),hi,grid)<=0
