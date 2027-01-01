"""Bound almost-sure log growth using every recent environmental history."""
from fractions import Fraction as Q
from math import comb

SCALE = 10**10


def log_bounds(d,n):
    # x = (1+z/7)/1.01 for z=d/n. t=(x-1)/(x+1).
    assert -n<=d<=n and n>0
    a,b = 100*d-7*n,100*d+1407*n
    assert 10*abs(a)<=b
    # log x = 2(t+t^3/3+t^5/5+...). Tail < 3e-8 for |t|<=1/10.
    approx = 2*SCALE*a*(15*b**4+5*a*a*b*b+3*a**4)//(15*b**5)
    return approx-300,approx+301


def sums(depth):
    lo,hi,count = ([0]*(depth+1) for _ in range(3))

    def visit(k,j,a,b,c,d):
        if k==depth:
            x,y = log_bounds(a,b),log_bounds(c,d)
            lo[j] += min(x[0],y[0])
            hi[j] += max(x[1],y[1])
            count[j] += 1
            return
        for sign in (-1,1):
            visit(k+1,j+(sign==1),sign*729*(7*a+b),1000*(7*b+a),
                  sign*729*(7*c+d),1000*(7*d+c))

    visit(0,0,-1,1,1,1)
    assert count==[comb(depth,j) for j in range(depth+1)]
    return lo,hi


def check():
    depth = 19
    lo,hi = sums(depth)
    for row in (lo,hi):
        coeff = [Q(x,comb(depth,j)) for j,x in enumerate(row)]
        assert all(b>a for a,b in zip(coeff,coeff[1:]))
    s,q,c = Q(1,7),Q(729,1000),Q(1,100)
    cut = (1+c*(1+c)/(q*(s*s+c)))/2
    assert cut==Q(158111,217242)
    print("mean cutoff",cut,float(cut))
    for i in (720,730,735,736,737,738,739,740,741,742,743,744,745,750):
        p = Q(i,1000)
        weights = [p**j*(1-p)**(depth-j) for j in range(depth+1)]
        lower,upper = [sum(x*w for x,w in zip(row,weights))/SCALE for row in (lo,hi)]
        assert lower<upper
        if i<=735:
            assert upper<0
        if i>=742:
            assert lower>0
        print(i,float(lower),float(upper))


if __name__ == "__main__":
    check()
