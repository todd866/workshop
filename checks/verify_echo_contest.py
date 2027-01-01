"""Exact finite difference solver and matched-cost local competition."""
from fractions import Fraction as Q
from math import comb, exp
from verify_echo_order import P, pattern


def solve(source, right):
    # Zero left boundary. First integrate with slope zero, then fit the slope.
    y = [Q(0),Q(0)]
    for s in source:
        y.append(2*y[-1]-y[-2]-2*s)
    delta = (right-y[-1])/(len(y)-1)
    return [v+i*delta for i,v in enumerate(y)]


def check(m):
    n,r,t = 169*m+1,39*m,30*m
    l = n-r
    assert 0 < r-t and r+1+t < n
    win = solve([Q(0)]*(l-1),1)
    time = solve([Q(1)]*(l-1),0)
    joint = solve(win[1:-1],0)
    assert P*time[1] == t and joint[1]/win[1] == Q(l*l-1,3)
    q = P*win[1]
    assert q == Q(3,10*n+3)
    # Same lower barrier as the long contest, with a hard deadline.
    paths = {1:1}
    work = Q(0)
    for j in range(t):
        work += P*Q(2**j-paths.get(0,0),2**j)
        nxt = {0:2*paths.get(0,0)}
        for x,count in paths.items():
            if x:
                for y in (x-1,x+1):
                    nxt[y] = nxt.get(y,0)+count
        paths = nxt
    assert sum(paths.values()) == 2**t and max(paths) < l
    assert sum(i*w for i,w in paths.items()) == 2**t
    assert work < t
    if m in (1,12):
        print(n, 'capped exchanges',float(work),'uncapped mean',t)
    short = [(r+b+2*j-t,w*Q(comb(t,j),2**t))
             for b,w in enumerate((1-P,P)) for j in range(t+1)]
    long = [(r,1-q),(n,q)]
    for law in (short,long):
        assert sum(w for i,w in law) == 1
        for a,b in ((1,0),(0,1),(2,0),(1,1),(0,2)):
            assert sum(w*pattern(n,i,a,b) for i,w in law) == P**a*(1-P)**b
    assert sum(w for i,w in short if i == n) == 0
    assert sum(w*pattern(n,i,3,0) for i,w in long) > sum(w*pattern(n,i,3,0) for i,w in short)


if __name__ == '__main__':
    for m in range(1,13):
        check(m)
    n,t = 169*44000+1,250000000
    loss, intact = 5*t*exp(-n/270400), exp(-3*t/(10*n+3))
    print(n,t,loss,intact)
    assert loss < 0.002 and intact < 0.00005
