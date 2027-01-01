"""Exact finite-founder accounting with population-dependent source costs."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, isqrt

H = Q(3,4)
factor = Q(999,1000)/(1+Q(12,1000)*Q(729,1000))
rates = (Q(8,7)*factor,Q(6,7)*factor)


def family(i,keep,f):
    slot = keep*rates[i]/(2*H)
    assert 0<=slot<=1
    p = (1-slot,slot*Q(1729,2000),slot*Q(271,2000))
    if i:
        p = p[0],p[2],p[1]
    out = defaultdict(Q)
    out[0,0] = 1-f
    for j,x in enumerate(p):
        for k,y in enumerate(p):
            out[int(j==1)+int(k==1),int(j==2)+int(k==2)] += f*x*y
    return out


def transition(a,b,rule,c):
    n = a+b
    K = rule(n)
    keep = 1-c*K/n
    out = defaultdict(Q)
    for j in range(K+1):
        states = {(0,0):Q(comb(K,j)*3**j,4**K)}
        for i,num in enumerate((a,b)):
            dist = family(i,keep,Q(j,K))
            for _ in range(num):
                nxt = defaultdict(Q)
                for (x,y),v in states.items():
                    for (dx,dy),w in dist.items():
                        nxt[x+dx,y+dy] += v*w
                states = nxt
        for key,v in states.items():
            out[key] += v
    assert sum(out.values())==1
    assert sum((x+y)*v for (x,y),v in out.items())==keep*(a*rates[0]+b*rates[1])
    for i in range(2):
        mean = sum(key[i]*v for key,v in out.items())
        var = sum(key[i]**2*v for key,v in out.items())-mean**2
        assert var<=n+Q(4*n*n,3*K)
    return out


def check():
    for rule in (lambda n:1,isqrt,lambda n:n):
        states = {(1,0):Q(1,2),(0,1):Q(1,2)}
        kernel = {}
        for _ in range(4):
            nxt = defaultdict(Q)
            for (a,b),mass in states.items():
                if (a,b) not in kernel:
                    kernel[a,b] = transition(a,b,rule,Q(1,4))
                for (x,y),v in kernel[a,b].items():
                    if x+y:
                        nxt[x,y] += H*mass*v
                        nxt[y,x] += (1-H)*mass*v
            states = nxt
        print(rule(4),len(kernel),float(sum(states.values())))


if __name__ == "__main__":
    check()
