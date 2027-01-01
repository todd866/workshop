"""Vacuum norm of independently averaged free scalar update comparison."""
import numpy as np


def evaluate(L, widths, sigma):
    grid = np.arange(-L,L+1,dtype=float)
    Ts,counts = np.unique(1+grid[:,None]**2+grid**2,return_counts=True)
    result = np.zeros(len(widths)+1)
    for i,j in [(1,2),(1,-2)]:
        k = grid[abs(grid+i+j)<=L][:,None]
        l = k+i+j
        for start in range(0,len(Ts),512):
            T = Ts[start:start+512]
            weights = counts[start:start+512]
            def freq(p):
                return np.sqrt(p*p+T)
            def path(r,s):
                m = k+s
                a,b,c = freq(l),freq(m),freq(k)
                A = (a*b+l*m+T)/(4*np.sqrt(a*b))
                B = -T*s*s/(4*np.sqrt(b*c)*(b*c+m*k+T))
                n = k+r
                d = freq(n)
                C = (d*c+n*k+T)/(4*np.sqrt(d*c))
                D = -T*s*s/(4*np.sqrt(a*d)*(a*d+l*n+T))
                return [(A*B*(abs(m)<=L), (a-b)**2, (b+c)**2),
                        (C*D*(abs(n)<=L), (c-d)**2, (a+d)**2)]
            plus,minus = path(i,j),path(j,i)
            a,b = freq(l),freq(k)
            target = (i-j)*(l*b-k*a)/(8*np.sqrt(a*b))
            if i==1 and j==2:
                assert np.max(abs(sum(t[0] for t in plus)-sum(t[0] for t in minus)-target))<1e-11
            if j==-2:
                floor = np.maximum(0,abs(target[-1])-sum(abs(p[0][-1]) for p in plus+minus))
                result[-1] += 2*(floor**2*weights).sum()
            for idx,(x,y,z) in enumerate(widths):
                def weighted(paths,u,v):
                    def kernel(arg,idx):
                        a = np.exp(-.5*sigma*sigma*arg)
                        return [a, .25*a+.75*a**4, a**4][idx]
                    return sum(c*kernel(d,u)*kernel(e,v) for c,d,e in paths)
                amp = weighted(plus,x,y)-weighted(minus,y,x)-target*np.exp(-.5*z*z*(a+b)**2)
                # Two signs of total momentum cancel the double pair count.
                result[idx] += (amp**2*weights).sum()
    return np.sqrt(result)


import math
from itertools import product
def direct(L):
    s = math.sqrt(math.log(L))/L
    sums = [0.,0.]
    for i,j in [(1,2),(1,-2)]:
        for k,u,v in product(range(-L,L+1), repeat=3):
            l = k+i+j
            if abs(l)>L: continue
            w=lambda t: math.sqrt(t*t+1+u*u+v*v)
            def kernel(gap,slot):
                f = math.exp(-.5*s*s*gap*gap)
                return [f,(f+3*f**4)/4,f**4][slot]
            def block(a,b,sign,slot):
                z=w(a)*w(b)
                return (a*b+1+u*u+v*v+sign*z)/(4*math.sqrt(z))*kernel(w(a)-sign*w(b),slot)
            for slot in (0,1):
                z = -(i-j)*(l*w(k)-k*w(l))/(8*math.sqrt(w(k)*w(l)))*kernel(w(k)+w(l),2)
                for m,f in [(k+j,slot),(k+i,1-slot)]:
                    if abs(m)>L: continue
                    z += (1 if f==slot else -1)*(block(l,m,1,f)*block(m,k,-1,1-f)-block(l,m,-1,f)*block(m,k,1,1-f))
                sums[slot]+=z*z
    return [math.sqrt(n) for n in sums]

print("L compressed swapped retained_lower_bound bound/L")
for L in [8,16,32,64,96,128]:
    s = np.sqrt(np.log(L))/L
    a,b,c = evaluate(L,[(0,1,2*s),(1,0,2*s)],s)
    print(L,*(f"{v:.7g}" for v in (a,b,c,c/L)))
    if L==8:
        np.testing.assert_allclose([a,b],direct(L),rtol=1e-10)
    assert c/L > .05
    if L>=32:
        assert a < prev[0] and b > prev[1]
    prev = a,b
