"""Passive retention from independent trials on each unit above capacity."""
from fractions import Fraction as F
from itertools import product
from verify_transfer_horizon import states, events, T
from verify_transfer_precharge import equilibrium, kernel

price = F(1,9)
p = F(1,8)


def pulse(n, x):
    hold = cost = 0
    for bits in product(range(2),repeat=n):
        w = x**sum(bits)*(1-x)**(n-sum(bits))
        hold += w*any(bits)
        cost += w*sum(bits)
    return hold,cost


def first():
    pool = [sum(w/9 for s in states for w,a,b,i,j in events[s] if j == k) for k in T]
    pay = [sum(w*a/2 for w,a,b,i,j in events[0,k]) for k in T]
    outside = sum(x*y for x,y in zip(pool,pay))
    for x in [F(i,64) for i in range(65)]:
        g = h = 0
        for s in states:
            for w,a,b,i,j in events[s]:
                if a <= 4:
                    continue
                hold,cost = pulse(a-4,x)
                g += w*(hold*(pay[j]-outside)-cost*price)/9
                h += w*x*(pay[j]-outside-price)/9
        assert g == x*(56336-206352*x)/(1152*36864)
        assert h == -2560*x/(1152*36864)


def resident():
    z = [F(round(x*10**12),10**12) for x in equilibrium(F(1,4))[:2]]
    z.append(1-sum(z))
    rows = {s:kernel(*s,F(1,4)) for s in states}
    L = 2*max(abs(rows[s][k]-rows[t][k]) for s in states for t in states for k in T)
    assert L < 1 and min(z) > 0
    dz = max(abs(sum(z[i]*z[j]*rows[i,j][k] for i,j in states)-z[k]) for k in T)/(1-L)
    assert dz < F(1,10**10)
    return z,dz


def rate(z,dz,x,blind,c):
    actions = {a:pulse(min(1 if blind else 2,max(0,a-4)),x) for a in range(2,7)}
    def step(h):
        fresh = [sum(z[j]*h[i,j] for j in T) for i in T]
        def value(a,i,j):
            hold,cost = actions[a]
            return F(a,2)-c*cost+hold*h[i,j]+(1-hold)*fresh[i]
        return {s:sum(w*value(a,i,j) for w,a,b,i,j in events[s]) for s in states}
    h = dict.fromkeys(states,0.)
    for _ in range(30):
        v = step(h)
        h = {s:v[s]-v[0,0] for s in states}
    h = {s:F(round(h[s]*10**12),10**12) for s in states}
    v = step(h)
    d = [v[s]-h[s] for s in states]
    err = dz*(max(h.values())-min(h.values()))
    return min(d)-err,max(d)+err


if __name__ == "__main__":
    first()
    z,dz = resident()
    base = rate(z,dz,0,False,0)
    for c in [price,F(11,100),F(12,100)]:
        for x,blind in [(p,False),(p,True),(1,False)]:
            lo,hi = rate(z,dz,x,blind,c)
            if x == p and not blind and c <= price:
                assert lo-base[1] > F(2,10**6)
            else:
                assert hi-base[0] < -F(6,10**5)
            print(c,x,blind,float(lo-base[1]),float(hi-base[0]))
