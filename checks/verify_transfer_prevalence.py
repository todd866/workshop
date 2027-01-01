"""Certify stationary private advantage across all released-pool mixtures."""
from fractions import Fraction as F
from itertools import product
from verify_transfer_horizon import states, events, T

types = range(2)
fee = F(189, 2000)


def threshold(t,a):
    pay = int(a >= 6-t)
    return pay,fee*pay


def lifetime(t, b, action=threshold, death=F(0), newborn=0):
    # Solve for exit timing, expected length and cumulative net receipts.
    rows = []
    for s in states:
        row = [F(s == r) for r in states] + [F(0)]*3 + [F(1), F(0)]
        for p, a, d, i, j in events[s]:
            hold,charge = action(t,a)
            other,_ = action(b,d)
            stay = (1-death)**2*(1-(1-hold)*(1-other))
            row[states.index((i,j))] -= p*stay
            row[9+i] += p*(1-death-stay)
            row[9+newborn] += p*death
            row[-1] += p*(F(a,2)-charge)
        rows.append(row)
    for k in range(9):
        v = rows[k][k]
        rows[k] = [x/v for x in rows[k]]
        for l in range(9):
            if l != k:
                rows[l] = [x-rows[l][k]*y for x,y in zip(rows[l],rows[k])]
    for row in rows:
        assert min(row[9:]) >= 0 and sum(row[9:12]) == 1 and row[-2] >= 1
    return {s:r[9:] for s,r in zip(states,rows)}


A = {(t,b):lifetime(t,b) for t,b in product(types,repeat=2)}


def variation(f):
    return sum(max(abs(f(t,b,i,j)-f(t,b,k,l))
                   for t,b in A for i,j in states for k,l in states
                   if (i,j)[axis] == (k,l)[axis]) for axis in range(2))


def contraction(A):
    return sum(max(abs(a[i,j][m]-a[k,l][m]) for a in A.values() for m in T
            for i,j in states for k,l in states if (i,j)[axis] == (k,l)[axis])
        for axis in range(2))


L = contraction(A)
if __name__ == "__main__":
    print("L",float(L))
assert L < 1
fast = {key:{s:list(map(float,row)) for s,row in a.items()} for key,a in A.items()}
VR = variation(lambda t,b,i,j:A[t,b][i,j][4]-2*A[t,b][i,j][3])
VD = variation(lambda t,b,i,j:A[t,b][i,j][3])


def average(M,u,t,b,k):
    return sum(u[t][i]*u[b][j]*M[t,b][i,j][k] for i,j in states)


def enclosure(q,r,A,fast,L):
    x = [[1.,0.,0.]]*2
    for _ in range(16):
        x = [[sum(p*average(fast,x,t,b,k) for b,p in enumerate((float(q),1-float(q))))
              for k in T] for t in types]
    u = []
    for row in x:
        a,b = [F(round(y*10**10),10**10) for y in row[:2]]
        u.append([a,b,1-a-b])
        assert min(u[-1]) >= 0
    m = {(t,b,k):average(A,u,t,b,k) for t,b in A for k in range(5)}
    def mid(t,k):
        return q*m[t,0,k]+(1-q)*m[t,1,k]
    delta = max(abs(mid(t,k)-u[t][k])+r*abs(m[t,0,k]-m[t,1,k])
                for t in types for k in T)/(1-L)
    return m,mid,delta,u


def certificate(q,r):
    m,mid,delta,_ = enclosure(q,r,A,fast,L)
    c = sum(mid(t,4)/mid(t,3) for t in types)/2
    margins = []
    for t in types:
        slope = m[t,0,4]-m[t,1,4]-c*(m[t,0,3]-m[t,1,3])
        margins.append((1-2*t)*(mid(t,4)-c*mid(t,3))
                       -r*abs(slope)-delta*(VR+abs(c-2)*VD))
    return min(margins)


if __name__ == "__main__":
    # Entire closed interval, including rare-type limits.
    pending = [(F(1,2), F(1,2))]
    accepted = []
    while pending:
        q,r = pending.pop()
        margin = certificate(q,r)
        if margin > F(1,100000):
            accepted.append((r,margin))
        else:
            assert r > F(1,65536)
            pending.extend([(q-r/2,r/2),(q+r/2,r/2)])
    assert 2*sum(r for r,_ in accepted) == 1
    print("intervals, minimum surplus margin",len(accepted),float(min(v for _,v in accepted)))
