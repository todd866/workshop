"""Rare lineage weights for every partner, including another rare reader."""
from fractions import Fraction as F
from math import comb
from verify_transfer_replacement import model
from verify_transfer_spillover import response
from verify_transfer_prevalence import types, states, events, enclosure

action = response(F(1,9))
labels = [(b,i,j) for b in types for i,j in states]


def certify(d,res):
    params = model(d,0,F(1,9))
    A,fast,L,vr,vd = params
    _,mid,delta,u = enclosure(F(1-res),0,A,fast,L)
    z = u[res]
    mean = mid(res,4)/mid(res,3)
    lower = mean-delta*(vr+abs(mean-2)*vd)
    assert lower > 1
    rows = {}
    for b,i,j in labels:
        r = F(0)
        K = dict.fromkeys(labels,F(0))
        for w,a,c,k,l in events[i,j]:
            h,cost = action(1-res,a)
            g,_ = action(b,c)
            stay = (1-d)**2*(1-(1-h)*(1-g))
            K[b,k,l] += w*stay
            for m in range(3):
                K[res,k,m] += w*(1-d-stay)*z[m]
            r += w*(F(a,2)-cost)
        assert sum(K.values()) == 1-d
        rows[b,i,j] = r,K

    # Centre the discounted iteration and restore the missing constant.
    h = dict.fromkeys(labels,0.)
    def step(v):
        return {s:d*r+sum(w*v[j] for j,w in K.items()) for s,(r,K) in rows.items()}
    for _ in range(32):
        v = step(h)
        h = {s:v[s]-v[labels[0]] for s in labels}
    constant = step(h)[labels[0]]/float(d)
    H = {s:F(round((constant+h[s])*10**13),10**13) for s in labels}
    assert 1 < min(H.values()) <= max(H.values()) < 3
    err = delta*(max(H.values())-min(H.values()))
    birth = sum(z[m]*H[res,0,m] for m in range(3))+err
    margins = []
    for s,(r,K) in rows.items():
        upper = sum(w*H[j] for j,w in K.items()) + err + d*r*birth/lower
        margins.append(1-upper/H[s])
    print("replacement, resident, relative margin",d,res,float(min(margins)))
    assert min(margins) > F(1,10**10)


def two(d,fee):
    # With two individuals every rematch restores the only possible pair.
    # State lists contributor schedule first. Last column is immediate fixation.
    matrix = []
    for s in states:
        row = [F(s == t) for t in states]+[F(0)]
        for w,a,c,i,j in events[s]:
            n = max(0,a-4)
            for k in range(n+1):
                prob = w*comb(n,k)*F(1,8)**k*F(7,8)**(n-k)
                r = F(a,2)-fee*k
                x = r/(r+F(c,2))
                row[states.index((i,j))] -= prob*(1-d)**2
                row[states.index((0,j))] -= prob*d*(1-d)*x
                row[states.index((i,0))] -= prob*d*(1-d)*(1-x)
                row[0] -= prob*d*d*2*x*(1-x)
                row[-1] += prob*(d*(1-d)*x+d*d*x*x)
        assert sum(row[:-1]) > row[-1] > 0
        matrix.append(row)
    original = [r[:] for r in matrix]
    for k in range(len(states)):
        matrix[k] = [v/matrix[k][k] for v in matrix[k]]
        for j in range(len(states)):
            if j != k:
                matrix[j] = [v-matrix[j][k]*u for v,u in zip(matrix[j],matrix[k])]
    answer = [r[-1] for r in matrix]
    assert all(sum(a*b for a,b in zip(r,answer)) == r[-1] for r in original)
    return answer


if __name__ == "__main__":
    for d in (F(1,1000),F(1,100)):
        control = two(d,F(0))
        paid = two(d,F(1,9))
        print("two readers",d, [float(paid[k]) for k in (0,4,8)])
        assert all(control[k] == F(1,2) for k in (0,4,8))
        assert all(a < b for a,b in zip(paid,control))
        for res in types:
            certify(d,res)
