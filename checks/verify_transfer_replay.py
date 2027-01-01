"""Finite reward moments and an exact lifetime bias for repeated partners."""
from itertools import product, combinations_with_replacement
from fractions import Fraction as F
from verify_transfer_masking import arrangement
from verify_transfer_horizon import events
from verify_transfer_bond import pairs

A,B = arrangement(1),arrangement(-1)
rows = {s:[(p,tuple(sorted((i,j))),F(a+b,2)) for p,a,b,i,j in events[s]] for s in pairs}


def poisson():
    # h(early,early) = 0. Remaining columns are h and stationary mean.
    M = []
    for s in pairs:
        M.append([F(s==t)-sum(p for p,k,r in rows[s] if k==t) for t in pairs[1:]]
                 +[F(1),sum(p*r for p,k,r in rows[s])])
    for k in range(6):
        pivot = next(j for j in range(k,6) if M[j][k])
        M[k],M[pivot] = M[pivot],M[k]
        M[k] = [v/M[k][k] for v in M[k]]
        for j in range(6):
            if j != k:
                M[j] = [v-M[j][k]*u for v,u in zip(M[j],M[k])]
    h = dict(zip(pairs,[F(0)]+[r[-1] for r in M[:-1]]))
    g = M[-1][-1]
    return h,g


def diff(v):
    return sum(v[s] for s in B)-sum(v[s] for s in A)


def advance(m,v):
    z = {s:sum(p*(r+m[k]) for p,k,r in row) for s,row in rows.items()}
    return z,{s:sum(p*(v[k]+(r+m[k]-z[s])**2) for p,k,r in row) for s,row in rows.items()}


h,g = poisson()
assert g == F(191,56) and diff(h) == F(25635,40432)
assert all(sum(p*(r+h[k]) for p,k,r in rows[s]) == h[s]+g for s in pairs)
noise = {s:sum(p*(r+h[k]-h[s]-g)**2 for p,k,r in row) for s,row in rows.items()}
assert min(noise.values()) > F(1,5)
m = v = dict.fromkeys(pairs,F(0))
for n in range(1,10):
    m,v = advance(m,v)
    ratio = diff(m)**2/sum(v[s] for s in A+B)
    if n == 1:
        first = ratio
    else:
        assert ratio < first
assert (diff(h)+11*(max(h.values())-min(h.values()))*F(37,64)**9)**2 < first*22*min(v.values())
m,v = advance(dict.fromkeys(pairs,F(0)),dict.fromkeys(pairs,F(0)))
menu={}
for f in product(range(3), repeat=3):
    def score(x):
        return {s:x[tuple(sorted((f[s[0]],f[s[1]])))] for s in pairs}
    def law(group):
        z=[1]
        for s in group:
            y=[0]*(len(z)+2)
            for p,k,r in rows[tuple(sorted((f[s[0]],f[s[1]])))]:
                for j,q in enumerate(z):
                    y[j+int(r)-2]+=q*int(64*p)
            z=y
        assert sum(z)==64**11
        return z
    acc=F(sum(max(a,b) for a,b in zip(law(A),law(B))),2*64**11)
    menu[f] = (acc,sum(score(m)[s] for s in A),sum(score(m)[s] for s in B),law(A),law(B))
lines={}
for f,(acc,a,b,X,Y) in menu.items():
    def value(actions):
        return sum(max(x*menu[g][1]+y*menu[g][2] for g in actions) for x,y in zip(X,Y))/(2*64**11)
    gain,actions=max((value(G),G) for G in combinations_with_replacement(menu,2))
    lines[f]=((a+b)/2,gain,actions)

    full = value(menu)
    lines[f] += (full,)


def winners(mark,j):
    rates = {f:line[0]+mark*line[j] for f,line in lines.items()}
    return {f for f,x in rates.items() if x==max(rates.values())}


earn,probe = (2,1,0),(1,0,1)
assert max(menu,key=lambda f:menu[f][0]) == probe
for j in (1,3):
    assert winners(0,j) == winners(13,j) == {earn}
    assert winners(14,j) == {probe}
    assert all(lines[probe][j] >= line[j] for line in lines.values())
    print("response column",j,lines[earn][j],lines[probe][j],float(lines[probe][j]))
assert lines[earn][1]==F(22834862823464813,2**49)
assert lines[probe][1]==F(5719954924684001,2**47)
assert lines[probe][2] == ((1,0,2),earn)
for total,(x,y) in enumerate(zip(*menu[probe][3:]),22):
    score = lambda f:x*menu[f][1]+y*menu[f][2]
    assert score((1,0,2) if total >= 41 else earn) == max(map(score,lines[probe][2]))
print("accuracy",float(menu[0,1,2][0]),float(menu[probe][0]),"first ratio",first)
print("net gain at 14",float(lines[probe][0]-lines[earn][0]+14*(lines[probe][1]-lines[earn][1])))
