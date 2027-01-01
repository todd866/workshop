"""Uniform contraction in pair space with neutral replacement by type."""
from fractions import Fraction as F
from itertools import product, combinations
from verify_transfer_spillover import response
from verify_transfer_prevalence import types, states, events

act = response(F(1,9))


def row(t,b,s):
    loose = [F(0)]*3
    hold = F(0)
    gain = F(0)
    for w,a,d,i,j in events[s]:
        h,cost = act(t,a)
        g,_ = act(b,d)
        k = 1-(1-h)*(1-g)
        loose[i] += w*(1-k)
        hold += w*k
        gain += w*(F(a,2)-cost)
    return loose,hold,gain


rows = {(t,b,s):row(t,b,s) for t,b in product(types,repeat=2) for s in states}
ret = max(h for l,h,g in rows.values())
mx = F(0)
for t in types:
    for (l,h,g),(v,k,r) in combinations([rows[t,b,s] for b in types for s in states],2):
        mx = max(mx,sum(abs(x-y) for x,y in zip(l,v))+abs(h-k)/2)
assert ret == F(255,4096) and mx == F(9,16)
assert ret+mx < F(5,8)
assert all(F(27,16) <= g <= F(63,32) for l,h,g in rows.values())

# With no surviving contact, each focal survivor simply recharges.
for t in types:
    free = [[sum(w for w,a,d,i,j in events[s] if i == k) for k in range(3)]
            for s in states]
    assert max(sum(abs(x-y) for x,y in zip(v,l))
               for v,l in combinations(free,2)) <= F(9,16)

# Add symmetric off-diagonal entries and subtract the same endpoint mass.
swap = dict.fromkeys(states,0)
for (i,j),n in [((0,1),3),((0,2),-7),((1,2),5)]:
    swap[i,j] += n
    swap[j,i] += n
    swap[i,i] -= n
    swap[j,j] -= n
assert all(sum(swap[i,j] for j in range(3)) == 0 for i in range(3))
for k in range(3):
    assert sum(swap[s]*rows[1,1,s][0][k] for s in states) == 0
assert sum(swap[s]*rows[1,1,s][1] for s in states) == 0
assert sum(swap[s]*rows[1,1,s][2] for s in states) == -F(3,8)
print("retention, rematching, total",ret,mx,ret+mx)
print("nonpayer pairing change",swap,"return change per scale",-F(3,8))

# Independent one-step check in a uniform mixture. The paper applies the
# same perturbation to the true mixed equilibrium, without rounding it.
def apply(change,death):
    mass = {(t,b,s):F(1,36)+(change*swap[s] if t == b == 1 else 0)
            for t,b,s in rows}
    assert sum(mass.values()) == 1 and min(mass.values()) > 0
    pool = {(t,i):F(0) for t in types for i in range(3)}
    held = dict.fromkeys(rows,F(0))
    net = [F(0),F(0)]
    for (t,b,s),z in mass.items():
        for w,a,d,i,j in events[s]:
            h,cost = act(t,a)
            g,_ = act(b,d)
            k = (1-death)**2*(1-(1-h)*(1-g))
            held[t,b,(i,j)] += z*w*k
            pool[t,i] += z*w*(1-death-k)
            net[t] += z*w*(F(a,2)-cost)
    assert sum(pool.values())+sum(held.values())+death == 1
    return pool,held,net


for death in (F(1,1000),F(1,100)):
    pool,held,net = apply(0,death)
    for change in (F(-1,1000),F(1,1000)):
        u,h,r = apply(change,death)
        assert u == pool and h == held and r[0] == net[0]
        assert r[1] == net[1]-change*F(3,8)
        assert (r[0]/sum(r)-net[0]/sum(net))*change > 0
print("four perturbed one-step checks passed")
