"""Exact average reward certificates for a receiver sharing one reserve."""
from verify_transfer_memory_carry import F, events, gross

cap = 12
income = {z:sum(w for (_,s),w in events.items() if s//12 == z)
          for z in (0,2,5,12)}
assert sum(income.values()) == 1 and min(income.values()) > 0
states = [(on,b) for on in (False,True) for b in range(cap+1)]
n = len(states)


def solve(a):
    # Exact elimination of the anchored policy equations.
    for i in range(n):
        k = next(j for j in range(i,n) if a[j][i])
        a[i],a[k] = a[k],a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    assert all(isinstance(row[-1],F) for row in a)
    return [row[-1] for row in a]


def certify(build,run):
    def transitions(i,act):
        on,b = states[i]
        left = b - act*(run + (0 if on else build))
        assert left >= 0
        return [(states.index((bool(act),min(cap,left+z))),w)
                for z,w in income.items()]

    feasible = [int(b >= run + (0 if on else build)) for on,b in states]
    policy = feasible.copy()
    for it in range(100):
        a = []
        for i,act in enumerate(policy):
            row = [F(j == i) for j in range(n)]
            for j,p in transitions(i,act):
                row[j] -= p
            # h(empty,off) = 0. Replace that column by the average.
            row[0] = F(1)
            a.append(row+[F(act)])
        g,*rest = solve(a)
        h = [F(0)]+rest
        if it == 0:
            greedy = g
        changed = False
        for i,limit in enumerate(feasible):
            vals = [act+sum(p*h[j] for j,p in transitions(i,act))
                    for act in range(limit+1)]
            assert vals[policy[i]] == g+h[i]
            if max(vals) > g+h[i]:
                policy[i] = vals.index(max(vals))
                changed = True
        if not changed:
            assert 0 <= greedy <= g <= 1
            return greedy,g,policy
    raise AssertionError("no certificate")


print("income",[(z,float(w)) for z,w in income.items()])
for run in (1,2,3,4):
    for build in range(1,cap-run+2):
        greedy,g,policy = certify(build,run)
        assert (g > 0) == (build+run <= cap)
        assert g == greedy
        print(run,build,round(float(greedy),7),round(float(g),7),
              round(float(g*gross*10**6),4),''.join(map(str,policy)))
# Keep the exact mean and replace the burst law by zero or three units.
# Keep a small chance of zero to allow empty runs, with mass fixed by the mean.
mean = sum(z*w for z,w in income.items())
assert 2 < mean < 3
income = {0:1-mean/3, 3:mean/3}
assert sum(z*w for z,w in income.items()) == mean
print("smaller deposits")
for run in range(1,5):
    greedy,g,policy = certify(8,run)
    print(run,8,float(greedy),float(g),''.join(map(str,policy)))
