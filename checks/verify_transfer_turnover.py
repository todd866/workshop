"""Rational residence times with ongoing turnover and no working store."""
from fractions import Fraction as Q
from verify_transfer_concurrent import weights, active, law, count, solve

nodes = list(weights)
safe, = set(nodes)-set(active)
zero = Q(0)


def kernels():
    rows = [{}, {}, {}]
    for g in nodes:
        rows[0][g] = count(g,1)[0]
        rows[1][g],rows[2][g] = count(g,9)
    for k in range(2,9):
        a,b = {},{}
        for g in nodes:
            a[g],b[g] = count(g,k)
        rows.extend([a,b])
    return rows


def evaluate(repair, shock, e, k, j):
    # When a deficit occurs the queue handles it. Otherwise there may
    # be a spontaneous attempt. No second proposal batch in that round.
    loss = {g: Q(sum(d<0 for d in law.get(g,())),6) for g in nodes}
    p = {}
    for g in nodes:
        for h in nodes:
            p[g,h] = (loss[g]*repair[g].get(h,zero)
                      +(1-loss[g])*(e*shock[g].get(h,zero)+(1-e)*int(g==h)))
        assert sum(p[g,h] for h in nodes) == 1 and p[g,g] > 0
    for rev in (False, True):
        reach = {safe}
        for _ in nodes:
            reach |= {h for g in list(reach) for h in nodes if p[(h,g) if rev else (g,h)]}
        assert len(reach) == len(nodes)
    # Solve both balance and first-hit systems, then compare.
    eq = [[p[g,h]-int(g==h) for g in nodes]+[zero] for h in active]
    eq.append([Q(1)]*(len(nodes)+1))
    pi = dict(zip(nodes,[v[0] for v in solve(eq,len(nodes))]))
    assert min(pi.values()) > 0
    assert all(sum(pi[g]*p[g,h] for g in nodes)==pi[h] for h in nodes)
    hit = [[int(g==h)-p[g,h] for h in active]+[Q(1)] for g in active]
    time = dict(zip(active,[v[0] for v in solve(hit,len(active))]))
    leave = 1-p[safe,safe]
    recovery = sum(p[safe,h]*time[h] for h in active)/leave
    assert pi[safe]*(1+leave*recovery)==1
    backup = sum(pi[g]*sum(max(0,-3*d) for d in law[g])/6 for g in active)
    extra = sum(pi[g]*(loss[g]*(k-1)+(1-loss[g])*e*(j-1)) for g in nodes)
    return pi[safe],leave/e,recovery,backup,extra


def optimal(rows,e):
    # Average reward Bellman certificate, normalise the safe bias to zero.
    policy = {g:(2,0) for g in nodes}
    loss = {g:Q(sum(d<0 for d in law.get(g,())),6) for g in nodes}
    for _ in range(100):
        mat = []
        for g in nodes:
            i,j = policy[g]
            a = loss[g]
            b = (1-a)*e
            mat.append([Q(1)]+[(a+b)*int(g==h)-a*rows[i][g].get(h,zero)
                                -b*rows[j][g].get(h,zero) for h in active]+[Q(g==safe)])
        val,*v = [x[0] for x in solve(mat,len(nodes))]
        bias = dict(zip(active,v))
        bias[safe] = zero
        same = True
        for g in nodes:
            score = [sum(x*bias[h] for h,x in row[g].items()) for row in rows]
            i,j = policy[g]
            best = score.index(max(score))
            if (loss[g] and score[i]<score[best]) or score[j]<score[best]:
                policy[g] = best,best
                same = False
        if same:
            for g in nodes:
                for row in rows:
                    drift = sum(x*(bias[h]-bias[g]) for h,x in row[g].items())
                    assert int(g==safe)+(loss[g]+(1-loss[g])*e)*drift <= val
            print("full",float(val),"chosen actions",sorted(set(policy.values())))
            return val
    raise AssertionError("no certificate")


def check():
    rows = kernels()
    for ppm in (1000, 10000, 50000):
        e = Q(ppm,10**6)
        opt = optimal(rows,e)
        out = {(i,j):evaluate(rows[i],rows[j],e,9 if i else 1,9 if j else 1)
               for i in range(3) for j in range(3)}
        size = [1,9,9]+[n for n in range(2,9) for _ in range(2)]
        for i,row in enumerate(rows):
            for j,other in enumerate(rows):
                if (i,j) not in out:
                    out[i,j] = evaluate(row,other,e,size[i],size[j])
        best = max(out,key=lambda key:out[key][0])
        assert best == (16,0) and sum(t[0]==out[best][0] for t in out.values()) == 1
        assert out[0,0][1] == Q(1,6) and out[2,2][1] == Q(3367,4096)
        assert out[1,1][1] == Q(3096,4096)
        assert out[2,2][2] < out[0,0][2] and out[2,2][0] < out[0,0][0]
        print("best fixed pair",best,float(out[best][0]),"recovery",float(out[best][2]))
        assert opt >= out[best][0]
        print(ppm,"simple",float(out[2,0][0]),"gap",float(opt-out[2,0][0]))
        print("single / lottery / mixed",*(tuple(round(float(v),6) for v in out[key]) for key in ((0,0),(2,2),(2,0))))
        print("cost crossover",float((out[0,0][3]-out[2,0][3])/out[2,0][4]))
        print("all",[[round(float(out[i,j][0]),7) for j in range(3)] for i in range(3)])


if __name__ == "__main__":
    check()
