"""Stationary one-bit readers with arbitrary deterministic boundary writes."""
from verify_echo_continuity import rows, Q, product


def compute(q,write):
    law = []
    for i in range(8):
        r,old=divmod(i,4)
        row=[]
        for s in range(4):
            d=(s^old).bit_count()
            for j,w in rows[4*r+s]:
                y,end=divmod(j,4)
                m=2*int(end==0)+y
                b=(write>>m)&1
                row.append((4*b+end,m,s,q**d*(1-q)**(2-d)*w/8192))
        law.append(row)
    # Positive transitions to the same support from every source.
    support = [{j for j, _, _, p in row if p} for row in law]
    assert all(s == support[0] for s in support)
    assert all(sum(p for _, _, _, p in row) == 1 for row in law)
    mat=[[Q(i==j)-sum(p for dest,m,s,p in law[i] if dest==j) for i in range(8)]+[Q(0)] for j in range(7)]+[[Q(1)]*9]
    for k in range(8):
        idx=next(i for i in range(k,8) if mat[i][k])
        mat[k],mat[idx]=mat[idx],mat[k]
        mat[k]=[a/mat[k][k] for a in mat[k]]
        for i in range(8):
            if i!=k:
                mat[i]=[x-y*mat[i][k] for x,y in zip(mat[i],mat[k])]
    dist=[r[-1] for r in mat]
    assert sum(dist) == 1 and min(dist) >= 0
    for j in range(8):
        assert dist[j] == sum(dist[i]*p for i,row in enumerate(law)
                              for dest,_,_,p in row if dest == j)
    assert all(dist[j]+dist[j+4] == Q(1,4) for j in range(4))
    counts=[[[Q(0)]*4 for _ in range(2)] for _ in range(4)]
    for i,row in enumerate(law):
        for dest,m,s,p in row:
            counts[m][i//4][s]+=dist[i]*p
    def score(a,b):
        # Fair hidden direction. Enumerate follow/reverse for each reading.
        pairs = [(x[a]+y[b],sum(x)+sum(y)-x[a]-y[b]) for x,y in counts]
        return min(sum(pair[bit] for pair,bit in zip(pairs,rule))
                   for rule in product(range(2),repeat=4))
    return min((score(a,b),a,b) for a,b in product(range(4),repeat=2))


def resets(w):
    return int((w & 3) in (0,3))*3 + int((w >> 2) in (0,3))


def evaluate(q):
    results = [compute(q,w) for w in range(16)]
    def best(k):
        return min(e for w,(e,_,_) in enumerate(results) if resets(w) == k)
    winners = [w for w,(e,_,_) in enumerate(results) if e == min(results)[0]]
    if q == Q(13,32):
        assert results[2] == (Q(11804102771,64705427200),3,0)
        assert best(0) == Q(1663,8192) and best(4) == Q(766007,4194304)
    # Multiply all costs by four. Lines are 40*error + k*price.
    rates = (0,1,3,4)
    intercept = {k: 40*best(k) for k in rates}
    if q == Q(13,32):
        # Scaled intercepts in price_limit.
        assert [intercept[k]*13055520249156730880 for k in rates] == [
            106012354366931852800,95267868195091726336,
            105092561154617113600,95373343462903975975]
    envelope = []
    for k in reversed(rates):
        crossings = {j:(intercept[j]-intercept[k])/(k-j) for j in rates if j != k}
        lo = max([Q(0)] + [c for j,c in crossings.items() if j > k])
        hi = min([c for j,c in crossings.items() if j < k], default=None)
        if hi is None or lo <= hi:
            writes = [w for w,(e,_,_) in enumerate(results)
                      if resets(w) == k and e == best(k)]
            envelope.append((k,lo,writes))
    print(q,[(k,str(p),float(p),ws) for k,p,ws in envelope])
    return winners, envelope


if __name__ == "__main__":
    reversible = [5,6,9,10]
    assert evaluate(Q(3,8))[1] == [
        (4,0,[3,12]), (1,Q(6966173115,126914035712),[2,14]),
        (0,Q(4174388535,3966063616),reversible)]
    assert evaluate(Q(13,32))[1] == [
        (1,0,[2,14]), (0,Q(42601232553,51764341760),reversible)]
    assert evaluate(Q(47,100))[1] == [
        (4,0,[0,15]), (1,Q(17373118455,133608362864),[1,13]),
        (0,Q(3303026786445,8550935223296),reversible)]
    tie = Q(795,4096)
    assert evaluate(Q(1,2))[1] == [
        (4,0,[0,15]), (3,tie,[4,7,8,11]), (1,tie,[1,2,13,14]),
        (0,tie,reversible)]
