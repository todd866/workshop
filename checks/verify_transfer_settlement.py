"""Signed settlement of a rare reader's conditional exchange score."""
from collections import defaultdict
from math import lcm
from verify_transfer_solvency import COST, CAP, HORIZON, TRANS, D, p0, prefix, regimes, cost_factor, F
from verify_transfer_scarcity import prior


def laws(divisor):
    h = dict(regimes)["linked"]
    fee = {x: (9*22*h[x]/prior[x]/cost_factor) // divisor for x in (2,3)}
    joint = [(F(w,D), delta, 0) for w,delta in TRANS[3][:-1]]
    joint += [(prior[x]*prefix(3,0,x), -3*COST, fee[x]) for x in fee]
    assert sum(q for q,_,_ in joint) == 1
    base = [(F(w,D),delta) for w,delta in TRANS[3]]
    mean = sum(q*z for q,_,z in joint)
    k = mean // 1
    print("divisor", divisor, "payments", fee, "mean", float(mean))
    for name, law in (
        ("none", [(p,d,0) for p,d in base]),
        ("linked", joint),
        ("shuffle", [(p*q,d,z) for p,d in base for q,_,z in joint]),
        ("steady", [(p*q,d,z) for p,d in base for q,z in ((k+1-mean,k),(mean-k,k+1))]),
    ):
        assert sum(p for p,_,_ in law) == 1
        assert sum(p*z for p,_,z in law) == (0 if name=="none" else mean)
        if name == "shuffle":
            for z in set(fee.values()) | {0}:
                assert sum(p for p,_,y in law if y==z)==sum(p for p,_,y in joint if y==z)
        yield name, law


def run(law, threshold=3*COST):
    den = lcm(D, *(p.denominator for p,_,_ in law))
    moves = defaultdict(int)
    for p,d,z in law:
        moves[d+z] += int(p*den)
    short = [(d,w*(den//D)) for w,d in TRANS[1]]
    dist = {CAP: 1}
    uses = spill = default = change = 0
    for _ in range(HORIZON):
        nxt = defaultdict(int)
        uses *= den
        spill *= den
        default *= den
        change *= den
        for b,m in dist.items():
            if b < COST:
                nxt[b] += m*den
                continue
            if b >= threshold:
                uses += m*den
            for d,w in (moves.items() if b >= threshold else short):
                raw = b+d
                q = m*w
                nxt[min(CAP,max(0,raw))] += q
                spill += q*max(0,raw-CAP)
                default += q*max(0,-raw)
                change += q*d
        dist = nxt
    scale = den**HORIZON
    assert sum(dist.values()) == scale
    assert sum(b*m for b,m in dist.items())+spill == CAP*scale+change+default
    return tuple(F(v,scale) for v in (uses,sum(m for b,m in dist.items() if b<COST),spill,default))


for divisor in (100,20,10):
    results = {}
    for name, law in laws(divisor):
        result = run(law)
        results[name] = result
        print(name, *(round(float(x),6) for x in result))
    assert results["linked"][0] < results["none"][0] < results["steady"][0]
    assert results["linked"][1] > results["none"][1] > results["steady"][1]
    if divisor == 100:
        for name, law in laws(divisor):
            safe = run(law,198)
            assert safe[3] == 0
            print("guarded",name, *(round(float(x),6) for x in safe))
    if divisor == 20:
        previous = results
    if divisor == 10:
        for name in ("linked","shuffle"):
            assert previous[name][:2] == results[name][:2]
