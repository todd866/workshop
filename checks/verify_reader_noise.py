"""Transport lower bounds for all 1,600 states under two noisy revision laws."""
from verify_reader_contact import alternatives, Q, unit, table
from functools import lru_cache
from verify_reader_pulse import start, active, share

D = 10**22


@lru_cache(None)
def losses(pulse):
    scores,_ = alternatives(0,0,Q(1,100),lambda a,b:pulse*share(a,b))
    groups = []
    for side in (0,1):
        blocks = {}
        for k in scores:
            blocks.setdefault(k[1-side::2],[]).append(k)
        for block in blocks.values():
            best = max(scores[k][side] for k in block)
            row = []
            for k in block:
                v = 100*(best-scores[k][side])
                assert v.denominator == 1
                row.append((k,v.numerator))
            groups.append((block,row))
    return groups


def kernel(pulse,noise,hard):
    assert noise.numerator == 1
    groups = []
    for block,row in losses(pulse):
        def weight(loss):
            if hard:
                return D*int(loss*noise.denominator <= 100*unit)
            return D*(100*unit)**2//(100*unit+loss*noise.denominator)**2
        weights = [(k,weight(v)) for k,v in row]
        # Round weights down and denominator up, including the fair coin.
        total = sum(w for k,w in weights)+(0 if hard else len(block))
        groups.append((block,[(k,D*w//(2*total)) for k,w in weights if w]))
    return groups


def advance(mass,groups,n):
    for _ in range(n):
        out = {}
        for block,weights in groups:
            source = sum(mass.get(k,0) for k in block)
            if source:
                for k,w in weights:
                    out[k] = out.get(k,0)+source*w//D
        mass = out
    assert 0 <= D-sum(mass.values()) < D//10**12
    return mass


def measure(mass):
    meet = sum(w for (a,b,s,r),w in mass.items() if a+b >= 5)
    code = sum(mass.get(k,0) for k in active)
    base = table[0,12][0]
    gain = table[2,14][0]-base
    useful = sum(w for (a,b,s,r),w in mass.items() if a+b >= 5
                 and 10*(table[s,r][0]-base) >= 9*gain)
    return meet,code,useful


def check(noise,hard):
    pulse = kernel(Q(1,20),noise,hard)
    home = kernel(Q(0),noise,hard)
    after = advance({start:D},pulse,20)
    test = advance(after,home,100)
    control = advance({start:D},home,120)
    contact,exact,useful = measure(test)
    assert exact <= useful <= contact
    err = D-sum(test.values())
    assert contact > 95*D//100
    if noise == Q(1,10**16):
        assert 49*D//100 < exact and exact+err < 60*D//100
        assert useful > 9999*D//10000
    if noise == Q(1,10**10):
        assert contact > 99999*D//100000 and useful+err < 65*D//1000
    if hard and noise == Q(1,10**6):
        # Every table at the optimal width, no other widths, against any opponent.
        for block,row in losses(Q(0)):
            selected = [k for k,v in row if v*noise.denominator <= 100*unit]
            side = 0 if len(block) == 20 else 1
            assert len({k[side] for k in selected}) == 1
            assert len(selected) == (4 if side == 0 else 16)
    print(hard,noise,*(round(v/D,7) for dist in (after,test,control) for v in measure(dist)))


if __name__ == '__main__':
    x = table[0,12][0]
    best = table[2,14][0]-x
    assert best > 0
    print([k for k,(v,_,_) in table.items() if 10*(v-x) >= 9*best])
    print('XOR fraction',float(Q(table[2,6][0]-x,best)))
    for hard in (True,False):
        for t in (19,16,13,12,10,6,3):
            check(Q(1,10**t),hard)
