"""Exact comparison of phase and memory policies by gap refresh count."""
from fractions import Fraction as Q
from itertools import product
from verify_echo_continuity import rows


def histories(prev, complement, refreshed):
    # Joint weights include the previous flag probability. Given the
    # number of refreshed bits, uniformly choose their positions.
    cells = [[[0]*4 for _ in range(2)] for _ in range(2)]
    for old,mask,draw in product(range(4), repeat=3):
        if (old==0)!=prev or mask.bit_count()!=refreshed:
            continue
        start = ((old & ~mask) | (draw & mask)) ^ complement
        for dest,w in rows[start]:
            # Initial phase 0 in the reused kernel. Final phase is tick parity.
            parity, end = divmod(dest,4)
            cells[parity][int(end==0)][start] += w
    denom = 4*4*(2 if refreshed==1 else 1)*8192*2

    return cells, denom//2


def risks(prev, complement, refreshed):
    cells, weight = histories(prev, complement, refreshed)
    denom = 2*weight

    def loss(a,b,rule):
        value = 0
        for flag,y in product(range(2),repeat=2):
            wrong = sum(cells[p][flag][(a,b)[p^y]] for p in (0,1))
            total = sum(sum(cells[p][flag]) for p in (0,1))
            value += total-wrong if (rule >> (2*flag+y)) & 1 else wrong
        return Q(value,denom)

    return [loss(a,b,rule) for a,b,rule in product(range(4),range(4),range(16))]


def mix(row,s):
    return (1-2*s)**2*row[0]+4*s*(1-2*s)*row[1]+4*s*s*row[2]


def verify(complement):
    memory, phase = [], []
    for old in (False,True):
        policies = list(zip(*(risks(old,complement,k) for k in range(3))))
        # Reverse at the chosen position in either phase, then follow X.
        m = policies[240 if old ^ bool(complement) else 0]
        # Positions 00,11 and reverse X on a flag with final phase zero.
        o = policies[52]
        # Componentwise comparison certifies every mixture of refresh counts.
        assert all(any(all(a>=b for a,b in zip(p,base)) for base in (m,o))
                   for p in policies)
        memory.append(m)
        phase.append(o)
    A,B = (1313,2052) if complement else (1439,2304)
    split = Q(1663,4096)
    for s in (Q(0),Q(1,4),Q(1,2),split):
        assert sum(mix(p,s) for p in memory)==s/2
        assert sum(mix(p,s) for p in phase)==Q(1663,8192)
        assert 16384*(mix(phase[1],s)-mix(memory[1],s))==A-B*s-1918*s*s
    peak = 10*(mix(phase[1],split)-mix(memory[1],split))
    assert peak == Q(6866553925 if complement else 7860038725,68719476736)
    print(complement,peak,float(peak))


if __name__ == '__main__':
    verify(0)
    verify(3)
