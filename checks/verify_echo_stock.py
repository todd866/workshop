"""Enumerate raw site configurations and all count readers."""
from fractions import Fraction as Q
from itertools import product


def rows(n, shared, scramble):
    result = [[Q(0), Q(0)] for _ in range(n+1)]
    for hit in (False, True):
        for bits in product((False, True), repeat=1 if n and shared else n):
            k = sum(bits)*(n if shared else 1)
            mass = (Q(1, 2*2**len(bits)) if scramble else
                    Q(3**bits.count(hit), 2*4**len(bits)))
            for switch in (False, True):
                misses = int(not hit)+int(hit != switch)
                result[k][switch] += mass*(10*misses+Q(n,8)+Q(k,4))
    return result


def costs(n, shared=False, scramble=False):
    charges = rows(n, shared, scramble)
    return {rule: sum(r[b] for r,b in zip(charges,rule))
            for rule in product((False, True), repeat=n+1)}


def evolve(scramble=False):
    # Three inherited switches: build, change on empty, change on full.
    # Offspring flip one uniformly chosen switch with probability 3/100.
    states = list(product((0,1), repeat=3))
    charge = [costs(0), costs(1, scramble=scramble)]
    weights = [int(4*(24-(charge[n][(z,o) if n else (z,)])))
               for n,z,o in states]
    pop = [1]+[0]*7
    for generation in range(1,201):
        selected = [x*w for x,w in zip(pop, weights)]
        pop = [97*x+sum(selected[i ^ j] for j in (1,2,4))
               for i,x in enumerate(selected)]
        assert sum(pop) == 100*sum(selected)
        if generation == 1:
            assert pop[5] == 0
        if generation == 2:
            assert pop[5] > 0
    return Q(pop[5],sum(pop)), Q(sum(pop[4:]),sum(pop))


if __name__ == '__main__':
    direct = []
    common = []
    for n in range(7):
        table = costs(n)
        direct.append(min(table.values()))
        common.append(min(costs(n, True).values()))
        for rule, value in table.items():
            assert (value == direct[n]) == all(
                2*k == n or switch == (2*k > n)
                for k, switch in enumerate(rule))
        assert table[(False,)*(n+1)] == table[(True,)*(n+1)] == 10+Q(n,4)
    assert direct == [10,Q(31,4),8,Q(117,16),Q(121,16),Q(1865,256),Q(1929,256)]
    assert common == [10]+[Q(15,2)+Q(n,4) for n in range(1,7)]
    assert costs(1)[False, True] < costs(0)[False,] < costs(1)[False, False]
    print('independent',direct,'shared',common)
    assert set(costs(1, scramble=True).values()) == {Q(41,4)}
    for control in (False, True):
        reader, built = evolve(control)
        print('scramble',control,'useful wiring',float(reader),'built',float(built))
        assert (reader > Q(1,2)) == (not control)
