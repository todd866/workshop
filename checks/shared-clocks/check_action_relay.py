"""Integer relay dynamics and exact history amplitudes encoded by exponents."""
from fractions import Fraction as F
from itertools import product
from math import lcm


def step(state, length):
    i,b,c = state
    return ((i+1) % (2*length), b, c ^ (b if i == length else 0))


def test(length):
    states = set(product(range(2*length), range(2), range(2)))
    assert {step(s,length) for s in states} == states
    for b,c in product(range(2),repeat=2):
        s = (0,b,c)
        for n in range(1,4*length+1):
            s = step(s,length)
            if n < 2*length:
                assert s[0] != 0
            if n == 2*length:
                assert s == (0,b,b^c)
        assert s == (0,b,c)
    return len(states)


def history(q, R, length, T):
    # Conditional shell up to global phase, times a reversible packet.
    # At frame t the relative phase is exp(2 pi i e / T).
    H = lcm(T,4*length)
    checks = 0
    for s in product(range(2),repeat=len(q)):
        used = sum(a*b for a,b in zip(q,s))
        for j in range(R-used+1):
            for b in (0,1):
                packet = (0,b,0)
                e = (T//2*j*sum(s)) % T
                for t in range(H):
                    assert e == (T//2*j*sum(s)-t*(used+j)) % T
                    packet = step(packet,length)
                    e = (e-used-j) % T
                    checks += 1
                assert e == (T//2*j*sum(s)) % T and packet == (0,b,0)
    return checks


if __name__ == "__main__":
    print("permutation states",sum(test(n) for n in range(1,129)))
    q = (2,4,8)
    edges = [(i,j) for i in q for j in q if j == 2*i]
    T = 64
    local = [T//i + T//j for i,j in edges]
    uniform = [2*(T//4)]*len(edges)
    assert local == [48,24] and uniform == [32,32]
    print("echo steps", [2*n for n in local], [2*n for n in uniform])
    print("history checks",sum(history(q,15,n,T) for n in set(local+uniform)))
    for depth in range(2,20):
        y = [F(1,2**i) for i in range(depth)]
        x = F(0)
        for i in range(1,depth):
            x += y[i-1]+y[i]
            assert y[i] == 1-x/3
    assert T//2+T//8 == 40 < sum(local)
    print("shortcut",40,"ordered path",sum(local))
