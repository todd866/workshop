"""Exact cost of requesting the local remainders only for undecided windows."""
from fractions import Fraction as Q
from itertools import product
from verify_echo_contrast import law, update


def round_cost(n, groups, target):
    # Each source produces n independent observations. Copies within a group
    # receive exactly the same stream, but each has its own register.
    mass = [1]
    for _ in range(n):
        mass = update(mass, law(target, False))
    states = {(0, 0): 1}
    for count in groups:
        nxt = {}
        for (p, c), weight in states.items():
            for total, prob in enumerate(mass):
                key = p+count*(total//2), c+count*(total%2)
                nxt[key] = nxt.get(key, 0)+weight*prob
        states = nxt
    den = 250**(n*len(groups))
    assert sum(states.values()) == den
    m = sum(groups)
    k = (143*m*n)//125+1
    ask = correct = lost = sent = 0
    for (p, c), z in states.items():
        yes = 2*p+c >= k
        if 2*p < k <= 2*p+m:
            ask += z
            sent += c*z
        else:
            assert yes == (2*p >= k)
        if yes == (target == 0):
            correct += z
        if yes != (2*p >= k):
            lost += z
    return tuple(Q(t, den) for t in (ask, sent, lost, correct)), states, den


def exhaustive():
    for n, m in ((1, 2), (2, 3), (3, 3)):
        possible = {}
        for word in product(range(3), repeat=n*m):
            p = c = 0
            for j in range(m):
                state = 0
                for value in word[n*j:n*(j+1)]:
                    bit, state = divmod(state+value, 2)
                    p += bit
                c += state
            assert 2*p+c == sum(word)
            possible.setdefault(p, set()).add(c)
        for p, tails in possible.items():
            assert tails == set(range(min(m, n*m-p)+1))


if __name__ == '__main__':
    exhaustive()
    for groups in ([1]*5, [2, 3], [5]):
        results = [round_cost(44, groups, t) for t in (0, 1)]
        avg = [(x+y)/2 for x, y in zip(results[0][0], results[1][0])]
        left, right = results[0][1], results[1][1]
        den = 2*results[0][2]
        assert left.keys() == right.keys()
        coarse = fine = silent = 0
        for p in sorted({i for i, _ in left}):
            tails = [c for i, c in left if i == p]
            l, r = (sum(d[p,c] for c in tails) for d in (left, right))
            coarse += max(l, r)
            silent += l if 2*p >= 252 else r
            fine += sum(max(left[p,c], right[p,c]) for c in tails)
            if 2*p < 252 <= 2*p+5:
                exact = sum((left if 2*p+c >= 252 else right)[p,c] for c in tails)
                print("pulse count", p, "conditional gain vs best count decision", float(Q(exact-max(l, r), l+r)))
        assert fine >= coarse >= silent and Q(fine, den) >= avg[-1]
        print("drop carry, best count, best count plus tail", *(float(Q(t, den)) for t in (silent, coarse, fine)))
        print(groups, 'ask, extra pulses, changed verdict, accuracy', *(float(x) for x in avg))
        if len(groups) == 5:
            assert avg[-1] >= Q(9, 10)
            mass = [[1], [1]]
            for _ in range(220):
                mass = [update(row, law(t, False)) for t, row in enumerate(mass)]
            assert avg[-1] == Q(sum(mass[0][252:])+sum(mass[1][:252]), 2*250**220)
