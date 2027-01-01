"""Check the reciprocal port model using actual tagged stacks and retargeting.

No cycle, depth, population count or goal appears in moves(). Exact arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from math import factorial, prod, exp
from itertools import product


def replace(arr, i, x):
    return arr[:i]+(x,)+arr[i+1:]


def moves(state, k, q, periods, roam=False):
    v, ports, stacks, phases = state
    # All weights before dividing by the same 2*n+2. Singleton phases are
    # the homogeneous control. Otherwise phase turns have total weight 1/2.
    def gate(i, p):
        m = periods[i]
        return F(1) if m == 1 else F(3, 4)+F(p, 4*(m-1))
    if roam and ports[v] == -1 and v not in ports:
        for w in range(len(ports)):
            if w != v and ports[w] == -1 and w not in ports:
                yield (w, ports, stacks, phases), F(1, 2*(len(ports)-1))
    if len(stacks[v]) < k:
        for w in range(len(ports)):
            if not (ports[v] == w or (ports[v] == -1 and w not in ports)):
                continue
            for bit in range(q if isinstance(q, int) else q[v]):
                yield (w, replace(ports, v, w), replace(stacks, v, stacks[v]+(bit,)),
                       replace(phases, v, (phases[v]+1) % periods[v])), gate(v, phases[v])
    for i, target in enumerate(ports):
        if target == v:
            prev = (phases[i]-1) % periods[i]
            yield (i, replace(ports, i, v if len(stacks[i]) > 1 else -1),
                   replace(stacks, i, stacks[i][:-1]), replace(phases, i, prev)), gate(i, prev)
    for i, m in enumerate(periods):
        if m > 1:
            for d in (-1, 1):
                yield (v, ports, stacks, replace(phases, i, (phases[i]+d) % m)), F(1, 4*len(ports))


def shape(state):
    v, ports, stacks, _ = state
    n = len(ports)
    assert all((ports[i] != -1) == bool(stacks[i]) for i in range(n))
    word, i = [], 0
    while i != -1 and i not in word:
        word.append(i)
        i = ports[i]
    used = {j for j in range(n) if stacks[j]}
    depth = sum(map(len, stacks))
    if i == -1:
        assert word[-1] == v and depth == len(word)-1 and used == set(word[:-1])
        return 0, depth
    assert i == 0 and v == word[depth % len(word)] and used == set(word)
    assert all(len(stacks[j]) == depth//len(word)+(r < depth % len(word))
               for r, j in enumerate(word))
    return len(word), depth


def expected_counts(n, k, q):
    counts = Counter()
    for m in range(1, n+1):
        words = factorial(n-1)//factorial(n-m)
        counts[0, m-1] = words*q**(m-1)
        for j in range(m, k*m+1):
            counts[m, j] = words*q**j
    return counts


def geometric(q, h):
    return h if q == 1 else (q**h-1)//(q-1)


def wait(n, k, q):
    # Edge-rate units. The target is first closure, not first saturation.
    previous = 0
    w = []
    for m in range(1, n):
        delay = geometric(q, (k-1)*m+1)
        previous = F(1+previous+q*delay, q*(n-m))
        w.append(previous)
    return w+[F(1+previous, q)]


def equilibrium(n, k, q):
    def mass(m, closed):
        return F(q**m*geometric(q, (k-1)*m+1)+(0 if closed else q**(m-1)),
                 factorial(n-m))
    return mass(n, True)/sum(mass(m, False) for m in range(1, n+1))


def audit(n, k, q, periods):
    goal = wait(n, k, q)
    def cost(s):
        m, j = shape(s)
        if m == n:
            return F(0)
        if m == 0:
            return sum(goal[j:])
        return sum(goal[m-1:])+sum(geometric(q, k*m-i+1) for i in range(m, j+1))
    initial = (0, (-1,)*n, ((),)*n, (0,)*n)
    queue, seen, counts = [initial], {initial}, Counter()
    while queue:
        s = queue.pop()
        m, j = shape(s)
        counts[m, j] += 1
        nbrs = list(moves(s, k, q, periods))
        assert sum(w for _, w in nbrs) < 2*n+2
        for t, w in nbrs:
            assert (s, w) in moves(t, k, q, periods)
            if t not in seen:
                queue.append(t)
                seen.add(t)
        if prod(periods) == 1 and m != n:
            assert sum(w*(cost(s)-cost(t)) for t, w in nbrs) == 1
    expected = expected_counts(n, k, q)
    assert counts == Counter({s: v*prod(periods) for s, v in expected.items()})
    assert F(sum(v for (m, _), v in counts.items() if m == n), len(seen)) == equilibrium(n, k, q)
    return len(seen)


if __name__ == '__main__':
    small = sum(audit(n, k, q, (1,)*n) for n, k, q in product((2, 3, 4), (2, 3), (1, 2)))
    rotors = sum(audit(3, 2, q, (3, 4, 5)) for q in (1, 2))
    print('states at constant weights', small, 'states with private phases', rotors)
    for n in (4, 8, 16, 32, 64, 128):
        for q in (1, 2):
            a = equilibrium(n, 2, q)
            t = sum(wait(n, 2, q))
            if q == 1:
                assert t <= F(n*(n+1)*(n+2), 2)
            else:
                assert t >= geometric(2, n)
            print(n, q, f'{float(a):.9f}', f'{float(t):.8g}', f'{float(t*(2*n+2)):.8g}')
    print('limits', exp(-1), exp(-1/4))
