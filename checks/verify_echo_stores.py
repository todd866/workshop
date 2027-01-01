"""Exact receding-horizon decisions with privately refilled source budgets."""
from itertools import product
from fractions import Fraction as Q
from verify_echo_capacity import scores


def moves(state, cap):
    for take in product((0, 1), repeat=3):
        if sum(take) <= 2 and all(i >= 2*j for i,j in zip(state, take)):
            nxt = tuple(min(cap, i+1-2*j) for i,j in zip(state, take))
            yield take, nxt


def solve(cap, rewards, horizon, gamma):
    states = list(product(range(1, cap+1), repeat=3))
    value = dict.fromkeys(states, 0)
    for _ in range(horizon):
        plans = {s: [(rewards[sum(a)]+gamma*value[t], a, t) for a,t in moves(s, cap)]
                 for s in states}
        value = {s: max(row)[0] for s, row in plans.items()}
    return {s: [(a,t) for z,a,t in row if z == value[s]] for s,row in plans.items()}


def graph(policy):
    return {s: {(sum(a), tuple(sorted(t))) for a,t in row}
            for s,row in policy.items() if s == tuple(sorted(s))}


def cycles(g):
    result = set()
    for root in g:
        stack = [(root, ())]
        while stack:
            s, path = stack.pop()
            for k,t in g[s]:
                if t == root:
                    result.add(tuple(sorted(path+((s,k),))))
                elif t > root and t != s and all(u != t for u,_ in path):
                    stack.append((t,path+((s,k),)))
    return result


def run(n):
    x,y,z,_ = scores(n)
    assert x < y < z
    for cap in (2,3):
        for h in (1,2,3):
            for gamma in (Q(9,10), Q(19,20), Q(1)):
                policy = solve(cap, (x,y,z), h, gamma)
                g = graph(policy)
                loops = cycles(g)
                averages = {sum((x,y,z)[k] for _,k in loop)/len(loop) for loop in loops}
                upper = (x+3*z)/4 if cap == 3 and x+z > 2*y else (y+z)/2
                assert max(averages) <= upper
                if n == 44:
                    print(cap,h,gamma,len(loops),*(round(float(a),8) for a in sorted(averages)))
                if cap == 3 and h == 3 and gamma < 1:
                    wait = gamma**2*(z-y) > y-x
                    assert g[1,1,2] == ({(0,(2,2,3))} if wait else {(1,(1,2,2))})
                    if wait:
                        assert averages == {(x+3*z)/4}
                        assert len(loops) == 1
                        assert all(len(g[s]) == 1 for s, k in next(iter(loops)))
                        assert sorted(k for s,k in next(iter(loops))) == [0,2,2,2]
                if cap == 3 and h < 3 and gamma < 1:
                    assert averages == {(y+z)/2}
    print('length', n, 'discount squared threshold', float((y-x)/(z-y)))


if __name__ == '__main__':
    for length in (1,4,12,28,44):
        run(length)


def local(s):
    # Pause if only a single request can be filled, then prioritise fuller stores.
    eligible = [(a,t) for a,t in moves(s,3) if sum(a) != 1]
    key = lambda pair: sum(i*j for i,j in zip(s,pair[0]))
    return [(a,t) for a,t in eligible if key((a,t)) == max(map(key, eligible))]


def test_local():
    reward = scores(44)
    planned = solve(3, reward, 3, Q(19,20))
    target = {(0,0,0), (1,1,0), (1,0,1), (0,1,1)}
    for s in planned:
        assert set(local(s)) <= set(planned[s])
        reachable = {s}
        for _ in range(6):
            if all(sorted(t) == [1,1,2] for t in reachable):
                break
            reachable = {u for t in reachable for _,u in local(t)}
        assert all(sorted(t) == [1,1,2] for t in reachable)
        for start in reachable:
            paths = [(start, [])]
            for _ in range(4):
                paths = [(u, seq+[a]) for t,seq in paths for a,u in local(t)]
            assert all(t == start and set(seq) == target for t,seq in paths)
    # Without priority a 223 state can send two half-full stores and spill.
    assert ((1,1,0),(1,1,3)) in set(moves((2,2,3), 3))
    assert ((0,0,0),(2,2,3)) in set(moves((1,1,3), 3))
    print('all 27 labelled stocks reach the four-pattern orbit under local priority')


if __name__ == '__main__':
    test_local()
