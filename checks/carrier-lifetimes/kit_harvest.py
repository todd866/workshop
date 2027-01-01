"""Exact finite checks for KIT_HARVEST. No simulated trajectories or floating tests."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
from kit_trap import moves


def matrix(n, q):
    """Aggregate by (# visited, height above open path). Diffusion is a hold here."""
    b = 2*n+2
    rows = {}
    for m in range(1, n+1):
        for i in range(m+2):
            row = Counter()
            if i == 0:
                if m > 1:
                    row[m-1, 0] += 1
                if m < n:
                    row[m+1, 0] += q*(n-m)
            else:
                row[m, i-1] += 1
            if i < m+1:
                row[m, i+1] += q
            row[m, i] = b - sum(row.values())
            assert min(row.values()) >= 0
            rows[m, i] = row
    return rows


def weight(n, q, m, i):
    return factorial(n)//factorial(n-m)*q**(m-1+i)


def raw_check(n, q):
    """Compare every raw labelled state and transition with the aggregate law."""
    rows = matrix(n, q)
    def key(s):
        carrier, ports, stacks, _ = s
        j = sum(map(len, stacks))
        # Empty-state diffusion changes the root. Use outlet occupancy instead.
        if ports[carrier] == -1:
            assert all(len(stack) <= 1 for stack in stacks)
            return j+1, 0
        m = sum(x != -1 for x in ports)
        assert m <= j <= 2*m
        return m, j-m+1
    root = (0, (-1,)*n, ((),)*n, (0,)*n)
    seen, todo, counts = {root}, [root], Counter()
    while todo:
        v = todo.pop()
        k = key(v)
        counts[k] += 1
        row = Counter({k: 2*n+2})
        for w, rate in moves(v, 2, q, (1,)*n, roam=True):
            row[k] -= rate
            row[key(w)] += rate
            if w not in seen:
                todo.append(w)
                seen.add(w)
        assert row == rows[k]
    assert counts == Counter({s: weight(n, q, *s) for s in rows})
    return len(seen)


def stationary(n, q):
    rows = matrix(n, q)
    w = {k: weight(n, q, *k) for k in rows}
    for k, row in rows.items():
        for t, r in row.items():
            assert w[k]*r == w[t]*rows[t][k]
    mean = F(sum((m-1+i)*v for (m,i),v in w.items()), n*sum(w.values()))
    if q == 1:
        assert F(3,2)-F(2,n) <= mean <= F(3,2)
    else:
        assert 2-F(3,n) <= mean <= 2
    return mean


def bounds(n, q, times):
    """Round DOWN after each matrix application. Lost mass costs at most two."""
    scale = 10**24
    rows = matrix(n, q)
    index = {s:i for i,s in enumerate(rows)}
    columns = [[] for _ in rows]
    for s, row in rows.items():
        for t, v in row.items():
            columns[index[t]].append((index[s],v))
    b = 2*n+2
    p = [scale] + [0]*(len(rows)-1)
    ans = {}
    for step in range(1,max(times)+1):
        p = [sum(p[i]*v for i,v in col)//b for col in columns]
        if step in times:
            lost = scale - sum(p)
            assert 0 <= lost <= step*len(rows)
            lo = F(sum((m-1+i)*mass for (m,i),mass in zip(rows,p)), scale*n)
            ans[step] = lo, lo+F(2*lost,scale)
    return ans


def check():
    print('raw states', sum(raw_check(n,q) for n in range(2,5) for q in [1,2]))
    for n in range(2,65):
        for q in [1,2]:
            stationary(n,q)
    for c in [F(1,2), F(1,3)]:
        for d in range(101):
            f, total = F(1), F(0)
            for k in range(d,0,-1):
                f *= k/(k+c)
                total += f
            assert (1+c)*total == d
    n = 4096
    free = F(15,16)*(F(4,3)+F(2*84,3*n)+F(2,n*n)-(F(3,2)-F(3,n))) + F(2,16)
    assert free < -F(1,64)
    print('free upper at boundary', free)
    for n in [8,12,16,20]:
        times = {1, n**3, 5*n**3}
        plain, tag = (bounds(n,q,times) for q in [1,2])
        early = F(15,16)*(tag[1][0]-plain[1][1])
        assert early > 0
        for t in sorted(times)[1:]:
            x,y = plain[t],tag[t]
            worst = F(15,16)*(y[1]-x[0])+F(2,16)-F(1,4)
            if n == 20 and t == 8000:
                assert worst < -F(28,1000)
                assert F(15,16)*(stationary(n,2)-stationary(n,1))-F(3,8) > F(11,100)
            print(n,t,*(f'{float(v):.7f}' for v in [x[0],y[0],worst]))
        print('stationary',n,*(f'{float(stationary(n,q)):.7f}' for q in (1,2)))
    print('checks passed')


if __name__ == '__main__':
    check()
