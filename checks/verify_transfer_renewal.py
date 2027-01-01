"""Destructive reads with one probabilistic repair opportunity per tick."""
from collections import deque
from fractions import Fraction as Q
from random import Random


def walk(seed, rate, policy, ticks=20000):
    rng = Random(seed)
    damaged = set()
    queue = deque()
    x = 64
    close = backlog = made = used = denied = left = 0
    a,b = rate.numerator,rate.denominator
    for t in range(ticks):
        # The repair opportunity precedes this tick's probe.
        token = rng.randrange(b)<a
        if queue and token:
            slot = queue.popleft() if policy=="fifo" else queue.pop()
            damaged.remove(slot)
            used += 1
        mature = x>=64 and x not in damaged
        draw = rng.randrange(48)
        if draw < (24 if mature else 3):
            if mature:
                made += 1
                if policy=="immediate":
                    used += 1
                else:
                    queue.append(x)
                    damaged.add(x)
            if x==0:
                left += 1
            x = max(0,x-1)
        elif draw < (32 if mature else 18):
            x += 1
        if t>=ticks//2:
            close += abs(x-64)<=4
            backlog += len(queue)
        if not token and policy!="immediate":
            denied += 1
    assert len(queue)==len(damaged)==made-used
    assert used<=ticks-denied
    return close/(ticks//2),backlog/(ticks//2),used/ticks,x-64,len(queue),left


for policy in ("fifo","lifo","immediate"):
    for rate in ([Q(1)] if policy=="immediate" else
                 [Q(1,6),Q(1,5),Q(3,14),Q(2,9),Q(1,4),Q(1,3),Q(1)]):
        runs = [walk(i,rate,policy) for i in range(32)]
        print(policy,str(rate),*(round(sum(col)/len(runs),5) for col in zip(*runs)))


# Check conditional increments with and without reflection at zero.
for z in ([-12]*3+[12]*15+[0]*30,[2]*24+[12]*8+[0]*16,[12]*15+[0]*33):
    mean = Q(sum(z),48)
    assert mean>=3 and Q(sum(t*t for t in z),48)-mean**2>=17
    for y in (0,12,14,26,1000):
        for cost in (0,14):
            assert Q(sum((y+t-cost)**2 for t in z),48)>=(y+mean-cost)**2+17
