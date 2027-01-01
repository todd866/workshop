"""Paired schedules for a reader that never probes an unrepaired reference."""
from itertools import product
from random import Random
from statistics import mean


def run(cost, arrivals, cap, audit=False):
    n = stock = 0
    states = {(0, 0)}
    for a in arrivals:
        stock += a
        if stock >= cost[n]:
            stock -= cost[n]
            n += 1
        stock = min(stock, cap)
        if audit:
            states = {(k + j, min(cap, s + a - j * cost[k]))
                      for k, s in states for j in (0, 1) if s + a >= j * cost[k]}
            assert n == max(k for k, s in states)
    return n


def needed(cost, arrivals):
    balance = peak = gap = 0
    for d, a in zip(cost, arrivals):
        balance += a - d
        if balance < 0:
            return None
        peak = max(peak, balance)
        gap = max(gap, peak - balance)
    return gap


def probes(seed, length):
    rng = Random(seed)
    x, due = 64, 0
    for _ in range(length):
        yield due
        mature = x >= 64
        released = rng.randrange(16) < (8 if mature else 1)
        due = int(mature and released)
        if released:
            x = max(0, x - 1)
        elif rng.randrange(3) == 0:
            x += 1


if __name__ == "__main__":
    for bits in product(range(2), repeat=12):
        d, a = bits[:6], bits[6:]
        req = needed(d, a)
        for b in range(7):
            assert (run(d, a, b, True) == 6) == (req is not None and req <= b)
    print("28672 schedule checks")
    length = 20000
    banks = (0, 1, 4, 16, 64)
    for rate in (1/7, 3/14, 1/4, 1/3):
        rows = []
        for seed in range(32):
            rng = Random(1000 + seed)
            arrivals = [int(rng.random() < rate) for _ in range(length)]
            cost = list(probes(seed, length))
            row = [run(cost, arrivals, b) for b in banks]
            assert row == sorted(row)
            rows.append(row)
        print(rate, [round(100*mean(col)/length, 3) for col in zip(*rows)])
