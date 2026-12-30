"""Exact finite checks for the half-ring decision rule. Standard library only."""


def verify(length, start, steps):
    size = 2 * length
    plus = [int(k == start) for k in range(size)]
    minus = [int(k == (-start) % size) for k in range(size)]
    alive = [int(k == start and 0 < k < length) for k in range(length + 1)]
    score = [int(0 < k < length) - int(k > length) for k in range(size)]

    def advance(counts):
        return [counts[k - 1] + counts[(k + 1) % size] for k in range(size)]

    for n in range(steps + 1):
        delta = [p - m for p, m in zip(plus, minus)]
        best = sum(map(abs, delta))
        signed = sum(s * d for s, d in zip(score, delta))
        if best != signed or best != 2 * sum(alive):
            raise AssertionError((length, start, n, best, signed, alive))
        if (n + 1) * sum(alive) > (1 << n) * start * (length - start):
            raise AssertionError((length, start, n, alive))
        plus, minus = advance(plus), advance(minus)
        alive = [0] + [alive[k - 1] + alive[k + 1] for k in range(1, length)] + [0]
    return steps + 1


if __name__ == "__main__":
    count = sum(verify(length, x, 18) for length in range(1, 15) for x in range(length + 1))
    print(f"{count} exact endpoint, score, survival and bound checks passed")
