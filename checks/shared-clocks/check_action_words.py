"""Exact block writers. Energy units pi*hbar per write duration."""


def counts(x, y, n, d):
    return sum((((x & y) >> j) & ((1 << d)-1)).bit_count() % 2
               for j in range(0, n, d))


def check(n, d):
    size = 1 << n
    sums = []
    for x in range(size):
        energies = [counts(x,y,n,d) for y in range(size)]
        assert all(k % 2 == (x & y).bit_count() % 2 for y,k in enumerate(energies))
        # Any pair's overlap is the blank overlap for its XOR.
        assert sum((-1)**k for k in energies) == (0 if x else size)
        sums.append(sum(energies))
    assert max(sums) == sums[-1]
    assert n*size <= 2*d*sums[-1]
    assert (n*size == 2*d*sums[-1]) == (n % d == 0)
    return sums[-1]/size


if __name__ == "__main__":
    for n in range(1,9):
        print(n, [check(n,d) for d in range(1,n+1)])
