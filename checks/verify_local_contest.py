"""Compare allocation rules at both sides of each finite rematching cutoff."""
from verify_finite_rematch import other
from verify_attachment_entry import setup, wins, Q


def col(matrix, i):
    return matrix[i % 2] + matrix[2 + i % 2]


def trial(delta, price, n, first, quota_first):
    P, S, T, cost = setup(delta, price)
    C = tuple(p-n*c for p,c in zip(P,cost))
    assert all(col(P,i) == col(S,i) > col(C,i) > 0 for i in range(2))
    a, b = Q(1,2**(n+1)), Q(1,2)
    for N in range(1, quota_first+1):
        for payer, x, y, transfer in (
                (True, C, S, -a*other(N,b)), (False, S, C, b*other(N,a))):
            m = tuple(v+transfer*g for v,g in zip(x,T))
            total = tuple(col(x,i)+N*col(y,i) for i in range(2))
            local = tuple(v*(N+1)/total[i%2] for i,v in enumerate(m))
            quota = tuple(v*col(y,i) for i,v in enumerate(local))
            assert min(local) > 0
            for i in range(2):
                t = col(m,i)-col(x,i)
                assert total[i]*(col(local,i)-1) == N*(col(x,i)-col(y,i))+(N+1)*t
                assert (col(local,i) < 1 if payer else col(local,i) > 1)
            assert wins(m,y) == (payer or N >= first)
            assert wins(quota,y) == (payer or N >= quota_first)
    print(n, "first rival entry, global and class quota", first, quota_first)


if __name__ == '__main__':
    for n,first in ((24,4),(25,5)):
        trial(Q(2,10000000), Q(25,10000000), n, first, 8 if n == 24 else 11)
    for n,first in ((22,6),(25,39),(26,75)):
        trial(Q(0), Q(1,1000000), n, first, first)
