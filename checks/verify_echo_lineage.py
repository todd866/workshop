"""Outward-rounded first-passage bounds, with no sampling of trajectories."""
from verify_echo_entry import L, H, bits, price

S = 10**32
N = 40_000_000_000
T = 3000


def check():
    scores = [[3*(16*2**44 + (H if paid or i>=32 else L)[i%32])
               - 16*price*(i>=32) for i in range(64)] for paid in (0,1)]
    assert all(row[9] == row[10] for row in scores)
    assert 2500*min(map(min,scores)) >= 2499*max(map(max,scores)) > 0
    for i in range(64):
        d = (i^53).bit_count()
        assert sorted((i^53^b).bit_count() for b in bits) == [d-1]*d+[d+1]*(6-d)
    assert [(i^53).bit_count() for i in (9,10)] == [4,6]

    v = [S]+[0]*6
    u = v.copy()
    for _ in range(T):
        # Two S² times the lower bound on loss of the survival factor.
        g = [2*S*S]+[x*(2*S-x) for x in v[1:]]+[0]
        def mix(a,d):
            return 599994*a[d]+d*a[d-1]+(6-d)*a[d+1]
        v = [S]+[2499*mix(g,d)//(2500*600000*2*S) for d in range(1,7)]
        u = [S]+[-((-2500*mix(u+[0],d))//(2499*600000)) for d in range(1,7)]
        assert 0 <= min(v) <= max(v) <= S
    print("N v4, N u6 (scaled by 10^32)",N*v[4],N*u[6])
    assert N*v[4] >= 5*S and N*u[6]*100 < S
    # e^5 > 100 by the positive Taylor terms through degree six.
    assert sum(5**i*factor for i,factor in enumerate((720,720,360,120,30,6,1))) > 100*720


if __name__ == "__main__":
    check()
