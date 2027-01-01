"""Fixed marginals, all four deterministic associations, exact arithmetic."""
from verify_echo_reset_invasion import advance, Q, state


def profile(site):
    # Uniform location, phase zero exactly at site.
    v = r = [Q((i % 4 == site) == (i < 4), 4) for i in range(8)]
    assert sum(v[:4]) == Q(1,4)
    assert all(v[j]+v[j+4] == Q(1,4) for j in range(4))
    gains = []
    for h in range(1,12):
        v,m = advance(Q(13,32),v,2)
        r,b = advance(Q(13,32),r,3)
        assert r == state(0,0)
        gains.append((gains[-1] if gains else 0)+b-m)
        if h == 1:
            a = (262711,261577,261577,262711)[site]
            c = (229321,262711,262711,293833)[site]
            assert 2*(v[1]+v[2]) == Q(a,524288)
            assert 4*v[3] == Q(c,524288)
            assert v[0] == Q(1,4) and gains == [0]
        else:
            assert b-m == Q(80814*a-84855*c,4194304*d)
            a,c = 262711*d-1134*a+567*c,229321*d+1134*a+31689*c
        d = 524288**h
        assert 2*(v[1]+v[2]) == Q(a,d) and 4*v[3] == Q(c,d)
    return gains


if __name__ == "__main__":
    t = [profile(j) for j in range(4)]
    assert t[1] == t[2]
    assert all(row[-1] > 0 for row in t) and t[3][-2] < 0
    assert [next(h for h,g in enumerate(row,1) if g>0) for row in t] == [2,5,5,11]
    for h in range(2,6):
        good = t[0][h-1]
        shuffled = sum(row[h-1] for row in t)/4
        assert (shuffled > 0) == (h == 5)
        threshold = -shuffled/(good-shuffled)
        if h < 5:
            assert threshold == [
                Q(117702656,314557467),Q(40960827588608,174546432321177),
                Q(2690943381134376960,30606093695952953633)][h-2]
        print(h,threshold,float(threshold))
