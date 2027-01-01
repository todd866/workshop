"""Check private waits and one-round anonymous assignment in integer ticks."""
from verify_transfer_patterns import cols

N = len(cols)
assert N == 115
for focal, col in enumerate(cols):
    requests = [j for j, sign in enumerate(col) if sign < 0]
    distinct = [sum(c[j] < 0 for r, c in enumerate(cols) if r != focal)
                for j in requests]
    copies = [sum(col[j] < 0 for _ in range(57)) for j in requests]
    assert distinct == copies == [57]*58

checked = separated = 0
for d in range(6):
    for e in range(10):
        boundary = 227*d + 2*e
        for q in sorted({max(d+1, boundary+offset) for offset in (-2,-1,0,1,2,20)}):
            bounds = [(max(0,i*(q-d)-e), i*(q+d)+e) for i in range(N)]
            clean = all(a[1] < b[0] for a,b in zip(bounds,bounds[1:]))
            assert clean == (q > boundary)
            checked += 1
            if clean:
                separated += 1
                for i, ends in enumerate(bounds):
                    for t in ends:
                        assert min(114,(t+e)//(q-d)) == i
            else:
                assert bounds[114][0] <= bounds[113][1] <= bounds[114][1]

# All exact observations in a small clock-only case.
for i in range(N):
    for t in range(max(0,9*i-4),9*i+5):
        assert min(114,(t+4)//9) == i
print("115 identical-trace pairs,", checked, "clock settings,", separated, "separated")
