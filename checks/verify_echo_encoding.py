"""Same tables and point mutations, two ways to encode the responses."""
from verify_echo_wiring import certify, Q, landscape, edits


def cumulative(bits):
    return sum(((bits >> k).bit_count() % 2) << k for k in range(7))


def encode(table):
    return table ^ (table >> 1)


def competition(den):
    # Lower bound from the direct optimal three- or five-site group.
    raw = list(landscape(False))
    links = [edits(i) for i in range(896)]
    lower = 0
    for size in (3,5):
        block = range(size*128,(size+1)*128)
        peak = max(raw[i] for i in block)
        core = {i for i in block if raw[i] == peak}
        keep = min(den-9+sum(j in core for j in links[i]) for i in core)
        lower = max(lower, peak*keep)
    w = [raw[i+cumulative(b)] for i in range(0,896,128) for b in range(128)]
    h = [0]*896
    for _ in range(2):
        for i,row in enumerate(links):
            gap = lower-(den-9)*w[i]
            assert gap > 0
            h[i] = (10**12+w[i]*sum(h[j] for j in row))//gap+1
    assert min(h) > 0
    assert all(w[i]*((den-9)*h[i]+sum(h[j] for j in row)) < lower*h[i]
               for i,row in enumerate(links))
    print('direct growth exceeds cumulative at 1/', den)


if __name__ == '__main__':
    assert {cumulative(b) for b in range(128)} == set(range(128))
    for b in range(128):
        table = cumulative(b)
        assert encode(table) == b
        for k in range(7):
            # Transport the original edit through the inverse code.
            mask = encode(1 << k)
            assert cumulative(b ^ mask) == table ^ (1 << k)
            assert cumulative(b ^ (1 << k)) ^ table == (1 << (k+1))-1
    certify(False, 1000, 3, Q(88,100))
    certify(False, 1000, 5, Q(87,100), decode=cumulative)
    certify(True, 1000, 1, Q(92,100), decode=cumulative)
    competition(1000)
    competition(10000)
