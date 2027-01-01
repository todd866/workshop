"""Python 3.10+. Integer checks for CLOCK_RAY_COLONY.md. No dependencies."""
from fractions import Fraction as F

slots = 16
m = F(1, 3200)
z = F(16001, 16000)
growth = F(640001, 640000)
steps = 80895*256
bright = F(94, 100)
dark = F(2, 100)
low = F(1, 32)
high = F(1, 4)
price = 67584


def potential(d):
    return (99 + F(3, 2)**d)/100


def ring_certificate():
    # Local worst-case weights scaled to common integer denominators.
    # (source shade, neighbour shade, dark count) -> conditional tilted value
    table = {}
    for d in range(slots+1):
        for src in (0, 1):  # 1 = dim
            if (not src and d == slots) or (src and d == 0):
                continue
            for dst in (0, 1):
                if dst != src and d in (0, slots):
                    continue
                p = high*dark if src else low*bright
                flip = potential(d + 1 - 2*src)
                same, copied = potential(d), potential(d+src-dst)
                value = z**src*(m*flip + (1-m)*((1-p)*same+p*copied))
                table[d, src, dst] = value/(growth*same)
    denominator = 1
    from math import lcm
    for v in table.values():
        denominator = lcm(denominator, v.denominator)
    weight = {k: int(v*denominator) for k, v in table.items()}
    worst = 0
    for mask in range(1 << slots):
        d = mask.bit_count()
        total = 0
        for i in range(slots):
            src = (mask >> i) & 1
            for j in ((i-1) % slots, (i+1) % slots):
                dst = (mask >> j) & 1
                total += weight[d, src, dst]
        assert total <= 2*slots*denominator
        worst = max(worst, total)
    assert worst == 2*slots*denominator
    assert potential(0) == 1 and potential(slots) < 8
    assert steps == 20 * 1035456
    assert growth**20/z < 1-F(1, 33000)
    assert 1035456 > 31*33000 and (F(27, 10))**31 > 8*10**12
    minimum = bright*80895*((1-low)*F(19, 20) - (high-low)/8)
    assert minimum > price
    assert F(32000, 256) + 80895*(1-high) < price
    print("65536 rings, 2097152 directed contacts. Minimum certified work", minimum)


def invasion():
    # Independently bound the probability of a takeover before any flip.
    # At each time and each clone size allow a hostile choice of common
    # bright power in [0.94,1]. The updates are affine, so test both ends.
    r = F(41, 40)
    assert (1-m)*(1+bright/512*(8*(r-1)+(1/r-1))) > 1
    assert (r-F(1, 8))/r**16 > F(606, 1000)
    scale = 10**18
    v = [0]*slots + [scale]
    for _ in range(32000):
        new = [0]
        for i in range(1, slots):
            gain = 8*v[i+1]+v[i-1]-9*v[i]
            j = 94 if gain >= 0 else 100
            new.append(3199*(51200*v[i]+j*gain)//(3200*51200))
        v = new+[scale]
    assert v[1]*5 > scale*3
    print("Rounded-down takeover bound", F(v[1], scale), v[1]/scale)


def reversal():
    # Extreme mixed-strategy probabilities at a boundary.
    U = lambda d: 1200*d + 2000*int(d == slots)
    worst = 0
    for d in range(1, slots+1):
        for b in (range(1, 9) if d < slots else [0]):
            up = m*(slots-d)/slots + (1-m)*b*dark*high/slots
            down = m*d/slots + (1-m)*b*bright*low/slots
            drift = up*(U(d+1)-U(d))+down*(U(d-1)-U(d))
            assert drift <= -1
            worst = max(worst, U(d))
    assert worst < 45000/2
    assert (1-m)**5000 > F(1, 5)
    assert bright*(high-low)/slots * 5000 > 4*slots
    failure = (1-F(1, 2)*F(1, 5)*F(3, 4))**128
    assert failure < F(1, 20000)
    t = 128*50000//256
    assert t + (80895-t)*(1-high) < price
    unchanged = (1-m)*(1-F(9, 512))
    exit_low = (1-m)*bright/512
    seed = sum(unchanged**i*exit_low for i in range(32)) - F(1, 10**12)
    assert seed > F(1, 40)
    assert failure/seed < F(1, 500)
    print("mixed after 128 blocks <", float(failure),
          "success lower bound", float(seed), "conditional upper", float(failure/seed))


if __name__ == "__main__":
    ring_certificate()
    invasion()
    reversal()
