"""Upper bound for long retention, with no memory charge."""
from verify_echo_arrivals import kernels, bounds
from verify_echo_report_window import Q, weights, fixed, lower, L, r, p
from itertools import product


def check_blocks():
    # All possible inherited histories of length n-1, then n decisions.
    count = 0
    for n in range(1, 8):
        for bits in product((0, 1), repeat=2*n-1):
            eligible = False
            stopped = False
            for t in range(n-1, len(bits)):
                before = not any(bits[t-n+1:t])
                opened = not any(bits[t-n+1:t+1])
                assert not stopped or not opened
                if not stopped:
                    assert not eligible or before
                    eligible = before
                    stopped = bool(bits[t])
                    assert opened == (eligible and not stopped)
            count += 1
    return count


if __name__ == "__main__":
    rate, laws = kernels()
    assert rate == r and len(laws) == 5151
    wait = bounds(6, r, laws)[1][1]
    assert wait < 10688 and p < Q(406, 1000)
    assert p*18001 < 7312
    u, v, w = weights(2, 1/L)
    change = 4*(u+2*v-2*min(0, u-46*v))
    assert change < Q(8834, 10**6) and fixed < Q(4288, 10**6)
    upper = fixed + change*Q(2*18000, 3000000)
    assert upper < Q(4395, 10**6) < Q(4400, 10**6) < lower(7)
    print("histories", check_blocks(), "birth wait upper", float(wait))
    print("long upper", float(upper), "seven lower", float(lower(7)))
