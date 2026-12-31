"""Charge every directed hop, including empty visits and role transfers."""
from collections import defaultdict
from fractions import Fraction as Q
from verify_local_gate import play, z, m


def run(n, loss):
    # State relative to the idle edge. The token starts there.
    paths = {(0,3):Q(1)}
    cost = hops = connected = lost = Q(0)
    for t in range(n):
        for bit in (2,4,8):
            out = defaultdict(Q)
            for (b,k),p in paths.items():
                hops += p
                lost += p*loss
                w = p*(1-loss)
                if bit & b:
                    out[b,k] += w
                else:
                    cost += w
                    out[b,k] += w/2
                    if k == 1:
                        connected += w/2
                    else:
                        out[b|bit,k-1] += w/2
            paths = out
        if t+1 < n:
            out = defaultdict(Q)
            for (b,k),p in paths.items():
                # Return to idle link. When rule 3 moves, also pass
                # the permission to the newly idle neighbour.
                hops += p
                lost += p*loss
                w = p*(1-loss)
                shift = Q(0) if b & 1 else Q(1,4)
                out[b,k] += w*(1-shift)
                hops += w*shift
                lost += w*shift*loss
                if shift: out[b>>1,k] += w*shift*(1-loss)
            paths = out
        assert all(b.bit_count()+k == 3 for b,k in paths)
        assert lost == loss*hops
        assert connected+lost+sum(paths.values()) == 1
    slack = 184*connected*z*z/(4*(m-connected*(1-z)))-cost
    return connected,cost,hops,slack


if __name__ == '__main__':
    for n,(r,c,price,_) in enumerate(play(3,'serial'),1):
        R,C,H,S = run(n,Q(0))
        assert (R,C) == (r,c) and (S>0) == (price<184)
        if n in (13,14,16):
            print(n, 'hops, margin, fee ceiling', *(float(x) for x in (H,S,S/H)))
            for scale in (1000000,100000,10000):
                p = Q(1,scale)
                margin = run(n,p)[3]
                assert (margin > 0) == (n > 13 and scale == 1000000)
                print(n,scale,'loss margin',float(margin))
