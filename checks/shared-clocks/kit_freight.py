"""Physical replay and finite controls for KIT_FREIGHT.md. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import islice, product
import kit_tanks as T

if not __debug__:
    raise RuntimeError("enable assertions")

M = T.K
N = 30
SIDES = (0, 1)
BANKS = range(3)
MASKS = range(8)
ORDERS = {}


def on(mask, bank):
    return (mask >> bank) & 1


def path(left, n):
    """Ask the existing contact implementation for the forced order."""
    edge = (0, 7, (left, 2-left))
    moves = []
    for _ in range(2*n):
        possible = [(s, M.contact(edge, s, (3, 1))[0]) for s in SIDES]
        (s, after), = [(s, y) for s, y in possible if y is not None]
        moves.append((s, edge[2][s]))
        edge = after
    assert edge[0] == 0
    return moves


def shipments(moves, side, actions, size=1):
    """Put a packet into storage or keep its private return. No final drain."""
    sent = delivered = spare = lost = 0
    word = iter(actions)
    for mover, _ in moves:
        if mover == side:
            if next(word):
                sent += 1
                if spare == size:
                    lost += 1
                else:
                    spare += 1
        elif spare:
            spare -= 1
            delivered += 1
    assert next(word, None) is None and sent == delivered+spare+lost
    return sent, delivered


def evaluate(n, side, mask, size=1, clip=False):
    a = d = 0
    for x in BANKS:
        moves = ORDERS[n, x]
        word = [on(mask, bank) for s, bank in moves if s == side]
        if clip and moves[-1][0] == side:
            word[-1] = 0
        aa, dd = shipments(moves, side, word, size)
        a, d = a+aa, d+dd
    return a, d


def score(n, masks, size=1, clip=False):
    a, d = map(sum, zip(*(evaluate(n, side, masks[side], size, clip) for side in SIDES)))
    return a, d, 3*d-a, 3*d-2*a


def launches():
    """Four independent phase labels, identical raw motor trace, no global start test."""
    offers = list(islice(M.drive(), 4200))
    mature = Counter()
    live = Counter()
    direct = Counter()
    for roles in T.ROLES:
        for phases in product(BANKS, repeat=4):
            edge = M.cold(phases)
            phi = list(phases)
            ready = [False, False]
            moves = []
            first_mature = None
            for _, i, dial in offers:
                mid = edge[1]
                if first_mature is None and T.mature(edge) and mid[0] == 0:
                    first_mature = mid[2][0]
                y, ok = M.fire(edge, i, dial, mutate=i in (1, 2) and roles[i-1])
                if ok:
                    if i in (1, 2) and M.protected(mid) and mid[2] is not None:
                        side = i-1
                        if phi[i] == 0:
                            ready[side] = True
                        if ready[side]:
                            moves.append((side, mid[2][side]))
                    phi[i] = (phi[i]+1) % 3
                edge = y
                if len(moves) == 2*N or all(e[1] == M.EMPTY for e in edge):
                    break
            if not moves:
                assert all(e[1] == M.EMPTY for e in edge)
                live[roles,None] += 1
                continue
            assert first_mature is not None and len(moves) == 2*N
            mature[roles,first_mature] += 1
            s, bank = moves[0]
            left = 2-bank if s else bank
            assert moves == ORDERS[N,left]
            live[roles,left] += 1
            for side, mask in enumerate((6,5)):
                a,d = shipments(moves, side, (on(mask,b) for i,b in moves if i == side))
                direct[roles,"sent"] += a
                direct[roles,"delivered"] += d
    print("maturity",mature, "local",live, "packets",direct, flush=True)
    for r in T.ROLES:
        assert [live[r,b] for b in BANKS] == [15*int(r[1])]*3
        assert live[r,None] == 81-45*int(r[1])
        assert direct[r,"sent"] == 15*4*N*int(r[1])
        assert direct[r,"delivered"] == 15*(4*N-1)*int(r[1])
    assert mature == {((False,True),1):42, ((False,True),0):3, ((True,True),1):45}


def schedules():
    count = 0
    for n in range(1, 13):
        assert score(n,(6,5)) == (4*n,4*n-1,8*n-3,4*n-3)
        assert score(n,(6,5),clip=True) == (4*n-1,4*n-1,8*n-2,4*n-1)
        for s in SIDES:
            best = [-10**6]*2
            for word in product((0,1), repeat=n):
                count += 1
                a = sum(word)
                adj = sum(i*j for i,j in zip(word,word[1:]))
                dsum = 0
                for x in BANKS:
                    moves = ORDERS[n,x]
                    attempts, d = shipments(moves,s,word)
                    assert attempts == a
                    dsum += d
                    # Even knowing the whole trajectory cannot improve on
                    # looking at the current balance and last remaining unit.
                    via_bank = [on((6,5)[s],b) for i,b in moves if i == s]
                    if moves[-1][0] == s:
                        via_bank[-1] = 0
                    aa, dd = shipments(moves,s,via_bank)
                    assert aa == dd and d <= dd
                assert dsum == 3*a-adj-(s+1)*word[-1]
                for j in SIDES:
                    best[j] = max(best[j],3*dsum-3*(1+j)*a)
            assert best[0] <= 3*n and best[1] == 3*(n//2)
    print("private words with a role",count,"individual trajectories",count*3)


def contest():
    table = {m: score(N,m) for m in product(MASKS, repeat=2)}
    order = sorted(table,key=lambda m:-table[m][3])
    assert order[0] == (6,5) and table[order[0]] == (120,119,237,117)
    assert table[order[1]][3] == 114
    path_to_win = [(0,0),(2,0),(6,0),(6,1),(6,5)]
    assert [table[m][3] for m in path_to_win] == [0,30,60,87,117]
    assert all(((l^a) + 8*(r^b)).bit_count() == 1
               for (l,r),(a,b) in zip(path_to_win,path_to_win[1:]))
    assert score(N,(7,7),2) == (180,174,342,162)
    assert score(N,(6,5),1,True) == (119,119,238,119)
    # Endogenous partner distribution. Check each comparison at both
    # extreme common terms. The difference is affine in the common term.
    for mean in (0,N):
        for a,d,_,g in table.values():
            tickets = N-F(a,6)+F(3,2)*(F(d,6)+mean)
            assert tickets == N+F(g,12)+F(3,2)*mean
            win = N+F(117,12)+F(3,2)*mean
            assert g == 117 or 600*tickets <= 599*win
    # A known starting balance restores the private timetable.
    m = ORDERS[N,1]
    words = [[on((6,5)[s],b) for i,b in m if i == s] for s in SIDES]
    assert all(w == w[:3]*(N//3) for w in words)
    assert [shipments(m,s,w) for s,w in enumerate(words)] == [(20,20),(20,19)]
    assert m[-1][0] == 1
    words[1][-1] = 0
    assert shipments(m,1,words[1]) == (19,19)
    # Two consecutive lead observations identify the next balance.
    for s in SIDES:
        lookup = {}
        for x in BANKS:
            moves = ORDERS[N,x]
            observed = [i==s for i,_ in moves[::2]]
            bank = [b for i,b in moves if i == s]
            for j in range(2,N):
                key = tuple(observed[j-2:j])
                assert lookup.setdefault(key,bank[j]) == bank[j]
        assert len(lookup) == 3
    print("64 masks, mutation path, two sensors, known start and two slots passed")


if __name__ == "__main__":
    ORDERS.update({(n,x): path(x,n) for n in [*range(1,13), N] for x in BANKS})
    contest()
    launches()
    schedules()
