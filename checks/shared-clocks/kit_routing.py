"""Exact four-site contest. Run with Python 3.10+ next to kit_tanks and kit_drive."""
from fractions import Fraction as F
from functools import cache
from itertools import islice, product
from pathlib import Path
import kit_tanks as K

BITS = (0, 1)
CUES = tuple(product(BITS, repeat=2))
WORDS = tuple(product(BITS, repeat=6))
TARIFFS = range(0, 11, 2)
BORN = K.grid(True)
OFFERS = tuple(islice(K.K.drive(), 4200))


def tanks(u, v, w, m, price):
    return 200, 120 + 50*u + 20*w, 120 + 50*v + 20*(1-w) - price*m, 200


def physical_counts(rec, fuel, roles):
    """Replay the mature suffix in actual motor order, counting accepted offers."""
    n, x, cost, _ = rec
    left = [b-c for b,c in zip(fuel,cost)]
    moved = [0]*4
    rules = (False, *roles, False)
    for j in range(n, len(OFFERS)):
        _, i, dial = OFFERS[j]
        if left[i] < K.DEG[i]:
            continue
        y, hit = K.K.fire(x, i, dial, mutate=rules[i])
        if hit:
            left[i] -= K.DEG[i]
            moved[i] += 1
            x = y
    assert all(left[i] < K.DEG[i] for i,_,_ in K.choices(x))
    return tuple(moved)


@cache
def receipts(fuel):
    """Confirm the entire closure against actual local offers, including dead ends."""
    assert min(fuel) >= 110
    table = K.totals(BORN, fuel)
    assert table[0] == table[2] == (20, 836, 144, 0)
    rounds = [0,0]  # FA and AA, independently of receipts
    for roles, row in zip(K.ROLES, BORN):
        live = 0
        for ds, rec in zip(K.STARTS, row):
            assert K.direct(OFFERS, fuel, F(1), roles, ds) == K.settle(rec, fuel)
            _, x, cost, _ = rec
            if K.mature(x):
                live += 1
                assert roles[1]
                cap = tuple((b-c)//d for b,c,d in zip(fuel,cost,K.DEG))
                _, left, _ = K.finish(x, cap)
                moves = tuple(c-l for c,l in zip(cap,left))
                assert moves == physical_counts(rec, fuel, roles)
                rounds[int(roles[0])] += min(moves)
        assert live == 15*int(roles[1])
    return (*table[1][1:3], *table[3][1:3], *rounds)


def score(rows, policy):
    """The ordered bits are s(0),s(1),r(00),r(01),r(10),r(11)."""
    chosen = []
    for u,v in CUES:
        m = policy[v]
        w = policy[2 + 2*u + m]
        chosen.append(rows[u,v,w,m])
    return tuple(map(sum, zip(*chosen)))


def certificate(rows, price):
    # One Lean data block per tariff in lexicographic (u,v,w,m) order.
    lines = ["    " + ", ".join(str(rows[u,v,w,m][:4]) for w,m in CUES)
             for u,v in CUES]
    return "def t%d : List Bill := [\n%s]" % (price, ",\n".join(lines))


def old_control():
    gains = []
    for u,v in CUES:
        l,r = [receipts(K.allot(m ^ u ^ v, u, v)) for m in BITS]
        gains.append((sum(r[:2])-sum(l[:2]),sum(r[2:4])-sum(l[2:4])))
    assert gains == [(720,444),(876,600),(2328,864),(2748,1272)]
    # Every single context strictly benefits, at every p>0.
    assert all(min(g) > 0 for g in gains)
    print("original routing gains (FA,AA)", gains)


def energy(x):
    c,d,g,h = x[:4]
    return c+d,g+h


def certify(price, rows):
    table = [score(rows, policy) for policy in WORDS]
    peak = max(energy(x)[1] for x in table)
    winners = [i for i,x in enumerate(table) if energy(x)[1] == peak]
    assert winners == ([20,40] if price == 0 else [20] if price <= 6 else [0,1,4,5])
    assert len(set(table[i] for i in winners)) == 1
    ctop,htop = energy(table[winners[0]])
    for i, x in enumerate(table):
        c,d,g,h = x[:4]
        C,H = energy(x)
        assert 81000 <= C <= 95000 and 59000 <= H <= 74000
        assert min(d-576,H-c-576) >= 6500 and d-c+2768 < 0
        if i not in winners:
            assert H+144 <= htop
            # Check the two endpoints of the linear comparison after removing p.
            for p in (F(999,1000), F(1)):
                assert (ctop-C)*(1-p)+(htop-H)*p >= 129
    assert max(energy(x)[1] for x in table[:16]) == 71924
    gain = max(energy(x)[1] for x in table[16:])-71924
    assert gain == (1524,1164,504,156,-324,-744)[price//2]
    assert max(x[4] for x in table[:16]) == 2794
    assert max(x[5] for x in table[:16]) == 2054
    print(price, "best", winners, "best emitting minus best silent",gain,
          "shared AA moves, best vs 000000",table[winners[0]][5],table[0][5])
    if price == 2:
        assert table[0] == table[4]
        assert energy(table[16]) == (88768,71780)
        assert table[20][:4] == (55816,36720,44104,28984)
        assert all(energy(table[i])[1] <= 71924 for i in (1,2,4,8,16,32))
        assert all(energy(table[i])[1] <= 71924 for i in range(64)
                   if WORDS[i][0] == WORDS[i][1])
        assert min(x[5] for x in table) == 1741 and table[20][5] == 2095
        assert table[8][4] == 2794
        print("price 2 (c,d,g,h,FA and AA shared moves)",{i:table[i] for i in (0,4,16,20,40)})
    return table


def mutate(z, site):
    return z ^ (1 << site)


def local_controls():
    # Gates on a retained control, a message bit, and a swap register.
    # No use of the remote input v except through the message bit.
    for policy in WORDS:
        for u,v,m,w in product(BITS, repeat=4):
            x = m ^ policy[v]
            y = w ^ policy[2+2*u+x]
            assert (x ^ policy[v], y ^ policy[2+2*u+x]) == (m,w)
    # All masks are involutions. The six nonzero choices are neighbours.
    for z in range(64):
        assert len({mutate(z,j) for j in range(6)}) == 6
        assert all(mutate(mutate(z,j),j)==z for j in range(6))
    assert mutate(mutate(0,2),4)==20
    # For even grants an odd pulse fee leaves exactly the same affordable
    # moves as the next even fee. Site 2 always spends two per accepted move.
    for u,v,w,m in product(BITS,repeat=4):
        for price in range(1,10,2):
            assert tanks(u,v,w,m,price)[2]//2 == tanks(u,v,w,m,price+1)[2]//2


def exact_birth(table):
    # Audit one full election including mutations, independent of the bound.
    mu = F(1,200000)
    for p in (F(0), F(1,7), F(999,1000), F(1)):
        for support in ((0,), (4,16), (0,20,40), tuple(range(64))):
            masses = [F(0)]*64
            A = D = F(0)
            for i in support:
                c,d,g,h = table[i][:4]
                w = 3920*(1-p)+(c+d)*p*(1-p)+(g+h)*p*p
                z = (3344+d)*p*(1-p)+(g+h)*p*p
                assert z-p*w == p*(1-p)*((d-576)*(1-p)+(g+h-c-576)*p)
                A += (1-2*mu)*z+mu*w
                D += w
                masses[i] += (1-6*mu)*w
                for j in range(6):
                    masses[mutate(i,j)] += mu*w
            assert sum(masses)==D and 0 < A < D
            assert A/D >= min(F(999,1000),p*F(100001,100000))
            if p >= F(999,1000):
                high = max(energy(x)[1] for x in table)
                win = {i for i,x in enumerate(table) if energy(x)[1]==high}
                x = F(len(win.intersection(support)),len(support))
                y = sum(masses[i] for i in win)/D
                assert y*(599+x) >= 600*(1-6*mu)*x
                assert y >= min(F(49,50),x*F(1000001,1000000))


if __name__ == "__main__":
    local_controls()
    old_control()
    blocks = []
    for price in TARIFFS:
        rows = {z:receipts(tanks(*z, price)) for z in product(BITS, repeat=4)}
        blocks.append(certificate(rows, price))
        if price == 2:
            counts = {k:(x[4],x[5],0,0) for k,x in rows.items()}
            blocks.append(certificate(counts, 2).replace("def t2", "def work"))
        exact_birth(certify(price, rows))
    print(receipts.cache_info().currsize, "fuel vectors x 108 direct launches")
    lean = Path(__file__).with_name("KitRouting.lean")
    block = "\n\n".join(blocks)
    assert lean.read_text().split("-- BEGIN BILLS\n")[1].split("\n-- END BILLS")[0] == block
    print("Lean input matches all 96 receipt rows and 16 shared-round rows")
