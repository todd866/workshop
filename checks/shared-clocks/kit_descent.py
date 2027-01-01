"""Independent exact checks of first offers, receipt ordering and lineage laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

JOBS = {"A": F(5,7), "B": F(8,11)}


def parent(types, ex=0, ey=0, ea=0, eb=0):
    x = [F(13,14)+ex, F(13,14)+ey]
    q = [JOBS[i]+e for i,e in zip(types,(ea,eb))]
    cash, receipts, slots = 12, [], []
    for n in range(1,251):
        filled = False
        for opportunity in range(3):
            for i,t in enumerate(types):
                if x[i] >= q[i]:
                    if opportunity == 2:
                        receipts.append(t)
                    else:
                        filled = True
                x[i] = (x[i]-q[i]) % 1
        cash += 5*filled - 3
        if cash < 0:
            return n,slots
        if cash >= 144:
            slots.append((n,cash,"".join(receipts)))
            cash,receipts = 12,[]
    return None,slots


def mixed(w,shift):
    n = len(w)
    if shift is None:
        pairs = [(w[i],w[j]) for i in range(n) for j in range(n) if i != j]
    elif shift == 0:  # i.i.d. labels, paying from different receipts
        pairs = list(product(w,repeat=2))
    else:
        pairs = [(w[i],w[(i+shift)%n]) for i in range(n)]
    for i in (0,1):
        assert F(sum(z[i] == 'B' for z in pairs),len(pairs)) == F(w.count('B'),n)
    hist = Counter(pairs)
    assert hist['A','B'] == hist['B','A']
    return F(2*hist['A','B'],len(pairs))


def check():
    assert parent('AA') == (91,[])
    assert parent('BB') == (50,[])
    family = {k:parent(k) for k in ('AB','BA','AA','BB')}
    for types,ref in family.items():
        for signs in product((-1,1),repeat=4):
            err = [F(x,1000) if i<2 else F(x,50000) for i,x in enumerate(signs)]
            assert parent(types,*err) == ref
    print("64 perturbation corners, AA stops at 91, BB at 50")
    windows = []
    for t in ('AB','BA'):
        stop,slots = family[t]
        assert stop is None and [(n,cash) for n,cash,_ in slots] == [(121,144),(250,145)]
        words = [w for _,_,w in slots]
        assert [(w.count('A'),w.count('B')) for w in words] == [(34,33),(37,35)]
        windows.append(words)
    limits = {1:F(677,989), 4:F(0), None:F(2417,44030), 0:F(0)}
    for rule,expected in limits.items():
        cases = [(mixed(a,rule),mixed(b,rule)) for a,b in windows]
        (p0,q),(p1,q1) = cases
        assert q == q1
        p = (p0+p1)/2
        survive = max(0,(p+q-1)/(p*q))
        assert survive == expected
        # Independent check of the two-orientation recurrence by direct enumeration.
        def next_round(x):
            return sum(1-(1-a*x)*(1-b*x) for a,b in cases)/2
        assert next_round(survive) == survive
        for x in (F(0),F(1,7),F(1,2),F(1)):
            assert next_round(x) == (p+q)*x-p*q*x*x
        print("offset",rule,"two cases",cases,"mean",p+q,"survival",survive)
    # There is no scheduling asymmetry in counting which orientation wins.
    for rows in windows:
        for w in rows:
            hits = sum(mixed(w,i) for i in range(1,len(w)))
            assert hits/(len(w)-1) == mixed(w,None)
    print("All nonzero offsets recover the distinct-receipt control on averaging")


if __name__ == "__main__":
    check()
