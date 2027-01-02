"""Partner choice with equal time, balance and present observations."""
from verify_transfer_exit import tables, den, top, threshold, F

# Half ticks. A one-step vote compares access to the next full search.
def ready(b):
    return int(b >= 2*threshold)


def yes(ties, outside, pooled):
    return ready(pooled) > ready(outside) or (ties and ready(pooled) == ready(outside))


def access(b, partner):
    # The focal member accepts ties. A veto leaves both accounts private.
    return sum(F(w,den)*ready(k if yes(True,i,k) and yes(partner,j,k) else i)
               for w,i,j,k in tables[b])


def histories(p):
    # Two independent trials with a W focal member and a random candidate.
    # Condition each on successful renewal at the same balance.
    rows = []
    for w,i,j,k in tables[top]:
        if k != 414 or not yes(True,i,k):
            continue
        for partner,prob in ((True,p),(False,1-p)):
            if yes(partner,j,k):
                rows.append((F(w,den)*prob, ready(j), partner))
    mass = sum(q for q,_,_ in rows)
    assert mass > 0
    return mass, [(q/mass, bit, kind) for q,bit,kind in rows]


low, high = access(414,False), access(414,True)
assert high > low and low == sum(F(w,den)*ready(i) for w,i,_,_ in tables[414])
print("access S,W",float(low),float(high))
for p in (F(1,4), F(1,2), F(3,4), F(1)):
    mass, rows = histories(p)
    a_rate = p/(1+p)
    assert sum(q for q,bit,_ in rows if bit) == a_rate
    assert all(kind for _,bit,kind in rows if bit)
    assert sum(q for q,bit,kind in rows if not bit and kind) == (1-a_rate)*p
    fixed = sum(q*(high if kind else low) for q,_,kind in rows)
    chosen = sum(q*r*(high if (b if y>x else a) else low)
                 for q,x,a in rows for r,y,b in rows)
    assert chosen-fixed == a_rate*(1-a_rate)*(1-p)*(high-low)
    for err in (F(0),F(1,4),F(1,2),F(3,4),F(1)):
        noise = ((0,1-err),(1,err))
        noisy = sum(q*r*u*v*(high if (b if (y^j)>(x^i) else a) else low)
                    for q,x,a in rows for r,y,b in rows
                    for i,u in noise for j,v in noise)
        assert noisy-fixed == (1-2*err)*(chosen-fixed)
    print("W prior", p, "pair event", float(mass**2), "blind", float(fixed),
          "history", float(chosen), "gain", float(chosen-fixed))
