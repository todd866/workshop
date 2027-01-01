"""Exact opening-order and payment audit for KIT_OPENING.md. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
import sys

import kit_routing as R

if not __debug__:
    raise RuntimeError("enable assertions")
K = R.K
M = K.K
CYCLE = tuple(K.local_cycle(M.LOADS[1]))
LEFT, RIGHT = (1, 2, 4), (0, 3, 5)
MASKS = range(1, 8)
FEES = range(2, 11, 2)
BINS = (0, 2)
ALL = tuple(product((0, 1), repeat=2))


def mover(j):
    return 1 if j in LEFT else 2


def hit(slots, mask, start):
    return next(i for i in range(6) if (start+i) % 6 in slots and
                mask >> slots.index((start+i) % 6) & 1)


def order(l, r, sender):
    return tuple(int((hit(LEFT,l,b) < hit(RIGHT,r,b)) == (sender == 1)) for b in BINS)


def slot_checks():
    # Paid YY can first be entered only through a low that brings the ends level.
    assert {M.contact((gap,3,None),side,(3,1))[0]
            for gap,side in ((1,0),(2,1))} == {CYCLE[0],CYCLE[2]}
    for j,x in enumerate(CYCLE):
        a=mover(j)-1
        assert M.contact(x,a,(3,1))[0] == CYCLE[(j+1)%6]
        assert M.contact(x,1-a,(3,1))[0] is None
    for a,slots in enumerate((LEFT,RIGHT)):
        assert len({(CYCLE[j][0],CYCLE[j][2][a]) for j in slots}) == 3
    hist=Counter(order(l,r,2) for l,r in product(MASKS,repeat=2))
    assert hist == {(1,1):10, (1,0):20, (0,1):5, (0,0):14}
    assert sum(order(l,r,1)==(1,1) and l.bit_count()==r.bit_count()==1
               for l,r in product(MASKS,repeat=2)) == 3
    print("R sends, first write before read (entry 0, entry 2)",dict(hist))


def trace(role, gaps, rec):
    """No decisions or extra funds until both endpoints have usable local slots."""
    x=tuple((g,0,None) for g in gaps)
    rules=(False,*role,False)
    events=[]
    spent=[0]*4
    for n,(_,i,dial) in enumerate(R.OFFERS,1):
        y,ok=M.fire(x,i,dial,mutate=rules[i])
        if ok:
            spent[i]+=K.DEG[i]
            if i in (1,2) and x[1] in CYCLE:
                j=CYCLE.index(x[1])
                assert i == mover(j)
                events.append((j,tuple(spent)))
        x=y
        if len(events)==6 or all(e[1]==M.EMPTY for e in x):
            break
    if not events:
        assert not K.mature(rec[1]) and n==rec[0] and tuple(spent)==rec[2]
        assert all(e[1]==M.EMPTY for e in x)
        return None
    b=events[0][0]
    assert b in BINS and [j for j,_ in events]==[(b+i)%6 for i in range(6)]
    assert n<=rec[0] and K.mature(rec[1])
    return b,tuple(events)


def launches():
    out=[]
    for i,row in enumerate(R.BORN):
        for gaps,rec in zip(K.STARTS,row):
            window=trace(K.ROLES[i],gaps,rec)
            assert all(v<=cap for v,cap in zip(rec[2],(200,110,110,200)))
            out.append((i,gaps,rec,window))
    stats=Counter((i,w[0] if w else None) for i,_,_,w in out)
    assert stats=={(0,None):27,(1,None):12,(1,0):14,(1,2):1,
                   (2,None):27,(3,None):12,(3,0):13,(3,2):2}
    caps=[max(w[1][-1][1][i] for *_,w in out if w) for i in K.SITES]
    assert caps==[20,56,100,65]
    print("launches",dict(stats),"max bills through six contacts",caps)
    return out


def initial(u,v):
    return (200,120+50*u,120+50*v,200)


def net(base,sender,m,w,fee):
    return tuple(b+20*(i==2-w)-fee*m*(i==sender) for i,b in enumerate(base))


def prefix_check():
    # Direct state machine at selected accepted contacts, no access to a global round.
    total=0
    unique={w for *_,w in RUNS if w}
    for (b,events),s,l,r in product(unique,(1,2),MASKS,MASKS):
        for u,v,m,w0,w1 in product((0,1),repeat=5):
            fuel=list(initial(u,v))
            paid=[0]*4
            sent=read=False
            cell=0
            w=None
            for j,cost in events:
                for i in K.SITES:
                    fuel[i]-=cost[i]-paid[i]
                    assert fuel[i]>=0
                paid=cost
                i=mover(j)
                mask,slots=(l,LEFT) if i==1 else (r,RIGHT)
                if mask >> slots.index(j) & 1:
                    if i==s and not sent:
                        sent=True
                        cell ^= m
                        fuel[i]-=10*m
                        assert fuel[i]>=0
                    if i!=s and not read:
                        read=True
                        w=(w0,w1)[cell]
                        fuel[2-w]+=20
            assert sent and read and w==(w0,w1)[m*order(l,r,s)[b//2]]
            assert tuple(x+y for x,y in zip(fuel,paid))==net(initial(u,v),s,m,w,10)
            total+=1
    print(total,"escrow replays at maximum fee over",len(unique),"distinct contact histories")
    # A local counter is sufficient once the joint gate exists.
    for _,_,_,window in RUNS:
        if window:
            ends=[mover(j) for j,_ in window[1]]
            assert ends.index(1)<[j for j,i in enumerate(ends) if i==2][1]
    # A persistent mailbox already available at birth lets independent timers
    # tie the winning score on THIS drive. Site 1 is offered first.
    assert [i for _,i,_ in R.OFFERS[:5]]==[1,1,1,2,1]
    for j,ds,rec,_ in RUNS:
        x=tuple((g,0,None) for g in ds)
        rules=(False,*K.ROLES[j],False)
        for t,(_,i,dial) in enumerate(R.OFFERS[:4],1):
            x,ok=M.fire(x,i,dial,mutate=rules[i])
            if t in (1,4):
                assert ok
        # At most six packets spent at 1 and two at 2, so the early
        # transaction can use exactly the same full allocation as settlement.


@cache
def bills(fuel):
    """For each total allocation, compare rotor order with independent settlement."""
    rows=[[0]*6 for _ in BINS]
    base=[[0]*2 for _ in range(4)]
    for j,gaps,rec,w in RUNS:
        role=K.ROLES[j]
        _,x,cost,pay=rec
        got=K.settle(rec,fuel)
        if w:
            assert K.direct(R.OFFERS,fuel,F(1),role,gaps)==got
            cap=tuple((b-c)//d for b,c,d in zip(fuel,cost,K.DEG))
            _,left,_=K.finish(x,cap)
            work=tuple(c-l for c,l in zip(cap,left))
            assert R.physical_counts(rec,fuel,role)==work
            a=w[0]//2
        else:
            # No timed action. A dead path gives no more receipts, with or without escrow.
            assert got==pay and K.settle(rec,initial(0,0))==pay
            a=0
        if j in (0,2):
            base[j][0]+=got[1]
            base[j][1]+=got[2]
        else:
            rows[a][j-1]+=got[1]
            rows[a][j]+=got[2]
            if w:
                rows[a][4+j//2]+=min(work)
    assert base[0]==base[2]==[836,144]
    return tuple(map(tuple,rows))


def lookup(s,fee,u,v,m,w,b):
    return bills(net(initial(u,v),s,m,w,fee))[b]


def plus(rows):
    return tuple(map(sum,zip(*rows)))


def scored(s,fee,t,z,shuffle=False):
    bits=R.WORDS[z]
    rows=[]
    for u,v in R.CUES:
        local,other=(u,v) if s==1 else (v,u)
        for b in range(2):
            m=bits[local]
            heard=(bits[1-local] if shuffle else m)*t[b]
            w=bits[2+2*other+heard]
            rows.append(lookup(s,fee,u,v,m,w,b))
    return plus(rows)


def H(x):
    return x[2]+x[3]


def C(x):
    return x[0]+x[1]


def data(fee,s,b):
    # In Lean the low bit of the address is the mark. Coordinates are (u,v,w,m).
    rows=[lookup(s,fee,u,v,m,w,b) for u,v,w,m in product((0,1),repeat=4)]
    return "def a%d%d%d : List Bill := [\n%s]"%(fee,s,b,
        ",\n".join("  "+", ".join(str(x[:4]) for x in rows[i:i+4]) for i in range(0,16,4)))


def check(fee):
    table={(s,t,z):scored(s,fee,t,z) for s,t,z in product((1,2),ALL,range(64))}
    best=table[1,(1,1),18]
    costs=[]
    for (s,t,z),row in table.items():
        c,d,g,h,fa,aa=row
        assert 81000<=C(row)<=95000 and 59000<=H(row)<=74000
        assert d-576>=6500 and H(row)-c-576>=6500 and d+2768<c
        assert aa>=1561
        if z<16:
            assert H(row)<=71924 and fa<=2794 and aa<=2054
        if (s,t,z)!=(1,(1,1),18):
            assert H(row)+84<=H(best)
        # Independent binary mark read, marginal frequency unchanged, fee stays local.
        # Every delivery uses either its own or the complementary mark with equal weight.
        randomised=F(H(row)+H(scored(s,fee,t,z,True)),2)
        costs.append(randomised)
    top=max(costs)
    print("independent mark",top,list(table)[costs.index(top)])
    assert top=={2:72068,4:72068,6:72068,8:72056,10:71984}[fee]
    # Give a silent rival the entry, direction and a new local rule in EACH branch.
    # Also grant an arbitrary one-way code per entry (including either direction).
    conditional=[]
    for b in (0,1):
        sub=[]
        for s,z in product((1,2),range(64)):
            bits=R.WORDS[z]
            cells=[]
            for u,v in R.CUES:
                local,other=(u,v) if s==1 else (v,u)
                m=bits[local]
                w=bits[2+2*other+m]
                cells.append(lookup(s,fee,u,v,m,w,b))
            sub.append((z,plus(cells)))
        silent=[row for z,row in sub if z<16]
        conditional.append((max(map(H,silent)),max(r[4] for r in silent),
                            max(r[5] for r in silent),max(H(r) for _,r in sub)))
    assert plus(conditional)==(72296,2794,2063,H(best))
    assert top < 72296 < H(best)
    assert best[5]>=2084
    wins=0
    for s,l,r,z in product((1,2),MASKS,MASKS,range(64)):
        t=order(l,r,s)
        wins+=H(table[s,t,z])==H(best)
    assert wins==14
    old=max(H(row) for (s,t,z),row in table.items() if s==2 and t==(1,1))
    bad=max(H(row) for (s,t,z),row in table.items() if t!=(1,1))
    # Always timely, same bundle destination, changing only which full seller sends.
    costs_by_cue=[]
    for s,z in ((1,18),(2,20)):
        losses=[]
        for u,v in R.CUES:
            bits=R.WORDS[z]
            m=bits[u if s==1 else v]
            w=bits[2+2*(v if s==1 else u)+m]
            assert w==(1-u)*v
            def earn(paid):
                return sum(H(lookup(s,fee,u,v,paid,w,b)) for b in (0,1))
            losses.append(earn(0)-earn(m))
        costs_by_cue.append(losses)
    assert H(best)==73448-sum(costs_by_cue[0])
    assert H(table[2,(1,1),20])==73448-sum(costs_by_cue[1])
    print("price",fee,"winner",best,"old direction / mistimed / scrambled ceilings",old,bad,max(costs),
          "AA pulse losses (L, R)",costs_by_cue)
    return table


if __name__=="__main__":
    slot_checks()
    RUNS=launches()
    prefix_check()
    blocks=[]
    for fee in FEES:
        table=check(fee)
        for s,b in product((1,2),range(2)):
            blocks.append(data(fee,s,b))
        for u,v,m,w,s in product((0,1),(0,1),(0,1),(0,1),(1,2)):
            a=net(initial(u,v),s,m,w,fee-1)
            b=net(initial(u,v),s,m,w,fee)
            assert tuple(x//d for x,d in zip(a,K.DEG))==tuple(x//d for x,d in zip(b,K.DEG))
    print("allocations",bills.cache_info().currsize,"x 30 live and 78 failed launches")
    text="\n\n".join(blocks)
    if sys.argv[1:]==["--emit"]:
        print("-- BEGIN OPENINGS\n"+text+"\n-- END OPENINGS")
    else:
        lean=Path(__file__).with_name("KitOpening.lean").read_text()
        assert lean.split("-- BEGIN OPENINGS\n")[1].split("\n-- END OPENINGS")[0]==text
        print("All 320 receipt rows agree with Lean")
