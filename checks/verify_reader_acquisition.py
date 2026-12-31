"""Price all deterministic policies with installed inputs or adaptive reads."""
from fractions import Fraction as F
from functools import cache
from verify_audience_feedback import raw, delta

words = sorted(raw)
mass = [int(40000*sum(raw[w])/2) for w in words]
gain = [int(40000*delta(*raw[w],F(1))) for w in words]
assert sum(mass)==40000
assert all(g==40000*delta(*raw[w],F(1)) for w,g in zip(words,gain))
all_rows = (1<<16)-1
cuts = [sum(1<<i for i,w in enumerate(words) if w[j]) for j in range(4)]

@cache
def total(rows):
    return sum(mass[i] for i in range(16) if rows>>i&1)

@cache
def reads(rows,active):
    if active==0 or rows==active:
        return 0
    return total(rows)+min(reads(rows&cut,active&cut)+reads(rows&~cut,active&~cut)
                           for cut in cuts if 0 < rows&cut < rows)

def installed(policy):
    return 40000*sum(any(((policy>>i)^(policy>>(i^bit)))&1 for i in range(16))
                     for bit in (1,2,4,8))

def gross(policy):
    return sum(gain[i] for i in range(16) if policy>>i&1)

policies = range(1<<16)
benefits = list(map(gross,policies))
winner = max(policies,key=benefits.__getitem__)
assert winner.bit_count()==4 and benefits[winner]==4*178430
assert all(g==178430 or g<0 for g in gain)
fixed = list(map(installed,policies))
adaptive = [reads(all_rows,p) for p in policies]

# A policy uses the raw input only when changing that input can alter its response.
# Check the upper bounds for every policy, including those with negative benefit.
assert all(fixed[p]==160000 for p in policies if benefits[p]>0)
assert all(120000*b <= 713720*c for b,c in zip(benefits,adaptive))
assert [p for p in policies if benefits[p]>0 and 120000*benefits[p]==713720*adaptive[p]]==[winner]
assert min(adaptive[1<<i] for i in range(16) if gain[i]>0)==75000
useful=[p for p in policies if p&winner==p]
assert len(useful)==16
for p in useful:
    assert adaptive[p] in ({0},{75000},{80000,84400,110000},{115000},{120000})[p.bit_count()]
    for i in range(16):
        q=p^(1<<i)
        if q in useful and q>p and p:
            assert 0<=adaptive[q]-adaptive[p]<=35000

def neighbours(p):
    return (p^(1<<i) for i in range(16))

def paths(net,p):
    better=[q for q in neighbours(p) if net[q]>net[p]]
    if not better:
        return [p]
    return [end for q in better for end in paths(net,q)]

for costs,expected in ((fixed,(2,2,8,9)),(adaptive,(1,2,2,6))):
    for price,count in zip((2,3,5,6),expected):
        net = [b-price*c for b,c in zip(benefits,costs)]
        peaks = [p for p in policies if all(net[p]>net[q] for q in neighbours(p))]
        assert len(peaks)==count and winner in peaks
        target = winner if net[winner]>0 else 0
        assert [p for p in policies if net[p]==net[target]]==[target]
        assert max(net)==net[target]
        outcomes=paths(net,0)
        assert outcomes==([winner]*24 if costs is adaptive and price==2 else [0])
        print('installed' if costs is fixed else 'read',price,'strict peaks',count,
              'best net',net[target],'paths from staying',len(outcomes),'end',outcomes[0])
