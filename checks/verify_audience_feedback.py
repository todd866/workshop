"""Two encounters. Reconstruct response probabilities from noisy cue bits."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter

cube = range(8)
parity = lambda x: x.bit_count()%2
order = sorted(cube,key=parity)
def adopted(reverse):
    count = 0
    for a,b,c,d in combinations(order,4):
        answers = [parity(i)^reverse for i in (a,b,c,d)]
        if a^b^c^d:
            count += 1+2*(sum(answers)!=2 or answers[0]==1)
    return F(count,210)

def observations(rate):
    table = Counter()
    for x,e,mask in product(cube,(F(1,10),F(1,5)),cube):
        k = mask.bit_count()
        mass = e**k*(1-e)**(3-k)/16
        observed = x^mask
        for weight,response in ((rate,parity(observed)),(1-rate,observed&1)):
            table[x,response==parity(x)] += weight*mass
    assert sum(table.values())==1
    return table

def collapse(table):
    out = Counter()
    for (x,match),mass in table.items():
        out[parity(x)!=(x&1),match] += mass
    return out

rates = [adopted(i) for i in (1,0)]
assert rates == [F(4,5),F(4,7)]
good,bad = map(observations,rates)
g,b = map(collapse,(good,bad))
assert [g[z]*5000 for z in product((False,True),repeat=2)] == [711,1789,1061,1439]
assert [b[z]*5000 for z in product((False,True),repeat=2)] == [615,1885,1365,1135]

# Directly compare both actions in each hidden state and transition.
def delta(x,y,r):
    return sum(prob*transition*(other-current-149)/2
               for prob,stay,flip in ((x,6216,4440),(y,4440,6216))
               for transition,current,other in ((r,stay,flip),(1-r,flip,stay)))

def policies(events):
    scores = [F(0)]
    for gain in events:
        scores += [s+gain for s in scores]
    return scores

def optimise(r):
    fine = policies(delta(good[z],bad[z],r) for z in good)
    coarse = policies(delta(g[z],b[z],r) for z in g)
    assert len(fine)==65536 and max(fine)==max(coarse)
    blind = policies(delta(sum(g[v,m] for v in (0,1)),sum(b[v,m] for v in (0,1)),r)
                     for m in (False,True))
    assert max(blind)==0
    return max(fine),fine.count(max(fine))

assert optimise(F(1))==(F(17843,1000),1)
assert optimise(F(0))==(F(78189,5000),1)
assert optimise(F(1,2))==(0,1)
for difference,total in ((304,2426),(-304,2574)):
    r=(1+F(149*total,1776*difference))/2
    assert optimise(r)==(0,16)
    print('Tie at persistence',r)
# Two independent probes of the same hidden state, then one paid decision.
two = policies(delta(F(443,1250)**k*F(807,1250)**(2-k),
                     F(495,1250)**k*F(755,1250)**(2-k),F(1))
               for k in (0,1,1,2))
assert max(two)==F('6.680432') and two.index(max(two))==8
print('One context-aware probe',optimise(F(1)), 'two unlabelled probes',max(two))

# Raw sensors see three clean bits and the actual response, not the match flag.
# Enumerate the entire policy space after each one-sensor deletion.
raw = {tuple((x>>i)&1 for i in range(3))+(parity(x)^int(not match),):
       (good[x,match],bad[x,match]) for x,match in good}
assert len(raw)==16
for missing in range(4):
    projected = Counter()
    for word,(x,y) in raw.items():
        key = word[:missing]+word[missing+1:]
        projected[key] += delta(x,y,F(1))
    scores = policies(projected.values())
    assert len(scores)==256 and max(scores)==0 and scores.count(0)==1
    print('Missing raw input',missing,'best switching gain',max(scores))
    cells = {}
    for word,(x,y) in raw.items():
        key = word[:missing]+word[missing+1:]
        a,b0 = cells.get(key,(0,0))
        cells[key] = a+x,b0+y
    slopes = {1776*(y-x)/(x+y) for x,y in cells.values()}
    if missing in (0,3):
        assert slopes=={0}
    else:
        assert slopes=={F(710400,6100),-F(710400,3900)}
assert max(1776*(y-x)/(x+y) for x,y in raw.values())==F(539904,2426)
