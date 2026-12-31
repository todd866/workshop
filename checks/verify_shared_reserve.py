"""Exact reserve dynamics for two precursor cues and a four-input decision."""
from itertools import product
from fractions import Fraction as F
from verify_reader_acquisition import gain, winner, benefits, neighbours, installed

U = 40000
upkeep, build = 2*U, U//5
start = upkeep+build
# A fair random choice of one of two independent fair bits. A correct
# guess pays 12. Enumerate the best actions conditional on installed bits.
def reward(mask):
    trials = list(product((0,1),repeat=2))
    successes = 0
    for j in range(2):
        groups = {}
        for row in trials:
            key = tuple(x for i,x in enumerate(row) if mask>>i&1)
            groups.setdefault(key,[]).append(row[j])
        successes += sum(max(v.count(0),v.count(1)) for v in groups.values())
    return 12*U*successes//8

income = [reward(i)-reward(0) for i in range(4)]
assert income==[0,3*U,3*U,6*U]
assert all(installed(1<<i)==4*U for i in range(16))
# Model a policy edit and a precursor installation as separate alternatives
# in a round. A new response pays for all the inputs it needs.
def before_entry(overlap,initial,deadline):
    # For each set of purchased precursor inputs keep its largest stock.
    states = {0:initial}
    first = []
    history = []
    for step in range(1,deadline+1):
        next_states = {}
        for mask,cash in states.items():
            s=mask.bit_count()
            shared=(mask&overlap).bit_count()
            expense=s*upkeep+(4-shared)*start
            for i,g in enumerate(gain):
                if cash>=expense and g>(4-shared)*start:
                    first.append((step,mask,i,cash-expense+income[mask]+g))
            for choice in (mask,mask|1,mask|2):
                expense=choice.bit_count()*upkeep+(choice^mask).bit_count()*build
                net=income[choice]-expense
                if cash>=expense and (choice==mask or net>income[mask]-s*upkeep):
                    next_states[choice]=max(next_states.get(choice,-1),cash+net)
        history.append(max(states.values()))
        states=next_states
    return first,history

for overlap in (0,1,2):
    assert not before_entry(overlap,1000*U,20)[0]
assert not before_entry(3,start-1,20)[0]
entries,stocks=before_entry(3,start,6)
assert stocks==[start,3*U,4*U,5*U,272000,352000]
assert len(entries)==4 and all(t==6 and mask==3 for t,mask,i,cash in entries)
assert sum(1<<i for t,mask,i,cash in entries)==winner
print('Prepayment stocks', [F(x,U) for x in stocks])

# Release the old income immediately after the first row. Keep only
# changes that improve on continuing the current table for one round.
def follow(p,cash):
    assert cash>=4*upkeep
    if p==winner:
        assert benefits[p]>4*upkeep
        return 1
    possible=[q for q in neighbours(p) if benefits[q]>benefits[p]]
    assert possible and all(installed(q)==4*U for q in possible)
    return sum(follow(q,cash-4*upkeep+benefits[q]) for q in possible)

assert sum(follow(1<<i,cash) for t,mask,i,cash in entries)==24
assert max(gain)<4*upkeep<2*max(gain)
# At first entry even a single round of delay prevents the next prepayment.
assert all(4*upkeep<=cash and cash+gain[i]-4*upkeep<4*upkeep for t,mask,i,cash in entries)
print('24 paths after withdrawal, one-row stall exhausts the reserve')
