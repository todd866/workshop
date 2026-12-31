"""All successive binary refinements of a four-answer record with the count retained."""
from itertools import product
from fractions import Fraction as F

bits=list(product((0,1),repeat=4))
def loss(group):
    return sum(min(sum(col),len(group)-sum(col)) for col in zip(*group))

def refinements(group):
    # The first item gets bit zero to remove bit-label symmetry.
    for tail in product((0,1),repeat=len(group)-1):
        sides=(0,)+tail
        yield tuple(tuple(w for w,b in zip(group,sides) if b==i) for i in set(sides))

def paths(group, depth):
    if depth==0:
        return {():()} if len(group)==1 else {}
    result={}
    for children in refinements(group):
        for sub in product(*(paths(g,depth-1).items() for g in children)):
            key=(sum(map(loss,children)),)+tuple(map(sum,zip(*(pair[0] for pair in sub))))
            result[key]=(children,tuple(pair[1] for pair in sub))
    return result

groups=[tuple(w for w in bits if sum(w)==k) for k in range(5)]
scores={}
for configuration in product(*(paths(g,3).items() for g in groups)):
    points=(64-sum(map(loss,groups)),)+tuple(64-sum(t) for t in zip(*(p[0] for p in configuration)))
    scores[points]=configuration

def bottleneck(s):
    return min(F(b-a,b) for a,b in zip(s,s[1:]))

best=max(scores,key=bottleneck)
print(len(scores),best,bottleneck(best))
print([max(s[i] for s in scores) for i in range(4)])
print([s for s in scores if bottleneck(s)==bottleneck(best)])

def competitive(s,d):
    # Each extra bit costs d per member, after pool allocation.
    return [i for i,a in enumerate(s) if all(F(b-a,a)<=d*(j-i) for j,b in enumerate(s))]
print('first best',max((bottleneck(s),s) for s in scores if s[1]==52))
print('greedy',max(scores))
print('uninvadable levels along each path at cost 0.1',competitive(best,F(1,10)),competitive(max(scores),F(1,10)))

assert len(scores)==40
assert max(scores)==(44,52,56,64)
assert [s for s in scores if s[1]==52]==[max(scores)]
assert [s for s in scores if bottleneck(s)==F(3,28)]==[(44,50,56,64)]
assert max(map(bottleneck,scores))==F(3,28)
assert all(s[2]%2==0 for s in scores)


# Check each retained witness against actual answers to the novel contexts.
# The parity of the other three bits is the parity of the count XOR the omitted bit.
def replay(tree):
    nodes=[(group,entry[1]) for group,entry in zip(groups,tree)]
    for depth in range(4):
        assert sorted(w for group,_ in nodes for w in group)==bits
        hits=0
        for group,_ in nodes:
            assert len(set(map(sum,group)))==1
            for excluded in range(4):
                ones=sum((sum(w)-w[excluded])%2 for w in group)
                hits+=max(ones,len(group)-ones)
        yield hits
        if depth<3:
            nxt=[]
            for group,(children,trees) in nodes:
                assert len(children)<=2
                assert sorted(w for child in children for w in child)==sorted(group)
                nxt.extend(zip(children,trees))
            nodes=nxt
for s,tree in scores.items():
    assert tuple(replay(tree))==s

# Control without requiring the final code to refine a single bit more.
def free_loss(g,depth):
    if not depth:
        return loss(g)
    return min(sum(free_loss(h,depth-1) for h in halves) for halves in refinements(g))
assert [64-sum(free_loss(g,d) for g in groups) for d in range(3)]==[44,52,61]
assert competitive(best,F(1,10))==[3]
assert competitive((44,52,61,64),F(1,10))==[2]

def greedy_loss(group):
    return min((sum(map(loss,halves)),sum(free_loss(h,1) for h in halves)) for halves in refinements(group))
assert tuple(64-sum(v) for v in zip(*(greedy_loss(g) for g in groups)))==(52,56)
