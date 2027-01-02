"""Exact two-scale contests among uniformly remixed groups."""
from verify_transfer_founders import F, examples, policies, levels, intercept, mix, group, coefficients, founder, group_mean


def differences(pay):
    return [22*(founder(pay,k)-group_mean(pay,k))/(22-k) for k in range(1,22)]


def fixation(gaps,B):
    term = total = F(1)
    for d in gaps:
        assert abs(d)<B
        term *= (B-d)/(B+d)
        total += term
    return 1/total



def directed(matrix,s,t):
    # t in a resident population s. Coefficients are relative to s.
    delta = {x:int(x in t)-int(x in s) for x in levels}
    a = sum(delta[x]*(intercept(x)+sum(mix(matrix[x,y]) for y in s))
            for x in levels)
    b = sum(delta[x]*delta[y]*mix(w) for (x,y),w in matrix.items())
    c = 22*sum(delta[x]*(group(x)+sum(matrix[x,y][1] for y in s))
               for x in levels)
    d = 11*sum(delta[x]*delta[y]*w[1] for (x,y),w in matrix.items())
    return a,b,c,d


def potential(matrix,s):
    return sum(intercept(x) for x in s)+F(1,2)*sum(mix(matrix[x,y]) for x in s for y in s)


def linear(pay,B):
    gaps = differences(pay)
    w = founder(pay,22)
    assert abs(w)<B
    forward = fixation(gaps,B)
    reverse = fixation([-d for d in reversed(gaps)],B)
    return (B+w)*forward/((B-w)*reverse)


for matrix in examples:
    values = {s:potential(matrix,s) for s in policies}
    assert max(values,key=values.get)==tuple(levels)
    for s in policies:
        for t in policies:
            if s==t:
                continue
            pay = directed(matrix,s,t)
            assert sum(differences(pay))+founder(pay,22)==22*(values[t]-values[s])
    print("directed pairs",len(values)*(len(values)-1))
    pay = coefficients(matrix,(2,3),F(1,10))
    gaps = differences(pay)
    w = founder(pay,22)
    assert min(gaps)>0 and sum(gaps)+w<0
    print("local, external, combined",float(sum(gaps)),float(w),float(sum(gaps)+w))
    pay = directed(matrix,(),tuple(levels))
    assert pay==coefficients(matrix,tuple(levels),F(1,10))
    assert sum(differences(pay))==F(151468,25)
    assert founder(pay,22)==-4504
    low,high = linear(pay,5000),linear(pay,10000)
    print("linear odds",float(low),float(high))
    assert low<1<high
