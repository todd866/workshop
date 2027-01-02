"""Uniform founder clusters and a private-versus-group selection comparison."""
from verify_transfer_repertoire import F, examples, levels, policies, weight, intercept, mix, group

pi = {x:weight[x]/sum(weight.values()) for x in levels}


def coefficients(matrix,rule,q,shared=True):
    mean = sum(pi[x] for x in rule)
    def fixed(u):
        a = sum(intercept(x)*u[x] for x in levels)
        b = sum(mix(matrix[x,y])*u[x]*u[y] for x,y in matrix)
        c = sum(group(x)*u[x] for x in levels)
        d = sum(matrix[x,y][1]*u[x]*u[y] for x,y in matrix)/2
        return a,b,22*c,22*d
    if not shared:
        return fixed({x:q*int(x in rule)+(1-q)*mean for x in levels})
    truth = fixed({x:F(x in rule) for x in levels})
    redraw = fixed(dict.fromkeys(levels,mean))
    return tuple(q*t+(1-q)*r for t,r in zip(truth,redraw))


def founder(pay,k):
    a,b,c,d = pay
    j = k-1
    return a+(b-a+c)*j/21+(d-b)*j*(j-1)/420


def group_mean(pay,k):
    a,b,c,d = pay
    return c*k/22+d*k*(k-1)/(22*21)


def pair(matrix,s,t,q):
    u,v = [dict.fromkeys(levels,0) for _ in range(2)]
    for rule,z in ((s,u),(t,v)):
        mean = sum(pi[x] for x in rule)
        for x in levels:
            z[x] = q*int(x in rule)+(1-q)*mean
    a = sum(intercept(x)*(u[x]+v[x])/2 for x in levels)
    c = sum(group(x)*(u[x]+v[x])/2 for x in levels)
    b = sum(mix(matrix[x,y])*u[x]*v[y] for x,y in matrix)
    d = sum(matrix[x,y][1]*u[x]*v[y] for x,y in matrix)/2
    return a,b,22*c,22*d


for i,matrix in enumerate(examples):
    margins = []
    for j,s in enumerate(policies):
        for t in policies[j:]:
            p0,pm,p1 = [pair(matrix,s,t,q) for q in (F(0),F(1,2),F(1))]
            if not t:
                continue
            if s==t:
                assert pm==coefficients(matrix,s,F(1,2),False)
            for k in range(1 if s==t else 2,23):
                l,m,r = [founder(pay,k) for pay in (p0,pm,p1)]
                margins.append((max(l,2*m-(l+r)/2,r),s,t,k))
    assert max(margins)[0]<0
    print("largest",float(max(margins)[0]),max(margins)[1:])
    pay = coefficients(matrix,(2,3),F(1,10))
    assert all(founder(pay,k)>group_mean(pay,k) for k in range(1,22))
    assert group_mean(pay,1)==pay[2]/22
    assert founder(pay,22)==group_mean(pay,22)
    print("local margins",[(k,float(founder(pay,k)),float(founder(pay,k)-group_mean(pay,k))) for k in (19,20,21,22)])
