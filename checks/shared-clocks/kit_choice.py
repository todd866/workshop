"""Local return counts, five-read optimum and rare invasion. Python stdlib."""
from fractions import Fraction as Q
from itertools import product
from math import expm1, sqrt
from kit_bond import rows, fitness, coeff


def cue(b):
    # In 00 or 01 the J tray is empty. Skip partner-only transitions.
    R = rows(0, b)
    return Q(R[0][3]*sum(R[2]), sum(R[0])*sum(R[2])-R[0][2]*R[2][0])


def rates(n):
    return 1-(1-cue(0))**n, 1-(1-cue(1))**n


def chance(a,b):
    # Upper bound from rare lineages. Attained for the rules in the table.
    if a <= Q(5,8):
        return 0.
    return -expm1(-100*Q(121,336)*(1-b)**2*(1-Q(5,8)/a))


def words():
    assert [cue(b) for b in (0,1)] == [Q(1,4),Q(1,7)]
    a,b = rates(5)
    weights = []
    for w in product((0,1), repeat=5):
        u,v = [p**sum(w)*(1-p)**(5-sum(w)) for p in (cue(0),cue(1))]
        slope = 5*(1-b)*u - 2*a*(8*a-5)*v
        assert (slope > 0 if any(w) else slope < 0)
        weights.append((u,v))
    assert tuple(sum(t) for t in zip(*weights)) == (1,1)
    assert tuple(sum(t) for t in zip(*weights[1:])) == (a,b)
    assert (a,b) == (Q(781,1024), Q(9031,16807))
    # Shuffling which partner produced the five-read record removes the signal.
    k = (a+b)/2
    assert chance(k,k) < chance(a,b)
    print("32 history likelihoods and strict support signs checked")


def polynomial(w,a,b):
    return (225-w)*(w-110)*w*(w-224*a)-(224-w)*(w-140)*(w-110*b)**2


def equilibrium(a,b):
    L,H = 224*a,Q(224)
    assert polynomial(L,a,b)<0<polynomial(H,a,b)
    c = coeff(lambda t:(1+t)**3*polynomial(Q(140+224*t,1+t),a,b),3)
    assert c[0]<0 and c[1]<0 and c[3]>0
    for _ in range(100):
        mid = (L+H)/2
        if polynomial(mid,a,b) > 0:
            H = mid
        else:
            L = mid
    assert polynomial(L,a,b) <= 0 <= polynomial(H,a,b)
    w = (L+H)/2
    q,h = (w-110)/(224-w), (225-w)/(w-140)
    y = 1/(q+2+h)
    return w,q*y,y,h*y


def offspring(table, policies):
    # Full symmetric ordered table in the order P, resident J, mutant J.
    W = [[3360*fitness(int(i==0),int(j==0)) for j in range(3)] for i in range(3)]
    pool = [Q(0)]*3
    R = [[Q(0)]*3 for _ in range(3)]
    for i,j in product(range(3),repeat=2):
        keep = 0
        if i and j:
            keep = 224*(policies[i][0]+policies[j][0])/2
        elif i or j:
            keep = 110*policies[i+j][1]
        R[i][j] = keep*table[i][j]
        pool[i] += (W[i][j]-keep)*table[i][j]
    U = sum(pool)
    total = sum(map(sum,R))+U
    return [[(R[i][j]+pool[i]*pool[j]/U)/total for j in range(3)] for i in range(3)]


def audit(res,mut,positive):
    a,b = res
    w,x,y,z = equilibrium(a,b)
    u = (1-a)*224*x+(1-b)*110*y
    v = (225-110*b)*y+140*z
    p = u/(u+v)
    table = [[z,y,Q(0)],[y,x,Q(0)],[Q(0)]*3]
    policies = [None,res,mut]
    out = offspring(table,policies)
    assert max(abs(out[i][j]-table[i][j]) for i,j in product(range(3),repeat=2)) < Q(1,10**20)
    l = 224*(p+(1-p)*(a+mut[0])/2)
    r = 110*p*(1-mut[1])
    det = (w-l)*(w-110+r)-r*(224-l)
    assert det < 0 if positive else det > 0
    # Directly inject each kind of rare pairing into the entire update.
    eps = Q(1,10**10)
    for j,col in [(1,(l,224-l)), (0,(r,110-r))]:
        test = [[t*(1-2*eps) for t in row] for row in table]
        test[2][j] = test[j][2] = eps
        new = offspring(test,policies)
        assert sum(map(sum,new)) == 1
        for idx,pred in zip([1,0],col):
            assert abs(new[2][idx]/eps-pred/w)<Q(1,10**6)
    lam = float(l+110-r+sqrt((l-110+r)**2+4*r*(224-l)))/2
    return lam/float(w)


def main():
    words()
    best = (5+sqrt(345))/32
    print("Best fixed k",best,"P",chance(best,best))
    for n in (5,6,8,10,15,20,30):
        a,b = rates(n)
        print(f"n={n} a={float(a):.7f} b={float(b):.7f} P={chance(a,b):.7f}")
    for n in range(5,14):
        for j in range(5,14):
            if j != n:
                growth = audit(rates(n),rates(j),j>n)
                if (n,j) in [(5,6),(6,5),(5,10)]:
                    print("resident, mutant, multiplier",n,j,growth)
    for k in (Q(73,100),Q(74,100)):
        print("fixed to 5", k, audit((k,k),rates(5),True))
        print("5 to fixed", k, audit(rates(5),(k,k),False))
    print("76 exact rational sign checks at bracket midpoints and 152 finite perturbations")


if __name__ == "__main__":
    main()
