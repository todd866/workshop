"""Nine-state marginal of a memoryless mutant against two greedy sites."""
from fractions import Fraction as F
from itertools import product

def system(a,b):
    states=list(product(range(-1,2),repeat=2))
    mat=[]
    for i,(x,y) in enumerate(states):
        row=[F(0)]*10
        row[0]=3
        if i: row[i]=3
        for dx,dy in [(1,-1),(0,1),(-1,0)]:
            p=0 if not dx or x==dx else a if x else b
            z=max(-1,min(1,y+dy))
            for u,w in [(0,1-p),(dx,p)]:
                if not w: continue
                j=states.index((x+u,z))
                if j: row[j]-=w
            if dx==1: row[-1]+=p*(1 if y>-1 else -2)
        mat.append(list(map(F,row)))
    return mat

def det(mat):
    d=F(1)
    for i in range(len(mat)):
        j=next((j for j in range(i,len(mat)) if mat[j][i]),None)
        if j is None: return F(0)
        if j!=i:
            mat[i],mat[j]=mat[j],mat[i]
            d=-d
        d*=mat[i][i]
        for j in range(i+1,len(mat)):
            if mat[j][i]:
                q=mat[j][i]/mat[i][i]
                mat[j]=[v-q*w for v,w in zip(mat[j],mat[i])]
    return d

def pair(a,b):
    m=system(a,b)
    return det([[r[-1]]+r[1:-1] for r in m]),2*det([r[:-1] for r in m])

def coefficients():
    # Each nonempty row depends only on a, each empty row only on b.
    # Multilinearity expands both determinants into the same positive basis.
    lo,hi=system(0,0),system(1,1)
    terms={}
    for bits in product((0,1),repeat=9):
        key=(sum(bits[:3]+bits[6:]),sum(bits[3:6]))
        m=[(hi if bit else lo)[i] for i,bit in enumerate(bits)]
        n,d=terms.get(key,(0,0))
        terms[key]=(n+det([[r[-1]]+r[1:-1] for r in m]),
                    d+2*det([r[:-1] for r in m]))
    return terms

if __name__=='__main__':
    terms=coefficients()
    for k,(n,d) in terms.items():
        assert d>=0 and 7*d>=225*n
    assert len(terms)==28 and terms[6,3]==(126,4050)
    for a,b in product((F(0),F(1,3),F(1)),repeat=2):
        assert pair(a,b)==tuple(sum(v[t]*a**i*(1-a)**(6-i)*b**j*(1-b)**(3-j)
            for (i,j),v in terms.items()) for t in (0,1))
    print("512 row choices, 28 coefficient pairs, 9 direct determinant checks")
