"""Two independent choices of gate. Exact checks against the exchange kernel."""
from verify_echo_relocation import relocate, errors, Q


def passage(k,u,wide):
    # Condition on whether independent choices coincide. Distinct gates
    # open independently. On a narrow collision one fair winner passes.
    same = Q(1,k)
    distinct = [(1-u)**2,u*(1-u),u*(1-u),u*u]
    collision = [1-u,0,0,u] if wide else [1-u,u/2,u/2,0]
    mask = [(1-same)*x+same*y for x,y in zip(distinct,collision)]
    assert sum(mask)==1 and min(mask)>=0 and mask[1]==mask[2]
    return mask[1]+mask[3],mask[3]


def losses(p,j):
    v,_=relocate(p,j)
    return tuple(errors(v,w)/2 for w in (3,2))


if __name__ == "__main__":
    p=Q(5,16)
    scale=2**44
    for k in range(1,51):
        assert sum(a==b for a in range(k) for b in range(k))==k
        u=2*k*p/(2*k-1)
        for wide,opening in [(True,p),(False,p),(False,u)]:
            m,j=passage(k,opening,wide)
            copy,reset=losses(m,j)
            if wide:
                assert m==p and j==p*p+p*(1-p)/k
                assert (reset<copy)==(k<=4)
            elif opening==p:
                assert m==p*(1-Q(1,2*k)) and j==p*p*(1-Q(1,k))
                assert (reset<copy)==(k<=44)
                continue
            else:
                assert m==p and j==p*p*(1-Q(1,(2*k-1)**2))
                assert copy<reset
            assert copy*scale==3378606768128-155713536*16*j
            assert reset*scale==3378832373747-249647859*16*j
            assert k*opening>=p and min(copy,reset)>=losses(p,p)[1]
    gain=losses(p,0)[0]-losses(p,p)[1]
    assert gain==Q(255658419,2**42)
    print("150 gate comparisons, saved error",gain,float(gain))
