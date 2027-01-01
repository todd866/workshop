"""Conditional second-moment bounds for an entire sampled population history."""
from verify_mixed_persistence import Q, col, setup, patch
from verify_attachment_entry import wins


def model(delta):
    P,S,T,cost = setup(delta,Q(25,10000000))
    return tuple(p-25*c for p,c in zip(P,cost)),S,T


def compare(k,delta):
    laws = [model(Q(0)),model(Q(2,10000000))]
    entries = [tuple(wins(patch(t,0 if t else 4,k,law),
                          patch(not t,0 if t else 4,k,law)) for t in (True,False))
               for law in laws]
    assert entries[0] == (False,True)
    assert entries[1] == {Q(0):(True,False),Q(1,100):(True,True),
                          Q(1,10):(False,True)}[k]
    errors,ratios = [],[]
    for t in (True,False):
        for j in range(5):
            q,p = [patch(t,j,k,law) for law in laws]
            assert min(p+q)>0
            for i in range(2):
                errors.append(sum((q[h]-p[h])**2/p[h] for h in (i,i+2))/col(p,i))
                ratios.append(col(q,i)/col(p,i))
    assert min(ratios) > 0
    assert max(errors) < delta*min(ratios)**2
    print(k,entries,"conditional chi-square below",delta)


if __name__ == '__main__':
    delta = Q(1085,10**10)
    for k in (Q(0),Q(1,100),Q(1,10)):
        compare(k,delta)
    # (1+delta)^n <= 1/(1-n*delta) for each block.
    for blocks,size,accuracy in ((1,31000,Q(515,1000)),(64,99000,Q(3,4))):
        assert 0 < size*delta < 1
        second = (1-size*delta)**(-blocks)
        assert second-1 < (4*accuracy-2)**2
        print(blocks*size,"draws, accuracy below",accuracy)
