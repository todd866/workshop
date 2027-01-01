"""Propagate a resident write through relocation and fresh contests."""
from verify_echo_context import profile, advance, Q, state


def relocate(p,j):
    kernel = [1-2*p+j,p-j,p-j,j]
    assert min(kernel)>=0 and sum(kernel)==1
    # The resident has just written its bit in a stationary exchange.
    old,_ = advance(Q(13,32),state(0,0),3)
    assert old == state(0,0)
    v = [sum(old[i^mask]*k for mask,k in enumerate(kernel)) for i in range(8)]
    assert sum(v[:4])==Q(1,4)
    assert all(v[i]+v[i+4]==Q(1,4) for i in range(4))
    return v,kernel


def errors(v,w):
    e=Q(0)
    for _ in range(2):
        v,cost=advance(Q(13,32),v,w)
        e+=cost
    return e


if __name__ == "__main__":
    t=[profile(i) for i in range(4)]
    for h in range(1,11):
        a,b,c,d=[row[h] for row in t]
        assert b==c and a-2*b+d>0
    # The copy restores the same joint state after one exchange.
    # Later resident errors are consequently identical for all masks.
    first=[]
    for mask in range(4):
        start=[Q((i%4==mask)==(i<4),4) for i in range(8)]
        after,err=advance(Q(13,32),start,3)
        assert after==state(0,0)
        first.append(err)
    assert (first[0]-first[1]-first[2]+first[3])*2**41==-622854144
    p=Q(5,16)
    critical=(5849903052*p-1771693299)/375737292
    common=(critical-p*p)/(p-p*p)
    assert 0<common<1
    v,_=relocate(p,critical)
    assert errors(v,3)==errors(v,2)
    print("critical joint",critical,"common fraction",common)
    previous=None
    for j in (0,p*p,p):
        v,k=relocate(p,j)
        resident,variant=errors(v,3),errors(v,2)
        gain=resident-variant
        assert gain==sum(weight*row[1] for weight,row in zip(k,t))
        assert gain*2**41==1771693299-5849903052*p+375737292*j
        assert (gain>0)==(j==p)
        if previous:
            assert resident<previous[0] and variant<previous[1] and gain>previous[2]
        previous=resident,variant,gain
        print(j,float(resident/2),float(variant/2),float(gain/2))
