"""Local observation of two successive writes under the paid wide gate."""
from verify_echo_boundary import gain,L,Q
from verify_echo_relocation import relocate
from verify_echo_reset_invasion import advance


def silence(write):
    v,_=relocate(Q(5,16),Q(5,16))
    for _ in range(2):
        v,_=advance(Q(13,32),v,write)
        # Zero post-write phase at location 01, 10 or 11 (blank flag).
        # Retain unnormalised silent paths. Do not factor the two ticks.
        v[1:4]=[Q(0)]*3
    return sum(v)


if __name__ == "__main__":
    miss=silence(2)
    assert miss==Q(27852993781,68719476736) and silence(3)==1
    fixed=max(gain(k,k,1/L,False) for k in range(2,100,2))
    ideal=gain(6,2,L,True)-fixed
    surplus=[]
    for n in range(1,7):
        # The smallest sensitivity occurs for a sole combined reader.
        lower=gain(6,2,L,True,1-miss**n)
        surplus.append(lower-fixed)
        print(n,float(1-miss**n),float(lower),float((lower-fixed)/(100*n)))
    assert all(x<0 for x in surplus[:3]) and all(x>0 for x in surplus[3:])
    assert all(6*x<n*surplus[5] for n,x in enumerate(surplus[:5],1))
    assert 6*ideal<7*surplus[5]
    assert surplus[5]>600*Q(475,10**9)
    # A failed local-to-boundary transmission after all probes.
    assert gain(6,2,L,True,(1-miss**6)*Q(97,100))>fixed
