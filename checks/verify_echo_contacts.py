from verify_echo_tariff import gaps,Q,masks,blind,product
delta=list(gaps())
def payoff(i,w):
 contacts=i%4
 rule=i//4
 def read(j):
    return rule>>((contacts&j).bit_count()%2)&1
 cost=500000000*(contacts.bit_count()+int(rule in (1,2)))
 return blind[0][2*w]+sum(Q(n,16)*delta[j]*read(j) for j,n in enumerate(masks[w]))-cost

from verify_echo_tariff import price
base = 2**44
mu = Q(1,100000)


def score(i,x):
    if i >= 16:
        return payoff(i-16,1)-price
    return (1-x)*payoff(i,0)+x*payoff(i,1)


if __name__ == "__main__":
    winners = {21,22}
    P = max(score(i,0) for i in range(16,32))
    assert 4*(base+P)==70383747074673
    for i in range(16,32):
        assert (score(i,0)==P) == (i in winners)
        assert i in winners or P-score(i,0) >= 3600*10**6
    for i in range(16):
        for x in (0,Q(3,5),1):
            assert score(i,x) <= P-870*10**6+4435*10**6*max(0,x-Q(3,5))
    assert all(score(1<<i,0)<=score(0,0) for i in range(5))
    assert all((i^j).bit_count()==1 for i,j in [(0,1),(1,5),(5,21)])
    assert max(range(16),key=lambda i:score(i,0)) == 7
    cross = Q(753258227,4855730688)
    assert score(5,cross)==score(7,cross)
    assert all(score(i,cross)<=score(5,cross) for i in range(16))
    assert all(score(i,1)<=score(5,1) for i in range(16))
    weights = [base+score(i,x) for i in range(32) for x in (0,1)]
    ratio = min(weights)/max(weights)
    assert ratio*mu/5 >= Q(1,10**7)
    assert ratio*(1-mu) >= Q(60,61)
    assert (base+P)*(1-mu)/(base+P-320*10**6) >= Q(125001,125000)
    assert 2**70 > 10**21 and 70*125000==8750000
    print("payer optima",sorted(winners),"passive switch",float(cross))
    print("first edits", [float(score(1<<i,0)) for i in range(5)])
