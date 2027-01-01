from verify_echo_tariff import gaps,Q,product
g=list(map(int,gaps()))
def menu(p,m):
    for i in range(32):
        contacts=i%8
        rule=i//8
        cost=500000000*(contacts.bit_count()+int(rule in (1,2)))
        yield sum(g[j]*(m[j] if z else p[j]-m[j]) for j in range(4) for z in range(2)
                  if rule>>((contacts&(j+4*z)).bit_count()%2)&1)-16*cost
def grid():
 for a in range(6):
    p=[6+a,5-a,5-a,a]
    for t in range(1,min(p)+1):
        for z in product(*(range(b-t+1) for b in p)):
            lo = [z[j]+t*(j.bit_count()%2) for j in range(4)]
            hi = [z[j]+t*(1-j.bit_count()%2) for j in range(4)]
            yield p,lo,hi

from verify_echo_tariff import price


def pairs(p,m):
    law = [x-y for x,y in zip(p,m)] + m
    assert min(law)>=0 and sum(law)==16
    return [[law[i]+law[i^k] for i in range(8)] for k in (1,2,4)]


if __name__=="__main__":
    assert list(gaps())==g
    best,count=0,0
    for p,l,h in grid():
        assert pairs(p,l)==pairs(p,h) and l!=h
        x,y = (max(menu(p,m)) for m in [l,h])
        count+=2
        best=max(best,abs(y-x))
    assert (count,best)==(896,5839098724)
    p=[7,4,4,1]
    a,b=[list(menu(p,m)) for m in ([6,4,1,0],[7,3,0,1])]
    assert max(b)-max(a)==best
    assert [i for i,x in enumerate(a) if x==max(a)]==[9,10]
    assert [i for i,x in enumerate(b) if x==max(b)]==[21]
    assert all(max(a[i],b[i]) < max(a) for i in range(32) if i not in (9,10,21))
    assert 2*best<16*price<3*best
    slope=b[21]-a[21]
    root=1-Q(16*price,3*slope)
    assert root==Q(278266,356391)
    assert 3*(a[21]+slope*root)==3*b[21]-16*price>3*max(a)
    print("ordered changes",count,"maximum per use",Q(best,16))
    print("payer share",float(root),"three-use margin",Q(3*best,16)-price)
