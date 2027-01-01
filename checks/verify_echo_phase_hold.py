"""Rational first-exit bounds for two finite phase memories."""
from verify_echo_phase_cycle import check as cycle, Q, edits, core

N = 200_000_000_000_000
T = 10**9
D = 53_000_000
anchor = Q('.4')


def row(name,s,b,k,g,slack="0"):
    # t is numerator over anchor. Test lower exits by interchanging the counts.
    s,b = Q(s),Q(b)
    c = Q(k,N)/anchor
    assert g>0 and (1+max(s,b)+g/D)*c < g/D, name
    if s<b:
        ratio = (s+Q(slack))*(1+c)/(b-c)
    else:
        ratio = (b+c)/((1-c)*(s-Q(slack)))
    assert ratio**k < Q(1,10**16), name
    print(name,k,float(g),float(ratio**k))


def neutral():
    # Enclose each nonconstant parity multiplier at the deadline.
    scale = 10**24
    for j in range(1,6):
        x = 1-Q(2*j,T+7)
        a,b = int(scale*x),int(scale*x)+1
        u,v = scale,scale
        k = T
        while k:
            if k%2:
                u,v = u*a//scale,(v*b+scale-1)//scale
            a,b = a*a//scale,(b*b+scale-1)//scale
            k //= 2
        assert Q(1,1-x*x)<251000000

        assert Q('0.135335')**j-Q('.000001')<=Q(u,scale)<=Q(v,scale)<=Q('0.135335')**j+Q('.000001')
    d = Q('.008')
    drift = Q('.000001')
    assert ((1-Q('.135335'))/2)**5-d-drift>Q('.006')
    assert ((1+Q('.135335'))/2)**5+d+drift<Q('.07')
    assert N*d*d/(2*251000000)>25
    assert 62*Q(3,8)**25 < Q(1,10**6)
    for i in range(96):
        for mask in range(1,32):
            assert sum(((i^j)&mask).bit_count()%2 for j in edits(i))==mask.bit_count()


def check():
    cycle()
    neutral()
    near = set(edits(9)+edits(10))
    assert near.isdisjoint(core) and near.isdisjoint(edits(21)+edits(85))
    z,h,l = Q('.0013'),Q('.053'),Q('.0525')
    # High state, relative to Y
    r,a,f = Q('.035'),Q('.995'),Q('.884')
    c,d = Q('.0000405'),Q('.0000032')
    gain = l*f-Q('.0005')-1865*(c+d)/(1+f)
    assert gain>0
    assert 1/(1+r+a+z)>Q('.49')
    assert (1+f)/(1+f+r+z)>Q('.98')
    assert (1+z)/(1+f)<Q('.533') and 1851*Q('.467')+1851-Q('.0005')>2710
    assert (1+z)/Q('1.98')<Q('.507') and 900-1851*Q('.493') < -10
    assert 1/(1+r+Q('.89')+z)>Q('.519') and 900-1865*Q('.481')>2
    row("high R",".020",".035",72,gain*Q('.020')-2*h*Q('.00003'))
    row("high Z",".0011",".0013",240,810*Q('.0011')-7*h*(1+r+a+z))
    row("high near",".000022",".00003",140,810*Q('.000022')-7*h*(r+z))
    row("high 53",".0000399",".0000405",2600,2710*Q('.0000399')-h*(1+a+z))
    row("high other zero",".0000029",".0000032",410,900*Q('.0000029')-h*(r+7*z))
    row("high A max",".980",".995",2700,10*Q('.98')-h*(1+z),".001")
    row("high A min",".890",".884",6900,2*f-h*(a+z),".001")
    # Low state, relative to R
    y,u,w = Q('.004'),Q('.00002'),Q('.000043')
    assert y+u+z<Q('.006')
    assert 900+Q('.0005')-1851*(1-y-z)<-890
    loss = 1851*w/(1+y+u+z)-Q('.0005')
    row("low Y",".0016",".004",42,loss*Q('.0016')-h*(u+z))
    row("low A",".00001",".00002",60,890*Q('.00001')-h*(y+z))
    row("low Z",".0011",".0013",240,810*Q('.0011')-7*h*(1+y+u+z))
    row("low 41+42",".00005",".000043",260,l-(900+2*h*z)*Q('.00005'))
    # Anchor tail and one additional deterministic preparation block
    assert Q('1.13')*(Q('1.0001')-Q('.9996')+7*h*Q('2.2')/52500000)+7*h*Q('2.2')/52500000 < Q('.0009996')
    assert Q('.49')*l/h/(1+7*Q(1,10**9))>Q('.48')
    assert 2*N*Q('.08')**2>54 and 2**54>10**16
    assert 8*T*Q(1,10**16)<Q(1,10**6)
    assert 7*h*(Q('.02')+Q('.0011'))/810+Q('.0011')/128<Q('.000022')


if __name__=="__main__":
    check()
