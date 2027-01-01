"""Outward rational bounds for a write, hold, erase cycle."""
from verify_echo_phase_branches import edits,core
from verify_echo_phase_choice import low,high,B,price,edge,S,Q,cut

def check():
    M = 10**6
    b = B/M
    upper,lower = Q('0.053'),Q('0.0525')
    z = Q('0.0011')
    eps = Q(1,10**7)
    fmin,fmax = (min(low+high)-price)/M,max(low+high)/M
    assert lower*10**9 < fmin <= fmax < upper*10**9
    assert 9996*b < 10000*fmin and 10000*fmax < 10001*b
    assert max(max(low[i],high[i]) for i in range(32) if i not in (9,10,21))<=B-810*M
    assert low[9]==high[9]==low[10]==high[10]==B
    assert price==900*M and (high[21]+low[21])/2<B
    for i in range(96):
        assert all(i in edits(j) for j in edits(i))
        assert len(set(edits(i)))==7
    assert [[j for j in edits(i) if j in core] for i in core]==[[],[],[85],[21]]
    assert [[j for j in edits(i) if 32<=j<64] for i in core]==[[41],[42],[53],[53]]
    assert Q('.046')<cut-eps<cut+eps<Q('.049')
    assert 1851 < S*Q('.451')/M < S*Q('.454')/M < 1865
    assert -7 < (edge-S*Q('.049'))/M < -6
    assert 4+1865*Q('.001') < (edge-S*Q('.046'))/M < 6
    assert S*eps/M < Q('.0005')
    # Common bounds. A ratio to R+Y or Y below 1.13 changes by less than .001.
    assert 7*upper*Q('2.101') < (810-9)*Q('.001')
    assert Q('1.13')*(fmax-fmin+7*upper*Q('2.2'))+7*upper*Q('2.2') < fmin/1000
    assert Q('1.001')/Q('2.099') < Q('.48')
    assert 900+6-1851*Q('.52') < -50
    assert 41*Q('1.099') > upper*Q('1.001')
    assert Q('.001')*Q('1.02') < z
    # Reliable forcing contracts R/Y. Unreliable forcing contracts Y/R.
    assert 2*upper*Q('.001')*Q('1.02') < 4*Q('.02')
    assert upper*Q('1.101')*Q('1.02') < 6*Q('.02')
    # High side
    assert Q('1.0011')/Q('1.979') < Q('.507')
    assert 900-1851*Q('.493') < -10
    assert 1/Q('1.9221')>Q('.520')
    assert 900-1865*Q('.480') > 4
    assert 4>upper*Q('.9811')
    assert upper*Q('1.0011')<10*Q('.979')
    assert Q('1.0011')/Q('1.9') < Q('.53')
    assert 1851*Q('1.47')-6>2710
    c,d = Q('.0000395'),Q('.0000017')
    assert upper*(Q('1.98')+z) < 2710*c
    assert upper*(Q('.02')+7*z) < 900*d
    margin = lower*Q('.9')-Q('.0005')-1865*(c+d)/Q('1.9')
    assert margin*Q('.02') > 2*upper*z
    # Low side
    assert 900+6-1851*(1-Q('.02')-z)<-890
    assert upper*(Q('.02')+z)<890*Q('.00001')
    assert lower > (900+2*upper*z)*Q('.00005')
    assert upper*(Q('.00001')+z) < 6*Q('.001')
    loss = 1851*Q('.00005')/Q('1.00211')-Q('.0005')
    assert loss*Q('.001') > upper*(Q('.00001')+z)
    assert Q('1.9')/Q('1.9211')>Q('.989')
    assert Q('.001')+Q('.00001')+z<Q('.0022')
    # Uniform deadlines. A six-step path to either focal type always exists.
    assert (1+7*Q(1,10**9))*fmax < 2*fmin
    assert (2*10**9)**6 < 2**186
    assert fmax+1 < 53*10**6
    # For the two forcing ratios a single affine envelope suffices.
    for gain,feed in ((4,2*upper*Q('.001')),(6,upper*Q('1.101'))):
        assert gain-feed>3 and feed/(gain-feed)<Q('.01')
    assert 3*20000000>53*10**6 and Q(2**186,2**200)+Q('.01')<Q('.02')
    # Stage two, one billion steps.
    assert 10**9*lower/(53*10**6)>Q('.901')
    assert 10**9*(10*Q('.979')-upper*Q('1.124'))/(53*10**6)>Q('1.13')
    assert upper*(Q('.02')+z)/890+Q('1.13')/2**50<Q('.00001')
    assert 10**9*(lower-(900+2*upper*z)*Q('.00005'))/(53*10**6)>Q('.00005')
    # Stage three, one billion steps.
    assert upper*(Q('.00001')+z)/6+Q('.02')/2**50<Q('.001')
    assert upper*(Q('1.98')+z)/2710+z/2**50<c
    assert upper*(Q('.02')+7*z)/900+z/2**50<d
    print("high margin, low deficit in million score units",float(margin),float(loss))


if __name__=="__main__":
    check()
