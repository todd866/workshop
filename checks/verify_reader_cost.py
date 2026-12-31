"""Compare reproductive returns under a shared budget. No external data."""
from fractions import Fraction as F
from verify_changing_reader import pool, solve

base = F(1261,2197)
fixed = (0,0,0,0)
for flip in (0,2,5):
    data = {r:solve(r,flip,100,moves=True) for r in pool}
    data[fixed] = F(0), F(0)
    accurate = max(data,key=lambda r:data[r][0])
    efficient = max(pool,key=lambda r:data[r][0]/data[r][1])
    g,m = data[efficient]
    print('environment',flip,'accurate',accurate,'efficient',efficient)
    print('coexistence',float(g/(m*(base+g))),float(g/(m*base)))
    for price in (F(1,1000),F(1,250),F(1,200),F(1,100),F(1,50)):
        best = max(data,key=lambda r:data[r][0]/base-price*data[r][1])
        gain,moves = data[best]
        print(price,best,float(gain),float(moves),max(v/(base+gain)-price*w for v,w in data.values()) == gain/(base+gain)-price*moves)
    # Unit supply. At the candidate mixture all challengers face the
    # same pool denominator, including any equally efficient ties.
    c = F(2*g, m*(2*base+g))
    pop = (g/(m*c)-base)/g
    assert pop == F(1,2)
    def premium(r,f):
        j,w = data[r]
        return j/(base+f*g)-c*w
    assert max(premium(r,pop) for r in data)==0
    assert premium(efficient,0)>0>premium(efficient,1)
    for f in [F(i,100) for i in range(1,100)]:
        supply = base+f*g
        gross = (base+g)/supply
        fixed_share = base/supply
        assert f*gross+(1-f)*fixed_share==1
        new = f*(gross-c*m)/(1-f*c*m)
        assert min(f,pop)<=new<=max(f,pop) and (new==f)==(f==pop)
    if flip==2:
        price = F(1,1000)
        chosen = (7488,26832,6552,30576)
        assert chosen != accurate and data[chosen][0]<data[accurate][0]
        for mean in [base,base+data[accurate][0]]:
            def net(r):
                j,w = data[r]
                return j/mean-price*w
            assert net(chosen)==max(map(net,data)) and net(chosen)>net(accurate)
        print('accurate and chosen',*(tuple(map(float,data[t])) for t in (accurate,chosen)))
        f = (g/(F(78,10000)*m)-base)/g
        assert 0<f<1
        print('share at 0.0078',float(f))
