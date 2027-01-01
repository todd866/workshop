"""One rare focal reader in a fixed resident partnership environment."""
from fractions import Fraction as F
from itertools import product
from verify_transfer_convention import T, pairs, paths, draw, transition, distance, flip, lip
from verify_transfer_payer import intake, encounter

states = list(product(T, repeat=2))
events = {ij:[(F(3**(3-sum(a)),64), *intake(*ij,a), *encounter(*ij,a))
              for a in paths] for ij in states}


def operator(h, z, broad, policy, price):
    fresh = [sum(z[j]*h[i,j] for j in T) for i in T]
    result = {}
    for ij in states:
        total = 0
        for prob,a,b,i,j in events[ij]:
            pay = a in policy
            stay = pay or b >= 6-broad
            total += prob*(F(a,2)-price*pay+(h[i,j] if stay else fresh[i]))
        result[ij] = total
    return result


def trial(z, broad, policy, price):
    h = dict.fromkeys(states,0.)
    for _ in range(40):
        v = operator(h,list(map(float,z)),broad,policy,float(price))
        h = {ij:v[ij]-v[0,0] for ij in states}
    return {ij:F(round(a*10**10),10**10) for ij,a in h.items()}


def bounds(z, dz, broad, policy, c):
    # Only the trial vector uses floats. Re-evaluate with exact fractions.
    h = trial(z,broad,policy,c)
    v = operator(h,z,broad,policy,c)
    diff = [v[k]-h[k] for k in states]
    drift = dz*(max(h.values())-min(h.values()))
    lo,hi = min(diff)-drift,max(diff)+drift
    # Every row shares at least 27/64: both read early after no flips.
    err = drift + (hi-lo)*F(64,27)
    fresh = sum(z[j]*h[0,j] for j in T)
    margins = [h[0,j]-fresh-c for j in (1,2)]
    return lo,hi,margins,err


if __name__ == "__main__":
    price = F(189,2000)
    net = {}
    for broad in (0,1):
        x = draw([F(1,3)]*3)
        for _ in range(8):
            x,_ = transition(x,flip,broad,1)
        y,z = transition(x,flip,broad,1)
        dz = F(8,5)*distance(x,y)/(1-lip(broad))
        assert dz < F(1,10**7)
        # Round to a shorter rational and include the rounding distance.
        short = [F(round(a*10**10),10**10) for a in z[:2]]
        short.append(1-sum(short))
        dz += sum(abs(a-b) for a,b in zip(short,z))/2
        z = short
        assert min(z) > 0
        one = (5*z[0]-2*z[2])/32
        assert (one-F(7,32)*dz > price if broad else one+F(7,32)*dz < price)
        print("resident",broad,"next block",float(one))
        # Backwards optimisation for a finite number of future blocks.
        h = dict.fromkeys(states,F(0))
        error = F(0)
        for horizon in range(1,7):
            candidates = [operator(h,z,broad,k,price) for k in ((),(5,),(6,),(5,6))]
            error += (max(h.values())-min(h.values()))*dz
            h = {ij:max(v[ij] for v in candidates) for ij in states}
            gain = h[0,1]-sum(z[j]*h[0,j] for j in T)-price
            radius = 2*error+(max(h.values())-min(h.values()))*dz
            assert gain-radius > 0 if broad and horizon == 1 else gain+radius < 0
            if broad:
                rounded = [F(k,100000) for k in (66623,21192,12185)]
                assert dz + sum(abs(a-b) for a,b in zip(z,rounded))/2 < F(1,100000)
            print("future blocks",horizon,"five",float(gain),float(radius))
        # Sign checks extend to each interval by affinity for a fixed policy.
        a,b = (8837,16249) if broad else (8553,15105)
        for policy,left,right in (((5,6),0,a), ((6,),a+1,b), ((),b+1,50000)):
            for c in (F(left,100000),F(right,100000)):
                _,_,margins,err = bounds(z,dz,broad,policy,c)
                for k,d in zip((5,6),margins):
                    assert (d > err if k in policy else d < -err), (policy,c,k,d,err)
            print(policy,left,right)
        for policy in ((),(5,),(6,),(5,6)):
            lo,hi,_,_ = bounds(z,dz,broad,policy,price)
            net[broad,policy] = lo,hi
            print(policy,float(lo),float(hi))
    # Compare a rare switch with changing the whole population.
    private = net[1,(6,)][0]-net[1,(5,6)][1]
    social = 2*(net[1,(5,6)][0]-net[0,(6,)][1])
    assert private > F(39,100000) and social > F(6,1000)
    print("lower bounds",float(private),float(social))
