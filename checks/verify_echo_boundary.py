"""One bit of feedback, all even balanced actions from 2 through 98."""
from verify_echo_residence import L,r,bound,Q,weights,endpoint


def gain(k,t,h,lower,sensitivity=Q(1),false_alarm=Q(0)):
    mean=k+(t-k)*false_alarm
    variance=(t-k)**2*false_alarm*(1-false_alarm)
    u,v,w=weights(mean,h,variance)
    g=u*mean+v*(mean**2+variance)/4
    # E[next potential at t] minus E[next potential at k] is
    # (k-t) times the expression in EchoBoundary.change, divided by four.
    b1=u-v*(100-k-t)/2
    lo=-u-v*(k+t)/4+2*min(0,b1)+w*(1-r)*L/100
    hi=2*max(0,b1)+v*(199-k-t)+w*(1/L/100+r/4)
    assert 0<=false_alarm<=sensitivity<=1 and lo<=hi
    adj=(sensitivity-false_alarm)*(k-t)*(lo if (k>=t)==lower else hi)
    assert adj<1
    # The maximum number of births in either action controls the endpoint.
    tail=endpoint(u,v,w,100-min(k,t))/20000 if lower else 0
    return (g-tail)/(1-adj)


if __name__ == "__main__":
    grid=range(2,100,2)
    upper={(k,t):gain(k,t,1/L,False) for k in grid for t in grid}
    for k in grid:
        assert upper[k,k]==bound(k,1/L,k*k//4)[0]
    best=gain(6,2,L,True)
    fixed=max(upper[k,k] for k in grid)
    candidates=[p for p,val in upper.items() if val>=best]
    assert candidates==[(k,2) for k in range(4,14,2)]
    assert best>fixed
    print("feedback lower",float(best),"upper",float(upper[6,2]),
          "fixed upper",float(fixed),"candidates",candidates)
    for percent in (90,95,96,97,98,99,100):
        low=gain(6,2,L,True,Q(percent,100))
        high=gain(6,2,1/L,False,Q(percent,100))
        print(percent,float(low),float(high),low>fixed)
    for error in (Q(1,100),Q(3,100),Q(1,10),Q(1,2)):
        low=gain(6,2,L,True,1-error,error)
        high=gain(6,2,1/L,False,1-error,error)
        print("symmetric",error,float(low),float(high),low>fixed)
    assert best>Q(107,100)*fixed
    assert gain(6,2,L,True,Q(97,100))>fixed
    assert gain(6,2,L,True,Q(97,100),Q(3,100))>fixed
    assert gain(6,2,1/L,False,Q(9,10),Q(1,10))<gain(2,2,L,True)
    assert gain(6,2,1/L,False,Q(1,2),Q(1,2))<gain(2,2,L,True)
