"""Finite phase windows. Python 3, assertions enabled."""
from math import pi, sin, cos, tan, atan, asin, exp
from itertools import product
from random import Random

D=(-5,-9,3)
types=[None]+list(product(range(3),(0,1)))
rng=Random(124)

def sinc(x):
    return sin(x)/x if x else 1.

def channel(label,j,scale,phi,wait):
    if not label or label[0]!=j:
        return phi+scale*D[j]*wait,scale*D[j],0.
    center=label[1]*pi
    delta=(phi-center+pi)%(2*pi)-pi
    if cos(delta)<0:
        delta+=pi if delta<0 else -pi
    alpha=asin(D[j]/40)
    y=tan((delta-alpha)/2)
    r=exp(-40*scale*cos(alpha)*wait)
    err=2*atan(y*r/(1-y*tan(alpha)*(1-r)))
    assert abs(err)<1e-5
    return center+alpha,0.,abs(err)

def run():
    worst=count=0
    for a,b in product(types,repeat=2):
        for left,right in [(1,2.1),(1.1,2.1),(1,2.2),(1.1,2.2),(1.031,2.172)]:
            for sender in (0,1):
                labels=(a,b) if sender==0 else (b,a)
                rates=(left,right) if sender==0 else (right,left)
                for clock in range(3):
                    if labels[0] and labels[0][0]==clock:
                        continue
                    period=2*pi/abs(rates[0]*D[clock])
                    warm,T=4*period,220*period
                    assert warm>=1 and T>=64
                    for h in range(8):
                        signals=[]
                        power=error=0.
                        for j in range(3):
                            pair=[]
                            for label,s in zip(labels,rates):
                                phase=(h*pi/2 if h<4 else rng.uniform(-pi,pi))
                                pair.append(channel(label,j,s,phase,warm))
                            (u,f,e),(v,g,z)=pair
                            score=cos(u+f*T)*sinc(f*T/2)**2
                            assert abs(abs(score)-.5)>1/8+e
                            if abs(score)>.5:
                                signals.append((j,int(score<0)))
                            power+=cos(u-v+(f-g)*T)*sinc((f-g)*T/2)**2
                            error+=e+z
                        assert signals==([labels[0]] if labels[0] else [])
                        ideal=0
                        if a and b and a[0]==b[0]:
                            ideal=1 if a==b else -1
                        bound=(abs(power-ideal)+error)/4
                        assert bound<1/10000
                        worst=max(worst,bound)
                        count+=1
    print(count,"windows. Largest acceptance error envelope",worst)
    # Antipodal stationary point reports the wrong sign without preparation.
    for d in D:
        bad=pi-asin(d/40)
        assert abs(d-40*sin(bad))<1e-12 and cos(bad)<-.9
if __name__=="__main__":
    run()
