"""Exact load integration and conservative joint solvency bounds."""
from fractions import Fraction as F
from itertools import product

N, R, P = 537600000, 78600, 39300
unit = F(3,4480)
switch = F(69,100)*unit
base = F(179,320)


def load(a,b):
    # Enumerate both participants, including the common path and load noise.
    table = [{},{}]
    events = []
    for bits in product((-1,1), repeat=9):
        x,y,z,u,v,s,t,i,j = bits
        w = 3**bits[2:7].count(1)*13**bits[7:].count(1)*7**bits[7:].count(-1)
        for delta in range(-7,7):  # unit intervals cut all likelihood boundaries
            reading = z*(a*x+b*y)+delta
            obs = ((x*u,x*v,reading),(y*s,y*t,reading))
            targets = (x*i,y*j)
            for k in (0,1):
                key = obs[k]
                table[k][key] = table[k].get(key,0)+w*targets[k]
            events.append((obs,targets,w))
    joint = [0]*4
    for obs,targets,w in events:
        hit = [int((table[k][obs[k]]>=0)==(targets[k]>0)) for k in (0,1)]
        joint[2*hit[0]+hit[1]] += w
    assert sum(joint)==4*4**5*20**2*14
    return tuple(F(joint[k]+joint[3],sum(joint))-F(5,128)-base for k in (2,1))


def check():
    assert load(12,5)==(7*unit,-5*unit)
    assert load(5,12)==(-5*unit,7*unit)
    for bits,total in [((0,0,1,1),235800),((0,1),111600)]:
        for start in range(len(bits)):
            for owner in range(2):
                drift = F(0)
                for j in range(start,start+len(bits)):
                    drift += (7 if bits[j%len(bits)]==owner else -5)*unit
                    if bits[j%len(bits)]!=bits[(j-1)%len(bits)]:
                        drift -= switch
                    assert R+drift-78000 > 1
                assert drift*(N//len(bits)) == total
    assert R+235800-78000 > 2*(R+P)
    funded = 1-F(2*N,4*78000**2)
    assert funded>F(19,20)
    assert F(19,20)*(2-F(26,133))*F(7,12)==1
    for mean in (0,111600):
        assert F(2*N,4*(R+2*P-mean)**2) < F(13,100)
    print("Both role orders, 14,336 joint events, all cyclic starts passed.")
    print("Funding lower bound",funded,"survival lower bound",F(26,133))


if __name__ == "__main__":
    check()
