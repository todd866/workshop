"""Check the clock cost by integrating the extremal speed independently."""
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq


def cost(d):
    return 4*np.arccosh(np.exp(abs(d)/2))**2


def distance(m):
    sol = solve_ivp(lambda u,x: (x[1],m-x[1]**2),(0,.5),[0.,0.],
                    method="DOP853",rtol=1e-12,atol=1e-14)
    assert sol.success
    return 2*sol.y[0,-1]


d = np.sqrt(2.)
for x in [0.,.001,.1,1.,d,2.,4.]:
    m = brentq(lambda a: distance(a)-x,0.,100.)
    assert abs(m-cost(x)) < 1e-9
    print("displacement %.8f cost %.9f" % (x,m))
mean = 2/np.pi*quad(lambda z:cost(d*np.cos(z)),0,np.pi/2,epsabs=1e-12)[0]
single = 2/np.pi*cost(d)
assert mean < single < cost(d)
print("cosine optimum peak %.9f" % cost(d))
print("mean local optimum %.9f, scaled peak profile mean %.9f" % (mean,single))
print("two equal displacement segments, compressed into one interval %.9f" %
      (4*cost(d/2)))
