"""Direct complex differentiation of the volume-adjusted local clock."""
import numpy as np
from scipy.optimize import minimize_scalar

b = 1.e-6
M = 4/3
def data(x,t,offset):
    r = .002+.001*np.sin(100*x)
    I = M*b/(b+r*r)
    J = M*r*r/(b*(b+r*r))
    assert np.max(abs(I+b*J-M))<1.e-14
    return np.sqrt(I)*np.exp(1j*t)+b*np.sqrt(J)*np.exp(1j*(b*t+offset))

def tilt(x,t,offset):
    h=1.e-7
    z=data(x,t,offset)
    temporal = ((data(x,t+h,offset)-data(x,t-h,offset))/(2*h*z)).imag
    spatial = ((data(x+h,t,offset)-data(x-h,t,offset))/(2*h*z)).imag
    assert np.min(temporal) > .99
    return abs(spatial)/(t**(2/3)*temporal)

for r in (.002,.1,.4,.95):
    def residual(d):
        z = 1+r*np.exp(1j*d)
        rate = ((1+b*r*np.exp(1j*d))/z).real
        slope = abs((np.exp(1j*d)/z).imag)
        return rate/slope
    threshold = minimize_scalar(residual,bounds=(.01,np.pi-.01),method='bounded',
                                options={'xatol':1e-11})
    assert threshold.success
    assert abs(threshold.fun-np.sqrt((1-r*r)*(1-b*b*r*r))) < 1e-10

print("t        aligned tilt     quarter-turn tilt at x=0")
for t in (.0001,.001,.01,.1,1.):
    u,v=tilt(0,t,0),tilt(0,t,np.pi/2)
    print(f"{t:.4f}   {u:.6f}         {v:.6f}")
    if t<=.01:
        assert u < .03 and v > 1
for t in np.geomspace(.0001,10,101):
    assert np.max(tilt(np.linspace(0,2*np.pi/100,257),t,0)) < .101
