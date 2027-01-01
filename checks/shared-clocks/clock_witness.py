"""Extremise Bell fidelity over all input matter states by diagonalising its effect."""
import numpy as np
from scipy.linalg import expm, eigvalsh, norm
from operator_clock import propagate, probe


def check(loads, radii, s, r, eps, delta):
    eye = np.eye(len(loads[0]))
    h = []
    for a, b in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        branch = list(loads)
        branch[s] = loads[s] + a*eps/radii[s]*eye
        branch[r] = loads[r] + b*delta/radii[r]*eye
        h.append(propagate(branch, radii))
    g = radii[s]/2*(-np.expm1(-2*eps/radii[s]))*(-np.expm1(-2*delta/radii[r]))*probe(loads,radii,s)
    assert norm(h[0]-h[1]-h[2]+h[3]+g) < 1e-12
    lower = eigvalsh(g)[0]
    R = radii[-1]
    t = lower/R**2
    u = [expm(-1j*t*m) for m in h]
    amp = (-1j*(u[0]+u[3])+u[1]+u[2])/4
    excess = eigvalsh(amp.conj().T @ amp)[0]-.5
    guaranteed = lower**2/(8*R**2)
    assert excess >= guaranteed > 1e-10
    # With one probe inactive every input remains separable.
    control = (1-1j)*(u[0]+u[1])/4
    assert eigvalsh(control.conj().T @ control)[-1] <= .5+1e-13
    return norm(h[0] @ h[3]-h[3] @ h[0]), excess, guaranteed


rng = np.random.default_rng(139)
for d in (2,4,8):
    trials = []
    for _ in range(30):
        x = rng.normal(size=(4,d,d))
        trials.append(check(x @ x.transpose(0,2,1)*.08/d, [1.,1.5,2.,2.5],0,2,.5,.8))
    print(d, 'minimum commutator norm, worst excess, smallest guarantee', *np.min(trials,axis=0))
    assert min(z[0] for z in trials)>1e-9

# Remove the outer local phase before evaluating the witness.
x,y = np.exp(-1.), np.exp(-.8)
L = (1-x)*(1-y)
t = L/2
q = np.exp2(-np.arange(36))
h = .5*(1-q[:,None]*np.array([1.,y,x,x*y])) + .5*np.array([0,1-y,0,1-y])
u = np.exp(-1j*t*h)
u[:,[1,3]] *= np.exp(.5j*t*(1-y))
excess = abs(u @ np.array([-1j,1,1,-1j])/4)**2-.5
bound = t*q*(L-t*q)/8
# Use overlap differences to avoid subtracting two numbers near 1/2.
z = t*q/2
stable = (np.sin(z*(1-y)) + np.sin(z*(1-x))
          + np.sin(z*(x*y-y)) + np.sin(z*(x*y-x))
          - 2*np.sin(z*(1-x*y)/2)**2 - 2*np.sin(z*(y-x)/2)**2)/8
assert np.max(abs(excess-stable)) < 1e-14
assert np.all(stable >= bound)
print('sector excesses at n=0,10,20,35',stable[[0,10,20,35]])
