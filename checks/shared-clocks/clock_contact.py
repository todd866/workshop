"""Radial null-loop controls for CLOCK_CONTACT.md. NumPy only.

Solve in r, log(Omega), phi directly. The estimates in the note instead
use r^2 and 2 log(Omega)+log r. No angular response is imposed on the metric.
"""
from math import sqrt

import numpy as np


def edge(n, length, power, slope, amp, direction, kappa):
    """Raychaudhuri with Omega=1 along the initial ray, parametrised by s in [0,1]."""
    out = np.zeros((n+1, 4))
    y = np.array([2., length*slope])
    step = 1/n

    def rhs(s, state):
        return np.array([state[1], -kappa*state[0]*(amp*power*s**(power-1))**2/2])

    out[0, 0] = y[0]
    for i in range(n):
        s = i*step
        a = rhs(s, y)
        b = rhs(s+step/2, y+step*a/2)
        c = rhs(s+step/2, y+step*b/2)
        d = rhs(s+step, y+step*c)
        y += step*(a+2*b+2*c+d)/6
        out[i+1, 0] = y[0]
    out[:, 2:] = amp*(np.arange(n+1)[:, None]*step)**power*direction
    return out


def evolve(n, amp, rho, mass2, kappa=1., rotate=0., powers=(2,3),
           slopes=(-.5,.5), cosm=0., flip=1.):
    """Implicit midpoint diamonds marched by anti-diagonal."""
    p, q = powers
    width, height = amp**(1/p), amp**(1/q)
    du, dv = width/n, height/n
    phi = np.zeros((n+1, n+1, 4), dtype=np.longdouble)
    e = np.array([np.cos(rotate), np.sin(rotate)])
    f = rho*e+sqrt(1-rho**2)*np.array([-e[1], e[0]])
    f *= flip
    mass = np.asarray(mass2)
    if mass.ndim == 0:
        mass = float(mass)*np.eye(2)
    assert np.array_equal(mass, mass.T)
    phi[:, 0] = edge(n, width, p, slopes[0], amp, e, kappa)
    phi[0, :] = edge(n, height, q, slopes[1], amp, f, kappa)
    residual = 0.
    for diag in range(2, 2*n+1):
        i = np.arange(max(1, diag-n), min(n, diag-1)+1)
        j = diag-i
        sw, se, nw = phi[i-1,j-1], phi[i,j-1], phi[i-1,j]
        base = se+nw-sw
        next_value = base
        for iteration in range(10):
            r, log_omega, x, y = ((sw+se+nw+next_value)/4).T
            ru, lu, xu, yu = ((se-sw+next_value-nw)/(2*du)).T
            rv, lv, xv, yv = ((nw-sw+next_value-se)/(2*dv)).T
            omega_quarter = np.exp(2*log_omega)/4
            geom = (ru*rv+omega_quarter)/r
            mx = mass[0,0]*x+mass[0,1]*y
            my = mass[1,0]*x+mass[1,1]*y
            field = cosm+kappa*(x*mx+y*my)/2
            candidate = base + du*dv*np.array([
                -geom+field*omega_quarter*r,
                geom/r-kappa*(xu*xv+yu*yv)/2,
                -(ru*xv+rv*xu)/r-omega_quarter*mx,
                -(ru*yv+rv*yu)/r-omega_quarter*my,
            ]).T
            change = np.max(abs(candidate-next_value))
            next_value = candidate
            if change < 6e-16:
                break
        residual = max(residual, change)
        phi[i,j] = next_value
    assert residual < 5e-15 and np.min(phi[:,:,0]) > 1.5
    r, ell, x, y = np.moveaxis(phi, 2, 0)
    # Independent null constraints at interior points integrated along rays.
    # Keep all one-sided endpoints for the derivatives on both ends.
    def constraint(axis, step):
        def derivative(z):
            return np.gradient(z, step, axis=axis, edge_order=2)
        lapse = np.exp(-2*ell)
        flux = derivative(r)*lapse
        src = kappa*r*lapse*(derivative(x)**2+derivative(y)**2)/2
        source_sum = np.sum(src, axis=axis)-(src.take(0,axis)+src.take(-1,axis))/2
        return np.max(abs(flux.take(-1,axis)-flux.take(0,axis)+step*source_sum))
    defect = max(constraint(0,du), constraint(1,dv))
    # Out, up, back, down. Log gain for the vector d/du.
    boost = 2*(ell[-1,-1]-ell[0,-1]-ell[-1,0]+ell[0,0])
    # Compute the connection integral independently on initial/final edges
    # using the first fundamental form, without using log differences.
    offset = np.expm1(2*ell)
    omega2 = 1+offset
    def edge_connection(j):
        # Fourth order differences and Simpson quadrature also resolve the
        # larger background boost for non-flat corner data.
        f = offset[:,j]
        d = np.zeros_like(f)
        d[2:-2] = f[:-4]-8*f[1:-3]+8*f[3:-1]-f[4:]
        d[0] = [-25,48,-36,16,-3] @ f[:5]
        d[1] = [-3,-10,18,-6,1] @ f[:5]
        d[-1] = [25,-48,36,-16,3] @ f[:-6:-1]
        d[-2] = [3,10,-18,6,-1] @ f[:-6:-1]
        w = d/(12*omega2[:,j])
        return (w[0]+w[-1]+4*w[1:-1:2].sum()+2*w[2:-2:2].sum())/3
    assert n >= 6 and n % 2 == 0
    integral = edge_connection(-1)-edge_connection(0)
    assert abs(integral-boost) < 0.01*amp**2/n
    # Causal character of the first scalar at the far corner, for f = +/-e.
    grad = (-4/omega2[-1,-1]*np.gradient(x,du,axis=0,edge_order=2)[-1,-1]
            *np.gradient(x,dv,axis=1,edge_order=2)[-1,-1])
    # Two Stieltjes weights. Trapezoidal quadrature in the edge field values.
    def weight(radii, power):
        z = 2/radii
        return np.diff((np.arange(n+1)/n)**power) @ ((z[:-1]+z[1:])/2)
    factor = weight(r[:,0], p)*weight(r[0,:], q)
    # Angular Ricci reconstructed using a backward metric stencil on r^2,
    # independent of the scalar potential expression in the field update.
    stencil = np.array([25.,-48.,36.,-16.,3.])/12
    stride = max(1, n//16)
    block = r[::-stride,::-stride][:5,:5]**2
    mixed = (stencil @ (block-block[:,:1]-block[:1,:]+block[0,0]) @ stencil)/(du*dv*stride**2)
    angular = (1+2*mixed/omega2[-1,-1])/block[0,0]
    return boost, defect, grad, factor, angular


def main():
    print("NumPy longdouble mantissa bits", np.finfo(np.longdouble).nmant)
    print("Einstein-scalar characteristic evolution. r0=2, kappa=1, Lambda=0.")
    print("F=u^2, G=v^3. Contrast = -(boost(rho)-boost(0))/h^2.")
    print("mass^2   h          grid   rho=-1      rho=0.4     rho=1       constraint   calibrated(+1)  err/area")
    for mass2 in (0., 1.25):
        defects = []
        for amp in (0.16, 0.04, 0.01, 0.0025, 0.000625, 0.00001, 0.000001):
            for n in ((32,64,128) if amp == 0.16 else (64,)):
                cases = [evolve(n,amp,c,mass2) for c in (-1.,0.,0.4,1.)]
                gain, defect, grad, scale, _ = np.array(cases).T
                response = -(gain-gain[1])/amp**2
                assert grad[0] > 0 > grad[3]
                assert np.all(np.diff(response) > 0)
                if amp == 0.16:
                    defects.append(max(defect))
                adjusted = response/scale
                err = np.max(abs(adjusted-[-1.,0.,0.4,1.]))/amp**(5/6)
                print(f"{mass2:5.2f}  {amp:10.6f}  {n:4d}   {response[0]:10.6f}  "
                      f"{response[2]:10.6f}  {response[3]:10.6f}    {max(defect):.3e}   {adjusted[-1]:.8f}   {err:.4g}")
        assert defects[2] < defects[1]/3 < defects[0]/9
        np.testing.assert_allclose(response, [-1.,0.,0.4,1.], rtol=0, atol=0.004)
    g0 = evolve(48,0.1,0.4,1.25)[0]
    g1 = evolve(48,0.1,0.4,1.25,rotate=1.3)[0]
    assert abs(g0-g1) < 1e-12
    for k in (0., 0.2, 2.):
        h = 0.00001
        a, b = (evolve(48,h,rho,1.25,kappa=k)[0] for rho in (1., -1.))
        assert abs((b-a)/(2*h*h)-k) < 0.012
    print("Passed rotation, coupling, orientation, transport and radius checks.")
    print("The two null constraint residuals decrease under mesh refinement.")


def coefficient(powers, slopes, mass2, cosm):
    """Analytic coefficient of UV in the normalised contrast, for r0=2."""
    p, q = powers
    f, g = 1/(p+1), 1/(q+1)
    ab = slopes[0]*slopes[1]/4
    c = -2*ab-1/16+cosm/4
    return (-2*c*(1-f)*(1-g)+(ab-mass2/4)*(f*(1-g)+g*(1-f))
            +(ab+1/8)*f*g)


def contrast(n, amp, powers, slopes, mass2, cosm):
    args = dict(powers=powers, slopes=slopes, mass2=mass2, cosm=cosm)
    plus, _, _, scale, _ = evolve(n,amp,0.7,**args)
    minus = evolve(n,amp,-0.6,**args)[0]
    factor = (minus-plus)/(1.3*amp**2*scale)
    return (factor-1)/amp**(1/powers[0]+1/powers[1])


def held_out():
    print("Second coefficient, orientation cosines +0.7 and -0.6.")
    print("p q     slopes       Lambda  mass^2    predicted    h=1e-3     h=1e-4     h=1e-5")
    for powers, slopes, cosm, m in [
            ((2,3),(-.5,.5),0.,0.), ((2,3),(-.5,.5),0.,1.25),
            ((2,2),(-.35,.5),.1,0.6), ((3,2),(-.5,.25),-.05,2.),
            ((2,2),(.2,.45),.08,1.25), ((2,2),(-.5,.5),0.,3.)]:
        pred = coefficient(powers, slopes, m, cosm)
        nums = [contrast(96,h,powers,slopes,m,cosm) for h in (1e-3,1e-4,1e-5)]
        print("%d %d  %6.2f %5.2f    %5.2f   %5.2f   %10.6f %10.6f %10.6f %10.6f"
              % (*powers,*slopes,cosm,m,pred,*nums))
        assert abs(pred-nums[-1]) < .003
    # The difference between two independent test problems isolates mass.
    diff = coefficient((2,3),(-.5,.5),1.25,0.)-coefficient((2,3),(-.5,.5),0.,0.)
    assert abs(diff+5/48*1.25) < 1e-14


def mixing():
    # Compare two sign choices with orthogonal input vectors. The solver
    # sees the matrix, the two reconstructions below see only geometry.
    print("Orthogonal inputs, p=2, q=3. Recover M12 by two geometric routes.")
    print("M12       h        loop          angular Ricci")
    for cross in (0., .6, -.35):
        mat = np.array([[1.,cross],[cross,2.]])
        for h in (.04,.01,.0025,.000625):
            left = evolve(64,h,0.,mat)
            right = evolve(64,h,0.,mat,flip=-1.)
            by_loop = (left[0]-right[0])/(2*h*h*h**(5/6)*(5/48))
            by_ric = (left[4]-right[4])/(2*h*h)
            print(f"{cross:5.2f}  {h:9.6f}  {by_loop:12.7f}    {by_ric:12.7f}")
            if cross == 0:
                assert left[0] == right[0] and left[4] == right[4]
        assert abs(by_loop-cross) < 0.02
        assert abs(by_ric-cross) < 0.02
        if cross != 0:
            values = []
            for n in (32,64,128):
                a = evolve(n,h,0.,mat)
                b = evolve(n,h,0.,mat,flip=-1.)
                values.append([(a[0]-b[0])/(2*h*h*h**(5/6)*(5/48)),
                               (a[4]-b[4])/(2*h*h)])
            diff = np.abs(np.diff(values, axis=0))
            assert np.all(diff[1] < 1e-4)
            print("max absolute 64-to-128 shift, fixed stencil span %.2e" % max(diff[1]))


if __name__ == "__main__":
    main()
    held_out()
    mixing()
