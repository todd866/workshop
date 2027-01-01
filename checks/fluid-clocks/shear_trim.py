"""Check the terminal load signal against a truncated transport equation."""
import cmath
import math

TAU = 2*math.pi


def measure(L, diffusion, contrast=0.5, modes=4, resolution=32):
    # Moving frame z = position - time. Keep nonnegative modes only.
    steps = math.ceil(L*resolution)
    dt = L/steps
    loss = [1/L + diffusion*(TAU*j)**2 for j in range(modes+1)]
    strength = contrast/(2*L)

    def rhs(t, y):
        phase = cmath.exp(1j*TAU*t)
        back = phase.conjugate()
        v = [y[1].conjugate()] + y + [0j]
        return [-loss[j]*y[j] - strength*(phase*v[j]+back*v[j+2])
                for j in range(modes+1)]

    def add(y, k, f):
        return [a + f*b for a, b in zip(y, k)]

    y = [1+0j] + [0j]*modes
    for i in range(steps):
        t = i*dt
        a = rhs(t, y)
        b = rhs(t+dt/2, add(y, a, dt/2))
        c = rhs(t+dt/2, add(y, b, dt/2))
        d = rhs(t+dt, add(y, c, dt))
        y = [u+dt*(p+2*q+2*r+s)/6 for u, p, q, r, s in zip(y, a, b, c, d)]
    # Translate the first coefficient back to the fixed load.
    return (y[1]*cmath.exp(-1j*TAU*L)).real


def correction(L, diffusion, modes=4, resolution=32):
    return -4*math.e*L*measure(L, diffusion, modes=modes, resolution=resolution)


def check():
    worst, change = 0.0, 0.0
    for n in (16, 32, 64, 128):
        diffusion = 1/n**4
        for j in range(-4, 5):
            L = n+j/16
            signal = correction(L, diffusion)
            fine = correction(L, diffusion, 6, 64)
            exact = math.sin(TAU*(L-n))/TAU
            if j:
                assert fine*j > 0
            change = max(change, abs(signal-fine))
            worst = max(worst, abs(fine-exact))
            assert abs(fine-exact) < 102*L*diffusion+1/(27*L**2)
            assert abs(signal-fine) < 1e-6
        assert measure(n+0.25, diffusion, contrast=0) == 0
        for shift in (-0.25, 0.25):
            L = n+shift
            history = [shift]
            for _ in range(4):
                L -= correction(L, diffusion)
                history.append(L-n)
            assert abs(history[-1]) < n**(-1.5)
            print(n, *(f"{x:+.6g}" for x in history))
    print("Largest deviation from sine", worst)
    print("Largest refinement change", change)
    # Exact zero-diffusion quadrature of the measured field as a sign check.
    for L in (4.25, 7.75, 8.5):
        vals = []
        for i in range(2048):
            z = TAU*i/2048
            q = -1-(math.sin(z)-math.sin(z-TAU*L))/(2*TAU*L)
            vals.append(math.exp(q)*math.cos(z))
        assert abs(sum(vals)/2048 - measure(L, 0, modes=6, resolution=128)) < 1e-9


if __name__ == "__main__":
    check()
