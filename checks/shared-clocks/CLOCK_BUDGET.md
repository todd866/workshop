# How much of the quantum distinction survives the cost of sourcing gravity?

Fixed-background calculation · [Clock interaction](CLOCK_LOAD.md) · [Volume quantisation](CLOCK_ROOT.md) · [Lean algebra](ClockBudget.lean) · [Numerical test](clock_budget.py) · Output

**Revision to the population interpretation.** In a specified finite model with a gravitational energy constraint, a fixed fraction of the initial energy in at most one reference Hubble cube cannot sustain a nonvanishing distinction over the late quarter-period comparison. The trace-distance upper bound tends to zero for all initial states satisfying the budget, including entangled preparations. A comparison at fixed volume replaces the externally timed comparison on the frozen metric.

## An exactly isotropic classical sector

Use $8\pi G=\hbar=1$, the expanding flat torus of coordinate volume $V_c$, $V=V_c a^3$, $\alpha=\log(a/a_0)$, a homogeneous massless clock $T$, and massless spectators with wedge coupling $K\ge0$ from Many clocks. For each amplitude $q_j$ use six real fields, a sine and cosine of unit comoving wavenumber on each of the three axes, each multiplied by $q_j/\sqrt3$. Choose periods containing whole wavelengths. Summed proper velocity squares are $\dot q_j^2$, the gradient tensor is $q_j^2\delta_{il}/3$ in coordinate components, and the mixed contraction vanishes pointwise. All six field equations reduce to the same amplitude equation. The clock has no net spatial current from the multiplet. Thus the metric source is homogeneous and isotropic without spatial averaging. This restriction retains one amplitude per multiplet.

Set $B=V\sum q_j^2/(2a^2)$. In proper-time notation the reduced matter Lagrangian is
$$
 (V+2KB)\dot T^2/2+V\sum\dot q_j^2/2-B .
$$
Vary the lapse before fixing it, or equivalently use normal velocities and multiply the Lagrangian by the lapse. The clock charge is $P=(V+2KB)\dot T$, not $V\dot T$. Take $P\ne0$. The Friedmann constraint reads
$$
 -p_\alpha^2/(12V)+P^2/[2(V+2KB)]+\sum p_j^2/(2V)+B=0 .
$$
This includes the response of the clock inertia to the fields. The expanding branch has $p_\alpha<0$. Quantise the reduced positive root at fixed charge as in [Clock root](CLOCK_ROOT.md), with a common finite projection of the positive quadratic forms before applying inverse and square root. Use ordinary unsubtracted oscillator energies. This prescription defines a finite quantum model. It does not quantise the discarded inhomogeneous gravitational degrees of freedom.

## Comparing both evolutions

Let $C=\sqrt6|P|$, $U=6\sum p_j^2$, $W=12VB=e^{4\alpha}W_0$, $d=KP^2/V^2=d_0e^{-6\alpha}$, $0\le d_0<1$, and $x=dW/C^2$. The generators in $i\partial_\alpha\psi=G\psi$ are
$$
 G_0=\sqrt{R_0},\qquad G_K=\sqrt{R_K},\qquad
 R_0=C^2I+U+W,\quad R_K=C^2(I+x)^{-1}+U+W .
$$
Use $\alpha\ge0$ only. The clock charge, initial state and volume endpoints are common. The relationship between proper time and volume may differ. No commutation of $U$ and $W$ is assumed.

Since $0\le C^2 x/(1+x)\le dW$, one has $R_0\ge R_K\ge(1-d)R_0+d C^2 I$. Squaring the positive operator $(1-d)G_0+dCI$ gives at most the last lower bound. By square-root monotonicity,
$$
 0\le D=G_0-G_K\le d(G_0-CI).
$$
For clarity, monotonicity follows by differentiating the positive square root along an increasing matrix segment. The derivative solving $GZ+ZG=R'$ is $\int_0^\infty e^{-sG}R'e^{-sG}ds$, positive for positive $R'$.

Write $E_i=\langle G_i-CI\rangle_i$ in the corresponding evolving state and $E=E_0(0)$. Differentiating an expectation of its own generator cancels the state derivatives. Since $x'=-2x$,
$$
 R_K'=4W+2dW(I+x)^{-2}
 \le\frac{4+2d}{1-d}(R_K-C^2I).
$$
The positive derivative map above takes $R_K-C^2I$ to $(G_K-CI)(I+CG_K^{-1})/2\le G_K-CI$. Therefore
$$
 E_0(\alpha)\le Ee^{4\alpha},\qquad
 E_K(\alpha)\le Ee^{4\alpha}(1-d)/(1-d_0).
$$
Here $(4+2d)/(1-d)=4+(\log(1-d))'$ and $E_K(0)\le E$. Also $\langle G_0-CI\rangle_K\le E_K/(1-d)$. For overlap $z$ of the two pure states at the same volume, Cauchy–Schwarz for the positive operator $D$ gives
$$
 |z'|\le\sqrt{\langle D\rangle_0\langle D\rangle_K}
 \le d_0 E e^{-2\alpha}/\sqrt{1-d_0}.
$$
Integrate from $z(0)=1$ and use $1-|z|^2\le 2(1-\operatorname{Re}z)$. The trace distance $\mathcal T$ (half the trace norm) obeys
$$
 \boxed{\mathcal T^2\le\frac{d_0 E}{\sqrt{1-d_0}}(1-e^{-2\alpha})}.
$$
Use the trivial bound one whenever the right side exceeds one. A common purification gives the same upper bound for mixed inputs, including any retained reference. This covers all final measurements that use the same operation in both models. It does not cover different preloaded records, monitoring and feedback during evolution, or direct comparisons of two theory-dependent metric observables.

## What fits in a finite gravitational budget?

Set $H_b=|P|/(\sqrt6 V_0)$ at initial physical volume $V_0$, the reference Hubble rate of the bare clock alone. Require $V_0\le H_b^{-3}$ and mean bare spectator energy at most $\epsilon P^2/(2V_0)$ initially. Since $\sqrt{C^2+y}-C\le y/(2C)$, this gives $E\le\epsilon C/2$. Now $d_0=6KH_b^2$, $C=6H_b V_0$. Hence
$$
 \mathcal T^2\le
 \frac{18K\epsilon}{\sqrt{1-6KH_b^2}}(1-e^{-2\alpha}).
$$
For a fixed expansion factor this upper bound need not vanish. To compare the earlier protocol take the same volume endpoints as the bare solution with $a=\sqrt\eta$, $t=2\eta^{3/2}/3$, $H_b=1/(3t_0)$ and $\Delta\eta=\pi/2$. Thus $1-e^{-2\alpha}=\pi/(2\eta_0+\pi)$. The bound is $O(t_0^{-2/3})$ on squared distance and $O(t_0^{-1/3})$ on distance at fixed $K,\epsilon$. The original record did not impose a common finite gravitational budget.

A separate counting check uses the initial energy floor $1/(2a_0)$ of each unit-wavenumber amplitude. Compressing the sum of the squared canonical operators preserves that lower bound. At most $6\epsilon a_0/H_b=O(t_0^{4/3})$ amplitudes fit, whereas the independent fixed-background comparison used order $t_0^4$. The distance argument additionally rules out compensating with arbitrary squeezed or entangled inputs under the stated mean constraint. Subtracting vacuum energy, changing the available volume or interval, or taking a different gravitational quantisation requires a new calculation.

## Checks and limits

Seven Lean statements cover the trigonometric pairing, charge substitution, scalar spectral inequalities, overlap conversion and Hubble scaling. The gravitational reduction, matrix-order argument and quantum bound are analytic. The script compresses $p^2,q^2$ to oscillator number states 0 and 2, evolves both noncommuting roots by exponential midpoints and checks 54 cases at two resolutions. The calculation tests finite matrices, not an infinite-cutoff limit. No perturbative stability of the omitted modes or laboratory feasibility is claimed.

[Fixed expansion](CLOCK_DURATION.md) gives a complementary lower bound for a coherent input over a fixed fractional expansion.
