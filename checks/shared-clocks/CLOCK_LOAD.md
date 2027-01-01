# A material clock can lose stability while the expansion remains smooth

Hidden relative mode · [Covariant clocks and rods](CLOCK_RODS.md) · [Earlier cone check](CLOCK_CONE.md) · [Lean](ClockLoad.lean) · [Checks](clock_load.py) · Output

A free scalar clock slows as an expanding universe dilutes its momentum. In one covariant model, a massive oscillator coupled to that clock necessarily loses a positive squared propagation speed at finite expansion if it starts with a subluminal bare speed and nonzero amplitude. The same homogeneous solution admits a second interaction with no such loss. The homogeneous scale factor and both field histories agree exactly.

This is a restriction on a choice of action. It gives no instability theorem for Einstein gravity itself. Spatially varying disturbances expose the problem. An exactly unexcited oscillator stays unexcited in this example.

## An interaction invisible on homogeneous data

Use signature $(-+++)$, $8\pi G=1$, no cosmological constant, Einstein gravity and matter

$$
 \mathcal L=-\tfrac12(\partial T)^2-\tfrac12(\partial\psi)^2-\tfrac12m^2\psi^2
       +\tfrac12 F\,D,\qquad
 D=(\partial T\cdot\partial\psi)^2-(\partial T)^2(\partial\psi)^2 .
$$

Write $X=-(\partial T)^2$, $Y=-(\partial\psi)^2$. The first coupling is $F=d/X$ for $X>0$, $0<d<1$. With the clock held at rest and the oscillator unexcited, its bare squared speed is $1-d$. This would look safe in a test that ignored clock fluctuations.

On a homogeneous flat expanding background let $s=\dot T>0$, $v=\dot\psi$, $H=\dot a/a$. The gradient wedge vanishes, so $D$ and all its first variations, including the metric variation, vanish. Any smooth choice of $F$ along the solution gives

$$
 6H^2=s^2+v^2+m^2\psi^2,\quad \dot H=-(s^2+v^2)/2,\quad
 s=s_0/a^3,\quad \dot v=-3Hv-m^2\psi ,
$$

with $a(0)=1$. The full covariant action includes the clock momentum and its gradient response in the local bracket as in [Clocks and rods](CLOCK_RODS.md). Freezing the clock before varying the action discards that response.

## The collective and relative disturbances

In the local orthonormal frame, the quadratic part of $D$ is $|s\nabla\delta\psi-v\nabla\delta T|^2$. The kinetic matrix is the identity. The spatial matrix is

$$
 I-F\begin{pmatrix} v^2&-vs\\-vs&s^2\end{pmatrix}.
$$

At principal order the scalar and harmonic-gauge metric wave blocks decouple. The matter action has no derivatives of the metric, so its metric variation contributes at most first field derivatives and the scalar equations contain at most first metric derivatives. Along $(s,v)$ the speed is exactly one. Along $(v,-s)$ the squared speed is

$$
 \lambda=1-F(s^2+v^2)=1-d-d(v/s)^2 .
$$

A negative value gives imaginary high-frequency characteristics in that sector. This concerns the continuum model. The homogeneous trajectory can be followed formally through the transition, without implying a well-posed perturbed evolution there. Low-frequency modes and nonlinear stability require separate study.

## Why the first model must cross

Take $m>0$ and nonzero initial oscillator energy. The homogeneous system exists for all future proper times since $H$ decreases, controls the fields and velocities other than the cyclic clock position, and bounds growth of $a$ on finite intervals. The clock gradient is positive at every finite time. The inequality $\dot H\ge-3H^2$ gives $H(t)\ge H(0)/(1+3H(0)t)$, hence $\int H\,dt=\infty$.

Also $H\to0$. Indeed $\int v^2dt<\infty$ and $\dot v$ is bounded, so $v\to0$ by uniform continuity. If $H$ had positive limit, $s\to0$ and the energy equation would force $\psi^2$ to a positive limit. Its sign would eventually be fixed and $\dot v$ would tend to a nonzero constant, impossible.

Put $U=ma^3\psi$, $V=a^3v$, $U=R\cos\theta$, $V=-R\sin\theta$. Uniqueness prevents $R$ reaching zero. Direct differentiation gives

$$
 \dot U=mV+3HU,\quad \dot V=-mU,\quad
 \dot R/R=3H\cos^2\theta,\quad
 \dot\theta=m-3H\sin\theta\cos\theta .
$$

Eventually $m/2\le\dot\theta\le3m/2$. Each full turn then lasts at most $4\pi/m$ and integrates $\cos^2\theta$ to at least $2\pi/(3m)$ in proper time. The sum of $H$ at the ends of the turns diverges, since the integral of $H$ diverges, durations are bounded above and $H$ is decreasing. The log-radius therefore diverges. At the successive zeros of $U$, $|v/s|=R/s_0$ becomes arbitrarily large. Thus for every $d>0$ in the specified range the formal homogeneous continuation reaches $\lambda<0$ at finite time. If initially positive, it crosses zero first.

For context see [Rendall on oscillatory scalar cosmology](https://arxiv.org/abs/gr-qc/0611088). The argument above uses the displayed two-field equations directly. A clock with different dilution, a massless oscillator, an additional expansion source or higher-gradient terms can change the conclusion.

## A stable alternative and a regularity condition

Keep the canonical terms and replace $F$ by $d/(e+X+Y)$, $e\ge0$, on the positive-denominator domain. Along the same background,

$$
 1-d\le\lambda=1-d\frac{s^2+v^2}{e+s^2+v^2}<1 .
$$

For $e=0$ it reproduces the original bare speed at $v=0$ and keeps that speed throughout the history. The coefficient becomes singular when both gradients vanish. For $e>0$ it is regular near the zero-gradient state and $\lambda\to1$ at late times. More generally every bounded $F$ along this late-time trajectory forces the two speeds together, since $s^2+v^2\to0$. Conversely maintaining a finite nonzero split requires $|F|$ to grow at least as fast as $1/(s^2+v^2)$ if the split stays bounded away from zero. This is a statement about this derivative interaction. A common asymptotic speed alone does not fix the full dynamics.

## Checks

Eight Lean statements cover the one-direction Gram identity, eigenvectors, instability condition, rescaling, radial and angular algebra, the repaired bound and one finite-amplitude case. For $d=1/2$, $H(0)\le m/3$, $V(0)=0$ and $U(0)=2s_0$, the first quarter-turn takes at most $\pi/m$ and already gives $\lambda\le-3/2$. The global argument and gravitational reduction are analytic. Gemini reviewed the crossing argument.

The Python check verifies 600 exact rational spatial matrices. It also integrates only the homogeneous equations at $m=1$, $s_0=0.1$, $d=1/2$ and $V(0)=0$ using two step sizes. As $U(0)/s_0$ decreases from 2 to 0.2, the estimated first crossing moves from $mt=0.487$ to about $161.73$. Agreement on halving the step is a numerical check, not a certified error bar. No experimental data are used.

Many oscillators bounds the largest speed discrepancy and compares it with collective quantum distinguishability.
