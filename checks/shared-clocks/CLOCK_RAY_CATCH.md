# Can a passing wave start a lasting clock between unequal oscillators?

[Linear chains](CLOCK_RAY.md) · [Identical oscillators](CLOCK_RAY_CHOIR.md) · [Lean steps](RayCatch.lean) · [Reproduction](clock_ray_catch.py) · [Index](README.md)

Two unequal sites each lose every small local vibration to their surroundings when isolated. Join them by a strong enough spring and they can keep a common rhythm. But a passing wave with zero projection on that vibration still leaves it empty in a linear system.

**One brief nonlinear interaction puts energy into the empty rhythm.** The same passive stop sits at each site. Only one is touched. In the worked example the other site ends up with nine times as much cycle-averaged kinetic energy at its endpoint. No clock signal, copying machinery, periodic drive or timed change of the equations is needed.

Here the signal is the mechanical exchange itself. A lasting beat can distinguish whether a pulse exceeded a threshold. All energy is conserved, including waves that escape along the chains. The fraction kept can be very small.

## The result

Take the [two chains](CLOCK_RAY.md) with no load. The endpoints A and B have unequal grounding. Let $0\le g\le3/20$ be the spring strength joining them. Use the incoming wave family below, with nominal peak $1+\delta$ at A in the absence of contact.

| Condition | Motion left at the endpoints |
|---|---|
| $-1<\delta\le0$ | None |
| $0<\delta\le1/196$ and $g\le1/12$ | None, even though there is contact |
| $0<\delta\le1/196$ and $g>1/12$ | A nonzero common sinusoid with opposite signs, plus a term tending to zero |

If the stops are removed, the same incoming family leaves no lasting local motion for any of these couplings. For fixed $g>1/12$, the energy of the whole trapped vibration satisfies

$$E_{\rm trap}\sim C(g)\delta^3,\qquad C(3/20)=28/3267.$$

At $g=3/20$ and $\delta=0.004$, the predicted leading energy is about $5.49\times10^{-10}$ and the finite calculation gives about $5.44\times10^{-10}$, out of roughly two energy units. Persistence alone does not imply a useful signal above noise.

## Equations and preparation

At each depth $j\ge0$ let $q_j$ have two real components, one per chain. Use unit masses and the stiffness operator

$$
(Kq)_0=(3I+C)q_0-q_1,\quad
(Kq)_j=3q_j-q_{j-1}-q_{j+1}\ (j\ge1),\quad
C=\begin{pmatrix}1/2+g&-g\\-g&9/10+g\end{pmatrix}.
$$

Write $x_i=q_{0,i}$ and $e_i$ for its coordinate vector in the full space. Add a one-sided spring at displacement 1 at each mouth. With $z_+=\max(z,0)$,

$$
\ddot q+Kq=-\sum_{i=A,B} e_i(x_i-1)_+,\qquad
E=\tfrac12\left(\|\dot q\|^2+\langle q,Kq\rangle+\sum_i(x_i-1)_+^2\right).
$$

On square-summable sequences $K\ge I$ is bounded. The force is globally Lipschitz and the potential continuously differentiable, so the evolution exists in both directions and conserves $E$. Time reversal changes the sign of velocity. The stops store and return elastic energy.

Set $s=\sqrt{1/25+g^2}$, $\ell=7/10+g-s$, $h=7/10+g+s$ and $r=g/(1/5+s)$. The eigenvectors of $C$ are $(1,r)$ and $(-r,1)$, respectively. We have $1/2\le\ell\le3/5$ and $0\le r\le1/3$. By the half-chain spectral calculation in [the linear model](CLOCK_RAY.md), the propagating band has squared frequencies $[1,5]$. A channel of positive shift $a$ has a bound mode exactly when $a>1$, with depth ratio $-1/a$. Only the upper channel can qualify, since

$$(h-1)(1-\ell)=\tfrac35(g-1/12).$$

When it does, write $\psi$ for the unit bound vector. Its frequency and squared overlap with endpoint A are

$$\Omega^2=3+h+1/h,\qquad W=|\langle e_A,\psi\rangle|^2=(1-h^{-2})\,r^2/(1+r^2).$$

The frequency lies just above the propagating band and depends on the coupling. The alternating tail ceases to be square summable at equality. The rest of the spectrum gives local decay of position and velocity. The endpoint spectral measure in each channel controls the whole chain because repeated applications of the tridiagonal operator to the endpoint span the finitely supported sequences. For general finite-energy data, approximate by these sequences and use the uniform energy bound.

Define the free packet $q^0(t)=(1+\delta)\cos(t\sqrt K)(e_A+r e_B)$. Use its position and velocity at $t=-1/2$ as actual initial data. This is a pure lower-channel pulse, exactly orthogonal to the upper channel at every depth. It never encounters the stops before that time, as shown below. The free peak at zero labels the origin for calculation. No device knows this time. The input energy is $E_*(1+\delta)^2$ with $E_*=(3+\ell)(1+r^2)/2$.

At $g=3/20$ the input endpoint amplitude ratio B to A is $1/3$. The final bound motion has ratio $-3$, hence the reversal of kinetic-energy shares. The common period can be read from local crossings, with opposite orientations. The limiting endpoint motions agree in displacement only at their zeros.

## Why the pulse engages only briefly

The free endpoints are $(1+\delta)(1,r)\phi(t)$ where $\phi$ is the cosine transform of a probability density. At $\omega=\sqrt{3-2\cos k}$ the density is
$\rho(\omega)=2\omega\sin k/[\pi(1+2\ell\cos k+\ell^2)]$ for $0<k<\pi$. Its second moment is $3+\ell$.

* For $|t|\le1/2$, the elementary bounds $1-u^2/2\le\cos u\le1-u^2/3$ for $|u|\le\sqrt5/2$ give $1-9t^2/5\le\phi(t)\le1-t^2$.
* For $|t|\ge1/2$, $\phi(t)\le1-3/200$. Indeed $\rho\ge1/5$ on $[5/4,2]$ since $\sin k\ge2/3$ and the denominator without $\pi$ is at most $(8/5)^2$. Up to $|t|=5/2$, the argument there lies in absolute value between $5/8$ and $5$, so $1-\cos(\omega t)\ge1/10$. Thereafter the absolute value of the interval average of the cosine is bounded by $|\sin z|/z$ with $z=3|t|/8\ge15/16$. This is at most $9/10$ by $1/z$ for $z\ge10/9$ and the upper Taylor polynomial $1-z^2/6+z^4/120$ otherwise. Thus the integral of $1-\cos$ on that interval is at least $3/40$.

For positive excess put $e=\sqrt\delta\le1/14$. No prior contact is possible. On $[-1/2,1/2]$ let $M$ be the maximum A force, provisionally up to first contact at B. The retarded kernel $\sin(t\sqrt K)/\sqrt K$ has norm at most $\min(t,1)$ for $t\ge0$. Hence the response relative to the free packet has norm at most $M/2$ there. So $M\le\delta+M/2$ and $M\le2\delta$. B stays below $(1+\delta)/3+\delta<1$, ruling out its first contact.

The quadratic peak bound now confines nonzero contact to $t^2<2\delta$, inside $[-2e,2e]$. On that smaller interval the correction is at most $M(4e)^2/2\le16\delta^2$. In particular $f(t)=(x_A(t)-1)_+\ge9\delta/20$ on $[-e/2,e/2]$. At later times the entire contact changes the free motion by at most $8e^3$ in position norm up to any proposed new contact. Since $(1+\delta)(1-3/200)+8e^3<1$, neither stop can engage after $1/2$. For nonpositive excess the free solution already satisfies the full equations.

## How much gets captured?

After contact the equations are linear again. The bound coordinate started empty. Projection of the retarded response onto it gives exactly

$$E_{\rm trap}=\frac{W}{2}\left|\int f(t)e^{-\mathrm i\Omega t}\,dt\right|^2.$$

On the support of $f$, $\Omega\le9/4$ and $\cos(\Omega t)\ge9/10$. The real part of the integral is at least $2e^3/5$ and its modulus at most $8e^3$. Thus
$2W\delta^3/25\le E_{\rm trap}\le32W\delta^3$. A positive capture is guaranteed. If the upper mode does not exist, the full response disperses locally.

For the sharp coefficient, write $t=e u$. Uniformly on $|u|\le2$ the bounded frequency band, second moment and correction estimate give

$$f(eu)/\delta=\left(1-(3+\ell)u^2/2\right)_++O(\delta).$$

The limiting cap has area $(4/3)\sqrt{2/(3+\ell)}$. Squaring the integrated response gives $C(g)=16W/[9(3+\ell)]$. As $g$ decreases to $1/12$ from above, $\ell\to17/30$, $r\to1/5$ and $W/(g-1/12)\to18/169$. Thus $C(g)/(g-1/12)\to960/18083$. The new mode spans an increasingly long tail and has decreasing overlap with a local kick.

Capture is robust at each fixed positive excess in the stated interval. Small changes of the initial data within the continuous spectral subspace preserve the strict gap outside the contact window and the nonzero final projection. This follows from continuous dependence through the finite window and the uniform energy bound on the linear evolution before and after it. The exact cubic coefficient concerns the specified family.

## One finite resource, several possible clocks

Take $m$ independent identical pairs above the coupling threshold. Supply each with the threshold energy $E_*$. Allocate a small extra total $H$ in fractions $p_i\ge0$ summing to one, by changing only pulse amplitudes. Then $\delta_i=\sqrt{1+p_iH/E_*}-1$ and

$$\sum_i E_{{\rm trap},i}=\frac{C(g)H^3}{8E_*^3}\sum_i p_i^3+o(H^3).$$

The leading factor $\sum p_i^3$ ranges from $1/m^2$ for equal shares to 1 for concentration on one pair. At $g=3/20$ with $H=2[(1.004)^2-1]$, the finite computations give the following.

| Pairs sharing the extra energy equally | Energy retained by concentrating it on one pair, divided by energy retained by sharing |
|---:|---:|
| 2 | 3.9713 |
| 4 | 15.8280 |

Sharing starts more clocks. Concentrating the same surplus keeps more energy in the oscillations. This comparison assumes a supplied allocation and a threshold baseline for each pair. It does not establish competition that spontaneously chooses an allocation, reproduction, or synchronisation between the pairs.

## Scope and reproduction

The oscillators have different grounding. The protection of the shared rhythm comes from the spectral band of the surroundings. The surviving mode exists before the pulse, its amplitude starts at zero, and the nonlinearity transfers energy into it. A time-reversed preparation can extract that energy. The model uses physical time and specially prepared finite-energy incoming waves. It assumes semi-infinite chains, no sustained load and no thermal noise. For related numerical work on nonlinear trapping by local defects see [Trapping dynamics in nonlinear wave scattering by local guiding defects](https://pubmed.ncbi.nlm.nih.gov/18607426/).

[Lean](RayCatch.lean) checks 27 scalar and finite-sum steps covering the eigenvalue thresholds, contact bounds, projection inequalities, cap algebra, energy shares and concentration bounds. The spectral, evolution, integral and limiting arguments above are written proofs.

[Python](clock_ray_catch.py) checks 1,001 rational cases and 20 finite-chain integrations. The calculations compare the projected oscillator energy with the contact integral, test zero transfer with the stops disabled or below threshold, and refine both step size and chain length. They cover the interaction window. Long-time persistence follows from the infinite-chain argument, beyond what a reflecting finite chain can certify.

Run with Python 3.10 or later and Lean 4.36.0 from a Mathlib checkout.

~~~sh
python3 -B clock_ray_catch.py
lake env lean -j1 -DwarningAsError=true /path/to/RayCatch.lean
~~~
