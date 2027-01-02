# What does finer clock resolution cost a quantum return?

[Lean steps](ActionSurvival.lean) · [Numerical controls](check_action_survival.py) · [Why reciprocal return?](ACTION_SURVIVAL.md)

An exact return law at every tick is compatible with bounded quantum energy at a fixed tick spacing. Refining that spacing at fixed physical decay rate costs a logarithm in mean excitation energy. This calculation assumes quantum mechanics, including $\hbar$. It tests whether the earlier classical response can be realised as a survival probability. The signal energy of the classical contest and the excitation energy here are different resources.

## Statement

Let $X$ be excitation angular frequency, distributed according to the spectral measure of a normalised pure state for a time-independent Hamiltonian bounded below. Set the energy origin at the lower bound. Write $m=\mathbb E X$, so mean excitation energy is $\hbar m$. Ask for the unperturbed survival probability

$R(k\Delta)=|\mathbb E e^{-ik\Delta X}|^2=\frac1{1+dk\Delta},\quad k=1,2,\ldots$

with $d>0$, $0<q=d\Delta\le1$. These are alternative readout times on identically prepared systems. Repeated projective measurements along one run can change the law. Allow arbitrary spectral measures on the nonnegative half-line. Denote the infimum of $m$ by $m_*$.

$\frac d\pi(\log(1/q)-1)\le m_*\le
\frac d\pi\log(1/q)+d\left(\frac12+\frac{1+\log(2\pi)}{\pi}\right).$

Thus the leading coefficient is sharp. The lower bound already holds for the first $\lfloor1/q\rfloor$ ticks. For a fixed finite energy budget the continuum law down to arbitrarily small times is impossible. The bound is about the required mean excitation, independent of irreversible erasure. The response between sample times is unconstrained.

## Lower bound independent of design

For real $y$ and finite $n$,

$\sum_{k=1}^n\frac{1-\cos(ky)}{k^2}\le\frac{\pi}{2}|y|.$

For $0\le y\le2\pi$, project the indicator of $[0,y]$ onto the orthonormal sine and cosine modes through $n$ in ordinary Lebesgue measure on the circle. Each pair contributes $2(1-\cos ky)/(\pi k^2)$ to the squared projection norm, at most $y$ in total. Use evenness and reduction modulo $2\pi$ for other arguments.

Apply this to $y=\Delta(X-X')$ with an independent copy $X'$. Its mean cosine at harmonic $k$ is $R(k\Delta)$. Since $\mathbb E|X-X'|\le2m$, the weighted loss sum is at most $\pi\Delta m$. For $n=\lfloor1/q\rfloor$ the same sum is

$\sum_{k=1}^n\left(\frac qk-\frac{q^2}{1+qk}\right)
\ge q\log(n+1)-nq^2\ge q(\log(1/q)-1).$

No finite variance assumption enters. If the loss at each required tick is at least a fraction $b$ of target loss, the lower bound scales by $b$. Fixed absolute error need not preserve it.

## A positive spectrum achieving the coefficient

Use a distribution of positive frequency jumps with intensity density

$\nu(x)=\frac d\pi\int_0^\infty\frac{e^{-s}}{(d\,s)^2+x^2}\,ds,\qquad x>0.$

Two bounds follow by dropping either the exponential or the squared product, respectively,

$\nu(x)\le\min\{1/(2x),d/(\pi x^2)\}.$

The cosine integral of $1/(a^2+x^2)$ on the positive half-line is $\pi e^{-a|t|}/(2a)$ for $a>0$ (integrate the complex exponential on the upper semicircle for $t\ge0$, picking the pole at $ia$, then use evenness). Consequently

$2\int_0^\infty (1-\cos(tx))\nu(x)\,dx
=\int_0^\infty e^{-s}(1-e^{-sd|t|})\,\frac{ds}{s}
=\log(1+d|t|).$

The last equality follows by integrating $e^{-s(1+v)}$ over $0\le v\le d|t|$ and then over $s$. All exchanges here use nonnegative integrands after taking the cosine difference.

Let $M=2\pi/\Delta$. Use independent Poisson counts on disjoint dyadic frequency bands with means given by the integral of $\nu$ on each band. For each count sample independent jumps with density proportional to $\nu$ there. Fold each jump to $[0,M)$ modulo $M$, add the folded jumps, then reduce the sum modulo $M$ to obtain $X$. Before the final reduction the expected sum is at most

$\int_0^\infty\min(x,M)\nu(x)\,dx
\le d/2+(d/\pi)\log(M/d)+d/\pi$

by splitting at $d$ and $M$. Hence the sum converges almost surely. For one band, summing the Poisson series gives characteristic function $\exp(\int (e^{-itx}-1)\nu(x)\,dx)$ at grid times because the folds leave the phase fixed. Multiply over finitely many bands, square the modulus, and pass to the limit by bounded convergence. The cosine integral above gives exactly the required survival probability. This construction specifies a spectral measure once. No jumps happen during evolution. Take the constant unit vector in $L^2$ of the resulting probability law and Hamiltonian multiplication by $\hbar X$. Its spectrum is bounded by $\hbar M$ and may be continuous. One may add a zero-energy state of zero weight.

## Static clocks and interpretation

With positive static lapse $N$, local time spacing is $N\Delta$ and local rates are $d/N,m/N$. The dimensionless resolution $q$ and the bounds expressed in conserved energy agree across observers. This assumes a common stationary generator with simple redshift and ignores backreaction. It says nothing about a vanishing lapse or dynamical gravity.

The preceding [finite memory result](ACTION_SURVIVAL.md) counted modes as the number of samples grew at fixed response per tick. Here the physical rate stays fixed while each tick gets shorter. A fixed per-tick loss would change the question. Nothing here forces a population to select the spectrum, identifies the survival probability with an actual detector, or derives Planck's constant.

## Verification scope

Lean checks the harmonic loss lower bound, finite weighted averaging conditional on the kernel bound, scalar energy comparison, wrap identity, upper estimate simplification and lapse algebra. The projection argument, continuous spectral construction and analytic estimates are written proofs.

Python checks 500 kernel arguments and approximates the construction by quadrature. For numerical efficiency it reflects wrapped angles into $[0,\pi]$ before adding them, preserving every sampled cosine. The absolute wrapped Cauchy angle has density $(1-r^2)/(\pi(1-2r\cos a+r^2))$ with $r=e^{-qs}$, by summing its cosine series. Multiply by $e^{-s}/(2s)$ for the jump intensity. At $d=1$ the largest absolute survival error on the first eight ticks across seven grids was below 0.000019. The pre-reduction mean increased by about 0.220636 per doubling averaged over the final two doublings, close to $\log(2)/\pi$. These checks do not certify the continuum limit.

~~~bash
python3 -B checks/shared-clocks/check_action_survival.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionSurvival.lean
~~~
