# What changes when the clock contributes to the shell mass?

[Lean](ActionRecoil.lean) · [Checks](check_action_recoil.py) · [Static shell](ACTION_SHELL.md) · [Energy-free marker](ACTION_MARK.md)

In a conditional model, give a shell clock two energy levels centred on the reference energy. The changes in the two branch frequencies have opposite signs. They cannot cancel at every positive tick for the reciprocal spectra specified below. An initially coherent clock becomes entangled with the shell by tick one. The same shell-only disturbance occurs with a classical mixture of clock levels.

## A joint Hamiltonian assumption

Use $G=c=1$ and asymptotic time. Keep the [static junction relation](ACTION_APERTURE.md) at fixed radius $R$. Let $U$ index the proper material energy including the midpoint clock contribution. Assume a tensor product of this label space and a clock with levels $s=\pm1$. For $0<e\le U$ and $U+e<R$ choose the diagonal generator

$$H(U,s)=M(U+se),\qquad M(U)=U-U^2/(2R).$$

Each static branch has its own support stresses. Classical gravity gives the branch relation. Coherent superposition, common label space, factorisation, controls and readout are postulates. This is a reduced Hamiltonian model. It does not quantise the gravitational field or account for the work of adjusting the supports. The evolution starts with both systems prepared. There is no sudden change of mass during a run.

Relative to the reference $M(U)$ the shift is $se(1-U/R)-e^2/(2R)$. The second term is common. The clock splitting is exactly $2e(1-U/R)$, giving the classical static redshift with finite level spacing. The joint term $-seU/R$ couples the clock and the shell. Dropping it removes the effect.

Let $U,V$ be independent spectral draws from the pure shell preparation. Write $z=(M(U)-M(V))\Delta/\hbar$ and $x=|z|$. For each clock level the difference phase becomes $(1-s\lambda)z$ with

$$\lambda=\frac{2e}{2R-U-V},\qquad 0<\eta=e/R\le\lambda<1.$$

Prepare the clock in an equal superposition. Tracing it out and testing the shell against its original state at tick $k$ gives

$$P_k=\mathbb E[\cos(kz)\cos(k\lambda z)],\qquad P_k^0=\mathbb E\cos(kz).$$

These are alternative tests on fresh preparations. The reference is the unsplit midpoint clock. The shell-only probability depends only on the initial clock populations.

## A finite disturbance test

Suppose $P_k^0=1/(1+qk)$ for positive integer $k$, with $q>0$. Consider either of the following.

1. The reference phase support has width $A<2\pi$. Use $\delta=\min(\pi/2,(2\pi-A)/2)$. This case is conditional on a spectrum of that width.
2. Take the explicit one-turn spectrum below, with $\delta=\pi b\eta^2/32$ and $b=q/(2(1+q))$.

In both cases write $b=q/(2(1+q))$, $r=\delta/\pi$ and $B=b\eta^2 r/16$. Among ticks 1 through any positive integer $n$ there is at least one with

$$P_k-P_k^0\ge B-\frac{4}{\pi\delta n}$$

whenever the right side is positive. In particular the two histories differ. This conservative bound concerns the largest increase. It does not identify the first changed tick.

**Proof.** The wrapped phase difference has density at least $b$ relative to the uniform circle. Indeed the difference distribution is symmetric and its Fourier coefficients are $P_k^0$. Mix circular Poisson kernels of radius $u=e^{-qs}$ over an exponential variable $s$ of mean one. The coefficients agree, which determines the probability measure by trigonometric polynomial approximation. Each kernel is at least $(1-u)/(1+u)\ge(1-u)/2$.

Use the periodic triangular function $F(z)=(1-\operatorname{dist}(z,2\pi\mathbb Z)/\delta)_+$. Before wrapping, the average of the triangles at $(1\pm\lambda)x$ is at least the triangle at $x$ by convexity on the positive half-line. On $\delta\le x\le\delta(1+\eta/2)$ the gain is at least $\eta/4$. Wrapping the shifted arguments can only help. Write $w=\Pr(x\ge 2\pi-2\delta)$ for the possible endpoint error. The gain interval has probability at least $b\eta r/2-w$, since a wrapped representative can come from the opposite edge. The expected gain is therefore at least

$$\frac{\eta}{4}(b\eta r/2-w)-w.$$

For case 1 the edge may meet the support at equality. There is no endpoint atom since the wrapped difference has a density, so $w=0$. In case 2 we show $w\le r^2$ below. Both give at least $B$.

Direct integration gives cosine weights $2(1-\cos(k\delta))/(\pi\delta k^2)$ for $k\ge1$. They are nonnegative, sum to $1-\delta/(2\pi)$ by evaluation at zero, and have tail at most $4/(\pi\delta n)$. The constant term cancels. The weighted gain through $n$ proves the assertion since each probability difference is at most one.

## A spectrum at the full turn and an entanglement check

In case 2 use reference phases on $[-\pi,\pi]$ up to a constant shift. Mix the Poisson kernel with radius $u=e^{-qZ^2/2}$ for standard normal $Z$, as in [ActionBit](ACTION_BIT.md). Its amplitude at $k$ is $1/\sqrt{1+qk}$. On both end strips of width $2\delta$ the density relative to uniform is at most one since cosine is nonpositive. For a difference of at least $2\pi-2\delta$, the two phases must occupy the two opposite corner triangles, whose combined area is $4\delta^2$. Independence gives $w\le r^2$. The chosen $\delta$ now gives the bound even after the endpoint loss.

For a coherent input the reduced clock purity at tick one is $(1+|\mathbb E \exp(2ie(1-U/R)\Delta/\hbar)|^2)/2$. Its deficit from one is $\mathbb E\sin^2(\lambda z)$. The interval $\delta/2\le x\le\delta$ has probability at least $br/2-w\ge br/4$. There $\sin^2(\lambda x)\ge(\eta r)^2$ by the chord bound. Hence

$$1-\operatorname{Tr}(\rho_{\rm clock}^2)\ge b\eta^2 r^3/4>0.$$

Since the joint input was pure and the evolution unitary this establishes entanglement within the model. Purity loss alone would not establish it for uncertain input preparation. An equally populated incoherent clock stays separable and gives identical shell probabilities. For these two specified preparations an ideal joint inverse followed by a projection on the initial equal clock superposition gives probabilities one and one half respectively. This checks initial coherence given trusted control. It is not a model-independent test of quantum gravity.

## Example and scope

Set $\hbar=1$, $R=6$, $\Delta=12$, $q=1$, and centre the reference masses at 1.5, with half-width $\pi/12$. Even the most massive split branch meets the [serial crossing schedule](ACTION_APERTURE.md) at $e=0.72$. Numerical quadrature gives

| Half splitting | First shell return | Coherent clock purity |
|---:|---:|---:|
| 0 | 0.50000 | 1.00000 |
| 0.36 | 0.50281 | 0.98739 |
| 0.72 | 0.51106 | 0.95227 |

The maximum change on doubling the integration grid over the first eight ticks was below 0.000002. This is a convergence check, not a certified error bound. The script also compares grouped and coherent projections and checks 200 mass differences. It does not implement the inverse experiment.

Lean checks the binding algebra, phase scaling, triangle inequalities, density floor, endpoint arithmetic, finite weighted witness and local purity inequality. The Hamiltonian interpretation, spectral measures, Fourier expansion, expectation bounds and entanglement inference are written arguments. This model does not rule out a static degenerate pointer or broader spectra hiding a record.
~~~bash
python3 -B checks/shared-clocks/check_action_recoil.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionRecoil.lean
~~~
