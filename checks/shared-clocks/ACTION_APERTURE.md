# Can a gravitating shell carry the quantum return spectrum?

[Lean steps](ActionAperture.lean) · [Checks](check_action_aperture.py) · [Quantum spectrum](ACTION_SURVIVAL.md) · [Shell geometry](ACTION_SHELL.md)

In a conditional model of a shell clock, the infimum tick spacing for exact reciprocal survival lies between **4.0403 and 5.7139 Planck times**, rounded. The bounds concern a particular serial architecture. They supply no minimum duration for spacetime.

## What is assumed

Use $G=c=1$ and time at infinity. Combine two previously separate models by postulating a coherent spectrum of static shell branches of the same areal radius $R$. Use ADM mass as the generator of asymptotic time translations. Each branch has a flat interior, a Schwarzschild exterior and the [static junction conditions](https://arxiv.org/abs/2103.15832) in the ordinary uncharged case,

$$2M=R(1-N^2),\qquad U=R(1-N),\qquad M=U-U^2/(2R).$$

Here $U$ is proper material energy. The last identity includes gravitational binding. Allow arbitrary spectral weights, assume coherent comparison by an external reference and ignore the cost of support, preparation and measurement. Classical junction conditions do not imply this quantum prescription. No superposition of metrics solving quantum gravitational constraints is constructed.

Require capacity for a centre-to-shell null crossing in each interval $\Delta$ on **every** occupied branch, $R\le N\Delta$. This is a scheduling constraint. No measuring pulse is inserted on an evolving superposition. Take the largest mass $M$ in the closed support, hence smallest lapse $N$. If the mass width is $W$, nonnegative masses imply $W\le M$. Thus the largest difference phase in one tick is $A=\Delta W/\hbar$.

## Why the spectrum must span at least half a turn

Let $X,X'$ be independent samples of the mass distribution. For $x=\Delta(X-X')/\hbar$, survival at tick $k$ equals $\mathbb E\cos(kx)$. Prescribe $1/(1+qk)$ for $k\ge1$, where $q=d\Delta>0$. As in [ActionSurvival](ACTION_SURVIVAL.md), these are alternative measurement times.

Consider the nonnegative test

$$K_n(x)=\left|\sum_{j=0}^{n-1}(-e^{ix})^j\right|^2=n+2\sum_{k=1}^{n-1}(n-k)(-1)^k\cos(kx).$$

If $A<\pi$, the geometric sum gives $K_n(x)\cos^2(A/2)\le1$. In contrast, the target expectation grows at least linearly. Write $1/(1+qk)=\int_0^\infty e^{-s}r^k\,ds$ with $r=e^{-qs}$. Substituting $r^k$ for each cosine gives

$$\frac{n(1-r^2)+2r(1-(-r)^n)}{(1+r)^2}\ge n(1-r)/2.$$

Indeed the substituted sum is twice $\sum_{k=0}^{n-1}(n-k)(-r)^k$ minus $n$. Lean checks the recurrence for the triangular sum and the resulting inequality. Integration gives $\mathbb E K_n\ge nq/(2(1+q))$, contradicting the fixed cap as $n$ grows. Therefore $A\ge\pi$ for any positive decay rate. At zero decay a single mass suffices.

## Gravity gives the other inequality

The crossing schedule and mass relation give

$$\hbar A=\Delta W\le\Delta M\le\Delta^2 N(1-N^2)/2\le\Delta^2/(3\sqrt3).$$

The maximum is at $N=1/\sqrt3$, or $R=3M$. Thus $\Delta^2\ge3\sqrt3\,\pi\hbar$. In ordinary units replace $\hbar$ in this time-squared bound by $t_P^2=\hbar G/c^5$.

Conversely, if $\Delta^2>6\sqrt3\,\pi\hbar$, set $R=\Delta/\sqrt3$. The folded spectrum of [ActionSurvival](ACTION_SURVIVAL.md) fits in width $2\pi\hbar/\Delta<R/3$. Shift the spectrum by a small positive mass so all masses lie strictly between zero and $R/3$. This adds a global phase only. Every branch has lapse greater than $1/\sqrt3$ and passes the crossing test. This suffices under the stated spectral postulate. The exact optimum within the bracket is open.

## Finite records and controls

Use the actual target sum $B_n=n+2\sum_{k=1}^{n-1}(n-k)(-1)^k/(1+qk)$. If every sampled probability has absolute error at most $\epsilon$, put $b=B_n-n(n-1)\epsilon$. For $b>1$ substitute $A\ge2\arccos(1/\sqrt b)$ into the gravity inequality. This remains valid for $A\ge\pi$. At $q=0.1$ the necessary spacings in Planck units are

| Nonzero sample times | Exact | Error at most 0.00001 |
|---:|---:|---:|
| 15 | 1.790 | 1.780 |
| 63 | 3.251 | 3.245 |
| 255 | 3.664 | 3.654 |
| 1023 | 3.856 | 3.833 |

The table fixes the decay per tick. At fixed physical decay use $q=d\Delta$ in the test. Fixed absolute errors can overwhelm it at large $n$.

Remove serial crossing and any spacing fits by taking $R$ larger than three times the maximum mass. Remove the link between the generator and shell mass and the width bound disappears. The mean-energy result alone does not give this bracket. Extrapolating static classical gravity to Planck scales is an assumption with no demonstrated physical validity here.

Lean checks the alternating recurrence and bound, scalar finite error comparison, phase and finite averaging bounds, unbounded sample contradiction, shell identities, scheduling implication and width comparison. The spectral interpretation, integral, geometric sum estimate and existence argument remain written proofs. Python checks 2,048 exact identities, 303 phase tests and 2,020 sampled branches with and without the crossing constraint.

~~~bash
python3 -B checks/shared-clocks/check_action_aperture.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionAperture.lean
~~~
