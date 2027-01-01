# Can a weak clock use pulses that cannot start one?

[Four-port junction](CLOCK_RAY_JUNCTION.md) · [How to seed the clock](CLOCK_RAY_CATCH.md) · [Lean steps](RayGain.lean) · [Reproduction](clock_ray_gain.py) · [Index](README.md)

A passing wave can leave two unequal oscillators with a small persistent vibration. Does that change their ability to collect energy from later waves?

**Yes, in a limit of well-separated encounters.** A silent pair stays silent under every subsequent encounter in the model below. A weakly vibrating pair changes when its spring engages. Some encounters take energy out of the vibration. Enough put energy back in for the pair to have a high probability of doubling its amplitude before losing half.

| Later incident strengths | Lower bound on doubling before halving | Mean encounters to double with no gap below threshold, leading term |
|---|---:|---:|
| Equal, at the common cap | $1-2^{-7/2}>91\%$ | $7.66\times10^5\,b_0^{-5/2}$ |
| Independent uniform, from zero to the cap | $1-2^{-15/2}>99.4\%$ | $6.82\times10^6\,b_0^{-13/2}$ |

Here $b_0$ is the seed amplitude at endpoint A in units of the stop displacement. The probability bounds apply for sufficiently small positive seeds and a fixed cap between $1-b_0/4$ and 1. A cap strictly below 1 makes even perfect alignment insufficient for starting from rest. The waiting-time column is a separate result for cap 1 as $b_0\to0$. The two lower bounds do not rank the actual success probabilities. Neither gives a deadline. Randomising the strengths makes useful encounters extremely scarce.

The feedback is mechanical. The sites keep their positions. There is no copying, measured phase, reward, clocked switch or change in wiring. The junction, pulse statistics and near-threshold supply are assumptions. The proof uses physical time.

## One encounter

Use the [four-port network](CLOCK_RAY_JUNCTION.md) with the same signed quadratic couplings, semi-infinite chains, unequal endpoint grounding and one-sided contacts. Use $g=3/20$. In the separated coordinates the pair of interest has one bound mode with frequency $\Omega=\sqrt{551/110}$ and squared weight $W=21/1210$ at A. Its free endpoint displacements are in ratio $1:-3$. A [previous encounter](CLOCK_RAY_CATCH.md) can seed this mode. For the present result take the seed as given.

An encounter brings four copies of the earlier lower-channel packet. For each port choose an independent fair sign and an independent arrival $t_j$ uniform on $[0,1]$. The signed amplitude at that port is $\sigma_j(1-\eta)A_j/2$, where either every $A_j=1$ or the $A_j$ are independent uniform $[0,1]$. All draws are independent except for the fixed parameters. The gap $\eta$ is fixed for the run. Packet energy is $(1-\eta)^2\sum A_j^2/2\le2$ in total. No port observes the state of the pair.

Shift the time origin to the mean arrival. Let $b>0$ be the current bound amplitude at A. Its free contribution is $b\cos(\Omega t+\theta)$, with $\theta$ uniform and independent of this packet group. In the scattering chain defined below, this phase law holds at each encounter. The other free contribution at A is

$$X(t)=\frac{1-\eta}{4}\sum_{j=1}^4 H_{ij}\sigma_j A_j\phi(t-t_j+\bar t),$$

where $H$ has diagonal $-1$, off-diagonal $+1$, and $\phi$ is the earlier free pulse. The incident contribution at B is $X/3$. The new state is the amplitude $b'$ of the bound oscillation after this encounter. All other local motion disperses. Globally the outgoing waves carry the energy difference.

Silent pairs have $|X|\le1$ and no force. For $b\le10^{-4}$, a sign mismatch leaves $X\le 1-3/4000$ by the [lower bound on the pulse](CLOCK_RAY_JUNCTION.md). It precludes contact even with the seed. Thus only one sign word out of sixteen can affect this particular pair. The same incident ensemble addresses every pair symmetrically.

## The narrow window in which an encounter matters

Write $a=9/5$. The free pulse satisfies $\phi(t)=1-at^2+O(t^4)$, $\phi(t)\le1-t^2$ on $|t|\le1/2$, and $\phi(t)\le1-3/200$ outside. A first contact requires every summand after matching signs, including the strength and cap factors, to be at least $1-4b$. Thus $1-A_j\le4b$ and each lag has magnitude at most $2\sqrt b$.

During the unit of time after first contact the largest force $M$ at A obeys $M\le b+M/2$. This follows from the norm bound by elapsed time for the retarded kernel $\sin(t\sqrt K)/\sqrt K$ of the chain stiffness $K$. B stays below $1/3+3b+2b$. After that unit the pulse gaps and the integrated force bound $2b$ preclude further contact. Within the unit the response correction is at most $b$, so positive force requires all the lags to have size $O(\sqrt b)$. Applying the kernel bound on this shorter interval improves the position correction to $O(b^2)$.

Use the scaled variables

$$t=\sqrt b\,v,\qquad t_j-\bar t=\sqrt b\,y_j,\qquad
A_j=1-bu_j,\qquad x=\eta/b,\qquad
h=\cos\theta-x-\tfrac14\sum_j u_j-\tfrac a4\|y\|^2.$$

For fixed strengths $u_j=0$. In either law the relevant $y,u$ stay in a bounded set, with $\sum y_j=0$. Below, errors are uniform for $0\le x\le1/2$. The contact force $f=(X+b\cos(\Omega t+\theta)+\text{response correction}-1)_+$ satisfies

$$f(\sqrt b\,v)/b=(h-av^2-\sqrt b\,\Omega v\sin\theta)_++O(b).$$

This estimate holds on a common bounded interval containing the possible support. Completing the square shifts the cap by $O(\sqrt b)$ and changes its height by $O(b)$. Its area is Lipschitz in height on bounded intervals, including at zero. Consequently, with $c=4/(3\sqrt a)$,

$$C=\int f(t)\cos(\Omega t)\,dt=b^{3/2}(c\,h_+^{3/2}+O(b)),\qquad
S=\int f(t)\sin(\Omega t)\,dt=O(b^{5/2}).$$

The leading cap is even about zero, which removes the first sine term. This cancellation is needed because the mean effect will be smaller than a typical signed kick.

## How the stored motion pays back

Projecting the retarded force onto the bound mode gives the exact two coefficients of its late motion at A,

$$\left(b\cos\theta+\frac W\Omega S,\quad -b\sin\theta-\frac W\Omega C\right).$$

Their Euclidean norm is $b'$. The energy of the whole bound mode is $\Omega^2 b^2/(2W)$ before the encounter. With $k=Wc/\Omega$,

$$\frac{b'^2}{b^2}=1+2k\sqrt b\sin\theta\,h_+^{3/2}+k^2 b h_+^3+O(b^{3/2}).$$

For opposite phases $\theta$ and $-\theta$ the first correction changes sign. There are genuine losses as well as gains. An advantage in average energy could come entirely from rare outcomes. We therefore study **inverse amplitude**, which penalises losses.

Put $j=0$ for fixed strengths and $j=4$ for random strengths. Let $m=3/2+j$ and $r=m+1$. The three relative arrival coordinates contribute $b^{3/2}$ in volume, and each variable strength contributes one power of $b$. For any fixed $q>0$, expand the squared-amplitude ratio to power $-q/2$. The term proportional to $\sqrt b$ integrates to zero in $\theta$. The coefficient at $b$ is

$$k^2 h_+^3\left(-q/2+q(q+2)\sin^2\theta/2\right).$$

For detail, relative arrival volume in the centred three-plane has density $2 b^{3/2}(1-\sqrt b\,\mathrm{range}(y))_+$. The factor 2 is the length of the common-time diagonal. This density is independent of phase, so its boundary correction does not revive the odd term. Integrating $h_+^3$ over the three-plane and the $j$ nonnegative strength deficits gives

$$4^j(4\pi/a)^{3/2}\frac{\Gamma(4)}{\Gamma(4+m)}(\cos\theta-x)_+^{m+3}.$$

This follows by integrating each deficit from zero to four times the available height, then using the radial integral in three dimensions. The cap is compactly supported, and the first-contact bounds also confine the actual changes to a fixed bounded set of scaled offsets. Thus the integrated remainder after the odd term cancels is smaller by $O(\sqrt b)$ than the order under study.

Let $I_x$ and $J_x$ be the uniform phase averages of $(\cos\theta-x)_+^{r+2}$ and $\sin^2\theta(\cos\theta-x)_+^{r+2}$ respectively. Set $L=(2/16)4^j(4\pi/a)^{3/2}\Gamma(4)/\Gamma(4+m)$, including the sign probability. We obtain

$$\mathbb E[b'^{-q}-b^{-q}\mid b]
=k^2 L b^{r-q}\left[-q I_x/2+q(q+2)J_x/2+O(\sqrt b)\right].$$

Integrating the derivative of $\sin\theta(\cos\theta-x)_+^{r+3}$ gives

$$(r+4)J_x=I_x-x\,\mathbb E[\cos\theta(\cos\theta-x)_+^{r+2}]\le I_x.$$

At zero gap equality holds. Since $I_x\ge I_{1/2}>0$, the drift is strictly negative uniformly at sufficiently small $b$ whenever $0<q<r+2$. In particular it is bounded above by a negative constant for $q=r$. For $q=r+1$ it controls the risk of falling to a much smaller amplitude.

## From one encounter to a sequence

Use a succession of independent incoming groups, with the bound amplitude passed on and a fresh uniform relative phase. This is an ideal scattering limit. No incident packet is phased in response to the oscillator. The relation to actual finite gaps is below.

**Fixed cap with a possible gap.** Take $0\le\eta\le b_0/4$ and stop at the first amplitude outside $(b_0/2,2b_0)$. Before stopping, $x\le1/2$. For sufficiently small $b_0$ the drift of $b^{-r}$ is at most $-d$ for some $d>0$. Summing up to step $n$ bounds $d\,\mathbb E[\min(n,\tau)]$ by $b_0^{-r}$. The exit time $\tau$ is finite almost surely. The stopped mean of $b^{-(r+1)}$ cannot increase. At a lower exit the inverse power is at least $(2/b_0)^{r+1}$ on that outcome. Taking the limit by Fatou gives

$$\Pr(\text{lower exit})\le2^{-(r+1)}.$$

Here and throughout, overshoots count as exits. The estimates give a sufficiently small regime without an explicit maximum seed size. If $b_0\le\eta$ the seed cannot make contact at all. A fixed nonzero gap therefore cannot amplify arbitrarily small seeds.

**Zero gap.** Put $\eta=0$ and stop only on reaching $2b_0$. For sufficiently small $b$ the relative jump is $O(\sqrt b)$, so zero cannot be reached from positive amplitude before this stop. The same telescoping bound gives finite mean time. At $q=r$ the drift is $-D+O(\sqrt b)$ where

$$D=k^2 L I_0\,r/(r+4),\qquad
 I_0=\frac{\Gamma((r+3)/2)}{2\sqrt\pi\,\Gamma((r+4)/2)}.$$

The stopped expectation of $b^{-(r+1)}$ remains bounded by its initial value. This gives uniform integrability for the stopped $b^{-r}$ at fixed $b_0$. Passing to the limit in the two-sided drift bounds is therefore justified. The final amplitude lies between $2b_0$ and $2b_0(1+O(\sqrt{b_0}))$. It follows that

$$\mathbb E[\tau]\sim\frac{1-2^{-r}}{D}\,b_0^{-r}.$$

The same negative drift also gives almost sure arrival at any sufficiently small fixed higher threshold in the zero-gap chain. There is no result here on indefinite growth or continued survival above that threshold.

## Physical interpretation and limits

The phase randomisation is a limit of free rotation between widely separated groups. For a fixed finite number of groups, take independent centre gaps uniform on $[T,2T]$, independent of packet shapes, then send $T$ to infinity. The free phase modulo a turn tends to uniform since incomplete turns have relative measure $O(1/T)$. Earlier dispersive responses vanish at the mouths. The bound mode remains. Future free packet tails are also small there before their encounter.

More explicitly, on bounded encounter windows the retarded equation is Lipschitz in the incoming traces. Each previous contact contributes its bound sinusoid plus a convolution of a decaying local kernel with bounded force of bounded duration. At fixed encounter count that remainder goes uniformly to zero in the next window. In between windows choose the window radius large enough to make all free tails and previous continuum remainders smaller than the gap to contact, while the stopped bound oscillation is small. Induction then gives the scattering approximation for any fixed number of encounters up to the small-amplitude exit, with strict crossing margins or continuous tests. The long-run probabilities and waiting times are for the limiting chain. There is no interchange of an infinite observation horizon with a fixed finite gap. The count of encounters is not elapsed time.

The drive supplies fresh energy. The total incident energy per group is bounded, but arbitrarily many groups are allowed. No permanent work is extracted from an isolated finite reservoir. A finite resource budget could expire long before amplification. The common mode changes its own access to later energy through the contact force. This supplies one feedback mechanism. It does not explain the origin of the junction, autonomous recruitment of fresh sites or emergence of physical time.

## Checks and reproduction

[Lean](RayGain.lean) checks 29 algebraic and discrete steps. They include contact bounds, the modal update algebra, phase moment inequalities, drift signs, finite stopping sums and exit-risk arithmetic. The spectral and integral reductions, probability model, remainders, stopping argument and limits are written proofs.

[Python](clock_ray_gain.py) checks 2,000 rational signs of the drift coefficient, 102 angular quadratures and 42 numerical solutions of the retarded contact equation for selected offsets, including finite gaps below threshold. The local kernel uses nine Taylor coefficients from the chain stiffness. The small-time calculations compare paired opposite phases and reflected arrival offsets to cancel the leading signed term. They test the local expansion, not the eventual probability by repeated trials. Neither the quadrature nor the finite numerical solver is an interval certificate.

Use Python 3.10 or later and Lean 4.36.0 with Mathlib.

~~~sh
python3 -B clock_ray_gain.py
lake env lean -j1 -DwarningAsError=true /path/to/RayGain.lean
~~~
