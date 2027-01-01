# When does joining another clock pay both partners?

[Two loads](CLOCK_RAY.md) · [Recruiting idle neighbours](CLOCK_RAY_FRONT.md) · [Lean](RayMerge.lean) · [Reproduction](clock_ray_merge.py)

Two clocks already running at different frequencies can each collect more energy by connecting. They need no common start or reference beat. Each saves its own connection fee. At equal displacement, the speed at which they pass one another tells them whether to connect.

**Both can approach their individual best returns at the same contact.** The comparison includes a controller that knows both complete trajectories and can choose any one affordable equal-displacement switch of the specified kind. The local rule needs only two paid indicators, contact and relative speed. Both stores gain even after paying the fees. Connecting instead when both move fast in the same direction loses money for both.

The economic incentive comes from where the energy goes. Each clock can collect energy at its own end of a long chain. The interior drains energy beyond its reach. A well-timed connection puts more motion near both collectors in a single oscillation with opposite signs. If all dissipation were equally useful, the pair could already collect all its initial energy separately. No passive switch could improve both returns after fees.

## Mechanical assumptions

Take two semi-infinite chains A and B. The two displacements at depth $j$ form $q_j$. The mouths are at $j=0$. For a real symmetric matrix $C$ acting there, use

$$
\ddot q+\epsilon\dot q+K_Cq=0,\quad
(K_Cq)_0=(3I+C)q_0-q_1,\quad
(K_Cq)_j=3q_j-q_{j-1}-q_{j+1}\quad(j\ge1).
$$

This changes the [earlier load law](CLOCK_RAY.md). Uniform drag acts on **every** mass. Store $i$ receives only $\epsilon\dot q_{0,i}^2$ per unit time. The mechanical energy $(\|\dot q\|^2+\langle q,K_C q\rangle)/2$ falls at rate $\epsilon\|\dot q\|^2$. The stores represent ideal local loads, with no credit for lost interior energy. We do not extract work from equilibrium heat. The unloaded fixed networks are reversible. The stores, damping and one-use switch supply irreversibility.

Initially $C=\operatorname{diag}(11/10,6/5)$. Each store starts empty. Once both have at least $c=1/50$, allow one switch at equal mouth positions $x$. Each store pays $c$. Positions and velocities are continuous. Replace $C$ with

$$
C'=\tfrac12 I+\tfrac{13}{20}
\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

The new bridge starts unstrained. Reducing the two ground springs releases $13x^2/20$ from the mechanical system. Discard this energy. No spring injects work. This rule supplies specific hardware and assumes its operating costs fit the fees.

## The two starting clocks

For a scalar boundary shift $\lambda>1$ the normalized bound profile, mouth weight and squared frequency are

$$
h_\lambda(j)=\sqrt{b_\lambda}(-1/\lambda)^j,\qquad
b_\lambda=1-\lambda^{-2},\qquad
\Omega_\lambda^2=3+\lambda+\lambda^{-1}.
$$

Substitution gives the eigenvector. A decaying solution off the continuous band $[1,5]$ must have ratio $-1/\lambda$ by the first row. Thus for our positive shifts there is just one such mode if $\lambda>1$ and none if $\lambda<1$. See the [boundary resolvent](CLOCK_RAY.md) and [local decay argument](CLOCK_RAY_FRONT.md).

Start each chain in its own mode with one energy unit and arbitrary phase $\phi_i$. Its scalar displacement and velocity start at $\sqrt2\cos\phi_i/\Omega_i$ and $-\sqrt2\sin\phi_i$. The mouth weights are $b_A=21/121$ and $b_B=11/36$. If left alone each store eventually receives exactly $b_i$. Until switching it receives $b_i(1-E_i(t))$ where $E_i$ is remaining modal energy. For $u=\exp(-\epsilon t)$,

$$
E_i(t)=u(1+O(\epsilon)),\qquad
U=1-c/b_A=929/1050.
$$

The error is uniform in time and phase by the damped sinusoid with frequency $\sqrt{\Omega_i^2-\epsilon^2/4}$. Since $b_A<b_B$, both can first pay at $u=U+O(\epsilon)$. Later affordable switches satisfy $u\le U+O(\epsilon)$.

## Which contacts occur?

Write $v,w$ for the two mouth velocities. Connect at the first affordable equality of displacement with $|v-w|\ge h$. Define

$$
h_*=\sqrt{2Ub_A}+\sqrt{2Ub_B}=1.28948753446\ldots
$$

For every fixed $1.26\le h<h_*$ and sufficiently small positive damping, **every initial phase pair connects at $u=U+o(1)$**. For fixed $h>h_*$ even the speed envelope is too small as damping tends to zero. We leave the endpoint open.

To see existence, freeze the amplitudes at eligibility in the zero-damping limit. The squared frequency ratio is $(551/110)/(151/30)=1653/1661$, with an odd power of 3, so the frequency ratio is irrational. After one oscillator returns to a chosen angle, its repeated periods advance the other by an irrational rotation. This visits every open arc. Indeed two of sufficiently many turns lie arbitrarily close by pigeonhole, giving a nonzero small step in one direction whose repeated use makes a fine net.

At simultaneous zero displacement with opposite velocities the relative speed is $h_*$. The displacement difference changes sign and the speed test has slack on a small interval. Nearby phases have a crossing there too. Density therefore gives a future successful interval for every pair of phases. By continuity these open sets cover the phase torus, so a finite subcover bounds the wait uniformly for fixed $h$. Small damping and the small amplitude errors at eligibility preserve those strict sign and speed tests on this bounded interval. This proves the claim without a shared phase origin. For the control $|v+w|\ge1.26$ use the same argument around equal velocity signs. The speeds differ in magnitude, so this crossing is transverse as well.

## How much can each keep?

After connection the symmetric channel has shift $1/2$, so it disperses. The antisymmetric channel has shift $S=9/5$, $b_S=56/81$ and $\Omega_S^2=241/45$. Both ends now share zero crossings in the surviving mode. Its amplitude decays. There is no indefinitely powered clock here.

At contact the two old profiles are $x(-1/\lambda_i)^j$ and the velocities have the same geometric factors. Summing their overlaps with $h_S$ gives

$$
a=\frac{\sqrt{b_S}}{1-1/(\lambda_A S)},\quad
b=\frac{\sqrt{b_S}}{1-1/(\lambda_B S)},\quad
(y_*,\dot y_*)=\frac1{\sqrt2}((a-b)x,av-bw).
$$

Each mouth collects $b_S/2$ of the new mode's energy. Set $g=b_S/8$. The future collection per mouth and net gain relative to staying isolated are

$$
W=g\big[(av-bw)^2+\Omega_S^2(a-b)^2x^2\big],\qquad
G_i=W-u b_i-c+o(1).
$$

Here the actual collection is $W+o(1)$ as $\epsilon\downarrow0$. The equality of the leading terms follows from the mode shape. The two accounts never pool energy.

**Why the continuous band makes a vanishing contribution.** On each channel substitute $q=e^{-\epsilon t/2}z$ after contact. This replaces $K$ by $K-\epsilon^2 I/4$ and adds $\epsilon q(0)/2$ to the starting velocity of $z$. For the geometric profiles the continuous mouth spectral densities have a square-root factor at each band edge times a smooth function, as in the preceding local decay argument. No shift is at the edge resonance $1$. The frequency change $E\mapsto\sqrt{E-\epsilon^2/4}$ is smooth with uniformly bounded derivative and inverse derivative on the band for small damping. Plancherel thus bounds the continuous mouth velocities in time $L^2$ uniformly, including the exponential prefactor and its derivative. Their integrated load is $O(\epsilon)$, and the mixed work is $O(\sqrt\epsilon)$ by Cauchy–Schwarz. Uniformity follows from the bounded coefficients in this fixed finite span of profiles. The bound component loses its entire energy to uniform drag with the stated fractions.

One can also start just the two mouths, scaling the initial scalar displacement and velocity above by $1/\sqrt{b_i}$ and setting the interior to zero. This preserves the projections while adding radiating energy. Compare each choice to isolation with the very same preparation. The continuous work before eligibility is $o(1)$ by the same estimate. Its local displacement and velocity decay as $O((1+t)^{-3/2})$ uniformly by the square-root edge integral, so eligibility and the transverse crossing argument persist. Continue that old radiation under its original operator after the switch. Its error force is supported at the mouths and has time-integrated norm $o(1)$ since the switch time tends to infinity. The energy estimate in [the preceding calculation](CLOCK_RAY_FRONT.md) with damping projection $I$ makes its effect on subsequent work $o(1)$. This variant costs extra initial energy and makes no assertion about typical random preparations.

## A common optimum

At equal displacement, $v^2+\Omega_A^2x^2=2u b_A+o(1)$ and similarly for B. Put $p=\sqrt{2u b_A}$ and $q=\sqrt{2u b_B}$. Using $-vw\le pq+o(1)$ gives

$$
W\le uR-gD x^2+o(1),\quad
R=g(a\sqrt{2b_A}+b\sqrt{2b_B})^2,\quad
D=a^2\Omega_A^2+b^2\Omega_B^2-\Omega_S^2(a-b)^2>24.
$$

Since $R=0.41830325505\ldots>b_B>b_A$, waiting a positive amount of slow time costs **both** partners. Even a controller with perfect foresight can achieve at most

$$
\limsup_{\epsilon\downarrow0}G_i\le U(R-b_i)-c
=\begin{cases}
0.1965450657\ldots & i=A,\\
0.0797548694\ldots & i=B.
\end{cases}
$$

Declining to switch gives zero. The local gate approaches both bounds as damping goes to zero first and then $h$ increases to $h_*$. Indeed the velocities must then approach their two envelope magnitudes with opposite signs, forcing $x\to0$. This holds for lower and upper limits over phases. Conversely, approaching either optimum forces $u\to U$, $x\to0$ and opposite motion by the strict losses in the inequalities. The argument selects a relationship between motions without awarding points for synchrony. It does not optimize over alternative spring designs, multiple switches or energy injection.

**A margin away from the optimum.** At eligibility the limiting speed magnitudes are below 0.56 and 0.74 and $|x|<0.26$. For a difference of at least 1.26 the signs oppose and magnitudes are at least 0.52 and 0.70. Since $5/3\le a\le1.7$ and $1.5\le b\le1.6$,

$$
g((5/3)0.52+(3/2)0.70)^2-U b_B-c>0.027.
$$

Thus for every fixed gate in the stated range each gains more than 0.027 for all sufficiently small positive damping. For a **sum** of magnitude at least 1.26 the signs agree, $|av-bw|\le0.32$ and $|a-b|\le0.2$. Then $W<0.011$, less than the fee alone. Simultaneously reversing both velocities leaves the comparison unchanged.

## Competition and missed contacts

Suppose a device pays a separate installation cost $k$ whether it connects or not. A compatible partner occurs with probability $p$. Let $G$ be its positive mean gain conditional on such a match, including zero gain for missed contacts and the switch fee for successful ones. If output is proportional to net collection and unpaired devices receive their isolation return, the gate beats isolation exactly when $p>k/G$. Both sides must meet their own test for mutual advantage. A useful pair can fail to spread from rarity. This is a conditional payoff comparison with supplied matching and costs. It does not explain how a latch evolves.

The grid below tests 64 equally spaced phase pairs for each rule and damping. Returns are numerical means over all 64 starts. A missed contact earns zero extra. The scan covers 3,000 time units after eligibility.

| Drag | Gate | Detected switches | Mean gain A | Mean gain B |
|---:|---|---:|---:|---:|
| 0.0001 | difference 1.26 | 32 | 0.09170 | 0.03399 |
| 0.0001 | difference 1.28 | 8 | 0.02400 | 0.00945 |
| 0.00001 | difference 1.26 | 64 | 0.18187 | 0.06553 |
| 0.00001 | difference 1.28 | 64 | 0.19210 | 0.07597 |
| 0.00001 | sum 1.26 | 64 | −0.16866 | −0.28475 |

A stricter gate improves the return on successful encounters in these examples. At the larger drag it misses enough opportunities to reverse the ranking for **both** partners. These are finite grid comparisons, with no assumption that the search certifies every first crossing or a population distribution.

## Independent finite-damping calculation

For the bound initial profiles the code computes the actual post-contact loads by frequency quadrature, without discarding the continuous band. At $s=i\xi$, set $z=3+s^2+\epsilon s$ and choose the root $|m|<1$ of $m+1/m=z$. The first row of the half-line resolvent is $m^j/(z+\lambda-m)$ by substitution. Applying it to the transformed initial data gives

$$
Q_\pm=\frac{1}{\sqrt2(z+\lambda_\pm-m)}
\left[\frac{(s+\epsilon)x+v}{1+m/\lambda_A}
\ \pm\ \frac{(s+\epsilon)x+w}{1+m/\lambda_B}\right],
\qquad (\lambda_+,\lambda_-)=(1/2,9/5).
$$

Rotate back by $Q_{A,B}=(Q_+\pm Q_-)/\sqrt2$. Plancherel gives each collection as $\epsilon/\pi$ times the integral of $|sQ_i-x|^2$ over positive frequencies. The script resolves both band edges and the localized resonance, and substitutes $\xi=4/t$ on the tail. The largest coefficient change on doubling the quadrature mesh was below $2\times10^{-8}$ in these runs. This is a convergence diagnostic, not a certified error bound.

Run from this directory with Python 3.10+ and a Mathlib environment (tested with Lean 4.36.0).

```sh
python3 -B clock_ray_merge.py
lake env lean -DwarningAsError=true RayMerge.lean
```

The Python script brackets the limiting constants using rational arithmetic and runs 576 numerical trials. The 13 Lean theorems check scalar energy and overlap identities, speed and sign bounds, the payoff margins, the upper bound algebra and the installation threshold. The spectral analysis, recurrence of contacts and limiting optimum are written arguments. This model assumes physical time. It gives a reason for two collectors to respond to each other's motion. It does not establish that all communication began with resource exchange, or that either clock intentionally sends a message.
