# How far can a rhythm spread on its own energy?

[Earlier two-site calculation](CLOCK_RAY.md) · [Lean checks](RayFront.lean) · [Interval bounds](clock_ray_front.py) · [Direct dynamics](clock_ray_front.cpp)

A pair of oscillators drives a local store. When that store can pay for a spring, it waits for zero extension and connects its neighbour. The new neighbour can do the same. No controller needs to know a frequency, count cycles, or schedule a connection.

**Two starts with identical total energy recruit different numbers of neighbours.** With a fee of 0.001 per spring, changing the sign of the first velocity changes the reach from one new neighbour to two. This is a strict result for sufficiently weak positive loads in the model below.

**The choice that reaches farther can also be the worse investment.** Connecting a neighbour changes the shape of the shared vibration. Energy that no longer fits the new vibration disperses down the chains. With no return from the new site, keeping the original arrangement wins on total energy collected. The mechanism that makes expansion possible does not by itself select expansion.

## Setup and results

Use the [two unequal mouths and their chains](CLOCK_RAY.md#two-oscillators-and-their-surroundings), called A and B, with bridge strength $3/20$. Each mouth has an independent semi-infinite chain. The starting displacements vanish. Mouth velocities are $(a,1)$ with $a=2$ or $-2$, and other velocities vanish. Each start has energy $5/2$. Put a finite queue of additional independent chains beside B. Each has boundary shift $1/2$ and starts at rest. Give each new spring strength $1/10$.

Each connected mouth collects energy at rate $\epsilon\dot q^2$ from its own displacement $q$. Only the outermost connected mouth can spend its balance on the next spring. It becomes eligible as soon as it has collected $c$. At the next crossing of equal displacements it spends $c$ and joins the next mouth. The new spring stores zero energy at attachment. Positions and momenta continue unchanged. The new tip starts with an empty store. The spent balance and any excess left at old sites cannot be used to buy the next spring. Each site acts only once.

The load and latch are supplied. The zero-extension rule prevents a hidden input of elastic energy. It does not derive a physical latch, pay for all possible devices, or show that switching with a stored record is reversible. The chain motion without loads or switches is reversible.

| Fee per new link | Extra sites reached from +2 | Extra sites reached from −2 |
|---:|---:|---:|
| 0.1 | 0 | 1 |
| 0.001 | 1 | 2 |
| 0.0001 | 2 | 3 |
| $10^{-8}$ | 5 | 6 |
| $10^{-14}$ | 9 | 10 |

These are [rationally enclosed](clock_ray_front.py) weak-load outcomes with a sufficiently long queue. First fix a fee and a finite queue, then take sufficiently small positive $\epsilon$. At exactly zero load nothing gets paid. We make no uniform claim about one fixed positive load working for arbitrarily many links.

## What happens to the rhythm?

Let $k$ count attachments after the seed pair. The mouth stiffness shift $C_k$ is the diagonal of bare shifts $(1/2,9/10,1/2,\ldots)$ plus the weighted graph Laplacian of the springs. In the sign convention alternating along the line the off-diagonal entries are positive. The other coordinates of each chain are unchanged.

There is exactly one shift $\lambda_k>1$. The original pair has highest shift $1.1$. Adding springs increases the maximum Rayleigh quotient, and the largest absolute row sum is at most $1.4$. Deleting B gives blocks whose largest row sum is at most $0.9$, so interlacing bounds every other shift by $0.9$. The top normalised mouth eigenvector $v_k$ is strictly positive after the sign change. In physical coordinates adjacent sites eventually oscillate with opposite signs.

By the [single-chain calculation](CLOCK_RAY.md#when-do-both-ends-keep-the-same-beat), set

$$
b_k=1-\lambda_k^{-2},\qquad
\omega_k^2=3+\lambda_k+\lambda_k^{-1},\qquad
\psi_k(j)=\sqrt{b_k}\,(-1/\lambda_k)^j v_k.
$$

Here $j$ is distance down a chain. The mode $\psi_k$ has norm one. Every successful attachment changes the common frequency. Its value comes from the current network. It is never passed as an instruction to a site. The new mouth has a nonzero component and, after the initial transient, can use its own crossings. With a fixed strict fee margin the delay to the next attachment diverges as the load weakens. This permits arbitrarily many joint crossings between consecutive attachments.

Write $f_k$ for the squared final component of $v_k$. Extend the old vector by zero on the new site and put

$$
T_k=|\langle\psi_k,\psi_{k+1}\rangle|^2
=\frac{b_k b_{k+1}(v_k\cdot v_{k+1})^2}
{(1-1/(\lambda_k\lambda_{k+1}))^2}.
$$

The denominator comes from the infinite chain tails. Both vectors have the same alternating signs on their shared sites. Consequently $0<T_k<1$, with strict loss because the new site was absent.

## The energy recurrence

Let $E_k$ denote the limiting mechanical energy in the localised vibration just after the $k$th attachment, including its tails. In the initial pair the upper mouth direction is $(-1,3)/\sqrt{10}$. Projection of the initial velocities gives

$$E_0=\frac{21}{121}\frac{(3-a)^2}{20}.$$

With strict comparisons, the rule for the next step is

$$
\begin{array}{ll}
 f_k E_k<c &\Rightarrow\text{stop},\\
 f_k E_k>c &\Rightarrow E_{k+1}=T_k(E_k-c/f_k).
\end{array}
$$

The leading formula does not decide equality. While the tip earns $c$, all stores together earn $c/f_k$. At attachment the shared vibration is crossing zero, so the surviving modal energy is kinetic to leading order. Projecting its velocity onto the new vibration keeps the fraction $T_k$. No part of this rule resets the outgoing waves or the remaining oscillator velocities.

For $c=0.001$ the two successive tip capacities from $a=2$ are about 0.007810 and 0.000162. From $a=-2$ they are 0.195248, 0.004628 and 0.000145. These are what the tip could collect if it waited forever at that stage. The first capacity ratio is 25, with the same initial total energy. The distinct first velocities put different fractions of that energy into the localised mode.

## Why this works through a change of network

Here are details of the weak-load argument. A fixed-network limiting energy integral by itself does not justify restarting it after an attachment.

**Local escape.** For any fixed stage, initial data of finite support or exponential decay have a bound component and an outgoing remainder. In the unloaded system the displacement and velocity of the remainder at each mouth are $O((1+t)^{-3/2})$. In each eigenchannel the [continuum density](CLOCK_RAY.md#when-do-both-ends-keep-the-same-beat) is a smooth factor times $\sin^2 u$ on $[0,\pi]$ because no shift equals one. A source at depth $j$ adds the polynomial factor
$(\sin((j+1)u)+\lambda\sin(ju))/\sin u$, from the boundary recurrence. Its derivatives grow at most polynomially in $j$ by the finite exponential sum for each sine quotient. Exponential tails therefore preserve smoothness. The phase $\sqrt{3-2\cos u}$ has only nondegenerate endpoint stationary points. The quadratic zeros of the density give the stated decay by endpoint stationary phase, or by changing to the square root of distance in frequency from each edge. In particular all these mouth traces are integrable in time.

**Control of errors.** Write $K$ for the current stiffness and $P$ for projection onto the mouths. A displacement error driven by a force $F$ satisfies $x''+Kx+\epsilon Px'=F$. With $D=\int_0^\infty\|F\|dt$, the energy norm $\sqrt{2\mathcal E}$ is bounded by its initial value plus $D$, by the energy identity. The same identity bounds $\epsilon\int\|Px'\|^2dt$ by initial energy plus that uniform norm times $D$. Thus small initial error and small integrated force give uniform small state error and small error in the square root of each accumulated work, even over unbounded times.

**The damped mode.** Suppress $k$. Set $q=y\psi$ with $y''+\epsilon b y'+\omega^2 y=0$. The residual in the full equation is $\epsilon w y'$, where $w=(P-bI)\psi$ is orthogonal to $\psi$. On that complement the inverse of $K-\omega^2 I$ is bounded by the spectral gap. Put $Z=(K-\omega^2 I)^{-1}_{\perp}w$. Subtract $\epsilon Z y'$ from the approximation. The residual becomes $\epsilon^2(bI-P)Z y''$. Its time integral in norm is $O(\epsilon)$ since the damped sinusoid has envelope $\exp(-\epsilon b t/2)$. The initial correction is also $O(\epsilon)$. Using the unloaded outgoing remainder costs only $O(\epsilon)$ in integrated force by local escape.

**The crossing.** At slow time $s=\epsilon t$, the accumulated tip collection is
$f E(1-\exp(-b s))+o(1)$ uniformly for $s\ge0$. Indeed the scalar oscillator loses energy at rate $\epsilon b(y')^2$, its energy is $E\exp(-b s)+O(\epsilon)$ by the exact damped sinusoid, and the tip takes fraction $f$ of that rate. The outgoing wave gives vanishing weighted velocity norm, as do the errors above. For $fE>c$ the threshold time in slow units tends to $-b^{-1}\log(1-c/(fE))>0$. The next zero takes bounded extra physical time because the tip has a nonzero oscillatory amplitude and the errors in displacement and velocity vanish there. At that zero $y=o(1)$ and the scalar kinetic energy tends to $E-c/f$. For $fE<c$ the uniform estimate excludes even a very late crossing of the fee.

**Old waves continue.** At each switch keep each earlier outgoing wave evolving under its original unloaded stiffness, extended by zero on later sites. The mismatch with the new equations is a bounded linear combination of its old mouth displacements and velocities, including any new spring forces. Its integrated norm from the switch onwards tends to zero by the integrable tail, since that wave has aged for a diverging time. The energy norms before and after the switch are uniformly equivalent and the actual spring starts unstrained. What remains to decompose is the previous bound velocity, up to a vanishing energy error. It decays exponentially in depth, so its new outgoing part obeys the same estimate. Its sign at the crossing can vary, but the squared overlap is unchanged. Induction proves the recurrence at every fixed finite sequence of strict tests.

## A sharp price for distance

Let $P_0=1$, $P_{k+1}=P_kT_k$. Divide the recurrence by $P_{k+1}$ and telescope. The initial mode energy needed for $m$ attachments has threshold

$$
E_0>c S_m,\qquad S_m=\sum_{k=0}^{m-1}\frac{1}{f_k P_k}.
$$

All terms are positive. A strict inequality in the other direction rules out $m$ attachments when all previous tests are strict. For these spring values,

$$
\lim_{m\to\infty}\frac{S_{m+1}}{S_m}=r_*^{-2}\simeq24.024 .
$$

This ratio concerns required initial **mode** energy at fixed fee, or equivalently the reduction of the fee needed at fixed mode energy. The weak-load limit precedes the distance limit.

To see this, normalise the staggered mouth vector temporarily to one at B. The A component is $3/(20x-13)$ at eigenvalue $x$. For $k\ge1$ the successive ratios towards the tip, read from the outside in, are
$$
r_1(x)=1/(10x-6),\qquad r_{j+1}(x)=1/(10x-7-r_j(x)).
$$
The B equation is $x=1.15+0.0225/(x-0.65)+0.1r_k(x)$. The right side decreases in $x$. On $[1.1,1.4]$ all ratios are between $1/8$ and $1/3$, and the iteration contracts by at most $1/9$. Its small fixed point $r(x)$ therefore replaces $r_k$ with uniform error $O(9^{-k})$. The limiting B equation has a unique root $x_*$ between 1.2105420 and 1.2105421. Monotonicity gives $|\lambda_k-x_*|=O(9^{-k})$. Put $r_*=r(x_*)$.

The product of the ratios matters. The sum of $\log(r_j(x)/r(x))$ converges uniformly by contraction and the positive lower bound. The fixed point is Lipschitz on this interval, so $k|\log(r(\lambda_k)/r_*)|\to0$. The squared vector norm converges to a finite positive constant by geometric domination of its components. Thus $f_k/r_*^{2k}$ has a finite positive limit.

Also $P_k$ has positive limit. Indeed embed $\psi_k$ in the longer network. Applying the new stiffness minus the old eigenvalue gives a residual of norm $O(\sqrt{f_k})$ from the new spring alone. All spectral values except the new bound mode lie at or below 5, uniformly separated from the old squared frequency by at least $3+1.1+1/1.1-5>0$. Projecting off the new bound mode gives $1-T_k=O(f_k)$. These losses are summable and every $T_k>0$. Consequently the summands in $S_m$ are asymptotic to a positive constant times $r_*^{-2k}$, proving the ratio. The main long-distance cost is the small vibration at the advancing end, even though almost all the existing vibration eventually fits each new network.

## Would selection favour expansion?

Compare stopping now with buying one spring and then stopping. Charge the fee and pool all unspent work. If joining gives an additional usable resource $B$ at the new site, the exact limiting condition to prefer joining is

$$
B>c+(1-T_k)(E_k-c/f_k).
$$

The second term is a loss of future collection. It is not destruction of mechanical energy. With $B=0$ this comparison always favours stopping. With $c=0.001$ the first break-even values are approximately 0.001995 for $a=2$ and 0.029385 for $a=-2$. A site worth 0.01 would justify expanding in the weaker case alone. The added resource is a hypothetical comparison, absent from the dynamics and reach table. No reproduction rule is used here.

## Checks and scope

Run from this directory with Python 3.11 or later, a C++17 compiler and [the same Lean setup](CLOCK_RAY.md#evidence-and-limits).

```sh
python3 -B clock_ray_front.py
out=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror clock_ray_front.cpp -o "$out/front"
"$out/front"
here=$PWD
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$here/RayFront.lean")
```

The Python code brackets the eigenvalues by rational bisection and carries outward-rounded intervals through the overlap and work comparisons. The C++ check separately evolves the springs from the initial displacement and velocity data. It integrates the squared velocity polynomial at each step, detects sign changes of relative displacement, and shortens a step to attach at the zero. No limiting work, frequency, or predicted switch time enters this simulation.

| Load | End of observation | Attachment times from +2 | Attachment times from −2 |
|---:|---:|---:|---:|
| 0.001 | 1300 | 3.282 | 3.012, 427.017 |
| 0.00025 | 4000 | 1587.559 | 21.241, 1943.302 |

The two resolutions per row used steps 0.40 and 0.25 and lengths 850 and 1050, then 1950 and 2150. Switch times agreed within $10^{-6}$ and absolute energy accounting error was under $10^{-11}$. These finite-time checks cannot exclude later switches or every missed zero. The first switches at the larger load happen very early. Initial transients contribute to the store, so the asymptotic timing formula can be inaccurate even when the attachment counts agree.

The 18 Lean declarations check the zero-strain identity, ratio bounds, radial overlap series, a correction identity, fee accounting, conditional one-versus-two comparison and the one-link investment criterion. The spectral and perturbation analysis, propagation limit and asymptotic distance law are written proofs. The model uses physical time, a seed pair, a one-way queue of available neighbours and a supplied latch. It recruits idle sites. It leaves open competition between established clocks and the origin of the latch itself.
