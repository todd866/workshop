# Can a rhythm spread through fixed springs without copying?

[How one pair starts](CLOCK_RAY_CATCH.md) · [The isolated pair](CLOCK_RAY_GAIN.md) · [Lean steps](RaySpread.lean) · [Numerical checks](clock_ray_spread.py) · [Index](README.md)

Give one pair of oscillators a weak persistent vibration. Leave its neighbour silent. Send passing waves to either one at random. Each wave on its own would leave a silent network silent. Can the neighbour pick up the beat?

**A passive spring between the pairs suffices in this model.** A displacement difference engages the spring. The very force that moves energy also transmits phase. The neighbour first responds a quarter cycle behind. A second neighbour responds half a cycle behind the original. The sites remain fixed and nobody reads or copies a phase.

There is a sharp distinction between starting a neighbour and handing over the whole vibration. In the averaged equations the ratio $\gamma$ of link stiffness to local stop stiffness controls the outcome.

| $\gamma$ | Peak share at the second pair through scaled time 5, numerical | Can it take the entire initial bound energy in finite scaled time? |
|---:|---:|:---|
| 0 | 0 | No |
| 0.050 | 6.35% | No |
| 0.085 | 41.98% | No |
| 0.086 | 100% (rounded) | Yes |
| 1 | 100% (rounded) | Yes |

For two pairs the dividing value is

$$\gamma_*=\frac{1-2^{-3/4}}{2(2^{7/4}-1)}=0.08575877938\ldots.$$

At equality the shares tend to half. Above it the energy can move back again. **This is transport of one finite store.** It gives neither two full copies nor a permanent winner. With the pulses stopped, nonzero bound motions persist in the ideal model. Exact complete transfer is a statement about the limit. At small finite seed strength the conclusion is high probability of arbitrarily close transfer in the specified order of limits.

The broad phenomenon of trapping in a pair of nonlinear oscillators has precedents, for example [self-trapping in a discrete nonlinear Schrödinger dimer](https://journals.aps.org/prb/abstract/10.1103/PhysRevB.34.4959). The question here is which interaction and threshold follow from this particular mechanical contact law.

## Physical assumptions

Use a fixed finite simple graph with $N$ vertices. At each vertex put the two semi-infinite chains and the two unit one-sided springs of [RayCatch](CLOCK_RAY_CATCH.md), at internal coupling $g=3/20$. Write $x_i$ for the displacement of mouth A at vertex $i$. For each undirected edge add the potential

$$V_{ij}=\frac{\gamma}{2}\bigl(|x_i-x_j|-1\bigr)_+^2.$$

Here $r_+=\max(r,0)$. Opposite forces at the endpoints do work at rate $-\dot V_{ij}$. All springs are permanent. The full equations including the chains conserve mechanical energy and reverse under velocity reversal. Incoming waves are part of the preparation. Their time reverse would require the corresponding outgoing waves.

Each pair has unequal local grounding, yet each **pair as a whole** has the same available bound frequency $\Omega=\sqrt{551/110}$, with squared weight $W=21/1210$ at A. The rest disperses locally. Write the bound part at A as $\varepsilon u_i\cdot n(t)$ with $n(t)=(\cos\Omega t,\sin\Omega t)$, and that at B as $-3$ times this. The energy of this mode is $\Omega^2\varepsilon^2|u_i|^2/(2W)$. Use the same rotating basis throughout. Initially $u_0=e=(1,0)$ and the other vectors vanish. The arbitrary origin of phase fixes the notation. A previous over-threshold wave can supply the seed.

At each encounter independently choose a uniform vertex $i$ and strength $A$ uniform on $[0,1]$. Send the lower-channel packet from RayCatch there, of energy $2A^2$, centred at $T_i$ for this encounter. Its free trace at A is $A\phi(t-T_i)$ and at B one third as much. This is a different incident law from the four independent arrivals in RayGain. At zero seed no contact force occurs in an isolated encounter, even with links. With no links, a silent neighbour remains silent.

First fix the seed and any finite packet count. Separate consecutive centres, including the first from the origin, by independent uniform gaps in $[L,2L]$ and take $L\to\infty$. Work up to a fixed bound on the normalised amplitudes. This gives the isolated encounter chain. Indeed the earlier dispersive tails vanish locally, as do the incoming tails of all later packets. For a finite train they are uniformly small away from their own centres. Outside the contact windows there is a strict margin. On each window continuous dependence for the Lipschitz spring forces gives convergence of the outgoing bound coefficients, inductively over the train. A uniform long gap modulo the period approaches uniform phase independently of the past. All sites see the **same** basis angle at that encounter. This randomises when the next packet arrives without resetting any relative phase.

Only then take $\varepsilon\to0$ and increase the count as below. No estimate here controls an infinite train at fixed separation. The construction assumes physical time, a seed, a compatible frequency and a supply of near-threshold waves. It supplies no periodic timetable.

## From contact to motion

Let $J(a,b)=(-b,a)$, $h=(1-A)/\varepsilon$, $a=9/5$ and $n=n(T_i)$. The [pulse estimates](CLOCK_RAY_CATCH.md) give $\phi(t)=1-at^2+O(t^4)$, $\phi(t)\le1-t^2$ on $|t|\le1/2$ and $\phi(t)\le1-3/200$ outside. The [negative tail bound](CLOCK_RAY_JUNCTION.md) gives $\phi\ge-1+3/1000$.

For $\max |u_i|\le R$ fixed, first contact requires $h\le2R$ and a lag of order $\sqrt\varepsilon$. Only the local A spring and links with the pulsed end ahead can engage. To see that this remains true through the response, take a window of radius $C\sqrt\varepsilon$ with $C^2>4R+4$. In it the free excess is at most $2R\varepsilon$. The retarded displacement kernel has norm at most elapsed time. Thus the largest force is bounded by a fixed multiple of $\varepsilon$ plus $O(\varepsilon)$ times itself, with constants depending on the fixed graph, $R$ and stiffness. Displacement corrections are $O(\varepsilon^2)$ inside. The global kernel bound 1 gives $O(\varepsilon^{3/2})$ thereafter, too small to overcome the free gap at the window boundary or farther out. A first later contact is impossible.

Set $v=(t-T_i)/\sqrt\varepsilon$. Divided by $\varepsilon$, the local force magnitude is $(n\cdot u_i-h-av^2)_++O(\sqrt\varepsilon)$. On the link to $j$ replace $u_i$ by $u_i-u_j$ and multiply by $\gamma$. Integrating a positive parabolic cap gives $4r_+^{3/2}/(3\sqrt a)$ for height $r$. Projection of a negative force onto the bound mode uses $-(W/\Omega)\sin(\Omega(t-t'))$. Expanding this sine in the fixed basis gives **$-Jn(t')$**, a quarter turn. Put $K=4W/(3\sqrt a\,\Omega)$ and $Q(z)=(n\cdot z-h)_+^{3/2}$. Then

$$\Delta u_i=-K\sqrt\varepsilon\,Jn\left[Q(u_i)+\gamma\sum_{j\sim i} Q(u_i-u_j)\right]+O(\varepsilon).$$

Each neighbour receives the opposite link term with the same error order. These errors apply on the eligible window $h\le2R$ only. All increments outside it are zero.

## The averaged equations

The deficit has density $\varepsilon$ on $[0,1/\varepsilon]$. Integrating $Q$ gives $\varepsilon(2/5)(n\cdot z)_+^{5/2}$ for bounded $z$ and small seed. Put $P(z)=z|z|^{3/2}$. Rotation of axes to $z$ and reflection of the transverse coordinate give

$$\mathbb E_n[Jn(n\cdot z)_+^{5/2}]=M JP(z),\quad
 M=\mathbb E[(\cos\theta)_+^{7/2}]
 =\frac{\Gamma(9/4)}{2\sqrt\pi\,\Gamma(11/4)}.$$

Either endpoint can be pulsed. The two contributions to the mean link force add because $P$ is odd and the reaction reverses sign. With $\beta=2KM/5\simeq0.000612576$, the conditional mean step at vertex $i$ is

$$-\frac{\beta\varepsilon^{3/2}}{N}J\left[P(u_i)+2\gamma\sum_{j\sim i}P(u_i-u_j)\right]+O(\varepsilon^2).$$

For $\gamma>0$ put $\lambda=1/(2\gamma)$ and $s=2\gamma\beta\varepsilon^{3/2}m/N$ after $m$ encounters. The limiting motion is

$$\frac{du_i}{ds}=-J\left[\lambda P(u_i)+\sum_{j\sim i}P(u_i-u_j)\right].$$

The conserved quantities used here are

$$\sum_i |u_i|^2=1,\qquad
 H=\lambda\sum_i |u_i|^{7/2}+\sum_{\{i,j\}\ \mathrm{edge}} |u_i-u_j|^{7/2}.$$

For the first, the two contributions of each edge cancel by $z\cdot Jz=0$. For the second, the bracket in the equation is $2/7$ times the gradient at that vertex. This also gives global existence by local Lipschitz continuity and boundedness.

For convergence stop the chain on leaving the ball of radius $R>1$ in the joint norm. Each step has conditional second moment $O(\varepsilon^2)$ since a kick of size $O(\sqrt\varepsilon)$ occurs with probability $O(\varepsilon)$. Over $O(\varepsilon^{-3/2})$ steps Doob's inequality bounds the expected squared maximum of the centred sums by $O(\sqrt\varepsilon)$. Accumulated drift errors are $O(\sqrt\varepsilon)$. Comparing the summed recursion with the integral equation, the mesh error tends to zero and discrete Gronwall gives uniform convergence in probability on each compact interval of $s$ up to exit. Conservation of the limiting norm makes exit probability tend to zero. The variable $s$ counts rescaled encounters. It gives no bound on elapsed physical time or on energy spent preparing the packet train.

## Why the threshold is sharp

For one edge write $x=|u_0|^2$, $y=1-x$, $z=2\sqrt{xy}$, $D=|u_0-u_1|^2$, $p=7/4$ and $F=1-x^p-y^p$. Conservation and the determinant identity give

$$D^p=1+\lambda F,\qquad
 x'=-2D^{3/4}\det(u_0,u_1),\qquad
 (x')^2=D^{3/2}\left[4xy-(D-1)^2\right].$$

Initially $u_1'=Je$, so $x$ starts decreasing. At equal shares $D\le2$, requiring $\lambda(1-2^{1-p})\le2^p-1$. Violation prevents even equal sharing.

There is no earlier obstruction above the critical stiffness. For $0<x<1$,

$$\frac{F}{z^p}\le1-2^{1-p},\qquad
 \frac{(1+z)^p-1}{z^p}\ge 2^p-1.$$

For the first inequality, on $x\ge1/2$ the derivative of the left ratio has the sign of $x-y-(x^p-y^p)$. This is nonpositive since $x^p-(1-x)^p$ is concave there and lies above its chord. Lean also checks this sign by using fourth roots. Apply symmetry on the other half. For the second, the derivative in $z$ has the sign of $1-(1+z)^{p-1}$ and $z\le1$.

Thus $\gamma>\gamma_*$ gives $1\le D<1+z$ in the interior. The speed never vanishes there. Near either end $D-1=O(xy)$, so $|x'|\sim2\sqrt{xy}$ and the travel time integral is finite. At equality in the stiffness test the inequalities are strict away from balance. At balance $u_1=-u_0$, an invariant set by oddness. Uniqueness prevents reaching it in finite time, so the decreasing share tends to half. These statements concern the averaged motion only.

## What travels farther than one link?

On any fixed connected graph let $d$ be the distance from the seed to vertex $v$. As $s$ decreases to zero through positive values,

$$u_v(s)=c_v s^{\alpha_d}J^d e+o(s^{\alpha_d}),\quad
 \alpha_d=\frac23\left[(5/2)^d-1\right],\quad
 c_0=1,\quad c_v=\frac{\sum_{w\sim v,\ d(w)=d-1}c_w^{5/2}}{\alpha_d}\quad(d>0).$$

Indeed the maximum norm at distance at least $d$ is bounded by a constant times the integral of the corresponding maximum at distance at least $d-1$ raised to $5/2$. Induction gives $\alpha_d=1+(5/2)\alpha_{d-1}$. At leading order only predecessors contribute, each with the same quarter turn. Integrating gives the positive coefficient above. Two shortest paths on a diamond double the leading amplitude at the far vertex compared with a chain. The exponent grows rapidly. Nonzero amplitude at any fixed distance offers no uniform detection guarantee.

A useful control changes the internal coupling at the second of two pairs to a fixed value strictly between $1/12$ and $3/20$, using its own lower-channel packet normalised at A. Its bound frequency is then strictly between zero and the first frequency, by the [chain spectrum](CLOCK_RAY.md). In the long-gap average the joint angles are invariant under a shift by one source period. When the receiver is silent the leading scalar contact depends only on the source angle and packet variables. The receiver projection rotates by a nontrivial angle under that shift, forcing its mean to zero. This applies whichever end is pulsed. The same bounded-kick argument with separate rotating bases gives a locally Lipschitz averaged drift and an invariant silent receiver. Smaller effects over longer trains and detuning that shrinks with seed size are open.

**The model transports a phase reference between compatible sites.** It assumes the shared available frequency. It does not explain selection of that frequency from a broad population, growth of total stored energy, or the origin of chronological order. The mechanism is one possible physical starting point for a communication channel.

## Reproduction and scope

Use a Mathlib project with Lean 4.36.0. Run from a directory containing these files with the project's environment active.

```sh
lake env lean -j1 -DwarningAsError=true RaySpread.lean
python3 -B clock_ray_spread.py
```

[RaySpread.lean](RaySpread.lean) checks 23 algebraic and order steps including edge cancellation, the determinant reduction, the fractional sign, $0.0857<\gamma_*<0.0858$ and the distance exponent recursion. Scattering, averaging, differential equations, asymptotics and the detuning argument are written mathematics.

[clock_ray_spread.py](clock_ray_spread.py) imports [clock_ray_gain.py](clock_ray_gain.py). Its variable g in the transfer tests denotes $\gamma$. The finer grid of 1,024 numerical contact solves at $\varepsilon=10^{-6}$ and $\gamma=1$ gives initial scaled derivatives $-1.49872i$ and $+0.99914i$ versus $-1.5i$ and $+i$. The script also compares integration of the averaged equations against one-dimensional travel time quadrature and checks both second-hop coefficients. At $\gamma=1$ the predicted first transfer is at $s\simeq1.51319$. Three seeded simulations at $\varepsilon=0.001$ give receiver fractions 0.999932, 0.999542 and 0.999787 there. They skip zero steps in the leading random impulse law. They do not simulate 78 million full wave encounters or establish a finite-seed confidence bound.
