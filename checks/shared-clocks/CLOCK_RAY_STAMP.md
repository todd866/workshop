# Can oscillators copy which wheels share a clock?

[Two running clocks](CLOCK_RAY_TREE.md) · [Contact transfer](CLOCK_RAY_PASS.md) · [Competition](CLOCK_RAY_LOOP.md) · [Lean](RayStamp.lean) · [Reproduce](check_ray_stamp.py) · [Index](README.md)

**Two elastic impacts send a donor's assignment of wheels to two banks of blank indicators.** With 40 labelled wheels there are 68,923,264,410 ways to split them into two equal groups, counting a swap of the entire groups as the same partition. One apparatus works across all of them. The receiving wheels can have fresh speeds and retain 39 independent frequencies.

Previously, the recipient already had the right assignment and acquired a phase setting. Here the assignment travels as well. The template is embodied in the donor's differential, the mechanism that sums signed angles. The copies require access to its input ports. Passive observation of the two summed angles would give no way to tell which assignment made them if the underlying wheels were exchangeable.

## What the donor supplies

Let $n$ be even, $g_i=\pm1$ with equal counts, and let the unit-inertia wheels have angles $\theta$ and rates $v$. The stationary difference $D=g\cdot\theta=x$ has speed $g\cdot v=0$. The two group sums can both turn. The donor provides the only signed wiring. Each fresh family has labelled leaves and identical two-way selectors, initially unset. Two auxiliary banks of unit-inertia indicator wheels start at rest at angle zero. Call the angles $\alpha,\beta$ and the corresponding signed sums $A,B$.

The notation $A,B$ could hide a circular assumption. To implement $D+A$, feed $\theta_i+\alpha_i$ to leaf $i$ of the **existing donor**. To implement $D-B$, feed $\theta_i-\beta_i$ instead. These local operations are identical at every leaf. They require matched ports, ideal massless gears and a change of contact after the first impact. Building two separate signed trees in advance would defeat the point.

## Two impacts and a negative control

A drive wheel $S$ has inertia $1/n$ and incoming speed $u\ne0$. For any unit bank a change $d$ in signed speed adds $g_i d/n$ to wheel $i$. This costs $d^2/(2n)$ from rest and leaves the transverse motion unchanged. Hence each of $S,D,A,B$ has the same effective inertia.

In the three active coordinates each collision reflects velocity $y$ across the plane with normal $h$ by $y\mapsto y-2h(h\cdot y)/3$. Use a one-pass first contact at $S-D-A=0$ modulo one turn. Enable the second contact at the next tooth of a rack on $S+D-B$. The rack is stationary and supplies an impulse with zero work in this idealization. Its supports can take momentum. Contacts are isolated and angles are continuous.

| Stage | Drive | Donor difference | First bank | Second bank |
|---|---:|---:|---:|---:|
| Incoming | $u$ | 0 | 0 | 0 |
| After $(1,-1,-1)$ on $S,D,A$ | $u/3$ | $2u/3$ | $2u/3$ | 0 |
| After $(1,1,-1)$ on $S,D,B$ | $-u/3$ | 0 | $2u/3$ | $2u/3$ |

Each bank carries $4/9$ of the incoming drive energy, leaving $1/9$ on the drive. The donor recovers **every original velocity**. Its angles have advanced. Using $(1,-1,1)$ for the second normal leaves the difference drifting at $4u/9$. The signs of the physical couplings matter.

Each correct impact is an involution. Reversing the free flights and impacts requires the reverse itinerary and the outgoing states. The ordered switches, rack, port correspondence and blank indicators are resources. We do not derive a reversible autonomous switching apparatus.

## Local decoding and its sharp noise cost

Each indicator now moves at $g_i p$ with $p=2u/(3n)$. Route a leaf according to which way its indicator moves relative to the incoming drive sense. Only one common polarity bit is needed, independent of the template. Without that cue, both banks still give the same unordered partition. That ambiguity matters for an oriented phase value. We assume the selectors can retain their settings for the subsequent contacts. A reversible abstract write can toggle a blank bit conditionally on the indicator sign while retaining the indicator.

For an additive error bounded by $\epsilon$ at each readout, recovery for **all** sign assignments and allowed errors is guaranteed exactly when

$$\epsilon<|p|\quad\Longleftrightarrow\quad E_{\rm drive}=\frac{u^2}{2n}>\frac98 n\epsilon^2.$$

At equality or worse, errors can cancel every signal, yielding identical zero observations for every template. This is a worst-case bound for these indicators, with errors in sensing only. Mechanical perturbations of the collision velocities would require a different analysis. For 40 wheels and $E_{\rm drive}=1/4000$, the threshold is $1/\sqrt{180000}\simeq0.002357$ in model angular-speed units. At fixed drive energy the margin falls as $n^{-1/2}$.

## What happens to the phase?

At first contact $S=D=x$ modulo a turn. Between contacts $S+D-B$ moves at $u$. For a signed gap $G$ to the next rack tooth the flight lasts $G/u$ and the donor setting changes to $x+2G/3$. The event order is triggered by positions, with elapsed time and the rule enabling the second contact supplied. In particular no external timer needs to know $x$.

Take an independent uniform rack offset, $M$ teeth and a fair incoming drive direction. Then $2G/3$ is uniform on $[-a,a]$ for $a=4\pi/(3M)$. Both children see the **same** shift. With one tooth its first cosine multiplier $\sin(a)/a$ is negative even though both assignments are correct.

Now use the two installed assignments for the [earlier three-contact transfer](CLOCK_RAY_ORDER.md) with 512 stops. The donor retires after that transfer. One child receives the shifted setting and the other takes an additional independent uniform error on $[-b,b]$, $b=2\pi/512$. Each receives fresh raw rates with its normal component removed. For continuous independent raw rates, any additional integer relation lies on a proper hyperplane. The countable union has measure zero. Both children thus generically retain $n-1$ rationally independent frequencies. They inherit a constraint and a noisy setting, with no need to reproduce the donor's trajectory. The free motion on a phase plane has no transverse attraction.

## Can this afford to spread?

Keep the [random-route contest](CLOCK_RAY_LOOP.md) with 40 wheels, 4,194,304 turns per local trial, half assortment by family type and joint-route probability $\lambda\in[1/4,0.27]$. The three types use independent pickups, identical wheels, or two sums of diverse wheels. Charge the diverse type an additional $1/4000$ per trial for the whole drive pulse even if some energy can be recovered. This leaves the original $1/200$ debit in place. Provisioning and operating the extra hardware beyond that pulse are unpriced.

With $M=2048$, the first-moment copying factor is

$$\rho=\frac{\sin a}{a}\frac{1+\sin b/b}{2}
\ge(1-a^2/6)(1-b^2/12)>1-1/65536.$$

The bound follows by averaging $\cos t\ge1-t^2/2$. The two independent centred averages preserve the even, radially decreasing density class of [the population argument](CLOCK_RAY_BUFFER.md). The two children need not be independent for their pooled marginal. Independent encounters in an infinite population, the allocation of offspring by expected net return and fresh independent inputs remain assumptions. All balanced assignments have the same return by relabelling. This selects a capacity to coordinate, leaving competing balanced assignments neutral under these encounters.

The constant debit preserves the covariance slope and the bound of $1/3$ on mean return. Positivity follows already from the local contribution for the diverse type, since $\mu\ge(7/8)(39/128)$ and its local loss is at most $1/2048$. Thus the accidental seed from a positive share of identical families and the growth inequality for the first cosine moment $m$ survive. Starting with uniform diverse settings and both types present, the previous recurrence eventually keeps $m\ge0.9$. From then on the two lower bounds on its advantage are

$$\lambda(9/64)(9/50)-1/200-1/2048-1/4000,$$
$$(1-\lambda)(7/8)(17/256)-\lambda(17/128)-1/200-1/2048-1/4000.$$

Each exceeds $1/2000$. Each rival-to-diverse ratio then contracts by a factor at most $1-3/2000$ per generation. The result concerns this specified contest. It gives no guarantee against all repeating rivals or under additional apparatus costs.

## Checks and remaining gap

[RayStamp.lean](RayStamp.lean) checks the reflections, normal coordinate updates, simultaneous decoding with bounded errors, energy and scalar inequalities. In particular `transmit` composes the two impacts for arbitrary finite signed templates and zero initial donor difference speed. The contact geometry, probability laws, frequency argument and application of the earlier population recurrence are written arguments. [The exact checks](check_ray_stamp.py) use the full inverse mass matrix on individual wheels and test both directions, including wrong couplings. Angular quadratures are numerical.

~~~sh
lake env lean -j1 -DwarningAsError=true RayStamp.lean
python3 -B check_ray_stamp.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or newer. The remaining question is whether motion alone can build or reconfigure the coupling in an initially unstructured population without a pre-existing signed tree, indexed ports and supplied switches.
