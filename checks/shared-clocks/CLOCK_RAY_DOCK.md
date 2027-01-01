# Can one elastic impact create a competitive three-way rhythm?

[Stationary selection limit](CLOCK_RAY_ORBIT.md) · [Energy contest](CLOCK_RAY_FILTER.md) · [Lean](RayDock.lean) · [Reproduce](check_ray_dock.py) · [Index](README.md)

In [RayOrbit](CLOCK_RAY_ORBIT.md), changing which triples reproduced could never make a smooth distribution of rotor speeds competitive with an exact three-way resonance. Here a collision changes the speeds themselves. It transfers one component of motion to a spare mass and leaves the other two free.

**Within the model, a whole range of unrelated incoming speeds becomes competitive in one impact per triple.** Give the rival the best return available from independent phases and charge our side for all the energy carried away by both spare masses. The remaining expected advantage per encounter, in units of the input energy, is

| Difference between the two phase settings | Guaranteed net advantage |
|---|---:|
| Zero | Greater than $1/4500$ |
| At most half a radian | Greater than $1/32000$ |

The linked groups need no common return time. A separate selection argument shows that a weak bias towards one phase setting can grow even when all speeds are drawn afresh at each generation.

## Mechanics

Begin with three unit-inertia rotors. Let $g=(1,-2,1)$ and $Q=g\cdot\theta$ be the difference between two successive angular gaps. An ideal differential exposes $Q$. During preparation the three rotors turn freely until that output reaches a stop at angle $\delta$. This is a position trigger. It requires no scheduled impact time.

Use a one-pass contact on a lift of the angle. Write $u=g\cdot v$ and take the next lift of the stop ahead of the incoming shaft in its direction of motion. For $u>0$ let the gap be $G\in[0,2\pi)$. The effective inertia at the differential is $1/\|g\|^2=1/6$. The stop is a freely moving slider of that same inertia, initially at rest. The slider travels away on its line after the collision. We assume an ideal elastic impulse and no later contact. For the opposite sense of rotation reflect the construction.

For incoming slider speed $r$, the impulse law is

$$k=(u-r)/6,\qquad v'=v-kg,\qquad r'=u.$$

Indeed $g\cdot v'=r$. The normal speeds exchange and the two tangent velocities are unchanged. The map is an involution preserving $\|v\|^2/2+r^2/12$. It preserves the sum of primary speeds and the difference between the two endpoint speeds.

With $r=0$, after the impact

$$\theta_1-2\theta_2+\theta_3=\delta\pmod{2\pi},\qquad
v'_1-2v'_2+v'_3=0.$$

In the lifted coordinate with initial value $Q_0$, the impact occurs at $G/u$. At a later time $t$ the slider is at $Q_0+G+u(t-G/u)=Q_0+ut$. The old motion has a physical destination. Reversing all velocities before the slider is discarded retraces the contact. A fresh resting slider is a preparation resource.

A small inertia error has a specific consequence. At inertia ratio $r_m>0$ relative to the matched value, an elastic collision with the stationary slider leaves normal speed $(1-r_m)u/(1+r_m)$. Only a match stops a moving mode exactly. There is no permanent correction of later disturbances in this example.

## A full range of incoming rates

Take raw speeds in the box

$$1\le a\le2,\qquad 2\le b\le3,\qquad 6\le c\le7.$$

Scale by $1/(20N)$, where $N=\sqrt{a^2+b^2+c^2}$. All triples start with kinetic energy $1/800$. This is an ordered, deliberately spread range. No arithmetic progression is present, since $1\le a-2b+c\le5$. The box gives a sufficient domain, with no claim for arbitrary speed distributions. Draw initial angles independently and uniformly, independent of speeds and setting.

Put $k_0=(a-2b+c)/6$. The outgoing raw rates $A=a-k_0$, $B=b+2k_0$, $C=c-k_0$ satisfy

$$A\ge1/3,\qquad B\ge2A,\qquad C=2B-A.$$

The actual incoming differential speed exceeds $1/160$, so contact takes less than $320\pi$ model time units. The kinetic energy leaving the primary triple is

$$E_{\rm out}=\frac{(a-2b+c)^2}{4800N^2}\le\frac1{10944}.$$

For the sharp inequality use $57(a-2b+c)\le5(2a+2b+7c)$ throughout the box and Cauchy–Schwarz. Equality holds at $(2,2,7)$. For any positive incoming normal speed the cost and delay also obey $E_{\rm out}(G/u)^2=G^2/12$. Making preparation cheaper by slowing everything down carries a time cost.

Conditional on the initial $Q$ and the speeds, the remaining angles are uniform on the corresponding plane. Impact time depends only on $Q$, speeds and setting. Translation up to collision therefore sends the conditional law to the uniform plane with value $\delta$. Subsequent motion stays uniform on it. Starting the contest once both triples have hit their stops works even if one waits for the other.

For a joint density over the raw box, the two remaining frequencies per triple are generically rationally independent. A further integer relation would restrict the unscaled raw velocities to a proper plane. For $n$ independent triples there are generically $2n$ independent frequencies. Indeed any nontrivial cross-triple relation, conditional on the others, sets a nonzero linear form in one raw vector divided by its norm equal to a constant. This has measure zero, by squaring and using a nonzero polynomial. Take a countable union over integer relations. A common phase setting thus coexists with extensive internal motion and usually no exact return of the full population.

## The energy contest

Use the same two-sided [one-turn game](CLOCK_RAY_FILTER.md). Two independent triples face in opposite senses. Their relative speed is the sum of their positive speed vectors. Divide by its smallest entry to obtain $(1,1+q,1+2q)$ for a real $q\ge1$. Give them one unit of energy uniformly over one turn of the slowest relative shaft. With probability $1/5$ it passes through the three gates in series. Otherwise a random pair can catch it in parallel. A gate passes $h(x)=((1+\cos x)/2)^2$. Series transmission is $h_1h_2h_3$ and parallel transmission is $h_i+h_j-h_i h_j$. Independent uniform storage capacity on $[0,1]$ gives mean stored energy $U(x)=x-x^2/2$ for a delivered fraction $x$.

The benchmark $F=183099/524288$ is the maximum for independent uniform starts. It also bounds the stationary competitors of RayOrbit with no three-way resonant harmonic. We allow the benchmark its best speed ratios, without charging it for preparation. Its value follows from the independent means $216/4096$ and $2496/4096$ in series and parallel, using concavity.

Let $d$ be the signed difference between the settings, reduced to $[-\pi,\pi]$. Put $D=4096$. Parameterise the initial relative angles by $(x,x+y,x+2y+d)$ with $x,y$ independent uniform. Then the means for series and any parallel pair are $(216+32\cos d)/D$ and $2496/D$. At $d=0$ the corresponding upper bound on storage is $W=919359/2621440$. Misalignment reduces this bound by at most $d^2/1280$ since $1-\cos d\le d^2/2$ and $U$ has slope at most one on the unit interval.

### Bounding fluctuation losses without an integer speed assumption

For a route with Fourier coefficients $b_{ijk}$ in the original angles, combine indices

$$l=i+j+k,\qquad m=j+2k,\qquad H_{lm}(d)=\sum_{i+j+k=l,\ j+2k=m} b_{ijk}e^{ikd}.$$

The one-turn average multiplies each coefficient by $J(l+mq)$ with $J(s)=(2\pi)^{-1}\int_0^{2\pi}e^{ist}\,dt$. The variance of the delivery is the sum of $|H_{lm}(d)J(l+mq)|^2$ excluding the constant pair. This follows by orthogonality in the two independent angles.

All series coefficients are nonnegative, hence $|H_{lm}(d)|\le H_{lm}(0)$. The parallel coefficients never collide on restriction, since a difference parallel to $(1,-2,1)$ cannot have one zero coordinate unless it vanishes. Their magnitudes are unchanged. The terms with $m=0,l\ne0$ vanish. For $m\ne0$ negate both indices if necessary so $m>0$. Since $q\ge1$,

$$|J(l+mq)|^2\le\frac1{\max(1,3(l+m))^2}.$$

Use $|J|\le1$ when $l+m\le0$ and $|J(s)|\le1/(\pi|s|)$ otherwise. The [exact finite sum](check_ray_dock.py) gives the following variance ceilings in series and then for pairs $(1,2),(1,3),(2,3)$,

$$\frac{744060214027}{429719531028480},\quad
\frac{83839}{29491200},\quad\frac{196326293}{208089907200},\quad
\frac{377003}{130056192}.$$

The expected penalty from the quadratic part of storage is at most the first times $1/10$ plus the others times $2/15$. Call this $L=29406492809689/27624826994688000$. Even debiting both sliders, the advantage over $F$ is at least

$$W-F-L-1/5472-d^2/1280.$$

At zero mismatch this is about $0.00022676$. At half a radian it is about $0.00003144$. Both are small. This is a comparison per encounter, before hardware, metering, reset, friction, time costs and any back reaction from the gates. The slider energy remains recoverable in principle. Charging it all is conservative for that one item.

## Which differential wins?

Consider a colony using any one primitive nonzero integer gear vector with zero sum, chosen independently of angles, a matched slider and a common setting. Compare colonies in their own internal encounters, on the same incoming box. Require positive outgoing speeds and contact almost surely. The projected starts are uniform on the gear plane. By the [harmonic classification](CLOCK_RAY_FILTER.md), a three-way coefficient can survive only for a permutation or sign change of $(1,-2,1)$. Every other such plane has expected yield at most $F$, even before debits. In particular an equal-pair plane gives a lower ceiling at the specified route mixture.

Thus any winner among these organisations must use that family of differentials. We exhibited a member that strictly beats the others outside the family. This argument assumes a supply of alternative gears and competition by internal return. It does not establish how rotors manufacture the gears or the invasion dynamics of colonies that freely mix different gears.

## Can the setting spread without inheriting precise speeds?

Let the setting vary in a population using the displayed differential. Draw the speeds independently of the setting each generation from any fixed law on the box. Assume uniform random partners, equal sharing, and faithful inheritance of the setting with reproduction proportional to expected net energy. The cost in the encounter is the sum of the two debits. These assumptions concern propagation of a setting, not physical replication of a complete device.

Even as $q$ varies, the pair return multiplied by $5D^2$ has the form

$$K(d)=K_0+B_1\cos d-B_2\cos(2d),\qquad B_1\ge43264,\quad 0\le B_2\le784.$$

To see this, the parallel part is independent of $d$. In the series second moment, within each $(l,m)$ group take the squared modulus of the sum of harmonics, including the constant group. A cross term can only differ in original index by $tg$. Here $|t|\le2$ and the common temporal weight $|J|^2$ lies in $[0,1]$. Before attenuation, the overlaps of the integer series coefficients $Db_{ijk}$ with their translates by $g,2g$ are $56\cdot28\cdot56=87808$ and $28\cdot1\cdot28=784$. These are products of autocorrelations of $(1,4,6,4,1)$. The factor two for the two signs cancels the half in $U$. The linear part contributes $32D$ to the first coefficient. Thus $B_1\ge32D-87808$. The debit changes only the constant term, and averaging over speeds preserves all bounds.

Start with density $1+\epsilon\cos x$ relative to uniform measure, for any $0<\epsilon\le1$ and any origin for $x$. As in [RayOrbit](CLOCK_RAY_ORBIT.md), write $m_j=\mathbb E\cos(jx)$. The multiplier before normalisation is

$$f(z)=K_0+B_1m_1 z-B_2m_2(2z^2-1),\qquad z=\cos x.$$

It is positive even for opposite settings by the energy bound above with $|d|\le\pi$. For an even density increasing in $z$, $|m_2|\le m_1$ by decomposing into central arcs. Consequently for $z>w$,

$$f(z)-f(w)\ge40128\,m_1(z-w).$$

Normalisation preserves this class of densities. The covariance of $z$ with its increasing multiplier is nonnegative, hence $m_1\ge\epsilon/2$ throughout. Since $f\le5D^2/2$, for $-1<c<b<1$ the mass ratio of $z\le c$ to $z\ge b$ is multiplied each generation by at most $1-40128(\epsilon/2)(b-c)/(5D^2/2)<1$. Thus the distribution concentrates at the initial bias direction. Continuity of the bounded return gives eventual mean net yield above $F$. Every pair of angles remains independent and uniform.

Exact uniformity stays uniform. Unrelated speeds can be recruited because the collision changes the rates at every birth. This is a shared static phase relation. A common ticking period would require more than the advantage proved here.

## Checks

[RayDock.lean](RayDock.lean) checks 24 steps including exchange, energy, delay, the raw box, debit, scalar harmonic bounds, combination of supplied rational ceilings, net advantage and the selection slope. [check_ray_dock.py](check_ray_dock.py) uses [the original spectra](check_ray_filter.py), computes the finite sums exactly, and reverses 2,187 rational impact examples. It also runs 1,083 floating point response comparisons and separate harmonic controls. The uniform conditional law, ensemble classification, Fourier reduction and convergence are written mathematics.

~~~sh
lake env lean -j1 -DwarningAsError=true RayDock.lean
python3 -B check_ray_dock.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or newer with assertions enabled.
