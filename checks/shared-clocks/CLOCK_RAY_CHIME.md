# Can a collective return decide when it is safe to pass on a pattern?

[Selected rates](CLOCK_RAY_TARIFF.md) · [Phase memory](CLOCK_RAY_GERM.md) · [Pulse](CLOCK_RAY_COPY.md) · [Lean](RayChime.lean) · [Reproduction](check_ray_chime.py) · [Index](README.md)

The [previous contest](CLOCK_RAY_TARIFF.md) selected two designs with the same ideal return time. Nothing used the return. Here a recipient engages its spring when the relative phases first come back close to their starting configuration after separating. **One such event gives the recipient enough time to restore all 48 inherited bits before sending them on.** Only the phase readings and a latch control engagement.

A rival which engages immediately can afford two pulses and still change a bit. In the four-input design this can cost it the next pulse. This is a conditional timing advantage over that rival. A sufficiently slow spring or an external delay could also protect the message.

## A local rule with no time input

Use the **exact cost minima** of RayTariff. Both have 16 nominal shaft speeds $-10+4i/3$ for $0\le i\le15$ after sorting. For the proof, give each block its nominal rank $i$. The rule never sorts anything. Use the original 16 collective bits and 32 settings bits. Decode them on arrival and load the shafts immediately. Below we check that their post-contact angles are already on the correct side of every decoding boundary.

1. At contact, remember the phase sum $\Phi_i$ of the four oscillators in each block, modulo a turn. Disarm the latch. The starting angles can differ arbitrarily subject to the inherited labels.
2. Compare each pair's current phase difference to its stored difference. Use circular distance in turns, in $[0,1/2]$. Arm when at least one reading reaches $1/3$.
3. Once armed, engage the spring at the first instant when **every** reading is at most $61/250$. Couple a uniform random pair from the 120 options. Capture and send at the spring's first crossing of its energy price. The recipient starts the same rule from its own contact.

Assume continuous readings with additive errors bounded by $1/200$ turn in the final distances, including reference error. The thresholds are one sufficient choice. The two comparisons remain valid with a return threshold between $5/21+1/200$ and $1/4-1/200$ (strictly inside for slack), with suitably adjusted timing bounds. The stamp of the initial phases and the latch are supplied memory. A motionless set of relative phases never arms. Starting with the latch armed would allow an immediate false return.

## The trigger window

Use time only in the analysis. Write $s=t/T_c$ from local contact, where $T_c=16\pi/21$. This scale uses the midpoint gain $63/64$ of the allowed interval $[31/32,1]$. At unit gain the old ideal period remains $3\pi/4$. Neither number is loaded into the device.

The shaft speeds lie within $5/32$ of $63/64$ times their nominal values. The other motions, including restoring the inherited angles, are orthogonal to each block sum or contribute a common rotation. Since each sum advances at twice its shaft speed in radians, its unwrapped increment $x_i$ in turns satisfies, for some common $c(s)$,

$$|x_i-c(s)-is|\le(5/42)s,\qquad
|(x_j-x_i)-(j-i)s|\le(5/21)s.$$

This also holds under speed variation within the same pointwise bounds during free motion. The mechanical account uses static losses. Varying speeds would require a separate energy account. At engagement the rate gap is at least $63(4/3)/64-10/32=1$. The [spring](CLOCK_RAY_SPECTRUM.md) can therefore reach the pulse price on any pair if the speeds at engagement become its initial data and no further drive acts on that pair.

The first engagement satisfies

$$\frac{309771}{320000}\le s\le\frac{309981}{310000},\qquad
2.31708<t<2.39345.$$

Here is why an earlier partial alignment cannot fool the latch.

* By $s=1/2$ adjacent nominal ranks differ by half a turn within $5/42$ turn. Even the smallest possible reading exceeds $1/3$. Conversely, through $s=1/50$ all unwrapped differences have size at most $(15+5/21)/50$, too small to arm.
* At a return, every difference is within $249/1000$ of an integer. For $s\le1$, each adjacent pair's integer is within $249/1000+5/21<1/2$ of $s$. Hence they are all the same integer $n$.
* Integers for successive pairs add exactly. For any three ranks the discrepancy is an integer of magnitude at most $3(249/1000)<1$. The integer for the extreme pair is therefore $15n$. Since $s>1/50$, the extreme advance is at least $(15-5/21)s>249/1000$, forcing $n\ge1$. This gives $(15+5/21)s\ge15-249/1000$.
* By the upper endpoint shown above, each pair differs from its integer rank gap by at most $15(1-s)+(5/21)s=239/1000$. Even with error, all readings pass. Continuity and the separated thresholds give a first such instant.

Both bounds are attained in the independent arm model. Take $x_i=(i-15/2\pm(2i-15)/126)s$ and use readout bias $\mp1/200$ (clip to the allowed distance range if necessary). These slope changes are within $5/42$, independently attainable by interpolation in each shaft's speed interval. Every adjacent rate difference is the same. The extreme pair is last to enter the return window on the branch with $n=1$. For the slow case, earlier entry after arming would also require $n=1$ and the extreme pair to pass with positive bias, which its slower slope forbids. The [exact checks](check_ray_chime.py) evaluate the entry inequalities for both examples.

## Why one event suffices for recovery

Use radians here. As in [RayGerm](CLOCK_RAY_GERM.md), each binary angle has offset $e$ from its intended multiple of $\pi$ and obeys $\dot e=\Delta-\kappa\sin(2e)$ with $\kappa\ge1$ and $|\Delta|\le0.1\kappa$. Each four-way setting obeys the analogous equation with $\sin(4e)$ around its intended multiple of $\pi/2$. The common shaft displacements and the subsequent differential spring leave both types of angle unchanged apart from this restoration.

At emission require absolute errors at most $0.25$ and $0.05$ respectively. The amplitude-32 contact changes each physical angle by at most $\arcsin(1/32)<1/32+1/1000$. The binary and setting rows have 34 and four unit entries. Arrival errors are thus at most $1.35$ and $0.20$, inside their decoding radii $\pi/2$ and $\pi/4$.

For $r=|e|$ the inward speed is bounded below by the sine term minus $0.1$ wherever this is positive. The bounds use reflection about $\pi/2$ and $\sin a\ge a-a^3/6$ on the smaller argument.

| Angle | Range of $r$ | Inward speed at least |
|---|---|---:|
| Binary | 1.15 to 1.35 | 0.32 |
| Binary | 0.45 to 1.15 | 0.64 |
| Binary | 0.25 to 0.45 | 0.37 |
| Setting | 0.05 to 0.20 | 0.09 |

The sum of the three binary crossing times is at most $0.20/0.32+0.70/0.64+0.20/0.37<2.3$. Settings need at most $0.15/0.09<2.3$. Both inner intervals are invariant by the boundary signs. Engagement happens later than $2.3$. The additional spring time is harmless. Starting with a qualified sender, induction now works for any finite chain of compatible sites with fresh supplies. The event replaces a prescribed recovery wait. The protocol emits at most once per site.

## A fast relay can lose the ability to transmit

Start the adjustable four-input winner at the exact centres with zero detuning and unit restoring strengths. It sends to a site that engages immediately. Set the differential spring frequency to 10. Any qualified pair pays within $\pi/20<1/5$. Consider the first two contacts, from the prepared source to that site and from it to the next.

Let $a$ be the first row of the binary-angle matrix $A$ in [RayCopy](CLOCK_RAY_COPY.md). At each contact place the receiving port at angle $\alpha a_\ell$ relative to its sender, where $\alpha=0.03+\arcsin(32\sin(0.03))$. Adding the unit receiving amplitude to the sender's amplitude 32 changes each angle by $0.03a_\ell$. The identities $AA^T=34I$ and $CA^T=0$ mean only the first binary offset changes, by $1.02$ radians per contact.

The first contact is safe. The intervening restoration removes at most $1/5$ radian, so the second offset exceeds $\pi/2$ and stays below $\pi$. One bit changes. This control is robust. Allow every relative input angle to vary by $0.1$ radian around its specified value. The derivative of $\arg(32+e^{iu})$ has magnitude at most $1/31$, so the binary displacement errors are at most $34/310$ each. Even $2(1.02-34/310)-1/5>\pi/2$. All other binary offsets stay within $68/310$ and setting offsets within $8/310$, since their unforced restoration points inward there.

Every four-input winner has eight ones in its 16 bits, since its local words cover all 16 possibilities exactly once. A single flip breaks balance and forces at least two positions to present the same word, even for nonconsecutive taps. The nominal speeds of that pair coincide. Its actual gap is at most $10/32<1$, so the third pulse can fail. In the numerical example four pairs fail. A slow enough spring can avoid this problem without sensing phases.

With independent uniform receiving angles conditional on each sender, either specified contact box has probability $p=(0.1/\pi)^{64}$ even if the sender has moved. A uniform fresh pair is bad with probability at least $1/120$ following those contacts. The immediate relay's probability of reaching three successful transmissions is at most $1-p^2/120$. The bound is extremely close to one. It demonstrates a strict difference under these assumptions and gives no useful estimate of a typical advantage. The comparison holds for the same number of attempts. It excludes any price for storing and monitoring phases or for delaying reproduction.

## Scope and reproduction

From this directory use Python 3.10+ and the Workshop Lean 4.36.0 environment.

~~~sh
python3 -B check_ray_chime.py
file="$PWD/RayChime.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

[Lean](RayChime.lean) checks 28 results including uniqueness and addition of the windings, timing bounds conditional on the phase envelope and threshold readings, sine margins, energy inequalities and the finite imbalance implication. Connecting the continuous detector to these hypotheses, integrating the recovery inequalities, constructing the contact box and applying its probability are written arguments. The [Python check](check_ray_chime.py) imports [RayCopy](check_ray_copy.py), [RayGerm](check_ray_germ.py) and [RayTariff](check_ray_tariff.py). It checks 65,536 endpoint vectors, 7,864,320 pair bounds, two sharp examples and all 4,096 one-bit changes of consecutive four-input winners. The numerical relay uses constant independent arm losses during each trial, exact scalar flow formulas up to floating-point rounding and bisection in the proven return window. It runs 128 handoffs per architecture. The fast control subtracts common block motion, which cancels in the binary and setting coordinates.

The comparison cannot distinguish a record of increments from its sign reversal. It does not select an arrow of time. Contact supplies a reference event and a directed reset, and the latch stores whether separation occurred. Physical time, restoring dynamics, drive, phase references, negligible detector back reaction, compatible interfaces and the capture rule are assumptions. We obtain a local event that controls a relay, without proving the evolution of the latch or a shared epoch across independent rings.
