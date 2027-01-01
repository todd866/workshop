# Can a shared vibration write the next pair's settings?

[Two active clocks](CLOCK_RAY_MERGE.md) · [Earlier copying law](CLOCK_RAY_PAIR.md) · [Lean](RayWrite.lean) · [Rational checks](clock_ray_write.py) · [Index](README.md)

Two independent oscillators can start with **no directional preference**. After they join, the vibration that stays near their ends sets the directions of two new catches. Each end writes just its own direction of motion. Even parents that joined moving the same way can produce a child whose ends will join moving opposite ways.

In the example below, that first change takes a lineage from **one child to 123 per pair**. The two choices at the original connection cost the same. What changes is how much energy the spring network keeps near the local collectors. No rule compares the two signs, checks a target frequency or awards points for agreement.

The surprising limit is economic. At this low price, a competitor that skips joining and starts spending early still grows faster. At a higher price, the paired strategy wins once a productive pair exists.

## A finite payment rule

Keep the [mechanical model](CLOCK_RAY_MERGE.md), including its normalization. Each fresh site supplies two independent semi-infinite chains, each with one unit of initial mechanical energy in its own localized mode and arbitrary phase. The activation price $d$ pays for access to that supply. The oscillator outputs do not supply the initial two units. The tree comparison assumes distinct fresh sites are available, without depletion or collisions.

* Each mouth saves its own fee of 0.02. A founder has a catch open to either direction. A written catch opens only while moving in its assigned direction. Join once, at the first equal displacement with both funded, open and within 0.012 of zero. The switch releases grounding energy to waste and adds an unstrained bridge, exactly as before.
* Spend the two fees. Leave the earlier surplus unused. After joining, each end separately collects $\epsilon\dot q_i^2$ at the mouth. At the first equal displacement after **both** have earned $d/2$, spend $d/2$ from each and activate one fresh pair. Carry the remainder. Repeat at successive thresholds $jd/2$ for $j=1,2,\ldots$.
* At each such release, the new A catch takes the local sign of the parent's A velocity. B does likewise. The new mechanical phases can be chosen afresh, even adversarially. Only the two catch directions pass on. The bridge returning to zero extension is the common event. There is no scheduled sampling or probability of copying an intact pair.
* The independent competitor keeps the two chains separate. Give it immediate pooling of its receipts, no fees and a new site at each whole $d$. This is a generous comparison. All sites have equal activation prices and initial energy.

We supply contact, the two funding interlocks and direction-sensitive writing. Their costs must fit the stated fees and site price. A release draws on stored receipts only and leaves the mechanical trajectory alone. A clock here means a recurring event available to both ends. There is physical time in the equations and no requirement that different pairs agree on an epoch.

## Result

For the stated bound-mode preparations and **every** $0<\epsilon\le10^{-18}$ the following counts hold. The deliberately conservative dimensionless drag bound makes the estimates below simple. It is neither a predicted minimum drag nor an empirical fit. H means opposite signs at the initial connection, L means equal signs. A written H child is guaranteed to make an H connection, whatever its new phases.

| Price | Children of H | Children of L | Independent children | Faster asymptotic growth from H |
|---:|---:|---:|---:|---|
| 0.200 | 3 | 0 | 2 | Paired |
| 0.030 | 24 | 0 | 15 | Independent |
| 0.006 | 123 | 1 | 79 | Independent |

**Every child of either connected class is H.** At 0.006 even a single unpolarized founder yields an H lineage, for every phase pair. At 0.200 an L founder dies without writing, while an H founder's descendants outgrow the independent lineage. Thus guaranteed establishment and faster expansion are separate properties.

A control changes just one wire. Invert B's written direction on every release. Every child is then L. At 0.006 there is only one descendant per subsequent pair, with a positive time between births. At the other two prices the children cannot reproduce. Conversely a manufacturer that presets opposite directions also obtains H. The dynamics here explain how that relationship can be transmitted without presetting it. They do not show why a sign writer first appeared.

## Why arbitrary starting phases work

Use $b_A=21/121$, $b_B=11/36$, $I=b_A+b_B$, $U=929/1050$ and the squared frequencies
$\omega_A^2=551/110$, $\omega_B^2=151/30$. Each initially isolated mouth receives fraction $b_i$ of its mode's energy loss. For a scalar damped mode of frequency $\omega$ and displacement $x$, write $E=(\dot x^2+\omega^2x^2)/2$. The corrected energy $E+\epsilon x\dot x/2$ decays exactly as $e^{-\epsilon t}$ and differs from $E$ by at most $\epsilon E/2$ here. Thus the isolated store differs from $b_i(1-e^{-\epsilon t})$ by less than $3\epsilon$. A funds last, near residual factor $U$.

There is a uniform short wait after funding. Write $f_i=\sqrt{\omega_i^2-\epsilon^2/4}$. At zeros of A with a chosen direction the B angle advances by $2\pi(f_B/f_A-1)$ modulo one turn. The excess lies between 0.0024 and 0.0025 turns. Starting one physical unit after eligibility, the first 420 visits cover a full turn, with an observation within $0.0025\pi$ radians of the desired B zero. They take less than 1,200 time units. This argument uses a finite net, without any assumption on rational independence at nonzero damping.

On the interval of radius 0.018 around this A zero, B's angle is within 0.049 of its desired zero. From the damped sinusoid and the energy bound, B's speed exceeds 0.73, A's speed is below 0.56 and both signs hold. Indeed the sinusoid in displacement has the form $C e^{-\epsilon t/2}\sin(f_i t+\phi)$, where $C f_i$ is the square root of twice the initial corrected mouth energy. The velocity correction from the envelope is below $10\epsilon$. At the central zero B's displacement is below 0.0027 in magnitude. The difference of the displacements has derivative of constant sign and magnitude exceeding 0.17, and $0.018\cdot0.17>0.0027$. Thus an equal displacement occurs inside the interval with magnitude below 0.012. Any earlier qualifying contact works too. The residual at contact, including the correction in the two individual energy estimates, lies within $10^{-10}$ of $U$.

Both starting classes are possible for an unpolarized founder. For example, prescribe a rising A zero exactly at its fee threshold by running the scalar solution backwards from that zero at modal energy $U$ until energy one. Choose B's initial phase for a rising or falling zero there. B is already funded. Moving that B zero slightly later gives a transverse crossing just after eligibility in either case. This persists on an open set of starting phases.

## Where the written signs come from

Write $x,v,w$ for common displacement and the two velocities at connection. The new symmetric channel has only a dispersing band. The antisymmetric channel has one bound mode with $\omega_*^2=241/45$. Its mouth displacements are $y,-y$. As derived by geometric summation in [the one-switch calculation](CLOCK_RAY_MERGE.md), each bound mouth starts with energy

$$
W=\tfrac{b_*}{8}\big[(av-bw)^2+\omega_*^2(a-b)^2x^2\big],
\qquad b_*=56/81,\quad a=\sqrt{b_*}\,99/49,\quad b=\sqrt{b_*}\,54/29.
$$

The rectangular speed bounds from $v^2=2b_A(U\pm10^{-10})-\omega_A^2 x^2$ and its B counterpart give

$$
0.3693<W_H<0.3702,\qquad 0.00365<W_L<0.0038.
$$

These are energies of the bound part at one mouth, before adding radiation. Even the weak class has positive amplitude. Below, $t$ restarts at the connection and $r=e^{-\epsilon t}$.

**Uniform error estimate.** For each physical mouth let $a_i(t)$ denote the dispersing displacement. We use

$$
|a_i(t)|,\ |\dot a_i(t)|\le 10^6/t,\qquad
\left|\epsilon\int_0^t\dot q_i^2\,ds-W(1-r)\right|<10^{-5}.
$$

Here are details to make the constants reproducible. For channel shift $\lambda=1/2$ or $9/5$, start with an old geometric profile $g_j=(-1/\lambda_i)^j$ with $\lambda_i=11/10$ or $6/5$. Since
$(K_\lambda-\omega_i^2)g=(\lambda-\lambda_i)e_0$, its continuum mouth measure multiplies the [boundary density](CLOCK_RAY.md) by $(\lambda-\lambda_i)/(E-\omega_i^2)$. On $E=3-2\cos k$ in $[1,5]$, use frequency $\xi=\sqrt{E-\epsilon^2/4}$. After factoring out $e^{-\epsilon t/2}$, each displacement or velocity trace is a sum of four channel/input contributions, each with a sine and cosine integral. Their coefficients are products of

1. the signed rotation factor of magnitude $1/2$,
2. $2\xi\sin k/[\pi(1+2\lambda\cos k+\lambda^2)]$,
3. the continuum multiplier above,
4. a scalar factor for the original input $(x,v_i)$. These factors are $x$, $(v_i+\epsilon x/2)/\xi$, $v_i$ and $-(Ex+\epsilon v_i/2)/\xi$, respectively for displacement cosine, displacement sine, velocity cosine and velocity sine.

The factors $2\xi$, $\sin k$, the reciprocal denominator without $\pi$, the multiplier, and the scalar factor have supremum bounds $6,1,4,77,6$. Their total variations are bounded by the same numbers times $1,2,1,1,2$ respectively. For the last factor use $E/\xi=\xi+\epsilon^2/(4\xi)$ and $0.99<\xi<3$. The multiplier bound follows from the gap $\omega_A^2-5=1/110$. All coefficients vanish at the endpoints. The product variation inequality and integration by parts bound each complete trace by
$4(1/2)\cdot2\cdot6\cdot(1/3)\cdot4\cdot77\cdot6\cdot7/t<10^6/t$.

The total mechanical energy never exceeds two, so the full velocity and the projected bound velocity each have norm at most two. Thus $|\dot a_i|\le4$. With $M=10^6$, splitting the integral at $M/4$ gives radiated load at most $8\epsilon M$. Its cross term with the bound mode is at most $2\sqrt{0.4\cdot8\epsilon M}$ by Cauchy–Schwarz. The bound part alone pays exactly $W-E_y(t)$ by scalar energy balance. The corrected-energy estimate changes this from $W(1-r)$ by at most $100\epsilon$. Adding gives the claimed error, uniformly in the stopping time.

**Payment and sign.** Set $e=10^{-5}$. For each integer payment index $j$, the first instant when both cumulative receipts reach $jd/2$ has residual in

$$
1-\frac{jd/2+e}{W}\ \le r\le\ 1-\frac{jd/2-e}{W}.
$$

For all payments listed in the table these brackets lie strictly between $0.0001+4\epsilon$ and $0.999$. The next payment is impossible even at infinite age since $W+e<(j_{\rm last}+1)d/2$. These strict inequalities, including the zero-child cases, are checked in the script. The preceding release cannot obstruct the next threshold. The brackets are separated in residual by at least $(d/2-2e)/W$, and a delay of four physical units changes residual by at most $4\epsilon$.

In the payment window, including those four extra units, $t>0.001/\epsilon$ so the radiating errors in both position and velocity are below $10^{-6}$. The scalar energy satisfies $E_y(t)\ge W\cdot0.0001-100\epsilon>1/4000000$. In four time units there are two consecutive opposite extrema of $y$ because the gap between extrema is $\pi/\sqrt{\omega_*^2-\epsilon^2/4}$. Their magnitudes exceed $10^{-4}$ by the energy bound. Hence $q_A-q_B$ changes sign at least once. At **any** equality, $y+a_A=-y+a_B$, so $|y|\le10^{-6}$. The same energy lower bound forces $|\dot y|>1/2000$. Therefore $\dot q_A$ and $\dot q_B$ have opposite signs. Even an extra error of $10^{-5}$ in each velocity reading cannot change the conclusion.

This is the feedback step. The two collectors have to wait for enough work to accumulate before they can write. By the time they can afford to act, dispersing motion is too small locally to control the directions. A weakly excited shared vibration is enough. The new site's independent phases need not preserve the parents' phases.

## Comparing expansion without common generations

Use slow age $\epsilon t$ since each site's activation, with $t$ here measured from activation. For a birth at slow age $s_j$ write $D_j=e^{-s_j}$. Multiply the preceding residual brackets by the contact residual $U\pm10^{-10}$ after allowing $4\epsilon$ below the lower endpoint for the crossing delay. For isolation use $W=I$, payment $jd$, contact factor one and no crossing delay. The same $e$ is conservative. The checks bound the following sums for every H parent and every independent parent, even with different phases at every vertex.

| Price | Trial rate $z$ | H, $\sum_j D_j^z$ | Independent, $\sum_j D_j^z$ |
|---:|---:|---:|---:|
| 0.200 | 1 | above 1.20 | below 0.75 |
| 0.030 | 8 | below 0.86 | above 1.30 |
| 0.006 | 20 | below 0.48 | above 3.30 |

Why this settles the ranking follows from a tree argument. Weight each vertex born at absolute slow time $T_i$ by $e^{-zT_i}$. The trial rate is used only in the proof. All allowed intergenerational delays have uniform positive lower and finite upper bounds in each comparison.

* Below one by a uniform margin, total weight at depth $n$ is bounded by a geometric sequence. The sum over all depths is finite. The number born by $T$ is then at most a constant times $e^{zT}$.
* Above one by a uniform margin, expand the root by replacing each vertex born by $T$ with its children. The cut is finite by the minimum delay. Its weight cannot decrease, so its vertices born after $T$ number at least $e^{zT}$. All are born by $T$ plus the maximum delay.
* The strict margins and uniform bounds let us raise the trial rate slightly for the second comparison and lower it slightly for the first. Thus there is a strict exponential separation. At the low price a single first L birth adds only a bounded initial delay to its H subtree.

This counts activated sites over an expanding supply. It gives neither a fixation probability in a crowded habitat nor a battle for the same physical sites. The one-child control keeps activating sites indefinitely at the low price but grows at most linearly in elapsed time. At high price an L founder cannot bootstrap. The result is a mechanism for writing a relationship once the infrastructure is present, not a derivation of that infrastructure or of physical time.

## Reproduction and proof boundary

Run from this directory with Python 3.10+ and a Mathlib environment (tested with Lean 4.36.0).

```sh
python3 -B clock_ray_write.py
lake env lean -DwarningAsError=true RayWrite.lean
```

The program uses rational arithmetic and integer square-root enclosures for contact margins, projection energies, error budgets, every whole payment and the three growth comparisons. It checks inequalities in the written argument. It is not a time integration of a chain for $10^{18}$ cycles.

The 17 Lean declarations check the sign at crossing under explicit error and energy premises, fee arithmetic, payment brackets, sign inversion and parts of the weighted-tree comparison. The spectral formulas, uniform decay, contact availability and passage to the growth conclusion remain written mathematics. The tiny explicit drag range is sufficient only. The sign writer and reservoirs are irreversible components in this model, and the calculations do not explain their microscopic origin.
