# Can selection preserve a relationship while leaving both traits unchanged?

[Mechanical model](CLOCK_RAY_MERGE.md) · [Lean calculations](RayPair.lean) · [Reproduction](clock_ray_pair.py) · [Index](README.md)

Two oscillators can each carry a simple instruction, “engage while moving up” or “engage while moving down”. Start with all four pairings equally common. Neither site knows its partner's velocity or which pairing works. The spring rewards one **relationship** between directions. With partial inheritance of the pair, that relationship can spread while the population stays exactly half up and half down at each site.

The result depends on the price of occupying fresh sites. At one price, paired devices ultimately grow faster than independent ones. Make sites cheap enough and the independent devices win even against perfect inheritance. The paired devices still collect more lifetime energy when well matched. They wait too long to spend it.

This is a branching model of access to fresh resources. Time, the hardware, a rule for inheritance and the supply of new sites are assumptions. Rates below are for expected counts. There is no reward for a target phase, frequency or degree of synchrony.

## What the two sites can sense

Use the two initially independent, unit-energy bound oscillations in [the preceding calculation](CLOCK_RAY_MERGE.md). Each load saves its own fee $c=1/50$. Each mouth has a directional catch. It opens if it has saved the fee, its displacement lies within $\delta$ of zero, and its own velocity has its inherited sign. An unstrained bridge engages at the first equal displacement when both are open. Neither mouth compares velocities. The same ground springs are released and any released energy is lost. In this model the two stores can pay for descendants together only after joining.

Label the signs by $+$ and $-$. Use H for opposite signs and L for equal signs. These labels describe the outcomes after computing them. Copying and assembly treat both signs symmetrically. A third strategy I keeps both independent, has no fee and can spend every receipt immediately.

Write $s=\epsilon t$ for an individual's age in units of the drag time. No agent measures that age. Use

$$
b_A=21/121,\quad b_B=11/36,\quad I=b_A+b_B,\quad
U=1-c/b_A=929/1050,\quad V=1-c/b_B=257/275,\quad \tau=-\log U.
$$

Here $I$ also denotes the isolated pair's lifetime receipts. Take weak damping first, then a narrow catch, $\epsilon\downarrow0$ followed by $\delta\downarrow0$. The following calculations apply in that limit.

* For every fixed positive opening width, all four sign combinations reach a qualifying contact at age $\tau+o(1)$ uniformly over initial phases. At simultaneous zero displacement the prescribed velocities have magnitudes $p=\sqrt{2Ub_A}$ and $q=\sqrt{2Ub_B}$. Even equal signs cross transversely because $p\ne q$. Each sign choice therefore has an open set of phases giving a crossing with slack. Irrational rotation and a finite cover give a bounded wait in physical time after funding, as in [the contact proof](CLOCK_RAY_MERGE.md). A permanently closed catch or exactly zero width invalidates this argument.
* Narrowing the catch sends the displacement to zero and the velocity magnitudes to $p,q$. Write $b_*=56/81$, $a=\sqrt{b_*}\,99/49$ and $b=\sqrt{b_*}\,54/29$. The new antisymmetric mode gives future energy **per mouth**
$$
W_H=\tfrac{b_*}{8}(ap+bq)^2=0.37009878\ldots,\qquad
W_L=\tfrac{b_*}{8}(ap-bq)^2=0.00372081\ldots.
$$
  The cross term accounts for the difference. Both classes can exhibit the same surviving frequency. What differs is the energy left in that motion.
* The unspent pre-contact balance after fees is $K=I(1-U)-2c=b_B(V-U)=0.01521164\ldots$. The two clocks pool it at contact. For every fixed positive slow age $v$ after contact, the bound mode has lost fraction $1-e^{-v}+o(1)$ of its energy. The integrated error from the radiating part vanishes by the mouth estimate in the preceding calculation. Hence the limiting payment measure in class $j$ is
$$
dP_j(s)=K\,\delta_\tau(ds)+2W_j\,\mathbf{1}_{s>\tau}e^{-(s-\tau)}ds.
$$
  The first term spends the balance at connection. The second spends later receipts as earned. Here $\delta_\tau$ is a point mass. Isolation pays $I e^{-s}ds$. The uniform cumulative energy estimates also imply convergence of exponentially discounted receipts by integration by parts.

A useful distinction is that **each contact can create a long, locally readable rhythm even if the associated lineage loses**. On any fixed slow-age interval $0<v_0<v_1$ after contact the two bound mouth traces have opposite signs and equal amplitudes, with a positive lower envelope for each class. The radiating displacement and velocity vanish uniformly there by local decay. Each simple bound-mode zero consequently has one nearby zero at each mouth, with physical timing discrepancy tending to zero. Away from small neighbourhoods of the zeros the bound displacement dominates. The number of matched crossings is asymptotic to $\Omega_*(v_1-v_0)/(\pi\epsilon)$ with $\Omega_*^2=241/45$. This gives repeated events within a pair. Distinct pairs need no common epoch.

## How a pairing reproduces

A fresh site contains two initially energized, independent chains. Occupying it costs $d$ units of collected work. Each increment $dP$ funds $dP/d$ expected new sites, for example by contributing to a large pool with that conversion rate. This is a linear reproduction assumption. The supply of initial energy comes from the new sites. The parent does not manufacture two energy units out of a smaller fee. Finite resource exhaustion, the cost of constructing a catch and local integer birth thresholds could change the answer.

With probability $r$ a new pair inherits both parental signs. Otherwise it copies one sign chosen fairly and assembles the other with an independent fair orientation. This preserves the relationship with probability $(1+r)/2$ including chance matches. Swapping both signs changes no class, payment or copying probability. Thus with equal initial frequencies for the two reflected versions of each class, both single-site marginal distributions stay fair at every age and birth depth in expectation, by induction. The conclusion uses reflection balance. With a different assembly rule that always assigns opposite directions by site, the need to copy intact pairs would disappear.

For any two reproductive weights $H,L$ and parental H fraction $p_0$, the change in the H fraction per birth depth, multiplied by mean weight, is

$$
p_0(1-p_0)(H-L)+\tfrac{1-r}{2}\big[L(1-p_0)-Hp_0\big].
$$

The first term is differential output. The second is the effect of losing the pairing during assembly. Starting balanced, the net numerator is $r(H-L)/4$. The pairing responds to selection even when each sign considered alone has identical mean output. This also holds for cumulative births by age in the limiting model. If the expected H count through every earlier deadline at one depth is at least the L count, the common burst preserves the inequality and the exponential receipts favour H. Copying multiplies the difference by $r$. Induction from a balanced seed proves H is never behind at any depth, and the first depth alone makes the total inequality strict for $r>0$ and deadlines after $\tau$. This calculation is about a whole pair as the unit of reproduction. It does not derive the origin of that unit or a conflict between selfish members and their group.

## Timing changes the winner

For $z\ge0$ set $d=I/(1+z)$. This parametrizes the site price by the isolated lineage's exponential growth rate $z$. Its discounted offspring mass is exactly one at that rate. The two corresponding weights for the paired strategy, after multiplication by $I$, are

$$
H=U^z[(1+z)K+2W_H],\qquad
L=U^z[(1+z)K+2W_L].
$$

They come from integrating $e^{-zs}dP_j(s)/d$ and multiplying by $I$. For rows denoting child classes and columns denoting parental classes, the discounted offspring matrix is

$$
M_z=\frac{1}{2I}\begin{pmatrix}(1+r)H&(1-r)L\\(1-r)H&(1+r)L\end{pmatrix}.
$$

Put $m=(H+L)/2$. When $0<L<I<H$ and $m<I$, the paired lineage outgrows isolation precisely when

$$
r>r_c=\frac{I(I-m)}{Im-HL}.
$$

Indeed the unscaled matrix $I M_z$ has real eigenvalues by its nonnegative off-diagonal entries. Its trace is $(1+r)m$, so its smaller eigenvalue is below $I$. Its characteristic polynomial at $I$ equals $I(I-m)-r(Im-HL)$. The coefficient $Im-HL$ is positive since $I>m$ and $m^2\ge HL$. At $r=1$ the polynomial is negative. This proves the crossing and gives a threshold strictly between zero and one. A balanced seed gives both classes positive weight even in the reducible case $r=1$.

| Isolated rate $z$ | Price $d$ | Required intact copying $r_c$ |
|---:|---:|---:|
| 0 | 0.47911 | 0.254952 |
| 1 | 0.23955 | 0.391797 |
| 2 | 0.15970 | 0.548205 |
| 3 | 0.11978 | 0.723006 |
| 4 | 0.09582 | 0.915296 |
| 5 | 0.07985 | Impossible |

At $z=0$ the comparison is between supercritical and critical reproduction. If the paired strategy falls below threshold its expected cumulative count stays bounded, while the critical isolated count grows linearly. At positive $z$ the comparison is of exponential growth rates. A copied pair can remain badly matched. At $r=1$ a founder of class L alone will never produce H.

## Why discounted output decides the asynchronous race

Fix the price. Let $F(t)$ be the vector of expected cumulative counts through age $t$ from one founder of each type, counting the founder. For each component the parent pays for children at ages given by its offspring measure. Each child starts its own copy of this process. Thus $F=\mathbf1+N*F$, where $N$ has parents in rows, and the convolution integrates over ages from zero to $t$. At discount $\beta$ write $D(\beta)=\int e^{-\beta s}N(ds)$. In particular $D(z)=M_z^\top$. This argument uses physical ages and imposes no synchronous replacements.

For $\beta\ge0$ and spectral radius below one, the expected discounted sum over all births is finite by the matrix geometric series. Thus $F(t)=O(e^{\beta t})$. For radius above one and $0\le r<1$, there is a strictly positive vector $v$ with $D(\beta)v>v$ by the positive two-by-two eigenvector formula. Restricting the integral to a sufficiently large finite age $T$ preserves that inequality. On $[0,T]$, $F(t)\ge c_0 e^{\beta t}v$ for small $c_0>0$ because founders count. Substitution into the renewal equation propagates the lower bound by intervals of length $\tau$, the minimum age at birth in the paired model. At $r=1$ apply the scalar argument to each represented class. The entries with positive mass decrease strictly as the discount increases, and the larger eigenvalue varies continuously. Thus at positive $z$ a strict comparison persists at a slightly higher or lower discount, proving a strict growth-rate difference. At equality the two rates coincide by squeezing. The tabulated boundary is a limiting one. No interchange of population-time and mechanical limits is needed for the strict comparisons below.

**A strict win or loss survives a small positive catch width and small positive damping.** Fix $z>0$, $0<r<1$ and a strict inequality at the table's limiting comparison. Keep the payment and copying rules. Allow even the starting phases of children to vary arbitrarily. For a win, choose two discounts just above $z$, with paired radius above one at the larger and isolated radius below one at the smaller. For a loss take two positive discounts just below $z$, with paired radius below one at the smaller and isolation above one at the larger. The gap separates the two growth bounds.

For each radius above one take the positive vector just used and restrict ages to $[\eta,T]$ with $0<\eta<\tau<T$, keeping a strict componentwise margin. For a radius below one use a positive vector $v$ with $D v<v$, for instance the convergent geometric sum applied to $\mathbf1$. The scalar case uses $v=1$. For all sufficiently small fixed $\delta>0$ and then all sufficiently small $\epsilon>0$, the same strict inequalities hold uniformly in the parent's starting phases. Indeed contact ages tend uniformly to $\tau$, contact displacement is bounded by $\delta$, and the modal work error tends uniformly to zero apart from a term tending to zero with $\delta$. Integration by parts gives the required convergence against the fixed exponential weights, including the truncated integrals since neither endpoint carries a limiting atom. The uniform supercritical inequality propagates the lower bound in steps of $\eta$ for every starting phase. The uniform subcritical inequality bounds the discounted sum by a geometric series using $v$ as weights. Neither comparison requires a child to repeat the parent's mechanical phase. Thus the direction of the growth comparison persists in the original damped system for an open range of parameters. This gives no explicit tolerances and does not say which numerical width and damping suffice.

For isolation the expected cumulative count is $1+(1+z)(e^{zt}-1)/z$ for positive $z$, with limit $1+t$ at zero. Substitution in the scalar renewal equation with kernel $(1+z)e^{-s}$ verifies it directly.

## A ceiling even with advance knowledge

The failure at $z=5$ holds for a wider class of devices in the limiting model. Give the device knowledge of both future trajectories, and let it spend each mouth's surplus as soon as that mouth has saved its fee. Require it to reserve both fees, even if no switch occurs. Keep the same unstrained, single change of springs. If it switches at residual fraction $u\le U$, the two future receipts together are at most $2Ru$ by [the one-switch bound](CLOCK_RAY_MERGE.md), where $R=W_H/U$. Their subsequent limiting rate decays exponentially. Integrating pre-contact surplus from the two fee times and adding the future receipts gives a weight at most

$$
b_A U^{1+z}+b_B V^{1+z}+(2R-I)u^{1+z}
\le b_B(V^{1+z}-U^{1+z})+2R U^{1+z}.
$$

The first expression includes never switching at $u=0$. The inequality uses $2R>I$. The upper bound equals $b_B V^{1+z}+(2R-b_B)U^{1+z}$, decreasing in $z$. At $z=5$ it is below $0.459<I$, even with $R$ rounded up to 0.4184. Every discounted offspring column then sums to less than one, so no choice of copying rule restores faster growth at any $z\ge5$. This excludes a faster lineage under the specified reserves and network change. A device allowed to skip the fees altogether can always imitate isolation.

## Checks and scope

Run from this directory with Python 3.10+ and a Mathlib environment (tested with Lean 4.36.0).

```sh
python3 -B clock_ray_pair.py
lake env lean -DwarningAsError=true RayPair.lean
```

* **Rational bounds.** The Python check brackets $\sqrt{b_A b_B}$ by integer square root, propagates the two signed cross terms and encloses the five critical probabilities to width below $10^{-25}$. It checks the determinant sign at 101 retention values for each rate and all four interval corners, and verifies the ceiling. The rounded table gives six decimals.
* **Separate deadline calculation.** Start half H and half L and set $r=1/2$. For birth depth $n$ and $k$ delayed payments the age along a path is $n\tau$ plus a sum of $k$ unit exponential delays. The code propagates the two class weights by depth and delay count, then evaluates the gamma distribution by a Poisson tail. No depths above $t/\tau$ contribute. At deadline 20 the paired-to-isolated ratios of cumulative expected counts are about **5.97349** at $z=1$ and **0.13768** at $z=2$. At deadline 5 the first ratio is still just 0.97693. These floating-point checks use no fitted rates.
* **Finite damping on semi-infinite chains.** The script tests $\epsilon=10^{-6}$ and $\delta=0.01$ with four starting angles per mouth and four sign pairings. It uses a numerical crossing scan and the [previous full spectral quadrature](clock_ray_merge.py). The 32 opposite-sign encounters gained 0.2751 to 0.2757 per pair relative to isolation. The 32 equal-sign encounters lost 0.4560 to 0.4564. These tests cover the mechanical input, not a finite-damping population theorem.
* **Lean.** The 17 declarations cover the interference term, reflection and copying identities, the determinant and eigenvalue test under stated hypotheses, and scalar bounds for the discounted ceiling. The spectral limit, crossing arguments, payment law and renewal comparison are written reasoning. Neither finite trials nor the Lean calculations establish the origin of physical time, a source of energy for fresh sites, or spontaneous invention of the catch.
