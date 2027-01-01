# Can competing rotors win by sharing a phase while moving at different rates?

[Collective phase model](CLOCK_RAY_MARCH.md) · [Lean argument](RayHoist.lean) · [Exact and numerical checks](clock_ray_hoist.py) · [Index](README.md)

Two rings lift one finite load. Each starts with the same energy. A ring's contribution is the mechanical work it supplies by the time the load reaches its stop. No one checks whether the rotors agree.

**There are loads for which every maximiser shares one collective phase across the ring and uses a different speed for every rotor within a site.** Rearranging the same velocities can leave the initial power unchanged and still lose the contest.

A second distinction matters. With equal tensions the winning speeds form an evenly spaced ladder and the angles repeat modulo a turn after release. In a four-site example, small changes to the tensions take the winning motion from **one independent frequency to 24**. Both versions reach the work ceiling for their own load. This example separates the number of different speeds from the dimension of the motion.

## A race at the same initial energy

Use four sites with four rotors each. Start all angles at zero. Each site of the leading ring starts at speeds $(-3,-1,3,1)/4$. Its alternating sum is zero. The competing ring gets the same four speeds at each site, in any order. Both start with energy 10 and initial power 20. The shared load takes $4.375$ energy units.

| Absolute alternating sum of the rival's four speeds | Leading ring's share | Rival energy sent into waves |
|---:|---:|---:|
| 0 | 50.000% | 0 |
| 1 | 50.572% | 0.66321 |
| 2 | 52.465% | 2.72139 |

The table comes from integrating the rotor equations, using the same permutation at all four rival sites. Scrambling only one of the four sites to alternating speed of magnitude 2 also loses, with a leading share of 50.572% rounded. With all rotors instead turning at one common rate and the same kinetic energy, the rival supplies zero and the leader lifts the entire load.

That last comparison reflects the choice of a differential load. A common shaft would favour common motion. The harder comparison is the first table, where every competitor has the same speed distribution and initially pulls equally hard.

## Mechanics

Take [RayMarch](CLOCK_RAY_MARCH.md) on each ring. There are $m\ge3$ sites with an even number $n\ge4$ of rotors of inertia $n$ at each site. The gear angle is $p_i=\sum_j \sigma_j\theta_{ij}$ with $\sigma=(1,-1,1,-1,\ldots)$. Put $x_i=\cos p_i$. Two tip springs and a free slider on every adjacent pair give the potential

$$V=\sum_{i\sim k}\left(\frac12-\frac{(x_i+x_k)^2}{8}\right).$$

Each edge is counted once. An outgoing torsional wave line on each gear has impedance 2. The energy sent down the lines from the start is $D(t)=2\int_0^t\sum_i\dot p_i^2\,ds$. Reversing the waves would allow energy back in. We assume no incoming waves.

The new load acts on the individual rotors. Put $q_{ij}=\theta_{ij}(t)-\theta_{ij}(0)$ on continuous angle lifts. All load strokes start at zero. At a site, each pair pulls a constant-force element through a differential. Either direction away from zero raises the potential. For a ring define

$$Z(q)=\sum_i\sum_{j<k} w_{ijk}|q_{ij}-q_{ik}|,\qquad w_{ijk}>0.$$

A single saturating potential $\min(W,Z_A+Z_B)$ joins the two rings. Before the stop each ring experiences exactly its own load. The first crossing of $W$ ends the race. We compare net stored work at that event. The potential can return energy on reversal. No locking pawl, irreversible record or reproductive reward is assumed.

Up to the stop, the equations and the separate energy accounts are

$$n\ddot\theta_{ij}=-\sigma_j(\partial_{p_i}V+2\dot p_i)-\partial_{q_{ij}} Z,\qquad
E=\frac n2\|\dot q\|^2+V+D+Z.$$

Use continuous velocities and energy-preserving contact at corners of the absolute values, allowing a force in the subgradient at a tie. The upper bound applies to every such motion satisfying the account, even if a contact law has multiple continuations. The winning motion immediately separates the strokes, and the common-rate control can stay at zero stroke with zero load torque. These are ideal geared components with no reset cost included. The preparation, the load geometry, the outgoing boundary condition and physical time are supplied.

## A bound that also determines the winner

For each ordering of the strokes at each site, give each rotor a coefficient equal to the sum of the tensions to rotors below it minus the sum to rotors above it. Concatenate these into $b$. Then $Z(q)=\max_b b\cdot q$. Each pair contributes at most its absolute difference, and sorting attains all of them together.

Choose units or initial energy so $2E=\max_b\|b\|^2/n$. This sets the time of maximal unconstrained lift to one in the attaining examples. Multiplying all tensions by one constant can give the same energy normalisation for different load designs. For $0<T<1$ up to first contact with the stop,

$$Z(T)\le B(T)=E(2T-T^2).$$

Fix an ordering $b$ attaining $Z(T)$ at the endpoint, even if earlier orderings differ. Write $f(t)=b\cdot q(t)$. Differentiation and the energy account give

$$\frac{d}{dt}\frac{B(t)-f(t)}{1-t}=
\frac{\frac n2\|\dot q-(1-t)b/n\|^2+V+D+Z-f+(1-t)^2(E-\|b\|^2/(2n))}{(1-t)^2}.$$

Every numerator term is nonnegative. The ratio starts at zero. Equality at the endpoint forces the ratio to be zero throughout, so every term vanishes in the interior. In particular,

* Zero spring energy requires **the same sign at every gear**, all $p_i=0$ or all $p_i=\pi$ modulo a turn, by connectedness.
* The velocities are $(1-t)b/n$, with $b$ of maximal norm. Each site must satisfy $\sigma\cdot b_i=0$ because its gear is stationary.
* A rival that radiates, even briefly, loses some work. The same applies to storing energy in conflicting signs, or using an inefficient speed profile.

The Lean proof scales velocities by $\sqrt n$ and coefficients by $1/\sqrt n$. Its [ceiling and rigidity results](RayHoist.lean) use the differentiable support $f$ throughout. They need no derivative of the maximum at a change of order.

Conversely suppose the maximal coefficients are strictly increasing in their chosen order and balanced at each gear. Start with a common sign and velocities $b/n$. Then

$$q(t)=(t-t^2/2)b/n$$

solves the equations before the stop for $0<t<1$. Every differential pulls in the stated direction, the sliders exert zero torque, and $Z(t)=B(t)$.

For any $0<W<E$, the attaining ring alone can reach the stop before 1. Its rival's contribution is nonnegative, so the race ends at some $T<1$. At that instant the attaining ring supplies at least half the work and strictly more unless its rival also attains the bound. No fixed duration or outside scoring clock is needed.

## Equal tensions and a parity obstruction

At unit tensions the sorted coefficient of rank $r=1,\ldots,n$ is $2r-n-1$. Their squared sum is $n(n^2-1)/3$ at each site, giving $E=m(n^2-1)/6$. The gear balance condition asks that the $n/2$ ranks in positive gear positions sum to $n(n+1)/4$. This is impossible for $n=4k+2$. For $n=4k$, put $k$ complementary rank pairs in those positions and the remaining pairs in negative positions. Thus the bound is attainable exactly for multiples of four among these even sizes. The actual optimum for the other sizes remains open in this argument.

How rare is an optimal assignment? Hold the initial gear phases at zero. Distribute the rank ladder uniformly at random, independently at each site. The chance of an exact optimum is the fraction of balanced subsets raised to the power $m$. With four sites it is $(2/6)^4=1/81$ for four rotors per site and $(8/70)^4$ for eight. This is a count of prepared strategies. It does not give the probability of reaching them dynamically.

After two attaining rings fill the load, all winning velocities keep their order, the strokes keep separating and the flat part of the potential exerts no torque. Their velocities remain $(1-T)b/n$. At unit tensions they are all multiples of one frequency. There can be arbitrarily many different speeds with a single periodic motion.

## A load for which every winner retains many independent frequencies

Take eight rotors per site with unit tensions on every pair. Within each site add $4/40,3/40,2/40,1/40$ respectively to pairs $(1,3),(2,4),(5,7),(6,8)$ in one-based indices. The strongest pair must occupy ranks 1 and 8, the next 2 and 7, and so on at every maximum. Indeed, an extra tension $a$ spanning ranks $r<s$ increases the squared coefficient norm by $4a(s-r)+2a^2$. These pairs are disjoint. The weighted sum of spans assigns the most negative weight to the lowest rank and the most positive to the highest, successively. The 16 endpoint flips are the only maximisers. The next score is lower by $1/10$.

For four sites, each has 12 edges joining indices of the same parity. Number these 48 edges across the ring. Add to edge $j$ an extra tension

$$\alpha^j/100000,\qquad \alpha=2^{1/49},\quad 1\le j\le48.$$

Each coefficient changes by less than $6/100000$. Its prior magnitude is at most 7.1. Twice the per-site squared-norm change bound $8(2\cdot7.1\cdot6/100000+(6/100000)^2)$ is less than $1/10$. Since the norm separates across sites, every maximum therefore still uses complementary ranks within each designated pair. Coefficients stay strictly ordered because the original gaps were at least 2 in those orders. Each parity class still has coefficient sum zero, since every extra edge is internal to a class. All maxima remain compatible with the common phase.

**Why the rank is exactly 24.** The numbers $1,\alpha,\ldots,\alpha^{48}$ are linearly independent over the rationals by Eisenstein's criterion at 2 applied to $X^{49}-2$. In any rational relation between the 32 coefficients, the term in $\alpha^j$ forces the two multipliers on edge $j$ to agree. Each parity class at each site is connected, so the only relations are combinations of the eight class sums. This works for every winning ordering. The frequency rank is $32-8=24$. With two attaining rings, the common nonzero factor $(1-T)/8$ after release leaves that rank unchanged. It is the rank of the motion in **one** released ring, or equivalently the dimension of its phase orbit closure on a torus.

The perturbations can be made arbitrarily small with a larger integer denominator. The exact change in rank gives no bound on how long it takes to distinguish the frequencies. Rational approximations can make a periodic competitor arbitrarily close in finite-time performance. The construction supplies a special family of loads that preserve gear balance. General changes in cross-class tensions need not preserve it.

## What was checked?

[RayHoist.lean](RayHoist.lean) checks 15 results including the sum of squares, energy decomposition, derivative, monotonicity, work bound, equality test, rank sums and parity arithmetic. The connection from the mechanics to those hypotheses, explicit trajectories, ordering and independence arguments are written mathematics.

[The reproduction code](clock_ray_hoist.py) counts balanced subsets through 18 rotors. It checks all 40,320 eight-rotor orders with exact integer arithmetic, the score gap and perturbation bound. Rational elimination on the power-basis coefficients checks the ranks 1 and 24 for one nested ordering. It integrates all 24 four-rotor permutations at two step sizes, compares the work shares and wave losses, and checks energy closure. The leading ring follows its exact trajectory. The numerical tests cover the stated preparations only.

Use Lean 4.36.0 with Mathlib and standard Python 3.10 or newer with assertions on.

~~~sh
lake env lean -j1 -DwarningAsError=true RayHoist.lean
python3 -B clock_ray_hoist.py
~~~

This is a competition over delivered work. The load makes differences useful, and the spring and wave mechanics make the collective arrangement matter. No population learns or inherits the winning preparation in this calculation. Showing how the extra work changes who can propagate remains a separate problem.
