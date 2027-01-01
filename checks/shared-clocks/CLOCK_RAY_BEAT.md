# Can competition for one site select a common period without shared trials?

[Exchange geometry](CLOCK_RAY_MESH.md) · [Lean](RayBeat.lean) · [Exact checks](check_ray_beat.py) · [Index](README.md)

**One random contact gives every speed vector the same average access. Two chances to claim the same site can select a common period.** In this model every exact maximiser with moving rotors completes a whole number of turns per resource window. The rotors can all run at different speeds. Nothing in the reward measures phase agreement.

The cost of that result is a specific temporal assumption. The resource has a finite lifetime. The optimal period tracks that lifetime. Neither the lifetime nor the existence of continuous physical time is derived.

## Continuous exchange

Keep the two complementary founders of RayMesh and the accessible layout A. Six freely rotating controls continuously route nine connections. A local half-turn toggles one row or column. There are no trial boundaries, acknowledgements, undo commands or phase resets. A later half-turn toggles the same line back. At simultaneous crossings the actions commute. The present positions and fixed reference layout determine the current routing. The phases evolve by reversible translation.

Give the site a lifetime $T>0$ and write $t$ for elapsed time divided by $T$. Rotor $i$ makes $v_i$ turns in that window, initially any nonnegative real number. Its sign is $s_i(t)=s(\phi_i+v_it)$ where $s$ is $+1$ on the first half of the unit circle and $-1$ on the second. Assume independent uniform starting phases. The six reference bits of layout A can be absorbed into fixed half-turn shifts because every rectangle has even parity. These shifts preserve the phase law.

At a contact, each side has its own preview load. Its available work in the [previous units](CLOCK_RAY_MESH.md) is $L-3.5k$ with $387<L<388$ and $k$ its number of local selectors. The pair can pay 386 if either side can cover that price. Thus one side must have no local selectors and the other all nine. After the shifts this happens exactly when the three row signs agree among themselves and the three column signs agree among themselves. The two banks need not agree with each other. On layout B the parity obstruction still precludes payment.

This is a contest for an entry opportunity. It does not repeat the earlier population survival calculation. Continuous routing, a threshold device and supplies at the encounters are premises. The accounting includes a separate comparison of stored rotational energy below.

## The return from a second chance

Let $D(\phi)$ be the fraction of the window during which the pair could pay. At any fixed instant, four of the 64 equiprobable sign vectors qualify. Hence $\mathbb E D=1/16$ regardless of speeds. One uniformly timed encounter gives no selection on speed.

Now allow two independently and uniformly timed contacts with the same site. Each pair can claim at most once. Conditional on its trajectory, success has probability $1-(1-D)^2$. Averaging gives

$$\boxed{P=\frac{31}{256}-\operatorname{Var}(D).}$$

This doubles the number of opportunities while leaving the value of one site fixed. It rewards reliable exposure across unknown starting phases. If both contacts pay separately, the expected count is $2/16$ for every speed vector and this selection disappears. If two contenders qualify during the window, let a fair draw resolve the tie. Their difference in expected site shares equals the difference in their qualification probabilities, even if the two use the same encounter times.

An optimum requires $D=1/16$ almost surely. That is a condition on the distribution across starts, not just on one long trajectory. The exact maximum is $31/256$, about 12.11%. A population already prepared in permanent agreement can do better than this by violating the independent phase assumption.

For comparison, give all six rotors exactly one turn per window. Two contacts then succeed with probability $17/160$ under independent uniform starts. To see this, the lag between two uniform contacts modulo one is uniform. The probability $u$ that a given sign changes at that lag equals twice the circular distance to zero, so $u$ is also uniform. Conditional on earlier agreement and the lag, one bank keeps agreement if all its signs flip or none do. Hence

$\mathbb E D^2=\frac{1}{16}\int_0^1((1-u)^3+u^3)^2\,du=\frac{3}{160}.$

Subtract this from $2\mathbb E D$ to get the stated probability. The discrete two-phase control in the code uses a different starting ensemble.

## What every pair misses

Fix both banks at $(1,2,4)$ turns. Give the first bank zero initial phases. Compare two sets of phases for the second bank, in turns after the layout shifts.

| Second bank | Time in each of the four states of any pair of signs | Fraction of the window with access |
|---|---:|---:|
| $(1/4,1/4,1/4)$ | $1/4$ | $1/8$ |
| $(1/4,3/4,1/4)$ | $1/4$ | $0$ |

Here the sampling variable is time within a single run. These deliberately prepared starts illustrate why the variance matters. They do not replace the random starts in the contest.

Write $a,b,c,d$ for the first four binary digits of normalised time in $[0,1)$, taking terminating expansions at boundaries. In bits, the six half-circle readings are

$ (a,b,c,\ a\oplus b,\ b\oplus c\oplus q,\ c\oplus d) $

where $q=0$ in the first case and $q=1$ in the second. Adding a quarter turn toggles the leading digit precisely when the next digit is one. The sixteen equal subintervals visit all four-bit inputs. Each pair of outputs has distinct nonzero linear parts over the binary field, so all fifteen pairs are uniform. This concerns simultaneous signs averaged over time. Lagged observations can contain more information.

The XOR of readings 1, 3, 4 and 5 equals $q$ throughout. Access requires these four bits to have even parity. When $q=0$, access occurs exactly when $a=b=c=d$. When $q=1$, it never occurs. This four-way constraint is enough to explain the difference. Some triples also distinguish the runs.

The relationship persists under joint rotation. Free translation preserves the initial phase differences between equal-speed rotors, so it has no mechanism to make a fresh group acquire this relationship. Reproducing the speeds alone can lose it.

## Classification from arbitrary real speeds

For a positive integer $n$ write $\ell(n)$ for the number of factors of two in it, and use $\ell(0)=+\infty$. The necessary and sufficient conditions are

1. All six $v_i$ are integers.
2. Within each bank the three levels are distinct.
3. The two lowest levels of one bank are disjoint from the two lowest of the other.

Here is the argument. For three signs $a,b,c$ the indicator of agreement is $(1+ab+ac+bc)/4$. Multiplying the two indicators gives a constant and 15 nonconstant products. Each product uses one pair from one bank or one pair from each bank. Each integrated product must vanish separately if $D$ is constant almost everywhere. Indeed shift any subset of the initial phases by half a turn, multiply by the sign character for the desired product and average over the 64 shifts. Distinct characters cancel. Almost-everywhere equality suffices because there are finitely many shifts.

For any such subset $J$, the coefficient of its integrated product at nonzero odd harmonics $k_j$ on those phases is

$$\left(\prod_{j\in J}\frac{2}{\pi i k_j}\right)
\int_0^1\exp\left(2\pi i t\sum_{j\in J} k_j v_j\right)\,dt.$$

This follows by integrating the two constant halves of $s$ against $\exp(-2\pi i k x)$ and substituting $x=\phi_j+v_jt$ modulo one. The integrands are bounded. No infinite Fourier series or convergence interchange is needed. The integral vanishes exactly when the weighted sum is a **nonzero integer**.

Apply this to a pair with harmonics $(1,1)$ and $(1,-1)$. The sum and difference of the speeds are integers. Thus both speeds are integers or both are odd half-integers. In the latter case write them as $a/2,b/2$ with odd $a,b$. The odd harmonics $(-b,a)$ give zero, a contradiction. This proves integrality, and excludes a pair of zeros.

Two positive integers with the same level give the same obstruction after dividing out their common power of two. Once levels within each bank are distinct, a four-position product can have a tied minimum only if one of the two lower levels in each bank coincides. Choose that pair of minima and one higher level from each bank. After dividing out the common power of two, the speeds are odd $a,b$ and even $c,d$, possibly zero. The four odd harmonics $(-(b+c+d),a,a,a)$ have zero weighted sum. This proves necessity.

Conversely, each of the 15 products now has a unique lowest finite level $h$. Translating time by $2^{-(h+1)}$ turns its lowest-level sign over and leaves all the others unchanged. The product is 1-periodic and its integral equals its own negative. This proves constant exposure **for every starting phase**. The selector patterns need not be visited in a common order.

## Stored energy at maximum site access

Take equal moments of inertia $I$. In units of $2\pi^2 I/T^2$, total rotational energy is $\sum_i v_i^2$. First maximise access, then minimise stored energy among exact maximisers. There is no assertion that this two-stage objective follows from the mechanics.

| Admissible controls | Row turns in one window | Column turns in one window | Minimum energy units |
|---|---|---|---:|
| Stationary references allowed | 0, 1, 2 | 0, 4, 8 | 85 |
| All six moving | 1, 2, 4 | 4, 8, 16 | 357 |
| All six moving at distinct speeds | 1, 2, 4 | 12, 8, 16 | 485 |

Sort the levels as $a<b<c$ and $d<e<f$ and swap bank names so $b<e$. The four lower levels are finite and distinct. They cost at least $1+4+16+64=85$. Two stationary references attain this lower bound. If all controls move then $c\ge2$ and $f\ge4$, adding at least $16+256$.

For six different speeds, a level at least five alone costs 1024. Otherwise $e=3,f=4$ and the four lower levels fill positions zero through three. Level $c$ must repeat one of $d,e,f$, at level two or above. One of the two distinct speeds at that level has odd multiplier at least three. It adds at least $8\cdot4^2=128$ to the previous bound. The examples attain every bound. Stationary references are assumed free of rotational cost, with no price assigned to maintaining a fixed reference.

## What the common period does and does not explain

* At the moving minimum, every rotor completes integer turns and a one-turn rotor is present. The joint rotation repeats after $T$. Other optima can have a smaller fundamental period dividing $T$. There is no unique absolute speed.
* Giving both banks speeds $(1,2,4)$ fails. With all phases zero, exposure is $1/4$. Shifting only the last rotor by half a turn makes it zero. A common period alone does not ensure optimality.
* For an all-moving optimum perturbed by $\delta_i$ turns, each sign can differ only within a one-sided band of width $|\delta_i|$ at each half-circle boundary. Integer turns sample the circle uniformly in the unperturbed window. Thus $|D-1/16|\le2\sum_i|\delta_i|$, and the loss is at most $4(\sum_i|\delta_i|)^2$. Finite precision permits near-optimal incommensurate speeds.
* With fixed physical speeds and a continuously distributed lifetime independent of the phases, exact equality of the maximum on average would require integer turns for almost every lifetime. This is impossible for any moving rotor. A distribution of lifetimes changes the problem.
* The log-prime schedule of RayMesh guarantees coverage given unbounded trials. It cannot maximise this particular finite-window objective at incommensurate rates. Time to first coverage and the fraction of time available for a scarce opportunity are distinct selection pressures.

The model derives a common period conditional on exact optimisation. It does not yet derive how competing populations tune continuous speeds, how they construct the contact mechanism, or how time itself arises.

## Reproduction and proof scope

From this directory with the Workshop mathlib environment available, run

~~~sh
python3 -B check_ray_beat.py
file="$PWD/RayBeat.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Lean checks 19 results including the expected return identity given the first moment and integrability, cancellation of a periodic integral under sign reversal, parity obstructions, all fifteen pair counts and both access counts on the four-bit table, lower-bound arithmetic and witness costs. The reduction to the four-bit table, oscillator reduction, Fourier argument, assembly of the classification and perturbation estimate are written proofs. Python enumerates 112,765 integer bank pairs up to the energy cap after sorting and excluding repeated speeds within a bank. It separately integrates the continuous sign records exactly in 128 rational cases and checks failure controls. These finite tests do not establish necessity for arbitrary real speeds.
