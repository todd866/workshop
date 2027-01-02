# Can a shared loop trigger its own capture without a deadline?

[Socket model](CLOCK_RAY_CLASP.md) · [Population assumptions](CLOCK_RAY_INTAKE.md) · [Lean](RayTrip.lean) · [Exact checks](check_ray_trip.py) · [Index](README.md)

**A circuit can finish in fewer events and take arbitrarily longer to do so.** In this model the event count and the elapsed time favour different release rates. Taking away an external deadline also changes which populations die out.

Keep RayClasp's four loose parts, two sockets apiece, no parallel bonds, unit binding rate per eligible socket pair and release rate $r$ per bond. Change the capture mechanism. Put one switch per part in a series path. A switch conducts only while both sockets on its part are occupied. The powered path fires a latch at unit rate, freezing the assembly. With a broken path the firing rate is zero. This is an ideal state-dependent transition. It assumes series wiring, a source and latch kinetics. It removes the independent deadline. The process still presupposes continuous physical time.

## A count is not a duration

Each firing yields one registration. Count bindings, releases and the final firing as events. Starting empty, the expectations for $r>0$ are

$$T(r)=\frac{61}{24}+\frac{1}{18r}+\frac{1573r}{288}+\frac{1801r^2}{576}+\frac{97r^3}{192}+\frac{r^4}{48},$$

$$N(r)=\frac{16}{3}+\frac{97r}{6}+\frac{373r^2}{12}+\frac{49r^3}{4}+r^4.$$

| Release rate | Mean elapsed time | Mean events | Mean time trapped in triangle |
|---|---:|---:|---:|
| $1/1024$ | 59.436 | 5.349 | 57.056 |
| $1/16$ | 3.784 | 6.468 | 1.097 |
| About 0.095639 | 3.674 | 7.175 | 0.811 |
| 1 | 11.712 | 65.833 | 0.889 |

$N$ increases strictly. Its infimum on positive rates is $16/3$. The unique minimiser of $T$ is approximately 0.09563855060718 in units of the single socket-pair binding rate. At zero release a triangle is permanent with probability $2/15$. Neither finite formula applies there.

The entire divergent term in $T$ comes from the triangle. Its mean occupation time per registration is $1/(18r)+(1+4r)/6$. The mean number of visits is this expression times $3r$, since each visit ends by releasing one of three bonds. It tends to $1/6$ even as the occupation time diverges. There is no need for a diverging number of internal operations to explain the delay.

## First-step calculation

For positive release the finite chain can reach the empty state by releases from every transient configuration. It can then bind a four-cycle in order and fire. The embedded jump chain therefore has a uniformly positive chance of finishing within nine jumps for each fixed positive $r$. This geometric tail and bounded mean holding times give finite expectations and almost sure firing.

Use the [seven states and transition counts](CLOCK_RAY_CLASP.md) in order from empty to complete. Write $v_i$ for expected future reward. With $q_{ij}$ the transient jump rates and $f_i$ the firing rate, first-step conditioning gives

$$\sum_j q_{ij}(v_i-v_j)+f_i v_i=u_i.$$

The right side is one for elapsed time, the total exit rate including firing for event count, and one on just the triangle for triangle time. These are precisely the three instances of the same seven equations in RayTrip. The function named `combine` gives explicit multipliers recovering the empty-state value.

Multiplying $T'(r)$ by $r^2$ gives

$$D(r)=-1/18+1573r^2/288+1801r^3/288+97r^4/64+r^5/12.$$

Lean brackets a root between 0.095 and 0.096. For this root $r$, subtraction at any other positive $x$ gives

$$T(x)-T(r)=(x-r)^2\left(\frac1{18xr^2}+\frac{1801}{576}+\frac{97(x+2r)}{192}+\frac{x^2+2xr+3r^2}{48}\right)>0.$$

Python refines the bracket with rational arithmetic. The optimum depends on the latch and binding rates. Event count is not a heat measurement.

## What selection can distinguish

Suppose each completed assembly is passed on and a fresh independent kit takes its place. Successive firings then give a renewal count. By the strong law for the independent positive intervals, completed kits per unit time converge almost surely to $1/T(r)$. Two such suppliers racing for an equal reward per delivered kit favour the faster one in the long run. A fixed common replacement overhead adds to each mean and preserves the winner. No controller has to read elapsed time. The firing itself authorises handoff. This orders local events but does not synchronise independent suppliers.

There is a different conclusion for survival per generation. With indefinite waiting, no cost for waiting, independent kits and storage of frozen circuits until all are ready, every positive release rate completes every finite batch almost surely. Orientations are still independent fair bond marks because firing ignores the marks. RaySeam and RayIntake therefore apply to each generation without the earlier six-circuit failure factor. In particular $r=1/16$ allowed almost sure extinction under RayClasp's deadline but now permits positive survival from a suitable plus founder. At $r=0$ completion per kit is $13/15$ and the earlier extinction bound still applies if a permanently stalled batch produces no descendants. A stalled group need not physically disappear.

The former high-release extinction result depended on the sampling rule. In this variant, throughput distinguishes positive rates while the probability of eventual assembly cannot. Neither the optimal single-kit rate nor its survival comparison proves that a growing population selects that rate. Overlapping generations, the slowest of six parallel kits, energy charges and losses while waiting can change a growth objective.

## Verification

[Lean](RayTrip.lean) verifies eight results including elimination of the reward equations, the three expectations given those equations, monotonicity of event count, and existence and strict optimality of the fastest rate. The Markov reduction, finiteness, renewal and lineage arguments are written proofs. [Python](check_ray_trip.py) independently solves the three systems over rational numbers using the [labelled-state enumeration](check_ray_clasp.py), checks residuals and compares with the formulas on a grid and at the bracket endpoints.

~~~sh
python3 -B check_ray_trip.py
file="$PWD/RayTrip.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
