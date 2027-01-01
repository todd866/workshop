# Can a phase relationship carry its own transmission rule?

[Previous model](CLOCK_RAY_HOLD.md) · [Receiver](CLOCK_RAY_DETOUR.md) · [Power](CLOCK_RAY_SORT.md) · [Lean](RayPort.lean) · [Reproduction](check_ray_port.py) · [Index](README.md)

**Two oscillator populations can have identical frequency spectra and total useful power, yet exchanging two environments reverses which one can persist.** The difference is which signal reaches a particular physical port. A resource threshold turns that distinction into a decision about when to transmit.

RayHold gave each child a policy and a bit saying whether the wiring could be copied. Here the sender has neither. It launches as soon as it can pay a fixed energy cost at a contact. The same phase connections that the recipient learns also determine when it can afford to transmit in turn.

## What changes hands

Keep RayHold's 32 labelled outputs. Each output relates a phase difference to a signed sum of 32 input phase differences through a row of a Walsh matrix. Assignment $p$ chooses the row. The settled output rates are $r_i=4+(i+p_i-2)/31$ for one-based indices. A local packet lasting 279 time units lets the [receiver](CLOCK_RAY_DETOUR.md) learn the assignment exactly when all $i+p_i$ are distinct, under its stated error and latch assumptions. Call this state clear. A failed packet consumes the sender too.

The first 18 rows form six changing triples. Each contact chooses one triple and swaps one pair inside it, both uniformly and independently. Rows 19 through 29 keep identity connections. The last three rows form a seventh triple protected from these swaps during a lifetime. Its assignment travels over the same labelled routes. No separate instruction accompanies it.

| Last triple in local numbering | Rates multiplied by 31 | Activation cost example | Smallest contact allowance for persistence |
|---|---|---:|---:|
| 231 | 183, 185, 184 | 41.05 | 118 |
| 312 | 184, 183, 185 | 41.45 | 120 |
| 123 | 182, 184, 186 | 41.85 | 120 |

The first two rows of the table permute the same rates. At 41.05 only 231 can sustain itself. At 41.45 only 312 can. At 41.85 only 123 can. These statements compare the three listed inherited arrangements with the same allowance of at least 120 contacts and faithful copying in the low-density model below. Each environment has a whole interval giving its result.

## How a passive mixer produces the decision

The family of changing triples has six assignments per triple. In a single triple subtract the common rate and measure in units of $1/31$. The three even assignments yield permutations of $(1,2,3)$ or the vector $(0,2,4)$. They have no repeated rate. From any even assignment the three possible swaps give two single ties and one triple tie. The latter counts as three equal unordered pairs. Different triples cannot collide because their ranges are disjoint.

At a contact, after the swap and settling, drive one lossless three-port mixer per changing triple. Each of its three inputs carries half a unit of energy with phase advance $2r_i t$ relative to local contact and normalised power envelope $2(1-t/T)/T$ for $0\le t\le T=279$. Divert the common mode $(1,1,1)/\sqrt{3}$ to an inaccessible output. The two orthogonal outputs feed a store. Expanding the squared common-mode amplitude gives stored energy per triple

$$1-\frac13\sum_{i<j}\int_0^T\frac{2(1-t/T)}{T}\cos(2(r_i-r_j)t)\,dt
=1-\frac13\sum_{i<j}\operatorname{sinc}^2((r_i-r_j)T),$$

where $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. A tie contributes one. Every unequal pair contributes at most $1/81$ since its argument has magnitude at least nine. With $C$ equal pairs across the six triples and up to 0.03 absolute error in total stored energy $W$,

$$6-C/3-2/27-0.03\le W\le6-C/3+0.03.$$

For example, phase errors at most 0.0025 radians per input suffice for this error allowance by the Lipschitz bound on cosine over 18 pairs. The frequency grid is exact. The phase reference matters. Without subtracting initial phases, a pair at equal rates can have opposite phases and the bound fails.

Each contact also supplies two independent [loads](CLOCK_RAY_SORT.md), each of energy $S=14560/31$ with available part $F=\sum_i r_i^2/2$. Divert row 32 from both loads to the store, adding $P=r_{32}^2$. This leaves $F-P/2$ per bid. The launch cost $B$ is paid once from $P+W$. The sender fires at the first funded contact. At an unfunded contact discard the work and try again if still alive. At a funded one any surplus is unavailable. There is no reuse of diverted work.

Choose any of the three last triples as a reference with power $P_*$ and consider the interval

$$P_*+5.75\le B\le P_*+5.88.$$

* For the reference arrangement, $P+W$ reaches $B$ exactly when $C=0$.
* Adjacent powers differ by more than 0.38. Lower powers cannot fund a launch even when clear.
* Higher powers always fire at a single tie. This happens at the mandatory first contact with probability $2/3$. Such a launch fails at the receiver. Even granting two certain children in every remaining case yields at most $2/3$ children on average.

Thus the physical contact that produces enough energy need not be a contact at which the pattern can be learned. The selective advantage comes from matching those two events. Making all three mixer outputs available gives exactly nine pilot units regardless of wiring. The trigger then always fires immediately or stays silent at fixed power in the ideal model. An immediate launch always fails.

## A finite budget and a sharp cutoff

Every individual must make one change before attempting transmission. Each contact independently retains memory with probability $99/100$ before the launch decision. A parent gets at most $H$ contacts, each with the same resources. This caps the two loads and mixer pilots at $H(2S+9)$ per parent. The powered receiver, settling and packet hardware are supplied separately. This is a bound on allocated input, with no estimate of a minimum thermodynamic cost.

At a clear launch each of two independent fresh sites has a uniform barrier on $[0,S]$ and is claimed if its bid covers it. A child starts with the current clear wiring. Take independent opportunities for different descendants. The reference type can launch only at the first positive all-even return $\tau$ of the six parity bits. Write

$$f_H=\mathbb E[(99/100)^\tau\,\mathbf{1}_{\tau\le H}].$$

Starting from a clear arrangement the first step puts all live mass at one odd triple. From $j$ odd triples the next step moves down with probability $j/6$ and up otherwise. Absorb arrivals at zero without further losses. Multiplying mass at step $n$ by $600^n$ gives the integer recursion in Lean. The count of newly returning words is checked independently by splitting all closed words at their first return and by propagating all 64 parity states.

Let $a=31r_{32}$, $k$ the number of nonidentity triples at a clear launch including the last one, and $D=14560\cdot31$. From the two-load calculation the conditional mean number of births at that launch is

$$g(a,k)=\frac{2(D-64\cdot31^2-3k)-a^2}{D}.$$

Multiplying the smallest and largest possible $g$ by $f_H$ gives uniform bounds without assuming independence of energy and return time. Here are the bounds at the chosen cost for each row, rounded outwards.

| Last triple | 118 contacts | 120 contacts |
|---|---:|---:|
| 231 | 1.000026 to 1.000075 | 1.002258 to 1.002307 |
| 312 | 0.999531 to 0.999581 | 1.001762 to 1.001811 |
| 123 | 0.999042 to 0.999091 | 1.001271 to 1.001321 |

At 116 contacts even the most generous bound is below one. Odd contact counts cannot be first returns. Below replacement, geometric decay of the first moment implies extinction from any finite start. Above replacement, couple from below with an independent branching process that reaches a launch with probability $f_H$ and then has two independent chances $\min_k g(a,k)/2$. This gives positive survival probability. The narrow 118-contact margin is conditional on the numerical parameters.

## Competition for occupied sites

At 160 contacts a single matching founder has **at least a 2.2% chance of reaching 100 matching individuals** in the following finite contest. Take 10,000 sites. Allow up to 100 sites occupied by rivals or failed copies in total. Process one matching parent at a time in any order independent of its future draws. Retire it and draw two sites uniformly with replacement for its bids. Occupied sites block bids. Count the first successful child before drawing the second. Before reaching 100, at least 98% of sites remain available even on that second draw. The bound assumes the cap on other occupancy holds throughout. One can instead use the same 2% loss allowance for independent copy errors in an uncrowded habitat.

A parent's live launch probability exceeds $f=0.62379$. Conditional on a launch each bid succeeds with probability at least $h=0.80886$ even given the previous bid. The offspring generating function at $z=0.978$ is bounded above by

$$1-f+f(1-h+hz)^2<z.$$

Consequently $z^N$ for the number $N$ of matching individuals is a supermartingale until extinction or 100. There is a uniform positive chance of losing the next 100 parents to first-contact attrition, so the contest stops almost surely. Starting at one, the extinction probability before 100 is at most $z$. This proves establishment under the stated occupancy bound. It says nothing about permanent survival in a closed finite population.

## Where the mechanism stops

In the middle environment the low-power wiring would leave **more** energy for each site if it could launch. That local advantage is lost because it cannot pay to transmit. With equal access to all mixer outputs the advantage of timing disappears. With no protected last triple, the inherited bias can change during a lifetime and the proof no longer applies.

A higher adjacent type can seed the matching type if copying sometimes changes the last triple. A triple tie on the first swap keeps the adjacent type below threshold since the power gap is under 0.39. Undoing the swap on the next contact makes it clear and funded. Both draws have positive probability. A change to the matching triple on that successful birth can therefore found a lineage. The silent lower type cannot discover the same solution through birth errors alone.

This removes a separately inherited decision rule. It retains a special port, a protected part of the wiring, phase references, a local pulse duration, a threshold element, a prepared receiver and directed resource use. It provides no derivation of those elements or of physical time. The common event is a recurrent opportunity to communicate, with no required common oscillator frequency.

## Reproduce

From this directory in Workshop with its mathlib environment available, run

~~~sh
python3 -B check_ray_port.py
file="$PWD/RayPort.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Lean checks 19 algebraic and finite statements, including the swap counts, overlap bound, release inequalities, integer return comparisons and a generating-function inequality. The port integral, mapping of the walk to the recursion, population comparison and stopping argument are written proofs. Python enumerates 46,656 active assignments, reconstructs 2,187 clear power allocations and compares two counts of returns through 160 contacts. The sample evaluation of the integral uses floating point. All threshold tests use rational or integer arithmetic.
