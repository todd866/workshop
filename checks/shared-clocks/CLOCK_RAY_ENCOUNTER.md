# Can local encounters keep a shared order while their timing carries many independent phases?

[Delayed comparison](CLOCK_RAY_FRINGE.md) · [Stable roles](CLOCK_RAY_ISLAND.md) · [Lean](RayEncounter.lean) · [Exact checks](check_ray_encounter.py) · [Index](README.md)

A four-event role cycle can carry arbitrarily many different internal rhythms in the gaps between events. The gaps can identify all those rhythms exactly in this model. A receiver that copies only the roles can lose every one of them.

## Local rule

Use turns, dividing RayIsland coordinates by 105. Write wrap for the representative in $[-1/2,1/2)$. At a meeting at $y$, retain the previous meeting position $x$. Set $a$ to the fractional part of $(y-x)-y/4$. Launch two rotors with speeds $a/\tau$ and $(a-1)/\tau$ turns per unit time. One can be stationary. At elapsed time $s$ their relative advance is $s/\tau$, so their first new meeting is at $\tau$, at position

$$\mathrm{wrap}(y+a)=\mathrm{wrap}(7y/4-x).$$

The new section state consists of $y$ and this position. The same formula recovers $x$ from them by exchanging past and future. The kick uses a local origin. No external sampling pulse is needed.

Let $\sigma_k$ be the sign of the current meeting position (positive at zero). In the certified RayIsland regions this repeats two negative and two positive roles up to cyclic shift. For $m\ge1$ internal phases with unit complex initial values $P_j$ and unit multipliers $z_j$, choose the local flight duration

$$\tau_k=T\left(1+\frac{\epsilon\sigma_k}{m}\sum_j\Re(P_jz_j^k)\right),\qquad T>0,\quad 0<\epsilon<1.$$

At each meeting use the current phases and advance them once by their multipliers. No counter is needed. The interval lies between $T(1-\epsilon)$ and $T(1+\epsilon)$, so events cannot accumulate in finite time for one such device. The section map is invertible by reversing the kick and rotations. With flight age retained this defines an invertible suspension. Physical time, the controller and its rate law are supplied. No energy conservation law for the controller is claimed.

## How many intervals suffice?

Assume the roles are known, $1\le m\le M$, and all multipliers are distinct in the open upper semicircle excluding $i$. Then **$4M+2$ consecutive exact intervals suffice** to identify the count, local scale, multipliers and initial phases at the start of the sample up to permutation. For known multipliers $2m+2$ suffice. These are sufficient bounds.

Multiply each interval by its role. The resulting sequence is

$$T\sigma_k+\frac{\epsilon T}{2m}\sum_j(P_jz_j^k+\overline{P_j}\,\overline{z_j}^{\,k}).$$

Since $\sigma_{k+2}=-\sigma_k$, the first term contributes coefficients $T(\sigma_0\mp i\sigma_1)/2$ at $\pm i$. Compare two proposed descriptions. Their union has at most $4M+2$ distinct bases. Subtract coefficients, inserting zeros for absent bases. By RayEncounter.identify, vanishing of the first as many samples as bases forces every difference coefficient to vanish. The two special coefficients give $T$. Every active upper-half coefficient is nonzero, identifies a present frequency and gives its phase by normalization. This is uniqueness with exact samples. Close frequencies can be hard to distinguish with noise.

Repeated rates can hide opposite phases forever. Without a half-circle convention, conjugating a phase and its multiplier preserves its real signal. At zero modulation every hidden phase disappears from the intervals.

## What survives recruitment?

A candidate emits a unit phasor of its meeting position with a constant offset. A receiver storing the last emission can compare consecutive events with no preset physical delay. Consider seven completed meetings ending at the latest one. Keep the prior per-event accounting and assume fresh independent candidates in stationary flight.

The uniform phase-pair law is invariant at meetings because for fixed $y$ the new position is a translated reflection of uniform $x$. Independent uniform internal phases remain uniform under rotation. A stationary physical-time sample weights this product law by flight duration and selects uniform age within that flight. At every fixed pair, negating all internal phases pairs flight lengths summing to $2T$. Thus the latest pair still has the uniform law, also for independent positive $T$ of finite mean. Its past positions follow by inversion. This preserves the RayFringe score distribution for independent candidates. Internal phases themselves can be biased by the wait.

For the earlier handoff, use the latest pair as a seed for a fresh controller under the same modular addition rule. This assumes a launch interface, stored history and no additional charge for waiting. The common order refers to roles at matched event indices. Sites need never meet simultaneously.

There is an inheritance obstruction. Fix a parent pair and vary only its internal phases. The entire role sequence and ordered position sequence stay fixed. Any handoff using only those sequences and independent randomness has the same offspring distribution in both cases. It cannot faithfully transmit two distinct phase patterns. To demonstrate inheritance of the richer pattern one would have to couple the timing back into offspring dynamics and show that distinct parental patterns persist after separation. A recurring role sequence alone does not establish that result.

## Verification

Lean checks nine algebraic steps including the first meeting inequalities, interval bounds, cancellation, periodic extraction and general finite coefficient uniqueness. The suspension, sampling and identification arguments above are written deductions. Python checks 48 rational examples with supplied roots and two repeated-rate controls. It does not fit unknown frequencies. No spontaneous origin of the controller or biological copying mechanism follows.

~~~sh
python3 -B check_ray_encounter.py
file="$PWD/RayEncounter.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
