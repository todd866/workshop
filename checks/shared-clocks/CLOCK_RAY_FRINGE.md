# Can a receiver rank candidates without an external phase reference?

[Accumulated readings](CLOCK_RAY_METER.md) · [Ranking bound](CLOCK_RAY_RANKING.md) · [Control map](CLOCK_RAY_ISLAND.md) · [Lean](RayFringe.lean) · [Checks](check_ray_fringe.py) · [Index](README.md)

A receiver can compare each wave with a delayed copy of itself. In this model six such comparisons suffice for the earlier survival bound. Each candidate may have its own unknown constant phase offset. The selector never needs to estimate it.

## What enters the selector

Keep the paid search over two independent pools of 400 uniform candidate phase pairs. Each follows the RayIsland map on a circle of length 105. Over seven samples let the observed unit phasor be $u_j=\exp(2\pi i(x_j+r)/105)$, where $r$ is fixed during the observation. Rank by the smallest sum of difference-port powers $|u_{j+1}-u_j|^2/2$. Up to an irrelevant positive factor this is

$$C=\sum_{j=0}^5 H(a_j),\qquad H(a)=(105/\pi)^2\sin^2(\pi a/105),$$

where $a_j$ is the centred representative of $x_{j+1}-x_j$. This uses a one-sample delay and accumulation. A single difference comparison still fails by the modular linear obstruction. We assume unit amplitudes, comparable gain, histories available before the write and six comparisons plus delay and ranking within the 40-unit inspection fee. The control law retains its internal zero and the write still acts on the physical state. Offset invariance applies to the selector only. Time-varying drift is outside the result.

## Why a quiet signal cannot hide a large wrapped jump

Put $Q(x,y)=x^2+y^2-7xy/4$. On the centred interval,

$$\max(2/5,1-a^2/3300)a^2\le H(a)\le a^2.$$

For the lower bounds use $\sin t\ge2t/\pi$ and $\sin t\ge t-t^3/6$ on $[0,\pi/2]$, with $\pi^2<10$. For a freely lifted trajectory, increments satisfy the same linear recurrence as positions, with quadratic value $Q/4$. This follows by substituting $y=4(a-b)$ and $x=y-a$ for consecutive increments $a,b$.

We first justify using a lift. If $C\le133$, some disjoint consecutive pair of increments has combined cost at most $133/3$. Each square is then below 111, so both lower factors are at least $24/25$. For the intervening centred position $y$, the map implies $b-a+y/4$ is a multiple of 105. Its magnitude is below 105, so it vanishes. The inferred pair $(y-a,y)$ has quadratic value $4Q(a,b)\le450$. At this level all unwrapped positions have magnitude below 44 by the RayMeter guard. They give the actual centred trajectory in both directions, including the inferred previous position. All successive differences have square at most $16Q/15\le480$, so they too are unwrapped.

## Getting enough precision for selection

Write $S=\sum a_j^2$. Applying the six-term calculation in RayMeter to increments gives

$$LQ\le S\le UQ,\qquad L=5913/1920,\quad U=425/128.$$

For $C\le133$ the bound on increment squares gives $C\ge(17/20)S$, hence $Q\le51$. This improves the bound on each square to 55 and gives $C\ge(49/50)S$.

Every displacement relevant to the ranking theorem has $Q\le40$. It is already in the unwrapped region, so $C\le40U<133$. Any competitor beating that score therefore passes the same lift test.

The area calculation saves precision. In coordinates where $Q$ is squared radius, $S$ has eigenvalues $L,U$. Indeed the middle increment pair has norm squared $Q/4$ in the same metric, and its sum and difference diagonalise the six-term form. The area of $S\le v$ relative to the area of $Q\le1$ is $v/\sqrt{LU}$. Thus for a given displacement, the competing fraction is bounded by

$$\frac{\sqrt{U/L}}{49/50}\,h\,\frac{Q}{10}<\frac{27}{25}\,h\,\frac{Q}{10}$$

for positive $Q$, with zero fraction at the origin. Here $h$ is the uniform mass of $Q<10$. This bounds ties as well. It is precisely the condition used in [RayRanking](CLOCK_RAY_RANKING.md). Under the same resource and fresh-site assumptions, indefinite certified propagation has probability at least **3%** from a uniform founder in one stable region, or above **1 in 1,500** from the uniform torus with installed controllers and initial reserves.

## Verification

Lean checks the offset cancellation, sine inequalities, integer-wrap exclusion, quadratic recovery, bootstrap estimates and area ratio. The physical readout, lift argument, ellipse areas and use of the earlier branching bound are written. Python encloses the score at 11,025 phase pairs using rational inequalities. It counts only wins for which every rival's lower bound exceeds the chosen candidate's upper bound. Even after rounding those probabilities down, the 63-state fixed-orientation control admits a positive survival subsolution. This control is separate from the continuum argument.

~~~sh
python3 -B check_ray_fringe.py
file="$PWD/RayFringe.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
