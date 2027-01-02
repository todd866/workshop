# Can gravity make the selected action universal?

[Lean](ActionBand.lean) · [Pair budget](ACTION_BUDGET.md)

**The same mode can keep its preferred action across gravitational redshifts. Two different modes at the same location can pay a strict price for sharing one action.** The distinction matters for proposals to obtain a universal quantum scale from the thermodynamics of recording.

## One mode, many static observers

Assume a static region with positive lapse $N$, observers at rest and a mode with phase $\Omega t$ in static time. Since $d\tau=N\,dt$, its local angular frequency is $\Omega/N$. At [Tolman equilibrium](https://arxiv.org/abs/1805.05583), $NT$ is constant. If the reset cost is proportional to temperature, write its local value as $L/N$. Then the preferred action ratio is $(L/N)/(\Omega/N)=L/\Omega$.

Take the same conserved energy allowance expressed locally as $B/N$. The entire contest is unchanged. In [ActionBudget](ActionBudget.lean) each aligned equal pair at action $J$ has trial energy $E=2\Omega J$, pays $L$ from the useful port, and earns $S=n\max(0,1-L/E)$ for $n$ trials costing at most $B$. Theorems `redshift` and `affordable` preserve the score and every feasible integer count under the common rescaling. Holding a local battery fixed instead can change the count. These are conditional identities. There is no extension to zero lapse, moving observers or arbitrary radiation fields here.

## Many modes, one observer

Give each mode its own allowance $B>0$ and the same reset price $L>0$. Each assay uses two aligned copies of its own mode. Ask how well one inherited action $J>0$ can serve every assay. We compare the worst score to the continuous benchmark $B/(4L)$. This is a robustness criterion imposed for the comparison. No dynamics forcing the population to share one action is assumed.

For funded trials at frequency $\omega$, the exact yield is

$$\frac{4LS}{B}=\frac{nE}{B}\left[1-\left(1-\frac{L/\omega}{J}\right)^2\right].$$

For endpoint preferences $0<a\le b$, set $d=(b-a)/(b+a)$. To achieve at least $1-d^2$ in both assays, both absolute errors must be at most $d$. Their constraints give $J\le a/(1-d)$ and $J\ge b/(1+d)$. Both endpoints equal $(a+b)/2$. Even that choice cannot exceed the target, since the absolute errors there equal $d$. Intermediate preferences have no larger error, though unused budget can still reduce yield.

Thus for frequency ratio $r\ge1$ the best common relative yield is bounded by

$$1-d^2=\frac{4r}{(1+r)^2}.$$

The bound is attained when the midpoint exhausts both budgets in whole trials. Otherwise it is an upper bound. For an unbounded frequency ratio the guarantee tends to zero. At finite budgets even the separate optima can fall below the continuous benchmark.

| $B=6$, $L=1$ | Independent action | Common action | Common trials | Common score |
|---|---:|---:|---:|---:|
| Frequency 1 | 1 | 3/4 | 4 | 4/3 |
| Frequency 2 | 1/2 | 3/4 | 2 | 4/3 |

Both separate optima earn $3/2$. Sharing costs exactly one ninth of the worst-case yield. Lean checks the score identity, interval comparison, necessary condition with integer counts, unique candidate at the threshold and the example scores. The ratio rewrite and conclusion combining them are written arguments.

## Quantum comparison

In the [quantum harmonic oscillator](https://www.physics.umd.edu/courses/Phys798C/AnlageSpring24/Harmonic%20Oscillator%20Coherent%20States.pdf) the adjacent energy gap divided by angular frequency is $\hbar$. Here $J$ is a freely variable classical action. A common optimum for a whole band would require a reset price proportional to each mode's frequency in the full-spend regime. Using the quantum gap to set that price would assume the scale being sought. A different route would have to explain why sharing recovers enough resources to pay the explicit loss. Neither a quantum spectrum nor the metric is derived.

From the Workshop root with Mathlib built, use an isolated temporary directory

~~~sh
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Band}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionBudget.olean ActionBudget.lean; lean -j1 -DwarningAsError=true ActionBand.lean' _ "$d"
~~~
