# Can different initial speeds support a shared clock indefinitely?

[Steady loads](CLOCK_RAY_RESERVE.md) · [Quartets](CLOCK_RAY_QUARTET.md) · [Lean](RayTether.lean) · [Checks](check_ray_tether.py) · [Index](README.md)

**A finite tree can acquire one mean rotation rate from arbitrary phases without a leader or an assigned meeting schedule.** Neighbours engage a spring when their collective phases first coincide. Later joins preserve service on earlier links. A link left free eventually runs out of energy under the same load. The result assumes a narrow open set of initial speeds, a persistent latch and a powered readout.

## What changes at a meeting?

Site $i$ has an angle $\theta_i$ lifted to the real line, for example the signed sum of the four phases in RayQuartet. It has unit collective inertia. Start with an unlatched finite tree. Each edge is either equipped to latch or left free. At the first coincidence modulo $2\pi$, start its three loads with full stores in either case. On equipped edges also engage the potential

$$V_{ij}=\tfrac12(\theta_i-\theta_j-r_{ij})^2,\qquad r_{ij}=\theta_i-\theta_j\text{ at engagement}.$$

The spring tracks winding from that meeting. It starts at zero potential with zero impulse. Each active spring exerts opposite restoring forces on its endpoints. Tied meetings can all engage at once. Between joins the motion is Hamiltonian and reversible. The rule that an engaged spring stays engaged supplies memory and direction. Its creation and the cost of waiting are outside the mechanical proof.

Choose a reference $v$ in $[5/4,27/20]$ for analysis only. Set $\epsilon=1/128$. Require

$$\sum_i(\dot\theta_i(0)-v)^2\le\epsilon^2.$$

Assume disjoint nonempty connected subsets have distinct initial mean speeds. For independent continuous draws in a band of half-width $\epsilon/\sqrt N$ around $v$ this holds almost surely. This sufficient band shrinks with size. There is no large-population probability bound at fixed spread.

## Why local meetings suffice

The sum of squared speed deviations plus the sum of squared engaged spring extensions stays constant. On each edge the spring power cancels the potential derivative. At each join the new term is zero. Thus every speed is within $\epsilon$ of $v$ and every engaged extension has magnitude at most $\epsilon$ at all times.

Each connected engaged component conserves momentum between joins. Its mean speed equals the average of its members' original speeds by induction. During a period without further joins, every site tracks its component mean angle within a bounded offset, since every path is finite with bounded extensions. Two adjacent components with distinct means therefore accumulate unbounded relative angle if left apart. Continuity forces a coincidence in finite time. In a tree every remaining equipped edge joins distinct components. By finiteness all such edges engage. The same drift argument eventually starts every free edge.

With all edges equipped, the final rate is the average of the initial speeds. Each site crosses every successive whole turn since speeds are positive. Adjacent crossing times, paired using the integer winding offset, differ by at most $\epsilon/(v-\epsilon)$. The sites can count locally without consulting the analytical reference. Along a path this bound grows with distance. Instantaneous speeds may keep oscillating. A common mean rate does not imply equal phases or attraction to a single orbit.

## Why a later join cannot interrupt service

Use [the same three stores](CLOCK_RAY_RESERVE.md), each of capacity and demand $C=q=2/9$. Each edge has its own unit incident power. Sites are already driving their filters before the first meeting, with free uniform rotation extended into the past. The readout is one-way. No load torque acts on the springs.

Write $z_i$ for the exponential filter of $e^{i\theta_i}$ with mean lag $\tau=1/\sqrt8$. At any time $t$ compare it with $h_i=e^{i\theta_i(t)}/(1+i\tau v)$. A lag $s$ contributes angular error at most $\epsilon s$ by the speed bound, even across joins. Since chords are no longer than arcs, integration against the unit-mass exponential kernel gives $|z_i-h_i|\le\tau\epsilon$.

On an engaged edge $|h_i-h_j|\le\epsilon$. Hence $u=(z_i+z_j)/2$ differs from $h_i$ by at most $(\tau+1/2)\epsilon\le\epsilon$. Both norms are at most one. For each axis the power $2/3$ times the squared projection differs by at most $1/48$ using the looser vector bound $1/64$.

Take any service interval of duration $T$ and angular length $L$ at site $i$. Write $I$ for the reference port power integrated in angle over that arc. The actual energy received is at least $I/(v+\epsilon)-T/48$. Thus its debt increment is bounded by

$$qT-\int P\,dt\le\frac{Q L-I}{v+\epsilon},\qquad Q=(q+1/48)\frac{v+\epsilon}{v-\epsilon}.$$

The reference angular power has form $W(1+\cos(2\theta+\gamma))/3$, with $W=1/(1+v^2/8)\ge3Q$. At $W=3Q$ the deficit integrates to at most $Q$ over any arc by the sine antiderivative. Larger $W$ increases pointwise supply. Consequently every interval costs at most $Q/(v+\epsilon)=(q+1/48)/(v-\epsilon)<C$. This controls overflow as well as average demand. A store starting full cannot run dry.

For a free edge the final components drift through opposition repeatedly. Over the next three time units the relative angle moves by at most $6\epsilon$, so the reference average vector has norm at most $3\epsilon$ by the half-angle bound. Including filter error gives $|u|\le4\epsilon$. Over those three units total demand minus supply exceeds the combined capacity $3C$. At least one store fails. This also follows over a three-unit interval centred on opposition, where $|u|\le(3/2+\tau)\epsilon<3\epsilon$, the bound used in Lean.

## Who pays?

Give each of $m>1$ edges one controller. Maintaining its latch costs $c$ per unit time. A functioning edge contributes $B$ per unit time to a pool divided equally, with service ending permanently at first failure. For a group with equipped fraction $z$ and controller type $x\in\{0,1\}$, the preceding result gives the long-run payoff $Bz-cx$ up to a common positive baseline. Waiting times disappear in this average. Finite lifetimes can change the ranking.

When $B/m<c<B$, switching off saves more privately than the lost share of service while reducing group output. With equal group sizes, faithful type transmission and proportional reproduction with positive fitness, the one-generation change in equipped fraction has sign

$$\operatorname{Cov}(x,Bz-cx)=B\operatorname{Var}(z)-c\operatorname{Var}(x).$$

For a polymorphic population put $R=\operatorname{Var}(z)/\operatorname{Var}(x)$. Participation grows exactly when $BR>c$. Independent grouping gives $R=1/m$ and pure groups give $R=1$. The physical argument supplies the edge service difference. Pooling, reproduction and group composition are assumptions. Nothing here generates assortment automatically.

## Scope and checks

The initial graph, latch, operating band and power are provided. Equal mean speeds can defeat acquisition, as with two equal-speed sites at different phases. In the quartet interpretation one can use the collective angle and three other angles as independent coordinates and give the latter free dynamics. This retains three internal angles per site by construction. The model assumes continuous time and does not derive a thermodynamic arrow.

~~~sh
python3 -B check_ray_tether.py
file="$PWD/RayTether.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Fourteen Lean lemmas check local identities and scalar estimates including the debt bound. The forest dynamics, convolution, crossing argument and population covariance calculation are written proofs. Python checks all 120 combinatorial merge orders on a six-site tree, without claiming they are all dynamically reachable. A separate two-site calculation starts aligned at speeds 1.295 and 1.305 with identical filter states across treatments. The unlatched pair fails near time 101.18. At step 0.005 the latched pair reaches maximum debt about 0.15162 through time 620, below capacity 0.22222. These numerical traces use exact angular trajectories and approximate filter and store integration.
