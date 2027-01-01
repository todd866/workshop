# Can a collective phase spread without anyone scheduling the contacts?

[Switched contacts](CLOCK_RAY_SPLIT.md) · [Outgoing waves](CLOCK_RAY_CHOIR.md) · [Lean steps](RayMarch.lean) · [Reproduction code](clock_ray_march.py) · [Index](README.md)

Put populations around a ring. Give one population a small lead in one of two collective phase patterns. Every connection stays in place. In the model below, the pattern reaches every population while the individual rotors can all keep different rates.

**Two equally strong opposite founders divide the ring by distance.** An exactly equidistant population stays undecided. An arbitrarily small increase in one founder's initial displacement settles the tie in its favour. The time to register that choice grows logarithmically as the advantage shrinks.

Each population inherits a choice of relation. The mechanics that support both choices are supplied. This variation replaces the switched three-way contact of RaySplit with permanent pairwise sliders and a direct local gear for the collective angle. It is a different mechanical system.

## What competition costs

On a ring of 12 populations take two nonadjacent founders. The initial spring energy is 5.875 in each example and the collective velocities start at zero. The following are limiting values from the equations.

| Founder signs | Separation in edges | Undecided sites | Elastic energy left | Energy sent into the lines |
|---|---:|---:|---:|---:|
| Same | 5 or 6 | 0 | 0 | 5.875 |
| Opposite | 5 | 0 | 1 | 4.875 |
| Opposite | 6 | 2 | 1.5 | 4.375 |

The energy comes from preloaded springs throughout the ring. Compatible signs release more of it. The model supplies no machinery for spending that energy on growth. The energy also cannot distinguish diverse internal motion from identical rates at the same collective history. It gives no fitness advantage to diversity on its own.

## A mechanical model with no switching

There are $m\ge3$ sites on a labelled cycle. Site $i$ contains an even number $n\ge4$ of rotors, each of inertia $n$. A gear at each site presents the alternating sum $p_i=\sum_{j=1}^n(-1)^{j-1}\theta_{ij}$ to its two neighbours. This angle is insensitive to a common shift. Put $L=\pi/2$, $a_i=L-p_i$ and $x_i=\cos p_i=\sin a_i$.

Each neighbouring pair of unit tips pulls on its own horizontal massless slider via two zero-rest-length springs of stiffness $1/2$. Force balance places it at $(x_i+x_j)/2$. The resulting potential per edge is

$$U(x,y)=\frac12-\frac{(x+y)^2}{8}.$$

Each gear drives an initially quiet outgoing torsional line of impedance 2. A torque on $p_i$ acts with alternating signs on its rotors. Summing their accelerations gives unit effective inertia at the gear. With no incoming waves,

$$\ddot a_i+2\dot a_i=F_i(a)=\frac{\cos a_i}{4}(2\sin a_i+\sin a_{i-1}+\sin a_{i+1}),$$

$$\frac{d}{dt}\left(\frac12\sum_i\dot a_i^2+\sum_{i\sim j}U(x_i,x_j)\right)=-2\sum_i\dot a_i^2,$$

counting edges once. Physical time, the ring and the geared observable are inputs. The dynamics with the lines retained allow reversal by reversing the travelling waves. The initial absence of incoming waves supplies the asymmetry for local relaxation.

Every velocity perpendicular to the alternating vector is conserved within its population. The omitted kinetic energy is constant. For each chosen terminal sign, $n-1$ phase directions per site remain free. Distinct individual rates are possible even with every gear initially still. Extra integer relations can limit exploration of those directions. As in [RayBraid](CLOCK_RAY_BRAID.md), generic free rates explore the corresponding phase tori. Only one binary choice per settled site is at issue here.

## Propagation from a small displacement

Start the gears at rest with all $a_i=0$ except one at $A=\pi/6$. The same argument works with two positive founders. If all are zero, they remain there. Reversing the signs gives the negative case.

Write $v_i=\dot a_i$. The region $0\le a_i\le L$, $0\le v_i\le L-a_i$ is invariant. Indeed $0\le F_i\le\cos a_i\le L-a_i$. At $v_i=0$ acceleration is nonnegative. On the upper face the derivative of $v_i+a_i$ is $F_i-v_i\le0$. Thus each angle increases weakly. The angles have limits and their velocities tend to zero, since the velocities are integrable with bounded derivative. A positive limiting angle below $L$ would have positive limiting force, which is impossible.

For an uncommitted site below $A$ with a neighbour already at least $A$, the force is at least $1/10$ since $\cos A>4/5$ and $\sin A=1/2$. In the next 12 time units it must cross $A$. Otherwise integration of $v'+2v\ge1/10$ would advance it by at least $(12-(1-e^{-24})/2)/20>A$. Induction along a shortest path proves recruitment. This comparison uses elapsed intervals only in the proof. No event updates the wiring.

In fact the first crossing time at distance $d$ from the nearest founder satisfies

$$\frac23 d\log 2\ \le T_d\le 12d.$$

For the lower bound put $q_i=a_i+v_i$. Then $a_i'=q_i-a_i$ and $q_i'=a_i+F_i-q_i$. A common upper envelope for both variables at site $i$ is $B_i=A\,2^{-d_i}e^{3t/2}$. At first contact from below, the neighbouring envelopes are at most $2B_i$. Thus $q_i'\le B_i+(2B_i+4B_i)/4-B_i=3B_i/2$ and on the other face $a_i'\le0$. Increase the initial envelope and exponent slightly for strict comparison and then take the limit. This bounds threshold crossings, without imposing a finite arrival time for infinitesimal influences.

Each initially neutral site in this one-sign case sends between $1/4$ and $3/4$ energy units down its own line. Integrate $2v_i^2=F_i v_i-(v_i^2/2)'$ from rest to rest. The force lies between $\sin a_i\cos a_i/2$ and $(1+\sin a_i)\cos a_i/2$, and $a_i$ goes from 0 to $L$.

## Two opposite founders

Set the two initial displacements to $A$ and $-A$. Reflection interchanging the founders followed by sign reversal preserves the initial state and equations. Uniqueness forces every midpoint site to stay at zero. Across the middle edge of an odd-length arc the two values are negatives of each other.

Work on the half nearer the positive founder. A midpoint contributes zero. A reflected neighbour across a middle edge contributes $-x_i$, leaving $x_i$ plus the other neighbour inside the force bracket. At most one neighbour can be such a mirror since $m\ge3$. The invariant region and the propagation proof still apply on this half, including the same time bounds for each site with a strict nearest founder. Reflect for the other half. In particular, an odd arc leaves one opposite-sign edge of energy $1/2$. An even arc leaves a zero between opposing signs, costing $3/8$ on each adjacent edge. All other edges relax to zero. Two nonadjacent founders initially reduce the all-neutral energy $m/2$ by $1/16$ each, giving the table.

## How long can a near tie last?

Increase only the positive founder to $A+\delta$ with $0<\delta\le1/10$. Consider a former midpoint at distance $d$. Write $T$ for its first crossing of $A$. With natural logarithms, define

$$c_d=\frac{e^{-1}144^{-d}}{(2d)!},\qquad \lambda=\sqrt{5/4}-1.$$

Then

$$\log(A/\delta)\le T\le 1+\lambda^{-1}\log\!\left(\frac{2A}{c_d\delta}\right).$$

Here is the comparison argument. In the $(a,q)$ equations above let $H_i=a_i+F_i$. On the signed cube $[-L,L]^m$, all partial derivatives of $H_i$ are nonnegative. The neighbour entries are $\cos a_i\cos a_j/4$. The diagonal is $1+ (2\cos^2 a_i-x_i(2x_i+x_{i-1}+x_{i+1}))/4\ge0$. Each row sums to at most 2 by $\cos(a_i+a_j)\le1$ and $\cos(2a_i)\le1$. Hence the box with $a,q$ both in this cube is invariant by comparison with its two constant corners. Solutions preserve order by first contact, or by integrating the nonnegative off-diagonal linear system for differences. The perturbation in either variable lies between zero and $\delta e^t$ by the row bound. At the midpoint the original angle is zero, giving the lower time bound and $T>1$.

During the first unit of time, $|a|\le L-(L-\pi/4)e^{-t}$ by the $a$ equation, since the initial magnitudes are at most $\pi/4$. Thus every cosine is at least $\sin(\pi/(4e))\ge1/(2e)>1/6$, also on segments between the two solutions. Each neighbour derivative is at least $1/144$. Multiply both perturbations by $e^t$ to remove their negative diagonal terms. The rescaled angle difference at the founder is at least $\delta$. Each edge integrates that lower bound once into the next rescaled $q$ with coefficient $1/144$ and once more into the next rescaled angle with coefficient 1. Along a shortest path this yields $a(1)\ge c_d\delta$ at the midpoint.

At that site the neighbours' sines sum to at least zero by order comparison with the antisymmetric solution. Consequently $v\ge0$ and until crossing, $F\ge a/4$ since $\cos a\ge4/5$ and $\sin a\ge4a/5$. The linear comparison $a''+2a'\ge a/4$ gives $a(t)\ge c_d\delta e^{\lambda(t-1)}/2$ for $1\le t\le T$ by the two real roots and nonnegative initial velocity. This proves the upper bound. The same self-force ensures convergence to $L$. Increasing the magnitude of the negative founder instead reverses the conclusion. This argument concerns the former midpoint sites and makes no assignment for every unequal two-founder contest.

For the eight-site ring with opposite founders four edges apart, the simulation gives the following first crossings, rounded up to the next simulation sample.

| Extra angle in radians | Midpoint time |
|---:|---:|
| 0 | Never, by symmetry |
| 0.01 | 27.96 |
| 0.0001 | 48.40 |
| 0.000001 | 68.88 |
| 0.00000001 | 89.36 |
| 0.0000000001 | 109.88 |

The logarithmic order is derived. The observed increment of roughly 20.5 per factor of 100 is numerical.

## How many persistent arrangements are possible?

The only local minima of the reduced potential are sign strings in which each site agrees with at least one neighbour. To see why, any interior $x_i$ gives a strictly concave quadratic when that one coordinate varies. At a corner $s_i=\pm1$ an isolated sign can lower the potential by moving inward, since both adjacent sums were zero.

Conversely set $x_i=s_i(1-b_i)$ for small $0\le b_i<1$. The linear change in energy is $\sum_i b_i(2+s_i s_{i-1}+s_i s_{i+1})/4$. With at least one matching neighbour this is at least $\sum_i b_i/2$. The negative quadratic correction has magnitude at most $\sum_i b_i^2/2$. Thus these are strict minima in the gear angles, with positive definite Hessian since $b_i$ is quadratic to leading order in angular displacement. Damping makes them locally attracting in the reduced system. The exact undecided midpoints above lack this protection.

The number of labelled minima is

$$2\sum_{\substack{0\le k\le m/2\\ k\ {\rm even}}}\frac{m}{m-k}\binom{m-k}{k}.$$

The sign changes occupy $k$ nonadjacent edges, and closing the ring requires even $k$. For $k>0$ mark one change, choose its position in $m$ ways, and compose the cyclic distances into $k$ parts at least 2. This gives $m\binom{m-k-1}{k-1}/k$ after removing the mark. Include the empty choice and either initial sign. A ring of 64 populations has **23,725,150,497,406** such patterns. This counts possible minima, without assuming equal basin sizes or access to all of them from two founders.

## Scope and verification

[RayMarch.lean](RayMarch.lean) checks 24 steps, including spring elimination, scalar bounds for the invariant region and propagation, the graph induction given the local crossing rule, wall prices, variations and arithmetic in the delay bounds. The mechanical reduction, differential comparisons, convergence, stability and counting argument are written proofs. No theorem here derives the gear, the choice of readout, an arrow of time or the evolutionary selection of a clock.

[The experiment](clock_ray_march.py) enumerates all sign strings for sizes 3 through 14 and checks the formula. It integrates 80 ring cases for sizes 3 through 12 with energy errors below $8\times10^{-8}$, repeats the table at a smaller step and checks the near ties. Separate integrations of the individual geared rotors at 4, 8 and 16 rotors per site on seven sites agreed with the reduced trajectory at time 24 to within $10^{-9}$ in the checked angles and free velocities.

Run in a Lean 4.36.0 Mathlib project with Python 3.10 or newer and assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RayMarch.lean
python3 -B clock_ray_march.py
~~~
