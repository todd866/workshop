# When does a shared clock win a mechanical contest?

[Work ceiling](CLOCK_RAY_HOIST.md) · [Phase dynamics](CLOCK_RAY_MARCH.md) · [Lean](RayLaunch.lean) · [Exact checks](check_ray_launch.py) · [Rotor simulation](clock_ray_launch.cpp) · [Index](README.md)

Two rings compete to lift one finite load. Each ring has four sites with four rotors apiece. All 32 rotors start at rest. The rings have equal stored energy, and nobody earns credit for keeping time. The only outcome is how much work each contributes before the load fills.

**Changing only the capacity changes the winning group size.** For the model and resource range below, the best allocation against every rival is unique up to permutations, except at two ties.

| Capacity $W$ in model energy units | Sites starting the lift together in the winning group | Initial strokes, in any order |
|---|---:|---|
| $0<W<W_{23}$ | 2 | 0.85, 0.85, 0.05, 0.05 |
| $W_{23}<W<W_{34}$ | 3 | $7/12,7/12,7/12,1/20$ |
| $W_{34}<W\le 4.375$ | 4 | 0.45, 0.45, 0.45, 0.45 |

The switches occur at $2.77757738<W_{23}<2.77757739$ and $2.89911270<W_{34}<2.89911272$. The neighbouring allocations tie at each switch. The optimisation covers continuous initial strokes within the stated budget. No list of admissible group sizes is fed to the rotors.

Small loads let a few early starters finish before their rivals engage. Large loads favour a common start. At that common start the winning speed pattern from [RayHoist](CLOCK_RAY_HOIST.md) arises from positions and stored energy. An internal indication of elapsed change then advances at the same rate across all four sites, even with eight independent rotor frequencies.

**There is a local trap.** At every positive capacity in the table, sufficiently small feasible changes to the fully synchronous allocation lose against it. The two-site winner at low capacity requires a finite departure from synchrony.

## What is built in?

The previous race assigned the starting velocities. Here a finite preloaded source acts through two differential shafts at each site. We also give the load slack so that the rotors can accelerate before they start lifting. The construction keeps the alternating gear, adjacent sliders, outgoing lines and pairwise load of the previous model. The source gearing and slack are new assumptions. The unmodified load cannot supply its own starting energy.

Physical time is used in the equations. No outside timing signal triggers a contact. The populations are prepared with the specified initial strokes. We derive how they perform, without a law for how winning populations reproduce or learn those strokes.

## A source that generates the speed order

Use unwrapped angles $\theta_1,\ldots,\theta_4$ at each site, all with inertia 4. Suppress the site index. Define

$$p=\theta_1-\theta_2+\theta_3-\theta_4,\quad
u=(\theta_1-\theta_3)/2,\quad v=(\theta_2-\theta_4)/2.$$

Subtract the common mean and the alternating component $(1,-1,1,-1)p/4$. The remaining angles are $(u,v,-u,-v)$. Take $A=\max(|u|,|v|)$ and $B=\min(|u|,|v|)$, with $A>B>0$ initially. Either pair can be outside and either orientation is allowed.

Put weights $b$ on the two same-parity pairs and $c=(a-b)/2$ on the four cross pairs. Use either $a=3,b=1$ at all sites or $a_i^2=9-i/10,\ b_i^2=1+i/10$ at sites $i=1,\ldots,4$, with positive square roots. Both give $a^2+b^2=10$ and $b\ge c$. Write $X=\sum_{j<l}w_{jl}|\theta_j-\theta_l|$ for the raw differential stroke. Its value on the remaining angles is

$$Y=2(aA+bB).$$

The same quantity can be built from only the two shafts. Their force law treats the larger displacement as the outer one. Indeed the four cross differences on the projected angles have absolute sum $4A$. With the alternating component restored this sum is still $4A$ whenever $A-B>|p|/2$. In general $0\le X-Y\le 2c|p|$ by convexity, symmetry in $p$ and the triangle inequality.

Use $k=1/20$ and $H=5/(2k)=50$. With $[x]_+=\max(0,x)$ the additional potential for both rings is

$$\sum_i k[H-Y_i]_+ + \min\left(W,\sum_i[X_i-H]_+\right).$$

The first term pays for launch. The second stores work. Velocities continue across potential corners. The examples cross them transversely. No pawl locks the load on reversal. Each ring separately has initial strokes $y_i=Y_i(0)\in[1/20,17/20]$ with $\sum y_i=9/5$, hence initial source energy $10-9k/5$. Give both rings the same initial collective angles, so their slider energies agree too.

During launch the pair accelerations in magnitude are $ka/4,kb/4$. This follows from the source potential and the pair kinetic energy $4(\dot A^2+\dot B^2)$. Thus the larger pair stays outside. The equations give

$$Y_i(t)=y_i+5kt^2/2,\qquad A-B=(A-B)_0+c(Y_i-y_i)/10.$$

There is no need to test which site should switch next. As shown below, $0\le p_i\le\pi$. If $X_i\ge H$, then $Y_i\ge H-2c\pi$. At this stroke the gap bound above exceeds $\pi/2$ since $c>0.8,\ c\le1,\ H\ge50$ and $y_i<1$. Thus $X_i=Y_i$ before the load can engage. This argument up to the first possible contact avoids assuming the reduction through that contact. Throughout the forward lift the gap increases further. The source falls to zero precisely as the raw load engages.

At that point the speed magnitudes are $a k\tau_i/4$ and $b k\tau_i/4$ in opposite pairs, where

$$\tau_i=\sqrt{1-2ky_i/5}/k.$$

Each site has produced a balanced rank ordering. For unit tensions these are the complementary ranks required by RayHoist. For the weighted case start with all six tensions $c$ and add $b-c$ to each of the two disjoint same-parity pairs. The maximum sum of their rank spans is 4. The nested ordering achieves it, so the same rank-norm argument gives a maximal coefficient vector of squared norm $2(a^2+b^2)=20$. The sign and identity of the outside pair come from the initial positions. If all projected displacements vanish, the symmetric rest state can persist at the force cusp.

## What happens to the collective phase?

The source is independent of $p_i$. The loaded branch is independent of it wherever the gap above holds. The gears therefore obey the autonomous [RayMarch equations](CLOCK_RAY_MARCH.md), with slider potential $\sum_{i\sim j}(1/2-(\cos p_i+\cos p_j)^2/8)$ and outgoing power $2\sum_i\dot p_i^2$. For $z_i=\pi/2-p_i$, both $z_i$ and $z_i+\dot z_i$ stay in $[-\pi/2,\pi/2]$ by the signed-box argument there. This proves the bound used for contact. Positive displacements from neutral can spread from one site. Negative ones give the opposite sign.

Even mixed initial signs can converge. Start with $z_i(0)=\eta d_i$, zero velocities and fixed $d$ of strictly positive mean. For all sufficiently small positive $\eta$ the positive sign wins. To see this, the derivative of the solution at $\eta=0$ satisfies $z''+2z'=(2I+\mathrm{Adj})z/4$ on the cycle. The constant eigenvector has eigenvalue 1 on the right. All other eigenvalues are smaller and nonnegative. The mean term therefore grows fastest, with a positive coefficient for the growing exponential. At some finite time every linearised displacement and velocity is positive. Smooth dependence then puts the nonlinear motion in the positive invariant region of RayMarch for small $\eta$. Reflection gives the negative case. No threshold for $\eta$ is inferred from the simulations.

The phase agreement and the speed ordering can thus coexist. The geared source deliberately separates them. **Changing the winning sign does not change the delivered work.** Competitive selection in this model acts on the spread in engagement times. The collective sign is a separate dynamical outcome. Outgoing radiation carries the unused slider energy away, and the full reversal would require corresponding incoming waves.

## Why the timing comparison is exact

At time $T$ before or at the stop an engaged site has supplied

$$L(\tau,T)=5\left[k\tau(T-\tau)-(T-\tau)^2/2\right].$$

Its remaining rate factor is $r=(1+k)\tau-T$. The two pair speeds are scaled by $r$ and the remaining kinetic energy is $5r^2/2$. Adding the lift gives exactly $5(k\tau)^2/2=k(H-y)$. An unengaged site has supplied zero. In the range used below, $T\le20.2$ and every engaged site still has $r>0$. After the stop, already engaged sites coast. Late sites finish discharging with no load if the cap has already been filled.

Equal source budgets mean equal sums of squared engagement times. Once all sites have engaged,

$$\sum_i L(\tau_i,T)-\sum_i L(\nu_i,T)=5(1+k)T\left(\sum_i\tau_i-\sum_i\nu_i\right).$$

At fixed sum of squares the larger sum has the smaller total squared timing difference, by $\sum_{ij}(\tau_i-\tau_j)^2=2m\sum_i\tau_i^2-2(\sum_i\tau_i)^2$. [Lean checks the equivalence](RayLaunch.lean) for arbitrary finite equal-size populations. At $W=0.25$ the two early sites alone fill the load before the synchronous rival starts. Keeping both initial states and changing only $W$ to 4.375 gives the synchronous ring 50.7796% of the lift in the numerical check. At $W=2.84$ the three-site allocation supplies 50.2539% against the two-site allocation and 50.1645% against the four-site allocation.

The comparison also proves the local trap. Two synchronous copies require positive time after engagement to fill any positive capacity. By continuity a sufficiently close competitor has also fully engaged at the common stop, so every nonconstant perturbation loses.

## Why three candidate allocations suffice

For a trial time $T$ up to 20.2, temporarily ignore the stop. An active site's work as a function of $y$ is

$$5\left[(1+k)T\sqrt{400-8y}-(k+1/2)(400-8y)-T^2/2\right].$$

It is strictly concave and increasing on the active interval because $(1+k)T<(1+2k)\sqrt{400-8y}$. Below engagement it is zero. For positive output, giving more stroke to an active site at the expense of an inactive one improves performance until the active site is capped or the inactive one reaches its minimum. One active site cannot beat two at the upper bound. At least two are needed for an optimum. For two or more active sites the fixed total lets all inactive sites drop to the minimum without exceeding total active capacity. Strict concavity then forces equal active strokes. This gives $y=1/20+8/(5j)$ for $j=2,3,4$ active sites. Once every site is active the equal allocation is optimal.

For each pair $j<l$, when the larger group starts the smaller group is ahead. Until the minimum-stroke sites start, the larger group's advantage is a strictly concave quadratic in $T$, with leading coefficient $-5(l-j)/2$. It is positive at the end of that interval by the equal-budget comparison, since averaging into more sites increases the sum of the square roots. There is exactly one crossing in the interval. The rational enclosures below order the adjacent crossings, so the upper envelope runs through all three groups.

Let $M(T)$ be this maximum single-ring output. At the time $2M(T)=W$ the maximising allocation has contributed half the load. Any different allocation with strictly smaller output at that time delays the actual stop, giving the maximiser strictly more than half. This works even against a rival that starts earlier, since work is nondecreasing and the leading ring alone can fill any capacity in the stated range by 20.2. At a switch both maximisers tie each other and defeat any nonmaximiser.

## A common rate with independent motion

Once the common load is full and every site has engaged, the unwrapped stroke $Y_i/5$ advances at rate $r_i$ for sites engaged before the stop. Thus the rate difference for sites $i,j$ is $(1+k)(\tau_i-\tau_j)$. The same quantity that determines who wins the fully engaged contest controls subsequent drift. When all four sites start together, their strokes agree and stay equal. A pointer driven by each such stroke can mark repeated turns. The pointer and its units are optional readouts. No irreversible counter or origin of physical time follows.

With the weighted tensions the common factor $r/4$ multiplies four different pairs of speeds. For a synchronised ring that engaged before the stop, the eight positive magnitudes are rationally independent. After multiplying $a_i,b_i$ by 10, the square-free parts of their squares are $890,110,55,30,870,130,215,35$. Square roots of distinct square-free integers are independent over the rationals, as seen by independently changing the signs of the prime square roots in the multiquadratic field and projecting onto the distinct sign characters. Thus the eight internal pair angles have an eight-dimensional orbit closure while the stroke readings coincide. The internal angles and the unwrapped strokes are different coordinates. The unit-tension version has only one independent frequency for the same common start and gives exactly the same work.

## Reproduction and limits

[RayLaunch.lean](RayLaunch.lean) verifies 22 results, including scalar contact and energy identities, finite-population timing and drift comparisons and the active-branch tangent bound. The dynamics, global optimisation, crossing argument and frequency claim are written mathematics. [The rational check](check_ray_launch.py) encloses the adjacent crossings with integer square roots and checks the square-free parts. [The simulation](clock_ray_launch.cpp) integrates all individual angles and velocities, detects events by position and compares with the formulas. It tests both signs, two tension patterns, two source strengths and two integration steps. It also races each predicted winner against both alternatives at capacities 2.7, 2.84 and 3.0. These are synthetic mechanical tests.

~~~sh
lake env lean -j1 -DwarningAsError=true RayLaunch.lean
python3 -B check_ray_launch.py
g++ -std=c++17 -O2 -Wall -Wextra -Werror clock_ray_launch.cpp -o launch
./launch
~~~

Use Lean 4.36.0 with Mathlib, Python 3.10 or newer and C++17 with assertions enabled. This result depends on the architecture of the source, the allowed stroke interval and the load. It does not establish spontaneous evolution of that architecture, autonomous reproduction or a general preference for high-dimensional motion.
