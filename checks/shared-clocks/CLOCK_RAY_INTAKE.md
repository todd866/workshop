# Can a shared phase spread from random angles and velocities?

[Earlier transfer](CLOCK_RAY_REMOUNT.md) · [Mechanics](CLOCK_RAY_BRAID.md) · [Resource boards](CLOCK_RAY_YIELD.md) · [Lean](RayIntake.lean) · [Checks](check_ray_intake.py) · [Index](README.md)

In the [earlier model](CLOCK_RAY_REMOUNT.md), six incoming rings arrived balanced at a chosen angle with their velocities already compatible. Here **every new rotor starts with an independent uniform angle and a random velocity**. A successful bid pays to attach weak springs, prepare the rings, engage the donor and separate the three resulting groups. No frequency catalogue or chosen donor sign is needed.

Under the conditions below, from one random starting batch with a one-time supply of 146 work units, the chance of a lineage continuing indefinitely exceeds **0.36%**. This is a conservative lower bound in a mathematical branching model. From a mature plus group with suitable rates the bound is 10%. Minus groups die out almost surely even when their rates make them unusually good at obtaining resources.

The physical parts, attachment rules, energy sources and sinks still come from the environment. The argument constructs the collective phase and transfers it to fresh moving parts. It does not construct the apparatus.

## Random input and local forces

One ring consists of four primary and four auxiliary unit-inertia rotors. Write $\theta_j,\psi_j$ for their angles, $\psi_0=0$ and

$$r_j=\psi_j-\psi_{j-1}-(-1)^{j-1}\theta_j,\qquad p=\psi_4.$$

The vector $y=Bq$ of four mismatches and one end angle per ring is the full-row-rank map of RayBraid. Let $G=BB^T$. On arrival all angles are independent uniform on the circle. All velocities are independent uniform on $[-\sqrt\kappa,\sqrt\kappa]$, independent of the angles, with $\kappa=1/8192$. New batches are independent of the past and drawn **after** a bid succeeds. This last condition matters for the selection bounds.

Attach temporary springs of potential $\kappa(1-\cos r_j)$ to every mismatch. For transfer, pair the six arrivals and add one spring of potential $\kappa(1+\cos(p-p'))$ per pair. For founding, take three singles with no end springs. Use outgoing wave lines of impedance $\sqrt\kappa$ at all five outputs per ring, with no incident waves. Thus the reduced motion for total temporary potential $V$ is

$$G^{-1}\ddot y=-\nabla V(y)-\sqrt\kappa\,\dot y.$$

The wave energy flux is $\sqrt\kappa\|\dot y\|^2$. The velocity projected onto $\ker B$ is conserved throughout. Its three free primary rates per ring have a joint density since the projection followed by taking those three coordinates is onto. They need no exact initial tuning. Fresh rings keep their own rates. Reassignment to a different slider does not change this projection.

## What the weak springs prepare

Almost surely the local mismatches approach zero, the reduced velocity approaches zero, and each pair of ends approaches opposite orientations. **The common direction remains uniform.** The preparation time is not bounded uniformly.

Here are details of the deterministic and probability arguments.

1. Reduced kinetic energy plus $V$ decreases with the stated outgoing flux. On the angle torus the reduced trajectory has compact closure. Every limit trajectory has constant energy and hence zero velocity, so its force vanishes. Quotient out the free common end rotation in each pair, or the free end angle of each single, retaining all velocities. The remaining critical configurations are isolated choices of zero or half a turn for each mismatch and pair difference. The limit set is connected by nested closures of connected trajectory tails. Thus the quotient approaches a single equilibrium.
2. At each critical state write $H$ for the Hessian in the unquotiented output angles. Its null directions are precisely the free end shifts. Off the minima it has a negative direction. The characteristic pencil is $z^2G^{-1}+z\sqrt\kappa I+H$. A nonzero imaginary root is impossible by taking the imaginary part of the complex quadratic form on a null vector. The zero modes are semisimple since a generalised eigenvector would require $Hu=-\sqrt\kappa v$ for some nonzero $v$ in the kernel of $H$, impossible on taking the inner product with $v$. Removing the shift directions therefore leaves a hyperbolic equilibrium. At a nonminimum the least eigenvalue of the real pencil is negative at zero and positive for large positive $z$, giving an unstable eigenvalue.
3. By the [stable manifold theorem](https://www.math.utah.edu/~feldman/ODE-slides/ODE-slides5v2024.pdf), the local stable set at any such saddle has lower dimension. Its preimages under integer times of the smooth flow form a countable null cover of states converging to the saddle. The projected initial distribution has a density. A perfectly balanced but unstable stationary input is an exception to deterministic convergence to the minimum.
4. Stop preparation when the mismatches, reduced speeds and pair errors are sufficiently small, using a rule invariant under independent common shifts of the two end angles in each pair. Such shifts lift to translations of the original angles preserving all mismatches. The initial law and dynamics share this symmetry. Thus the first end angle of each stopped pair is uniform and independent across pairs, even when all pairs wait for one common stopping condition. Founding ends are independently uniform by the same argument. One can use a small sublevel of the reduced energy that includes the temporary potentials. The paired minimum has opposite ends, with neither end prescribed.

## Founding and transmission

For founding, strengthen the local springs to unit stiffness, switch to unit output impedance and attach one RayBraid slider. Its potential is $U(S)=(9-S^2)/8$ where $S$ is the sum of the three end cosines. Use $\epsilon=1/1024$. Make the sum of local potential at unit stiffness and transverse kinetic energy at most $\epsilon$ before switching. If all three cosines exceed $1/2$, then $S>3/2$ and reduced energy is below one. This event has probability $1/27$. RayBraid gives convergence to the plus relation. The reflected event gives minus with the same probability. The startup work is at most $128(24\kappa+\epsilon+9/8)<146$ in load units. Only the stated favourable subset is counted toward the survival bound.

For a successful bid, attach the three incoming pairs to the three donor rings, one pair per donor ring. Use a mechanical acceptance window. If the first end of **any** pair is within $\pi/200$ of either horizontal direction, the transfer fails and the whole group leaves competition. This is a supplied threshold on absolute lever arm, identical for both signs. The pass probability is $(99/100)^3$, between 0.97 and 0.98. Losing the donor on rejection is part of the life cycle. Removing this loss would require revisiting the extinction argument.

For exact opposite ends the signed sum at attachment is one in the donor orientation. Reduced energy starts at one for a settled donor. The two fresh ends feel nonzero torques of magnitude $|\sin p|/4$ away from the horizontal. Every positive initial interval dissipates energy. The contact therefore enters the correct strict basin of energy below one. Exactly horizontal opposite ends can stay at rest in the reduced coordinates forever.

For accepted directions the ideal starting set is compact, and at any fixed positive time its image lies strictly inside the correct basin by the preceding argument. Continuous dependence gives a common positive tolerance for the donor, local mismatches, pair errors and reduced velocities. Wait until these tolerances and the work bounds below hold. After all contacts relax to energy at most $\epsilon$, separate the original donor and two groups made entirely of recipients, taking one ring per contact in each new group. [RayRemount](CLOCK_RAY_REMOUNT.md) bounds the total reattachment potential by $9\epsilon/2$ and puts each group in the correct basin. Let each mature before competing. All waits are almost surely finite. No common update frequency is used.

## Can the bid cover preparation?

Use the RayYield boards and the same conversion of 128 load units per mechanical unit. Only a single side may pay. A full bid supplies $387<L<388$. Other bids supply at most $L-3(3.5)<377.5$ because of the three-by-three XOR geometry. No pooling, credit from detached springs or partial transfers are allowed.

| Expense | Upper bound in mechanical units |
|---|---:|
| 24 weak mismatch springs and three opposite-end springs | $54\kappa$ |
| Strengthening local springs after preparation | $\epsilon$ |
| Three donor attachments | $3(1+\epsilon)$ |
| Three regrouped sliders | $9\epsilon/2$ |

For a mature donor each signed tip cosine is in $[1-2\epsilon,1]$. Make each incoming cosine sum at most $\epsilon$ in absolute value. The resulting slider potential lies in $[1-\epsilon,1+\epsilon]$. The entire bill is at most 386 load units. Even the three donor attachments alone cost at least $128(3-3\epsilon)>377.5$. Thus the original access test still separates funded and unfunded transfers. A rejected batch can consume the pilot work. Its unused allocation is lost.

The model charges changes in spring potential. Rotor fabrication, initial kinetic energy, attaching ideal outgoing lines, monitoring readiness and operating the switches are supplied separately. Weak springs buy a smaller work bill at the expense of elapsed preparation time. Scaling time by $\sqrt\kappa$ gives the unit-coefficient pilot equations for the stated input velocities. No bound here pays for waiting or for attrition while preparing.

## Why rare rates do not decide the result

Each mature group receives at most two attempts at independent local exponential waiting times of rate $\lambda$. Stop at the first funded bid. A successful transfer replaces the group with three active groups including the donor. With no success the group leaves. The domain has unlimited independent supplies and room. No adversarial competition for the same site is included.

For almost every new set of nine free rates there is no nonzero integer relation. The [RayRemount sampling argument](CLOCK_RAY_REMOUNT.md) then gives access approaching $25/108$ for plus and $415/3456$ for minus as $\lambda$ decreases. Here the rates are continuous, so uniformity over all groups cannot simply be assumed.

To obtain a common operating regime, approximate the two board indicators above and below by continuous functions on the nine-angle torus, leaving an arbitrarily small integrated margin. The finite union of sign boundaries has measure zero. Include a small boundary band to cover a sufficiently mature group's bounded phase error. Approximate the continuous functions uniformly by finite trigonometric polynomials. For each nonconstant harmonic used, the random angular frequency $\omega$ has no atom at zero. Choose a common positive cutoff so the probability that **any** of those finitely many frequencies lies below it in absolute value is at most $1/1000$. Call these rates exceptional. Outside that set all nonconstant multipliers $\lambda/(\lambda-i\omega)$ are uniformly small at sufficiently low positive arrival rate. The approximation margins, maturity tolerance and then rate can therefore give error at most $1/200$ on either sign, uniformly in the starting free angles. This remains true after a failed reading. No rate test is installed in the group.

The original donor retains its rates. Each prospective new group uses three independent fresh rings and has the same marginal rate distribution as a founding group before applying the lever-arm test. For counting, assign the two prospective groups even on rejected batches. The bounds below require neither independence of these two exceptional events nor independence from the lever test. The fresh batch must be independent of the bid.

**Plus.** Outside the exceptional set the chance of funding in two attempts exceeds 0.39. Given funding, a union bound puts the chance of acceptance with both new groups ordinary above $0.97-2/1000$, hence above 0.96. All three groups are then ordinary. This dominates an independent zero-or-three branching process with success probability 0.37 by conditional thinning using fresh randomness at each group. Its extinction map $g(x)=0.63+0.37x^3$ preserves $[0,0.9]$. Iteration from zero bounds extinction through every finite generation, so survival has probability at least 0.1. The unconditional lower bound from one subsidised random founding attempt is therefore

$$\left(\frac1{27}-\frac1{1000}\right)\frac1{10} > 0.0036.$$

**Minus.** Give ordinary parents weight one and exceptional parents weight 200. The two prospective new groups have total expected weight at most $2+398/1000$ conditional on funding. Ordinary minus parents obtain funding with probability below $1/4$, so expected outgoing weight is at most $(1+2.398)/4$. Even if an exceptional parent always wins a bid, it continues only on acceptance. Its expected outgoing weight is at most $0.98(200)+2.398$. Both bounds are at most $199/200$ of the original weight. Expected weight decays geometrically and bounds the probability of any surviving group. This proves extinction from any finite initial minus population.

These results concern persistence across generations. Each ancestor also needs at least one independent exponential wait. The probability of reaching depth $n$ by time $t$ is bounded by $3^n(\lambda t)^n/n!$, so infinite depth cannot accumulate at a finite time. No numerical rate cutoff or typical survival frequency is claimed.

## Verification

[Lean](RayIntake.lean) checks 17 algebraic steps including work bounds, aperture and arrival inequalities, the branching barrier and the weighted contraction. Convergence of the damped system, symmetry at stopping, uniform sampling outside a small exceptional set and the branching comparison are written mathematics.

[Python](check_ray_intake.py) uses [RayBraid](clock_ray_braid.py) and [RayRemount](check_ray_remount.py). It integrates full rotor motion from random inputs, with wave forces reduced to damping. It tests successful transfers conditional on funding. At steps 0.04 and 0.02 it scans seeds from zero until both conventions have passed. Seeds 8, 10, 12 and 13 met the founding test and completed two transfers each, using a fresh recipient group as the second donor. The largest transfer cost upper estimate was below 384.53 units and the largest pilot energy residual below $7\times10^{-9}$ mechanical units. The fixed pilot duration 64 in scaled time corresponds to about 5,793 physical model time units. These runs do not estimate survival or certify uniform timing tolerances.

~~~sh
python3 -B check_ray_intake.py
file="$PWD/RayIntake.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
