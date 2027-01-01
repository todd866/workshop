# Can resource access pay for a shared phase to spread again?

[Phase restoration](CLOCK_RAY_BRAID.md) · [Access calculation](CLOCK_RAY_YIELD.md) · [Lean](RayRemount.lean) · [Checks](check_ray_remount.py) · [Index](README.md)

**A group of three rings can use one successful encounter to bring six new rings into its collective phase.** After separation there are three independent groups, including two with no original rings. Either new group can repeat the transfer. The resource pays to attach the springs that convey the phase. No controller reads which phase to send.

The two phase conventions use the same equipment and have the same transfer cost bounds. Their access to the next resource differs. With at most two independent opportunities per group and the assumptions below, one convention has at least a 15% chance of persisting indefinitely from a single mature group. The other dies out almost surely.

| Convention | Limiting access per opportunity | Limiting mean active groups in the next generation |
|---|---:|---:|
| Plus | $25/108$ | $4775/3888$ or about 1.228 |
| Minus | $415/3456$ | $2696255/3981312$ or about 0.677 |
| Independent phases, granted the same three outputs on success | $181/1024$ | $1013781/1048576$ or about 0.967 |

The third row is a generous control. The mechanism copies a collective sign and supplies no way to copy unrelated phases. Counts include the original group if it continues. This is a low-density branching calculation with a continuing supply of prepared rings. It gives no indefinite growth result on a finite substrate.

## Exchange and separation

Keep the dynamics of [RayBraid](CLOCK_RAY_BRAID.md). Each ring has four primary and four auxiliary rotors. A group of three rings shares a massless slider. The terminal potential in mechanical units is

$$U(S)=(9-S^2)/8,\qquad S=\sum_{i=1}^3\cos p_i,$$

where $p_i$ is the end angle of ring $i$. Its reduced energy $E$ adds the local mismatch potentials and the kinetic energy transverse to the free directions. End angles here are in radians. The signs plus and minus correspond to alternating primary phase sums zero and half a turn respectively. Each ring retains three free phase directions.

A mature donor has small $E$ with a definite sign of $S$. Each incoming ring has zero local mismatch and transverse velocity and terminal angle $\pi/2$. It is already moving along its own free directions. It comes without a slider. The supply pays for assembling those rings, their motion and preparation.

1. Disconnect the original slider. Attach three new sliders, each to one original and two fresh rings.
2. Let each contact relax until its reduced energy is at most $\epsilon=1/1024$. Wait for all three. With no incoming waves, earlier contacts stay below the bound.
3. Disconnect those sliders and regroup the nine rings into the original donor and two groups of fresh recipients, one recipient from each contact per new group. Attach one slider per group. Let each group mature independently.

During a switch the positions, velocities, local springs and individual wave lines stay with each ring. Only the terminal spring set changes. The ideal switch pays the full new terminal potential. Discard previous terminal energy into a separate sink with no credit. No angular impulse is applied. The switch, wiring, energy sensors and sinks are additional hardware. Their operating costs beyond the spring work are unpriced. The no-incoming-wave condition makes relaxation directional even though the extended rotor and line equations between switches are reversible.

## Why both new groups can do it again

For a perfectly settled donor, each crossed contact starts at $E=1$ with one signed end and two undecided ends. The RayBraid argument gives strict energy loss, entrance into $E<1$ with the original sign and convergence to that sign.

There is a **positive** donor tolerance $\eta\le\epsilon$ for this step. At a fixed positive time the ideal contact is strictly inside the sign basin. Continuous dependence gives an open neighbourhood of the reduced initial data with the same property. As donor energy tends to zero in either basin, each of its reduced ring states approaches the appropriate settled state, irrespective of the free phases or velocities. Taking a common neighbourhood for both signs and all three contacts gives the stated tolerance. This existence argument does not give a numerical value of $\eta$.

For separation, multiply all cosines by the donor sign. Each relaxed contact has signed sum $S>0$ with $U(S)\le\epsilon$, so $3-S\le2\epsilon$. Each tip therefore contributes at least $1-2\epsilon$. Every regrouped sum $T$ is at least $3-6\epsilon>1$. The sum of all three deficits $3-T$ is unchanged by regrouping. Since $U(T)\le3(3-T)/4$, the **total** reattachment potential is at most $9\epsilon/2$. A particular group can inherit a disproportionate share.

The other reduced energy terms are nonnegative and additive by ring. Indeed the local mismatch and end map is block diagonal by ring and the projection onto the free velocities does not depend on slider membership. Together these terms sum to at most $3\epsilon$ before regrouping. Each new group thus has $E\le 3\epsilon+9\epsilon/2<1$ and the correct sign. All three converge and reach any required positive maturity tolerance in finite time. This proves repeatability without setting any rotor back to its starting position. It does not imply that a new group is mature immediately after separation.

## Where the work comes from

As in [RayYield](CLOCK_RAY_YIELD.md), each group has three boards, each with two complementary sides. An encounter offers a separate load $387<L<388$ per side in the earlier load units. A side with $k$ active selectors has $L-3.5k$ available. Route at most one side's output to the attachment mechanism. Do not pool sides, save a failed bid, draw on free rotation or borrow from a later encounter. The loads and the routing rule are external premises.

A donor with signed tip $x\ge1-2\epsilon$ requires $1\le U(x)\le1+\epsilon/2$ to attach that tip to the two neutral recipients. Thus all three first attachments plus all three later attachments cost $W$ with

$$3\le W\le3+6\epsilon.$$

Choose 128 load units per mechanical energy unit. The full expense lies between 384 and 384.75 load units. If any side has $k=0$, its output covers the expense. Otherwise a three-by-three XOR board has at least three selectors on either side. With $r,c$ high row and column signals, its count is $r(3-c)+(3-r)c$. The best available output is then below $388-10.5=377.5$, insufficient even for the first attachments. This remains true for any conversion factor strictly between $377.5/3$ and $387/(3+6\epsilon)$.

The access rule of RayYield therefore follows here from paying the switching cost under a chosen conversion range. The old price 386 is unnecessary. The conversion and the decision to mount all three contacts together matter. Pooling failed bids or making sequential partial transfers changes the problem. A successful bid can reserve the upper bound and discard the residual. Conditional on success, both signs can use exactly the same protocol.

## Independent local encounters

The board wiring is unchanged. On each ring, one bank uses its first two primary half-circle signs and the next ring's first sign. The other uses its last two and the next ring's third. The sign is read against each rotor's local origin. All three rings have the same composite sign after settling. For generic limiting rates the three alternating sums are the only integer relations. RayYield then gives ring readiness $p=1/3$ or $1/6$ and group access $(12p-3p^2+p^3)/16$, yielding the first two entries of the table. Independent uniform phases give $p=1/4$.

Here a group may try **twice, stopping at first success**. The earlier two-compulsory-test experiment is a different use of the same board. A group failing twice ceases to compete. A success leaves three active groups. The external substrate must offer two opportunities, fresh neutral rings for each successful transfer and room for the descendants. There is no reward for synchronising or observing a given sign.

No common sampling pulse is needed. For example give each mature group its own independent exponential waiting times with rate $\lambda$ for each attempt. Failed readings leave the mechanical motion unchanged. The table gives the slow-encounter limit. The survival and extinction conclusions also hold at sufficiently small **positive** rates with the following conditions.

* Use a fixed finite catalogue of free rates with no extra integer relations in any final group. For instance, choose nine rationally independent rates for the first three primary positions of the three ring roles. Solve the alternating balance for each fourth rate and use the signed partial sums for the auxiliary rates. Give new rings the rates for their role. Temporary crossed triples can repeat rates because sign transfer concerns only transverse motion. Switches preserve the free velocities. The catalogue supplies compatible frequencies.
* On a settled group, a nonconstant Fourier character of the nine free phases has angular frequency $\omega\ne0$. Its multiplier after one wait is $\lambda/(\lambda-i\omega)$, tending to zero uniformly in the starting phases. Continuous functions follow by trigonometric approximation. The board boundaries are finite unions of half-circle boundaries with zero uniform measure. Continuous upper and lower bounds on their small neighbourhoods extend the conclusion to the board events. The finite catalogue allows a common sufficiently small rate.
* A sufficiently mature group's motion stays uniformly close to a balanced free motion from then on. In RayBraid coordinates the correction to free drift is $B^T(BB^T)^{-1}(y(t)-y(0))$. A small energy sublevel confines all reduced angles $y$ to one small chart about the settled point and shrinks to that point as the tolerance decreases. Thus the reading can differ only in the boundary neighbourhoods above. Decrease $\eta$ if necessary. After a failed reading the same bound applies to the next independent wait, even conditional on the first reading.

In particular choose tolerances and rates so each conditional success probability differs from its limiting value $P$ by at most $1/200$. No explicit finite waiting-time bound is claimed. The model uses physical time, random arrivals and an externally supplied two-attempt limit.

## Branching comparison

If the success probability is $P$ on both attempts the mean number of continuing groups is $3P(2-P)$. With conditional bounds, use the same increasing formula at the endpoints. The plus group's probability of at least one success is above $39/100$ even at the lower endpoint. For minus and the independent control the mean at the upper endpoint stays below one. Their expected counts decay geometrically, so their survival probabilities tend to zero. Even plus dies out with one opportunity per group at this accuracy.

Assume independent encounter randomness across descendants, no crowding, and fresh inputs as above. The plus process dominates a branching process giving three descendants with probability $39/100$ and zero otherwise. This follows by coupling each trial of the whole two-attempt cycle to a fresh uniform variable given the history. For the comparison process the probability of extinction by generation $n$ is the $n$-fold iterate from zero of $g(x)=0.61+0.39x^3$. This increasing map sends $17/20$ below itself. Thus survival through every generation has probability at least $3/20$. Successive generations need no synchronised starts. With bounded branching and independent exponential waits there is no infinite lineage in finite time. A union bound through depth $n$ by $3^n(\lambda t)^n/n!$ suffices for each finite $t$, using one mandatory wait per ancestor.

This is conditional propagation of an existing phase relationship through real motion in a mathematical model. The environment still supplies ready-made machines. In particular no oscillator here builds the gearing, decides how to arrange new contacts or derives the initial supply of usable energy.

## Checks

[Lean](RayRemount.lean) checks 18 steps including the aggregate defect estimate, cost bounds, finite board counts, branching arithmetic and the iterate barrier. The transfer dynamics, continuity, sampling limit and probabilistic comparison are written arguments.

[Python](check_ray_remount.py) uses the [RayBraid coordinates](clock_ray_braid.py) and integrates conditional on a paid transfer. It carries the positions and velocities of a recipient-only group into a second transfer without resets. For both signs at steps 0.04 and 0.02 the first contact's largest reduced energy at time 16 was about 0.001072, above $1/1024$. At 32 every tested contact met the cutoff. After a further 32 units of separate relaxation the largest collective phase error was below $2.3\times10^{-7}$. The largest error in initial reduced energy plus mounting work minus discarded energy, outgoing energy and final reduced energy was below $8.1\times10^{-8}$. These are finite checks using illustrative rates. They do not certify the uniform maturity tolerance, the arrival rates or a full population simulation.

~~~sh
python3 -B check_ray_remount.py
file="$PWD/RayRemount.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
