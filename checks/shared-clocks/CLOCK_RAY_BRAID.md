# Can a whole population correct a phase relation while its members keep drifting?

[Neutral phase memory](CLOCK_RAY_IMPRINT.md) · [Outgoing waves](CLOCK_RAY_CHOIR.md) · [Lean steps](RayBraid.lean) · [Checks](clock_ray_braid.py) · [Index](README.md)

Three populations of rotors pull on a common sliding load. One starts with either of two collective phase relations. The other two are initially undecided. The equations are identical for all three populations. Whichever population starts with the relation, the others acquire it and all three correct small errors.

**What converges is one relation per population.** For even $n\ge4$, each population can retain $n-1$ independent phase directions. A population of 16 primary rotors can thus keep moving at 16 different angular velocities while its collective phase approaches one of two values. The whole three-population system has $3(n-1)$ independent free phase directions. Each population also uses $n$ auxiliary rotors.

This is an explicit model of an attracting relationship in a local subsystem of a reversible wave system. The common load, local gearing, sign symmetry and initially quiet wave channels are assumptions. In particular, a low-dimensional variable mediates the transfer. The calculation shows how one constraint can organise a high-dimensional family of motions. It does not duplicate an arbitrary microscopic trajectory or derive the architecture from competition. It uses ordinary physical time.

## How local forces assemble the relation

In each row write $\theta_j$ for primary rotor angles, $\psi_j$ for auxiliary angles, $1\le j\le n$, $\sigma_j=(-1)^{j-1}$ and $\psi_0=0$ as a fixed origin. All moving rotors have unit inertia. A local spring sees only

$$r_j=\psi_j-\psi_{j-1}-\sigma_j\theta_j,\qquad V_j=1-\cos r_j.$$

This three-angle interaction is supplied. At zero tension in the minimum, $\psi_n=\sum_j\sigma_j\theta_j$ modulo a turn. The desired collective observable is $C=\exp(i\sum_j\sigma_j\theta_j)$. A common shift of all primary angles cancels. A compatible shift of the auxiliaries also preserves every local spring. The model needs no device reading all primary phases at once.

Let the three end angles be $p_1,p_2,p_3$ and let $S=\sum_{\ell=1}^3\cos p_\ell$. Attach each unit-radius tip to a massless slider at $(x,0)$ with a zero-rest-length spring of stiffness $3/4$. Completing the square gives

$$\frac38\sum_\ell\left[(x-\cos p_\ell)^2+\sin^2 p_\ell\right]
 =\frac98(x-S/3)^2+\frac{9-S^2}{8}.$$

Force balance sets $x=S/3$. Thus the terminal potential is $U=(9-S^2)/8$. This instantaneous constraint is part of the idealisation. It favours joint alignment as an elastic consequence of the shared load. No fitness function is used. Pinning the slider at zero instead makes the spring energy constant.

## Reversibility and the local energy budget

Collect all angles in $q$. Write $y=Bq$ for the $3n$ local mismatches together with the three end angles. The potential $V$ is the sum of the $V_j$ and $U$. The linear map $B$ has full row rank. Given any outputs choose the auxiliary angles with the required terminal values and solve each local equation separately for its own primary angle. Work on angle lifts for velocities and modulo turns for the potential.

At each output attach a semi-infinite wave line of unit impedance as in [RayChoir](CLOCK_RAY_CHOIR.md). For a rotary output the line may be a torsional line with an unwrapped boundary angle. With outgoing and incoming angular velocity components $a,b$, its boundary velocity is $a+b$ and its torque into the line is $a-b$. Reversal interchanges the components and negates them. The full energy includes the waves. With no incoming wave the reduced equations are

$$\ddot q=-B^T(\nabla V(y)+\dot y),\qquad
 \ddot y=-G(\nabla V(y)+\dot y),\qquad G=BB^T>0.$$

Only the velocity perpendicular to $\ker B$ enters the reduced mechanical energy

$$E=\tfrac12\dot y^TG^{-1}\dot y+V(y),\qquad \dot E=-\|\dot y\|^2.$$

Indeed the perpendicular velocity is $B^TG^{-1}\dot y$. The projected velocity in $\ker B$ is constant since the torque is in the range of $B^T$. Thus arbitrarily large finite internal kinetic energy can coexist with a small $E$.

## How one row can bring the other two into agreement

Initially take local mismatches zero, $\dot y=0$, and one end angle either $0$ or $\pi$. Give the other two end angles $\pi/2$. Internal velocities can be any vector in $\ker B$. The sign may come from any row. These are consistent initial conditions including prepared auxiliary phases. The seed is already visible at its end rotor.

1. Initially $S=\pm1$ and $E=1$. Both undecided end angles feel nonzero potential derivatives $S\sin p_\ell/4$. Since $G$ is invertible, the reduced acceleration is nonzero. Thus every positive interval from the start has positive integrated loss.
2. Once $E<1$, necessarily $|S|>1$. The sign cannot change. At any later energy plateau the velocity must vanish and the reduced equations require $\nabla V=0$.
3. Every local mismatch at a critical point is zero or $\pi$ modulo a turn. A single $\pi$ costs 2 and is excluded. Since $S\ne0$, each end angle has sine zero. Three signs with absolute sum greater than one must agree.
4. The reduced positive orbit has compact closure on the angle torus with bounded velocities. Every limit trajectory has constant limiting energy by continuity, so step 2 applies to it. Only one reduced state with that sign remains, proving convergence.

The argument also covers the open set $E<1$ of the corresponding sign. By continuous dependence at any fixed positive time, a neighbourhood of the initial one-decided, two-undecided state enters that set. Even three unequally biased rows with no fully decided member can converge. For example all ends near $\pi/3$ with small mismatches and reduced velocities have $S$ near $3/2$ and $E$ near $27/32$. Exactly three undecided ends with zero mismatches and reduced velocities can stay that way forever. Spontaneous choice from an exactly symmetric equilibrium is absent.

**Recovery bound.** A later finite incoming burst adds $2b$ inside the reduced acceleration as $+2Gb$. Now $\dot E=\|b\|^2-\|\dot y-b\|^2$. If the pre-burst energy plus the total incoming wave energy $\int\|b\|^2dt$ is below 1, the original sign survives and is restored after the burst. The unit bound is sufficient. It is in the model's normalised energy units. A temporary distortion of the primary phase relation during recovery is allowed.

## What remains high-dimensional?

Telescoping gives $\sum_j \sigma_j\theta_j=p-\sum_j r_j$ in each row, so all three primary populations approach the same sign of $C$. Yet every row has $n-1$ free primary rates. Choose any rates $\nu_j$ satisfying $\sum_j\sigma_j\nu_j=0$. The matching auxiliary rates are the signed partial sums. These are exactly the velocities in the kernel. The sign constraint fixes one angular combination and leaves the other $n-1$ free.

There is no need for the initial rates to satisfy that balance exactly. The asymptotic velocity is the orthogonal projection of the initial velocity onto the kernel. In a continuous lift,

$$q(t)=q(0)+t\,\Pi_{\ker B}\dot q(0)+B^TG^{-1}\left(y(t)-y(0)\right).$$

The last term tends to a constant since the converging angles eventually stay in a single chart. Thus the primary motion approaches free rotations with balanced rates. For generic initial velocities in the open basin, all primary rates are distinct and the only integer relations are the three row balances. Indeed projection is onto the kernel, and each additional independent relation excludes just a hyperplane. There are countably many. For the same reason, an initial ensemble with a density can start without exact integer relations among primary rates and finish with them.

The [Fourier averaging argument](CLOCK_RAY_IMPRINT.md) then gives uniform long-time phase statistics on the product of the three sign tori. Every proper subset of primary angles in one row has uniform joint phase statistics under that averaging, for either sign. The terminal auxiliaries expose the sign directly. A reduced observer can therefore register the collective relation without tracking all the other motion.

The attracting object is a family of compatible local motions, with neutral directions along that family. For each fixed conserved kernel velocity the corresponding angle torus attracts transversely. The model selects one of two collective signs. It never forces identical individual speeds. Including all wave degrees of freedom restores reversibility, and supplying time-reversed incoming waves can undo the local relaxation. This does not establish attraction of the full reversible state.

## What is built in and what follows?

The slider allows one population to influence two others without designated leadership, explicit phase comparisons or a copying algorithm. It is a low-dimensional physical connection. The local combinations, auxiliary shafts, identical couplings to the load and the choice of outgoing boundary conditions are built in. The role of the initial sign is supplied too. Within those premises the sign transfer, tolerance to disturbances and rate balance follow from the equations. The earlier neutral transfer experiment and this model have different mechanics. No theorem joins their trajectories. Selection of the couplings from less organised competitors remains open.

## Verification

[RayBraid.lean](RayBraid.lean) checks 20 algebraic steps including elimination of the slider, the energy and wave identities, the barrier and critical signs, the telescoping relation and the kernel rate construction. The dynamics, rank argument, attraction proof and generic-frequency argument are written mathematics.

Run with a Lean 4.36.0 Mathlib project and standard Python 3.10 or later.

```sh
lake env lean -j1 -DwarningAsError=true RayBraid.lean
python3 -B clock_ray_braid.py
```

[clock_ray_braid.py](clock_ray_braid.py) integrates all primary and auxiliary rotors with the outgoing-line reaction. For 4, 8 and 16 primary sites per row, each possible seed location, both signs and two preparation noise levels, all 36 runs had collective sign error below $2.3\times10^{-7}$ by model time 64. The largest absolute error in reduced energy plus radiated energy was below $8.6\times10^{-8}$. A half-step check, a pinned slider and a radiation-free control are included. Pinning the slider left the undecided signs at their initial phases. Removing radiation conserved reduced energy to numerical precision. These are finite computations, with the lines eliminated analytically. They do not test the incoming-burst bound or establish empirical self-organisation.
