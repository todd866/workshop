# Can an oscillator population pass on several overlapping phase relations?

[Single relation](CLOCK_RAY_BRAID.md) · [Permanent contact](CLOCK_RAY_MARCH.md) · [Lean](RayWeave.lean) · [Checks](check_ray_weave.py) · [Index](README.md)

A population passes a pattern to a second population. They separate. The second can immediately pass it to a third, even when all three have different individual speeds. After contact ends, each group restores its own pattern following sufficiently small disturbances.

**In one example 16 angles carry eight independently chosen signs.** All 256 choices have the same uniform long-run phase distribution on every group of eight angles, for the generic speeds specified below. Nine consecutive angles reveal one sign. The eight overlapping windows together reveal the whole pattern.

The inherited information selects one of 256 attracting sets of phases. Each is an eight-dimensional torus. The receiving population supplies the mechanical constraints, the available family of tori and its own motion on the selected torus. Those distinctions matter for interpreting the example as a step towards inheritance.

## The gear coordinates

Take $n>d\ge 1$ angles $\theta_0,\ldots,\theta_{n-1}$ modulo $2\pi$. Form differences along a line, with $\Delta\theta_i=\theta_{i+1}-\theta_i$. The $n$ independent mechanical coordinates are

$$c_j=(\Delta^j\theta)_0\quad(0\le j<d),\qquad
a_i=(\Delta^d\theta)_i\quad(0\le i<n-d).$$

To invert one layer, take its first angle and add successive differences. Repeat for all layers. This integer change of coordinates and its inverse work modulo a turn. Every choice of the $n-d$ angles $a_i$ is feasible, with $d$ free angles $c_j$. The $i$th relation uses $d+1$ consecutive members with coefficients $(-1)^{d-j}\binom dj$ for $0\le j\le d$. It ignores a common rotation.

Give the $c$ and $a$ shafts unit inertia, use ideal gears and take the displayed $\theta$ pointers to have negligible inertia. Equivalently the kinetic energy in $\theta$ has the positive definite mass matrix $B^T B$ for the above change $B$. This choice decouples the relation shafts despite overlapping windows. Independent unit inertias on the displayed angles would generally mix the channels. Each $c$ rotates freely. We supply no common frequency.

## One contact and a second handoff

An isolated shaft $a$ has potential $\cos^2(a)/8$. Connect corresponding shafts $a,b$ of two populations through the additional potential $(1-\sin a\sin b)/4$. The combined potential is the slider energy of [RayMarch](CLOCK_RAY_MARCH.md),

$$U=\tfrac12-(\sin a+\sin b)^2/8.$$

Attach an outgoing wave line of impedance 2 to each relation shaft. As in [RayChoir](CLOCK_RAY_CHOIR.md), quiet incoming lines give the reduced dynamics

$$\ddot a+2\dot a=\cos a(\sin a+\sin b)/4,$$

and symmetrically for $b$. The rate of change of kinetic plus potential energy for the pair is $-2(\dot a^2+\dot b^2)$. The wave lines carry this energy away. Time reversal of the enlarged mechanics requires reversing those waves and the contact protocol. The attraction here is local to the reduced variables.

Choose a sign separately for each relation. Multiply both angles and velocities in that pair by the chosen sign, a symmetry of the equations. In those coordinates put $L=\pi/2$. A donor may start anywhere in

$$\pi/4\le a\le L,\qquad 0\le\dot a\le\min(1/4,L-a).$$

Give its recipient $b=\dot b=0$. Neither role needs a particular free shaft phase or speed.

1. Both angles stay in $[0,L]$, with velocities between zero and the same upper bounds as above. At zero velocity the force is nonnegative. It is at most $1/2$, so the velocity cannot cross $1/4$. On the face $\dot b=L-b$ the derivative of $b+\dot b$ is at most $\cos b/2-\dot b\le0$, and likewise for $a$.
2. While $b\le\pi/4$ the force on it is at least $1/12$, since $\cos b\ge 2/3$ and $\sin a\ge1/2$. Integrating gives $b(t)\ge[t-(1-e^{-2t})/2]/24$ until crossing. At 20 this lower comparison exceeds $\pi/4$. Thus **any contact length of at least 20 model time units** puts both participants in the donor region.
3. After disconnection drop the other sine from the force. The region stays invariant. Each angle has a limit by monotonicity. A limit below $L$ would keep the force bounded positively, inconsistent with bounded angle under linear damping. The limit is $L$ and the velocity tends to zero by its upper bound.

Every shaft therefore transmits its sign in parallel. A recipient can immediately serve as a donor without waiting for exact settling. Induction allows arbitrarily many successive contacts with fresh recipients. For each finite sequence, continuous dependence gives an open neighbourhood of the ideal starts that works as well, by using the strict crossing and the energy barrier below. There is no estimate here for indefinitely repeated noisy contacts. Two exactly neutral populations remain neutral.

There is an energy cost. A neutral recipient stores $1/8$ per relation and closing its link introduces $1/4$ more. Opening the link removes its then-current energy, which must also be accounted for. Starting with a settled donor and allowing both to settle after separation, energy radiated per relation is $3/8-(1-\sin a\sin b)/4$ with the angles evaluated at separation. Contact scheduling, preparation of the receiving states and any switching work are external. No one has to read the word to schedule the transfer.

## What recovers, and what can destroy it?

After release, writing $x=\sin a$ and $v=\dot a$, the isolated energy $v^2/2+(1-x^2)/8$ is at most $3/32$. Crossing $x=0$ costs at least $1/8$. An incoming wave of velocity amplitude $b_{\rm in}$ changes the energy derivative to $2b_{\rm in}^2-2(v-b_{\rm in})^2$. An incoming burst with total incident energy **less than $1/32$ across all relation shafts** therefore preserves every sign. After it ends each shaft settles to the same well. Indeed the reduced state is bounded on the circle times a bounded velocity interval, and a limiting trajectory with constant energy has zero velocity throughout. The only such equilibrium below the barrier in that well is its centre.

A different question concerns errors applied directly to the displayed angles at a settled pattern, keeping all velocities unchanged. If each angular displacement has magnitude at most $\epsilon$, then each relation moves by at most $2^d\epsilon$. Thus $\epsilon<\pi/2^{d+1}$ guarantees recovery. This **worst-case radius is sharp**. Alternating displacements $(-1)^j\epsilon$ attain the bound in every window. At equality all relation shafts can sit exactly on their well boundaries at rest. Just above equality they settle to the opposite signs. A common angular shift of any size leaves all relations unchanged.

| Angles | Free directions $d$ | Signs copied | Smallest window revealing a sign | Boundary in degrees |
|---:|---:|---:|---:|---:|
| 16 | 2 | 14 | 3 | 22.5 |
| 16 | 4 | 12 | 5 | 5.625 |
| 16 | 8 | 8 | 9 | 0.3515625 |
| 16 | 15 | 1 | 16 | 0.00274658 |

The table concerns imposed angular displacements. The cost of physically producing those displacements through the gears need not be small. The two error measures are different.

## Why different speeds matter

After settling, the velocities obey $\Delta^d\dot\theta=0$. On integer sites they are precisely polynomials of degree below $d$ in the site index, by taking successive differences or summing them back. Choose

$$\nu_j=\sum_{k=0}^{d-1}\beta_k j^k$$

with the $\beta_k$ linearly independent over the rationals. This excludes a countable union of hyperplanes in the free velocity parameters. Separate populations may choose different coefficients. For any $d$ distinct sites, a rational relation on the corresponding speeds would give a zero combination of each of the $d$ powers. The Vandermonde determinant is nonzero, so every coefficient of the relation vanishes.

Consequently every nonconstant integer Fourier character on those sites has zero long-time average, by integrating a nonzero frequency. The settling correction to the angles tends to a constant and does not change that average. Trigonometric approximation gives the uniform joint phase law. The same argument in free coordinates gives uniform exploration of the selected torus. Smaller subsets inherit the uniform law by projection. Yet the sine of each $d$th difference tends to its selected sign. These statements concern joint phase statistics sampled at one time along a long trajectory. The geared shafts expose the signs directly.

For $d\ge2$, equal speeds cannot give even two independent phase directions. Distinct speeds alone also fail. For example $\nu_j=j+1$ is compatible with every $d\ge2$ and gives a periodic orbit. Either control can still copy the signs. **Diversity of independent rates enables exploration. The contact mechanism supplies transmission.** The current example gives no competitive preference for the former.

## Scope and reproduction

[RayWeave.lean](RayWeave.lean) checks 18 results including inversion of one difference layer, realisation and locality of arbitrary orders, the rational frequency test, energy identities, scalar bounds and sharp amplification of alternating errors. The mechanical identification, continuous flow arguments, relay induction, relaxation and phase averaging are written mathematics. No biological or cosmological inference is assumed.

[check_ray_weave.py](check_ray_weave.py) checks all 256 patterns on three choices of free phases and all 12,870 eight-site Vandermonde minors with integer arithmetic. It also integrates the two signs separately through two contacts and a post-release perturbation. The two resolutions agreed to within $10^{-11}$ on the reported states. These numerical tests use separability, so they do not test an alternative inertia matrix.

~~~sh
lake env lean -j1 -DwarningAsError=true RayWeave.lean
python3 -B check_ray_weave.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or newer with assertions enabled.
