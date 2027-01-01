# Can a population pass on a collective pattern after the original source leaves?

[Shared load model](CLOCK_RAY_BRAID.md) · [Lean algebra](RaySplit.lean) · [Two contacts](clock_ray_split.py) · [Index](README.md)

A, B and C share a mechanical load. A brings a particular relation among its oscillators. B and C begin undecided. After they agree, separate their loads and take A away. Disturb B. Can B and C recover and bring D into the same state?

**Yes, in the following switched version of the model.** The recipients retain their own internal rates through both encounters. For 16 primary rotors per population the shared choice selects one of two families, each with 15 free phase directions per population. Only the choice travels. The ability to sustain either family is built into each recipient.

## What the contacts do

Use the springs, auxiliary rotors, physical time and outgoing wave lines of [RayBraid](CLOCK_RAY_BRAID.md). Each population has an even number $n\ge4$ of primary angles. The collective phase is

$$C=\exp(i(\theta_1-\theta_2+\cdots+\theta_{n-1}-\theta_n)).$$

Local spring mismatches approach zero in the states considered below, so $C$ approaches the end rotor's phase factor. During repair they can differ. Choose the transmitted sign $s=\pm1$ and write $x=s\cos p$ for a population's end angle $p$. Orienting the cosines this way is only for the proof. The equations and contact schedule do not use $s$.

Each end spring has stiffness $3/4$. Three springs can pull on one massless horizontal slider, or each can pull on its own slider. At force balance the two terminal energies are

$$J(x,y,z)=\frac{9-(x+y+z)^2}{8},\qquad U(x)=\frac38(1-x^2).$$

The first is for three together and the second for one alone. All other reduced energies add by population because the mismatch and end-angle matrix is block diagonal. In each block count the local spring energy and the kinetic energy perpendicular to the free motions. Both are nonnegative. Free velocities stay constant through the contacts since every torque lies in the row space of that same matrix.

We switch the slider constraint externally, preserving rotor angles and velocities. Slider positions equilibrate without inertia. The change in potential is counted as work exchanged with the switch. This is an ideal controlled protocol. It does not derive the switches or their timing.

## Separating the populations

The energy released when the three sliders are freed is exactly

$$J-U(x)-U(y)-U(z)=\frac{(x-y)^2+(y-z)^2+(z-x)^2}{8}.$$

The original three-population argument starts at $(x,y,z)=(1,0,0)$ with zero mismatches and reduced velocities. The reduced energy immediately drops below 1 and approaches zero with $x+y+z>0$. Separate at any finite point with energy below $3/8$. All three cosines are then positive. In fact even $J<5/8$ forces the positive sum above 2, and no two cosines can exceed 2 in sum.

After release each separate reduced energy is below $3/8$. To change sign a tip would have to reach $x=0$, costing $3/8$ in terminal energy alone. For each isolated population, the same outgoing-wave identity gives $\dot E=-\|\dot y_{\rm out}\|^2$ where the outputs are its mismatches and end angle. On the compact reduced orbit closure every limiting trajectory has constant energy and hence zero output velocities. Full row rank then forces stationarity of the potential. A mismatch of $\pi$ costs 2, and a stationary tip has sine or cosine zero. Only zero mismatches and the chosen tip sign remain. Thus each population repairs its relation independently, including after a kick leaving the same tip sign and reduced energy below $3/8$.

## A second contact without the original population

Wait until B and C each have separate energy below $3/16$. Introduce D with $z=0$, zero mismatches and zero reduced velocity. D already carries $U(0)=3/8$ in its prepared spring. The work to join these three is

$$W=J(x,y,0)-U(x)-U(y)-U(0)=\frac{x^2+y^2-xy}{4}\le\frac14.$$

Indeed $0<x,y\le1$ gives $x^2+y^2-xy\le x+y-xy\le1$. The new joint energy is strictly below

$$2(3/16)+3/8+1/4=1.$$

The sum of the cosines is positive. The shared-load convergence argument applies immediately. D recovers the same sign as B and C. The strict energy test has a boundary at two energies of $3/16$ with $x=y=1$. Equality there does not imply failure. With opposite settled signs the new joint energy is $9/8$ and the exact balanced preparation can remain stationary, since the sum and all mismatches vanish.

The argument can be repeated any finite number of times. Each stage admits a finite waiting time by convergence. The protocol needs fresh prepared populations, compatible contacts, work for joining and a way to carry energy away. In the limit of fully settled carriers each new contact starts with $5/8$ of reduced energy, including $1/4$ of joining work. No claim of autonomous reproduction or free copying follows.

## What is inherited?

At zero mismatch the alternating phase constraint fixes just one angle once the other $n-1$ are specified. A generic free velocity explores that torus with distinct individual rates as in [RayBraid](CLOCK_RAY_BRAID.md). Identical rates instead leave every relative phase fixed. Distinctness alone is insufficient for dense exploration because further integer relations can reduce it. The protocol passes one binary choice between pre-existing attracting families. Neither the individual trajectories nor the mechanism that makes those families attractive is transmitted. Attraction here concerns the local degrees of freedom with no incoming waves. Reversing the waves can undo relaxation.

## Verification

[RaySplit.lean](RaySplit.lean) checks ten scalar steps for separation, signs, barriers, joining work, the recruitment inequality and two boundary cases. The dynamical and iteration arguments are written mathematics.

[The experiment](clock_ray_split.py) uses the coordinate maps in [clock_ray_braid.py](clock_ray_braid.py). The first contact lasts 12 model time units. After 4 separate units we add 0.4 to B's terminal velocity and allow 24 units for repair. B, C and D then share a load for 16 units and separate for 48. A takes no part in the second contact. The tested populations had 4, 8 or 16 primary rotors each, both signs and two integration steps (0.04 and 0.02). All 12 runs passed the energy and rate checks. At step 0.02 the largest final distance $|C-s|$ among the three last participants was below $4.8\times10^{-8}$. These finite checks do not establish rational independence or long-time convergence.

Run alongside the linked files with Lean 4.36.0, Mathlib and Python 3.10 or newer with assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RaySplit.lean
python3 -B clock_ray_split.py
~~~
