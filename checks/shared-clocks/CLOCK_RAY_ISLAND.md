# Can a reversible oscillator keep a winning rhythm without inheriting an exact speed?

[Costly switching](CLOCK_RAY_BATCH.md) · [Lean](RayIsland.lean) · [Exact checks](check_ray_island.py) · [Index](README.md)

In the previous competition, the best free rotation required an exact frequency ratio. Here a reversible change to the phase increment gives the winning role pattern a region of positive area. **Every noncentral trajectory in the certified regions is aperiodic, yet its role record repeats every four crossings.** The construction gives persistence without attraction.

## Why the free rotor is fragile

Keep the fixed mixers, expected loads, permanent exit before payment, strict participation at every crossing, discount $d=0.9$ and switching cost $C=0.69$ of RayBatch. Use its surplus units. The strong and weak payoffs obey $a+b\le2$ and $b+5a/7\le0$. The longest-run theorem forces maximum run length two. Pure alternation fails.

A run of two followed by a singleton is impossible too. The participant weak at the start sees weak, weak, strong, weak. Switch costs fall at offsets 0, 2 and 3. At offset 4 the sum of both remaining values is at most

$$T=10(a+b)-2Cd/(1-d^2)$$

since the first remaining switch is at most one step away and successive ones are at most two apart. The other member must have positive value there. Hence the first member's unnormalised continuation at offset zero is bounded above by

$$b(1+d+d^3)+ad^2-C(1+d^2+d^3)+d^4T<-0.39.$$

Lean checks this inequality for every allowed pair of payoffs. The future must therefore eventually consist of double runs. The free half-circle gate switches at asymptotic rate $2\min(\rho,1-\rho)$, so only $\rho=1/4,3/4$ can work. Both work at the optimal mixer. Any absolutely continuous distribution of free increments assigns success probability zero under this all-crossings test.

## A local reversible alternative

Express one turn in 105 units and use centred representatives in $[-52.5,52.5)$. Let $x,y$ be consecutive control phases. The role is given by the sign of the phase. Compare free drift with the update

$$(x,y)\mapsto (y,\operatorname{wrap}((2-k)y-x)).$$

The increment changes by $-ky$ modulo one turn. There is no role counter. Recover $x$ from $y,z$ by the same formula $\operatorname{wrap}((2-k)y-z)$. Swapping coordinates conjugates the step to its inverse. Each branch has determinant one. The map preserves area by a translation and reflection in the first coordinate followed by exchange. The centred kick has a seam. We assume this discrete gate and the existing crossing sequence.

Take $k=1/4$. The centre phases repeat

$$-44,\quad -16,\quad 16,\quad 44.$$

For deviations $e,f$ from two consecutive centres, define

$$Q=e^2+f^2-\tfrac74 ef.$$

Inside $Q<10$, completing the square gives $|e|,|f|<7$. The linear update $(e,f)\mapsto(f,7f/4-e)$ preserves $Q$, so the predicted next deviation is also smaller than 7. This stays clear of every sign change and wrapping seam around the four centres. Lean proves by induction that **every future sign** agrees with the centre sequence. Four disjoint open squares $|e|,|f|<3/2$ lie inside these regions. For independent uniform consecutive phases, equivalently a uniform starting phase and independent uniform increment, the success probability is at least $4/1225$. This lower bound only uses the squares.

The internal deviation matrix has determinant one and trace $7/4$. A nonzero periodic deviation would force an eigenvalue to be a root of unity. The trace would then be a rational algebraic integer, hence an integer, impossible here. A periodic full state would have period divisible by four by its signs, so would give a periodic deviation. Thus a continuum of distinct nonperiodic motions keeps the same periodic record.

The effect survives changes to the control law itself. With $t=3-k$, the four centres in turns are $-A,-B,B,A$ where $B=1/(t^2-1)$ and $A=tB$. Substitution gives the orbit with the two wrapping corrections of opposite signs. For $0<k<2-\sqrt2$ one has $0<B<A<1/2$ and the conserved quadratic $e^2+f^2-(2-k)ef$ is positive definite. Sufficiently small ellipses therefore work throughout that interval. Aperiodicity here was proved specifically at $k=1/4$.

## How this affects competition

At the optimal mixer each successful pair earns mean surplus $1-0.69/2$ per member per crossing. If candidates draw fresh uniform seeds and failed candidates fall back to the private baseline without further losses, the corrected type has expected excess at least $(4/1225)(1-0.69/2)$ over the free type. A fixed screening or maintenance charge assessed against that average must fit inside this margin for the bound to guarantee advantage. A charge on live participants requires rechecking their exit constraints.

This compares supplied mechanisms. It presumes the phase kick, its reference, trial screening and a way to retain successful arrangements. The invariant regions do not attract remote starts. The proof covers initial perturbations, with no claim of resilience to fresh noise at every step. It does not derive physical time, energy conservation of the kick or a biological inheritance mechanism.

## Verification

Lean checks the all-time sign record, invariant, seed estimate and payoff algebra. Reversibility, aperiodicity, the free-rotation exclusion argument, the interval in $k$ and the population comparison are written. Python checks 1,908 seeds through 64 exact steps with inverse recovery, 6,086 free control orbits and the tail arithmetic.

~~~sh
python3 -B check_ray_island.py
file="$PWD/RayIsland.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
