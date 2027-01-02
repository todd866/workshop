# Can a shared clock change the cost of a quantum write?

[Lean](ActionSteer.lean) · [Direct matrix checks](check_action_steer.py) · [Fixed interaction](ACTION_WORDS.md) · [Clock cost](ACTION_TICKS.md)

A sequence of changing one-site interactions can write a prepared blank below the [fixed diagonal writer's](ACTION_WORDS.md) energy bound. The saving survives a charge for one ideal shared quantum clock. Charging independently for bounded groups of sites restores a linear cost in the number of bits.

This is a comparison of explicitly controlled models. It is not an autonomous quantum computer or a violation of a gravitational entropy bound. For background on how time dependence affects quantum speed limits see [Deffner and Campbell](https://doi.org/10.1088/1751-8121/aa86c6).

## A reversible gate with an input-dependent cost

Use the plus and minus states as basis. A real unit vector has angle $x$ in that basis. During an interval of length $\Delta t$, apply the positive Hamiltonian $(\pi\hbar/\Delta t)P_a$, where $P_a$ projects onto the direction perpendicular to angle $a$. Its exponential is the reflection $1-2P_a$. It sends $x$ to $2a-x$. Mean excitation integrated over the pulse in units of $\pi\hbar$ is $\sin^2(x-a)$.

Use odd $m$, spacing $\delta=\pi/(2m)$ and axes $a_j=(j+1/2)\delta$ for $0\le j<m$. Lean proves the angle after $j$ pulses is $j\delta+(-1)^jx$. The final angle is $\pi/2-x$. This exchanges the two basis states, hence implements the original phase flip by linearity. An unselected site stays idle. Even counts give the wrong sign on the second column.

On the prepared plus state the total charge per active site is

$$q_m=m\sin^2(\pi/(4m))\le \pi^2/(16m).$$

The opposite input costs $m-q_m$. For an equal mixture the average is $m/2$. The saving depends on the supplied blank. At fixed total time $T$ the peak Hamiltonian norm per active site is $\pi\hbar m/T$. The mean excitation budget does not constrain that peak.

## Counting timing resources

Let $B$ be total integrated mean excitation divided by $\pi\hbar$. Write the worst-case word of $n$ active sites with independent one-site reflection paths from angle zero to $\pi/2$. Let $W$ be their summed charge. The squared chord moved per pulse is four times its charge. Cauchy–Schwarz on the two coordinate displacements gives $n\le2mW$. This lower bound concerns these reflection paths.

A [periodic clock](ACTION_TICKS.md) with $m$ orthogonal readings over $T$ costs at least $m-1$ in the same units. Uniform consecutive energy levels attain that price. We charge it once per independent clock. We **assume** external controls can exploit these readings without disturbing the clock or paying for transmission, data routing, switching, preparation or reset. The clock alone has not been shown to implement the controls.

* One clock gives $B\ge W+m-1$ and therefore $2n\le(B+1)^2$. For odd $m$ take $n=m^2$. The explicit protocol costs at most $(1+\pi^2/16)m-1$. The quadratic order is attainable in this accounting.
* One clock per active site gives $n\le2B$. A single pulse per site attains equality.
* With $g$ clocks serving at most $d$ sites each, $n\le dg$ and $B\ge W+g(m-1)$. Lean gives $n\le2dB$ and the stronger $2dn^2\le(dB+n)^2$. The latter limits the large-$d$ advantage to order $\sqrt d$. Grouping sites into blocks of $m^2$ and using the shared protocol per block reaches that order for odd $m$.

For 81 sites and nine pulses, the shared charge is about 13.54, versus 40.5 for the single-pulse writer. Separate clocks with the same nine pulses cost about 653.54. Direct matrix checks cover both input columns for 101 odd pulse counts and an even-count control.

## Gravitational implication

Use the [static shell](ACTION_SHELL.md) at $R=3M$ with lapse $N=1/\sqrt3$ in units $G=c=1$. Set $T=R/N$ and bound time-averaged total excitation by $fM$. Then $\pi\hbar B/T\le fM$ and the bounded-group inequality yields

$$\pi\hbar n\le 2dfNR^2.$$

Here $d$ counts sites per clock. In the earlier static model it counted sites per interaction. These assumptions are different. Unlimited timing distribution removes this particular linear bound even for one-site pulses. The physical issue is whether an autonomous local controller can distribute that timing within one crossing with the stated energy and precision. No such controller is supplied.

Lean checks real reflection geometry, path costs, the clock lower bound adapter, the scalar budget implications and the conditional shell inequality. The matrix exponential interpretation, independent parallel composition and timing architecture are supplied.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_steer.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period,Shell,Ticks,Steer}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod ActionShell ActionTicks ActionSteer; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
