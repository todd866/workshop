# Can opposite rotations win without a reward for diversity?

[Lean proofs](RotationContest.lean) · [Checks](check_rotation_contest.py) · [Wave reconstruction](ADS_WAVE.md)

**Yes in a finite-resource model, and the winning combination can still disappear.** Both members draw from the same wave packet. Each earns only the energy it transfers into its own initially empty receiver. No fitness term tests orientation, signal coverage, diagnostic accuracy or agreement.

## Two populations with a different fate

Use a fresh packet per pair, with energies $A\ge B>0$ in two opposite travelling waves. Each encounter leaves fraction $r$ of the addressed mode's energy. Here $r=1/3$. All outputs below divide out the common extraction fraction $1-r$.

| Input energies | Two plus | Two minus | Mixed | Random regrouping with both orientations initially present |
|---|---:|---:|---:|---|
| 8 and 7 | 32/3 | 28/3 | 15 | Plus converges to 2/3 and minus to 1/3 |
| 8 and 4 | 32/3 | 16/3 | 12 | Minus disappears asymptotically |

In the first environment mixed pairs take **15/28 of the energy in 4/9 of the encounters** at equilibrium. In the second, a mixed pair still outperforms both alternatives. Its minority member cannot maintain its population share.

## Why the payoff arises

At four equally spaced sites on a ring take the complex amplitudes of a common temporal frequency. The two travelling profiles are $e_+=(1,i,-1,-i)$ and $e_-=\overline{e_+}$. Their average inner product vanishes. Write the packet as $a e_+ + b e_-$, with $A=|a|^2$ and $B=|b|^2$. The two port types are mirror images. Each uses the same normalized projection onto its own profile. Lean evaluates both directly on the four samples (**resolve**).

Rotate the addressed amplitude $x$ and a receiver amplitude $y$ by $(x,y)\mapsto(cx-dy,dx+cy)$ with real $c^2+d^2=1$. The rotation is reversible and preserves squared norm on each quadrature (**restore**, **conserve**). Start with $y=0$. Put $r=c^2<1$. The packet keeps $cx$ in that profile and the receiver takes $dx$. The other profile passes unchanged (**plus**, **minus**). Two consecutive contacts therefore give normalized outputs (**yields**)

$$U=(1+r)A,\qquad V=(1+r)B,\qquad W=A+B.$$

Mixed beats the best pure competitor precisely for $B>rA$. At $B=0$ and $r>0$, co-rotation wins. If each receiver instead gets an independent fresh packet, two plus earn $2A\ge A+B$. Sharing a depleted resource matters.

The model supplies directional coupling. A point sensor with no angular resolution would not implement it. The separate real two-dimensional theorem **overlap** tests a wider class of unit probes $u,v$ on an isotropic input. Summing over two orthogonal unit inputs, the second reading has power $1-(1-r)(u\cdot v)^2$ before extraction. Any orthogonal pair wins that competition. Thus the mechanism rewards complementary access. It cannot distinguish counter-rotation from equally effective orthogonal standing modes. The circular ports above are specific to the chosen wave basis.

## Every pair dissolves

Let $x$ be the fraction of plus receivers. Draw independent partners in an effectively infinite population. Randomise order fairly. Reproduction is proportional to individual intake. Only orientation is inherited. When partners match, the second receives a depleted signal. Averaging over roles gives

$$f_+=A[1-x+x(1+r)/2],\quad f_-=B[x+(1-x)(1+r)/2],\quad
x'=\frac{xf_+}{xf_++(1-x)f_-}.$$

The between-pair contribution is the change in plus share if each pair produces according to total intake but keeps its initial composition. The within-pair contribution is the additional change from unequal individual intake. With $F=xf_++(1-x)f_-$, Lean proves the exact decomposition (**multilevel**)

$$x'-x=\left[\frac{x^2U+x(1-x)W}{2F}-x\right]
 +\frac{x(1-x)(A-B)}{2F}.$$

For $(8,7,1/3)$, Lean proves convergence from **every** $0<x<1$ by bounding the contraction on an invariant interval around $2/3$ (**convergence**). At the limit the two contributions are $-1/56$ and $+1/56$ respectively (**balance**). Group selection preserves the less individually productive orientation. Counter-rotating pairs repeatedly form without being copied as units.

A rare minus receiver in an all-plus population earns $B$, while a resident earns $A(1+r)/2$. When $B<A(1+r)/2$, the odds of minus shrink at least geometrically (**extinction**) for $0\le r<1$. Hence the open interval

$$rA<B<A(1+r)/2$$

is a trap. Mixed pairs win, but the minority disappears. Exactly pure initial populations stay pure in this mutation-free model.

## What if partnerships can be inherited?

A different life cycle lets pairs compete for offspring slots in proportion to total intake. With probability $1-\mu$ both roles are preserved. Otherwise both offspring independently pick a parent from that same pair in proportion to individual intake. This rule applies to every pair. Pure pairs stay pure. This is local resampling, distinct from population-wide regrouping above.

A mixed pair produces mixed offspring at normalized rate

$$L=(A+B)(1-\mu)+\mu\,2AB/(A+B).$$

The two pure types receive the remaining output $b=\mu A^2/(A+B)$ and $d=\mu B^2/(A+B)$ from each mixed parent. Lean verifies that no output was added (**account**). The mixed lineage grows faster than both pure lineages precisely when

$$\mu<\frac{(B-rA)(A+B)}{A^2+B^2}.$$

This comparison concerns growth rates. Pure offspring continue to be produced. Starting with positive mixed mass, the pure-to-mixed ratios update as $(Ux+b)/L$ and $(Vy+d)/L$. If $L>U\ge V$, the limiting mixed fraction is $1/(1+b/(L-U)+d/(L-V))$ (**share**). With $A=2,B=1,r=1/4$, the threshold is $3/10$. At $\mu=1/10$ the mixed share tends to $19/27$ from every finite nonnegative pair of ratios (**exampleShare**). At or above the threshold with positive leakage and $L>0$, **loss** gives at least linear growth of the stronger pure-to-mixed ratio, so mixed share vanishes.

## Limits and checks

The profiles match the opposite first angular harmonics used in the [AdS calculation](ADS_WAVE.md). No gravitational coupling, spontaneous origin of these ports, first symmetry break, quantum particle identification or emergence of time is inferred. The competition uses supplied resource renewal, initially empty receivers, and a discrete inheritance schedule. Only the scattering step is reversible. Population statements concern deterministic frequencies, with no finite-population survival guarantee.

Lean checks 29 declarations including the stated algebra, limits and counterexample. Python independently evaluates complex projections on rings of 3, 4, 7 and 16 sites with varied phase offsets (768 cases), enumerates ordered partner outcomes in 7,695 rational cases, and checks 198 trajectories and three inheritance controls. Run from the Workshop root with Mathlib built.

~~~sh
python3 -B checks/cut-readout/check_rotation_contest.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/RotationContest.lean
~~~
