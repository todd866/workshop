# Can local quantum records distinguish curvature from independent clocks?

[Lean](ActionLapse.lean) · [Exact checks](check_action_lapse.py) · [Phase reservoir](ACTION_WORK.md)

Three sites can have identical one-site density matrices in a negatively curved static spacetime and in flat spacetime with accelerated observers. Pair purities distinguish the two preparations in this model. They tell us **which sites can be compared** before we infer a geometry.

## Which records share a reservoir?

Assume independent blocks of the diagonal [two-counter preparation](ACTION_BATH.md) with positive integer charges $q_i$ and full capacity $R\ge\sum_i q_i$ in each block. Write $D=2R+2-\sum_i q_i$ within a block. For signs $r_i=2s_i-1$ on $H$ binary strings, the weight of a string is

$$p_s=\frac{D-\sum_i q_i r_i}{HD}.$$

The sign mean is $-b_i=-q_i/D$. Distinct signs in a block have raw product mean zero by cancellation under simultaneous sign reversal and orthogonality. Across independent blocks the product mean is $b_ib_j$.

The purity $P_A=\operatorname{Tr}(\rho_A^2)$ of a diagonal marginal is the sum of its squared probabilities. It is unchanged by local basis rotations. Accordingly

$$b_i=\sqrt{2P_i-1},\qquad P_iP_j-P_{ij}=
\begin{cases}
b_i^2 b_j^2/4 & \text{same block},\\
0 & \text{independent blocks}.
\end{cases}$$

The pair deficit identifies the partition at exact precision. It can become very small. These are classically correlated diagonal states. The test is not an entanglement witness. One can purify the distribution by attaching an orthogonal hidden label to every string with amplitude $\sqrt{p_s}$. No physical origin for that purification is assumed.

## From a partition to a lapse

Assume equally calibrated local oscillators and charges $q_i=aN_i$ proportional to their static redshifted rates, with one fixed positive constant $a$. This is a commensurate sector. Rounding arbitrary rates can spoil the identities. Within a block

$$\frac{N_i}{N_j}=\sqrt{\frac{2P_i-1}{2P_j-1}}.$$

Across blocks the unknown normalizations need not cancel. The shared-action result is unnecessary for this inference. Unequal intrinsic frequencies can mimic redshift unless calibrated.

Assume the static radial metric $ds^2=-N(r)^2dt^2+dr^2$ on a positive-lapse interval. Its nonzero Christoffel coefficients are $\Gamma^t_{tr}=\Gamma^t_{rt}=N'/N$ and $\Gamma^r_{tt}=NN'$. In the convention where anti-de Sitter curvature is negative these give scalar curvature $\mathcal R=-2N''/N$.

For known proper spacing $h$ and a common block at $-h,0,h$, define

$$C=\frac{b_-+b_+}{2b_0}.$$

With **constant curvature** the lapse satisfies a linear second-order equation. The odd part cancels from the samples.

| Scalar curvature | Lapse family | $C$ |
|---|---|---|
| $-2k^2$ | $B\cosh(kr)+A\sinh(kr)$ | $\cosh(kh)$ |
| 0 | $B+Ar$ | 1 |
| $2k^2$ | $B\cos(kr)+A\sin(kr)$ | $\cos(kh)$ |

For $k>0$ take the positive-lapse branch throughout the sample interval. No spatial distances or order are inferred from the purities.

## An exact ambiguity

Set $h=1$, $a=4$ and compare these preparations.

| | Curved, one block | Flat, independent blocks |
|---|---|---|
| Lapse | $2^r$ | $1+r/2$ |
| Charges | 2, 4, 8 | 2, 4, 6 |
| Capacities | 14 | 8, 9, 8 |
| Normalizations | 16, 16, 16 | 16, 16, 12 |
| One-site purities | 65/128, 17/32, 5/8 | 65/128, 17/32, 5/8 |
| Adjacent deficits | 1/4096, 1/256 | 0, 0 |

Blindly combining the three local readings gives $C=5/4$ in both cases. For the shared block this equals $\cosh(\log 2)$ and recovers $\mathcal R=-2(\log 2)^2$, a patch of two-dimensional anti-de Sitter geometry. For the independent blocks the comparison is invalid. The pair test rejects it but does not infer flatness on its own. This is neither a vacuum spacetime derivation nor an AdS/CFT duality.

Even within one block, without constant curvature the perturbation $\epsilon r^2(1-r^2)$ leaves all three sample values unchanged and shifts the central curvature by $-4\epsilon$ when $N(0)=1$. Small enough perturbations preserve positivity on the interval. Thus the same records can be compatible with different local curvature even after identifying the block.

Lean verifies the sign moments, purity algebra, partition criterion, ratio cancellation, sample formulas, exponential curvature under the stated convention and perturbation derivatives. The metric calculation, relationship of diagonal marginals to those scalar expressions and physical assumptions are written steps. Python enumerates 834 cases covering all partitions through six sites for three charge lists and checks the example with rational arithmetic.

From the Workshop root with Mathlib built

~~~sh
python3 -B checks/shared-clocks/check_action_lapse.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Exchange,Bath,Work,Lapse}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionExchange ActionBath ActionWork ActionLapse; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
