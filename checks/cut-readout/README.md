# What can a fixed detector miss in a collapsing fluid or an escaping quantum system?

[Can environmental shocks select twelve instead of thirteen?](SHELL_SHOCK.md) · [Lean proof](ShellShock.lean)

[Do prime sizes win when team size can mutate?](SHELL_OPEN.md) · [Lean proof](ShellOpen.lean)

[Does competition select persistence and prime-sized teams?](SHELL_INHERIT.md) · [Lean proof](ShellInherit.lean)

[Can variable phase strides select prime-sized cycles?](SHELL_STRIDE.md) · [Lean proof](ShellStride.lean)

[Can timing and feedback evolve together?](SHELL_ADAPT.md) · [Lean proof](ShellAdapt.lean)

[Can a phase-sensitive receiver cross the shell replacement barrier?](SHELL_ENTRAIN.md) · [Lean proof](ShellEntrain.lean)

[Can a closed three-dimensional arrangement reproduce?](SHELL_CONTEST.md) · [Lean proof](ShellContest.lean)

[Does competition among loops close a surface?](LOOP_CONTEST.md) · [Lean proof](LoopContest.lean)

[Can the cost of correcting errors select a loop?](OPERATOR_NOISE.md) · [Lean proof](OperatorNoise.lean)

[Does thermodynamic upkeep select a geometry?](OPERATOR_UPKEEP.md) · [Lean proof](OperatorUpkeep.lean)

[Can competition for a finite substrate select an operator algebra?](OPERATOR_CONTEST.md) · [Lean proof](OperatorContest.lean)

[Can opposite rotations win without a reward for diversity?](ROTATION_CONTEST.md) · [Lean proof](RotationContest.lean)

[Can log-prime oscillators carry an AdS₃ scalar record?](ADS_PRIME.md) · [Lean proof](AdSPrime.lean)

[Which oscillator records determine the global AdS₃ wave law?](ADS_WAVE.md) · [Lean proof](AdSWave.lean)

[Can an infinite oscillator record reproduce a spatial slice of AdS₃?](ADS_MODES.md) · [Lean proof](AdSModes.lean)

[Does a fixed boundary state select a unique tripod?](CUT_STATE.md) · [Lean proof](CutState.lean)

[Can boundary cuts detect nine-fourths?](CUT_PRICE.md) · [Lean proof](CutPrice.lean)

[Lean implications](CutReadout.lean) · [Exact finite controls](cut_readout.py)

A detector with a fixed outer radius can lose almost all ability to tell which of several small launch parameters was used. Give it the same radial bins but let it report arbitrarily large bin numbers. Its best single-reading accuracy can then exceed chance by an amount determined exactly by classical escape. This is a statement about a specified family of experiments, conditional on the limiting laws below.

All references to OpenAI/math use [a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185). These are research claims. We inspected source statements and selected proof terms. We did not rebuild or adjudicate the upstream proofs.

## The common question

Let a hypothesis $i$ select a preparation, continuation or observation window. Apply the evolution allowed by that problem and retain a specified observation. For a noisy experiment write $p_i(b)$ for the probability of report $b$. A deterministic reading is a point mass. An adversarial error envelope instead permits a set of such laws. Allow a randomized decoder $d_i(b)$ with $\sum_i d_i(b)=1$.

For $N$ equally likely labels, if every row contains the same subdistribution $q$ of mass $a$, then

$$
P_{\rm correct}\le 1-a+a/N.
$$

Indeed the common part earns $a/N$ and all remaining mass earns at most $1-a$. This works for every decoder, including one chosen after the rows are known. For worst-case error, one admissible shared report suffices to give the chance ceiling. For a physical random measurement the overlap must follow from its law. A restricted observation can merge states even if the full map has an inverse. None of these inequalities assert thermodynamic erasure.

## Six bodies and the price of a finite radius

Suppose $h_j\downarrow0$ and $F_j(r)$ is the probability of a Husimi sample inside the open ball of radius $r$ in mass-scaled **phase space** at one fixed positive time. Use unit radial bins, indexed from zero. Assume

$$
F_j(r)\longrightarrow C(r)\quad(r\text{ fixed}),\qquad
C(r)\uparrow s\quad(r\to\infty),\qquad
F_j(r)\uparrow 1\quad(r\to\infty,\ j\text{ fixed}).
$$

Here $s$ is classical survival. Choose $N\ge2$ distinct indices at least $J$, draw one uniformly and try to infer its label from one bin. Optimize over the chosen list and the decoder. As $J\to\infty$ the supremum accuracy tends to

| Instrument | Limiting best accuracy |
|---|---:|
| Any fixed finite radial cap, one overflow symbol | $1/N$ |
| Unbounded bin labels | $1-s+s/N$ |
| Largest of $k$ independent bin readings with the same label | $1-s^k+s^k/N$ |

The final row also attains the optimal limit for the entire tuple. The launch labels are choices of the semiclassical parameter across mathematical experiments. This does not propose tuning Planck's constant in a laboratory or reading off the hidden state of one fixed universe.

**Upper bound.** At any fixed integer radius $R$, the first $R$ bin probabilities converge entrywise. The sum of their minima across a chosen list is at least $C(R)-\epsilon$ for all sufficiently late lists, uniformly in the list. This follows by controlling the whole tail of each of finitely many convergent sequences to accuracy $\epsilon/R$. Merge everything else for bookkeeping, retaining an upper allowance of perfect classification outside that common part. Equivalently, sum the common-part inequality directly on the countable alphabet. Now send $R$ to infinity. With a fixed cap the overflow probability also converges, giving common mass approaching one. For independent repeats the product of the common parts has mass approaching at least $s^k$.

**Attainment.** Take $R_0$ with $C(R_0)>s-\epsilon$. Start late enough that all rows have mass above $s-2\epsilon$ inside it. Recursively choose a later index $j_i$ with $F_{j_i}(R_i)<s+\epsilon$, then a larger integer $R_{i+1}$ with $F_{j_i}(R_{i+1})>1-\epsilon$. The disjoint intervals $[R_i,R_{i+1})$ each identify their own label with probability at least $1-s-2\epsilon$ under that launch. Give the core to one label and assign the remainder arbitrarily. Average accuracy is at least $1-s+s/N-2\epsilon-2\epsilon/N$. For the maximum of $k$ samples use $F_j^k$ throughout. No universal growth rate for the radii follows. For randomly repeated identical rows nothing is gained. The list is optimized.

For example, at hypothetical survival $2/3$, two equiprobable launches can approach $2/3$ accuracy with one reading and $7/9$ with two. This is an illustration, not an estimate of survival. A detector required to keep mass $q>s$ must eventually exceed every fixed radius. Even a growing radius may fail, as the moving-tail control demonstrates.

### Does the same unitary evolution occur in the two upstream results?

Yes at the level of their supplied witness terms. The separate existential statements alone would leave a gap. In the [escape implementation, lines 118–133 and 208–210](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NewtonianGravity/Five/NewtonianSemiclassicalEscape.lean#L208-L210) take six masses $1/6$ in three dimensions. Compare [the example, lines 438–454](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NewtonianGravity/Five/Detector.lean#L438-L454) and [the entanglement proof, lines 123–142](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NewtonianGravity/Five/NewtonianEntanglement.lean#L123-L142). Both choose the Hamilton evolution for the same lab frame, masses and gravitational constant one. The latter invokes the former's lab evolution lemma. [Example.gaussianPure](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NewtonianGravity/Five.lean#L73-L81) already joins detection at time one with entropy divergence. Our additional claim is the optimal classification law above.

Take a normalized pure family with the stated Gaussian Husimi limit, embedded as an ensemble with only its zeroth component nonzero. The mass scaling is invertible, so its limiting density is positive almost everywhere. The [escape result](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/NewtonianSemiclassicalEscape.lean#L96-L112) gives the three limits and $s<1$. The [entropy result](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/NewtonianEntanglement.lean#L105-L125) gives divergence across every nontrivial particle split, uniformly on compact time sets avoiding zero. The radial argument uses a fixed time. The entropy result is unnecessary for that argument.

A particle split and a radial window discard different distinctions. Entropy divergence alone does not force growing rank at fixed tolerated loss. A spectrum with mass $1-1/m$ on one atom and $1/m$ uniformly over $\lceil\exp(m^2)\rceil$ others has divergent entropy while one atom retains asymptotically all mass. Global unitary evolution can be inverted at each fixed $h$. Compare the finite-dimensional [unitary and measurement contracts](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/lean/mathlib/Unification/MeasurementAsErasure.lean#L1995). A restricted reading alone specifies no physical reset.

## A fluid estimate that supplies a missing hypothesis

Use [Paper IV, Theorems 1.1 and 22.1, pp. 1 and 254](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf) in the whole-space divergence-free $H^3$ class at fixed positive viscosity, finite maximal lifespan $T$, singular site $z$ and bounds (1.2). Write $r=\sqrt{T-t}$, $U=\|u(t)\|_\infty$, $V=4\pi/3$. Use the upper trace error $\|u(t)-u_T\|_2\le A\sqrt r$ and lower mass $\int_{B_R(z)}|u_T|^2\ge mR$ for small $R$, with $m,A>0$. Choose $c=4A^2/m$. For sufficiently small $r$,

$$
4A^2r=mc r\le 2A^2r+2V(cr)^3 U^2
\quad\Longrightarrow\quad
U\ge \frac{A}{\sqrt{Vc^3}}(T-t)^{-1/2}.
$$

This derives the lower rate from the terminal estimates alone. The source already states the rate in prose. For a single trajectory it extends to the entire preterminal interval with a possibly smaller constant by continuity and positivity on the remaining compact interval. A zero state would have zero forward evolution by uniqueness. The smooth unforced energy identity supplies [EnergyBound](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/lean/mathlib/Unification/NavierStokesSubstrate.lean#L234-L238) with $e(t)=\|u(t)\|_2^2\le e(0)$. Neither step extends automatically to arbitrary infinite-energy mild data.

[Substrate_global](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/lean/mathlib/Unification/NavierStokesSubstrate.lean#L391-L408) additionally needs a trajectory solving an autonomous equation in its chosen normed state space. The PDE-to-Lean identification remains external. The constructed comparison state changes its populated modes with its parameter. It does not derive the fluid equation from a single autonomous oscillator orbit.

[Premise P](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/lean/mathlib/Unification/LerayRegistration.lean#L81-L99) additionally demands writes proportional to $(LU/\nu)^3$ per unit time on a fixed box. Under this assumption demand diverges. For a shrinking box of side $cr$ the same expression stays bounded by $(cB/\nu)^3$ if $rU\le B$, as follows near the endpoint from (1.2). This controls that particular count only. Tracking the centre, update frequency and precision can separately cost resources. No universal write mandate, heat cost or gravitational proper time follows from the estimates.

[Local shell records](../fluid-clocks/COLLAPSE_RANK.md) can count successive changes as the raw energy-norm increments vanish. A uniformly bounded linear probe of these raw increments eventually fits the zero record for any fixed positive tolerance. The same decoder bound then gives chance accuracy in the worst case for any finite collection of sufficiently late increments. A rescaled shell reading changes the experiment.

## A horizon has a different source of ambiguity

Under [the branch assumptions and proof for family 390](TIDAL_BRANCH.md), uncountably many distinct extensions admit a common scalar tidal trace within error $c t^m$ on one positive proper-time interval after crossing. Select any $N$ distinct members of that subset. The common trace forces worst-case average accuracy at most $1/N$ for any randomized decoder, attainable by guessing. Exact trace observations can distinguish a finite shortlist. The geometric premise supplies distinct continuations. Ambiguity of the report alone cannot supply them.

The three applications have different mathematical inputs. They concern a deterministic trajectory sampled at different scales, a set of possible spacetime extensions, and a family of unitary evolutions. The shared theorem concerns what a particular channel permits one to distinguish.

## Reproduction

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `lake env lean -j1 -DwarningAsError=true /path/to/CutReadout.lean` and `python3 -B cut_readout.py`. Eleven Lean statements check the peak inequalities, shrinking-box bound, finite decoder inequalities, exact global recovery with ambiguous readout, and disjoint-window construction. The application to countably many bins, optimization limit, repeated samples and source identifications are written arguments. The exact checks cover 216 artificial shell families, 864 maxima, 2,025 binary channel comparisons and 27 growing caps. They do not simulate the upstream systems.
