# What can a clock tell us at a Cauchy horizon?

A clock can keep running smoothly across a boundary where the initial data cease to select a unique continuation. A separate clock can count infinitely many curvature oscillations on the way to a singular end. The two clocks belong to different observers.

This note uses the claims of OpenAI's [vacuum collapse series](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md#family-390) conditionally. The authors describe the collection as [raw research](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md). We checked an implication for scalar records in [TidalBranch.lean](TidalBranch.lean). We have not independently verified the gravitational construction.

A [smooth cylinder with a collapsing record](TIDAL_FOLD.md) illustrates a different mechanism. The recorded geometry develops unbounded curvature, yet the complete past still selects one future. Its nonzero Ricci curvature rules it out as a vacuum model.

## Which part of the headline survives?

[Paper I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf), Theorems A and B, pp. 2–3, makes three distinct claims in four spacetime dimensions.

* The smooth asymptotically flat vacuum data occupy a nonempty open set in a specified weighted Sobolev topology relative to the constraints. Small allowed perturbations can preserve the effect. Openness gives no population frequency. Compact incoming pulses with an exactly flat early region are dense in the specified open radiation family. The pulses carry energy. Exactly Minkowski data on an entire Cauchy surface would be a different problem.
* In the maximal globally hyperbolic development every event can signal future null infinity. Its retarded time has a finite upper endpoint in every direction. Along special falling and lightlike paths, curvature is unbounded as the remaining time or affine length runs out. Signals leave **before** the end, from events with arbitrarily large finite curvature. The claim requires no light ray to start at a singular point.
* The initial data determine their Cauchy development. The authors claim a continuum of inequivalent smooth vacuum extensions beyond it. The original surface ceases to be a Cauchy surface there. Smooth passage in the stated construction omits one horizon generator. The observers who can cross the regular portion form an open full-measure set of launches. They are distinct from the exceptional emitters that hit the curvature singularity.

This qualifies the usual claim that vacuum general relativity determines the future. It provides no probability distribution over extensions, prescription for picking one, quantum collapse mechanism or evidence that a particular astronomical black hole does this. [Paper VI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-VI-Black-hole-formation-and-the-concealment-of-vacuum-singularities-December-30-2026/paper.pdf) separately considers examples with a black hole. Formation and concealment have distinct thresholds in that family.

## A shared waveform before the end

[Paper V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-V-Stable-attractors-and-curvature-growth-in-vacuum-collapse-December-30-2026/paper.pdf), Theorem A, pp. 2–3, claims that after rescaling, a basin of initial data approaches one geometry. On distinguished emitters, the normalized curvature has the form

$$
\rho^\nu K(\rho)/A = F(\log\rho+B)+o(1).
$$

Here $\rho$ is the remaining proper time or affine length. The sign-changing periodic function $F$ and exponent $\nu$ are shared within a basin. Amplitude and phase can vary. Pick a positive and a negative point in one period $T$, and repeat them towards the end. On each sequence the remaining times have ratio $e^{-T}$. Eventually the signs agree with the selected signs, since the error tends to zero. Interleaving the sequences forces a sign change between successive opposite samples. Thus a continuous exact record resolves arbitrarily many alternations in finite elapsed time. No assumption of a sinusoid or one peak per cycle is needed. This does not count all zeros or supply an observer with advance knowledge of the endpoint.

This is a concrete way for one oscillatory pattern to recur across different histories. It leaves the phase offset free, uses the proper time of an existing metric and invokes no competition or inheritance. In particular a common waveform alone does not establish a synchronized population.

## How little can the futures differ?

Fix one of Paper I's typical launches and one transported rest axis. Translate proper time so that the crossing is at zero. Let $f_i$ be the scalar tidal reading in extension $i$. Assume the paper's smoothness on a common interval, agreement of every derivative at zero and locally isolated pairwise coincidences on the positive side.

**Exact resolution.** Take any finite list of distinct futures and any sufficiently short open interval of positive times. Around an interior point, each pair is distinct throughout a punctured neighbourhood. Intersect finitely many such neighbourhoods. A single time in the intersection separates the whole list on that axis. It can depend on the list. There is no asserted separation margin.

**Bounded error.** Fix a nonnegative integer $m$ and $c>0$. Allow pointwise absolute error $c t^m$ after crossing. There exists one positive window and a single record compatible with uncountably many extensions, even when the entire trace on that window is available.

Take the common degree-$m$ Taylor polynomial as the reported trace. Taylor's theorem gives each branch its own positive window on which its error fits the envelope. The windows of length $1/(n+1)$ suffice to cover all branches by countably many sets. One set must be uncountable. No decoder receiving that trace can be correct for all its compatible futures. A device choosing sample times from earlier readings is subject to the same obstruction, because the same complete trace is admissible.

The interval may shrink with the demanded precision. This is a worst-case guarantee for bounded errors. It does not quantify stochastic detector noise or say how long a real instrument must wait. The exact and bounded-error conclusions coexist. The nonuniqueness of the extensions is a separate geometric premise, never deduced from the ambiguity of measurements.

## Reproduction and formal scope

The [scope page](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/390.md) maps the [basic statement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CosmicCensorship.lean#L730-L734) and the [stronger branching statement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CauchyHorizonBranching.lean#L1723-L1728) to different challenges. The latter's `BranchObservation` gives the matching jets and pointwise separation premise. The challenge files specify targets. The [comparator configuration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CauchyHorizonBranching.json) names a [separate solution module](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/VacuumCollapse/CosmicCensorship/CauchyHorizonBranching.lean). Inspecting those files does not check their dependency graph.

Our standalone proof uses real functions on an open interval and assumes equality of the derivatives within that interval, which coincide with ordinary derivatives at its interior point. It checks the shared polynomial, Taylor remainder argument, uncountable overlap, decoding obstruction and finite exact separation. The geometric identification and sign argument above are written arguments.

With Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, from a matching Mathlib environment run `lake env lean -DwarningAsError=true /path/to/TidalBranch.lean`.
