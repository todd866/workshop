# Can a curvature tail keep supplying a shared clock?

[Lean](ClockTimelike.lean) · [Independent calculations](clock_timelike.py) · Output · [Common past](CLOCK_COMMON_PAST.md) · [Curvature from a field](CLOCK_RADIATION.md)

[Which geometries have a distance-independent tail?](CLOCK_TAIL_ECHO.md) classifies the spatially flat case for this scalar and reconstructs proper intervals from four untimed reflection events when the nonzero response varies.

[A reversible relay](CLOCK_RENEWAL.md) lets each pointer drive the next pulse. One field can sustain a noisy alternating phase, with a lower bound on cumulative squared amplification.

**A single pulse can leave the same continuing classical phase advance at every fixed comoving location after the wave passes. Repeated, individually distinguishable quantum readings of that pulse at strictly timelike separations have a dimension cost.** For n successful readings at fixed contrast, the rank of the field coupling directions must be at least n minus a constant. The sum of their squared strengths, normalized to unit source response, grows at least quadratically. Both orders are attainable in a finite Gaussian construction.

The direction count concerns distinct field species or independent copies with the same propagator. It does not count spatial dimensions, Fourier modes of one field, qubits or elapsed time. The bound is on fresh, local readings of **one old source**. A clock that regenerates its signal, carries forward a register, uses feedback or reads several probes jointly is outside the result.

## The physics input

Work in a fixed spatially flat 3+1 dimensional matter-dominated FLRW model with a(η) = Aη², η > 0 and c = ℏ = 1. This is a different expansion law from [the constant-H model](CLOCK_COMMON_PAST.md). That model counted signals on the light cone. A free massless minimally coupled scalar also propagates inside it. [Blasco et al., Eqs. 6 and 9](https://arxiv.org/pdf/1501.01650#page=3) derive the tail and its logarithmic integral. For every point of the first support strictly timelike before every point of the second, the commutator divided by i, in earlier-first order, is

    1 / [4π a(η) a(η′) η η′].

The light-cone term has no support here. For conformal coupling the entire timelike term is absent. Spatially normalized, smooth compact smearings preserve the displayed value. The temporal integration against proper time dτ = a dη makes each integrated charge proportional to ∫ χ(η) dη/η, with the coupling and 1/√(4π) included. A unit plateau between η₁ and η₂ contributes log(η₂/η₁), or one third of log(τ₂/τ₁) for proper age since η = 0. Smooth edges are understood for variance calculations.

A compact classical source therefore shifts the field in the interior by C/(aη). Its integral at a passive receiver keeps growing logarithmically for C ≠ 0. Every fixed finite patch eventually lies in the interior, with identical phase increments over a shared later interval. The source can cease while its field persists. There is no assertion of a permanently readable register or a uniform onset over infinite space.

## From one source to many local records

Use real linear smearings of commuting copies of this field. Within each window the profiles may differ across copies. The tail yields a vector of integrated charges. The commutator between two strictly ordered windows is the dot product of their charge vectors. Neither spacelike pairs nor windows crossing the light cone obey this rule in general.

Write G for the source generator with unit charge direction e, with source strength absorbed into the parameter s of exp(−isG). Compare settings s and s′ and put q = (s−s′)/2. Each receiver has a fresh qubit prepared along +X and a phase interaction exp(−i Z tᵢ Xᵢ/2), where Xᵢ is a field observable and Z is a Pauli operator. A precursor with zero source overlap has no direct contrast. Otherwise factor out its signed overlap tᵢ, leaving a normalized charge uᵢ with e·uᵢ = 1. Put uᵢ = e + zᵢ. For i < j,

    [G,Xᵢ]/i = 1,        [Xᵢ,Xⱼ]/i = uᵢ·uⱼ = 1 + zᵢ·zⱼ.

This last identity ties the result to the spacetime propagator. Different temporal shapes and an unlimited supply of spatial modes of the same species leave that identity intact. Ordering applies to the whole supports. Assume a regular Gaussian state with finite variances for these smearings. No particular vacuum is required. For the usual dust mode prescription the infrared integral can diverge, so a finite covariance needs an infrared-regular preparation. Adding a spatial momentum cutoff that changes the commutator would require a new calculation.

Let Vᵢ = Var Xᵢ in the initial field state. The trace distance of the two possible reduced states of receiver j is

    Dⱼ = |sin(q tⱼ)| exp(−tⱼ² Vⱼ/2) |rⱼ|,
    rⱼ = ∏_{i<j} cos(tᵢ tⱼ uᵢ·uⱼ / 2).

Take the qubit off-diagonal element. The source displacement multiplies it by a phase of magnitude |s tⱼ| in radians. The Gaussian characteristic function gives the exponential. Tracing each unused earlier qubit averages two opposite displacements. The two phases give the cosine, and successive averages multiply because the relevant commutators are scalars. Time ordering inside a single window adds at most a scalar phase since Z² = I. See [Tjoa on simple-generated interactions](https://arxiv.org/abs/2207.01141). Unconditioned earlier outcomes and equal-amplitude input qubits matter for this particular product. The bound below only requires |rⱼ| ≤ 1.

For equal priors the best single-receiver success probability is (1+Dⱼ)/2. Using |sin x| ≤ |x| and y exp(−y) ≤ 1/e gives

    Vⱼ Dⱼ² ≤ q²/exp(1).

Thus all successful windows with Dⱼ ≥ ε > 0 have Vⱼ ≤ V = q²/(exp(1) ε²), even when gain varies. One may instead use a tighter variance ceiling established by calibration. The next noise bounds require only finite second moments. Gaussianity is used to pass from contrast to that ceiling. Vanishing individual contrast does not imply vanishing information in the entire record.

## Four windows force a cost

Write Ω(X,Y) = [X,Y]/i and E(X,Y) for the inner product of the transverse charges z. Both extend bilinearly on the space of smearings augmented by their charge labels. On the selected ordered family define

    B(X) = Var X + E(X,X)/2.

For four normalized consecutive entries a,b,c,d let m be their mean. Use the three orthogonal contrasts (a+b−c−d)/2, (b+c−a−d)/2 and (a−b+c−d)/2. The sum of the four variances is four times the variance of m plus the three contrast variances. The first two contrasts have commutator divided by i equal to

    1 + [E(a,b) + E(b,c) + E(c,d) − E(a,d)]/2.

Their summed variance is at least this by the uncertainty inequality. The auxiliary fields cannot cancel the term for free. With x,y,u,v the four transverse vectors and z̄ their mean, four times

    ‖x‖²+‖y‖²+‖u‖²+‖v‖² + x·y+y·u+u·v−x·v − 4‖z̄‖²

equals 2‖x−v‖² + ‖x−v+y−u‖² + 2‖y+u‖². It follows that

    B(a)+B(b)+B(c)+B(d) ≥ 4 B(m) + 1.

Averages over disjoint consecutive groups obey the same ordered commutators. Repeating k times gives at least one B ≥ k/4 among **any** 4ᵏ selected readings. In an infinite sequence B must tend to infinity, as otherwise one could select an infinite bounded subsequence. In one field z = 0. There the single-receiver contrast necessarily tends to zero, even if every earlier probe is omitted in evaluating each readout. A fixed finite number of extra species also proves insufficient by the next argument.

### A sharper check in one field

For n even, the real skew matrix S with entries +1 above the diagonal and −1 below has eigenvectors proportional to (1,z,…,zⁿ⁻¹) with zⁿ = −1. Its eigenvalues are (1+z)/(1−z). Positivity of the quantum covariance Vmat + iS/2 and its conjugate in this eigenbasis gives trace Vmat ≥ tr |iS|/2. The real covariance |iS|/2 attains the trace bound and has equal diagonal entries. It defines a Gaussian preparation on the finite nondegenerate canonical subspace. Hence the smallest possible maximum variance on that family is

    (1/(2n)) Σ_{j=0}^{n−1} |cot((2j+1)π/(2n))|.

This comparison optimizes a different state for each finite n. At t² = 2π all earlier-probe cosines have magnitude one, but at least one of 64 readings still has fringe magnitude at most 0.006891. Perfect cancellation of the probe disturbance does not remove the field noise.

## Coupling and dimension bounds

Suppose n selected windows have variance at most V. Write wᵢ = 1/‖uᵢ‖² ∈ (0,1]. The pair uncertainty inequality gives |uᵢ·uⱼ| ≤ 2V at distinct indices. For any consecutive block of total weight S ≥ 1, form the average with coefficients wᵢ/S. It has unit source projection, variance at most V by convexity, and squared charge norm at most

    (Σ wᵢ² ‖uᵢ‖²)/S² + 2V ≤ 1 + 2V.

Its B is at most 2V. If the total weight reached 2·4ᵏ, cutting at successive even cumulative weights would give 4ᵏ such blocks. Each overshoot is at most one. The four-window theorem would require 2V ≥ k/4. Therefore for any integer k > 8V and C = 2·4ᵏ,

    Σ wᵢ < C,                 Σ ‖uᵢ‖² ≥ n²/C.

The second inequality follows by Cauchy–Schwarz. For nonzero contrast Dᵢ ≥ ε we also have |tᵢ| ≥ ε/|q|. Thus the unnormalized integrated charges have the corresponding quadratic floor times ε²/q². This is a sum of squared couplings. It has no automatic conversion to joules, erasure heat or an arithmetic complexity exponent.

Let R be the Gram matrix of unit directions uᵢ/‖uᵢ‖. Its diagonal is one and its squared off-diagonal entries are at most 4V² wᵢwⱼ. Each missing rank contributes one to the squared Frobenius distance from identity, by the real spectral theorem. Consequently

    n − rank R ≤ ‖R−I‖²_F ≤ 4V² C².

This is an asymptotic statement at fixed V. The constant can be enormous. For example, with V = 0.1 we can take k = 1 and C = 8, giving rank ≥ n−2. With V = 1 the same argument takes k = 9 and becomes very loose. The calculation makes no prediction of the spatial dimensionality of our universe.

## Two readings and the cost of preparing the source

Is a large supply of fields enough on its own? For two windows there is a separability test. The bipartition or multipartition here is by **field species**, with a specified independent coupling basis. The test concerns the preparation before the source pulse. It makes no assertion that the qubits themselves become entangled.

Suppose the initial state is a product across the finitely many species, or a probabilistic mixture of such products with finite moments. Label species by a. Let wₐ be the squared component of the unit source direction, so Σ wₐ = 1. These weights differ from the reciprocal costs in the preceding section. Let zₐ and yₐ be the species contributions to the commutators of the two normalized windows with the source in earlier-first order. Each sums to one. Write dₐ,vₐ,bₐ for the within-product variances of the source and the two readout components, averaged over the mixing law. The sums are bounded above by the actual variances D = Var G, V₁ and V₂ respectively. This uses variance decomposition, including the nonnegative variance of the conditional means.

Robertson's inequality and Cauchy–Schwarz under mixing give

    zₐ² ≤ 4 dₐ vₐ,       yₐ² ≤ 4 dₐ bₐ,       (zₐ yₐ)² ≤ 4 wₐ² vₐ bₐ.

The third relation uses the same timelike propagator for the two windows. Their species commutator multiplied by wₐ equals zₐ yₐ. Put rₐ = zₐ²/vₐ and sₐ = yₐ²/bₐ, using zero for a zero denominator since the corresponding numerator then vanishes. Each ratio is at most 4dₐ and their product is at most 4wₐ². At least one is at most 2wₐ. Summing and applying Cauchy–Schwarz to each unit response gives

    1/V₁ + 1/V₂ ≤ 4D + 2,          (V₁+V₂)(4D+2) ≥ 4.

Violation excludes the stated separable preparations, including classical correlations. The source variance needs independent calibration in the same preparation. A receiver variance alone is insufficient. This is an application of [local uncertainty witnesses](https://arxiv.org/abs/quant-ph/0212090) to the ordered source and two receiver supports. The criterion is sufficient for detecting entanglement and is not necessary. It uses second moments and requires no Gaussian visibility assumption.

## A finite construction and a matched control

For n species take e = (1,…,1)/√n. Couple window j to species j alone with uⱼ = √n times its unit basis vector. This gives rank n and total squared normalized coupling n². The Xⱼ mutually commute. Each is canonically paired with a conjugate Pⱼ equal to minus that species' contribution to the source G. In these coordinates [Xᵢ,Pⱼ] = i δᵢⱼ and G = −ΣPⱼ. They form a finite symplectic subspace of the smeared field algebra. Put

    Σₓ = (1/50) I + (2/25) 11ᵀ,       Σₚ = Σₓ⁻¹/4,       Σₓₚ = 0.

Here 1 is the all-ones column. This is a pure Gaussian covariance with ℏ = 1. It can be tensored with a regular Gaussian state on the symplectic complement. For Gaussian covariance and partial transpose conventions see [Weedbrook et al.](https://arxiv.org/abs/1110.3234), adjusting the vacuum variance to 1/2. We assume access to such a preparation. We have no uniform bound on its energy, no local preparation protocol and no single state realizing the whole sequence of n.

Each variance is 1/10, and D = n/[4(1/50 + 2n/25)] stays below 25/8. With tᵢ = 1 and q = π/2 the individual trace distance is exp(−1/20) for all receivers. Their readings need not be independent. At n = 2, D = 25/9 and the separable expression is **118/45 < 4**. As a second check the smaller partially transposed symplectic eigenvalue is 1/6. The two normal modes have position variances 9/50 and 1/50 and partial transposition exchanges their momentum variances.

A separable control prepares each position with independent variance 1/50 and gives all of them one common classical Gaussian displacement of variance 2/25. Conjugate variances are each 25/2 and independent. This gives **exactly the same joint X law** for each source setting. All qubit readouts from the specified commuting couplings agree, even under a joint measurement. Yet at n = 2 the control has D = 25. The difference lies in fluctuations conjugate to the common signal. D is the variance of the pulse generator, not the energy expended.

## Scope of verification

[ClockTimelike.lean](ClockTimelike.lean) was checked with Lean 4.36.0 and Mathlib fc4f59e5. The file proves the four-window inequality from the stated forms, the recursive subsequence result, loss of distinguishability for bounded transverse cost under the supplied Gaussian formula, the variable-weight pooling argument, the spectral rank and squared-coupling bounds, and the separability comparison from the local uncertainty inequalities. Its inputs include real bilinear forms with positivity, symmetry and uncertainty, and the ordered commutator identity. The spacetime propagator, field representation, detector reduction, Gaussian state construction, single-species exact optimum and averaging under separable mixtures are analytical. No priority claim is made.

[The checks](clock_timelike.py) verify 6,561 signed Gram identities, six exact covariance examples and 300 separable preparations with rational arithmetic. They also trace 4,095 sign branches numerically and evaluate the single-species optimum. They do not solve field dynamics on an evolving unknown geometry.

The mechanism uses an already expanding universe, ordered receiver supports and prepared quantum states. It leaves the emergence of spacetime, the selection of three spatial dimensions, gravitational backreaction and autonomous renewal of a common clock open. In particular a reversible relay that generates a new carrier at each step changes the ordered commutator premise. That is a concrete way to test the boundary of the result.
