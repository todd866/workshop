# A reversible record that can be read throughout a long interval

[Lean](ClockPlateau.lean) · [Independent checks](clock_plateau.py) · Output · [Earlier timed write](CLOCK_TRANSFER.md) · [Stress model](CLOCK_STEALTH.md)

From stress to elapsed dust time calculates the leading induced covariance of two durations. It also derives the oscillator from a homogeneous gravitational constraint and checks how two finite quantum Hamiltonians differ.

Can a relationship become readable to several groups without a common read pulse? **Yes in this prepared, homogeneous quantum system.** Two rotors carry a relative sign. During a continuous interval, four disjoint groups of sixteen receivers each can read it with joint error below 0.21% at any one chosen instant. A single time-independent interaction does the writing. The same receiver measurement works everywhere in the interval. The lower and upper bounds on the time of interrogation matter. No sampling average or assumption of independent errors enters the guarantee.

There is a second result. The two relative orientations give zero mean stress throughout, yet the determinant of the pressure and density covariance is larger for counter-rotation. In this model the excess sets a speed limit on record formation.

This example assumes the dust geometry, the marked rotors, the preparation and a hierarchy of coupling strengths. The source relation exists initially. The calculation neither starts the universe nor selects a direction of time.

## 1. Two rotations and a passive receiver

Use the [cone quantisation](CLOCK_TRANSFER.md#3-one-interaction-for-the-whole-population) with ℏ=c=1, spatially flat dust a=Aτ², log conformal age y=log(τ/τ₀), and ω²=12ξ−9/4>0. There are N+2 angles over one radius q. Write m,s for the two source momenta and nᵢ for the receivers. The inverse angular metric is the quadratic form

    Q = N(m²+s²)/4 + ∑ nᵢ² + (m−s) ∑ cᵢ nᵢ.

Take R disjoint blocks of k≥2 receivers, N=Rk. Within every block cᵢ=2⁻ⁱ, i=1,…,k. Put

    S = ∑ cᵢ² = R(1−4⁻ᵏ)/3,       B² = (N+1)²/4 + 3N/2.

For arbitrary real momenta complete the receiver squares. The negative correction is (m−s)² S/4 ≤ (m²+s²) S/2. Hence S<N/2 suffices for strict positivity. The metric and the source comparison are specified before evolution. All couplings are internal. None is switched off.

Prepare the source signs m,s=±1, either definite or in superposition. All results below condition on the two branches. Each receiver starts in the equal superposition of nᵢ=±1, the X-positive state in that marked basis. A block reports co-rotation if **all** its X readings are positive and counter-rotation otherwise. No angular velocity measurement, sign of y or external phase at readout enters this rule. A common convention for X and the preparation surface y=0 are supplied. In the two branches the momentum words have identical uniform weights. The observable is the relative sign ms. Flipping both source directions gives the same test statistics by reversing all receiver momenta.

With L=∑ cᵢ nᵢ, the sectors have

    ν² = B²+(m−s)L,    Hν = [−∂q²+(ν²−1/4)/q²+ω²q²]/2,
    energies ω(2ℓ+1+ν),  ℓ=0,1,…

The radial input χ is the normalised ground state of H_B. For co-rotation every sector has ν=B. All groups remain X-positive with certainty. For counter-rotation the words acquire different phases. The exact radial evolution also depends on the word. The next argument controls that dependence uniformly in time.

## 2. Replacing the evolving radius with an explicit error

Under χ, ⟨q⁻²⟩=ω/B. In each sector,

    ⟨Hν⟩ − ω(1+ν) = ω(ν−B)²/(2B).

The excitation probability in that sector is at most (ν−B)²/(4B) by the gap 2ω. Replacing its entire radial evolution by χ times the ground phase exp[−iωy(1+ν)] changes the state vector in norm by at most twice the square root of that probability. This follows by subtracting the phases level by level. There is no error growing linearly with time in this replacement.

Using orthogonal angular labels, ν,B≥N/2, |ν−B|=2|L|/(ν+B) in the counter-rotating branch, and E L²=S, the squared norm error in the complete state is at most

    ε² = 8S/N³ ≤ 8R/(3N³).

This gives a uniform approximation in the full matter Hilbert space. We never assume different radial eigenbases coincide.

## 3. Continuous interval of readable agreement

Write D=2ᵏ and x=ω|y|/B. Fix a block and fix the spectator momentum signs. By reversing the order of the words if necessary, the D values entering ν²=B²+2L are exactly

    Lⱼ = r + (2j+1)/D − 1,    j=0,…,D−1,    |r|≤R−1.

This is binary expansion of the signed sum. The projection onto the block's original X-positive word in the phase approximation has amplitude equal in modulus to

    (1/D) ∑ⱼ exp(i B x νⱼ).

For the estimate only, extend the formula to j=D. All entries, including the extra endpoint, satisfy 3B/4 ≤ νⱼ ≤ 5B/4. Indeed −N ≤ 2Lⱼ ≤ 5N/4 and B²≥5N/2. The positive phase increments decrease and obey

    8x/(5D) ≤ Δⱼ = 4Bx/[D(νⱼ₊₁+νⱼ)] ≤ 8x/(3D).

For 0<x≤3πD/8 the upper bound is at most π. Here is the version of the [Kuzmin–Landau estimate](https://arxiv.org/abs/2002.05982) used in the proof. With zⱼ=exp(iBxνⱼ) write zⱼ=wⱼ(zⱼ−zⱼ₊₁), where wⱼ=1/2+i cot(Δⱼ/2)/2. The imaginary parts increase and are nonnegative. Telescoping gives a sum bounded in modulus by 1+cot(Δ_last/2) ≤ 1+2/Δ_last. Thus, uniformly in every spectator word, the block error amplitude is at most

    a(x) = 1/D + 5/(4x).

The spectator words are orthogonal. The probability of **any** block making an error in the approximate state is at most R a(x)² by the union bound. The joint failure event is a projection. Applying the state-vector error once to that projection gives the exact-state bound

    P(any wrong | counter) ≤ [√R a(x) + √(8R/(3N³))]²,    0<x≤3πD/8.

For R=4, k=16 the right hand side stays below 21/10000 throughout 64≤x≤24576π (upper endpoint about 77,208). This is a pointwise bound on a single joint read. Repeated interventions could change the state. It is not a claim about every result along a continuously monitored trajectory.

### How much precision is being used?

The weakest specified coupling halves with each extra receiver per block. The exponential endpoint is bought with a hierarchy of progressively smaller interactions. For perturbed weights c′ with Euclidean error η=‖c′−c‖₂ assume ∑|c′ᵢ|≤N/2 and ∑(c′ᵢ)²<N/2. The band estimate still holds for physical entries. B is unchanged. The two phase approximations differ in norm by at most 4xη/3, since

    B|ν′−ν| ≤ 4|L′−L|/3,        E[(L′−L)²]=η²,

and a chord is at most its arc. Replace the amplitude bound √R a(x)+ε by

    √R a(x) + √(8/N³)(√(R/3)+η) + 4xη/3.

At η≤10⁻⁵ in the four-by-sixteen example, the failure bound is below 0.35% throughout 64≤x≤1024 using the worst endpoint for each term separately. These are sufficient tolerances. A common rescaling of the couplings need not be as damaging as arbitrary perturbations. A finite first observation window leaves open later returns.

## 4. What mean gravity misses and stress fluctuations retain

Use the same homogeneous stress prescription and ordering as in [Clock Transfer §5](CLOCK_TRANSFER.md#5-mean-stress-during-the-write). Write J for radial dilation to avoid confusion with the word count D. With p_q the radial momentum in measure dq,

    K=Hν−ω²q²,      J=(q p_q+p_q q)/2,    β=12ξ−3/2,
    E=K+βJ,         P=(1−4ξ)K+(β−2ξ)J.

E and P are density and pressure multiplied by the common time-dependent factor 𝒱a⁴τ. Their symmetrised covariance matrix Γ uses real inner products of centred state vectors. The ratio of determinants below is the same for the physical stresses at a common epoch.

In either branch E[ν²]=B². Both stress means therefore vanish throughout by the earlier calculation. At preparation, K on the counter-rotating state differs from K on the co-rotating state by mL/q² in the common momentum basis. J is the same. The extra term has zero cross inner products with the unperturbed vectors since E L=0. From χ ∝ q^(B+1/2) exp(−ωq²/2),

    ⟨q⁻⁴⟩ = ω²/[B(B−1)],       V = ω² S/[B(B−1)].

Thus the (K,J) covariance starts at diag(ω²(B+1), B+1) for co-rotation. Counter-rotation adds V to its first entry. The unperturbed variances follow immediately by applying K and J to χ. The same V is the variance of the full log-time generator H in the counter-rotating preparation, since the radial part without the interaction has sharp energy ω(1+B).

These formulas persist at the level of determinants. Conjugation by sector evolution rotates the pair (K,ωJ) by 2ωy. The matrix entries of K on the two adjacent Laguerre diagonals are ω√((ℓ+1)(ℓ+1+ν)), with J obtained by multiplying the raising entry by −i/ω and the lowering entry by i/ω. The time-dependent phase of each raising entry is exp(2iωy). This gives the rotation on finite sums. The coefficients grow at most linearly, so the identity extends as a vector identity by truncation in the Hamiltonian graph norm. Our χ is in that domain since B>1 and q⁻²χ is square integrable. This reasoning uses covariances as quadratic forms and requires no fourth power of the Hamiltonian.

The rotation has determinant one. The fixed linear map from (K,J) to (E,P) has determinant 16ξ(3ξ−1/2) ≠ 0. Both factors cancel in the ratio. Hence at every epoch

    r = det Γ(E,P)_counter / det Γ(E,P)_co − 1
      = V/[ω²(B+1)] = S/[B(B²−1)].

For four groups of sixteen, r is about 3.41 × 10⁻⁵. This is an ensemble statistic of the assumed matter model. The covariance difference is already present at preparation, before any receiver has changed. There is no prediction of a measured metric fluctuation here. The Einstein equation sourced only by the mean sees no such difference.

### A speed limit for this record

In the opposing branch, let p_change(y) be the probability that any receiver gives X-negative. The projection onto that event annihilates the initial state Ψ. Subtract its common phase with E₀=⟨H⟩=ω(1+B). The spectral theorem and |exp(iu)−1|≤|u| give

    p_change(y) ≤ ‖[exp(−iyH)−exp(−iyE₀)]Ψ‖²
                ≤ y² V = (ωy)²(B+1) r.

The coefficient is sharp at the origin. Acting with H−E₀ on Ψ gives mLχ/q² times the uniform angular amplitudes. Each term in L flips exactly one X sign. The first derivative of the state lies entirely in the changed subspace after removing the common phase. Thus p_change(y)=y²V+o(y²). For the specific decoder in §1 every block being correct requires at least one change. This is a [quantum speed estimate](https://arxiv.org/abs/1705.08023) expressed in terms of a stress covariance ratio for this particular preparation and coupling. Nothing here identifies a universal minimum registration energy or an erasure cost.

## 5. What the interval costs in cosmic age

Write T=Aτ³/3, ℒ=log(T/T₀)=3Bx/ω on the expanding side. At preparation put U=M² H₀ V_phys,0 with reduced Planck coefficient M², initial Hubble parameter and initial physical box volume. Positivity of the **mean** tensor kinetic coefficient requires

    ω U > 2ξ(B+1)    iff    U > (B+1)[Bx/(2ℒ)+ℒ/(8Bx)].

For the four-by-sixteen example, at ω=1.5 the guaranteed window begins at log age ratio about 4345. Demanding instead ℒ=1 at the same x=64 gives a lower threshold for U of approximately 37,958.24, with ω=3Bx. This large rescaling changes the nonminimal coupling. The first point of a guaranteed interval need not be the earliest possible successful read. The model has no strong-coupling or gravitational stability analysis. Positivity in the mean leaves a radial tail with negative kinetic coefficient.

The same probabilities hold at y and −y because the prepared radial coefficients, receiver preparation and read projectors are real in the chosen momentum basis and the sector Hamiltonians are real. This symmetry applies to the reduced dynamics. Extrapolating to earlier dust ages can violate the positivity condition. A distinguished ready state and a long readable interval suffice for this record. The example supplies neither an irreversible arrow nor a formation process for the couplings. Its groups share one homogeneous degree of freedom. Disjoint quantum subsystems here are not spacelike separated regions.

## 6. What was checked

[ClockPlateau.lean](ClockPlateau.lean) checks 29 statements, including the finite complex sum estimate, the square-root spectrum grid bound, scalar excitation and perturbation estimates, covariance transformations, the conditional speed inequality, the age-volume equivalence and the strict numerical interval bound. The choice of metric, Hilbert-space construction, spectral and domain arguments, identification of the stress operator, probabilistic combination and cosmology are analytical inputs or arguments outside the Lean proof. No novelty claim is made.

[The Python checks](clock_plateau.py) use exact signed dyadic labels, 810 phase-bound cases, independent radial ladder calculations at five times with three cutoffs, and direct four-port probabilities. For the last check the two sectors in an overlap use different Laguerre bases. Expanding both in polynomials with parameter μ=(ν+ν′)/2 uses the coefficients (ν−μ)ⱼ/j! for a degree reduction by j, obtained by multiplying the generating series by (1−t)^(μ−ν). Their common weight is x^μ exp(−x). This integrates the truncated radial overlaps without identifying the bases. The output shows convergence diagnostics. The checks use floating point arithmetic, including the small-time check of the speed coefficient. Run with Python 3 and the standard library. The Lean file takes Mathlib with warnings treated as errors.
