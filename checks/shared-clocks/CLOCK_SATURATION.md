# Can repeated attempts compensate for a limited clock relay?

[Lean](ClockSaturation.lean) · [Independent checks](clock_saturation.py) · Output · [Linear relay](CLOCK_RENEWAL.md) · [Seed opportunities](CLOCK_SEED.md)

[Adaptive recruitment](CLOCK_RECRUITMENT.md) distributes the cost across a growing row of receivers. In a prepared field the population mean eventually alternates forever without a source pulse, although each fixed panel errs infinitely often.

**A clock can be rare to start and impossible to sustain. Those probabilities enter separately.** In a chain of reversible receivers with fresh vacuum noise, bounded average output energy gives zero probability of eventually keeping every beat of a prescribed alternating phase. Countably many candidate chains still have zero probability of doing so, even if they are correlated. There is also a limit for imperfect clocks. The entire late position record eventually loses the ability to distinguish two founder phases.

A nonlinear feedback rule can instead keep every beat correct with probability at least 99% in a specified field state. For N handoffs its total expected output pointer energy grows as N log N. This order is optimal for either of the two success criteria within this relay class. The resource here is **the sum of energies in distinct outgoing pointers** in fixed oscillator units. It is neither entropy production nor net work after recovery. The result concerns one prescribed route. It leaves open recruitment with redundancy, changes of architecture and autonomous seed formation.

## 1. The signal that is handed on

Use the [linear relay's field and apparatus assumptions](CLOCK_RENEWAL.md#1-field-and-apparatus). In a spatially flat dust universe, the massless minimally coupled scalar has a timelike commutator independent of comoving distance inside the light cone. See [Blasco et al., equations 6 and 9](https://arxiv.org/pdf/1501.01650#page=3). In conformal time η > 0, a(η) = Aη². For ordered, strictly timelike separated smearings the real bracket Ω(U,V) = [U,V]/i is the product of their signed charges. A unit-integral comoving spatial profile and proper-time switching χ have charge ∫χ(η)dη/(√(4π)η). Use smooth compact windows of unit charge

    T₀ = G,   T₂ⱼ₊₁ = Xⱼ,   T₂ⱼ₊₂ = Bⱼ.

Apply exp(i s G), then at each station exp(−i Pⱼ Xⱼ) and exp(i fⱼ(Qⱼ) Bⱼ) in that order. Each fresh pointer is in its ground state, [Q,P] = i and Var Q = Var P = 1/2. Field and pointers start independently. The field is centred Gaussian. We supply the gate schedule and compensate the gate-local phases from time ordering, including the phase proportional to fⱼ(Qⱼ)². For the comparisons use the same real feedback functions for either source sign, with no separate memory or access to that sign. Every finite circuit is unitary.

The earlier gates have added a common shift Dⱼ to all later field windows. The exact position records Yⱼ and their increments obey

    D₀ = s,      Yⱼ = Dⱼ + Xⱼ + Qⱼ,      Dⱼ₊₁ = Dⱼ − Pⱼ + fⱼ(Yⱼ),
    Yⱼ₊₁ = Yⱼ + fⱼ(Yⱼ) + Nⱼ,
    Nⱼ = Xⱼ₊₁ − Xⱼ + Qⱼ₊₁ − Qⱼ − Pⱼ.

The initial Y₀ and all the Nⱼ commute. For adjacent differences the field contributes i and the pointer contributes −i. Separated differences have zero bracket and the first difference has the same cancellation with Y₀. The corresponding Weyl operators commute, so the recurrence uses ordinary functions of jointly measurable observables. In particular this conclusion survives nonlinear feedback.

For the position law only, sample the real centred Gaussian ξ with the symmetrized X covariance and independent qⱼ,pⱼ of variance 1/2, all Gaussian. Substitution for X,Q,P gives exactly the joint Gaussian law of Y₀ and the innovations, hence the full nonlinear position law. This construction does not jointly measure noncommuting inputs or posit classical dynamics for the conjugate observables.

## 2. Infinitely many attempts

Fix either founder sign and any prescribed sequence of target signs. Let ρ > 0 be a lower bound on the probability that all N handoffs meet their targets. Put eⱼ = E Yⱼ². Condition in the position sampler on the entire ξ and q sequences and all p before step j. Success through step j is already decided and

    Yⱼ₊₁ = Mⱼ − pⱼ,       E Mⱼ² = eⱼ₊₁ − 1/2.

The fresh noise remains independent under this conditioning. At least ρ/2 of the original probability mass has survived with Mⱼ² ≤ 2eⱼ₊₁/ρ, by the second-moment inequality. On the unit interval of wrong sign next to zero the conditional density is at least exp(−2−2Mⱼ²)/√π. Thus the mass mⱼ of first failures at this handoff obeys

    mⱼ ≥ c ρ exp(−4eⱼ₊₁/ρ),       c = exp(−2)/(2√π).

First failures are disjoint. Using 1+x ≤ exp(x) with x = log(cρN) − 4eⱼ₊₁/ρ and summing gives

    Σⱼ₌₁ᴺ eⱼ ≥ (ρN/4) log(cρN).

Under a cap Σ eⱼ ≤ N b this requires cρN ≤ exp(4b/ρ). No fixed positive ρ can survive all horizons. The same argument applies starting at any fixed later index, since a bounded prefix average implies a bounded average on that tail. A countable union over possible last errors and both signs still has probability zero. This rules out eventual perfect alternation, including after an arbitrarily long transient.

For countably many specified attempts each satisfying these hypotheses, the union remains null. This does not rule out selecting an infinite path in a branching network with uncountably many paths. Nor does it say that clocks with occasional errors are useless. The next test addresses that weaker task.

## 3. Recovering just one bit from all late records

Compare equal priors on s = ±A₀. Write eⱼ for the average of the two second moments. Suppose the total variation distance between the two laws of (Yₙ,Yₙ₊₁,...) is at least δ > 0 at n = N. Equivalently the best decision from these positions succeeds with probability at least (1+δ)/2.

Couple the two samplers with the same ξ and q. Whenever their shifts agree, keep the shifts together. Otherwise condition as in §2, now including the two joint past histories. The next shifts are Gaussian with means Dⱼ± + fⱼ(Yⱼ±) and variance 1/2. Call the difference of those means Δ. Place the pointwise minimum of the two densities on coincident outcomes, sampling the residual laws separately. This preserves the correct fresh marginal noises. It is a mathematical comparison of two possible preparations.

Once the shifts meet, every later readout agrees in this coupling. At each prior step at least δ probability mass must therefore still be apart. Conditional expectation of the next position difference is Δ, because ξ and q are shared. Consequently

    E Δ² ≤ E (Yⱼ₊₁⁺ − Yⱼ₊₁⁻)² ≤ 4eⱼ₊₁.

At least δ/2 of the total mass remains unmatched with Δ² ≤ 8eⱼ₊₁/δ. On the interval of radius one around the midpoint, both densities are at least exp(−2−Δ²/2)/√π. The first-meeting masses now obey the same lower bound as the first-failure masses with ρ = δ and c = exp(−2)/√π. The same summation proves

    Σⱼ₌₁ᴺ eⱼ ≥ (δN/4) log(cδN).

Thus bounded average output energy forces the total variation of the entire late position record to tend to zero. The bound allows any decision rule on those positions, including use of their correlations. Earlier stored records, other quadratures and joint access to the field are outside this comparison.

## 4. A field preparation with uniformly bounded differences

The upper bound needs bounded fluctuations of local differences, even as the fields themselves fluctuate more. Here is one continuum realization on noncompact spatial slices.

Choose the T windows in a bounded comoving ball at geometrically increasing conformal times, with gaps large compared with the ball's diameter. In a narrow time band earlier than G place compact auxiliary tests Hᵢ of charge −1. Place H₀ inside every past cone. For i ≥ 1 put Hᵢ in the radial gap outside the past cones of Tᵢ₋₁ and inside those of Tᵢ. All these assertions concern the full supports. One can use centres on a ray with arbitrarily large initial spacing, small fixed radii and a sufficiently short auxiliary time band. Then the Hᵢ are mutually spacelike and

    Ω(Tⱼ,Hᵢ) = 1 if j ≥ i, otherwise 0.

The minus sign of the charge accounts for the reversed time order. Set Z₀ = T₀, Zᵢ = Tᵢ − Tᵢ₋₁ for i > 0, H₋₁ = 0 and Lᵢ = Zᵢ − Hᵢ₋₁. The Z have bracket +1 with their next neighbour and zero past that. The L and H form canonical pairs, Ω(Lᵢ,Hⱼ) = δᵢⱼ with both like brackets zero.

For any compact test U take the symplectic projection

    ΠU = Σᵢ [Ω(U,Hᵢ)Lᵢ − Ω(U,Lᵢ)Hᵢ].

On each compact support class this sum is uniformly finite. Hᵢ eventually lies spacelike to the compact set, and every sufficiently late Tᵢ has the same bracket with U by timelike separation and equal charge. Thus the differences cancel. The projection is defined on the field test space modulo the equation of motion.

Put product oscillator vacua on the canonical pairs. On the symplectic complement use the restriction of a centred Gaussian Hadamard state, with zero cross covariance between the two sectors. For existence see [Gérard and Wrochna](https://arxiv.org/abs/1209.2604). This defines a positive Gaussian state with the original commutator by symplectic splitting. On each compact product the two-point function differs from the reference by finitely many smooth terms. Indeed the causal propagator smeared against a smooth compact test is smooth, as is a Hadamard two-point function smeared in either argument by the [wavefront set condition](https://arxiv.org/pdf/1412.5945#page=49). The new state is therefore locally Hadamard. No homogeneity, low preparation cost or finite global energy follows. The choice is tailored to the entire window schedule.

Since Zᵢ = Lᵢ + Hᵢ₋₁, the Z have zero symmetrized cross covariance, with variance 1/2 at i = 0 and 1 otherwise. Adjacent Z still do not commute. Directly,

    Var(Y₀) = 2,    Var(Bⱼ−Xⱼ) = 1,    Var(Xⱼ₊₁−Xⱼ) = 2,
    Var(Nⱼ) = 7/2,  Cov(Nⱼ,Nⱼ₊₁) = −1/2.

## 5. Matching the lower bound

Use an odd C² function S bounded by one, equal to 1 for t ≥ 1. For example use (15t − 10t³ + 3t⁵)/8 inside [−1,1] with constant continuations. Let v = 7/2, K ≥ 3 and

    Aⱼ² = 8v log(K(j+1)(j+2)),    s = ±A₀,
    fⱼ(y) = −y − Aⱼ₊₁ S(2y/Aⱼ).

The deterministic part of the next position saturates. The feedback function itself includes a linear cancellation. If the present sign is correct and |Yⱼ| ≥ Aⱼ/2, then |Nⱼ| ≤ Aⱼ₊₁/2 guarantees the opposite sign with the same relative margin. For the initial reading use |Y₀−s| ≤ A₀/2. Each of these noise bounds at index i fails with probability at most

    2 exp(−Aᵢ²/(8v)) = 2/[K(i+1)(i+2)].

The sum telescopes to 2/K. With K = 200 a single fixed source gives at least 99% probability of the correct phase at every handoff simultaneously. No independence between innovations or conditioning on past survival is needed. In particular the single-position contrast is at least 0.98 at every index.

For j ≥ 1 the unconditional position second moment is at most 2Aⱼ² + 2v even on trajectories with previous errors. Check the other quadrature as well. Conjugation gives

    P′ⱼ = Pⱼ + f′ⱼ(Yⱼ) Wⱼ,     Wⱼ = Bⱼ + Dⱼ − Pⱼ
                                 = Yⱼ + (Bⱼ−Xⱼ) − Qⱼ − Pⱼ.

Here Wⱼ and Yⱼ commute as the field and pointer just after receipt. The bounded derivative follows from Aⱼ₊₁² ≤ 2Aⱼ², so |f′| ≤ 1 + 4 sup|S′| = L suffices. The state norm triangle inequality gives E Wⱼ² ≤ 4(eⱼ+2) and E (P′ⱼ)² ≤ 1 + 8L²(eⱼ+2). With fixed-frequency pointer Hamiltonian (Y² + P′²)/2 the summed expected energy is O(N log N). Sections 2 and 3 give the matching lower order through position alone. These estimates do not count the controls, pump, global field preparation or gravitational backreaction.

## 6. Scope and checks

[Lean](ClockSaturation.lean) checks 20 scalar and discrete statements. They include the canonical and innovation bracket identities, error propagation, the Gaussian exponent comparisons, the mass and summation inequalities, finite horizon, telescoping schedule and growth estimates. The spacetime construction, quantum conjugation, joint probability law, coupling argument and physical energy interpretation are analytic arguments outside Lean.

[The script](clock_saturation.py) independently constructs 130 field windows in canonical coordinates, checks 4,225 bracket and covariance pairs, and compares 401 exact-form Gaussian overlaps numerically with the lower bound. It also runs paired finite simulations. Both the fixed initial target and growing target passed every beat in 1,000 draws of 1,000 handoffs. A fixed target of 6 after the seed gave 165 flawless histories and 514 correct final signs. The first two finite runs cannot distinguish the different infinite-horizon conclusions.

[Clock Seed §6](CLOCK_SEED.md) concerns the chance of establishment across opportunities. To combine the two models one needs a law for generating prepared relays and funding successive handoffs. A countable supply of seeds cannot repair a zero probability of persistence for each specified chain. A positive conditional chance of establishment with divergent cumulative hazard would suffice after a chosen starting cut. Neither the preconditions for that cut nor the birth of spacetime follow from a relay built on an existing spacetime.
