# Can a clock protect its territory by weakening its own probes?

[Lean lemmas](ClockProduct.lean) · [Numerical controls](clock_product.py) · Output · [Previous area calculation](CLOCK_TERRITORY.md) · [Local field construction](CLOCK_LOCAL.md)

A single shared quantum mode can produce the inverse-area law previously put into the probe strength by hand. The cost of a probe in the signal field then falls as the area of the expanding front grows, even after all earlier probes have disturbed both systems.

There is a sharp limitation. Give that controller a local quantum component of amplitude εₘ in the mth two-layer block. For the apparatus and propagation rule below, the dividing line is

    Σₘ εₘ² < ∞.

If the sum diverges, the founding clock loses almost every limiting direction with probability one, for every normal input state in the regular field model. For a finite sum, indefinite survival along each ray has a nonzero probability in every faithful input state. For the specific pure Gaussian preparation below, small finite sums give a quantitative guarantee of large surviving area. The same series determines whether the cumulative mean work supplied to the signal field at sites dangerous to a typical ray is finite in that preparation.

For example, 0.01/m and 0.01/√m start at the same strength and both tend to zero. The first gives a probability above 98.6% of keeping more than 99.9% of directions in our calibration. The second gives zero surviving area almost surely in the infinite limit. These are asymptotic model bounds. They do not predict a timescale for the loss of a physical domain.

## 1. One fixed interaction

Use the geometry and initial founder of [Clock Territory, §1](CLOCK_TERRITORY.md). The front has limiting comoving radius one in a 3+1 de Sitter flat slicing with H=ℏ=c=1. Layer j has scale factor aⱼ=exp j. Let r=1/32. In block m≥1 use the matched probe centres at layers 2m and 2m+1 already specified there. A probe about y on layer j endangers direction ξ if |ξ−y|<1/aⱼ. A nonvacuum outcome counts as an incompatible proposal. Keep all gates active regardless of earlier outcomes.

Fᵢ and Lᵢ are normalised averages over the same proper ball in two different free scalar fields. The index i includes site and layer j. Both fields have squared mass M=2 and minimal coupling. Their operator algebras commute. For a matched pair of sites 1,2, the forward commutators [F₁,F₂]/i and [L₁,L₂]/i are positive and exceed 1/2. Here i in the divisor is the imaginary unit. The sign follows from the positive light-cone kernel of the rescaled massless equation, with [φ,π]=i. See [the ball calculation](CLOCK_LOCAL.md) and [Chu, Eq. 62](https://arxiv.org/pdf/1310.2939#page=15).

Add one common canonical pair [Q,Π]=i commuting with both fields. Use the controller

    Gᵢ = aⱼ⁻¹ (Q − aⱼ⁻¹ Π) + eⱼ Lᵢ,       e₂ₘ = e₂ₘ₊₁ = εₘ ∈ [0,1].

The shared term is a single oscillator truncation. For the canonically rescaled field χ=aφ, M=2 gives χ″−Δχ=0 in conformal time η=−1/a. The spatially constant solution is Q+ηΠ. This explains both powers of a. We absorb a finite cell normalisation into the coupling. This common degree of freedom is an explicitly shared device. It would violate microcausality if interpreted by itself as a local field at every site. No normalisable constant wave on all of ℝ³ is assumed. For the background rescaling see [Pérez-Nadal, Roura and Verdaguer](https://arxiv.org/pdf/0806.2634#page=6).

At each site use exactly the unitary

    Uᵢ = exp(−i √2 λ Fᵢ Gᵢ Pᵢ),        ℓ=λ²>0,

where Pᵢ is a fresh probe momentum of vacuum variance 1/2. The two field factors commute strongly, so their product and its bounded functions are defined by joint spectral calculus. The figures below use ℓ=r³/20. The gate coefficient is constant. The choice of which modes the device admits, including any taper εₘ, is supplied separately.

The vacuum amplitude is Kᵢ=exp(−ℓ Fᵢ² Gᵢ²/2). The [earlier linear gate](CLOCK_MONITOR.md) uses the same probe convention. Here [F₁G₁,F₂G₂] is generally operator-valued. The earlier scalar commutator formula cannot be applied to those products.

## 2. A uniform uncertainty bound for two products

For one matched pair let c=[F₁,F₂]/i and d=[G₁,G₂]/i. With R=1/a₂ₘ and S=1/a₂ₘ₊₁,

    c ≥ 1/2,       d = RS(R−S)+εₘ² [L₁,L₂]/i ≥ εₘ²/2.

In the regular representation of these two independent canonical pairs one can write F₁=√c Q₁, F₂=√c P₁ and G₁=√d Q₂, G₂=√d P₂, with an arbitrary spectator Hilbert space. The same calculation covers a purely local second field Gᵢ=Lᵢ by dropping the shared term. Put t=ℓcd. The two silent filters now multiply in position and momentum by

    T(x,y)=exp(−t x²y²/2),          R̂(ξ,η)=exp(−t ξ²η²/2).

We need a bound uniform over entangled inputs and over arbitrarily large squeezing along either axis. The set |xy|≤δ has infinite area, so a bound by the area of a rectangle in the full plane would be insufficient.

### Split the intermediate Fourier plane

Take δ=π/9 and a vector u in L²(ℝ²). Use unitary angular-frequency Fourier transforms. Write N=‖u‖², x₀=‖1_{|xy|>δ} u‖ and y₀=‖1_{|ξη|>δ} û‖. We claim

    N ≤ 9(x₀²+y₀²).

Transform only x. In the resulting (ξ,y) plane, split into the two wedges |ξ|≤|y| and |ξ|>|y|. Their L² norms are a and b with a²+b²=N.

* In the first wedge keep |xy|≤δ. At fixed y≠0 the input interval has length 2δ/|y| and the output interval has length 2|y|. Cauchy–Schwarz applied to the Fourier integral bounds the squared norm by the product of these lengths divided by 2π times the input squared norm. This factor is 2/9. Integrate over y. The discarded input contributes at most x₀ in norm by Plancherel.
* In the second wedge start from û and invert only η. At fixed ξ≠0 the input interval has length 2δ/|ξ| and the output interval length 2|ξ|. This time the discarded norm costs at most y₀.

Hence a≤√(2N/9)+x₀ and b≤√(2N/9)+y₀. The inequality (v+x)²≤3v²/2+3x² gives the claim. The exceptional axes have measure zero. The scalar norm estimate extends componentwise to spectators.

### Apply the bound after the first interaction

For a unit input ψ set u=Tψ and let P=‖R̂ û‖² be the joint silence probability. Write D=1−exp(−tδ²). Since |T|≤1, the first loss satisfies 1−N≥D x₀², with x₀ measured on the filtered vector. Similarly N−P≥D y₀². Consequently

    P ≤ 9/(9+D).

This bound is strictly below one for t>0. It has the correct small-t order. For a product vacuum input the first loss is at most t/4 by 1−exp(−v)≤v. The norm change under T is at most √t/2. The second loss is at most (√t/2+√t/2)² by applying the second loss operator (1−R̂²)^(1/2) to the initial and changed vectors. Thus the optimal two-probe failure probability lies between D/(9+D) and 5t/4.

Each layer's gates commute at equal time. To evaluate one pair after arbitrary past outcomes, apply unselected first-layer gates first and trace their probes. Apply unselected second-layer gates last and trace them. The bound holds for the resulting input however much correlation is present. This argument uses only one pair in each block. Coupling many pairs to the same oscillator would invalidate a naive multiplication of their probabilities within the block.

## 3. The divergent case

Let Bₘ denote the disjoint small caps of radius exp(−1−2m)/2 around the chosen directions in block m, taken together. Both sites of the corresponding pair endanger every ray in its small cap. By [the packing argument](CLOCK_TERRITORY.md), in any fixed cap U, all sufficiently late Bₘ occupy at least a fraction f=exp(−2)/576 of U.

Write zₘ=εₘ². If Σ zₘ diverges, then Σ zₘ 1_{Bₘ}(ξ) diverges for almost every ξ. To see why, suppose there were a positive-area set where this sum was bounded by a finite K. Choose a density cap where the set occupies more than 1−f/2 of the area. On a sufficiently late finite block interval of total weight W, the average sum over that cap is at least fW. It is also at most K+fW/2, which fails for large W. Take the countable union over integer K. No independence or equidistribution of successive nets is needed.

For b=ℓ/4, t≥bzₘ. Hence D≥C₀ zₘ with C₀=bδ²/(1+bδ²) by exp(v)≥1+v. The pair bound is at most exp(−C₀ zₘ/10). Multiply conditional bounds over the blocks where a fixed ray belongs to Bₘ. For almost every ray they force the probability of indefinite survival to zero. Integrate over directions to get zero surviving area almost surely. Exceptional rays remain possible. The argument also works for the purely local controller G=L with zₘ=1.

## 4. The finite case with all probe disturbances

Use a product preparation of the two conformal vacua and a centred oscillator with covariance I/2 in Q,Π. The free ball variance is V=9/(16π²r²)<59 from [Clock Territory, §3](CLOCK_TERRITORY.md). Work with unconditional moments. Define Eⱼ=exp(−2j), hⱼ=Eⱼ/59+eⱼ² and H=Σⱼ≥₂ hⱼ. For a site i in layer j let Aᵢ=√⟨Fᵢ⁴⟩ and Bᵢ=√⟨Gᵢ⁴⟩ just before the interaction, including every earlier pulse. Before any pulse, the corresponding quantities are bounded by 103 and 103hⱼ from the Gaussian fourth moment.

For a target quadrature X from the F family, a gate at an earlier site k changes it by ±λ c Gₖ Z, where c=[X,Fₖ]/i is scalar and Z=√2 Pₖ has moments 0,1,0,3 through order four. The roles exchange for a target from the G family. At this step X commutes with the other family's Y, and Z is fresh. With a=±λc and x=√⟨X⁴⟩, y=√⟨Y⁴⟩,

    ⟨(X+aYZ)⁴⟩ = x²+6a²⟨X²Y²⟩+3a⁴y² ≤ (x+3a²y)².

The mixed moment estimate uses Cauchy–Schwarz. It survives correlations built up by previous gates. These computations can be done on each finite circuit in the input picture. Successive quadratures are polynomials in earlier probe momenta with coefficients linear in the incoming field quadratures. All required moments are finite for the stated input.

For a target in layer j and an earlier layer k:

* At most one F site in layer k has a nonzero commutator with the target by causal separation. Its squared commutator is ≤4·59². The same statement holds for L.
* The common contribution to the G commutator has square ≤Eⱼ Eₖ² per site. With mₖ sites in layer k, mₖ Eₖ≤16/9. Thus the sum over that layer of the squared G commutators is at most
  2mₖ Eⱼ Eₖ²+8·59² eⱼ² eₖ² ≤ 8·59² hⱼ hₖ.
  This accounts for every site that can disturb the shared mode, even those outside the local past cone.

Taking Xⱼ to be the maximum of Aᵢ and Bᵢ/hⱼ over layer j, the above steps give

    Xⱼ ≤ 103 + C Σ_{2≤k<j} hₖ Xₖ,        C=24·59²ℓ,
    Xⱼ ≤ 103 ∏_{2≤k<j} (1+C hₖ) ≤ 103 exp(CH) = W.

The outgoing probe mean occupation is ℓ⟨Fᵢ²Gᵢ²⟩≤ℓW²hⱼ. It bounds the probability of any excitation. At most one site per layer endangers any fixed ray, so for the surviving fraction A,

    E[1−A] ≤ ℓW²H.

At ℓ=1/655360 the common mode alone gives an upper bound 5.813×10⁻⁶. With εₘ=0.01/m we have H≤3/8000+2·10⁻⁴·2≤1/1250. Then C<0.13, W≤104, expected loss is below 14 parts per million and Pr(A>0.999)>0.986. These conservative bounds use just Σ 1/m²≤2. The output evaluates the sharper expression.

### Why a large finite sum still permits survival

Fix a ray. For finite H, the probability of any dangerous hit after a late cut tends to zero in the specified preparation, with the earlier gates executed and their records ignored. Hence the positive effect for silence on the tail, acting on the fields and the common oscillator at that cut, is nonzero. The effect exists as a decreasing strong limit of positive contractions.

Pull it back through finitely many earlier gates. Each vacuum amplitude exp(−ℓ F²G²/2) has trivial kernel and dense range by spectral calculus. Thus K* E K is nonzero for any nonzero positive effect E. At a gate whose outcome is ignored, the pullback dominates that vacuum term. Normality of the finite channels allows the decreasing limit to pass through. The full survival effect is therefore nonzero. Every faithful normal input state, meaning one giving positive weight to every nonzero positive effect, assigns a positive survival probability to that ray. Area averaging gives positive expected area in such a state. A pure input need not be faithful. The preceding small-budget estimate applies directly to the stated pure input.

## 5. The same boundary in the energy supplied to F

The gate shifts the F field's normal velocity by ±√2 λ Gᵢ Pᵢ times the normalised ball profile. The mean energy delivered to that field at the pulse is

    wᵢ = κ⟨Gᵢ²⟩,          κ=3ℓ/(8πr³).

This follows by expanding the canonical kinetic term. Cross terms vanish by the centred fresh momentum. Earlier gates can only add nonnegative terms to the unconditional second moment of a target quadrature. In the stated product preparation,

    Eⱼ(1+Eⱼ)/2 + V eⱼ² ≤ ⟨Gᵢ²⟩ ≤ W hⱼ,

where the upper bound is used for finite H. In particular when ε=0 the mean work per site lies between κ/(2aⱼ²) and κW/(59aⱼ²). The controller produces inverse-area scaling with a fixed gate coefficient. The earlier linear model's probability law need not carry over to this product gate.

Sum wᵢ over sites dangerous to a ray. When H is finite this sum is ≤κWH on every ray. When Σ εₘ² diverges, the local variance term and the weighted cap argument force this sum to diverge on almost every ray. This counts historic work supplied to F at particular sites. It is neither stored energy in one ball nor heat from memory erasure. The controller, probe reservoir and Einstein response have no closed energy budget here.

## 6. Checks and scope

[ClockProduct.lean](ClockProduct.lean) checks 30 lemmas, including the one-axis Fourier interval estimate for a unit-modulus kernel, the two-wedge inequality, conversion to a probability bound, finite weighted products, the density contradiction, fourth-moment and packing arithmetic, the discrete growth bound, the dense-range step, numerical calibration and work bounds. The representation, Plancherel, geometric measure argument, operator limits, field dynamics and overall assembly remain analytical.

[The independent numerical checks](clock_product.py) compare a partially analytic Fourier integral with Hermite quadrature for the two-filter vacuum probability. Four small networks with a shared mode and two independent local channels also check the moment ledger. Conditioning on each earlier probe momentum leaves a Gaussian circuit. Three-node quadrature integrates each momentum's polynomial through fourth degree, giving 6,561 branches per network. This tests finite circuits, with no simulation of an infinite de Sitter field.

The common oscillator assumes a coherent shared degree of freedom from the outset. Treating its dynamics as a full local quantum field changes the answer. The calculation supplies a founder, expansion, the apparatus, an ideal record rule and any filtering of local modes. It leaves open how local, autonomous interactions could maintain the shared component while keeping the admitted local fluctuations square summable. In particular the result does not show that a pre-existing universe-wide clock formed spontaneously.

[Reading the original phase](CLOCK_SHELL.md) tests a separate requirement. Reversing the sign of the signal field alone leaves every click probability above invariant. Even the best signed readout of the free field across the whole late front eventually loses a fixed founding signal if no earlier copy survives.
