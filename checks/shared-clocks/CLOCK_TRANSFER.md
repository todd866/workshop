# Can a rare fluctuation become a shared clock record?

[Lean](ClockTransfer.lean) · [Checks](clock_transfer.py) · Output · [Background stress](CLOCK_STEALTH.md) · [Rare seeds](CLOCK_SEED.md) · [Competing origins](CLOCK_ORIGIN.md)

[Which rare alignments can recruit a population?](CLOCK_TRIPLES.md) compares matched pairs of histories under a cooperative threshold rule. The triple probability decides whether every site has finite support.

[Removing the timed read pulse](CLOCK_PLATEAU.md) compares two rotors and disperses receiver phases over a hierarchy of coupling strengths. The resulting record survives throughout a prescribed interval, with a limit imposed by stress fluctuations.

A clock can have a first reading **inside one domain** even if its parent process has no first clock. Below, a single collective constraint lets a population record one direction of rotation. Disjoint groups that can each read the result need one bit of preparation apiece. The direction can start unbiased. The prepared population still has structure.

Sections 1 and 2 apply to reversible records in general under the stated hypotheses. Sections 3 to 6 construct a particular quantum interaction on an already expanding background. No rule that generates this interaction in a pre-geometric substrate is assumed to have been found.

## 1. What infinite opportunity buys

Index possible encounters by integers j. This assumes an ordering of possibilities, without a metric duration, a global oscillator or a frequency. If the substrate has no such ordering, an additional law is needed even to talk about waiting. For a given template let Bⱼ mean a qualifying event at j.

* On a future sequence, suppose each new opportunity has conditional probability at least p > 0 of success given all earlier failures. The probability of no hit after n encounters is at most (1−p)ⁿ. Independence is unnecessary. The conclusion fails if the same hidden variable determines all the outcomes. Repeating one fixed random draw forever leaves the original chance of failure unchanged.
* On a two-sided sequence under a stationary probability law, put Aⱼ = {a hit occurs at some i ≤ j}. The Aⱼ are nested with equal probability. Each difference Aⱼ₊₁ ∖ Aⱼ has probability zero. So does their countable union. **There is almost surely no first hit in the whole history.** This includes histories with no hits. It needs neither reversibility nor independence. The identical argument with Aⱼ = {the signal stays active at every i ≥ j} excludes a finite onset of permanent activity under the same hypotheses.
* A domain can begin, grow and end. A reversible law also allows a special initial ensemble, an evolving readiness distribution, or an origin relative to a particular region. Time translation symmetry of the equations alone does not guarantee stationarity of that ensemble. Describing a special blank state already makes a physical assumption.

The [spatial result](CLOCK_ORIGIN.md#4-infinite-substrate-possibly-dependent-origins) is complementary. A homogeneous final assignment of each site to one founder on a countably infinite group gives each founder finite territory almost surely. A common convention can spread by many separate starts and mergers. [Clock Merger](CLOCK_MERGER.md) gives an example. Here we ask how many local records one starting event could supply.

## 2. Preparing a collective record

Suppose a source has a direction m = ±1. Each of N receivers starts in an X eigenstate with sign xᵢ. The interaction derived below produces Y readings

    yᵢ = m xᵢ.

**One constraint.** Draw x uniformly subject to ∏xᵢ = 1. Every proper subset is uniform. For odd N, the product of the Y readings is m. No smaller group carries information about m. For even N the two conditional output laws coincide, since flipping all signs preserves the parity constraint. With all 2ᴺ words equally likely and no additional side information, every Y word is equally likely for both source signs, for any N.

**Many readers.** Fix k disjoint blocks, each with a local decoder that must recover m perfectly for both directions on every ready word. Apply an arbitrary vector of k sign flips to a ready word, one flip per block. The k decoders recover the vector because each sees exactly the local input it would have seen under one of the two source signs. Undoing the flips recovers the original word. These 2ᵏ translates of the ready set are disjoint, so

    2ᵏ × number of ready words ≤ 2ᴺ.

This is sharp. Use k blocks of odd size with even parity in each, leaving any unused sites unconstrained. Equivalently k singleton receivers can be prepared. The bound concerns a fixed decoder, no outside side information and perfect local readability. One bit of deficit from the uniform entropy can suffice for a collective record at any odd N. It takes at least k bits for k such disjoint readers.

There is also a quantum rank argument. At the write the two conditional maps are products of local unitaries. Perfect discrimination on a block requires orthogonal supports for its two reduced states, of equal rank. Each initial block support therefore occupies at most half its Hilbert space. The joint state is supported in the product of those supports and the unused space, so its rank is at most 2ᴺ⁻ᵏ and its entropy at most N−k bits. This argument allows entangled receivers independent of the source. The rank proof is analytical. Lean checks the finite packing argument. The general importance of the initial entropy of an environment for storing copies is familiar from [Zwolak, Quan and Zurek](https://arxiv.org/abs/0904.0418).

**Rare preparation.** For uniform classical X words and the sharp construction, a specified opportunity is ready with probability 2⁻ᵏ. In block j ≥ 0 allow 2ʲ candidate regions. If each needs k+j constraints and candidates are independent, the chance of missing the whole block is at most 1/(1+2⁻ᵏ). Thus successes occur in arbitrarily late blocks almost surely. If each needs k+2j constraints, the probability of any success ever is at most ∑ⱼ 2⁻ᵏ⁻ʲ = 2¹⁻ᵏ even without independence. At k=10 this is at most 1/512. Both histories offer infinitely many chances.

These are probabilities for specified preparations. A maximally mixed state has no preferred decomposition into words. Without a physical conditioning or selection mechanism the unconditioned population carries zero direction information. A rare suitable patch and a mechanism that preserves and recruits it are distinct requirements. The [adaptive relay](CLOCK_RECRUITMENT.md) supplies such feedback in a different, driven model. We have no derivation joining the two.

## 3. One interaction for the whole population

Use the spatially flat 3+1 dust branch a=Aτ², positive conformal age τ, y=log(τ/τ₀), ω²=12ξ−9/4>0 and a finite periodic comoving volume 𝒱 as in [Clock Stealth](CLOCK_STEALTH.md). Set ℏ=c=1. Replace the free doublet by a nonlinear sigma model with target metric

    dR² + R² h,     R>0,

where h is a constant positive metric on N+1 marked angles of period 2π. Use this metric for the whole matter kinetic term, include −ξ ℛ R²/2 in the Lagrangian and use zero potential. The torus is a choice of internal geometry. The radial cone has a singular apex. This extends the model and supplies couplings that were absent in the free doublet.

With q=√𝒱 aR/√τ, the homogeneous Lagrangian in y, up to a total derivative, is (qᵧ²+q²|θᵧ|²ₕ−ω²q²)/2. Quantise the reduced system with Laplace–Beltrami ordering, with no extra target curvature term. The angular momenta are integers m and nᵢ for i=1,…,N. Write Q for the inverse angular metric on them. On passing from the radial measure qᴺ⁺¹ dq to dq by multiplying the wavefunction by q^((N+1)/2), a sector has

    Hν = [−∂q² + (ν²−1/4)/q² + ω²q²]/2,    ν² = N²/4 + Q.
    Eℓ,ν = ω(2ℓ+1+ν),   ℓ=0,1,…
    uℓ,ν ∝ q^(ν+1/2) exp(−ωq²/2) Lℓ^ν(ωq²).

This uses the regular branch of the [radial oscillator, Odake §3.1](https://arxiv.org/pdf/2008.10756#page=4), with x=√ω q and g=ν+1/2. Every occupied sector below has ν>1. The phase at y★=π/ω is exp[−iπ(1+ν)] for every ℓ. Thus **any** common normalised radial input factors back out at the write. The mean stress condition in §5 requires a particular preparation.

### One receiver

For N=1 take h=dθ²+(dψ−λ dθ)². Thus Q=(m+λn)²+n². For a classical trajectory with zero ψ momentum, ψ changes by 2πλ per positive clock winding. A local change ψ′=ψ−λθ removes the cross term but fails to define a global torus coordinate at noninteger λ.

For m,n=±1, ν²=9/4+λ²+2λmn. At λ=√(7/48), ν=4λ+mn/4. The two sector phases have ratio −i. If a different ordering adds a constant s to ν², obtaining this same half-unit splitting requires 15λ²=35/16+s. The numerical tuning depends on the model.

### Arbitrarily many receivers

For N≥2 write t=∑nᵢ, z=∑nᵢ². Choose C>3N/4, b=N/8 and

    Q = (Cm+t/4)² − (N²/4+Nb)m² + bz
      = (3t+4Cm)²/48 + (16C²−9N²)m²/24 + (Nz−t²)/8.

Cauchy–Schwarz and the displayed squares give strict positivity for every nonzero real vector. At m=1 and every nᵢ=−1, Q=(C−3N/4)(C+N/4), even for arbitrary b in the first line. Thus the strict threshold is necessary for nonnegative C. Use C=N in the numerical example.

Restrict the source and each receiver to momentum signs ±1. Then z=N and ν=C+mt/4>N/2. At the common write, dropping a phase independent of all signs, the angular operator is

    Uₘ = ⊗ᵢ exp(−iπm Zᵢ/4).

Here Z is diagonal in the two momentum signs, and X,Y are the standard Pauli matrices in that basis. The one-receiver case has the same formula with C=4λ. Rotation sends each X sign to Y sign m xᵢ. This is a direction bit. A momentum eigenstate has delocalised angle and the interaction does not copy arbitrary unknown phases.

## 4. What starts and what survives

For a source in an equal coherent superposition and all receivers initially X-positive, the angular state at the write is, up to a common phase,

    ( |+⟩ |Y+⟩^⊗N + |−⟩ |Y−⟩^⊗N ) / √2.

Every Y mean is zero, every distinct Y pair has unit product expectation, and the product of source sign and each Y has expectation one. The joint state preserves both alternatives. Tracing out even one receiver suppresses the off-diagonal term exactly. No measurement or preferred sign was inserted in this evolution.

At 2y★ each initial X word has all its signs flipped regardless of m. At 4y★ the full occupied state returns up to a global phase. This is unmeasured evolution. Increasing N does not delay the return at fixed ω. One write multiplies the dust cosmic age by exp(3π/ω), since age is Aτ³/3. All ports are coupled from the start. There is no propagation front, spontaneous choice of a time origin or supply of fresh receivers in this example.

## 5. Mean stress during the write

Retain the full nonminimal terms on the matter side. With D the dilation generator (qp+pq)/2 in radial measure dq and K=Hν−ω²q², the homogeneous stress prescription on the dust branch is

    𝒱 a⁴ τ ρ = K + (12ξ−3/2)D,
    𝒱 a⁴ τ p = 𝒱 a⁴ τ ρ − 4ξ(K+D/2).

This follows from [the classical stress calculation](CLOCK_STEALTH.md#2-exactly-which-motions-cancel) because the cone kinetic norm is R′²+R²|θ′|²ₕ and its contraction with the radial dilation is RR′. For the quantum model use these symmetrised stress forms with the ordered Hamiltonian above. They include the interaction. This is a reduced matter calculation on a fixed background. Renormalisation of inhomogeneous fields and a quantum gravitational stress law are outside it.

Each X word has equal probabilities in every receiver momentum sector. At either m, E[t]=0 and E[t²]=N, so E[ν²]=C²+N/16=:ν₀². Prepare the common radial ground state χ of Hν₀. It has ⟨q²⟩=(ν₀+1)/ω and ⟨q⁻²⟩=ω/ν₀ by integration. Sector by sector, D has initial mean zero and Hν−Hν₀=(ν²−ν₀²)/(2q²). Consequently

    κν = (ν²−ν₀²)ω/(2ν₀),
    ⟨K⟩ν = κν cos(2ωy),      ⟨D⟩ν = (κν/ω) sin(2ωy).

For a direct check, the Laguerre recurrence gives diagonal entries (2ℓ+ν+1)/ω and upper off-diagonal entries −√((ℓ+1)(ℓ+ν+1))/ω for q². Thus K has zero diagonal and only adjacent entries. The real expansion coefficients of χ give a single cosine at the common energy gap. The sum is absolutely convergent by finite mean energy and Cauchy–Schwarz. Differentiating ⟨q²⟩ gives 2⟨D⟩, first on finite sums and then by the same convergence. This avoids assuming arbitrary powers of unbounded operators act on χ.

Averaging kills κν. **Both mean stresses vanish throughout the write**, including the entangled part, for either sign, their superpositions and any mixture of the X words. These observables are diagonal in the joint momentum labels. Under simultaneous reversal of all those labels each radial Hamiltonian is unchanged. With uniform receiver weights this also makes the two source directions indistinguishable to any bounded radial probe history respecting that symmetry, even though the Y receivers can distinguish them. No cancellation of stress fluctuations follows.

## 6. A resource bound and the early universe

The mean radial square stays (ν₀+1)/ω. Require the mean coefficient of tensor kinetic energy to be positive at preparation, M²−ξ⟨R²⟩>0. M² is the reduced Planck coefficient. With physical box volume V=a³𝒱 and dust Hubble parameter H=2/(aτ), this says

    2ξ(ν₀+1) < ω M² H V.

In a fixed comoving box the right side increases thereafter. Since ω²=12ξ−9/4 gives ω≤4ξ with equality only at ω=3/2, we obtain

    3N/4+1 < ν₀+1 < 2 M² H V.

For a box whose side is one Hubble length at preparation, the last expression is 2M²/H². This area dependence uses the chosen normalisation volume and dust law. It is neither a general entropy bound nor a count of spatial directions. The regular radial wavefunction has unbounded support. Positive mean coefficient alone cannot ensure positivity on every branch or gravitational stability. The construction for arbitrarily large finite N compares **different** targets and, if necessary, different volumes. No infinite-population unitary or finite-resource limit is asserted.

## 7. Verification boundary

[ClockTransfer.lean](ClockTransfer.lean) checks 30 statements. They cover the one-port tuning, inverse metric and positive form, sector exponents, phase factorisation on finite sign sets, the quadrature and return algebra, finite parity and packing, scalar stress averaging from supplied moments, mean-coefficient inequality, finite opportunity estimates, and the countable stationary boundary and first-hit theorems. The spectrum, field reduction, operator and entropy arguments, infinite probability estimates and physical interpretation are analytical. The Lean model does not derive the interaction or a cosmology.

The [Python calculation](clock_transfer.py) checks sector phases from the unfactored metric, transforms full amplitudes to the Y basis, enumerates block decoders and computes finite opportunity probabilities. It checks the predicted K amplitude independently by truncating the radial expansion with

    c₀ = Γ(1+(ν+ν₀)/2) / √(Γ(1+ν)Γ(1+ν₀)),
    cℓ₊₁/cℓ = (ℓ+(ν−ν₀)/2) / √((ℓ+1)(ℓ+ν+1)),

interpreted as multiplication even when a coefficient vanishes. The output includes the cutoff dependence. Floating point checks are diagnostics. For reproduction use Python 3 with the standard library, and run Lean with Mathlib and warnings as errors. No novelty claim is made.
