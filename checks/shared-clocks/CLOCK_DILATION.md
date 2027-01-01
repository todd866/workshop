# Many fields can keep the same volume direction

[Lean](ClockDilation.lean) · [Numerics](clock_dilation.cpp) · Output · [Collective current](CLOCK_TAG.md) · [Quadratic constraint](CLOCK_SHEETS.md)

[Repeated readings](CLOCK_TRAIL.md) carry the disturbance of each pulse through every later volume surface and retain the full record.

Consider at least three homogeneous scalar fields. At one reference volume place them in the product of their ground states, with zero derivative of the state with respect to volume. Keep both directions of the gravitational constraint. The solution is real and has zero net volume current throughout.

Toward **small volume**, every individual field develops a readout of the same binary distinction. The readout is the sign of the field’s dilation, the symmetric product of its amplitude and conjugate momentum. Three things happen in the limit.

1. All the signs agree with probability tending to one in the normalised matter state at that volume. Each common sign has limiting weight one half.
2. Discarding even one field removes the interference between the two branches from every bounded observable of the remaining fields, asymptotically. The full state remains pure.
3. The two sign sectors carry opposite, nonzero limiting volume currents. The total stays zero.

For equal masses the error of a single sign as a branch label falls as **one over the square root of the absolute change in log volume**. There is a specific coefficient. A three-field numerical example gives a single-field accuracy of about 88.69% at log-volume change 16 and 94.31% at 64.

These statements concern a fixed finite population. They use the small-volume end of an idealised equation. The branch label is a correlation in the state, with no detector, reset, dissipation, preferred direction or physical clock formation assumed to follow. Moving from small to large volume reverses the sense in which the approximation improves.

## 1. Model and relation to other clock calculations

Use [the same flat FLRW constraint](CLOCK_SHEETS.md#1-a-second-order-constraint) with the same factor ordering, the entire compact torus, zero cosmological constant and positive masses. Let t=−x=log(reference volume / volume). Write qⱼ=V₀ φⱼ/(αℏ), pⱼ=−i∂/∂qⱼ and Mⱼ=α²νⱼ. After the constant unitary change of units the equation on ℝⁿ is

    Fₜₜ − ΔF + exp(−2t) |M q|² F = 0,      t ≥ 0,
    F(0,q) = const · exp(−Σ Mⱼ qⱼ²/2),       Fₜ(0,q) = 0.

Here M is diagonal. The n coordinates are species amplitudes. Three spatial dimensions are already assumed by the gravitational reduction. There is no chosen clock direction in the initial slope. There is a reference volume and a prescribed vacuum there. The variable t labels configurations and has no units of elapsed time.

The readout is the spectral sign of

    Dⱼ = (qⱼpⱼ+pⱼqⱼ)/2.

It is unchanged by a positive constant rescaling of field units with the inverse momentum rescaling. It reverses under complex conjugation. A Dⱼ measurement is a joint observable of the amplitude and momentum of one field. It does not require simultaneous sharp values of the two. It also **does not commute** with the reference oscillator energy. This explains why the [earlier obstruction for energy-invariant readouts](CLOCK_TAG.md#2-a-resonance-that-nobody-can-see-alone) continues to hold. Here even equal masses work, with no tuned frequency relation.

For context, [Higuchi and Wald](https://arxiv.org/abs/gr-qc/9407038) study state and observable choices in minisuperspace, [Rotondo and Nambu](https://arxiv.org/abs/1805.02346) examine interference and decoherence between opposite cosmological arrows with vacuum fluctuations, and [Kiefer](https://arxiv.org/abs/0910.5836) discusses the role of boundary conditions in the cosmological arrow. This calculation uses the second-order equation directly, without a semiclassical branch trajectory or a stochastic bath. No priority claim is made.

## 2. The potential really does switch off on these solutions

Set H=|p|, the positive square root of −Δ. We use flat matter L² norms. The energy

    E(t) = (‖Fₜ‖² + ‖∇F‖² + exp(−2t) ‖|M q| F‖²)/2

satisfies E′=−exp(−2t) ‖|M q| F‖². In particular E(0)exp(−2t)≤E(t)≤E(0). This energy is a wave-equation estimate in t, without the interpretation of a conserved cosmological energy.

Here are details of the estimates on the unbounded space. One can first decompose the initial Gaussian by a smooth partition into compact shells of unit thickness. Finite propagation confines shell k to radius k+2+t. Smooth bounded modifications of the potential outside this cone give the same solution inside by uniqueness. Its initial energy norm and L² norm are bounded by a polynomial in k times a Gaussian tail. Integrating the bound on the velocity gives an L² bound growing at most linearly. Multiplying by the support radius to power m and summing gives

    ‖ |q|ᵐ F(t) ‖₂ ≤ Cₘ (1+t)^(m+1).

For spatial derivatives, commute ∂ᵝ through the equation. The new sources involve exp(−2t) times at most one power of q and lower derivatives of F. The forced energy norm grows by at most the integral of the L² norm of the source, by Cauchy–Schwarz. Induction shell by shell gives the same time bounds with new polynomial factors in k, still summable. This constructs a regular solution and proves that every fixed Schwartz seminorm of

    S(t) = −exp(−2t) |M q|² F(t)

is exponentially small times a polynomial, using Sobolev embedding as needed. In particular ‖S(t)‖₂≤C exp(−2t)(1+t)³.

Duhamel's formula now gives free data

    a = F(0) − ∫₀^∞ sin(sH) S(s)/H ds,
    b = Fₜ(0) + ∫₀^∞ cos(sH) S(s) ds,
    W(t) = cos(tH) a + sin(tH) b/H.

These data are real Schwartz functions. The two Fourier multipliers in the integrals are smooth at zero and every fixed derivative grows at most polynomially in s. In the tail for F−W use |sin((s−t)r)/r|≤s−t for s≥t. For the derivative and gradient use multipliers of modulus at most one. Thus

    ‖F−W‖₂ + ‖∇(F−W)‖₂ + ‖Fₜ−Wₜ‖₂ ≤ C exp(−2t) (1+t)³.

The free solution cannot vanish. Otherwise ‖ |q| F‖²≤‖F‖ ‖ |q|² F‖ and the tail estimate would imply E(t)=O(exp(−4t)(1+t)⁶), contradicting the positive lower bound above.

For n≥3, H⁻¹ b belongs to L² since the low-frequency integral is bounded by a multiple of ∫₀¹ r^(n−3) dr. This is a sufficient condition for the following two normalisable half waves. In one and two dimensions the same step needs additional cancellation at zero momentum. The count is the dimension of field configuration space.

    f = (a + i H⁻¹ b)/2,      u₊(t) = exp(−itH) f,
    u₋(t) = conjugate(u₊(t)),      W = u₊ + u₋.

Both have equal positive norm, f belongs to H¹, and both satisfy the free first-order laws. This split comes from the asymptotic free equation. It was not imposed at the reference surface.

## 3. The sign readout and the two currents

In momentum space Dⱼ=i(pⱼ∂ₚⱼ+1/2). On either half-axis put u=log|pⱼ| and include the unitary weight exp(u/2). Then Dⱼ=i∂ᵤ with no eigenvalue at zero. Different Dⱼ act on separate factors, so the signs can be read jointly.

In the positive-t-frequency wave u₊ the joint law of (D₁,…,Dₙ)/t tends to the law

    (p₁²/|p|,…,pₙ²/|p|),        p distributed as |f̂(p)|² dp / ‖f‖².

To verify this, the joint characteristic function uses exp(i Σ wⱼ Dⱼ/t). In momentum space it evaluates the wave at p′ⱼ=exp(−wⱼ/t)pⱼ with the square root Jacobian. The slowly varying amplitude with its Jacobian tends to the original amplitude in L² by strong continuity of dilations. The oscillating factor exp(it(|p|−|p′|)) tends pointwise to exp(iΣ wⱼpⱼ²/|p|). Cauchy–Schwarz and dominated convergence give the claim. For u₋ the sign reverses. Every coordinate is strictly positive in the first limit almost surely, since the coordinate hyperplanes are Lebesgue null.

Write Pⱼ⁺ and Pⱼ⁻ for the sign projections. Thus ‖Pⱼ⁻u₊‖ and ‖Pⱼ⁺u₋‖ vanish. The same proof applies to the derivatives using Hf. A union bound works for any fixed finite set. In particular, taking P to be a single positive sign or the product of all positive signs gives

    ‖P F−u₊‖ → 0,       ‖P Fₜ−∂ₜu₊‖ → 0.

The negative-sector formula interchanges the waves. The opposite waves become orthogonal, ‖F‖²→2‖f‖², and normalisation on each volume slice gives the stated agreement probabilities. For real F the all-positive and all-negative sectors actually have equal weight at every t by conjugation. Their combined weight tends to one.

Using the signed current −2 Im ⟨F,P Fₜ⟩, the two limits are **±2⟨f,Hf⟩**. They are nonzero since H has no normalisable zero mode. Returning to x reverses both signs. With the convention pₓ<0 for classical expansion, exp(−itH)=exp(ixH) carries the contracting sign in x. A current is not a probability. These statements use both quantities separately.

### What disappears on discarding a field

For any contraction O acting on a proper subset choose an omitted field j. Then O commutes with P=Pⱼ⁺. Splitting the inner product gives

    |⟨u₊,O u₋⟩| ≤ ‖(I−P)u₊‖ ‖u₋‖ + ‖u₊‖ ‖P u₋‖ → 0.

The estimate is uniform over O, including volume-dependent choices. By trace duality the partial trace of the cross dyad goes to zero in trace norm. Consequently on every proper subset the normalised state approaches the **moving** equal mixture of the two normalised branch reductions. Every nonempty subset can also distinguish those reductions asymptotically by one sign. On the full space the normalised state is pure and the mixture approaches purity 1/2. The phase relation survives globally.

The term “record” here means that at arbitrarily small volumes different subsystems independently predict the same branch label with vanishing error. No individual sign has been shown to commute with the evolution. This is a statement about the state on each slice, without repeated invasive measurements or a bank of permanent classical bits.

## 4. One bit of agreement leaves many degrees of freedom

In the isotropic case all Mⱼ agree, the vacuum is radial, and so are the asymptotic data. In either branch take the absolute dilation readings and divide by their sum. Their joint limiting shares are pⱼ²/|p|² with momentum direction uniform on the sphere. They vary over the whole (n−1)-dimensional simplex even as the signs agree.

Write A for the fourth moment of one component of a uniform unit vector and B for the mixed moment of two distinct squared components. A rotation by π/4 and sign symmetry give 4A=2A+6B. Squaring the unit norm gives nA+n(n−1)B=1. Hence the mean sum of squared limiting shares is 3/(n+2). Its reciprocal (n+2)/3 grows with the population. Sharing the sign does not require concentrating all the motion in one mode.

## 5. Why a single sign converges slowly

Define the error for field j by εⱼ(t)=‖Pⱼ⁻ u₊(t)‖²/‖f‖². Conjugation gives the same error in the other branch. This compares a sign measurement with the **asymptotic branch decomposition**, not a count of wrong classical decisions by an observer. For each fixed n≥3,

    εⱼ(t) = Cⱼ / √t + o(1/√t),
    Cⱼ = (2c / ‖f‖²) ∫_{ℝⁿ⁻¹} |p⊥|^(1/2) |f̂(0,p⊥)|² dp⊥,
    c = 2^(−3/2)/(2π) ∫₀^∞ exp(−πy/2) |Γ(1/4+iy/2)|² dy
      ≈ 0.24802250.

The first argument in f̂ denotes component j. This formula includes the possibility of a zero trace. For a nonzero radial profile Cⱼ is strictly positive and εⱼ(4t)/εⱼ(t)→1/2. The slow convergence comes from momenta nearly perpendicular to the measured direction. They have a weak phase gradient in that coordinate.

### Derivation

Use the unitary Fourier transform in momentum logarithm u, with kernel exp(iλu)/√(2π) for Dⱼ=i∂ᵤ. Put b=|p⊥|, a=|pⱼ|. At fixed b>0 on one half-axis, scale a=√(b/t) z. Apart from a phase of modulus one the transform at λ=−y, y≥0, is

    (b/t)^(1/4) / √(2π) times
    ∫₀^∞ z^(−1/2−iy) exp(−i Φ(z)) f̂(±√(b/t) z,p⊥) dz,
    Φ(z) = bt (√(1+z²/(bt))−1).

For fixed z the phase tends to z²/2. The limiting oscillatory integral with the amplitude removed is 2^(s/2−1) exp(−iπs/4) Γ(s/2) at s=1/2−iy. This follows by the substitution z²/2 and a positive damping factor taken down to zero. Squaring the modulus and integrating over y gives c. The two half-axes contribute equally in the limit.

Here are the bounds justifying passage to the limit. With r=|p|, the amplitude and its first two log-a derivatives are bounded by C_N r⁻¹(1+r)^(−N) for arbitrary N from §2. At fixed transverse momentum one may therefore use B_N=C_N b⁻¹(1+b)^(−N).

* For z≤1 the weighted log-coordinate amplitude converges in L², dominated by B_N √z. Plancherel gives convergence of the restricted transform in L² as well.
* For z≥1 and bt≥1 the derivative of the positive phase magnitude in log z is y+H₁ with H₁=z²/√(1+z²/(bt))≥z/√2. Its first two further log derivatives are O(H₁). One integration by parts bounds the tail starting at R≥1 by a constant times B_N/√R, giving pointwise convergence. Two integrations by parts from 1 give boundary terms O(B_N/(1+y)) and a remainder bounded by a constant times B_N ∫₁^∞ z^(−1/2)(y+z)⁻² dz. These are square integrable in y, uniformly after division by B_N.
* Thus the transformed squared mass multiplied by √t is bounded by a constant times b^(−3/2)(1+b)^(−2N) on bt≥1. When bt<1 and t≥1, Plancherel before rescaling gives at most a constant times √t ∫₀^∞ (a²+b²)⁻¹ da ≤ const · b^(−3/2). In this case b<1. The transverse measure contributes b^(n−2) db, which is integrable at zero for n≥3 with this bound.

This proves the coefficient by dominated convergence. The same method for Hf bounds the derivative leakage. The estimate on the **squared** error gives an O(t^(−1/4)) bound, for fixed population, on interference terms of bounded proper-subsystem observables. It does not give a uniform rate over arbitrary initial states or species counts.

## 6. A softer record with bounded disturbance

The unrestricted sign projection need not preserve finite oscillator energy. There is a local alternative. On each species use two Kraus operators, for fixed 0<η<π/2,

    K± = k±(D),         k±(z) = exp(±ηz/2) / √(2 cosh(ηz)).

They satisfy K₊²+K₋²=I. At dilation value λ the probability of the plus outcome is (1+tanh(ηλ))/2. The limiting joint sign result still holds. For the positive branch, split at D/t=δ>0. Above δ the wrong probability is bounded by exp(−2ηtδ). Below δ take the limit in the distribution of D/t and then let δ decrease to zero. The same reasoning works for the negative branch, for derivatives and for finitely many fields. The two effects are exchanged by complex conjugation.

Here is a quadratic energy bound for the readout itself. For either local observable R=q or R=p and every state in its domain,

    ‖Rψ‖² ≤ Σ± ‖R K± ψ‖² ≤ sec(η) ‖Rψ‖².

To prove it, use the analytic square root positive on the real line. Both multipliers are analytic and bounded on a neighbourhood of the closed strip |Im z|≤1. In position logarithm D=−i∂ᵤ and multiplication by q is multiplication by ±exp u. Moving the Fourier contour by i gives q k(D)=k(D+i) q. In momentum logarithm the derivative has opposite sign, giving p k(D)=k(D−i) p. These identities first hold on smooth compactly supported functions in the respective log variable, where the Fourier transform decays rapidly along horizontal lines. Graph-norm density and closedness of the multiplication operators extend them to their full domains. At either shift,

    Σ± |k±(λ±i)|² = cosh(ηλ) / √(cosh²(ηλ) − sin²η) ∈ [1, sec(η)].

The denominator here uses one common shift for both outcomes. Spectral integration proves the bound. Summing over outcomes on every other field gives the identity there. Thus the **same multiplier** bounds the expected post-readout value of any nonnegative sum of the local qⱼ² and pⱼ² forms, including the instantaneous matter energy. There is no power of sec(η) growing with population. The bound is on the average over outcomes of one interrogation, without conditioning on a favourable result.

For η=0.1, sec(η)<1.0051. For any desired fractional increase one can fix a sufficiently small positive η and then go far enough in log volume to obtain arbitrary sign accuracy, at fixed finite field count. There is no uniform guarantee at fixed t as η goes to zero. For each fixed η the expected excess in the form Σ(pⱼ²+exp(−2t)Mⱼ²qⱼ²) on the normalised standing state actually tends to zero. Its potential contribution vanishes by §2. For the kinetic part apply §3 to pⱼf and the conjugate branch, using the H¹ scattering estimate. The shifted multiplier sum minus one is bounded and tends to zero as |λ|→∞. Its expectation therefore vanishes on both differentiated branches, and the cross term is bounded by Cauchy–Schwarz.

The form in the last limit is the coefficient in the constraint. Converting it to physical energy per volume can introduce volume factors. The fractional bound survives positive rescaling. No absolute vanishing heat cost follows. These are operations on conditional matter states at one volume. A detector obeying the full constraint, energy supplied to that detector, repeated readout, irreversible storage and reset are all separate issues.

## 7. Numerical comparison and scope

[The C++ check](clock_dilation.cpp) uses n=3 and M=I. With radius r in field configuration space, h=rF satisfies a one-dimensional wave equation with potential r² exp(−2t). The code starts from h=r exp(−r²/2) and zero velocity. It uses a centred wave stencil with Δt=Δr/2. It matches to a free radial solution by a sine transform at t=10 or 12. It checks the same transform against a free Gaussian with known radial norm and inverse moment.

For the radial branch the coefficient simplifies to c times the mean of |p|^(−1/2) in its momentum distribution. The code computes c independently by inserting the beta integral for the gamma product and integrating over y first,

    c = √(π/2) ∫₀^∞ ds / ((π²+s²) √(2 cosh(s/2))).

The measured error comes from a separate computation. At each transverse radius the code samples the log-momentum amplitude, forms its autocorrelation by a zero-padded FFT and integrates the finite Fourier polynomial over the negative half-band. It then sums over the transverse plane. The radial norm provides a second check on the quadrature. The soft readout replaces the sign multiplier by tanh(ηλ). In the sign expectation, for positive integer lag k, the factor (1−(−1)ᵏ)/k becomes (y/sinh y−(−1)ᵏ)/k with y=πkΔu/(2η). Integration by parts gives this expression using the Fourier integral of sech² and neglecting a tail of order exp(−2πη/Δu) in the rescaled coefficient. Both grids have η/Δu>10.

| t | Sharp accuracy | √t × sharp error | Soft accuracy at η=0.1 |
|---:|---:|---:|---:|
| 16 | 0.886870 | 0.4525 | 0.630323 |
| 32 | 0.919909 | 0.4531 | 0.700436 |
| 64 | 0.943138 | 0.4549 | 0.768396 |
| 128 | 0.959615 | 0.4569 | 0.826240 |

The predicted limiting scaled error for this profile is approximately 0.4641. The two runs double spatial, spectral and log-grid resolution and change the matching surface. Their accuracies differ by less than 0.000001. This is a numerical consistency check. Common errors in free matching, cutoffs and quadrature are outside the comparison. The large values of t correspond to exponentially small physical volume fractions, exp(−t).

[ClockDilation.lean](ClockDilation.lean) checks 18 results, including the Hilbert-space suppression estimate for arbitrary varying contractions, the sector and current error bounds, agreement for a finite family conditional on vanishing errors, scalar bounds for the Mellin estimate the asymptotic ratio implication, the shifted weight bounds and the population energy inequality. The wave equation, operator domains and contour shifts, scattering, spectral limits, trace duality, integral asymptotics and numerical approximation are outside Lean.

The three-species integrability threshold here gives no argument for three spatial dimensions. Homogeneous modes have no internal spatial structure. Neither transport between neighbouring locations nor a choice of a local spacetime geometry follows. Whether the same information survives inhomogeneous constraints, and how a physical phase-sensitive detector could implement the readout, remain open.
