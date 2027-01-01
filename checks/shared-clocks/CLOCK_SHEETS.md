# Correlations without a choice of expansion or contraction

[Lean](ClockSheets.lean) · [Exact finite-window calculation](clock_sheets.py) · Output · [Expanding square root](CLOCK_ROOT.md) · [Clock formation](CLOCK_SEED.md)

[The collective current calculation](CLOCK_TAG.md) separates opposite signed contributions in a standing solution while keeping its total flux zero.

Can fields acquire a relationship when the gravitational equation has **both** clock directions? In a small homogeneous model they can. A matter state constructed from a range of volumes contains entangled pairs even after the volume labels and all other fields are discarded. This holds for any coherent combination or mixture of the two vacuum Cauchy solutions. The result depends on how the positive matter state is constructed.

The two-field example gives a finite guarantee. Average over log volume from −0.1 to +0.1, a physical volume ratio from about 0.905 to 1.105 relative to the reference. The correlation ratio below exceeds **1.5** in every case. Any separable state has ratio at most 1 when the denominator is positive. The standing solution gives about 1.632. It carries zero net current through volume surfaces.

This is a comparison of two quantisation prescriptions on the same classical model. The earlier calculation picked expansion before quantising. This calculation retains the quadratic gravitational constraint. Both use a reference volume, oscillator ground states at that volume and identifiable field species. Neither derives spacetime from an unstructured substrate.

## 1. A second-order constraint

Keep the torus, free massive scalars, zero cosmological constant, κ, νᵢ and α from [the expanding calculation](CLOCK_ROOT.md#1-what-has-been-quantised). Put x=log(volume/reference volume). Before quantisation multiply the classical constraint by the volume factor that makes its gravitational kinetic coefficient constant. Choose the flat second derivative in this coordinate, with no additional ordering terms. In the fixed oscillator basis of x=0,

    y″(x) + [A + h(x) B] y(x) = 0,
    A = α² Σᵢ νᵢ (2Nᵢ+1),      S = α² Σᵢ νᵢ (aᵢ² + aᵢ†²),
    B = A+S,                  h(x) = (exp(2x)−1)/2.

Indeed P(x)=P₀ cosh x + S sinh x / α² in the fixed basis, and α² exp(x)P(x)=A+hB. There is no direct force between species in A or B. They enter one equation for the same volume coordinate. The second derivative of a product contains mixed derivatives. Independent one-field solutions therefore need not combine to give a solution of this equation.

Write Ω for the product of instantaneous ground states at x=0, and E₀=α²Σνᵢ. Take two real solutions

    F(0)=Ω,  F′(0)=0,           G(0)=0,  G′(0)=Ω.

The general data considered here are y=aF+bG for complex scalars a,b. Both Cauchy data lie along the same vacuum ray. This is a two-dimensional space of data, far smaller than the general solution space. The solutions F ∓ i√E₀ G are the two initial frequency choices. Frequency need not be conserved away from zero.

With inner product antilinear on the left, the signed current is

    j = −2 Im ⟨y,y′⟩ = −2 Im (conj(a)b),     j′ = 0.

Self-adjointness of A+hB on the regular solutions gives the conservation law. In particular the initial standing solution F cannot generate a net arrow according to this current. A sign specified at entry is also preserved. This distinction between forming a relationship and selecting an arrow survives even though the equation depends explicitly on volume.

## 2. What the record means

A Klein–Gordon current can be indefinite or zero. Converting a constraint solution into probabilities is an additional choice. See [Mostafazadeh on Klein–Gordon state spaces](https://arxiv.org/abs/gr-qc/0306003) and [Halliwell on histories in quantum cosmology](https://arxiv.org/abs/1108.5991).

Use a positive readout as follows. Map the two input amplitudes linearly to the matter-valued function x ↦ aF(x)+bG(x) on [−s,s] with measure dx/(2s). For an input density matrix, apply this map on both sides, trace the volume coordinate out, then normalise. For a pure input the unnormalised matter matrix is

    ρₛ = ∫ |y(x)⟩⟨y(x)| dx/(2s).

On this finite-dimensional input space the map into square-integrable functions is bounded. Dividing it by a common upper bound on its norm defines a trace-nonincreasing quantum operation. No nonzero input is dark throughout the interval, by the two initial values. The uniform integral is taken **before** normalisation. It weights configurations by their matter norm. Pointwise normalisation, a different measure or a physical clock detector could give different answers.

This construction is valid as an explicit conditional preparation. It does not resolve the physical inner product problem. In particular a zero-current solution has no probability interpretation obtained just by dividing by its current. Volume remains the variable used to define the window. We have removed the choice of a propagation direction, and have not established independence of the choice of clock.

## 3. A test on any pair

Trace every other field out. All occupation labels below use the fixed **reference** basis. For fields i and j define

    P = ρ₀₀,₀₀,       J = ρ₂₂,₂₂,       C = Re ρ₂₀,₀₂,       R = C²/(P J).

For separable states C² ≤ |ρ₂₀,₀₂|² ≤ P J by the two-by-two principal minor of the [partial transpose](https://arxiv.org/abs/quant-ph/9605038). The same test works with unnormalised matrices and any population outside the chosen levels. Lean proves the complex inequality for finite product mixtures directly by Cauchy–Schwarz. Continuity of the entries extends it to their trace-norm closure. A difference of the weights of (|20⟩±|02⟩)/√2 gives 2C. The energy counts alone would miss this distinction. At equal mass the exchange lies within one reference energy, so dephasing between distinct reference energies preserves the witness.

### Leading orders

Let dᵢ=√2 α²νᵢ be the raising matrix element. Label the vacuum, one level-2 excitation and two different such excitations by 0, i and ij. Since h(x)=x+O(x²), a new excitation first appears after one factor x and two integrations.

    F₀ = 1+O(x²),        Fᵢ = −dᵢ x³/6 + O(x⁴),       Fᵢⱼ = dᵢdⱼ x⁶/90 + O(x⁷),
    G₀ = x+O(x³),        Gᵢ = −dᵢ x⁴/12 + O(x⁵),      Gᵢⱼ = dᵢdⱼ x⁷/252 + O(x⁸).

The two orders of excitation both contribute. For example Fᵢⱼ″ starts with dᵢdⱼ x⁴/3. In general k raises first enter at order at least 3k in F and 3k+1 in G. A trace term with excited spectators thus has extra powers. The norm-convergent series in §5 justifies using this counting for infinitely many possible occupation levels at fixed finite field count.

For y=F+bG with b fixed, the pure-slice minor y₀yᵢⱼ−yᵢyⱼ is −dᵢdⱼ x⁶/60+O(x⁷). The [first-order expanding law](CLOCK_ROOT.md#5-start-with-no-correlations-at-all) gave an imaginary term of order three instead. Its leading minor is unchanged on returning to the fixed basis. In that basis the single excitations start at second order in the reduced law and the double at third. Local basis rotations at order x cannot affect the leading order-three nonproduct component. Equivalently one can differentiate the root directly, as below.

Write M(x)=√(A+hB). Differentiating M² gives M₀M′+M′M₀=B, so M′ raises at most once. The second derivative has numerator 2B−2(M′)² in the same Sylvester equation. The vacuum-to-double entry comes only from the second term. Thus for y′=−iM y, yᵢⱼ starts at order three with a nonzero imaginary coefficient. In the second-order constraint that entry of the coefficient matrix is exactly zero. Squaring the first-order evolution brings in an extra iM′ term. Imposing its initial slope alone does not reproduce it.

## 4. Losing the direction and the precise volume

Put x=st, with t uniform on [−1,1]. Write y=aF+(b/s)G, so even a node at the reference volume or a slope growing like 1/s is allowed. Rescale the whole input mixture so that u+v=1 where u,v are the summed weights of |a|², |b|². The off-diagonal term may have any phase consistent with positivity. Set z=dᵢdⱼs⁶. At leading order all interference terms between a and b are odd in t and vanish. The limits below have errors O(s) uniform on that normalised family.

    P      = E + O(s),      E = u + v/3,
    C/z    = X + O(s),      X = u/252 + v/1296,
    J/z²   = D + O(s),      D = u/105300 + v/952560.

For example the denominators in X are 6²×7 and 12²×9 from the sixth and eighth moments. Those in D are 90²×13 and 252²×15. The errors are uniform by the convergent expansions of F and G/s on the rescaled interval and the bounded input coefficients. Both E and D are bounded away from zero on the simplex.

There is a sharp asymptotic lower bound. For all u,v,

    X² − (240500/154449) E D = ((74 E/24759 − 68250 D/131)/2)².

Consequently the limiting worst ratio is 240500/154449 ≈ 1.557148. Equality occurs at 89v=388u, which can be obtained by varying the physical slope with s. Fixed finite slopes with nonzero initial value instead give 325/196 ≈ 1.658163. Uniformity gives R>1.5 for all sufficiently small s, simultaneously for every pair of any fixed finite population, including arbitrary mixtures. The required s can depend on the masses and population. This result concerns each reduced pair. Pair entanglement of a mixed state does not by itself prove genuine multipartite entanglement.

**A limit on the conclusion.** For a fixed finite slope and an arbitrary distribution of t with finite support in [−1,1], the limiting ratio becomes (25/4) ⟨t⁶⟩²/⟨t¹²⟩ when the denominator is positive. A record putting probability p at |t|=1 and the rest at zero beats the separable bound at leading order exactly when p>4/25. At equality higher terms matter. Losing the witness need not mean losing entanglement. Common smooth positive densities at the reference point give the same leading moments as a uniform narrow window.

## 5. A finite interval without a level cutoff

For two equal fields set α=ν₁=ν₂=1 in the chosen units, s=1/10. Use the physical coefficients a,b of aF+bG in this section, without the 1/s rescaling. In the symmetric pair problem the amplitudes at 20 and 02 agree, so C is exactly the integrated population at 20.

### A convergent expansion

For y=Σ yₖ xᵏ solve recursively

    (k+1)(k+2) yₖ₊₂ = −A yₖ − Σ_{j=1}^k (2^(j−1)/j!) B yₖ₋ⱼ.

Each column has finite support. On total occupation ≤2k, the operator into the next enlarged space satisfies ‖A‖≤4(k+1), ‖B‖≤12(k+1) by the ladder coefficients. In fact the occupation bound on yₖ is 2 floor(k/3). If ‖y₀‖≤1, ‖y₁‖≤3 then ‖yₖ‖≤3ᵏ by induction. The sum of the positive coefficients of h weighted by 3^(−j) is h(1/3)≤1, using exp(2/3)≤3. The remaining inequality is 16(k+1)≤9(k+1)(k+2). Weighted norms with a fixed power of total occupation cost only a polynomial in k. This proves convergence and the equation near the window. For any finite positive masses and field count the same proof takes a larger base in place of 3, since the linear-in-k operator bounds still hold.

Truncate at degree 48. The norm error is at most 0.3⁴⁹/0.7. Both full and truncated columns have norm ≤1/0.7. Every integrated entry of a product of any two such columns has error ≤2×0.3⁴⁹/0.7² < 10⁻²⁴. This includes products between F and G and the two oriented columns. No finite oscillator cutoff is being assumed.

### A two-by-two certificate for every input

Let P,C,J also denote the real symmetric matrices of these three integrated forms in the columns (F,G). For example the cross entry of P is the average F₀G₀. Form

    T = 10¹² (2 C − 6×10⁻⁹ P − 250000000 J).

The [exact rational recurrence](clock_sheets.py) uses the unnormalised vectors √((2i)!(2j)!) |2i,2j⟩ to remove radicals. It integrates all polynomial products exactly. Its degree-48 matrices give

    T₁₁ ≥ 201,       |T₁₂| ≤ 0.9,       T₂₂ ≥ 0.26.

The entrywise error of T is below 0.001. Thus even the conservative diagonal bounds 200 and 1/4, with cross magnitude ≤1, make T positive definite. On a mixture use u=Σ|a|², v=Σ|b|², w=Σ Re(conj(a)b) with mixture weights absorbed in the amplitudes. Then w²≤uv. Positivity gives

    2 C > 6×10⁻⁹ P + 250000000 J,      C² > (3/2) P J.

There is no real-slope restriction. Both P and J are positive for every nonzero input by the leading terms of F,G. For the standing solution the unnormalised C is about 7.90×10⁻⁹ and J about 3.85×10⁻¹⁷. A sizeable ratio can accompany a very weak absolute signal. The exact finite certificate is a statement about this parameter choice and readout, without an observational sensitivity claim.

## 6. Verification and implications

[ClockSheets.lean](ClockSheets.lean) checks 24 results. These include the separable bound, leading coefficient arithmetic, sharp asymptotic inequality and equality case, a conditional limit comparison, error arithmetic, positivity of the finite matrix and the final implication. [Independent checks](clock_sheets.py) use the orthonormal derivative recurrence for 168 pair and initial-column combinations with 2–8 fields. The degree-48 matrix calculation and rational comparisons are performed by Python. The functional analysis, trace, choice of readout, uniformity argument and physical interpretation are outside Lean.

A shared classical signal driving separate local unitaries on a product, even with randomised signals, leaves the field mixture separable. The common second-order constraint plus the specified readout evades that description. The readout is global and the homogeneous constraint enforces a joint relation. There is no proof here that a local quantum gravitational mediator exists. The result leaves open how an initially empty substrate supplies the constraint, the reference state or a physical detector.

The calculation separates two questions about a first clock. Correlations can appear without choosing which way the clock runs. Conservation of the signed current prevents the standing solution from picking a net direction by itself. A proposed direction-selection mechanism needs to account for that conservation law, for example by distinguishing correlated sectors and tracking any compensating current.
