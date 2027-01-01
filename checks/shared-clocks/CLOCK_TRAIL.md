# Can a sequence of weak readings keep a direction?

[Single reading](CLOCK_DILATION.md) · [Lean](ClockTrail.lean) · [Numerical check](clock_trail.cpp) · Output · [Many origins](CLOCK_ORIGIN.md)

[A clock from separated waves](CLOCK_PULSES.md) asks when a related gravitational scalar can acquire an everywhere timelike gradient through local propagation without a schedule of pulses.

A shared clock needs to retain a distinction through later interactions. The previous small-volume result compares fields at **one** volume. Here every reading changes the wave that reaches the next one.

In the model below, the limiting distribution of whole records puts probability one on sequences which eventually repeat a single sign. The last reversal has an exponentially bounded tail in the number of readings. The infinite string has finite Shannon entropy. Each orientation has probability one half. The string records a direction, with no calibration of elapsed time.

The spacing, strengths and blank registers are supplied. The limit is toward decreasing volume in a homogeneous equation with geometry already specified. It cannot establish that an expanding universe acquired its clock spontaneously. The estimates below are analytical arguments. The formal and numerical checks cover parts of the argument only.

## 1. The experiment

Keep the [quadratic volume constraint and data](CLOCK_DILATION.md#1-model-and-relation-to-other-clock-calculations) in n≥3 species. Write t=log(V₀/V), H=|p|, p=−i∇ in field coordinates q, and M a positive diagonal matrix. Denote the Cauchy derivative by U. Between readings,

    F′=U,   U′=−H²F+S,   S=−exp(−2t)|Mq|²F,
    F(0) ∝ exp(−Σⱼ Mⱼ qⱼ²/2),   U(0)=0.

Start with one empty word. At tₖ=T·4ᵏ for k=0,1,…, T≥1, choose any predetermined species jₖ (cycling through all of them is allowed). Set ηₖ=c·2⁻ᵏ with 0<c≤0.1. On each word of length k, create two orthogonal children labelled r=±1,

    (Fᵣ,Uᵣ)=(KᵣF,KᵣU),     Kᵣ=kᵣ(Dⱼ),
    Dⱼ=(qⱼpⱼ+pⱼqⱼ)/2,      kᵣ(d)=exp(rηd/2)/√(2 cosh(ηd)).

Both Cauchy components change. Carry the full tree forward linearly. Never renormalise individual children. In particular any later readout sees the earlier disturbance. The scalar identity Σᵣ kᵣ²=1 allows a unitary implementation across each prescribed surface. On a fresh three-state register let v=Σᵣkᵣ(d)|r⟩ and b be its orthogonal blank. The reflection I−|b−v⟩⟨b−v| swaps b and v. Apply it by spectral calculus to both components. The jump preserves their joint inner products and Wronskians, with the earlier registers untouched. This defines matching conditions. A gravitational Hamiltonian generating the pulses, their switching cost and an infinite stock of blanks are separate physical issues.

The finite readout convention uses the positive weights ‖Fₕ‖²/Σₕ‖Fₕ‖² on words h at one surface, when defined. A later surface can change these marginal weights. We will show convergence to the marginals of a single infinite law, without assuming consistency at finite surfaces. Signed current is a different quantity.

## 2. Uniform bounds despite the growing tree

All norms below include the square sum over words and, where present, signs. Constants can depend on the data, T and c. In the following estimates K denotes the column of both kᵣ. For a shift by iα, the summed squared modulus is

    cosh(ηd) / √(cosh²(ηd)−sin²(ηα)) ∈ [1, sec(ηα)].

We use |α|≤5. The [logarithmic contour argument](CLOCK_DILATION.md) works throughout this closed strip since 5η≤0.5<π/2. Equivalently take a Fourier transform in the logarithm of the relevant absolute coordinate on each half-axis, first on compactly supported smooth log packets and then by weighted graph closure. Moving qⱼ through K shifts Dⱼ by +i, moving pⱼ through shifts by −i. Other coordinates commute. Products follow by successive shifts in the indicated order. In particular pₗqᵝ uses the shift βⱼ−δⱼₗ, and multiplication by |pᵢ|^(−1/4) adds iδᵢⱼ/4 to the argument. The sum of squared pulse strengths is 4c²/3. Since log sec x≤x² for |x|≤1/2, products of the norm factors are bounded even for infinitely many readings.

Write E=‖U‖²+‖HF‖²+exp(−2t)‖|Mq|F‖². Between readings E′ is minus twice its potential term. At each jump E⁻≤E⁺≤sec(ηₖ)E⁻. Consequently

    E(0) exp(−2t) ≤ E(t) ≤ E(0) exp(4c²/3).

This upper bound on amplification by the matching conditions is a wave-energy estimate. It says nothing about heat spent building or resetting the apparatus.

We detail the regularity needed here because arbitrary repeated sharp projections would invalidate it. For |β|=m≤4, use the wave energy of qᵝF. Its square root grows between jumps by at most the integral of the commutator source. The commutator with the Laplacian involves gradients of terms of order m−1 and undifferentiated terms of order m−2. The weighted pair has the same jump estimates with shifts of magnitude at most m+1. Induct from the unweighted energy, integrating qᵝU to bound the displacement (the norm of qᵝF also has bounded total jump factors). This yields

    √E(qᵝF) ≤ C(1+t)ᵐ,      ‖qᵝF‖ ≤ C(1+t)^(m+1).

Commuting pₗ through the equation costs a source bounded by C exp(−2t)‖|Mq|F‖≤C exp(−t), with shifts at most two at a jump. It follows that ‖H²F‖+‖HU‖≤C. These energy inequalities can first be applied between finitely many pulses by approximating the data in the displayed weighted norms by smooth compactly supported functions, solving on their finite propagation cones, and passing by the same estimates on differences. The multiplier bounds preserve these domains at each surface. There is no accumulation at finite t.

For every i we have

    ‖H⁻¹S‖ + ‖ |pᵢ|^(−1/4) H⁻¹ S‖ + ‖Dᵢ H⁻¹ S‖
       ≤ C ‖(1+|q|²) S‖ ≤ C exp(−2t)(1+t)⁵.

For the singular multipliers take three momentum coordinates including i. In their unit ball, the squared weight is bounded by |pᵢ|^(−1/2) times the inverse square of their radius, integrable in three dimensions. The Fourier supremum in the three variables with L² norm in the others is bounded by Cauchy–Schwarz using the two position moments. Outside the ball, H⁻¹≤1 and the remaining slab |pᵢ|<1 needs only one position moment. For the last term expand Dᵢ=i(pᵢ∂ₚᵢ+1/2) and use |pᵢ|/H≤1. No uniformity in the number of species is required.

## 3. The two wave directions mix at a pulse

Set s=±1, Rᵢ=pᵢ/H, Wᵢ=pᵢ²/H and

    gₛ=(F+s i H⁻¹U)/2,     gₛ′=−isH gₛ+s i H⁻¹S/2.

The second identity holds between pulses. At a pulse the exact rule is

    gₛ⁺=K gₛ⁻ + (s/2) ΔK (g₊⁻−g₋⁻),
    ΔK=K̃−K,     K̃=H⁻¹ K H = Σₗ Rₗ K(Dⱼ+iδⱼₗ) Rₗ.

Indeed H=ΣₗpₗRₗ. The map f↦(Rₗf)ₗ is an isometry and its adjoint a contraction. Thus K̃ has norm at most √sec η. With the negative weight |pᵢ|^(−1/4), the shifts have size at most 5/4. Apply these estimates separately to F and H⁻¹U using the parallelogram identity, then integrate the source estimate from §2 between pulses. Together with the differentiated energy bound, this proves

    ‖g‖ + ‖Hg‖ + ‖H²g‖ + ‖ |pᵢ|^(−1/4) g‖ ≤ C.

We need the size of the mixing, too. Uniformly in the fields at each pulse,

    ‖ΔK‖ + ‖[Dᵢ,ΔK]‖ ≤ Cη,
    ‖HΔK f‖ + ‖[Wᵢ,K]f‖ ≤ Cη ‖Hf‖.

Here are details. In log momentum, Rₗ has bounded derivative with respect to log|pⱼ|. For any such bounded multiplier R, ‖[R,exp(iuDⱼ)]‖≤C|u|. Writing the scalar k(d)−k(0) by integration of its Fourier-expanded derivative gives the kernel (exp(iud)−1)/(iu). After commuting R the denominator cancels in the norm estimate. The Fourier L¹ norm of k′ is O(η) by scaling, since the derivative at unit strength is smooth and exponentially decaying with all derivatives. One can first use the truncated integral on the domain of Dⱼ and then extend the bounded commutator. Consequently [Rₗ,K]=O(η). Fixed shifts of K differ by O(η) by the bounded strip derivative. The formula for K̃ now gives ΔK=O(η), and [Dᵢ,ΔK]=i[K̃,Rᵢ²] since [Dᵢ,H]=iWᵢ and all D commute. Finally HΔK=[K,H]. Use H=Σₗ Rₗpₗ and Wᵢ=Rᵢpᵢ, with the p-shift bound, to obtain the second line.

## 4. The probability of recording the other direction becomes small

For each species i, Bᵢ,ₛ=Dᵢ−stWᵢ transports exactly under free evolution, since Bᵢ,ₛ exp(−istH)=exp(−istH)Dᵢ. For the actual wave, the norm b of (Bᵢ,ₛ gₛ) over s and words grows between readings by at most the integral of C(1+t)⁵ exp(−2t) plus C t‖S‖, using Wᵢ/H≤1. At a jump,

    b⁺ ≤ (1+Cηₖ)b⁻ + Cηₖ(1+tₖ).

For K gₛ commute B through K. For the mixing term use §3 and ‖Dᵢg‖≤b+t‖Hg‖, which also covers mixing with the opposite sign. The initial norm is finite. The product of (1+Cηₖ) is bounded and Σₗ≤ₖ ηₗtₗ=O(2ᵏ). Hence b=O(2ᵏ) at the kth reading, uniformly over the finite list of i.

First consider the auxiliary child h=K₋ₛ gₛ⁻ for i=jₖ. This term omits the pulse mixing, which is added back in §5. The scalar d↦sd·k₋ₛ(d)² is bounded above by C/η. Thus

    0 ≤ tₖ ⟨h,Wᵢh⟩ = s⟨h,Dᵢh⟩−s⟨h,Bᵢ,ₛ h⟩
                     ≤ C(ηₖ⁻¹ + b + ηₖtₖ).

The last inequality uses [Wᵢ,K] from §3. Therefore the Wᵢ moment is O(2⁻ᵏ). Put a=2^(−k/4). The negative moment bounds the squared mass of h on |pᵢ|<a by Ca^(1/2). The H norm bounds that on H>1/a by Ca². Both bounds pass to h by the shifted multipliers. Everywhere else Wᵢ≥a³, so the remaining squared mass is at most C2⁻ᵏ/a³. Adding and summing over both signs gives

    eₖ = Σₛ ‖K₋ₛ gₛ⁻‖² ≤ C 2^(−k/8).

All earlier words are included. The estimate is deliberately conservative.

## 5. A single limiting law on entire histories

Use the countable set Σ of infinite sign strings which become constant. A word h of length k and direction s give the address h followed by s forever. The addresses are distinct at fixed depth. Store exp(istH)gₕ,ₛ in that coordinate of Z in ℓ²(Σ,L²), with zero elsewhere. This is an isometry at each depth. Using this space **does not guarantee convergence**. A sequence that continually moves its mass to new addresses can have no strong limit.

Between readings only the integrable source changes Z. At reading k the auxiliary child Kₛ gₛ stays at the old address, while K₋ₛ gₛ moves to a new address. Since 0≤Kₛ≤1 and Kₛ²+K₋ₛ²=I, the square of the norm of this change is at most 2eₖ. The omitted mixing has norm O(ηₖ). Thus the differences between successive pre-pulse vectors are summable. There is a strong limit z with

    ‖Z−z‖ ≤ C 2^(−k/16)

after k readings, including the interval to the next reading (adjust C for the first few). The H² bound in §3 and ‖Hf‖²≤‖f‖‖H²f‖ applied to differences give convergence in H norm as well.

The limit has positive norm. Otherwise the kinetic norm (‖U‖²+‖HF‖²)^(1/2) tends to zero by H convergence. It cannot decrease at a pulse. Between pulses its absolute change is bounded by the integral of ‖S‖. Integrating backwards from the zero limit bounds it by C exp(−2t)(1+t)³. Also ‖F‖ tends to zero, is unchanged at jumps and varies by at most the integral of ‖U‖ between jumps. It satisfies the same decay bound. Now ‖|q|F‖²≤‖F‖‖|q|²F‖ and §2 give E=o(exp(−2t)), contradicting its lower bound.

Define μ(ω)=‖zω‖²/‖z‖². The mass of strings not constant from index k onward is at most C 2^(−k/8), since Z after k readings vanishes on those coordinates. This also bounds the tail of the first index of permanent agreement. Its expectation is finite, as is the entropy of the entire word. For example, encode that index in unary with a terminator, then encode the signs up to and including that index. The resulting prefix code has finite mean length.

To compare with the actual matter weights at depth k≥1, first truncate z to strings constant from index k−1 onward. This discards norm O(2^(−k/16)). Now each k-letter prefix has at most one retained direction. Undo its unitary phase and combine the two directions per prefix. This operation has norm at most √2 on addresses constant from k onward. On Z it gives exactly Fₕ, and on the truncated z it preserves each retained weight. By Cauchy–Schwarz the ℓ¹ distance of the squared norms is O(2^(−k/16)). The normalising denominator converges to ‖z‖²>0. Thus the finite laws approach the corresponding k-letter marginals of μ in total variation. This last comparison rules out a spurious limit produced solely by the embedding.

Complex conjugation reverses both the sign of D and the wave direction. Exchanging every register label at the same time preserves the data and matching conditions. The two limiting signs have equal mass. For any prefix h the signed current of its descendants is constant after h is present. With the inner product linear in its second entry,

    −2 Im ⟨Fₕ,Uₕ⟩ = 2 Σₛ s ⟨gₕ,ₛ,Hgₕ,ₛ⟩
                    = 2 Σ_{ω extending h} s∞(ω) ⟨zω,H zω⟩,

where the first two expressions are evaluated at the birth of h, and the last follows by H convergence. The second identity uses conservation summed over descendants. Total signed current remains zero. This does not select a unique positive probability prescription for the gravitational constraint.

## 6. Numerical control and proof boundary

[clock_trail.cpp](clock_trail.cpp) tests the pulses on a free momentum fibre, with S=0, |p⊥|=1, u=log p₁ on [−3,3), H=√(1+exp(2u)) and D₁=i∂ᵤ. The initial displacement including the square-root Jacobian is proportional to exp(−u²/0.12) and U=0. The experiment uses the same field five times with T=5 and c=0.08. It propagates the two components exactly at each grid momentum and applies both pulse outcomes by periodic FFT. The FFT helper comes from [the single-surface calculation](clock_dilation.cpp). Compile with C++17, assertions enabled.

| Reading index | Log-volume label | Weight with last two signs different | Weight with all signs equal |
|---:|---:|---:|---:|
| 0 | 5 | — | 100% |
| 1 | 20 | 41.80% | 58.20% |
| 2 | 80 | 29.08% | 45.34% |
| 3 | 320 | 11.33% | 43.62% |
| 4 | 1,280 | 1.77% | 43.56% |

The weight on agreement **since the first reading** can fall even while recent readings agree more reliably. At zero strength all 32 words have the same weight and 6.25% have all signs equal. The code checks norm preservation at each split, current conservation for every parent, the energy inequalities, complement symmetry and the zero-strength control. The 16,384 and 32,768 grids agree on the final word law within 10⁻¹² in total variation. The previous-prefix weights drift by about 5.27 × 10⁻⁵ at the third reading, even though each jump preserves norm. See output. This is a check on a free fibre, with finite Fourier and window errors. It does not simulate the massive equation or certify the infinite tail.

[ClockTrail.lean](ClockTrail.lean) verifies finite-word addresses, the scalar split estimate, a rescaled growth step, the three-region inequality, convergence and its error given the geometric estimates, a contraction bound for omitted mass and the almost-sure constant-tail implication for summable disagreement probabilities. The differential equation, operator estimates, derivation of the geometric bounds, limiting matter law and current interpretation are analytical work outside Lean. The model provides a repeatable binary distinction **conditional on** the supplied pulses and volume ordering. Neither the origin of the first pulse nor the spread of its convention between spatial regions follows from it.
