# Quantum fluctuations of a gravitational clock

[Classical pulses](CLOCK_PULSES.md) · [Input resolution](CLOCK_RESOLUTION.md) · [Lean](ClockQuantumRate.lean) · [Numerics](clock_quantum_rate.cpp) · Output

[The curvature integral](CLOCK_CURVATURE.md) uses the distribution of an entire field on one slice of a separate FLRW background. It avoids assuming simultaneous sharp readings of successive increments.

Two adjacent increments of one reduced gravitational observable have a normalised vacuum overlap approaching **2i log(2)/π**. They cannot be simultaneous sharp classical readings. The spatial average is blind to the relative directions of the two initial waves, even if all its fluctuations are available. A spatial harmonic of the same constraint retains information about that angle.

This calculation prescribes how to construct certain operators after symmetry reduction. The area variable, field equations, time orientation and reference vacuum are inputs. The calculation neither quantises an independent metric nor derives a cosmic beginning or a discrete unit of time. The [many-origin model](CLOCK_MERGER.md) asks a separate question about agreement between local readings.

## 1. Which observable?

Use t ≥ 1 and a circle of length 2π from [the toroidal Einstein–scalar solution](CLOCK_PULSES.md#1-a-local-test-with-a-gravitational-meaning). Classically, with α the log conformal factor on the base,

    C = α + log(t)/4,    w = √t Y,    P = w_t − w/(2t),
    w_tt − w_zz + w/(4t²) = 0,
    C_t = R = |P|² + |w_z|²,       C_z = F = 2 P·w_z.

Once the symmetry orbits are fixed, the scalar exp(−2C)/8 is the planar mass in the convention of the pulse note. Our observable is an increment or variation of C itself. The exact compatibility identity is ∂ₜF = ∂_z R.

Quantise the nonzero modes, omitting the homogeneous momentum. Use s scalar species (two in the example), ℏ = 1 and canonical field units, absorbing a fixed positive conversion into the response unit. For each species take

    w(t,z) = (2π)^(−1/2) Σ_{r≠0} [aᵣ f_|r|(t) exp(irz) + adjoint],
    fₙ(1) = 1/√(2n),     fₙ′(1) = −in fₙ(1),    dₙ = fₙ′ − fₙ/(2t).

Each fₙ solves the indicated wave equation at mode n. Operators a obey the canonical oscillator relations. Ω is their vacuum. Use symmetric products, Wick ordered with respect to Ω. This is a particular finite prescription for the subtractions. For context on the rescaled free field and the residual momentum constraint see [Corichi et al.](https://arxiv.org/abs/gr-qc/0607136).

Take Fourier coefficients with (1/2π)∫ exp(−iqz) dz. The constraints imply F₀ = −Σ r Nᵣ/π, zero on the physical momentum-zero sector, and ∂ₜF_q = iq R_q. The latter holds term by term at a common mode cutoff, then in finite-particle matrix elements or smeared as distributions. For q ≠ 0 use C_q = F_q/(iq) on the kinematic space. The strength of this harmonic is translation invariant. For the spatial mean use ∫ R₀ dt between two areas. This avoids assigning a sharp operator value to each instantaneous rate.

## 2. Why a window matters

With a sum over positive n and species, suppressing the species index,

    R₀ = (1/π) Σ [Aₙ(Nₙ+N₋ₙ) + Bₙ aₙ a₋ₙ + conjugate(Bₙ) aₙ† a₋ₙ†],
    Aₙ = |dₙ|² + n²|fₙ|²,      Bₙ = dₙ² + n² fₙ².

The Wronskian gives Aₙ² − |Bₙ|² = n². Uniformly on compact area intervals,

    Bₙ(t) = i exp(−2in(t−1))/(2t) + O(1/n),       Aₙ(t) = n + O(1/n).

To see this, the free solution f⁰ = exp(−in(t−1))/√(2n) has a Duhamel correction with kernel −sin(n(t−u))/(4nu²). Iterating the integral or bounding by Grönwall gives f = f⁰ + O(n^(−3/2)). Also

    f′ + i n f = −∫₁ᵗ exp(in(t−u)) f(u)/(4u²) du = O(n^(−3/2)).

In the leading term integrate the oscillating exponential by parts once. Bound the correction absolutely. Factor B into (d+i n f)(d−i n f) to obtain the estimate.

At fixed t the variance on Ω through mode N is sN/(4π²t²) + O(log N). For a compactly supported positive finite measure μ on [1,∞), set aₙ = ∫ Aₙ dμ and bₙ = ∫ Bₙ dμ. The variance of the corresponding sum is

    s/π² Σ |bₙ|².

It is finite **exactly when μ has an L² density**. The error sequence is square summable. The leading coefficients are proportional to the Fourier coefficients of μ/t folded modulo π. Since this measure is real, one half of the Fourier series suffices. Parseval and uniqueness of Fourier coefficients identify an L² density on the circle. Each positive contribution to the folded density is bounded by the whole, and only finitely many periods occur. Multiplying back by bounded t gives the assertion in the original variable. Signed measures could cancel across periods. The criterion concerns the vacuum second moment.

### Defining the operator

For nonzero μ, the reverse triangle inequality in the future cone gives

    ωₙ = √(aₙ² − |bₙ|²) ≥ n ∫ dμ,
    aₙ − ωₙ = |bₙ|²/(aₙ+ωₙ).

Indeed Aₙ(t)Aₙ(u) − Re(Bₙ(t) conjugate(Bₙ(u))) ≥ n² by the pointwise identity. A two-mode squeeze, with the phase chosen to absorb the phase of bₙ and tanh(2rₙ) = |bₙ|/aₙ, diagonalises each bracket as

    ωₙ (Ñₙ + Ñ₋ₙ) − (aₙ − ωₙ).

The change preserves momentum. Since sinh²(rₙ) = (aₙ−ωₙ)/(2ωₙ) = O(n⁻²), the product of squeezes exists. Choose positive vacuum overlaps 1/cosh rₙ. Their deficits are summable, so both the products and their adjoints are Cauchy on finite-mode vectors, hence strongly convergent. For Σ |bₙ|²/n finite the constant subtraction converges as well. This defines a lower bounded selfadjoint operator by conjugating the diagonal number sum. The cutoffs are partial sums in the same transformed number basis and converge in strong resolvent sense. L² densities satisfy the condition.

In the original vacuum the spectral outcome for **one** such observable has the law

    −D + Σ_{n,i} 2ωₙ Kₙᵢ/π,     D = (s/π) Σ (aₙ−ωₙ),
    Pr(Kₙᵢ=k) = (1−pₙ)pₙ^k,     pₙ = |bₙ|²/(aₙ+ωₙ)².

The geometric counts are independent because the squeezed vacuum factorises over opposite pairs and species. In each pair the two occupations are equal. The geometric mean cancels the subtraction, and the variance reproduces the formula above. A product law for one window gives no joint spectral law for different windows.

## 3. A complex overlap between adjacent readings

Let Dⱼ = ∫_{a+jh}^{a+(j+1)h} R₀(t) dt for j = 0,1 and a ≥ 1. With sinc(x) = sin(x)/x, the corresponding b coefficients are

    bₙⱼ = ih exp(−2in(a−1+(j+1/2)h)) sinc(nh)/(2a) + eₙⱼ,
    ‖e·ⱼ‖₂ = O(h).

Integrating the O(1/n) error costs O(h) in sequence norm. Freezing 1/t at 1/a costs O(h^(3/2)) by Parseval. Write the inner product conjugate-linear in the first argument. Since DⱼΩ contains the conjugate coefficients, the cross term is s/π² times Σ bₙ₀ conjugate(bₙ₁). Riemann sums give

    ‖DⱼΩ‖² = sh/(8πa²) + o(h),
    ⟨D₀Ω,D₁Ω⟩ = i sh log(2)/(4π²a²) + o(h).

The integrals on the positive half-line are ∫ sinc² x dx = π/2 and ∫ sinc² x exp(2ix) dx = i log 2. The first follows from Parseval on an interval. For the second, the real part cancels by scaling the integrals of (1−cos(cx))/x² at c = 2,4. Integrating the imaginary part by parts gives ∫ (cos(2x)−cos(4x))/x dx. With cutoffs ε and L, substitution leaves integrals over [2ε,4ε] and [2L,4L], tending respectively to log 2 and zero.

**The normalised overlap tends to 2i log(2)/π.** A joint spectral resolution for the two selfadjoint operators would make this inner product real. Thus sufficiently short adjacent windows fail to commute strongly even on the momentum-constrained theory. The argument uses vectors in both domains and avoids assuming products of unbounded operators exist on Ω. It makes no sequential measurement claim.

The variance estimate is uniform on compact intervals. Summing individual vacuum variances over finer partitions of [a,b] gives s(1/a−1/b)/(8π). At fixed mode cutoff the sum tends to zero with mesh size. The continuum limit comes first. These sums do not define a classical stochastic trajectory.

There is a useful control. In the expression for |P|²,

    |P|² = |w_t|² − |w|²/(4t²) − ∂ₜ(|w|²/(2t)).

Omitting the last term changes the clock. The remaining pair coefficient is O(1/n), so its window variance is O(h²). The measured geometric boundary term matters. Adding a c-number counterterm leaves the centred overlap unchanged but can move a sign threshold.

## 4. Sign of a very short reading

Now use the **average rate** D₀/h, with μ = dt/h on [a,a+h]. Denote its subtraction by D(h), put L = log(1/h) and c₀ = s/(8πa²). In vacuum,

    D(h) = c₀ L + O(1),       Pr(D₀/h ≥ 0) ∼ 1/L.

This is relative to the chosen reference vacuum. It concerns a normal-ordered difference. A negative outcome does not mean a physical history runs backwards. Other models of signed vacuum fluctuations include [Fewster, Ford and Roman](https://arxiv.org/abs/1004.0179).

For the first estimate the leading b coefficient in §3 divided by h has error O(1/n) uniformly. Integrate (1/t−1/a) times the exponential by parts to see this for the frozen factor. Thus

    aₙ−ωₙ = sinc²(nh)/(8a² n) + O(n⁻²),
    pₙ = O(n⁻²),       n²pₙ → 1/(16a²) for n → ∞, nh → 0.

The sum of sinc²(nh)/n through 1/h differs from the harmonic sum by O(1), and the remaining tail is bounded. This gives D(h).

For the sign, set y = D(h) and weights wₙ = 2ωₙ/π = 2n/π + O(1/n). For every fixed u > 0,

    s Σ_{wₙ≥uy} pₙ ∼ c₀/(uy).

Sum first through My with M fixed, then bound the rest by O(1/(My)) and send M to infinity. One count with weight at least y supplies the lower bound by independence. For the upper bound split at δy. The probability of two or more counts above that split, including repeats in a single mode, is O_δ(y⁻²) by the geometric second factorial moments. The total below the split has mean O(log y) and variance O(δy) for fixed small δ and large y. Its probability of exceeding εy is at most O(δ/(ε²y)) by Chebyshev. Otherwise a single large count must weigh at least (1−ε)y. Take the large-y limit, then δ down to zero, then ε down to zero. This gives c₀/y ∼ 1/L. Rare positive outcomes balance a typical negative reading. The unscaled increment still tends to zero in vacuum mean square.

For any **fixed normal state**, the probability of a negative rate tends to one, without a claimed universal asymptotic constant. First take a finite occupation vector supported on finitely many modes. Its low-frequency terms have uniformly bounded second moments. In the remaining vacuum tail the probability of any transformed occupation above index K is O(1/K) uniformly. For fixed K the divergent subtraction dominates, then let K grow. Approximate a general density operator in trace norm, using that spectral projections have norm at most one.

At a = 1 the pointwise coefficients are Bₙ = i/2 + 1/(8n), Aₙ = n + 1/(8n) and ωₙ = n for that point. The limiting ground weight for the averaged window is (π/(4 sinh(π/4)))^s by pₙ → 1/(16n²+1), dominated convergence and the product for sinh. This limit of weights requires no sharp-time rate operator.

### Competing large amplitudes and fine resolution

Use [the projected coherent preparations](CLOCK_PULSES.md#6-a-quantum-measurement-of-the-same-orientation-parameter) with amplitude M and fixed unit profile b. Write r(a) for the classical spatial mean of R at unit amplitude. As M → ∞ and h → 0 together,

    (D₀/h + D(h))/M² → r(a) in probability.

To verify it, split the modes at floor M. For the low part before momentum projection the coherent mean is M² times the corresponding partial classical average. Its variance is O(M+M²). After displacement the vacuum pair contribution is O(M), and the linear contribution is bounded by a constant times M² Σ r²|bᵣ|². The partial classical averages tend to r(a) by summable tails and continuity. Since the operator commutes with projection, the Chebyshev error at scale M² is inflated at most by 1/Z₀ = O(M), still tending to zero. The low subtraction is O(log M).

For the high part, the projected probability of any original occupation is at most M² Σ_{|r|>M}|bᵣ|² = o(1). This follows by conditioning independent Poisson counts and using Z₋ᵣ/Z₀ ≤ 1. Projecting the high modes to their original vacuum therefore changes the normalised vector by o(1). In that vacuum the probability of any transformed high occupation is O(1/M). The high contribution above its subtraction consequently vanishes in probability. Combining the commuting low and high parts proves the estimate.

If L/M² → λ finite, the measured rate divided by M² tends to r(a) − c₀λ. The equality case of this leading comparison leaves the sign unresolved. The scale is specific to this operator, state family and subtraction.

## 5. The mean misses a spatial distinction

Independent orthogonal rotations of the species in each pair of modes ±n preserve every R₀ window and the momentum projection. They can change the relative orientation c of the even and odd pulse families arbitrarily. Thus the entire algebra generated by the spatially averaged windows has identical statistics for those preparations.

For q ≠ 0 the ordered annihilation coefficient of F_q for signed indices n+m = q is

    i (m d_|n| f_|m| + n f_|n| d_|m|)/(2π).

For n positive large and m negative the leading frequencies cancel. What remains in the parentheses is −q f_|n| f_|m|/(2t) plus the two terms from f′ + i|n| f and its counterpart. All are O_q(1/|n|). Thus the pair kernel is square summable at a *sharp* area. The number term is a shift of fixed size with weights O_q(1+|n|). In particular, for two species at area 1 the squared vacuum norm of F₁ is 1/(8π²), by summing 1/(8π² n(n−1)) for n ≥ 2.

Let T be the closure of F_q from the momentum-zero sector to sector −q on the finite-mode, finite-occupation span. Its adjoint contains F₋q there by the coefficient formulas, proving closability. Coherent vectors with Σ r²|bᵣ|² finite and their projections admit the same formulas by truncation in the graph norm. Indeed the shift on a k-particle sector is bounded by a constant times the sum of single-particle weighted norms, and the square summable pair terms by O_q(k+2) times the sector norm. The coherent factorial tails sum these bounds. The strength |T| = √(T* T) is a positive selfadjoint observable on the physical sector. Divide by |q| for the corresponding strength of C.

For odd q the unit classical F_q is β = c h_q(t). Here h_q is the q coefficient of X₊¹ X₊² − X₋¹ X₋² in the notation of [the two travelling profiles](CLOCK_PULSES.md), at reference area 1. The same-family contributions have even parity. At late areas the two products approach oppositely moving antiperiodic profiles uniformly. Each limiting product is nonzero somewhere by the pulse bounds off the two supports. Choose an odd coefficient nonzero in one profile. The difference of the two counter-rotating phasors then has positive limsup in magnitude. There is no assertion of a uniform lower bound at every area or for every q.

For fixed t,q in the projected coherent family,

    ‖ (|T|/M² − |β|) ψ ‖ = O(1/M),      ψ = P₀|Mb⟩/√Z₀.

Here is the projection estimate behind the claim. Displacing F_q by the Weyl operator W(Mb) and subtracting its classical part M²β leaves on Ω a vector u of norm O(M+1) in at most two particles. The adjoint has the conjugate classical part and the same estimate. For any such u and any momentum j,

    ‖Pⱼ W(Mb)u‖² ≤ const ‖u‖²/M.

Indeed group averaging bounds the squared norm by the angular average of the absolute matrix element of a displacement Δ = M(R_θ b−b) between vectors u and R_θ u, where R_θ translates the circle. Normal ordering that displacement terminates at degree two on each side, giving an upper bound const ‖u‖² (1+‖Δ‖⁴) exp(−‖Δ‖²/2). The nonzero unit mode gives ‖Δ‖ ≥ const M|θ| on [−π,π]. Integration proves the bound.

Set η = P₋q|Mb⟩/√Z₀ with the **same** denominator as ψ. Using Z₀ ≥ const/M and the momentum shift gives

    Tψ = M²βη + O(M),      T*η = M² conjugate(β) ψ + O(M).

For nonzero β apply the selfadjoint block with off-diagonal entries T*,T to (ψ, exp(i arg β)η). Its residual at M²|β| is O(M). The spectral theorem and ||x|−r| ≤ |x−r| for r ≥ 0 give the same bound after taking the absolute value of the block. The first component proves the estimate. For β = 0 use ‖|T|ψ‖ = ‖Tψ‖ directly. This detects a magnitude and leaves the sign of c unresolved.

## 6. Verification and scope

[ClockQuantumRate.lean](ClockQuantumRate.lean) checks 21 supporting statements including coefficient compatibility, cancellation, the boundary identity, Wronskian and squeeze algebra, scalar tail comparisons, the absolute-value residual and error propagation. The operator construction, asymptotics, stochastic arguments and interpretation are analytical, outside those formal checks.

[The finite calculation](clock_quantum_rate.cpp) uses the exact Bessel solutions, the primitive t B + f d and its real diagonal analogue. It compares the primitive against Simpson integration, checks the Wronskian and contrasts two spatial cutoffs for the pulses. With a = 1, h = 1/2048 and N = 262144 the output gives normalised overlap 0.001357 + 0.442420 i, compared with the continuum prediction 0 + 0.441271 i. Holding Nh fixed leaves a tail error. This check cannot establish the limit, noncommutation or the rare-event asymptotic. Compile on Linux with g++ -std=c++17 -O3 -Wall -Wextra -Werror and assertions enabled.
