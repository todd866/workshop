# The quantum cost of a delayed change in acceleration

[Lean](ClockSqueeze.lean) · [Checks](clock_squeeze.py) · Output · [Classical calculation](CLOCK_LAG.md)

[A different quantisation](CLOCK_ROOT.md) uses volume as a clock and finds a joint phase effect that survives averaging over the initial total-energy phase.

Two preparations have **the same joint probability distribution for every initial oscillator occupation number**. The fields have zero mean. Rotate the squeezing axes by a quarter turn, keeping all those probabilities fixed. In the finite model below, the resulting cosmological volumes agree through derivative 65. At a later time one mean geometry accelerates and the other decelerates.

The distinction resides in the orientation of the fluctuations. It needs no entanglement. A classical Gaussian ensemble reproduces the mean equations. The difference between a classical and quantum account appears in the second moments of the stress itself.

The main quantitative result bounds fluctuations of the matter source. At an accelerating instant in the specified finite model, with centred Gaussian matter, the total matter energy E and the relative variance of the source obey

    E/(ℏM) · Var(F̂)/⟨F̂⟩² ≥ c*,             3.49868 < c* < 3.49869.

Here M is the lowest allowed angular frequency. The constant is sharp over the class, including correlated and entangled Gaussian states. Independent identical squeezed modes attain it. For 10% relative standard deviation one needs at least 349.868 quanta of energy in units of ℏM, counting the ground term. This is a necessary cost. A single high-energy mode need not be quiet.

## 1. Model and conventions

Use the [flat homogeneous scalar model](CLOCK_LAG.md#1-setup-and-precise-claims) with a compact comoving cell of volume V₀ at a=1. Treat this cell as the entire torus. Set B=a³ and keep K positive-mass homogeneous real scalar oscillators. The metric is classical and is sourced by expectation values in the evolving state. The oscillator Hamiltonian is the ordinary canonical one on that metric. Use the **unsubtracted** finite Hamiltonian. These choices specify the model. An infinite tower or a local quantum field requires a prescription for the vacuum and for composite observables.

For each mass m set

    π_m = V₀ B φ̇_m,     [φ_m,π_n] = iℏ δ_mn,
    U_m = √B m φ_m,     V_m = π_m/(V₀√B),        [U_m,V_m] = iν_m,     ν_m = ℏm/V₀,
    P̂_m = V_m²+U_m²,    r̂_m = V_m²−U_m²,         ŝ_m = −(V_m U_m+U_m V_m).

Use unhatted letters for means, P=ΣP_m, R=Σr_m, Z_m=r_m+i s_m, g=3H and ω_m=2m. The total matter Hamiltonian is V₀ΣP̂_m/2. Heisenberg evolution gives U̇=gU/2+mV and V̇=−gV/2−mU. Thus

    Ṗ_m=−g r_m,     ṙ_m=ω_m s_m−g P_m,     ṡ_m=−ω_m r_m,
    H²=κP/(6B),     Ḣ=−κ(P+R)/(4B),       Ḃ=3HB.

The same linear moment identities hold for the operators on the given metric. In comparing states the two metrics evolve separately. The source and the normalized acceleration are

    F̂=Σ(P̂_m+3r̂_m)=Σ(4V_m²−2U_m²),     F=⟨F̂⟩=2B(ρ+3p),
    a''/(aH²)=−F/(2P).

The variance of F̂ is a quantum stress fluctuation at one proper time. A prediction for a fluctuating metric would also need its dynamical response. See [Hu and Verdaguer on the stress noise kernel](https://arxiv.org/abs/0802.0658) and [Weedbrook et al. on Gaussian states and squeezed vacua](https://arxiv.org/abs/1110.3234).

### A mode-count obstruction

The uncertainty relation, applied to the uncentred second-moment matrix as well as the centred one, implies

    P_m² − r_m² − s_m² ≥ ν_m².

The left side is conserved by the moment equations. Summing the two-vectors (r_m,ν_m) and using the triangle inequality gives

    R² + (Σν_m)² ≤ P².

In particular KℏM≤2E. At fixed initial volume, H₀ and positive mass floor there are only finitely many such oscillators in this model. Acceleration requires R<−P/3 and hence E > 3 E_vac/(2√2), where E_vac=Σℏm/2. Aligned pure squeezed states give the limiting equality at zero acceleration. With a finite tower the moment equations are analytic for B>0. Equality of geometry throughout an initial interval of positive length extends through the common regular future. The [exact classical delay](CLOCK_LAG.md#3-a-fixed-spectrum-with-an-arbitrarily-late-alignment) relied on an infinite spectrum.

This obstruction counts the energy of every included oscillator. Subtracting the ground term changes the gravitational equations. No physical limit on the number of quantum fields follows without resolving that issue.

## 2. Same occupation statistics, different future

Choose units ℏ=H₀=1 and κ=6, so P(0)=1. Use the same 65 masses m_j=(240+j)/2, −32≤j≤32, as in the finite classical check, with M=104. Set

    z=Σν_j=7800/V₀,       b_j=binomial(64,32+j)/2⁶⁴,
    r_j(0)=σ(−1)^j A b_j,     s_j(0)=0,     P_j(0)=√(ν_j²+A² b_j²).

Here σ=+1 or −1. Choose A≥0 by ΣP_j(0)=1. The solution is unique for 0<z≤1. Each row in the table uses a different initial torus volume. The two signs in one row always use the same volume and Hamiltonian.

Take a product of centred pure Gaussian states with variances (P_j−r_j)/2 in U_j and (P_j+r_j)/2 in V_j, with no cross covariance. Their determinant is ν_j²/4. A quarter turn generated by each initial number operator exchanges the variances and changes σ. This operation commutes with all initial occupation projectors. It preserves the whole joint number law and every energy statistic. The signs correspond to physically different states. Even a mode-resolved quadrature measurement could distinguish their variances.

### The first volume difference

The lag transport equations in [Clock Lag §2](CLOCK_LAG.md#2-the-expansion-retains-exactly-a-segment-of-the-power-transform) still hold. The initial energy transform now agrees at every lag. The initial pressure contrast is

    D(t)=2A Σ_j (−1)^j b_j cos((240+j)t)
        =2A cos(240t) sin(t/2)^64.

In that proof replace the free term in ΔP by zero and the free term in ΔR by D(x+t). The same cone estimate applies since one of the integrals disappears. In particular

    −4ΔB''/(3κ) = D(t) + O(∫₀ᵗ |D(u)| du).

Hence for A>0 the first volume difference is at order 66 with Taylor coefficient −9A/(2⁶⁴·65·66). This is a finite-order delay in the Taylor expansion. The histories are mathematically different arbitrarily close to zero.

### Opposite acceleration signs with feedback included

At t=π, the freely rotating pressure sums would be σA. The proof of [the uniform feedback bounds](CLOCK_LAG.md#4-what-survives-gravitational-feedback) only needs |Z_m|≤P_m and s_m(0)=0, both true here. In the integration by parts use Z_m(0) in place of w_m in the freely rotating term, keeping the actual P_m(0) in the error. With e=3/208 this gives

    |P(π)−1|≤2e,     |R(π)−σA|≤9e.

For σ=−1, 3A>1+29e guarantees acceleration, while 3A<1−29e guarantees deceleration. The plus sign always decelerates here. Integer square-root enclosures at z=1/2 give 0.627<A<0.628, proving opposite signs. At z=19/20 they give 0.10<A<0.19, proving two decelerations. The free threshold A=1/3 corresponds to 0.81191<z<0.81192. It is not a certified threshold of the coupled system.

| Initial vacuum fraction z | H₊ at π | H₋ at π | a''/(aH²)₊ | a''/(aH²)₋ | sd(F̂₋)/abs(F₋) |
|---:|---:|---:|---:|---:|---:|
| 0.10 | 0.17506039 | 0.17505667 | −1.90323 | +0.90329 | 0.390 |
| 0.50 | 0.17505976 | 0.17505727 | −1.44037 | +0.44039 | 0.605 |
| 0.75 | 0.17505929 | 0.17505771 | −1.09699 | +0.09700 | 2.485 |
| 0.90 | 0.17505895 | 0.17505804 | −0.84343 | −0.15657 | 1.563 |
| 0.95 | 0.17505880 | 0.17505819 | −0.73304 | −0.26697 | 0.938 |

These are numerical values from second-moment evolution. At z=1/2 the maximum sampled early H difference through π/2 was 3.62×10⁻¹⁴. The step-doubling change in the endpoint quantities was 1.28×10⁻⁶. The sign proofs above are independent of those numerical values. Large relative noise in a weak mean is a reason to analyse the source correlations before using the mean as an individual record.

## 3. Sharp energy cost of a quiet accelerating source

Here allow **any centred Gaussian state** of the K modes at the instant in question, including mixed states and entanglement. The Hamiltonian is still the sum in §1. Set ν=ℏM/V₀, so ν_m≥ν. Write Σ for the real symmetrized covariance matrix in the ordering U₁,V₁,… and Ω for the real commutator matrix with blocks ν_m times the standard antisymmetric matrix. Put D=diag(−2,4,…,−2,4). Then P=tr Σ and F=tr(DΣ).

### Lower bound on the variance

Wick contraction with ordered two-point function Σ+iΩ/2 gives

    Var(F̂) = 2 tr[(ΣD)²] + tr[(ΩD)²]/2
            = 2 tr[(ΣD)²] + 8 Σ_m ν_m².

For example, the two cross pairings in Cov(X_i²,X_j²) contribute 2(Σ_ij+iΩ_ij/2)². Summing against the diagonal entries of D cancels the imaginary part. For the pure product example the result reduces to 2Σ_m[(P_m+3r_m)²+8ν_m²]. The positive commutator contribution would be absent for a classical Gaussian with the same Σ.

The symmetric matrix Σ^(1/2) D Σ^(1/2) has K positive and K negative eigenvalues. Denote the sums of positive and absolute negative eigenvalues by a and b, so F=a−b. Uncertainty gives det Σ≥∏_m(ν_m/2)² by rescaling to canonical pairs and applying the symplectic eigenvalue bound. The absolute determinant of the symmetric matrix is at least (2ν²)^K. Applying the arithmetic–geometric mean inequality to each sign separately and then Cauchy–Schwarz,

    ab ≥ 2K²ν²,     K tr[(ΣD)²] ≥ a²+b² = F²+2ab.

Consequently

    Var(F̂) ≥ 2 F²/K + 16 K ν².                                        (1)

The number of fields can reduce one term while raising the other. This calculation does not assume that the individual fields fluctuate independently.

### Optimization

Let x=−R/P>1/3 at an accelerating instant and y=Kν/P>0. By §1, x²+y²≤1. Since E/(ℏM)=P/(2ν), inequality (1) gives

    E/(ℏM) · Var(F̂)/F² ≥ 1/y + 8y/(3x−1)².

At fixed y the right side decreases as x increases. Set z*=√(1−y²) for the largest allowed x. The resulting function is

    q(z*) = (3−z*)² / [(3z*−1)² √(1−z*²)],        1/3 < z* < 1.

Its derivative has the sign of −3z*³+26z*²−3z*−16. This cubic is strictly increasing across the interval. Its unique zero lies between 0.89525050384 and 0.89525050386. The minimum c*=3.498681682… follows. The notation z* here denotes a pressure fraction, distinct from the vacuum fraction z of §2.

For equality take all m=M, independent pure squeezed states with identical variances in each mode, zero U,V cross covariance and P_m=ν/√(1−z*²). Use ⟨U_m²⟩=P_m(1+z*)/2 and ⟨V_m²⟩=P_m(1−z*)/2. The covariance determinant, both eigenvalue inequalities and the pressure bound then all saturate. A prescribed energy or a specified set of different masses can prevent equality. This sharpness statement is about the class of instantaneous sources. It does not assert that the delayed pair in §2 is optimal.

Independent repetition gives a direct control. Take L copies of a product preparation and multiply the initial torus volume by L. Each copy has the original second moments divided by L in the rescaled variables. The total means and coupled geometry are unchanged at every time, the relative standard deviation falls as 1/√L and the total energy grows by L. For example, 37 copies of the z=1/2 calculation bring the minus source below 10% relative standard deviation at π, according to the numerical value. The construction changes the system size.

The bound is for centred Gaussians, the raw finite Hamiltonian and the instantaneous matter operator. It need not survive displacement, non-Gaussianity, time averaging or changing the source by a vacuum subtraction. It is not a universal bound on the precision of gravitational measurements.

## 4. A stress correlation that distinguishes the oscillator laws

The mean equations admit the classical Gaussian representation. Can the complete second moments of the gravitational source also agree? In a one-mode model there is an exact distinction. For classical real U,V,

    P²−r²−s²=0

in every microstate. For the operators of §1 the corresponding identity on the invariant oscillator domain is

    P̂²−r̂²−ŝ² = −3ν_m² I.

The central-commutator calculation in Lean yields 3c² when YX=XY+c. Taking c=iν_m I gives the displayed sign. This identity holds before taking a state average and needs no Gaussian assumption. It compares ordinary operator squares. Replacing each square by the Weyl quantization of its classical polynomial changes the comparison.

There is also a two-mode version **using only total energy and pressure source histories** on a common smooth metric. Suppose ω₁²≠ω₂² and g'=3H'≠0 on the interval. At the operator level on that prescribed metric,

    r̂_i''=(g²−ω_i²)r̂_i−g'P̂_i,
    r̂₁=[R̂''+g'P̂−(g²−ω₂²)R̂]/(ω₂²−ω₁²),      r̂₂=R̂−r̂₁,
    P̂_i=[(g²−ω_i²)r̂_i−r̂_i'']/g',             ŝ_i=(r̂_i'+gP̂_i)/ω_i.

Thus linear differentiation of the **two-time symmetrized source products** in each argument recovers the squares in the identity. Means and centred noise together give those products. Finite modes with finite fourth moments suffice. A classical random ensemble of the same two oscillators obeying the same source law cannot match all those products. First derivatives and values of the scale factor alone do not supply the two-time source products. Mean-field Einstein evolution does not turn them into geometry by itself. A metric-noise prediction needs a transfer law and a treatment of intrinsic gravitational fluctuations, contact terms and the measurement coupling. Near frequency degeneracy or g'=0 the displayed inversion can be ill conditioned.

[An exact two-mode check](clock_squeeze_jet.py) takes masses 1 and 3, ℏ/V₀=1, κ=6 and both modes initially in their instantaneous vacua. It evolves the common mean geometry and the six linear operators in rational Taylor coefficients. The six rows are total P̂ at the initial slice followed by the coefficients of R̂ from orders zero through four. The resulting matrix has determinant −24576 in the order (P̂₁,r̂₁,ŝ₁,P̂₂,r̂₂,ŝ₂). Inverting the two-time products recovers residuals (−3,−27) for the quantum state and (0,0) for the classical Gaussian with identical mean evolution. Other mass pairs and singular controls check the same algebra. The matched classical ensemble follows the same common mean-field geometry, with no per-realization metric feedback.

## 5. A separate limit on turning the difference into a record

Here count only **excitation energy above the initial vacuum**. The argument applies to a fixed linear quantum channel producing a record, with any input-independent auxiliary state in product. Suppose its effects are invariant under simultaneous sign reversal of all modes, as for a circuit coupling only to the quadratic stress. Exclude input-dependent geometry or an auxiliary label which already distinguishes the preparations.

If each input has mean excitation energy ≤εℏM for 0≤ε≤1, write v,x,o for its probabilities of vacuum, excited even parity and odd parity. Then 2x+o≤ε, hence v≥1−ε+x. All such records are unchanged by removing the coherences between the two parity blocks. Purify the resulting states with their vacuum components aligned in the environment and their odd components flagged by mutually orthogonal labels. The even and odd flags are also orthogonal. The overlap magnitude is at least

    √(v₁v₂) − √(x₁x₂) ≥ 1−ε.

The last step follows by squaring, with remainder (1−ε)(√x₁−√x₂)². By trace-distance contraction the record distributions have total variation at most √(2ε−ε²). For equal priors, the best always-answering guess succeeds with probability at most (1+√(2ε−ε²))/2. The bound is tight over parity-invariant measurements by using the pair √(1−ε/2)|0⟩ ± √(ε/2)|2_M⟩ and the optimal binary measurement on that even subspace.

A record that can say “no result” but is never wrong succeeds with average probability at most ε. Indeed only the inconclusive outcome can carry the purification overlap, so the geometric mean of the two failure probabilities is at least 1−ε. Equal-prior average failure is at least as large. At the same two-state example one can attain the bound by filtering the vacuum amplitude down to √(ε/2) on success, making the two success states orthogonal. These are bounds on the parity-invariant class. There is no demonstration that gravity implements the optimal measurement. Compare [energy-constrained correlations](https://arxiv.org/abs/1905.09117) and [optimal discrimination with inconclusive outcomes](https://arxiv.org/abs/1206.4145).

This last argument is independent of whether the ground term sources the metric. It is not an assertion that nonlinear state-dependent semiclassical evolution itself is a quantum channel. It states a consistency condition on any proposed linear quantum realization with a common initial environment.

## 6. Verification boundary

[ClockSqueeze.lean](ClockSqueeze.lean) checks 32 results, including the energy–precision inequality conditional on the spectral and uncertainty bounds, a certified minimum bracket, the algebraic commutator identity, two-mode elimination, sign margins and the scalar overlap estimates. It does not construct a quantum field, prove Wick's rule, derive the gravitational equations or verify the full operator-to-record channel.

[The independent script](clock_squeeze.py) checks the 32 matching signed moments and their first failure, exact normalization brackets, 540 rational covariance examples including correlated states, the operator identity on 101 number states without an artificial upper boundary, and the coupled numerical evolution. The reported derivative order uses the analytic lag comparison. No experimental observation or priority claim is made.
