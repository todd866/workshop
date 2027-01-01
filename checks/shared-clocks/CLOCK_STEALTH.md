# Can a rotating clock have zero stress and still affect gravity?

[Lean](ClockStealth.lean) · [Independent checks](clock_stealth.py) · Output · [Echo reconstruction and carrier](CLOCK_TAIL_ECHO.md)

[A quantum direction record](CLOCK_TRANSFER.md) includes the receiver in the kinetic term. A tuned extension writes to any finite population with zero mean homogeneous stress and later reverses the write.

**Yes, for the free homogeneous clock on the dust and de Sitter backgrounds.** Its density and pressure cancel exactly when two scalar components trace a circle in rescaled coordinates. The background Einstein equations then admit the same solution with or without the clock. The clock changes the kinetic coefficient of gravitational waves. Their canonical wave response acquires a dependence on distance inside the light cone even though the minimally coupled signal retains its uniform tail.

There is a second limitation. In the quantized homogeneous dust model both stresses can vanish in expectation, but they cannot both have sharp values. The covariance bound below is attained by a rotating coherent state.

Fields with vanishing stress on a specified solution are known as *stealth fields*. We use the action and stress convention of [Ayón-Beato et al., equations 5–6](https://arxiv.org/pdf/1512.09375#page=3) with zero potential and two real components. The running tensor kinetic coefficient is also established physics. See [Amendola et al., equations 1–5](https://arxiv.org/pdf/1712.08623#page=2). The question here is whether the same fields can supply the earlier clock and preserve its propagation assumptions. No priority claim is made.

## 1. Background and clock

Work inside the nonzero, distance-independent tail family from [Clock Tail Echo §1](CLOCK_TAIL_ECHO.md#1-which-geometries-let-all-timelike-receivers-share-the-same-response). For a spatially flat 3+1 metric with signature (−,+,+,+), let

    τ = η−η₀,     r = |τ|,     ε = sign τ,      y = log(r/r₀),
    a = Aτ² + B/τ > 0,        u = τa′/a,        g(u) = 2+u−u² = du/dy.

Primes denote conformal derivatives. Take the Lagrangian density divided by √(−det g) to be

    M² ℛ/2 − (∂φ)²/2 − ξ ℛ |φ|²/2 + ordinary matter,

with constant reduced Planck coefficient M², Ricci scalar ℛ and field-space Euclidean products. The background ordinary source is whatever solves the unmodified Einstein equation for the geometry in question. For example, on the pure branches take pressureless dust or a cosmological constant. We test adding the clock while keeping that source fixed. Assume ξ > 3/16 and work only where F = M² − ξ |φ|² > 0. At F = 0 the tensor kinetic term degenerates.

Use a finite comoving normalization volume 𝒱 and write

    φ = √r q /(a√𝒱),       q_yy = −ω² q,      ω² = 12ξ−9/4,
    c = 3ξ−1/2,      X = q·q,       D = q·q_y,       K = (q_y·q_y − ω² X)/2.

The normalization volume can be absorbed into the classical amplitude. In the quantum section it denotes a periodic box for the homogeneous mode. The causal calculation is local, before any return around an identification.

## 2. Exactly which motions cancel?

Put the full nonminimal contribution on the matter side of Einstein's equation. In addition to the usual gradient terms its stress is ξ [G_ab + g_ab □ − ∇_a ∇_b] |φ|², with the Einstein tensor multiplying the scalar. For homogeneous data the density is

    ρ = [|φ′|²/2 + 3ξ(a′/a)² |φ|² + 3ξ(a′/a)(|φ|²)′]/a².

The on-shell trace is (6ξ−1) □|φ|²/2. Define dimensionless stress variables E = 𝒱 a⁴ r ρ and P = 𝒱 a⁴ r p with natural units. Substitution, without division by the expansion rate, gives

    E = K + β D + c g(u) X,       β = 1/2+2cu,
    P = E − 4ξ(K+D/2).                                           (1)

Suppose E = P = 0 throughout an open interval. Then K+D/2 = 0. Since K_y = −2ω² D and D_y = 2K, differentiating gives K−2ω² D = 0. Hence D = K = 0. This requires equal lengths and orthogonality of the two coefficient vectors of cos ωy and sin ωy. A single real component would have to vanish. For a nonzero solution X is a positive constant and equation (1) forces g(u) = 0.

Conversely, take q = C(cos ωy, sin ωy). The homogeneous field equation is satisfied and

    ρ = p = 9 c ε A B C² /(𝒱 a⁶),

because g(u) a² = 9ABτ. Exact cancellation therefore holds precisely for A = 0 or B = 0 within this family. In the mixed case the residual scales like a stiff fluid and its sign depends on the branch. This does not assert that every mixed geometry has a physically acceptable supporting source.

This calculation covers the free carrier. Couplings that take a signal from it, prepare the receivers or replenish its amplitude have their own stress. A zero on-shell density gives no guarantee of a free readout.

## 3. The tensor response breaks the degeneracy

In the Jordan frame take a source-free tensor polarization with no ordinary anisotropic stress. The quadratic action has weight a²F on both its kinetic and spatial gradient terms. The canonical variable proportional to a√F times the strain has pump potential V_T = (a√F)″/(a√F). Write V = a″/a = 2/τ² for the minimally coupled signal and L = F′/F. On either cancelling branch the trace equation gives F″+2(a′/a)F′ = 0. Thus

    V_T = V + (a′/a)L + F″/(2F) − L²/4 = V − L²/4.               (2)

This is a potential difference. Both principal wave speeds remain one. Define the fractional Planck coefficient reduction f = ξ |φ|²/M² in (0,1), and z = τ L = (2u−1) f/(1−f). In dust u = 2 and z > 0. In de Sitter u = −1 and z < 0. In either case

    V_T/V = 1 − z²/8,      f = k/(3+k),      k = √[8(1−V_T/V)].

This inversion assumes known canonical potentials. It is not a procedure for extracting them directly from raw strain. The change in the potential starts at second order in f. In contrast the short-wavelength propagation envelope of the strain scales as 1/(a√F), with the usual geometric spreading stripped off. A source or detector in a different local gravitational environment would require its own model.

Could the tensor potential simply belong to a different distance-independent solution? For that to happen [the diagonal constraint](CLOCK_TAIL_ECHO.md) requires V_T″−3V_T² = 0. Differentiating (2) gives the following obstruction,

    J = τ⁴(V_T″−3V_T²) = 5(1−u²) z² − 5u z³ − 27z⁴/16.

For dust this is −15z²−10z³−27z⁴/16 < 0. For de Sitter it is 5z³−27z⁴/16 < 0. In particular a nonzero clock cannot have zero homogeneous stress on an interval and preserve both distance-independent responses there.

One can also determine the sign of the first radial correction. Let T be the smooth canonical interior tail after extracting 1/(4π), let h > 0 denote conformal lag, and use σ = (h²−d²)/2 for comoving separation d. Expand T = T₀ + σ T₁ + O(σ²) near coincidence. The cone transport value from [Chu, equations 21–23](https://arxiv.org/pdf/1504.06337#page=7) gives T₀ = V_T/2 and ∂₁²T₀ = V_T″/6 on the diagonal. In the interior wave equation the σ derivative contributes 4T₁ there, so T₁ = −(V_T″−3V_T²)/24. At fixed source time s and 0 < λ < 1 this yields

    lim as h↓0 of [T(s+h,s,λh) − T(s+h,s,0)] / h²
        = λ² J(s) / [48 τ(s)⁴] < 0.

The comparison is between signed coefficients inside the cone. It applies to the reduced tensor evolution operator. A full detector prediction also needs the tensor projection, source and detector couplings. The minimally coupled scalar has exactly zero difference. For example at f = 1/4 both branches have z² = 1 and V_T/V = 7/8, but J is −427/16 for dust and −107/16 for de Sitter.

In expanding dust with a = Aτ², τ > 0 and proper age t = Aτ³/3,

    f = t*/t,           t* = ξ C²/(3 A 𝒱 M²).

The healthy branch needs t > t*. Extrapolating this particular nonzero clock back to the dust singularity crosses a vanishing kinetic coefficient first. This is a limit of the model. It does not remove the cosmological singularity.

## 4. Quantizing the homogeneous mode

Keep the geometry fixed for this calculation. Use the finite homogeneous sector alone, with [qᵢ,πⱼ] = iℏ δᵢⱼ and π = ε q_y. This follows by rescaling the original field and removing a total derivative, or by preserving the equal-time symplectic form. Use symmetric ordering,

    H = (π² + ω² q²)/2,        K = (π² − ω² q²)/2,
    D = ε (q·π + π·q)/2.

H is the positive oscillator energy for the rescaled variables. E and P remain the two scaled physical stresses in (1). These are distinct operators. Use finite particle vectors as a common algebraic domain and states with the required finite moments for the inequalities.

On the dust branch g = 0. The canonical commutators give [K,D] = −2iεℏH. The two rows in (1) acting on (K,D) have determinant 16 ξ c. Hence

    [E,P] = −32i ε ℏ ξ c H,
    Var(E) Var(P) − Cov(E,P)² ≥ [16 ℏ ξ c ⟨H⟩]².                (3)

Cov denotes the real symmetrized covariance. Apply Cauchy–Schwarz to the centred state vectors, taking the imaginary part from the commutator. The same argument in a purification covers mixed states. The two-mode floor ⟨H⟩ ≥ ℏω is positive. Both means can vanish but neither operator can then be treated as simultaneously sharp with the other.

For an explicit equality family take circular annihilators a₊, a₋ from the two Cartesian annihilators by the usual unitary sum and difference with factors ±i. Set J₋ = a₊a₋, J₊ = J₋†. At a reference phase,

    K = −ℏω(J₊+J₋),       D = i ε ℏ(J₊−J₋),
    H = ℏω(N₊+N₋+1).

Put one circular mode in its vacuum and the other in any normalized pure state with the required moments. Then J₋ kills the state, so the means of K and D vanish at all phases. The two centred stress vectors are complex multiples of the same vector J₊|ψ⟩. This proves equality in (3). With a coherent state of nonzero amplitude in the occupied mode the mean field actually rotates. With a number state the mean field vanishes. A vanishing mean stress alone cannot diagnose a rotating clock.

In the full circular number basis |n,m⟩ the ratio of the left to right side of (3) is

    [(1+n+m+2nm)/(1+n+m)]².

Indeed J₋ and J₊ give orthogonal outputs with squared norms nm and (n+1)(m+1). The ratio is one exactly when a helicity is empty among those number states. This does not classify all saturating states.

For a state with zero mean stress on dust, (1) forces ⟨K⟩ = ⟨D⟩ = 0 and ⟨q²⟩ = ⟨H⟩/ω². Write δF = ξ⟨|φ|²⟩ for the homogeneous mode contribution with the stated ordering, 𝒱ₚ = 𝒱 a³ for physical volume and Z = ar. In physical variables (3) reads

    √[Var(ρ) Var(p) − Cov(ρ,p)²] ≥ 16 ℏ c ω² δF / (𝒱ₚ Z³).

This is a finite-mode identity. It depends on the volume, uses the unsubtracted oscillator ordering and is not a universal lower bound on stress fluctuations of a renormalized quantum field. No substitution of an operator-valued F in the classical tensor equation was made. A metric noise prediction would require additional dynamics for gravity and the other field modes.

## 5. Verification and scope

[Lean](ClockStealth.lean) verifies 25 statements including the density and trace reductions, a derivative argument on an open interval, the exclusion of a single real component, and the combined strict tensor defect under the stated jet identities. It also checks the stress commutator reduction in a general real algebra, a complex inner-product determinant bound, the saturation algebra and the inverse relation for f. The action variation, operator domains, canonical quantization, tensor wave equation and cone expansion are analytic inputs or arguments outside Lean.

[Independent checks](clock_stealth.py) differentiate the original fields in 72 configurations, including mixed backgrounds and a point with a′ = 0. They compute 200 exact Taylor expansions of a²F in rational arithmetic and check the covariance determinant on 140 number states using sparse Cartesian oscillator operators with no matrix cutoff. The output records the results. These are mathematical checks and are not measurements of gravitational waves or a bound on the parameters of our universe.

The free clock can coexist with an unmodified homogeneous source while changing gravitational response. The missing physical step is to include the energy and backaction of the actual phase-reading apparatus. [Clock Tail Echo §6](CLOCK_TAIL_ECHO.md#6-the-limitation-of-a-fading-oscillator) already rules out indefinite unit switching from the fading amplitude using a fixed continuous local response.
