# What a small gravitational loop remembers about two waves

A single-geometry inverse recovers the angle for
equal masses. At a marginal sphere, four matching spherical masses
can conceal the difference between one and two active field directions.

[Lean checks](ClockContact.lean) · [Numerical evolution](clock_contact.py) · Output · Earlier inverse problem · [Passive memory on a fixed background](CLOCK_MASS_TRACE.md)

Two scalar pulses can carry identical incoming energy profiles and give identical incoming geometry in two experiments. Turning one pulse in the internal space of fields changes the geometry where they meet. In a comparison of regular solutions of the spherical Einstein equations, a small loop has **two distinct responses**.

* The leading difference in the boost of a transported frame gives the difference in the cosines of the incoming angles.
* With perpendicular inputs this term vanishes. Reversing one input can still change the boost, by an amount that measures a mixed entry of the mass-squared matrix. Angular curvature gives a second way to measure that entry.

For a single scalar the same calculation has a clock interpretation. Equal signs give an open region where the scalar can serve as a local time coordinate. Opposing signs give an open region where its gradient is spatial. The proof allows the geometry to evolve differently in each case.

These are local classical results conditional on smooth solutions, specified data and a calibrated comparison. A spacetime with causal directions is an input. Neither the origin of time nor a quantum theory of gravity follows. The higher-order expansion below is a proposed analytic result with numerical controls. Its full derivation has not been checked in Lean or independently certified.

## 1. Two incoming edges

Use signature −+++, κ=8πG>0, and the canonical real scalar multiplet Φ with potential V(Φ)=ΦᵀMΦ/2 for a fixed symmetric mass-squared matrix M. Set W=Λ+κV. Write

    ds² = −Ω² du dv + r² dω²,      g_uv = −Ω²/2,
    Ric_ab = κ ∂ₐΦ·∂ᵦΦ + W g_ab,       □Φ=MΦ.

Both radial null coordinates increase to the future. The two-sphere has unit metric dω² before multiplication by r². Use a compact rectangle from (0,0) to (U,V₁), with r,Ω strictly positive. Below, V₁ is the second width and V is the potential. Set L=log Ω. The angular, mixed and wave equations reduce to

    r r_uv = −r_u r_v − Ω²/4 + W Ω² r²/4,
    L_uv = r_u r_v/r² + Ω²/(4r²) − κ Φ_u·Φ_v/2,
    Φ_uv = −(r_u/r)Φ_v − (r_v/r)Φ_u − Ω² MΦ/4.

For example Ric_uv=−2 L_uv−2r_uv/r. The W terms in this component cancel on substituting the angular equation. See [Kilgore, §2, for the massless equations with κ=2](https://arxiv.org/pdf/2108.13377#page=4) and [characteristic data in spherical symmetry](https://arxiv.org/abs/2503.24162) for background. All calculations here are local to a regular diamond.

Choose affine parameters on the two initial rays with common corner normalization. Prescribe

    Φ(u,0)=F(u)e,        Φ(0,v)=G(v)f,
    ‖e‖=‖f‖=1,           ρ=e·f,
    F(0)=G(0)=0,         F(U)=G(V₁)=h>0,       F′,G′≥0.

The directions e,f belong to the internal field space. In the affine gauge the two null constraints on the incoming rays read r_uu=−κr(F′)²/2 and r_vv=−κr(G′)²/2. Thus common corner radius, null slopes and lapse give the same incoming r,Ω for every angle. The choices of ray length can themselves use geometry. The integrals of √(Ric_uu/κ) and √(Ric_vv/κ) on the respective rays both equal h. This uses monotone profiles of fixed direction, and does not reveal either sign. In general these integrals measure total variation.

Assume each preparation has a smooth development on a common regular rectangle. Take smaller matched cuts with U,V₁→0 and h→0. The profiles can have different shapes and need not have nonzero derivatives at the corner. The comparison uses fixed smooth solutions or bounds and continuity moduli uniform over the family. High peaks with no uniform geometric control require a separate analysis. The two-dimensional null initial data specify an experiment. No construction of the data from a universal state is assumed.

## 2. A clock comparison around the loop

Start at the corner. Transport the outgoing basis vector ∂u along the bottom, right, top and left sides in that order. Since Γᵘ_uu=2L_u and Γᵘ_uv=Γᵛ_uv=0, the log of the resulting multiplier is the signed rapidity

    η = 2[L(U,V₁)−L(U,0)−L(0,V₁)+L(0,0)].

The other null vector gets the reciprocal multiplier. The sign here fixes the orientation and choice of vector. Reparametrizing u and v separately adds a function of u and a function of v to L. Both cancel. Equivalently compare parallel transport from the lower to the upper corner along the two future-directed paths. No signal has to travel to the past.

In two solutions with the same incident profiles and internal cosines ρ and σ,

    −(ηρ−ησ)/(κ h²) → ρ−σ.                                             (1)

This is a comparison between solutions. A single boost can also contain a background term. The result makes no claim that an arbitrarily small boost is experimentally resolvable.

### Integrated transport

Write X=Φ_u, Y=Φ_v and E=∫∫‖Φ_uv‖ over the rectangle. Define

    a(u)=∫‖Φ_uv(u,v)‖ dv,     b(v)=∫‖Φ_uv(u,v)‖ du.

Then ‖X−F′e‖≤a(u), ‖Y−G′f‖≤b(v), and both envelope integrals equal E. In particular ‖Φ‖≤2h+E by integration from the corner. A useful bound is

    l = ∫ sup_v |r_u/r| du + ∫ sup_u |r_v/r| dv + ‖M‖ ∫∫ Ω²/4,
    E ≤ l(2h+E).

Indeed Y is bounded by G′+b(v) in the first integral term of the wave equation, and X by F′+a(u) in the second. Take a common upper bound l for both experiments. It tends to zero with the widths. For l<1, E≤2lh/(1−l). Pointwise,

    |X·Y−ρ F′G′| ≤ (F′+a(u))(G′+b(v)) − F′G′.

The separation of the envelopes is important. It permits the product integral to be bounded using their L¹ norms alone. For Sρ=∫∫X·Y,

    |Sρ−ρ h²| ≤ E(2h+E) ≤ δ h²,        δ=4l/(1−l)².                    (2)

The first error bound E(2h+E) also holds on all subrectangles starting at the corner with ρF(u)G(v) as leading term. For l≤1/4 the integral of |X·Y| is at most 4h². These estimates require no bound on F′/G′.

### Metric feedback

Use R=r² and B=2L+log r. The field equations give

    R_uv = Ω²(WR−1)/2,            B_uv = Ω²/(4R) + WΩ²/4 − κ X·Y.        (3)

The first two geometric source functions, the entire R source and the part of the B source before −κ X·Y, are smooth in R,B,W because Ω²=exp(B)/√R. Let D be the sum of the two sup differences of R,B between solutions. Put K=κh². The amplitude bound gives |ΔW|=O(K). Choose a constant C so that the sum of absolute geometric source differences is at most C(D+K), and set t=C U V₁. Here Δ denotes a difference of solutions. Integrating from identical initial sides gives

    D ≤ t(D+K)+8K.

For t≤1/2 this implies D≤17K and t(D+K)≤18tK. In particular |ΔR|≤18tK, since its equation has no derivative product. Set c₀=1/(2 inf R) over both rectangles. Then |Δ log r|≤c₀|ΔR|. Subtract the radius term from the B equation at the far corner and use (2) twice. The result is the finite bound

    |ηρ−ησ + K(ρ−σ)| ≤ [2δ + 18(1+c₀)t] K.                             (4)

The right side divided by K tends to zero. This proves (1) and gives a sufficient condition for a strict sign at finite size. The previous common-metric reconstruction used identical transport coefficients. The estimate here bounds their geometric feedback in the comparison.

### When can a scalar be a clock?

With one real scalar, g⁻¹(dΦ,dΦ)=−4Φ_u Φ_v/Ω². When δ<1 equation (2) forces a positive integral of Φ_u Φ_v for equal signs and a negative one for opposite signs. By continuity each sign occurs on a nonempty open subset of its respective diamond. The first admits Φ as a local time coordinate, the second as a spatial coordinate. This neither classifies every point nor fixes a preferred arrow. A timelike gradient can be reversed. See [Nakonieczna and Lewandowski on scalar time in gravitational evolution](https://arxiv.org/abs/1508.05578).

## 3. Two ways to see a hidden interaction

Let e and f be perpendicular. Compare f with −f, leaving the same symmetric M in place, and write m=eᵀMf. Both incident energy profiles and both leading cosines agree. There is a simple local readout. For the angular Ricci eigenvalue J=Ric_θθ/r² the Einstein equation gives J=W. At the far corner Φ±=h(e±f)+O(E), so polarization gives

    [J₊−J₋]/(2κh²) → m.                                                (5)

The second readout uses just the two path comparisons and the incident profiles. Set

    α = [∫ F(u) du]/(Uh),       β = [∫ G(v) dv]/(V₁h),
    s = α(1−β)+β(1−α),           ω = Ω(0,0)².

With the indicated affine parameters, the prediction is

    (η₊−η₋)/(2κ h² ω U V₁) = m s/4 + o(1).                             (6)

For F proportional to u² and G proportional to v³, s/4=5/48. One can divide by this profile factor if it stays away from zero. A single mode-independent mass matrix proportional to the identity has m=0. In two fields with a diagonal matrix in the e,f basis the two metrics are identical by reflection symmetry. In larger spaces m=0 alone only removes this coefficient.

Equations (5) and (6) refer to the matrix in the basis selected by the preparations. An orthogonal change of all field labels including M has no effect. The two measurements are physically different. Equation (5) requires a local curvature derivative. Equation (6) requires a smaller signal of order h² U V₁. Neither is a direct measurement of the scalar components inside the diamond.

## 4. Derivation of the smaller loop term

Here Δ compares the two solutions. Allow either (i) a common scalar mass M=μ I and arbitrary incident cosines ρ, σ, or (ii) a fixed symmetric M with f reversed. The two comparisons preserve the diagonal quadratic terms eᵀMe and fᵀMf. Use Δρ=ρ−σ and Δm for the difference of eᵀMf. Define

    r₀ = r(0,0),      a=(log r)_u(0,0),     b=(log r)_v(0,0),
    c = (log r)_uv(0,0) = −2ab − ω/(4r₀²) + Λω/4,
    A(u)=r(u,0),     Dₑ(v)=r(0,v),
    J_F = ∫ (r₀/A) F′ du,       J_G = ∫ (r₀/Dₑ) G′ dv.

Dₑ labels the edge radius, with no dependence on internal direction. The small-rectangle expansion is

    −Δη/κ = Δρ J_F J_G + h² U V₁ C + o(h² U V₁),                       (7)

    C = Δρ [−2c(1−α)(1−β) + ab s + (ab+ω/(2r₀²)) αβ] − ω Δm s/4.

The two weights J_F,J_G use the common incoming geometry. They absorb corrections that can be larger than the area term. For perpendicular directions and a sign flip, Δρ=0 and Δm=2m. Equation (7) gives (6).

### Field contribution

For the estimates below, all little-o terms are uniform on the shrinking rectangle of each solution. Write z=log r and ψ=rΦ. In each actual geometry

    ψ_uv = Qψ,      Q = (r_uv/r) I − Ω² M/4.

Split ψ into ψ₁ and ψ₂ with the two individual incident data, keeping this solution's coefficients for both. This is an identity for the wave equation after the metric is fixed. No linearity of gravitational evolution is assumed. Integrating on the characteristic rectangle shows

    ψ₁=A F e + O(U V₁ h),      ψ₂=Dₑ G f + O(U V₁ h).

Indeed Q is bounded and the sup of the integral term is bounded by U V₁ sup‖Q‖ times the sup of the field. Put Xᵢ=∂u(ψᵢ/r), Yᵢ=∂v(ψᵢ/r), and T=ab I−ωM/4. Then

    X₁ = (r₀/Dₑ)(1−cuv) F′ e + v F T e + o(U V₁) F′ + o(V₁ h),
    Y₂ = (r₀/A) (1−cuv) G′ f + u G T f + o(U V₁) G′ + o(U h),
    Y₁ = −b F e + o(h),             X₂ = −a G f + o(h).

For example A/r=(r₀/Dₑ) exp(−∫₀ᵘ∫₀ᵛ z_uv) and z_u(u,0)−z_u(u,v)=−cv+o(V₁). Differentiating the ψ₁ integral in u adds v F Q(0,0)e+o(V₁h) after division by r. Since Q(0,0)−cI=T, these yield X₁. Multiplying only the cross terms and integrating gives

    ∫∫(X₁·Y₂+X₂·Y₁) =
        ρ J_F J_G + h² U V₁ [
          −2cρ(1−α)(1−β) + (abρ−ωm/4)s + abρ αβ ] + o(h² U V₁).

Use ∫u F′=Uh(1−α) and ∫v G′=V₁h(1−β). The terms carrying F′ or G′ are integrated with ∫F′=∫G′=h, so no comparison of peak derivatives is needed.

The self terms need more care, since they can be larger than the desired accuracy. Match the first direction across solutions and undo the sign flip for the second, or rotate the second in the equal-mass case. The matrix Q at the corner is then common for each comparison. Thus ΔX₁=o(U V₁) F′+o(V₁ h). In the formula

    Y₁ = −z_v ψ₁/r + (1/r)∫₀ᵘ Q(s,v)ψ₁(s,v) ds

the difference of z_v is o(U), because its edge data agree and both z_uv tend to c. The difference of ψ₁/r is O(U V₁ h) and the difference of the final integral is o(Uh). Hence ΔY₁=o(Uh). Together these give Δ∫∫X₁·Y₁=o(U V₁ h²). The other self term follows by exchanging the two directions.

### Geometric contribution

The subrectangle version of (2) and the metric bound give, uniformly,

    ΔB = −κ Δρ F G + o(h²),      ΔR=O(κ U V₁ h²),
    ΔΩ² = −κ ω Δρ F G + o(h²),   ΔW=κ Δm F G + o(h²).

The last equality uses Φ=F e+G f+o(h) and equality of the two diagonal mass terms. By (3), the coefficients multiplying κ F G in ΔR_uv and in the difference of the purely geometric B sources are respectively

    (ω/2)[Δρ(1−Λr₀²) + Δm r₀²],
    (ω/4)[Δm − Δρ(1/r₀²+Λ)].

Subtract the first divided by 2r₀² from the second, since the observable is the corner difference of B−log r. The direct potential and Λ terms cancel. The remaining coefficient is −ω Δρ/(2r₀²). Combining with the field contribution gives (7). In particular, simply integrating the mixed potential would predict the wrong shape dependence. The mass sensitivity of the boost comes from the wave equation.

For r₀=2, r_u=−1/2, r_v=1/2, Ω₀=1, Λ=0, F=u² and G=v³, the coefficient C/Δρ for a common squared mass μ is

    −1/12 − 5μ/48.

An equivalent estimator for Δρ≠0 is [−Δη/(κ Δρ J_F J_G)−1]/(U V₁). Since J_F J_G/h²→1, it tends to C/Δρ.

## 5. Numerical checks and remaining uncertainty

[The NumPy calculation](clock_contact.py) evolves r,L and the two field components by implicit midpoint differences on characteristic cells. It integrates the initial affine constraints using fourth-order Runge–Kutta. The evolution uses the direct equations in §1, independently of the variable change in (3). It also checks both propagated null constraints, compares the corner boost with a numerical connection integral, rotates both input vectors, and varies the gravitational coupling down to zero.

For F=u² and G=v³ with h=0.000625, two orthogonal inputs gave the following reconstructions. Only the sign of the second input changes within each comparison. The diagonal entries of M are 1 and 2. The angular result uses derivatives of the computed metric via J=(1+2R_uv/Ω²)/R. It does not read the input mass matrix in place of the curvature.

| M₁₂ supplied | Loop estimate from (6) | Angular estimate from (5) |
|---:|---:|---:|
| 0 | 0 | 0 |
| +0.60 | +0.59231 | +0.59053 |
| −0.35 | −0.34551 | −0.34447 |

The two readouts use the same numerical spacetime. They share any systematic error in that evolution. At this h the largest shift from 64 to 128 cells per direction was below 0.00008 while keeping the angular stencil span fixed. This tests evolution error and does not measure the bias from a finite stencil. A narrow double-precision stencil was inaccurate for the second derivative of the metric. The saved run used extended precision and a wider fourth-order backward stencil. The differences from the input include finite rectangle size. The smaller signal is particularly sensitive to roundoff.

The full run also checks the subleading coefficient in six cases with different shapes, null slopes, Λ and common mass. For the reference corner, at h=0.00001, it gave −0.082994 versus −0.083333 predicted at zero mass and −0.213161 versus −0.213542 at μ=1.25. In the massless test at h=0.16 the maximum integrated null constraint defect fell from 9.35×10⁻⁴ to 6.16×10⁻⁵ when going from 32 to 128 cells. These comparisons are numerical evidence, with no claim of validated error intervals.

[Lean](ClockContact.lean) checks 22 statements. They include the algebra in (3), the gauge cancellation, a vector inner-product error, its product-measure bound, the small-coefficient estimates leading to (4), convergence conditional on the bounds, a sign-existence lemma, polarization, and the coefficient cancellations and example in §4. The continuum Einstein reduction, characteristic evolution, small-rectangle remainders and numerical solver are outside those proofs. The programme still lacks a derivation of a preferred direction of time, irreversible registration or a persistent common clock from this collision.

For related questions see plane-wave alignment and the quantum source comparison. The model here has neither quantum superposition of geometries nor an entanglement test. No priority claim is made.

[The all-orders calculation](CLOCK_DEPTH.md) treats a zero direct entry when interactions through other fields are possible. It gives a dimension bound and a comparison for a calibrated quantum source.
