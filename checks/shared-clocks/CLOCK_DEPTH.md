# How many internal field directions does a gravitational response require?

[Lean](ClockDepth.lean) · [Exact coefficient solver](clock_depth.py) · Results · [First coupling](CLOCK_CONTACT.md) · Two quantum modes

Consider two incoming spherical waves with known profiles. Reverse the second wave and compare the resulting spacetimes. Two measurements, the change of a frame around a small radial loop and the change of curvature at its far corner, give a **lower bound on the dimension of the internal field space**. The macroscopic geometry is four-dimensional throughout.

For profiles u² and v³ the limiting ratios are as follows.

| First surviving power d | Loop divided by area times corner curvature contrast | Minimum field directions |
|---:|---:|---:|
| 1 | 1/12 | 2 |
| 2 | 1/20 | 3 |
| 3 | 1/30 | 4 |
| 6 | 1/72 | 7 |

This is an inverse result within a specified family of field equations. It needs a pair of preparations, known pulse orders, a nonzero signal and a limiting measurement or a controlled error. It cannot infer the dimension of the universe from a single unexplained curvature feature.

For a different, homogeneous setting, [a countably infinite family of scalar fields](CLOCK_LAG.md) can hide its influence on the expansion for an entire interval before the two geometries diverge. Finite spectra in that setting cannot do this exactly.

## 1. Model and statement

Keep the regular characteristic setting of [Clock Contact](CLOCK_CONTACT.md#1-two-incoming-edges). The spherical metric is

    ds² = −Ω² du dv + r² dω²,     g_uv=−Ω²/2,     L=log Ω.

Both null coordinates increase to the future. Use the canonical real scalar multiplet Φ with symmetric positive semidefinite mass-squared matrix M, potential ΦᵀMΦ/2 and gravitational coupling κ>0. Set W=Λ+κΦᵀMΦ/2. We use

    r_uv = −r_u r_v/r + Ω²(W r²−1)/(4r),
    L_uv = (r_u r_v+Ω²/4)/r² − κ Φ_u·Φ_v/2,
    Φ_uv = −(r_u/r) Φ_v − (r_v/r) Φ_u − Ω² MΦ/4.

The angular Ricci eigenvalue J=Ric_θθ/r² equals W. The Gaussian curvature of the radial two-metric is K=4 L_uv/Ω². Its area element is Ω² du dv/2. See [Kilgore, §2](https://arxiv.org/pdf/2108.13377#page=4) for the massless reduction and the [earlier derivation](CLOCK_CONTACT.md) for the conventions and transport sign.

Choose fixed affine null parameters on the initial sides and data

    Φ(u,0)=u^p e,      Φ(0,v)=±v^q f,       p,q positive integers,

with unit internal vectors e,f. The two preparations have identical corner geometry, null slopes and edge metric. The null constraints only see squared tangential derivatives there. Assume both solutions are smooth on a common small closed rectangle with r and Ω bounded below by positive constants. We use one-sided characteristic data. A finite power at an edge is different from a smooth compact pulse flat to all orders at the edge. No analyticity of the solutions is required.

Write Δ for the difference of solutions in the order (+) − (−). Set m_j=⟨e,M^j f⟩ and a=Ω(0,0)²/4. Take the **first nonzero moment including j=0** to have index d≥1. In particular e·f=0 and m₁ through m_{d−1} vanish. If m₀ is nonzero, the earlier direct angle signal takes precedence. The first surviving power can exceed the shortest network distance because the terms in a matrix product have signs.

Let η be the signed radial boost from parallel transport around the rectangle [0,U]×[0,V], with the orientation of [Clock Contact §2](CLOCK_CONTACT.md#2-a-clock-comparison-around-the-loop). It equals the integral of K against radial area in each geometry. Let A be the radial area of the plus rectangle. Either area gives the same leading coefficient, A∼2aUV. This is a spacetime area in the radial quotient, distinct from the area of a symmetry sphere.

**Claim.** As U,V decrease to zero at arbitrary relative speeds,

    Δη / (A ΔK(U,V))  →  1/[(p+d)(q+d)].                                (1)

The ratio on the left cancels the unknown m_d, the gravitational coupling, lapse normalization and scalar amplitudes. Constant nonzero amplitude factors in the initial profiles multiply both leading terms by the same product. The closed-loop measurement compares parallel transport along two future-directed paths. Each ratio uses a difference between two solutions. Dividing each boost by its own area before subtracting would require a separate check.

A second measurement uses J. Define

    c_i(p) = p!/[i!(p+i)!],
    C_n = Σ_{i+j=n} c_i(p)c_j(q),
    D_n = Σ_{i+j=n} [(p+i)(q+j)+ij] c_i(p)c_j(q),
    B_n = D_n/[(p+n)(q+n)].

The two leading coefficients are

    ΔJ(U,V) ∼  2κ m_d (−a)^(d−1) C_{d−1} U^(p+d−1) V^(q+d−1),
    Δη      ∼ −2κ m_d (−a)^d     B_d     U^(p+d)   V^(q+d).              (2)

Thus 2Δη/(A ΔJ) → B_d/C_{d−1}, a second strictly decreasing function of d. All C_n,D_n,B_n are positive. The d=1 formula agrees with the 5/48 coefficient in the earlier orthogonal experiment for p=2, q=3 and Ω(0,0)=1.

## 2. Why the two metrics can differ

A subtlety is that the two waves gravitate. Linear superposition of solutions of the coupled equations would give an unjustified coefficient. The following argument uses one auxiliary transport problem and then bounds its error in the actual geometry.

### Transport on the plus geometry

Solve the two linear wave problems there with one incident edge each, obtaining P and Q with Φ₊=P+Q. For ψ=rP,

    ψ(u,v)=r(u,0)u^p e + ∫₀ᵘ∫₀ᵛ [(r_uv/r) I − (Ω²/4)M] ψ.

Q has the analogous formula from the other side. After i substitutions, each term has a factor u^(p+i)v^i times a smooth function with values in the span of e through M^i e. The term with exactly i matrix factors has leading coefficient (−a)^i c_i(p) M^i e after division by r. This follows by scaling each integration to the unit square. At the corner a pair of integrations divides its coefficient by i(p+i). The corner factors r(0,0) cancel. Q has factors u^j v^(q+j) and coefficients (−a)^j c_j(q) M^j f.

Here the expansion can stop after d substitutions plus a remainder. To justify the remainder, rP is divisible by u^p with smooth quotient. Differentiate the integral equation on u=0 up to order p−1. Each term involves only lower derivatives of rP, which vanish by induction. Taylor's integral remainder gives the smooth quotient. The analogous statement holds for Q at v=0. The next integral iterate therefore has factors u^(p+d+1)v^(d+1) for P, and u^(d+1)v^(q+d+1) for Q. First derivatives reduce the corresponding powers by at most one. For a zero exponent the derivative on that power is zero. These bounds hold on thin rectangles as well as squares.

By symmetry ⟨M^i e,M^j f⟩=m_{i+j}. Consequently terms with fewer than d total substitutions drop out of mixed derivative products. At total d only the highest power of M on each leg survives. A potential term already supplies one M, so its threshold is d−1. This gives the stated angular coefficient on the plus metric, since the difference in W between P+Q and P−Q is 2κ PᵀMQ. For the mixed derivatives the difference is

    2(P_u·Q_v + Q_u·P_v)
      = 2m_d (−a)^d D_d u^(p+d−1) v^(q+d−1) + lower-amplitude terms.

The two products contribute (p+i)(q+j) and ij. Dropping the second changes the prediction for d≥2. Both leading expansions have errors bounded on the rectangle by a constant times (U+V)T, where T=U^(p+d−1)V^(q+d−1). This follows from smoothness of the finite coefficient functions and the extra powers in the remainder. In particular, the much larger direct derivative product proportional to e·f vanishes exactly under the stated hypothesis.

### Passing to the actual minus geometry

Write the equations as Y_uv=N(Y,Y_u,Y_v) for Y=(r,L,Φ). The auxiliary state Yᵍ=(r₊,L₊,P−Q) has exactly the minus boundary values. Its scalar equation holds. Its residual Rᵍ=Yᵍ_uv−N(Yᵍ,Yᵍ_u,Yᵍ_v) in the other two equations is O(T) by the preceding calculation. In particular the L residual equals −κ(P_u·Q_v+Q_u·P_v).

Let Z=Yᵍ−Y₋ and H=sup ‖Z_uv‖. Both incident traces of Z vanish. Integrating gives sup bounds UVH, VH and UH for Z,Z_u,Z_v respectively. The nonlinearity N is Lipschitz on the bounded comparison range with r away from zero. Hence

    H ≤ C T + C′(U+V+UV)H.

For sufficiently small widths H≤2CT. The difference between Z_uv and the residual is O((U+V)T). This is the extra order needed to justify the calculation. ΔW differs from the auxiliary contrast by O(UVT) because W only uses field values. The L components of Z and ΔY coincide. Integrating their mixed derivative and taking twice the result gives (2). Multiplication by 4/Ω² gives the leading ΔK at the corner, since ΔΩ²=O(UVT) and L_uv stays bounded. The integral of the leading monomial divided by UV times its corner value gives (1).

## 3. How much internal structure follows?

Put s=p+q. The convolution has an elementary closed form

    C_n = p!q! (s+2n)! / [n! (s+n)! (p+n)! (q+n)!].

Multiply the sum by (p+n)!(q+n)!/(p!q!) and use the [Vandermonde identity](https://dlmf.nist.gov/15.4.E24). The shift i(p+i)c_i(p)=c_{i−1}(p) gives D_d=(p+d)(q+d)C_d−2C_{d−1}. Hence

    B_d/C_{d−1} = [2d(s+d−1)+s(s−1)]/[d(s+d)(p+d)(q+d)].

For p,q≥1 the first part is 2[1+(q−1)/(p+d)]/[(s+d)(q+d)] and the second is a positive constant divided by four increasing positive factors. This proves strict decrease. For the simpler ratio (1), the gap from d to d+1 is

    (p+q+2d+1)/[(p+d)(q+d)(p+d+1)(q+d+1)].

A total error strictly below half the gap separates those adjacent candidates. The total includes finite-size bias and all measurement errors. No universal noise tolerance follows. The gap shrinks like 2/d³. In addition C_n≤4^n/(n!)² by c_i(p)≤1/(i!)² and the central binomial bound, and B_d≤C_d. The leading coefficients can be extremely small. These estimates concern coefficients at each fixed order, without a uniform remainder claim as d increases.

### Minimum dimension and complete invisibility

If m_d is the first nonzero moment then f,Mf,…,M^d f are linearly independent. In a nontrivial dependence take the largest occupied index k. Apply the linear functional x↦⟨e,M^(d−k)x⟩. All smaller indices vanish and the largest gives a nonzero value. Thus a measured order d requires **at least d+1 internal directions** in this family. This concerns scalar fields sharing the same spacetime. It gives no lower bound on spatial dimension.

If there are N directions and the first N moments starting at zero all vanish, every moment vanishes by the same argument. The spans of the two orbits are then orthogonal invariant subspaces. Reflecting the entire f subspace preserves the action and stress and changes one incident sign. With uniqueness it preserves the full metric, beyond every order of the expansion. This is a stronger conclusion than a series with zero coefficients. It requires the internal symmetry of the specified model.

A single bounded operator illustrates why the dimension lower bounds can grow. On a half-infinite chain take M=3I+S+S* with S the right shift. It is positive since ‖S‖=1. Place e at site zero and f at site d. Then m_j=0 for j<d and m_d=1. Each finite path extending through site d already reproduces these moments. The calculation cannot distinguish an infinite chain from every sufficiently long finite chain by this leading response.

### Cancellation example

For e and f the first and last basis vectors, consider

    M = [ 4  1  1  0 ]
        [ 1  b  0  1 ]
        [ 1  0  4 −1 ]
        [ 0  1 −1  4 ].

Both b=4 and b=5 give positive definite matrices by strict diagonal dominance. The two length-two paths have weights +1 and −1. At b=4 the symmetric and antisymmetric combinations of the middle fields belong to separate invariant sectors with their respective endpoints. The whole signal vanishes. At b=5, m₂ still vanishes but m₃=1. The ratio for p=2,q=3 is then 1/30. A four-site path gives the same leading answer despite having a different graph. The result identifies an order of interaction in the mass operator. Multiple networks share that order.

## 4. What survives for a quantum source?

On a common regular classical background use free canonical quantum fields with this same M. Take two real solutions P,Q with the left and right traces used above. In a calibrated pair of states suppose the smooth difference of their symmetrized field two-point functions on the diamond is

    z [P(x)⊗Q(y)+Q(x)⊗P(y)].

Point splitting gives a difference of trace-reversed angular sources of z PᵀMQ, and after subtracting the angular term times g_uv the mixed difference is z(P_u·Q_v+Q_u·P_v). These are z/2 times the classical frozen contrasts with κ stripped off. The same local geometric subtractions are used in both states. For background see [Moretti on stress-energy renormalization](https://arxiv.org/abs/gr-qc/0109048) and the [smooth Hadamard comparison](https://arxiv.org/pdf/1307.0482#page=8). For p,q≥2 the absent leg and its first derivatives vanish along each incident ray by the wave equation. Thus the mean stress agrees on both rays.

There are two distinct implications.

* If the two states shared a metric solving the same semiclassical equations and the displayed data on it, a nonzero z and finite d would contradict equality of the angular source on arbitrarily small rectangles. This is conditional on the state prescription and common counterterms.
* For an Einstein response linearized in a strength ε multiplying the renormalized quantum source on a common spherical vacuum background, the **first variations** of the two geometric contrasts obey (1) and (2), with the amplitudes in (2) multiplied by z/2. Here the derivatives are taken at ε=0 before the small-loop limit. At that order the field state is evaluated on the background. The geometric perturbations have zero matched incoming data, and their lower-order feedback is bounded by the same integral absorption as in §2. This assumes the two-derivative Einstein response with no additional independent perturbation. Neither nonlinear semiclassical existence nor quantized metric evolution has been established.

### A quantum calibration and a counterexample

The two-mode construction gives an explicit interpretation of z. Use ℏ=1, canonical position and momentum covariance blocks

    Q₀ = [[1,3/5],[3/5,1]],       P_z = [[1,z],[z,1]],     −3/5≤z≤0,

with zero symmetrized position-momentum block and common field complement. Compare to z=0. Put the solutions P,Q on the two momentum quadratures. The symmetric and antisymmetric mode variance products are (8/5)(1+z) and (2/5)(1−z), both at least 1/4. The [EPR variance criterion](https://arxiv.org/abs/quant-ph/9908056) gives entanglement for z<−3/8. For z≥−3/8 start from product covariances (2/5,1+z) and add common position noise and opposite momentum noise to obtain the two blocks. This establishes the exact threshold in this family. Inferring z from an amplitude needs a known m_d, field normalization and response strength. The ratios alone cancel z.

Here is an explicit localization assumption for this example. Work in a spherical globally hyperbolic extension with room on a Cauchy slice outside the little diamond's causal data. Extend the smooth characteristic solutions locally through the corner, for example by prescribing the same polynomial traces on extended axes. Cut off the corresponding Cauchy data smoothly outside the required domain. Use two remote disjoint canonical pairs (Uᵢ,Vᵢ) with symplectic form σ(Uᵢ,Vⱼ)=δᵢⱼ, disjoint from the cutoff data and not entering the diamond. If σ(P,Q)=b initially, replace the two momentum directions by P+V₁ and Q+V₂+bU₁. They now pair to zero, with conjugates U₁,U₂. All four produce the required local fields. An independent Hadamard complement can be chosen as in the linked construction. The finite-rank change from smooth compact solution modes preserves the local singularity structure. The construction requires an ideal global preparation.

In this realization the conjugate position modes vanish inside the diamond. Replace Q₀ by the identity at the same z, keeping P_z and the complement. The new state is separable on the two modes, since it can be built from product covariances (1,1+z) and opposite classical momentum displacements of variance −z. Yet its entire local Gaussian field law in the diamond is unchanged. In particular at z=−1/2 the original pair is entangled and the replacement pair is separable. An uncalibrated local gravitational response cannot distinguish them in this calculation.

## 5. Verification boundary

[The Lean file](ClockDepth.lean) checks 34 statements. These include the vanishing of lower mixed terms, the combinatorial coefficients, strict ordering, feedback absorption, the independence and finite-silence results and the two conditional dimension deductions. Both deductions assume the asymptotic limits supplied by the continuum argument. Lean does not derive the Einstein equations, the smooth characteristic estimates or the quantum state construction.

[The rational solver](clock_depth.py) evolves the original mixed equations coefficient by coefficient with both signs and with each solution's own metric. It does not use the predicted first power during evolution. It reconstructs K and J from the metric coefficients and checks the two null constraints at every available order. The saved run covers paths through six steps, exact cancellation, delayed onset, unequal null slopes, a nonzero cosmological term and other pulse profiles. All 1,904 constraint coefficients vanished. A further 1,024 rational coefficient comparisons and 482 two-mode covariance checks passed. These are tests of finite jets and algebra. They establish neither convergence of a Taylor series nor an observed astrophysical effect. No priority claim is made.
