# Causality of the two clock histories

The [material clock construction](CLOCK_RODS.md) has a defect away from its initial slice. An unmodified rod starts at the metric light speed. Once the interaction turns on, a mixed rod–probe disturbance has characteristic speed greater than one. This occurs even though the independent probe speeds satisfy the earlier test.

A covariant addition to the action removes that defect on the entire example interval 0 ≤ η ≤ 1/2. With the same normalizations as in Clock Rods take

    ΔL = γ/2 Σₐ (∂T·∂Rᵃ)²,          1/16 ≤ γ ≤ 1/2.

Every contraction inside a square vanishes identically on the homogeneous clock and winding-rod solutions. The term and every first variation, including the metric variation, vanish there. Hence both solutions, the clock split, the Einstein constraints and the linear probe dynamics about the empty probe background stay as before. The second variation changes the propagation of disturbances. Operators starting at second order in cosmological perturbations have substantial precedent, e.g. [Cheung et al.](https://arxiv.org/abs/0709.0293). The choice and range of γ here come from this model. The interval is sufficient and need not be optimal.

## Which cone is tested?

Freeze a point of either exact solution. In conformal coordinates take the second variation of the matter Lagrangian in the first derivatives along the covector (−λ,n), |n|=1, keeping field values fixed. Denote the resulting real symmetric matrix by P(λ). The metric null directions have λ=±1. In wave gauge the metric has the usual wave principal part and the scalar and metric sectors couple through lower derivatives. This follows because the action contains the metric but no metric derivatives in the matter terms. The question concerns local high-frequency characteristics.

Write t for the clock amplitude, rₐ for the three rod amplitudes and z for a probe doublet amplitude. The conformal volume factor is included. Use F=α−mV/2, τ=T′, and let b be the time derivative and Q the axial spatial derivative of a background doublet in its rotating frame. In each copy use h=nₐ and signed v=s vᵢ(T), c=cᵢ. After conjugating the minus frame, b is the same and Q changes sign. All norms on doublets are Euclidean. Put u=t+v rₐ.

## What goes wrong at the metric light cone

Set A=λτ, U=λ b+hQ, yₐ=A rₐ+h t, λ=±1. The clock contributes 8F A²t², the canonical rods contribute zero, and the new term contributes γ Σ yₐ². Each probe contributes

    |uU+(A+vh)z|² − c²|tU−A z|².

For the original γ=0 choose t=0, one nonzero rₐ, and z=−uU/(A+vh) in each probe. The sum is strictly negative whenever any corresponding vU is nonzero. Choose n along that axis. The mirrored pair has U=λb±Q, so they cannot both vanish for Q≠0. Both velocities are nonzero for η>0 in this example. The time matrix remains positive as checked below. Hence continuity of the smallest eigenvalue gives a singular P(λ) for some λ>1. This establishes a superluminal characteristic of the unmodified theory. It is a statement about the model, independent of the measured clock split.

## A uniform bound for both orientations

[Integer interval arithmetic](clock_cone.py) encloses each full trajectory, including the time between mesh points. It establishes

    0.90 ≤ τ ≤ 1.02,       F ≥ 0.78,        |v| ≤ 0.065,
    1/200 ≤ |Q|² ≤ 0.13²,  |b| ≤ 0.18,      κ a² ≥ 1.

Here k=1 and the last bound follows from the expanding Friedmann branch. Below set L=0.90, H=1.02, q=0.13, b₀=0.18, v₀=0.065. The two species have c=1/2 and 3/4. Their denominators are positive since (1−c)L>v₀ and cL>v₀.

**Null directions.** Completing the square over z gives the minimum

    −c² |U|² (2At+v yₐ)² / [(A+vh)²−c²A²].

The denominator is at least (L−v₀)²−c²L². The sum of |U|² over the six copies of one species is 2(3|b|²+|Q|²) by reflection. In the positive form E=8F A²t²+γ Σ yₐ², weighted Cauchy–Schwarz gives (2At+v yₐ)² ≤ [1/(2F)+v²/γ] E. Therefore the total negative minimum has magnitude at most E times

    [1/(2·0.78)+16v₀²] Σ_c 2c²(3b₀²+q²)/[(L−v₀)²−c²L²] < 0.459.

If E=0 then t and r vanish, and the remaining probe stiffness in the null test is strictly positive. Thus both null matrices are positive definite.

**Spatial directions.** At λ=0 the clock and rods contribute −(4Fτ²−γ)t²−κa²|r|², bounded above by −E₀ with E₀=2t²+|r|². The probe contributes

    h²|Q|²u² + c²t²[(1−h²)|Q|²−|b|²] + 2z·W − (c²τ²−v²h²)|z|²,
    W = [−τ b+v(1+h²)Q]u+c²τ b t.

The last two terms are at most |W|²/(c²τ²−v²h²). The coefficient of t in W has norm at most (1−c²)Hb₀+2v₀q and that of rₐ at most v₀(Hb₀+2v₀q). Use weighted Cauchy–Schwarz against E₀ and Σₐ h²=1. The ratio of the possible positive correction to E₀ is bounded by

    Σ_c { 2q²(1/2+v₀²)+3c²q²
       + 6 [ ((1−c²)Hb₀+2v₀q)²/2 + v₀²(Hb₀+2v₀q)² ] / (c²L²−v₀²) } < 0.508.

When t=r=0 the spatial probe form is strictly negative on nonzero z. This proves P(0)<0, including at γ=0.

**Time derivatives.** For the modified theory the time matrix is [P(1)+P(−1)]/2−P(0)>0. For the original theory it is useful to check separately. Write e=τ b−vQ. Minimization over the time derivatives of the probes yields

    (12Fτ²−Σ c²|Q|²)t² + (κa²+γτ²)|r|²
       − Σ [2 b·e/τ+|e|²/τ²] (t+v rₐ)².

The positive coefficient of each eliminated probe square is τ². Since |e|/τ≤b₀+v₀q/L<0.19, the square bracket is bounded above by 0.105. For the twelve doublets, using (t+v rₐ)²≤2t²+2v₀²|r|² leaves strictly positive coefficients for both t² and |r|², even at γ=0.

**All directions.** Contract the pencil with any complex polarization. It is a real scalar quadratic Aλ²+Bλ−C with A,C>0. The roots are real, one on either side of zero. For the modified model the signs at ±1 put both roots strictly inside the metric cone. At fixed direction the first-order companion matrix of the symmetric pencil is symmetrized by the positive block diagonal formed from −P(0) and the time matrix. The bounds are uniform by compactness. This tests the principal part along these solutions. It does not establish global nonlinear stability.

## Checkable scope

The interval script uses integers in units of 2⁻⁶² and rounds outwards after products and reciprocals. Starting with the exact data it takes 2,048 steps. At each step a coarse box extends two step lengths beyond each starting interval. The vector field is smooth there since all divisors are bounded strictly positive. The integral enclosure from this box lies strictly inside it, excluding first exit and enclosing the full step. A second evaluation on the tighter tube encloses the next endpoint. The coefficient comparisons use exact fractions. No floating-point decision enters the certificate.

At η=1/2 the certified signed difference satisfies −0.000553 < T₊−T₋ < −0.000412. The correction changes the characteristics while leaving this separation intact. [Lean](ClockCone.lean) checks the vanishing first variation, the negative direction, null and spatial square bounds, summation, and the exclusion of outside roots given the signs. [Exact test cases](rod_response.py) independently differentiate the gradient polynomials by a fourth-degree stencil. The continuum reduction and translation to the interval program are written mathematics. Run `python3 clock_cone.py` and `python3 rod_response.py`.

Transverse response gives a way to distinguish the corrected theories that agree throughout the two homogeneous clock histories.
