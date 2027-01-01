# A standing wave can reverse the conditional clock shift

In the shared-field oscillator model, an additional resting excitation usually lowers a second resting clock's transition frequency at low loading. Sufficient standing-wave action reverses the sign of that difference. There is a unique cancellation point for a fixed pair of equal probes and a continuously variable background. The two transitions remain nonzero there. This is a prediction of an assumed action Hamiltonian, with no identification of a laboratory system or gravitational observation.

## Making the accumulated phase canonical

Keep finitely many positive-frequency modes, fixed ground strength k and the regular positive-response branch of the preceding note. For positive actions write

    k(U−1) = Σ Iᵢ ωᵢ(U)/U,   ωᵢ² = μᵢ² + κᵢ/U⁴,
    Eᵢ = Iᵢ ωᵢ/U,   βᵢ = κᵢ/(U⁴ωᵢ²),   S = Σ (2+2βᵢ)Eᵢ.
    qᵢ = √(2Iᵢ/Lᵢ) cos θᵢ,   pᵢ = −√(2IᵢLᵢ) sin θᵢ,   Lᵢ = U⁶ωᵢ.

The action equation has a unique U ≥ 1 by monotonicity. The ellipse scale depends on all actions. Its derivative contributes to the canonical one-form. With B = Σ (3−βᵢ)qᵢpᵢ/U, direct differentiation gives

    Σ pᵢ dqᵢ = Σ Iᵢ dθᵢ + d(Σ qᵢpᵢ/2) − B dU
              = −Σ φᵢ dIᵢ + an exact differential,
    φᵢ = θᵢ + B ∂U/∂Iᵢ = θᵢ + B ωᵢ/(k+S).

Thus the endpoint correction in the clock calculation is exactly an angle correction. For H = k(U−1), these angles advance uniformly at kωᵢ/(k+S), even when the original phases visibly speed up and slow down.

At fixed actions the angle Jacobian is identity plus a rank-one matrix. Its determinant is

    1 + Σ (∂U/∂Iᵢ)(∂B/∂θᵢ)
      = [k + Σ(8Tᵢ−4Mᵢ)]/(k+S).

Indeed ∂θ(qp) = 2U(T−G−M)/ω. Positivity on the whole torus makes the change globally invertible there. For a prescribed lifted φ solve b = B(φ−b ∇U). The left minus right has derivative equal to the displayed determinant and ranges from negative to positive infinity since B is bounded. Uniqueness respects angle periods. At fixed q,p the positive-slope root of the constraint is unique since the residual k(U−1)−Σhᵢ is concave in U. Zero actions are treated by continuity of the energy, without assigning an angle to a zero-amplitude oscillator.

## A controlled quantum comparison

Set k = 1 in energy units. Take resting modes with κ = 0 and standing modes with μ = 0. Define A = Σ_rest μᵢIᵢ and D = Σ_wave √κᵢ Iᵢ. The two populations contribute differently,

    H = U−1 = A/U + D/U³,     A(U) = U(U−1) − D/U².

For a specific quantum model take commuting number operators with Iᵢ = ℏ nᵢ and evaluate H on their joint spectrum. This chooses the zero of action before applying the nonlinear Hamiltonian. A direct quantization in q,p could give a different spectrum. The canonical calculation motivates this choice without proving quantum equivalence.

Let two equal resting probes each contribute h > 0 when excited, with no other resting load. Keep the wave sector in a fixed number state. Write x,y,z for the radii U at A = 0,h,2h respectively. They are ordered because A'(U) = 2U−1+2D/U³ > 0. For 0 < h < 1/8 every classical orbit used here is regular at every phase. Indeed ΣMᵢ ≤ 2h/U and the massless modes contribute no M. The earlier sufficient bound on total energy can thus be relaxed even for large D.

The two conditional transition energies are y−x and z−y. Their ratio is independent of a common clock calibration. Their difference Δ = z−2y+x also sets the nonlocal phase −Δt/ℏ of the diagonal two-probe evolution after single-probe phases are removed. At Δ = 0 this evolution factorizes for all t on the four states with fixed background. A fluctuating wave occupation need not give that cancellation.

## Exact sign and uniqueness

Taking the two divided differences of A(U) gives

    h Δ = (y−x)(z−y)(z−x)(R−1),
    R = D(xy+xz+yz)/(xyz)².

The sign of Δ therefore changes with R−1. For each fixed A use D = U⁴−U³−A U². For D > 0,

    d log U / d log D = D/(4U⁴−3U³−2AU²) < 1/4,

since the denominator exceeds 4D by U³+2AU². Each of the three terms of R is D divided by four radius factors counted with repetition. Each strictly increases. R starts at zero and tends to three since each U/D^(1/4) tends to one. There is exactly one crossing. A single device with fixed discrete wave quanta may skip exact equality. Continuous D here compares classical actions or a family of background frequencies.

The infinitesimal version follows from A''(U) = 2−6D/U⁴. At A = 0 the curvature changes sign at U = 3/2, D = 27/16. A finite probe has its own threshold.

## Rational example

Set r = 1/50, b = 1+r, c = 1+2r. Choose

    x = 1/(1−b²c²/(b+c+bc)),    y = bx,   z = cx,
    D = x³(x−1),    h = y(y−1)−D/y².

These rational numbers give A(z) = 2h exactly. Here h ≈ 0.1017793 and D* ≈ 2.1570240. Hold h fixed.

| Wave action load | First gap | Second gap | Difference |
|---|---:|---:|---:|
| 0 | 0.093110 | 0.080358 | −0.012752 |
| D* | 0.031278 | 0.031278 | 0 |
| 2D* | 0.024905 | 0.024977 | +0.000072 |

Both gaps at twice the threshold are still below their zero-background values. The reversal concerns the effect of adding the other probe at the same background. There is no inference of repulsive gravity.

[Lean](ClockCrossover.lean) checks eight algebraic steps including the sign test, elasticity numerator, ratio comparison and cancellation identity. [Python](clock_crossover.py) verifies the cancellation by exact fractions, samples the sign and checks the two-form and angle determinant numerically on 100 mixed configurations. Output. The global coordinate argument, monotonicity limit and choice of quantum Hamiltonian remain analytical or assumed.

Independent Gemini review timed out.
