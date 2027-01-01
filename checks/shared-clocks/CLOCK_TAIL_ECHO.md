# What can a field tell a clock about gravity?

[Lean](ClockTailEcho.lean) · [Checks](clock_tail_echo.py) · Output · [Collective phase](CLOCK_RECRUITMENT.md) · [Timed windows](CLOCK_TIMELIKE.md)

[Including the clock's own gravity](CLOCK_STEALTH.md) gives exact cancellation of the free carrier stress in dust and de Sitter. The tensor response still changes, and the quantized homogeneous mode has a nonzero stress uncertainty bound.

**Four untimed reflection events suffice to recover proper intervals and curvature in a restricted family of cosmologies.** The inputs are the pattern of lightlike contacts and three calibrated magnitudes of a quantum field commutator strictly inside the light cone. The result assumes a nonzero response independent of spatial distance and varying between events. A constant response fixes curvature but loses the elapsed interval. With additional calibration of the direct light signals, three events suffice even in that case.

The field equation also identifies a possible source of the widening intervals used by the [reversible relay](CLOCK_RENEWAL.md). A second, nonminimally coupled test field oscillates in precisely the variable that measures the relay's coupling. Its amplitude can decay to zero. Perfect phase detection at vanishing amplitude is a substantive assumption.

This is an inverse problem inside a spatially flat 3+1 FLRW spacetime. It supplies neither the dimension nor a dynamical selection of this background. The echo data do not specify a thermodynamic arrow. Units below have c = ℏ = 1.

## 1. Which geometries let all timelike receivers share the same response?

Take a smooth positive scale factor a(η) on a connected conformal time interval, flat spatial slices without identifications and a canonically normalized free massless minimally coupled scalar φ. The rescaled field aφ has wave operator ∂η² − ∇² − V, V = a″/a. Use the direct term δ(t−s−r)/(4πr) at positive conformal separation t−s and comoving radius r. Write the interior term of the rescaled retarded kernel as T/(4π). [Chu, equations 19–23](https://arxiv.org/pdf/1504.06337#page=7) gives the tail equation and cone data with U = −V. The tensor wave operator there shares the massless scalar propagation law. A tensor observable also requires its sources, polarization and projection.

Assume that for every s < t the interior T is independent of r for 0 ≤ r < t−s. This is a strong hypothesis on an open region of the propagator. A few echoes cannot certify it. With M = 2T the cone value then holds throughout the interior, and the spatial derivatives vanish,

    M(t,s) = ∫₀¹ V(s+u(t−s)) du,        M_tt(t,s) = V(t) M(t,s).

Taking k derivatives in t and approaching s along the diagonal gives ∂ₜᵏ M(s,s) = V⁽ᵏ⁾(s)/(k+1). At the diagonal the equation and its second t derivative give

    V″/3 = V²,        V⁽⁴⁾/5 = V″ V + (V′)² + V V″/3.

Differentiating V″ = 3V² twice along the diagonal gives V⁽⁴⁾ = 6[(V′)² + V V″]. Eliminating higher derivatives yields (V′)² = 2V³. Thus V ≥ 0. At a zero of V its slope vanishes, so uniqueness for V″ = 3V² gives V identically zero. Otherwise τ = −2V/V′ has derivative one and Vτ² = 2. The complete possibilities are

| Potential | Scale factor | Interior T |
| --- | --- | --- |
| V = 0 | affine in η | 0 |
| V = 2/τ², τ = η−η₀ of fixed sign | Aτ² + B/τ | 1/(τ₁τ₂) |

For the converse the displayed tail satisfies the cone value and homogeneous interior equation. Together with the direct term this is the retarded fundamental solution by uniqueness. The nonzero family includes dust, de Sitter and mixtures of the two **solutions for the scale factor**. This superposition need not describe a mixture of dust and a cosmological constant. The shared mode potential is related to the [background duality studied by Wands](https://arxiv.org/abs/gr-qc/9809062).

## 2. A field response gives a curvature product

For the nonzero family write Z = a|τ| and use the Ricci convention ℛ = 6a″/a³. For strictly timelike pairs define Cᵢⱼ as 4π times the magnitude of the real commutator kernel [φᵢ,φⱼ]/i. This refers to the smooth interior value of the distribution. It is state independent for this free field. Restoring the two physical field factors gives

    Cᵢⱼ = 1/(Zᵢ Zⱼ) = √(ℛᵢ ℛⱼ)/12,      ℛᵢ = 12/Zᵢ².

Any mutually timelike triangle gives ℛᵢ = 12 Cᵢⱼ Cᵢₖ / Cⱼₖ. Couplings must be calibrated. Unknown independent gains at the vertices can absorb the Z factors. This commutator is also the classical causal response up to conventions. Its recovery does not establish the quantization of the gravitational field.

For a pure dust expansion Z = 3 times proper age from the singular boundary. In a general member of the family, define b = sign(τ) B. Direct differentiation using proper time Tₚ gives

    H = sign(τ) (2Z−3b)/Z²,       dH/dTₚ = −6(Z−b)(Z−3b)/Z⁴.

These formulas give back ℛ = 6(dH/dTₚ + 2H²). If the flat Einstein equations are imposed with a possible cosmological term included in the effective source, then 8πGρ = 3H² and 8πG p = 3b(3b−4Z)/Z⁴. Recovering those combinations does not identify the microscopic matter.

## 3. Four untimed events without direct amplitudes

Suppose two comoving stations separated by a fixed unknown comoving distance L > 0 exchange a test flash, reflecting immediately. Treat this as a geometric null path with no changes to the scalar propagator. There are no reflecting field boundaries. Retain four consecutive events and which pairs are null. The null edges form a path, giving their order up to reversal. The strictly timelike edges are 02, 03 and 13. Never evaluate the smooth tail formula on the null edges.

Along either enumeration, write τⱼ = δ(x+j) with δ = ±L. Thus x > 0 or x < −3, and

    Zⱼ = b + d(x+j)³,       d = sign(τ) A δ³.

Put P = 1/C₀₂, Q = 1/C₀₃ and R = 1/C₁₃. The three products alone leave a free rescaling if the four Z are arbitrary. With the cubic restriction, whenever d ≠ 0 orient the path in order of increasing Z by choosing P < R. Then d > 0 and P < Q < R. Reversing this convention changes (x,d) to (−x−3,−d). Larger Z means smaller curvature. It does not label the future.

For g(x) = (x+1)³−x³ = 3x²+3x+1 and c = R/(R−Q) > 1, the data fix

    Z₁/d = c g(x),       Z₂/d = [P/(Q−P)] g(x+2),
    [c g(x)+g(x+1)] / g(x+2) = P/(Q−P).

This last equation is quadratic after clearing its denominator. The left side is strictly increasing on each allowed interval. For x < y on the same interval the numerator of its difference after cross multiplication is

    (y−x) [c(36xy+54(x+y)+42) + 18xy+36(x+y)+66].

Both parentheses are positive, as is seen on the negative branch by substituting x = −3−u, y = −3−v. The ratio is below c+1 on the positive interval and above it on the negative one. Thus at most one admissible root exists. Data from the assumed model give one. Once x is known, put h = (c−1)g(x). Then

    d = √{P/[h(h+g(x)+g(x+1))]},         b = d(h−x³).

Check positivity and all products before accepting a fit. Three events only supply Z₀Z₂. For x = 1, (b,d) = (0,1) or (81/52,23/52) both give 27, yet the initial curvatures are 12 and 3. A fifth event is useful as a check. The extra timelike triangle 024 determines Z₀ without fitting a cubic, and the other links propagate that calibration.

For any interval of the reconstructed path from j to k the comoving proper duration is

    | d[(x+k)³−(x+j)³]/3 + b log|(x+k)/(x+j)| |.

This integrates a |δ| = Z/|x+j| in the continuous path coordinate. The conformal length L cancels. The output is an unsigned elapsed time in the units set by the field calibration.

## 4. The constant case and one more kind of information

If the nonzero response is constant, A = 0 and Z = b. Thus |H| = 1/b. For b = 1 the same four-event data arise at x = 1 or x = 3, giving total durations log 4 or log 2. This degeneracy persists for every finite number of tail-only echoes. It also warns against unstable finite-precision inversions. Holding b = 1 and taking d positive and tending to zero at both offsets makes the three products converge while the duration difference tends to log 2. At d = 10⁻¹² the maximum relative product difference is about 2.08 × 10⁻¹⁰, while the duration difference is about 0.693147.

There is an alternative if the direct term is absolutely calibrated. Its singular part between the two worldlines has magnitude δ(ηⱼ−ηᵢ−L)/(4π aᵢ aⱼ L) in the appropriate order. Integrating in proper time at j with i fixed gives a delta weight 1/(4π aᵢ L). Integrating instead at i gives the corresponding weight at j. These are coefficients of distributions, requiring calibrated local probe profiles in each argument. They are extra information beyond the null adjacency graph.

Denote the inferred lengths aᵢ L by ℓᵢ. For three events choose the enumeration away from the conformal pole, so x > 0. Then Zᵢ = (x+i)ℓᵢ and

    x = √(1 + 1/(C₀₂ ℓ₀ ℓ₂)) − 1.

Try both enumerations. A valid one must make the following residual vanish,

    [(x+1)ℓ₁−xℓ₀] g(x+1) − [(x+2)ℓ₂−(x+1)ℓ₁] g(x).

Swapping the two endpoints changes this residual by 2(ℓ₀−ℓ₂), with the displayed order minus the swapped order. Only equal endpoint lengths can pass both ways. In that case the unlabelled data agree up to reflection. Find d from (Z₁−Z₀)/g(x) and b from Z₀−dx³. This includes d = 0. Two calibrated direct lengths alone are insufficient. Both (b,d,x) = (6/7,1/7,1) and (30/19,1/19,2) give two unit lengths with different curvatures.

All of this presupposes the nonzero tail class. A vanishing tail, an unknown source normalization, additional signal paths, finite response widths, station motion or a delayed turnaround require separate analysis. A fit to a few events cannot verify the assumed field equation.

## 5. Generating the gate spacing from a field

The [recruitment circuit](CLOCK_RECRUITMENT.md) needs a sequence of two strictly ordered, unit-charge field windows per round. For positive spatial profiles normalized in comoving volume, a switching amplitude χ along a comoving worldline has charge

    q = ∫ χ dTₚ/(√(4π) Z) = ∫ χ |dy|/√(4π),
    y = log(|τ|/τᵣ),     |dy| = √(ℛ/12) dTₚ,

where τᵣ > 0 sets an arbitrary phase origin and Tₚ increases along the chosen path. A cap |χ| ≤ M therefore requires a y interval at least 2√π/M per unit window. This accounts for widening intervals in the dust model.

A homogeneous second scalar, with two real components in quadrature, can carry y as a physical phase. Choose the massless equation ψ″ + 2(a′/a)ψ′ + ξ a² ℛ ψ = 0 in conformal time. This is a **different coupling** from the minimal signal field. For v = aψ,

    v″ + (6ξ−1)(a″/a) v = 0.

Set r = |τ|. In this family a″/a = 2/r². Writing v = √r f(log(r/τᵣ)) gives

    f″ + ω² f = 0,       ω² = 12ξ − 9/4.

Thus ξ > 3/16 gives an oscillatory mode. At equality f is affine in y and below it f is a sum of real exponentials. The 9/4 here comes from the curvature term and the half-power substitution. No matrix multiplication bound enters. For the oscillatory case take

    ψ = C √r / a · (cos(ωy+θ₀), sin(ωy+θ₀)).

The phase advances at absolute proper rate ω/Z. In dust this is ω/(3Tₚ) from the boundary. In de Sitter it is constant. This measurement needs a rotating phase preparation. Time reversal and the opposite winding are equally compatible with the equation.

For a fixed winding, let each of two switches be an angular profile on a separate arc of the phase circle. The two integrals in angle must each be 2√π ω. Disjoint smooth profiles with gaps and common height cap M exist precisely when

    M > 2ω/√π.

Necessity follows from the total available angle. For sufficiency take two arcs shorter than π and longer than 2√π ω/M, use smooth bumps approaching a flat top on each, and rescale down to the target areas. The switch law repeats without reading the round index. In an expanding dust patch the gaps in conformal time grow geometrically, so the supports can be strictly timelike across a bounded comoving apparatus after a sufficiently late start. In an expanding de Sitter patch they shrink toward the boundary, which obstructs endless repetitions across a fixed nonzero comoving diameter.

The profile construction gives a schedule in the ideal test-field model. The light echoes of §§3–4 are a separate reconstruction protocol. They are not a requirement for the phase switch. The earlier preparation, gate compensation, pointer supply and recruitment controls remain inputs. The coupling of the phase switch back to its source has been neglected.

## 6. The limitation of a fading oscillator

In pure expanding dust, a = A r², so one full turn multiplies the proper age by exp(6π/ω) and the carrier amplitude by exp(−3π/ω). Their product in the combination age times squared amplitude is constant. At ω = 4 a turn takes the age up by a factor about 111.3 and the amplitude down to about 9.48% of its earlier value.

An ideal angle switch responds identically at every nonzero radius. A memoryless switch F of the two local field values, continuous at zero with F(0) = 0, cannot do that. The maximum field norm over each late cycle tends to zero. A fixed Lipschitz constant bounds the magnitude of the cycle's charge by a constant times exp(−3π n/ω) on cycle n. Even with continuity alone the charge tends to zero. If F(0) ≠ 0 the modulation dies and the response approaches a constant. A phase-only switch therefore requires sensitivity that grows as the amplitude fades, or an additional mechanism such as regeneration or persistent internal memory. The limitation applies to the stated class of switches.

## 7. Evidence and open work

[Lean](ClockTailEcho.lean) checks 39 statements. These include the diagonal algebra, the pole identities, a four-event uniqueness theorem for every positive admissible fit, the direct-signal reversal test, counterexamples with fewer observations, the curvature algebra, the two derivatives of the logarithmic mode, gate inequalities and the finite-detection implication. The Green function construction, differentiating the cone integral, the geometrical interpretation of the data, and the physical realization of switches are analytic work outside Lean.

[The independent script](clock_tail_echo.py) checks 642 tail-only inversions and 770 direct-plus-tail inversions with rational arithmetic, 385 proper-time quadratures, 64 mode-equation residuals and 24 gate integrals. It includes both orientations, equal endpoints, constant response and near-constant response. Its inversion routines use exact rational examples with square discriminants. The uniqueness theorem does not have that arithmetic restriction. Results are synthetic, with no experimental inference.
