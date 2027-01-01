# What can a clock record if it starts after the expansion?

[Lean](ClockRadiation.lean) · [Mode evolution and four distances](clock_radiation.cpp) · Output · [Exact weights](clock_radiation_weights.py) · [Static future](CLOCK_RETURN_COST.md) · [Shared signals](CLOCK_OVERLAP.md)

[A receiver-controlled window](CLOCK_GATE_BANDS.md) removes the transmission cutoff and the need to calibrate an absolute distance. It separates strictly signed scalar curvature from a radiation background under a constant source law.

[Reading the field itself](CLOCK_TIMELIKE.md) uses the timelike part of a minimally coupled scalar propagator on a different, matter-dominated background. Ordered quantum probes give a rank bound and a two-window separability test.

Two model universes undergo different early expansions. By the time identical receivers are switched on, the unperturbed metrics agree exactly. No receiver receives a signal emitted during the transition. Can their later records still distinguish the two histories?

**Yes, at first order in the gravitational response of one quantum field.** An ideal curve of pair correlations in a late interval of separations determines the earlier excursion in this model. For a specified pair of distinct histories, **four distances** suffice once the receivers run late enough. There is no uniform threshold on how late, and a nonzero difference may be arbitrarily small. Four numbers do not reconstruct an arbitrary history.

The chain is important. Early curvature excites a field. Its energy deviates slightly from that of ideal radiation. This bends the subsequent expansion. The altered volumes of overlapping past light cones change the statistics of ordinary shared signals. The receivers can be classical. The field's stress is the only route from the earlier transition to the late receivers in the comparison after removing constant and linear changes.

This is a calculation in semiclassical gravity about a supplied background. It assumes a vacuum preparation, a field species and coupling, a radiation era, a propagation geometry, clocks with ready memories and a source law. It derives neither a first clock nor the unification of general relativity and quantum mechanics.

## 1. An expanding test of the static calculation

Work in three spatial dimensions with ℏ = c = 1. Use conformal time t in a spatially flat FLRW metric a²(−dt² + dx²). The smooth positive zeroth-order scale factor satisfies

    a = 1 before 0,       a = A(t+b) = Au after T,       A > 0.

The late part is an expanding radiation solution, with Ricci scalar zero. A source for the early transition is assumed. It can be highly nonstandard. In particular, in flat Einstein gravity an initially static universe cannot start expanding while the total null energy condition holds throughout. No conclusion below provides this early source. The zero of the extrapolated line at t = −b need never occur in the actual geometry.

Use the incoming Minkowski vacuum for one real, massless, minimally coupled spectator. With the standard factor 1/√(2k) omitted, its canonical mode v solves

    v″ + (k²−q)v = 0,      q = a″/a,
    v_in = exp(−ikt),      v_out = α exp(−ikt) + β exp(ikt).

Set n = |β|², c = α conjugate(β). Then |α|² − |β|² = 1. The zero-frequency incoming solution is a itself, so at the exit v(0,T) = A(T+b), v′(0,T) = A. In particular

    α(k) = iA/(2k) + O(1),     β(k) = −iA/(2k) + O(1).

This pole is the main change from a static future. It is present however smooth the transition. The pure outgoing plane-wave vacuum on the radiation era is the reference state. Define differences from its stress in that region and set

    e(t) = a⁴ Δρ,             p(t) = a⁴ Δp_physical,
    E = ∫₀^∞ k³ n dk / (2π²),
    W(t) = ∫₀^∞ k [n + Re(c exp(−2ikt))] dk / (2π²).

Keep the two terms in W together. The integral of k n alone diverges at zero. Their sum is integrable because the bracket is (|v|²−1)/2, bounded at fixed t. At high k, smooth compactly supported q gives rapid decay of β. The energy and pressure differences can be computed directly from the modes, subtracting the same expressions with v replaced by the free outgoing wave. The per-mode density and pressure before subtraction are (|v′−v/u|² + k²|v|²)/(4k) and (|v′−v/u|² − k²|v|²/3)/(4k) in the scaled units. Expansion gives

    e = E − W′/(2u) + W/(2u²),
    p = E/3 + W″/6 − W′/(2u) + W/(2u²),         e′ = (e−3p)/u.         (1)

The record density D of [Clock Curvature](CLOCK_CURVATURE.md) still equals both ∫q² dt/(32π) and ∫₀^∞ k² log(1+n) dk/(4π²). The finite-slice identity only needs a static past. To average over late slices, |v| is between (|α|+|β|)⁻¹ and |α|+|β|. This bounds the radial Gaussian comparison integrand near zero uniformly, even with the pole. At infinity use rapid decay. The [spectral lower bound on E](CLOCK_RETURN_COST.md) without the finite-variation improvement therefore still applies. Here ∫|a′/a| over the future diverges.

## 2. Where the logarithm comes from

There is a finite real signed measure μ on [0,2T] such that

    d(k) = k² c(k) = ∫ exp(2iks) dμ(s),         μ([0,2T]) = −A²/4.       (2)

To verify support use g(k,x) = exp(ikx)v(k,x) during the transition. Duhamel's equation reads

    g(k,x) = 1 + ∫₀ˣ q(y) g(k,y) ∫₀^(x−y) exp(2ikr) dr dy.

Iteration makes g a transform of a measure on [0,x]. The ordered jth term has total variation at most (T∥q∥₁)ʲ/j!. At exit

    kα = k − ∫₀ᵀ q(y)g(k,y)dy/(2i),
    kβ = ∫₀ᵀ exp(−2iky) q(y)g(k,y)dy/(2i).

Consequently k conjugate(β) has support in [0,T] in the delay variable. Its inverse transform has smooth density since kβ decays faster than any power at large real k and is regular at zero. This is the usual compact smooth potential scattering estimate, also obtained by iterating the high-frequency expansion in [Clock Curvature §2](CLOCK_CURVATURE.md). The k multiplier in kα differentiates this density, preserving compact support. The other term gives a convolution supported on [0,2T]. Reality follows from d(−k) = conjugate(d(k)). The mass is d(0), fixed by the pole.

For t > 2T, the transform of k with damping exp(−εk) gives

    W″ = (1/(2π²)) ∫ (t−s)⁻² dμ(s),
    W′ = −(1/(2π²)) ∫ (t−s)⁻¹ dμ(s),
    W  = C₀ − (1/(2π²)) ∫ log(t−s) dμ(s).                              (3)

Indeed differentiating twice gives −4 times the real part of the transform of k d(k) divided by 2π². The real part of 1/(ε+2i(t−s))² tends uniformly to −1/(4(t−s)²). The first derivative tends to zero by integrability of k²c and the Riemann–Lebesgue lemma. Fix a time unit inside logarithms, absorbing its choice into C₀.

Thus L = u²(e−E) satisfies

    L = C₀/2 + (1/(4π²)) ∫ [u/(t−s) − log(t−s)] dμ(s)
      = A² log t/(16π²) + C₁ + O(1/t).                                  (4)

Subtract the log and the remainder is analytic in 1/t near zero, since s ranges over a compact interval. The correction to the **scaled** density tends to zero as log t/t², even though L grows. Its coefficient only depends on the exit slope and the initial normalisation. The finite term and further inverse powers can depend on the entire history.

For comparison, [Glavan, Prokopec and Prymidis, §III B and Eqs. 40–41](https://arxiv.org/pdf/1308.5954) give the plane-wave reference stress on this background in their renormalisation prescription. In our units this adds eᵥ = 1/(960π²u⁴) and pᵥ = 5eᵥ/3. Their inflationary initial state and matching problem differ from the initially static compact transition here. In particular the logarithm in (4) is subleading to E. We make no claim of priority.

## 3. Letting the field gravitate

An exactly affine tail would require a constant total scaled density by the flat Friedmann constraint (a′)² = κ a⁴ρ_total, with κ = 8πG/3. A constant comoving density of separately conserved classical radiation can absorb E. It cannot cancel (4). Even the reference term eᵥ is too small, since u² eᵥ tends to zero. We take a vanishing renormalised cosmological constant and fixed Newton constant. A nonzero constant vacuum density has the wrong scaling. On this conformally flat R = 0 background the local variations of the curvature-squared actions vanish, as follows by using the Weyl-squared, Euler and R² basis in four dimensions. The obstruction applies to the specified matter content. An independently adjustable source with a compensating time dependence could change it.

There is a controlled alternative at the level of the **first variation**. Use a bookkeeping parameter λ multiplying the quantum expectation value. Let the classical radiation have scaled density A²/κ + λR₁ and set a_λ = Au + λf + O(λ²) on the late interval. To this order the quantum stress is evaluated on the zeroth-order geometry. No zeroth-order response of the spectator was assumed in setting that geometry. The order-λ Einstein equations are

    2A f′ = κ (R₁ + e + eᵥ),
    6 f″/(Au)³ = 3κ (e + eᵥ − 3p − 3pᵥ)/(Au)⁴.                         (5)

The solution is f(t) = f(t₀) + κ/(2A) ∫[t₀,t] (R₁ + e + eᵥ) ds for any starting time t₀ in the late interval. Differentiation and conservation give the second, the Ricci scalar response. They determine the isotropic Einstein equations on this interval. Given a consistent initial value of the derivative, the late linearised problem is closed. No dynamics for the earlier driver have been imposed. We have neither a nonlinear solution nor a uniform estimate on higher orders in λ.

Let H₁ = κ(R₁+E)/(2A). The slope and scale factor respond according to

    f′ − H₁ = κ A log t/(32π²u²) + O(u⁻²),
    f = H₁u + B₁ − κ A log u/(32π²u) + O(u⁻¹).

The freely adjustable slope and intercept cannot remove the logarithmic term. At this order the Ricci scalar variation is negative sufficiently late, with leading term −G log u/(π A² u⁶) from (1) and (5). A strictly classical radiation background has zero Ricci scalar. A constant difference in slope between two responses contributes no difference to this curvature.

## 4. Is the response enough to identify the earlier geometry?

First compare two histories with the same A,b and a common conformal coordinate. Choose T large enough to cover both transitions. Equality of the **first-order slopes up to a constant** on any open interval beyond 2T implies equality of the earlier histories.

To see this, subtract (5). The reference term cancels. The difference of the scaled densities must be constant on that interval. Write W and E now for differences, folding the constant density offset into E. By (1),

    E u² + (W − u W′)/2 = 0.

Differentiating gives u(2E−W″/2) = 0. From (3), the second-order transforms of the two delay measures differ by a constant there. Two more derivatives give identical fourth-order transforms. By the [compact-measure uniqueness theorem](ClockPressure.lean), applied to the positive and negative parts of the measure difference, the measures agree. This works even though the measures have signs. Consequently d and c agree for every k > 0. The Wronskian then gives

    n(1+n) = |c|²,          β/α = conjugate(c)/(1+n).

The last expression is the right reflection amplitude. Standard inverse scattering recovers q. Here the potential is smooth, real and compactly supported. The positive solution a gives the factorisation −∂²+q = (−∂−a′/a)(∂−a′/a), so no negative bound states are missing. There is no zero resonance, since the unique solution bounded on the left grows on the right. The relevant uniqueness result is [Hryniv, Mykytyuk and Perry, Part II](https://arxiv.org/abs/0910.0639). In contrast to the returning case, a′/a is not integrable at the expanding end. Finally a″ = qa with the fixed past data determines a. These last scattering and ODE steps are analytical.

### What if the only time coordinate available is proper time?

There is also a calibration result for the ideal **physical energy density** on the unperturbed tail. It uses a different input from the pair test below. Give one calibrated proper time τ, the same physical units and initial a = 1, without specifying A or the offset τ₀ in τ−τ₀ = Au²/2. Allow an unknown ordinary radiation contribution. Then (4) gives a physical logarithmic term

    A log(τ−τ₀) / [256π²(τ−τ₀)³].

In fact the scaled remainder in (4) is analytic in 1/u after removal of the exact log u. Put z = τ^(−1/2). Near z = 0 the physical density has the exact form

    P(z) − z⁶ log z · A/[128π²(1−τ₀ z²)³],

where P is real analytic there. Ordinary radiation and the reference vacuum only contribute to P. Equality on a shared open late window implies equality further out by real analyticity for t > 2T. The logarithmic coefficients must agree as analytic functions. Otherwise the lowest nonzero Taylor coefficient of their difference produces a power times log z that an analytic function cannot cancel. The constant and z² terms of A/(1−τ₀ z²)³ determine A and τ₀. This is an extrapolated proper-time offset relative to the chosen clock origin. It is not an observed first event.

This identifies the common coordinate u. Translate conformal time in both histories together so both transition intervals lie inside one finite [0,T]. The argument above then recovers the past up to a time translation. This analysis assumes exact continuous density data on the test background. It does not give the output of an actual finite detector.

## 5. A late population of receivers

Use the [Poisson signal model](CLOCK_OVERLAP.md) with comoving spatial calibration, fixed observation time o, common recording depth Dₛ, and no retained signals from before o−Dₛ. Here Dₛ is a duration in the supplied conformal chart. Assume emissions start at that cutoff, or gate them by emission epoch. Simply switching on a receiver without excluding older incoming signals would not suffice.

The proper intensity is Γ + λγ, Γ > 0 and γ constant across the window. With r = o−t, the first variation of the conformal intensity is

    w(r) = γ (Au)⁴ + 4Γ (Au)³ f(t).

Use w, γ and f for the differences between two histories with common zeroth-order geometry and Γ. The isotropic overlap functional is

    K(L) = ∫[L/2,Dₛ] π (4r³/3 − Lr² + L³/12) w(r) dr.

The difference of first-order log pair correlations is −2kₚ(V−K(L)), where kₚ = 1−cos θ > 0 is the fixed phase sensitivity and V is the difference of first-order mean counts. The formula follows by differentiating the Poisson expectation from Clock Overlap. It describes ensemble correlations, not the result of a single receiver interaction. No entanglement between receivers is required.

If this difference is constant on an interior interval of separations with emission epochs beyond 2T, the local covariance inverse gives

    w(L/2) = 4[K″(L)−L K‴(L)]/(πL²) = 0.

Thus f(t) = −γ Au/(4Γ) there and f′ is constant. Section 4 recovers identical earlier histories. Lean connects this implication to the signed measure using the actual covariance integral, the first-order constraint, and the variance derivative hypothesis in (3). A freely time-dependent γ could set w to zero for any f. Also, the conclusion uses equal zeroth-order A,b, common comoving rulers and fixed conformal endpoints. The proper-time observation argument in §4 does not automatically remove these assumptions from the pair test.

### Four distances decide a fixed comparison sufficiently late

Take any 0 < L₁ < L₂ < L₃ < L₄ < 2Dₛ. Suppose f″ has no zero throughout the active late window. Equality of the four K values would imply the following.

1. Rolle's theorem gives three zeros of K′ between them. There is a fourth at outer contact 2Dₛ because the lens and its first derivative vanish there.
2. There are now three interior zeros of K″ and again a fourth at contact. For positive L,

       K″(L) = πL/2 ∫[L/2,Dₛ] w(r) dr.

3. The integral on the right has four zeros. Differentiating gives three distinct zeros of w(L/2). Dividing by (Au)³ leaves ψ(L) = γ Au + 4Γ f(o−L/2).
4. Three zeros of ψ force a zero of ψ″ = Γ f″(o−L/2), a contradiction.

Hence the two predictions differ at the four distances as a vector even after allowing a common additive offset in the log correlation. This proof uses the behaviour at the known recording cutoff, not four independent samples of a velocity derivative. In Lean the smooth functions used in the Rolle argument are extended outside the physical interval. The derivative and sign assumptions are only used where indicated.

For a fixed distinct pair with common A,b the difference of the log terms in (4) cancels. The difference of the two e functions is analytic in 1/u at zero. If it were constant, §4 would give the same history. Thus its first nonconstant Taylor term controls the sign of its derivative sufficiently late. By (5) the same holds for the difference of f″. There is no single waiting time that this argument supplies for the whole class. Nor does it bound the size of a signal above experimental noise.

## 6. Independent checks

The [C++ calculation](clock_radiation.cpp) propagates the real-frequency modes from initial data (1,−ik), computes the subtracted stress directly, and compares it to the variance formula. A separate imaginary-frequency calculation evaluates (3) using d(−iκ) and Laplace integrals. The slope of L over a doubling uses W(2u−b)−W(u−b) and W′ at the two endpoints, without fitting the predicted coefficient. A centred difference of the Friedmann slope is checked against the Ricci trace sourced by the direct pressure. These are numerical comparisons, not certified error bounds.

The transition lasts one unit. The scale factor is 1 plus A times the twice-integrated beta(9,9) probability density on [0,1], plus a compact bump δ[4t(1−t)]¹⁰. It has nine matching derivatives at the joins, sufficient for these tests. Each final line is a = 1+A(t−1/2). At A = 1.25 the bump changes only the earlier history.

| A | δ | E | [L(2u)−L(u)]/log 2 at u = 4096, using age as argument | Predicted limit |
|---:|---:|---:|---:|---:|
| 1.25 | 0 | 0.18833902 | 0.009894656 | 0.009894647 |
| 1.25 | 0.08 | 0.46303093 | 0.009894656 | 0.009894647 |
| 2 | 0 | 0.49431426 | 0.025330319 | 0.025330296 |

For the first two histories the receivers only use the late interval [2.5,3.5]. Choose κ = Γ = 1 for the response coefficient in model units. Use separations 0.2, 0.6, 1 and 1.6. For each row of distances the nuisance contributions are a constant, the lens integral of u³ and that of u⁴. A vector orthogonal to all three, normalised to sum of absolute values 1, is approximately

    (−0.09510289741, 0.33549294809, −0.40489710259, 0.16450705191).

The [rational calculation](clock_radiation_weights.py) checks all three cancellations exactly after dropping common factors. The numerical solver computes its own weights on each grid. The difference in weighted K was 4.0109656421 × 10⁻⁶ on the coarse grid and 4.0109650841 × 10⁻⁶ on the finer one. A log-correlation difference requires multiplication by 2kₚ, and the first-order term in the signal carries λ. These dimensionless choices do not predict an astrophysical magnitude. The computation compares the actual histories directly and does not rely on certifying a sign threshold at 2.5.

## 7. Verification boundary

[ClockRadiation.lean](ClockRadiation.lean) imports [ClockPressure](ClockPressure.lean) and [ClockOverlap](ClockOverlap.lean). Its theorems include the centred integral limit, the coefficient given the mass and delay formula, the impossibility of cancelling the growing scaled remainder with a bounded term, stress conservation algebra, the linearised trace implication, the energy, geometry and pair window implications through equality of the two positive parts of a signed measure, and the four-distance Rolle argument. The latter assumes the stated relation of zeros and the nonvanishing second derivative.

The quantum stress input, construction and support of the measure, coefficient of its mass, integration of the mode identities, analytic continuation, proper-time calibration, eventual sign, inverse scattering, Einstein and Poisson model interpretation are analytical. The proof has no theorem deriving the geometry or a time coordinate from an unstructured substrate. It also does not show that a finite instrument can isolate a first variation by taking one snapshot of the universe. The result concerns how information can pass from an earlier physical interaction to receivers whose memory begins later.
