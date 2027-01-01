# Can the geometry return to its starting state and leave no trace?

[Energy inequalities in Lean](ClockReturnCost.lean) · [Pressure inversion in Lean](ClockPressure.lean) · [Independent evolution](clock_return_cost.cpp) · Output · [Previous curvature identity](CLOCK_CURVATURE.md)

[An expanding future](CLOCK_RADIATION.md) computes the linearised metric response on a radiation background and connects it to a population of late receivers.

A homogeneous expansion that comes back to its starting size can leave a quantum field excited. Three results below put limits on what such an excursion can hide.

* Holding the field's record density D fixed and positive costs at least a constant times D^(4/3) in final energy density. With no limit on duration or total variation this is the infimum for smooth excursions. Every individual finite excursion costs more.
* Waiting between equal excursions cannot keep their cumulative cost bounded. Stretching the excursions themselves can. An infinite sequence with the same peak expansion on every excursion can have bounded energy density at every exit.
* Replacing a by 1/a preserves all final particle numbers and reverses the pressure correction. An exact open interval of late pressure determines the whole excursion in this model. The distinguishing signal can be tiny.

All three statements concern a **prescribed** metric. Feeding the resulting stress back into Einstein's equations gives a consistency test. An exactly flat static future fails it for any nontrivial excursion if the other late sources satisfy the null energy condition. We do not evolve the geometry self-consistently.

## 1. Which record and which energy?

Use a spatially flat FLRW metric, three spatial dimensions, conformal time t, and ℏ = c = 1. Let a > 0 be smooth and equal to 1 outside [0,T]. Use one free real massless minimally coupled scalar in the incoming Minkowski vacuum, with no resets. Take the infinite-volume density limit and omit the homogeneous mode. Put

    H = log a,     h = H′,     q = h′+h² = a″/a.

The canonical mode v = aφ, with the common 1/√(2k) removed, solves v″ + (k²−q)v = 0 and starts as exp(−ikt). Write its final form as α exp(−ikt) + β exp(ikt). For k > 0 set n = |β|² and c = α conjugate(β). The Wronskian gives |α|² = 1+n.

In these units the [curvature identity, §5](CLOCK_CURVATURE.md) and the vacuum-subtracted stress in the outgoing region give

    D = ∫₀^∞ k² log(1+n) dk / (4π²) = ∫ q² dt / (32π),
    E = ∫₀^∞ k³ n dk / (2π²),
    p(t) = E/3 − Re ∫₀^∞ k³ c(k) exp(−2ikt) dk / (3π²).                (1)

D is the negative log vacuum survival probability per unit volume in the volume limit. It also equals a particular relative entropy density between equal-time Gaussian distributions. It counts neither elapsed time nor independent clocks. E is the final excitation energy per volume, with the same comoving and proper units since a returns to 1. The pure global state can evolve reversibly. No erasure or heat bath is required to obtain E.

To check the stress, before vacuum subtraction use (|v′|²+k²|v|²)/(4k) per mode for density and (|v′|²−k²|v|²/3)/(4k) for isotropic pressure. Subtract k/2 and k/6 respectively. The cross term cancels only in the density. Integrate over d³k/(2π)³. Smooth compact excitation gives rapid ultraviolet decay of β, and §2 controls the infrared. The pressure formula uses minimal coupling and the continuum. Discrete momenta in a finite box need not dephase this way.

## 2. The first-order transfer and its support

Set w = v′−hv. Then w′ = −k²v−hw. With X = (v+iw/k)/2 and Y = (v−iw/k)/2 the equations become

    X′ = −ikX + hY,        Y′ = ikY + hX.
    α(t) = exp(ikt) X,      β(t) = exp(−ikt) Y,
    α′ = h exp(2ikt) β,    β′ = h exp(−2ikt) α.                        (2)

The initial amplitudes are 1,0. Use their final values when the time argument is absent. At k = 0 the continued amplitudes are cosh H(t), sinh H(t), so β(0) = 0 at exit. Changing H to −H leaves α unchanged and negates β. This is a version of [pump-field duality in cosmological perturbations](https://arxiv.org/abs/hep-th/9803018).

Let M = ∫|h| dt. In the ordered expansion of (2) the term of order j in h has absolute mass at most M^j/j!. The even terms of α carry phases exp(2iks) with s = (t₂−t₁) + … + (tⱼ−tⱼ₋₁). The odd terms of β carry exp(−2iks) with s = t₁ + (t₃−t₂) + … + (tⱼ−tⱼ₋₁). In each case 0 ≤ t₁ ≤ … ≤ tⱼ ≤ T and these disjoint lengths sum to at most T. Thus

* |α| ≤ cosh M and |β| ≤ sinh M.
* α and conjugate(β) on the real axis are transforms with phase exp(2iks) of finite real signed measures supported on [0,T]. Their product c has a real signed measure μ supported on [0,2T].

Here μ is a distribution of delays with signs, with no probability interpretation. The time interval, element order, oscillator equations, initial state and homogeneous geometry are given.

## 3. The sharp cost at fixed D

Choose K > 0. At fixed k > 0 the maximum of K k² log(1+n) − k³ n over n ≥ 0 is attained at n = (K/k−1)₊. The tangent inequality log x ≤ x−1 suffices. Call the maximum B(K,k). It vanishes above K, and below K it equals K k² log(K/k) − (K−k)k². Its integral is K⁴/36.

If n ≤ N, put r = 1/(1+N). Clip the maximiser at N. Below Kr this subtracts B(Kr,k)/r from the unrestricted maximum. Its integral therefore falls to K⁴(1−r³)/36. Take r = 0 for the unrestricted calculation. With (1),

    E ≥ 2KD − K⁴(1−r³)/(72π²).

For D > 0 choose K³ = 36π²D/(1−r³), r < 1. This gives

    E ≥ E₀(D)/(1−r³)^(1/3),      E₀(D) = (36π²D)^(4/3)/(24π²).         (3)

For every finite excursion use r = sech² M. This makes the bound strictly stronger than E₀ and approaching E₀ at fixed D forces M → ∞. In addition,

    M⁴ ≤ T³ ∫ h⁴ dt ≤ 32π T³ D,

by Hölder and ∫q² = ∫(h′² + h⁴), since the integrated cubic boundary term vanishes. Approaching the infimum therefore also requires unbounded duration. No claim of optimality at fixed M or T follows from clipping the spectrum.

There is a second duration bound used in the numerical checks. Write Iⱼ = ∫₀^∞ kʲ n dk. The measure for β from §2 has an H¹ density g by Plancherel, since I₀ and I₂ are finite and n is even. It has zero integral by β(0) = 0 and zero endpoint traces by compact support and continuity. The periodic mean-zero Poincaré inequality gives I₂/I₀ = ∥g′∥₂²/(4∥g∥₂²) ≥ π²/T². The factor 4 comes from the Fourier argument 2k. Jensen applied to k² with law n dk/I₀ gives I₃/I₂ ≥ √(I₂/I₀). Using log(1+n) ≤ n now yields E ≥ 2πD/T, also true for a trivial pulse.

**Can the unconstrained optimum really be approached by a geometry?** Yes for this class with T allowed to vary. The argument uses the inverse scattering theorem of [Frayer, Hryniv, Mykytyuk and Perry, Corollary 1.2 and the Schwartz-data argument in §4](https://arxiv.org/pdf/0910.0636). The first-order system for (Y,X) has their off-diagonal potential h and spectral parameter 2k. Its scalar sum solves the Miura equation with q = h′ + h². In the right reflection convention the incoming negative exponential on the left has coefficients α for the incoming wave on the right and β for the outgoing wave there. Normalising by α gives reflection R = β/α. A change of convention for the spectral argument just rescales it. The factorisation −∂²+q = (∂+h)(−∂+h) excludes negative bound states.

1. The desired |R|² is n/(1+n) = (1−|k|/K)₊. Multiply its square root by real even smooth cutoffs in [0,1] supported away from 0 and the two endpoints, approaching 1 in the open bands. Each reflection is smooth, compactly supported and strictly below 1 in supremum. The real inverse theorem and smooth rapidly decreasing data give real Schwartz h. Since R(0) = tanh(∫h) = 0, its primitive H from −∞ is Schwartz too.
2. The resulting D and E converge by domination by the target integrands. For the target, ∫₀ᴷ k² log(K/k) dk = K³/9 and ∫₀ᴷ k³(K/k−1) dk = K⁴/12. This attains (3) at r = 0 in the larger class of unconstrained spectra.
3. For each fixed inverse, truncate H by a smooth cutoff equal to 1 on [−L,L] and 0 outside [−2L,2L], scaled from a fixed function. Then h and q converge in Schwartz norms. At bounded real k, the series (2) converges continuously under L¹ perturbations of h. At large real k the bound |β| ≤ C k⁻³ can be made uniform in L for this fixed inverse. In the [Volterra argument, §2](CLOCK_CURVATURE.md), the bounds on g, g′, g″ use uniform L¹ and supremum norms of q and its first two derivatives. Integrate the formula for g′ twice by parts at exit, where q and q′ vanish. This gives g′ = O(k⁻²), hence |β| = |g′|/(2k). The resulting integrable majorants suffice for D and E. Choose L separately at each cutoff accuracy.
4. Translate each pulse into a positive time interval. Finally a(t) ↦ a(λt) rescales n(k) ↦ n(k/λ), D ↦ λ³D and E ↦ λ⁴E. Choose λ tending to 1 to achieve the prescribed D exactly.

This establishes an infimum over prescribed geometries. It says nothing about the energy required to engineer those geometries.

## 4. What limits an infinite succession of attempts?

Concatenate any finite number of excursions with nonoverlapping interiors and arbitrary intervening static gaps. The curvature integral in (1) adds exactly even though the occupation at each k can interfere constructively or destructively. The field starts in the vacuum only once.

If each excursion contributes at least δ > 0 to D then the Nth exit costs at least E₀(Nδ), proportional to N^(4/3). This bound is on the energy density present at that exit. It does not add up the energy at several exits. A common ceiling on E rules out endlessly repeating such pulses. Increasing only the gaps makes no difference to the lower bound.

For the converse construction let a single fixed pulse be stretched in duration by Rʲ on occurrence j = 0,1,… with R > 1. Its maximum and minimum scale factors stay exactly the same. Each isolated pulse contributes D₁ R^(−3j), and its off-diagonal coefficient has magnitude bⱼ(k) = |β₁(Rʲ k)| up to a phase. Thus after N pulses

    D_N = D₁ (1−R^(−3N))/(1−R⁻³).

There is also a uniform energy bound, which does **not** follow from an upper bound on D alone. Let x,y denote the magnitudes of the accumulated β,α before the next pulse. Transfer composition gives

    x_new ≤ √(1+bⱼ²) x + bⱼ y ≤ x + bⱼ (x+y),
    x_new + y_new ≤ exp(asinh bⱼ) (x+y).

The initial x+y is 1. Since asinh bⱼ ≤ M, take the weighted L² norm with measure k³ dk/(2π²) in the first inequality. With Fⱼ = √E after j pulses,

    Fⱼ₊₁ ≤ Fⱼ + √E₁ (exp(M)/R²)ʲ.

When R² > exp(M), summation gives E_N ≤ E₁/(1−exp(M)/R²)², irrespective of the gaps and interference phases.

In fact any fixed R > 1 suffices, with a less explicit constant. The single-pulse β₁ is O(k) at zero by (2) and the return condition, and O(1/k) or better at infinity. In fixed pulse units, bound |β₁(k)| by C min(k,1/k). Split the geometric sequence kRʲ at 1. Its two sums give ∑ bⱼ(k) ≤ 2CR/(R−1) uniformly in k. Thus x+y stays below exp(2CR/(R−1)), and the L² estimate now uses the summable weights R^(−2j) times that common constant.

This concerns the sequence of finite exits. It supplies no final flat slice after infinitely many pulses, and gives no estimate on the stress during a pulse. Infinitely many changes at full peak amplitude can carry a finite cumulative D. An infinite count alone therefore cannot decide whether a threshold in D is crossed. This distinction parallels the [accessible opportunity calculation](CLOCK_OVERLAP.md#is-an-onset-guaranteed). Equating D to a clock nucleation intensity would require a new physical assumption.

## 5. Recovering the excursion from pressure

For t > 2T, (1) and the compact measure in §2 give

    p(t) = E/3 − (1/(8π²)) ∫[0,2T] (t−s)⁻⁴ dμ(s).                    (4)

Insert exp(−εk), ε > 0, in the interference integral and exchange the integrals. The k integral is 6/(ε+2i(t−s))⁴. In the limit ε ↓ 0 its real part is 3/(8(t−s)⁴), uniformly on the support. The original mode integral converges absolutely for smooth pulses. The restriction t > 2T makes the argument independent of any singular kernel at contact.

**Uniqueness from an arbitrarily short open window.** Fix a common clock calibration, a known upper support bound T and the initial vacuum. Suppose two records p agree on any open interval beyond 2T. Write the difference of their delay measures as the difference of two finite positive measures. Their fourth-order transforms must differ by a constant there. Differentiate repeatedly at any interior t₀. For every integer j ≥ 0 the two measures give identical integrals of

    (t₀−s)^(−5−j).

The coordinate Y = 1/(t₀−s) separates points on [0,2T]. Polynomials in Y approximate every continuous function there by Stone–Weierstrass. The weight Y⁵ is strictly positive with continuous inverse, so the two positive measures coincide. The unknown constant is zero. This is the content of [window_unique](ClockPressure.lean), including differentiation under the integral. No measurement at infinite time is needed in this exact-data model.

Equal μ gives equal c on the entire real axis. Now

    |c|² = n(1+n),        R = β/α = conjugate(c)/(1+n).

Nonnegative n is determined uniquely. The real inverse theorem in §3 then determines h and hence a with its fixed past normalisation. This uses a strong prior on the matter, initial state and geometry. Add an unknown time-dependent pressure source to the readout and the recovery claim no longer follows.

**The leading signal has a sign.** Write B = ∫₀ᵀ sinh(2H(u)) du. At k = 0 the (X,Y) transfer up to u is the real matrix with diagonal cosh H(u) and off-diagonal sinh H(u). At T this matrix is the identity. Differentiate the transfer in k by variation of constants. Insert diag(−i,i) between the inverse matrix at u and the matrix at u. Its lower left entry is i sinh(2H(u)). Since Y(T,0) = 0 the final phase in β adds no derivative. Thus β′(0) = iB, where the prime here denotes a k derivative. It follows that

    μ([0,2T]) = c(0) = 0,        2i ∫ s dμ(s) = c′(0) = −iB.

Expand (4) at large t to obtain

    p(t) − E/3 = B/(4π² t⁵) + O(t⁻⁶).                                 (5)

An excursion entirely above 1 has B > 0 unless trivial. Its reciprocal has B < 0. The two have identical E, D and n at every k, while p−E/3 changes sign at every t by (2). If both expansion and contraction occur, B can cancel. The open-window uniqueness result still applies.

**Sensitivity.** Even at fixed peak departure there is no uniform stability in the unrestricted class. Compare a(λt) and 1/a(λt) as λ → ∞. The supremum difference of the scale factors is unchanged. Their pressure difference at t is λ⁴ times the original difference at λt, hence O(1/λ) uniformly on any fixed late window bounded away from 0. Both energy densities grow like λ⁴. This example does not settle stability under a fixed energy cap. A continuous pressure trace known to infinite accuracy is a much richer input than one finite reading.

## 6. A test of gravitational consistency

For a smooth compact excursion, D > 0 unless q ≡ 0, which would make a affine and therefore identically 1. Equation (3) gives E > 0. From (4), p → E/3.

For an exactly static flat future the Einstein tensor vanishes. Local curvature counterterms vanish there too. Include any constant vacuum shift in Λ, expressed here in density units. If u and pₒ are the other sources' energy density and isotropic pressure, the two required equations are

    E + u + Λ = 0,             p + pₒ − Λ = 0.

They require u+pₒ → −4E/3. Ordinary late matter satisfying u+pₒ ≥ 0 cannot do this. A choice of Λ cannot help, since it drops out of the sum. This fixed-background contradiction is independent of the detailed pressure oscillations. The stress normalisation and use of the semiclassical equation follow the general setting discussed by [Hollands and Wald](https://arxiv.org/abs/1401.2026).

We have excluded one proposed ending under stated matter assumptions. The argument does not show continued expansion, provide a self-consistent solution inside the pulse, quantise the metric, select an arrow or derive a Big Bang. A conformally coupled massless spectator in the conformal vacuum would give no such outgoing particle record on this background. The choice of matter coupling is essential.

## 7. Checks and relation to the clock question

[ClockReturnCost.lean](ClockReturnCost.lean) proves the integrated spectral inequality including the capped correction, the optimised density inequality at the specified scale, the bounded-budget contradiction given a positive increment, the scalar transfer and summation estimates, and the late stress contradiction given decay and the two flat equations. [ClockPressure.lean](ClockPressure.lean) proves the full uniqueness of the compact measure from (4) up to an unknown additive constant, the canonical momentum derivative and the algebraic reflection implication. The field quantisation, curvature trace identity in full generality, transfer support, inverse scattering, physical sharpness, stress formula, dilation arguments and Einstein interpretation are analytical steps outside these Lean proofs.

The [C++ check](clock_return_cost.cpp) evolves v,v′ for a = exp(A[4t(1−t)]¹²) on [0,1], extended by 1. This numerical example has eleven matched derivatives at each join. It also integrates the first-order pair independently at imaginary k. The real Laplace representation of (4) uses α(−iκ)β(iκ) exp(−2κt) in the pressure integral over κ > 0. It follows by integrating exp(−2κ(t−s)) against the delay measure. No fitted late coefficient enters this comparison.

| Quantity | A = 0.4 | A = −0.4 |
|---|---:|---:|
| D | 2.20473643 | 2.20473643 |
| E | 36.74170869 | 36.74170869 |
| Unrestricted floor | 30.48603270 | 30.48603270 |
| Floor using M | 32.50139334 | 32.50139334 |
| p(2.25) − E/3 | +0.000280915 | −0.000280916 |
| 4π² t⁵ (p−E/3) at t = 512 | +0.212298 | −0.212298 |
| Predicted limit B | +0.211325 | −0.211325 |

With A = 0.4 and a flat gap of 1, all runs retain the full complex state between pulses. The output includes coarser and finer quadratures. The four-pulse stretched run required finer momentum spacing because the phases vary more rapidly with k. These are floating-point checks, with no certified numerical error intervals.

| Durations | D at last exit / D₁ | E at last exit |
|---|---:|---:|
| 1 | 1 | 36.74171 |
| 1, 1, 1, 1 | 4.00000001 | 442.81423 |
| 1, 2, 4, 8 | 1.142578125 | 41.06578 |

The infinite doubling schedule has D_N/D₁ → 8/7 and E_N ≤ 186.702 by the explicit bound. The upper bound is conservative. The numerical checks do not establish convergence of the actual energies.

For the origin question, [Clock Seed](CLOCK_SEED.md) distinguishes occurrence, recruitment and transmission. Under stationarity on a two-sided history, the probability of a unique first success is zero, even if individual episodes have beginnings. Here we ask a different question. How much of a **specified** sequence of changes survives when the geometry repeatedly looks blank? The answer depends on how each excursion is realised. The distinction between inserting longer pauses and slowing the changes themselves survives even when the field evolves unitarily throughout. Neither calculation supplies a probability measure on a pre-geometric substrate.
