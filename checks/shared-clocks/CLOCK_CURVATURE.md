# A curvature integral in a single quantum field distribution

[Lean example](ClockCurvature.lean) · [Independent mode evolution](clock_curvature.cpp) · Results · [Signal and expansion ambiguity](CLOCK_OVERLAP.md)

[Energy and pressure after a return](CLOCK_RETURN_COST.md) asks how much energy this record requires, whether pressure distinguishes reciprocal pulses and whether Einstein’s equations allow an exactly flat future.

A spatially flat universe expands and then contracts to its original size. A local inspection of its final metric cannot tell whether this happened. In the model below, the probability law of a free quantum field on that final slice retains a quantitative record of the excursion. Individual mode variances oscillate afterwards. A particular integral over them stays fixed.

Take a real massless minimally coupled test field prepared in the vacuum of a static past. In three spatial dimensions, compare the free reference Gaussian field-amplitude distribution with the actual one on a single slice, in that order. The relative entropy **per unit comoving volume**, in nats, obeys

    D(η) = (1/1152π) ∫_{−∞}^η a(s)⁴ ℛ(s)² ds.                         (1)

Here ℛ is the spacetime Ricci scalar and η is conformal time. This compares classical probability distributions of commuting equal-time field amplitudes. It is distinct from quantum relative entropy of the two pure states, von Neumann entropy, thermodynamic entropy production and heat. The complete field evolution remains reversible. Reversing the comparison changes the answer.

The general result below is an analytical argument. Lean proves (1) outright for the explicit family in §6, including the mode calculation and both improper integrals. The full contour argument is outside Lean.

## 1. The setup and what would break the argument

Take ds² = a²(−dη² + d𝐱²). For the general argument assume a smooth strictly positive scale factor, constant sufficiently far in the past. Work up to any finite regular observation slice. There need be no static future. Use a comoving Cartesian chart held fixed throughout. The wave equation in d spatial dimensions comes from the quadratic action with kinetic and gradient factor a^(d−1). Set

    B = a^((d−1)/2),      v = B φ,      q = B″/B.

Each Fourier mode satisfies v″ + (k²−q)v = 0. The positive frequency initial mode is exp(−ikη)/√(2k). In three spatial dimensions B = a and ℛ = 6a″/a³ in our sign convention. We omit the homogeneous mode, which has zero weight in the density. There is no Poisson source driving this field.

Put x = −η, so positive x points to the past. Translate the origin to put the observation at x = 0. Derivatives in x and η have opposite signs at first order and the same sign at second order. Write f(k,x) for the solution normalised to exp(ikx) in the static past. Define

    P(k,x) = |f(k,x)|²,      G(P) = log P + 1/P − 1.

P is the variance divided by the free canonical variance 1/(2k). For φ itself, use the same instantaneous conversion by B in both laws. In a periodic box one nonzero pair of opposite momenta gives two real Gaussian coordinates. Each contributes G(P)/2 to the relative entropy from the free law to the evolved one. Taking the volume limit at finite cutoff, then removing the cutoff, gives

    D_d = |S^(d−1)|/[2(2π)^d] ∫₀^∞ k^(d−1) G(P) dk.
    D₃  = 1/(4π²) ∫₀^∞ k² G(P) dk.                                     (2)

This normalisation counts each real degree of freedom once. The expression is a density. No finite information about an infinite spatial volume is asserted.

A conformally coupled massless scalar in the conformal vacuum would have free rescaled modes and zero gap. A different initial squeezed state can change the answer even in flat space. These are genuine controls. The wave equation and the preparation select which geometry can be recovered.

## 2. A local sum rule

Use m = f_x/f and s = m−ik. For each fixed real x, take complex k in the closed upper half-plane. The Jost solution on this half-line is obtained by propagation from a finite point in the constant past. It is entire in k. Three facts matter.

1. **No poles of m.** On every tail [x,∞) with Dirichlet endpoint the operator −∂²+q is nonnegative. For h=B_x/B, q=h′+h² and its quadratic form on test functions vanishing at the endpoint is ∫|u′−hu|², by integration by parts. A zero of f(k,x) for Im k > 0 would give a decaying Dirichlet eigenfunction at k², either nonreal or negative. On the real axis at k ≠ 0 the Wronskian excludes zeros. At k=0 one has f(0,x)=B(x)/B_past > 0.
2. **Flux.** For real positive k the conserved Wronskian gives Im m = k/P. Also P_x = 2P Re m. Therefore

       ∂_x G(P) = 2 Re m (1−1/P) = −Im(s²)/k.                          (3)

3. **High frequencies.** Uniformly on the closed upper half-plane as |k| tends to infinity,

       s(k,x) = q(x)/(2ik) + O(|k|⁻²).

   For a proof set g = exp(−ikx) f and integrate back from a static point X. One obtains

       g(x) = 1 + ∫[x,X] [exp(2ik(u−x))−1] q(u)g(u)/(2ik) du,
       g′(x) = −∫[x,X] exp(2ik(u−x)) q(u)g(u) du,

   where the upper endpoint X is fixed in the past. The exponential has modulus at most one. Volterra iteration gives g = 1+O(1/k) and g′ bounded. One integration by parts in the second formula gives g′ = O(1/k). The equation g″ = qg−2ikg′ now bounds g″, so integrating by parts a second time gives g′ = qg/(2ik)+O(|k|⁻²). All estimates are uniform for x in a compact interval. One further iteration gives s = q/(2ik)−q′/(2ik)²+O(|k|⁻³). In particular on the positive real axis

       P = 1 + q/(2k²) + O(k⁻³),         G(P) = q²/(8k⁴) + O(k⁻⁵).

   For the stated cubic remainder in P, one can obtain s to order k⁻³ directly by first inserting g′ = qg/(2ik)+O(k⁻²) into g″, which gives g″ = O(k⁻¹) and hence bounded g‴. Then integrate the g′ formula three times and divide by g.

Integrate k s(k,x)² on a large upper semicircle. The arc contributes −iπ q(x)²/4 in the limit. On the real diameter s(−k,x) is the conjugate of s(k,x), so

    2i ∫₀^∞ k Im(s²) dk = iπ q(x)²/4.

The leading term of s² on real k is real. Thus k Im(s²) = O(k⁻²) and the displayed integral is absolutely convergent, uniformly on compact x intervals. Near k=0 the nonzero f(0,x) keeps (3) regular. We can integrate (3) between slices and exchange integrals. Combining with (2) gives

    ∂_x ∫₀^∞ k² G(P) dk = −π q(x)²/8,
    dD₃/dη = q²/(32π) = a⁴ ℛ²/(1152π).                               (4)

D vanishes in the static past. This proves (1). The result is local in the *change of the integrated distribution*. Estimating it from a finite band is a separate problem. For a fixed active endpoint the omitted tail in the unnormalised radial integral is q²/(8K)+O(K⁻²) above cutoff K.

## 3. Why the spatial dimension matters

Keep this precise observable, counting measure on modes, minimal coupling and no high-frequency subtraction. The angular area factor is positive and independent of k. The radial weight k^(d−1) decides which contour integral enters.

* In one spatial dimension B = 1. The minimally coupled massless model has no rescaled potential. With an infrared regulator the two field laws coincide, so the gap is zero.
* In two dimensions (3) requires the integral of s² alone. Rotate through the first quadrant. The arc vanishes since s² = O(k⁻²), and s(iκ,x) is real. Thus the forward derivative of the radial integral is ∫₀^∞ s(iκ,x)² dκ. It depends on the history. For instance, after a nontrivial smooth excursion returning to a constant B, this integral is still strictly positive. If it vanished, m(iκ) would be the free value −κ for all κ>0. Half-line inverse uniqueness would force q to vanish on the entire past tail.
* In three dimensions the additional power of k leaves exactly the local arc contribution in (4). Once q vanishes, the total stops changing even if the modes continue oscillating.
* In four spatial dimensions the endpoint term q²/(8k⁴) gives a logarithmic divergence whenever q ≠ 0 at observation. Higher dimensions have a power divergence. A final static interval, a cutoff, smoothing or a new subtraction can change this conclusion.

Consequently **three is the unique positive integer spatial dimension in this comparison with a finite, nontrivial, purely local growth law for all smooth histories in the class**. The claim concerns one specified information functional. It does not establish that dynamics select that functional or that other spatial dimensions cannot support physics.

## 4. Distinguishing expansion from signal production

[Clock Overlap](CLOCK_OVERLAP.md) recovers w = Γ a⁴ from ideal joint phase statistics, which alone allow a ↦ ga, Γ ↦ Γ/g⁴. For the wave above, a single exact full spectrum determines more than the one number D₃.

At the observation point the imaginary part of m on the real axis is k/P. Equal spectra imply two logarithmic derivatives with equal imaginary parts there. Their difference is analytic above the real line, continuous to it and O(1/k) uniformly at infinity. Reflect its real boundary values to the lower half-plane. The resulting bounded entire function vanishes. Thus the Weyl functions agree. By [Borg–Marchenko uniqueness](https://arxiv.org/abs/math/9906118), the past half-line potentials agree. The positive solution constant sufficiently far in the past is unique up to normalisation. In three dimensions this recovers a/a_past. Combining it with w separates the relative histories of a and Γ in the same calibrated chart. The constant scale still requires a physical standard.

There is also a direct signed diagnostic, which complements the square in (4). Cauchy's formula for s at zero, or the upper half-plane contour of s/k with a small semicircle removed, gives

    a_η/a = (2/π) ∫₀^∞ (1 − 1/P) dk.                                   (5)

Indeed s(0)=B_x/B, the small clockwise arc contributes −iπs(0), and the imaginary part on the positive axis is k(1/P−1). The sign changes on passing from x to η. Formula (5) gives the conformal Hubble parameter. Dividing by a gives the proper Hubble parameter.

The two records can be imposed on the same test background without identifying the Poisson signals with the field quanta. Absolute comoving distance calibration, preparation of the field and knowledge of its coupling are inputs. Without the preparation assumption one can arrange the same final Gaussian law by evolving a suitable initial state on another geometry. This is an identifiability result, with no stability guarantee for noisy spectral inversion.

## 5. What survives a return to flat space?

Suppose a is also constant after the excursion. There is a free outgoing basis. Write the normalised mode there as α exp(−ikη) + β exp(ikη), with |α|²−|β|² = 1, and n = |β|². At fixed k the variance is

    P = |α + β exp(2ikη)|².

Its phase averages satisfy ⟨log P⟩ = log(1+n) and ⟨1/P⟩ = 1. For the first, expand log(1+z) with |z| = |β/α| < 1 and take the real part. For the second use the squared geometric series and the Wronskian. Equation (4) has already shown that the integral in (2) stays constant throughout the flat future. Average over longer and longer future intervals. The change of order with the mode integral is justified here. At k=0 the zero-energy solution is constant on both static ends, so f_x at the exit is O(k) by analyticity, and α and β are bounded there. At high k, s = O(k⁻²) at a flat endpoint gives β = O(k⁻³). These bounds and |α|−|β| = 1/(|α|+|β|) bound G uniformly by an integrable radial envelope after multiplication by k². Therefore

    D₃ = (1/4π²) ∫₀^∞ k² log(1+nₖ) dk
       = lim [−log Pr(no outgoing particles)] / comoving volume.       (6)

The probability statement uses a periodic box, excludes the zero mode and then takes the volume limit. For a real Gaussian free field, each independent opposite-momentum pair is a two-mode squeezed vacuum. Its probabilities for equal occupations form a geometric law with ratio |β/α|² and vacuum weight 1/|α|². Counting one representative per pair gives (6). This is a vacuum survival exponent. Replacing log(1+n) by the mean particle count n is generally wrong. Equality of the integrated quantities holds without equality mode by mode.

A smooth nonconstant excursion joining constant scale factors must have positive ∫q². It cannot return **every** mode to the original vacuum via further changes of the scale factor in this class. Reversing the field state, changing its coupling or engineering a different initial state are different operations. A finite set of modes may agree perfectly. Neither (1) nor (6) implies a thermodynamic arrow for the whole universe.

There is important prior work. [Killip and Simon](https://arxiv.org/abs/math/0608767) discuss scattering sum rules including the step-by-step Faddeev–Zhabat identity. [Dobado and Maroto](https://arxiv.org/abs/gr-qc/9803076) compare curvature-based effective-action calculations and Bogoliubov calculations of particle production. Cosmological inversion from spectra is established in the literature, including [Habib, Heitmann and Jungman](https://arxiv.org/abs/astro-ph/0409599), [Mastache, Zago and Kosowsky](https://arxiv.org/abs/1611.03957) and [Mastache and Hurtado](https://arxiv.org/abs/2606.06900). The question studied here is how the **equal-time, single-quadrature Gaussian comparison at a regular slice**, including a slice during the expansion, relates to the curvature integral and the independent phase record. The references motivate and contextualise the calculation. No priority claim is made.

## 6. An explicit family with a checked identity

Use b > 0, |c| < 1 and x ≥ 0. Set

    A(x) = b [1+c exp(−2bx)]/[1−c exp(−2bx)].

Take the scale factor a = A in these units. It approaches b exponentially in the past. This family approaches its static limit without reaching it at a finite point when c ≠ 0. We verify it independently of the compact-tail argument.

    A′ = b² − A²,      q = A″/A = 2(A²−b²),
    f(k,x) = exp(ikx) (ik−A(x))/(ik−b),
    P(k,0) = (k²+A(0)²)/(k²+b²).

Positive c gives expansion toward the observation slice, negative c contraction. For u = A(0) the two integrals evaluate to

    ∫₀^∞ k² G(P) dk     = (π/6) (u³−3ub²+2b³),
    ∫₀^∞ A⁴ ℛ² dx       = 48 (u³−3ub²+2b³).

The common polynomial is (u−b)²(u+2b). The result vanishes exactly in the static member. As one calibration, b = 1, c = 1/3 gives u = 2, D₃ = 1/(6π) and final conformal Hubble parameter 3/2.

[ClockCurvature.lean](ClockCurvature.lean) proves the positivity and first two derivatives of the scale factor on the required domains, the mode and velocity equations, the past normalisation of the mode envelope, the observed squared modulus, the integrals and their equality. The theorem **mode_identity** evaluates the momentum integral from the explicit mode. It uses a primitive containing arctangents, controls the logarithmic remainder by 0 ≤ G(P) ≤ (P−1)²/P and takes the infinite limit. The Ricci expression in the code is defined from q and A. The reduction from the FLRW metric, the free-field quantisation and the Gaussian information interpretation are analytical inputs. The proof file also checks the real-axis algebra in (3).

## 7. Independent numerical tests

[The C++ program](clock_curvature.cpp) starts from unscaled canonical plane-wave data (1,−ik), propagates with a fourth-order commutator-free product of two constant-potential transfers per step, and integrates the resulting spectra by Simpson quadrature to k = 256. Run with g++ -std=c++17 -O3 -Wall -Wextra -Werror and assertions enabled. The four histories use conformal parameter u from 0 to 1, with a = 1 in the past.

* Active histories have log a = amplitude × u⁶, observed at u = 1. Their tails are nonzero. The program prints raw results and the leading tail corrections q(1)²/(8K) for (2)'s radial integral and q(1)/(2K) for (5)'s integral.
* Return histories have log a = amplitude × [4u(1−u)]⁶, then stay at a = 1. The matching across the joins has five continuous derivatives. It is sufficient for the integrations by parts above. These histories have no endpoint correction at leading order.

For a direct comparison, the columns labelled D3 and persistence in the results are scaled by 32π to give the units of ∫q². The H column refers to conformal expansion. D2 is the raw integral ∫k G(P) dk at the **same potential**, which corresponds to scale factor a² in two spatial dimensions. The forward comparison uses P−1−log P in place of G.

| Return amplitude | Geometry ∫q² | Field at exit | Field 0.75 later | Vacuum survival exponent |
|---|---:|---:|---:|---:|
| 0.40 | 85.58572917 | 85.58572917 | 85.58572917 | 85.58572917 |
| −0.68 | 261.3355693 | 261.3355693 | 261.3355692 | 261.3355693 |

These are rounded numerical values at 1,280 steps and 64 subintervals per unit k. The more strongly squeezed case exposes a resolution problem. At just 16 subintervals per unit k its late spectral integral gives 261.309 instead of 261.336. Both the two-dimensional control and the reversed comparison change during the subsequent flat interval. A numerical cutoff cannot prove the infinite-band identity.

## 8. Scope for the physics programme

Equation (4) ties a probability law of a quantum test field to classical background curvature. It provides a candidate accumulated geometric record in this restricted setting. It can pause during nontrivial expansion with ℛ = 0. The sign of expansion requires further information such as (5). The result says nothing about arbitrary Weyl curvature, horizon entropy or gravitational radiation on a general manifold. It assumes a preferred vacuum and a causal metric, ignores backreaction and does not show why this particular comparison should govern registration. A self-consistent gravitational model must supply the stress tensor and confront those assumptions separately.
