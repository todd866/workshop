# Can one field renew a clock signal reversibly?

[Lean](ClockRenewal.lean) · [Canonical circuit check](clock_renewal.py) · Output · [Direct readings](CLOCK_TIMELIKE.md) · [Retention in an expanding patch](CLOCK_COMMON_PAST.md)

[Nonlinear feedback](CLOCK_SATURATION.md) gives a matching N log N cost in summed expected output pointer energy for this class of relays. That resource differs from the linear signal gain analysed here.

**Yes in a specified linear relay, with an amplification cost.** One scalar field and a succession of fresh quantum pointers suffice. Each pointer records an arrival and drives a pulse back into the field. With the same gain at every station the records can eventually alternate in sign forever, with their phase biased by an initial pulse. The evolution of every finite circuit is unitary. No intermediate observation or erasure is needed.

The relay assumes timelike order, a prepared medium, controlled couplings and a supply of pointers. It generates an alternating phase within that order. It does not generate the order itself. The two notions of permanence also differ. The model preserves a noisy convention. It does not preserve the exact result of the first reading in every run.

## 1. Field and apparatus

Keep the matter-era assumptions from [Clock Timelike](CLOCK_TIMELIKE.md). Use c = ℏ = 1. In 3+1 spatially flat FLRW with a(η) = Aη², the strictly timelike commutator of a free massless minimally coupled scalar factorizes. See [Blasco et al., Eqs. 6 and 9](https://arxiv.org/pdf/1501.01650#page=3). After normalization, every earlier and later pair U,V in the following list has [U,V] = iI,

    G, X₀, B₀, X₁, B₁, ...

G is the initial source, X receives, B broadcasts. These are interaction-picture field operators. All points of each earlier support must lie strictly in the timelike past of all points in each later support. There is no inverse-distance factor in the tail. If the tail vanishes, as for conformal coupling in this setting, the mechanism fails.

Take a smooth spatial profile of unit integral in comoving volume and a smooth proper-time coupling χ(η/R) with ∫ χ(u) du/u = √(4π). The factor a in dτ cancels in the tail. Successive windows with scale R = R₀ λʲ, λ > 3, can place X in (R, 3R/2) and B in (2R, 5R/2). Choose R₀ large enough for the comoving sizes and positions in a bounded patch. The two parts of a station must be close enough for its own pointer to participate in both. The receiver schedule is supplied. Evenly spaced rounds on this log scale take progressively longer in proper time, which is proportional to η³. No finite-time accumulation of steps occurs.

Give each station a canonical pair [Qⱼ,Pⱼ] = iI in its ground state with both variances 1/2, independent across stations and initially independent of the field. Take all gates in the interaction picture, with the pointer axes transported as specified. First apply exp(i s G). Then at each successive station apply

    receive      exp(−i Pⱼ Xⱼ),
    broadcast    exp( i gⱼ Qⱼ Bⱼ).

The gates are reversible shears. For a smooth time-ordered realization with a fixed pointer quadrature, the scalar field commutator also produces a pointer-only quadratic phase. We assume its compensation at each gate. Finite smearing over a station and compensation are apparatus assumptions. The pulses are not passive detectors and we have no autonomous local Hamiltonian for their scheduling. For related single-generator field interactions see [Tjoa](https://arxiv.org/abs/2207.01141).

## 2. A clock from a reversible interaction

Write Dⱼ for the shift already added to every still-future field observable before station j. Conjugation gives

    D₀ = s,
    Yⱼ = Xⱼ + Qⱼ + Dⱼ,
    Dⱼ₊₁ = Dⱼ − Pⱼ + gⱼ Yⱼ.

Here Yⱼ is the recorded position, unchanged by the broadcast at its own station. Receipt writes the field into the pointer while adding −Pⱼ to every future field observable. The broadcast adds gⱼYⱼ. In the commutator of the record with a future field the incoming iI cancels [Qⱼ,−Pⱼ]. The same shift on two future fields preserves their mutual commutator. Induction gives the displayed equations. The Yⱼ commute, so their finite joint distributions are consistent under addition of later stations. In contrast Xⱼ and Pⱼ,Qⱼ cannot all be treated as commuting random inputs.

Set rⱼ = 1+gⱼ and b₀ = 1, bⱼ₊₁ = rⱼ bⱼ. The transfer of the initial displacement is exactly bⱼ. Subtracting successive outputs eliminates all the old shifts,

    Yⱼ₊₁ − rⱼYⱼ = Xⱼ₊₁ − Xⱼ + Qⱼ₊₁ − Qⱼ − Pⱼ.                (1)

For the constant rule g = −3, r = −2. The sign alternation then comes from a fixed negative gain. There is no instruction to flip the readout on odd rounds. With no pulse the preparation is symmetric between the two phases.

For a centred Gaussian field assume Σⱼ 2⁻ʲ sd(Xⱼ) < ∞. By (1), the expected sum of absolute increments of Yⱼ/(−2)ʲ is finite. Indeed each joint increment has a mean absolute value bounded by its root mean square, and the triangle inequality bounds the latter by the sum of the individual standard deviations divided by 2ʲ⁺¹. This also gives convergence in mean square. Thus the normalized records converge almost surely to a Gaussian L with mean s. The input pointers alone contribute limiting variance

    (g²+1)/(2(r²−1)) = 5/3.

In particular L has no atom at zero. Almost surely, after some random finite station every successive sign flips, and the phase is sign L. For source settings ±s of equal prior probability, s > 0, the eventual phase gives success probability Φ(s/sd(L)), with Φ the standard normal cumulative distribution. The same limit holds for the individual sign test with known station parity. This is agreement in an ordered sequence. It supplies neither an absolute epoch nor a reading of elapsed duration from one sign.

## 3. Is the noise assumption compatible with the actual field?

Here is one preparation on the supplied dust background. Use units in which the reference wave number is 1. For the rescaled field aφ the mode equation is v″+(k²−2/η²)v = 0. Direct substitution gives a normalized mode

    v = (1−i/(kη)) exp(−ikη)/√(2k).

The unmodified prescription has an infrared divergence for tail-sensitive smearings. Replace v by L(k) Re v + i Im v/L(k), where L(k) = 1 + max(0,log(1/k)). This real linear change preserves the Wronskian, changes no high-frequency modes and defines an infrared-finite Gaussian covariance on compact smearings away from η = 0. It does not cut the commutator. No preferred vacuum is asserted.

For the receiving profiles in §1, put x = kR and define

    F(x) + i J(x) = ∫ χ(u) (1−i/(xu)) exp(−ixu) du.

The spatial Fourier profile is bounded. After dτ = a dη cancels the rescaling, the variance is bounded by a fixed multiple of

    ∫₀^∞ x [L(x/R)² F(x)² + J(x)²/L(x/R)²] dx.

At x ≤ 1 the cancellation in cos(xu)−sin(xu)/(xu) gives F = O(x²), while J = O(1/x). The J contribution there is bounded by a constant times ∫₀¹ dx/[x(1+log(R/x))²] = 1/(1+log R) for R ≥ 1. The F contribution is O((1+log R)²). Above one, smooth compact support away from zero gives decay faster than any power by integration by parts. Consequently sd(Xⱼ) = O(1+j) on the geometric schedule. The alternating-phase conclusion therefore has a continuum field example. Its variance is not given by the numerical example below.

## 4. The cost that cannot be removed by altering linear gains

Consider arbitrary predetermined gains with bⱼ nonzero. If b ever vanishes, later records have lost the signal. Define aⱼ = 1/bⱼ. Expansion of (1) gives

    Yₙ/bₙ = s + aₙ(Xₙ+Qₙ)
             + Σ_{j<n} [(aⱼ−aⱼ₊₁)(Xⱼ+Qⱼ) − aⱼ₊₁Pⱼ].

With independent ground-state pointers, the normalized variance Vₙ is at least half of Σ_{j=1}ⁿ aⱼ² just from the momentum terms. This requires no independence between field windows. In the Gaussian model, keeping the individual position readouts of ±s distinguishable by a fixed positive advantage over chance is equivalent to a uniform bound Vₙ ≤ V. The sign threshold is optimal for their equal-variance normal laws. This statement concerns position readouts. Other joint protocols may behave differently.

For N readings, by Cauchy–Schwarz,

    Σ_{j<N} bⱼ² ≥ N²/(1+2V).

A single schedule that works for all N satisfies the stronger limit

    (Σ_{j<N} bⱼ²)/N² → ∞.

Indeed Σ aⱼ² must converge. Apply Cauchy–Schwarz just on [m,N) and make the tail beyond m as small as desired before taking N large. The proof does not require monotone gains.

For a fixed-frequency pointer with Hamiltonian (Q²+P²)/2 in oscillator units, the mean energy of each recorded pointer is at least s² bⱼ²/2 from the squared mean displacement alone. Retaining these outputs in that hardware therefore requires unbounded energy. The bound concerns stored energy. It is neither an erasure cost nor a bound on net work after recovery. A nonlinear saturating relay, altered pointer preparation, recurrent reuse or a different energy spectrum changes the model. The number of field species stays one while the number of auxiliary pointer modes grows. No bound on metric backreaction follows.

## 5. An exactly calculable preparation on the window algebra

The following is a second example. It realizes the ordered commutators for arbitrary finite prefixes with mutually consistent moments. It makes no assertion of a globally regular extension of this particular covariance on all continuum field observables.

Use independent vacuum canonical pairs (q★,p★), (qⱼ,pⱼ) and auxiliary pairs with position hⱼ. On this algebra set

    G = −p★,       Xⱼ = q★ + qⱼ + Σ_{i<j} pᵢ,       Bⱼ = Xⱼ + pⱼ + hⱼ.

Each earlier-first bracket divided by i is one. The new canonical coordinates label modes of the restricted algebra. They do not introduce new scalar species. The receiver pointers Q,P remain separate. With Uⱼ = qⱼ+Qⱼ and Wⱼ = pⱼ−Pⱼ, all the U,W commute and are independent centred unit Gaussians. Consequently

    Yₙ/bₙ = s + q★ + aₙ Uₙ + Σ_{j<n} [(aⱼ−aⱼ₊₁)Uⱼ + aⱼ₊₁ Wⱼ],
    Vₙ = 1/2 + aₙ² + Σ_{j<n} [(aⱼ−aⱼ₊₁)² + aⱼ₊₁²].

Thus bounded normalized noise is **equivalent** to Σ aⱼ² < ∞ here. For a preselected finite horizon N, take b₀=1 and bⱼ=(−1)ʲ√N for 1 ≤ j < N. The inverse-square sum is below two and the squared gain sum is 1+N(N−1). This meets the quadratic order with a horizon-dependent rule. For an infinite schedule try bⱼ=(−1)ʲ√(j+1) [1+log(j+1)]ᵖ. The inverse-square sum converges precisely for p > 1/2 by the integral test. These examples explain why a finite-horizon result cannot be promoted unchanged to an indefinite one.

For the same fixed g = −3 at every station the exact noise is

    Vₙ = 23/6 − (7/3) 4⁻ⁿ.

With s = ±2 this gives limiting success 0.846493051. The first reading is more accurate. The receivers increasingly share the same error. Repetition supplies no independent copy of the original signal.

| Station | Correct sign after accounting for parity | Var(Y)/2 in oscillator units |
|---:|---:|---:|
| 0 | 94.88% | 0.75 |
| 4 | 84.68% | 489.5 |
| 8 | 84.65% | 125,609.5 |
| 15 | 84.65% | 2,058,005,161.5 |

The fixed gain is intentionally costly. The growth is exponential in the number of rounds. The rounds themselves take progressively longer in cosmic time. In the control r = −1 the response flips with constant magnitude but Vₙ = 3/2+5n. Sign discrimination falls to chance.

## Verification and limits

[ClockRenewal.lean](ClockRenewal.lean) checks the bookkeeping inverse, preservation of pair brackets, cancellation with the recorded pointer, exact scalar response and normalized expansion, convergence from summable output increments, eventual alternation from a nonzero limit, the momentum and amplification inequalities, and the variance comparisons and limits for the second example. The bookkeeping inverse retains the input p. It is not the physical output momentum. Unitarity follows separately from the two controlled gates. The field propagator, Gaussian and probability arguments, physical preparation, schedule choices and energy interpretation are analytical.

[The independent calculation](clock_renewal.py) propagates the output observables backwards through the two gates in canonical coordinates, separately from the recurrence. It checks 36 circuits and 320 output positions in rational arithmetic, including signed nonconstant gains, and reports floating-point Gaussian probabilities.

The [previous rank constraint](CLOCK_TIMELIKE.md) used unconditioned probes that only sampled a source. Here each probe also becomes a controlled source for the next one. A fixed number of field species can now suffice, at a price paid in other degrees of freedom and amplitude. There is no proof here of a universal resource conversion, a self-powered clock, an origin of cosmic chronology or a self-consistent Einstein solution with the amplified probes included.
