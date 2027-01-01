# Can local clocks keep agreeing in an expanding universe?

[Formation model](CLOCK_MERGER.md) · [First arrival](CLOCK_CONTEST.md) · [Lean](ClockOverlap.lean) · [Checks](clock_overlap.py) · Output

[An independent quantum field](CLOCK_CURVATURE.md) can separate the two relative histories when its dynamics and past vacuum are known. The equal-time Gaussian comparison also gives a curvature integral.

[A field that changes the geometry](CLOCK_RADIATION.md) shows how four distances can distinguish two earlier histories in a late recording window under a first-order model.

[Common past](CLOCK_COMMON_PAST.md) computes when one event can reach an entire region inside a shared memory window. [Local gates](CLOCK_GATE_BANDS.md) cancel old signals and test the curvature sign with one-bit receivers.

Two comoving receivers can eventually exchange every message and still fail to agree on elapsed change. The boundary case is a universe whose scale factor grows linearly with proper time. In the model below, both clocks have the same leading growth, but there are arbitrarily late intervals on which their elapsed readings differ arbitrarily much.

A second result runs in the opposite direction. The joint phase statistics on one spatial slice determine a history of signal production. They determine relative expansion if the number of new sources per unit proper four-volume is constant. Allowing that number to vary creates an exact ambiguity, even with every joint phase statistic available.

These statements concern a model with a supplied expanding metric, propagation along null rays, a homogeneous random population of sources and persistent additive memory. It is a test of compatibility with a spacetime geometry. It supplies neither field equations for that geometry nor a probability law for its creation.

## 1. A local record with no designated founder

Use spatially flat FLRW in conformal coordinates,

    ds² = a(η)² (−dη² + dx·dx),     dt = a(η) dη.

There are three spatial coordinates. A Poisson process emits signals at intensity Γ per unit proper four-volume, hence at intensity ρ(η) = Γ(η) a(η)⁴ per unit conformal coordinate volume. The intensity may vary with epoch. Each event carries a vector X of d independent fair signs, independent of the events and of other marks. Here d denotes internal components. It is independent of the spatial dimension.

A comoving receiver adds X exactly once when the signal arrives at light speed. It retains the sum S. Adding the mark while retaining the input can be inverted by subtraction. This specifies a reversible operation on the registers. The propagation, storage, Poisson preparation and availability of perfectly persistent copies are assumptions. Real wave amplitudes can decay with distance. No energy conservation or microscopic model of these channels follows from integer addition.

Write U = S/|S|, with U = 0 at zero, and H for the accumulated squared chord changes of U at arrivals, starting from zero. This is the same clock rule as [Clock Merger](CLOCK_MERGER.md). Distinct arrivals at any one receiver are almost surely separated. H needs no comparison of the arrival times of spacelike events at different sites. The geometry still supplies causal order.

For two receivers at comoving separation L and common observation epoch η, denote by V the mean count of signals received at either site. Let K(L) be the expected count received at both. A component of S has variance V and the corresponding cross covariance is K(L). For finite lower endpoint η₀ put R = η−η₀ and w(r) = ρ(η−r). Allow R = ∞ when the integrals are finite.

    V = (4π/3) ∫₀ᴿ r³ w(r) dr,
    K(L) = ∫_{L/2}ᴿ π (4r³/3 − Lr² + L³/12) w(r) dr,        0 ≤ L < 2R.

For L ≥ 2R set K = 0. The kernel is the common volume of two radius-r balls, computed as two caps of height r−L/2. A signal emitted at their common point reaches both observers, possibly at different epochs. A null boundary has zero source measure.

### Is an onset guaranteed?

For any one receiver the chance of at least one arrival by the end of the available history is 1−exp(−V_end). Infinitely many arrivals occur almost surely exactly when the total intensity in the accessible past grows without bound. With finite total intensity only finitely many marks arrive almost surely. If the accessible past already has infinite intensity at a finite epoch, the proposed sum from a blank start is undefined without another boundary condition.

For example, take η ≥ 0 and infinite spatial volume. With ρ = 1, V = πη⁴/3 grows without limit. With η restricted to [0,1) and the same conformal intensity the limiting mean is only π/3. Take a = 1/(1−η) in the second case. The proper duration is infinite and Γ = (1−η)⁴ is always positive, yet there is a probability exp(−π/3) of **no arrival ever** at a fixed receiver. This is an example with an imposed emission law. It separates elapsed duration, total substrate size and accessible opportunities.

Related geometry appears in [Park and Woodard on past light-cone volume](https://arxiv.org/abs/0910.4756), [cosmological bubble overlaps](https://arxiv.org/abs/2008.01873) and [sphere-size inference from scattering](https://doi.org/10.1002/ppsc.19950120304). The broader distinction between causal order and volume is central to [causal set theory](https://arxiv.org/abs/1903.11544). We make no priority claim for the inversion.

## 2. Readout through phases

Take one component. Initialise a rotor at the same known angle zero in each run. Each arrival changes it by θX. Equivalently a two-level probe prepared in the positive X eigenstate receives a Z rotation by that signed angle. For a phase difference, the contributions of every shared signal cancel. The Poisson generating function gives, for k = 1−cos θ > 0,

    m = E[exp(iθS_A)] = exp(−kV),
    C(L) = E[exp(iθ(S_A−S_B))] = exp(−2k(V−K(L))),
    K(L) = (log C(L) − 2 log m)/(2k).

For the two-level version, m is the mean Pauli X reading. The real C is the sum of the XX and YY correlations from separately prepared runs, by conditioning on the classical phases. The unconditional two-probe state is a mixture of product states. This readout requires no entanglement. It concerns expectation values over a population, with a common phase calibration and known comoving separations.

The special case θ = π retains only one parity bit per receiver. At large V this saturates badly. If V ≥ 1/2 and a calibration is available, choose k = 1/V at the chosen epoch and keep it fixed across separations. Then m = exp(−1) and exp(−2) ≤ C(L) ≤ 1. Bounded contrast here concerns the visibility itself. Differences between very nearby phases can still be hard to estimate.

## 3. Recovering a history from one slice

For continuous w and interior L > 0 the cap and its first L derivative vanish at contact. Consequently

    K″(L) = (π L/2) ∫_{L/2}ᴿ w(r) dr,
    w(L/2) = 4 [K″(L) − L K‴(L)] / (π L²).

The formula reconstructs the past conformal intensity at lookback L/2 from the covariance near one separation. For a constant positive Γ the ratio of scale factors at two such epochs is the fourth root of the ratio of recovered intensities. An unknown constant cancels. The shape of the scale factor as a function of conformal lookback is identifiable given the metric class and the distance calibration.

### What a finite spacing buys

Let T(L) = ∫_{L/2}ᴿ w(r) dr and 0 < h < L, L+h < 2R. Form

    Eₕ(L) = 2 [K(L+h) − 2K(L) + K(L−h)] / (π L h²).

For nonnegative w, **T(L+h) ≤ Eₕ(L) ≤ T(L−h)**. For the lower bound subtract π T(L+h) x³/12 from K(x) on [L−h,L+h]. Its second derivative is nonnegative. The midpoint inequality and the exact cubic second difference give the result. For the upper bound reverse the subtraction using T(L−h). This gives an integral constraint without taking a third derivative. Uniform errors of at most ε in the three covariance values add at most 8ε/(π L h²) to either side. These ε are errors after converting phase statistics to covariance. Taking finer spacing at fixed experimental precision has a cost.

### The exact ambiguity

For any positive function g of conformal epoch,

    a ↦ ga,      Γ ↦ Γ/g⁴

leaves ρ, all null cones in the chosen chart and the entire joint law of the marked records unchanged. Couple the two models by using the very same events and marks in conformal coordinates. This includes every H history under the same conformal indexing. Proper times and calibrated proper distances can differ. An independent local physical standard could break the equivalence.

For example, on η ≥ 0 compare a coasting geometry a = exp η, Γ = exp(−4η) with a static geometry a = 1, Γ = 1. Both have ρ = 1. Any inference that one of them must be expanding from these records alone fails. This ambiguity persists with exact data.

## 4. A closed formula for power-law expansion

Write V(η) for the mean count at an epoch and put η* = η−L/2. Substituting r = u+L/2 in the cap kernel gives

    K(L) = V(η*) + (L/4) V′(η*),

where the derivative is in conformal time. If η* is before the start, take zero. In particular the one-sided slope at zero separation is −V′(η)/4.

Now take a(t) = t^p, p ≥ 0, with normalisation a(1) = 1, and constant positive Γ for t > 0. A proper emission time ut has comoving reach t^(1−p) ∫ᵤ¹ v^(−p) dv. Hence

    V(t) = 2π Γ t⁴ / [(3p+1)(2p+2)(p+3)].

Indeed Iⱼ(b) = ∫₀¹ uᵇ (∫ᵤ¹ v^(−p) dv)^j du obeys Iⱼ(b) = j I_{j−1}(b+1−p)/(b+1) by integration by parts, starting at j = 3, b = 3p. The last term is I₀(3) = 1/4. The boundary terms at zero vanish even when the comoving radius diverges. The first arrival at one receiver has survival probability exp(−V(t)). The fourth power comes from the supplied three spatial dimensions, one time coordinate, power-law metric and constant source density.

Set δ = L t^(p−1) and q = K/V. The earlier epoch has proper time t* satisfying ∫_{t*}ᵗ du/a(u) = L/2. With y = 1+(p−1)δ/2,

    p ≠ 1, y > 0      q = y^((p+3)/(1−p)) (1+(1+p)δ/2),
    p < 1, y ≤ 0      q = 0,
    p = 1             q = (1+L) exp(−2L).

For p ≠ 1 use t*/t = y^(1/(1−p)). For p = 1 use t*/t = exp(−L/2). At fixed L > 0 the shared fraction tends to one for p < 1 with 1−q ∼ δ, stays strictly between zero and one for p = 1, and tends to zero for p > 1. At p = 1 a signal sent at time t reaches the other receiver at t exp L. Every fixed signal eventually arrives. The continuing new inputs maintain a nonzero fraction of unshared history.

## 5. From shared signals to agreement of clocks

Keep the constant proper intensity and the power-law metric in §4. Take d ≥ 3 independent components. For each fixed pair of distinct comoving receivers the following statements hold almost surely.

* Each clock satisfies H(t) ∼ 4(d−1) log(t)/(d−2), for every p ≥ 0.
* For 0 ≤ p < 1 the two directions approach one another and H_A(t)−H_B(t) tends to a finite random offset. All sufficiently late elapsed readings agree within any fixed tolerance, irrespective of interval length.
* For p ≥ 1 the absolute difference of the two **elapsed** readings has infinite limsup even on the sequence of intervals [bⁿ,bⁿ⁺¹], for fixed b > 1 with log b < L/2. Equal leading growth does not ensure late agreement.

Here is an analytical proof. Neither comparing only expected counts nor using the correlation at one epoch suffices.

### A common parameter for comparing two stochastic sums

Use v = V(t) as an analysis parameter. Each receiver separately sees a rate-one Poisson process in v because its successive cone differences are disjoint. The two processes are **not** assumed independent. For either receiver let S(v) denote the arrived sum and write f(s) = 1/max(1,|s|)². Then

    |S(v)| = v^(1/2+o(1)),
    H(v) − (d−1) ∫₀ᵛ f(S(u)) du → a finite limit.

For the first assertion use the walk escape estimate in [Clock Merger](CLOCK_MERGER.md#escape-of-the-cumulative-signal) at the Poisson count, which is asymptotic to v. At the mth event let Wₘ denote the partial sum, W₀ = 0. The angular calculation there for one mark per step gives H after m marks minus (d−1) Σ_{k<m} f(Wₖ) convergent, and H ∼ (d−1) log(m)/(d−2). This proves the first clock statement via V ∝ t⁴.

Condition separately at each receiver on the sequence of marks. The interarrival lengths Eₖ in v are independent mean-one exponentials, independent of that sequence. Since Σ f(Wₖ)² < ∞, the centred series Σ f(Wₖ)(Eₖ−1) converges almost surely by square-integrable martingale convergence. The remaining partial waiting interval contributes at most Eₘ f(Wₘ), tending to zero by the same convergence and f(Wₘ) → 0. This proves the integral assertion. The argument compares two probability-one events on the same space.

### Sublinear expansion

For p < 1 set ε = (1−p)/4 > 0. The expected number of arrivals in the symmetric difference of the two past cones is 2v(1−q) = O(v^(1−ε)). For each coordinate the signed difference has moment generating function exp[2v(1−q)(cosh θ−1)]. At integer v, use cosh θ−1 ≤ θ² for |θ| ≤ 1 and a Chernoff bound. For every sufficiently small ζ > 0 the probability of exceeding v^((1−ε)/2+ζ) in absolute value is at most 2 exp(−c v^(2ζ)) for large v. The union over d coordinates is summable. Each receiver adds at most O(log v) signs on [v,v+1] almost surely for all sufficiently large integer v by the Poisson tail. Consequently

    |S_A(v)−S_B(v)| ≤ v^((1−ε)/2+o(1)).

The normalised gap now tends to zero. The inverse-square weight difference is bounded by twice the vector gap divided by the cube of the smaller radius once both exceed one. Thus its absolute value is O(v^(−1−ε/2+o(1))), integrable at infinity. The difference of the two H readings converges by the common-parameter representation.

### Coasting and faster expansion

Choose b as above. For t ≥ 1 the conformal distance from t to bt is at most log b. Consider emissions **after** t that reach A by bt. None can reach B by bt since two balls of those radii cannot intersect. Independently resample the marked Poisson process on precisely this subset. It leaves B's entire history through bt unchanged and gives a new pair with the same law as the original.

Write V(t) = c t⁴. At epochs tx with 1 ≤ x ≤ b, divide the sum at A by t². The common contribution from emission before t and the two independent contributions after t are independent processes with independent increments in x. The scaled expected count of the latter, before taking the square root for amplitudes, is

    g(x) = (4πΓ/3) ∫₁ˣ u^(3p) (∫ᵤˣ z^(−p) dz)³ du.

In fact the count mean is t⁴ g(x) by scaling. The common count mean is t⁴ [c x⁴−g(x)], including the initial count at x=1. Both clocks here refer to cumulative count parameters. They are continuous increasing functions of x, with g strictly increasing from zero and the common parameter starting at c > 0.

By the [functional central limit theorem](https://staff.utia.cas.cz/swart/lecture_notes/Brown22_02_04.pdf#page=23) for the independent sign walks and the uniform law of large numbers for their Poisson times, the paired rescaled sums tend in law to

    Yᵢ(x) = B₀(c x⁴−g(x)) + Bᵢ(g(x)),    i = 1,2,

with three independent standard d-dimensional Brownian motions. Each marginal is Brownian motion at positive times c x⁴. It almost surely avoids zero on the compact interval for d ≥ 3. For example, conditional on starting at radius r > 0 the chance ever to reach a ball of radius δ < r is at most (δ/r)^(d−2) by the harmonic function |x|^(2−d) and stopping. Thus the limiting paths have strictly positive minimum radius. The inverse-square integrals are continuous there under uniform convergence. The jump paths have a continuous scaling limit, so the same continuous mapping argument applies.

At each t the resampled path has the original marginal law, so its convergent-remainder error over [t,bt] tends to zero in probability as well. After the substitution v = c t⁴ x⁴ the two elapsed readings therefore converge jointly in law to

    Zᵢ = (d−1) ∫₁ᵇ 4c x³ / |Yᵢ(x)|² dx.

The absolute difference of these two limits has unbounded support. For any prescribed bound let the common path stay close to a fixed unit vector e on its positive-time interval. Let one independent path stay close to zero and the other move continuously from zero to −(1−δ)e by the midpoint and stay there. These events have positive joint probability for any positive tube width by Brownian support, equivalently by partitioning the paths into small linear pieces and controlling the independent Brownian bridges. Choose δ small and tube widths smaller still. The second integral can exceed the first by an arbitrarily large amount with both paths bounded away from zero.

Let Dₜ be the true elapsed reading at A minus that at B on [t,bt]. For every M > 0,

    2 Pr(|Dₜ| > M) ≥ Pr(|elapsed at A − resampled elapsed at A| > 2M).

This uses only the triangle inequality, unchanged B and equality of marginal laws. Thus the left side has positive liminf. In particular the event limsupₙ |D_{bⁿ}| ≥ M has positive probability. No independence between successive intervals was used.

For the zero-one step, resampling any bounded spacetime box of finite intensity changes either cumulative sum by a bounded random amount. The absolute change in its inverse-square integral on a late tail is bounded by an integrable O(v^(−3/2+o(1))) using the lower escape exponent for both copies. Each of the almost surely convergent remainders also has vanishing increments. Hence this resampling leaves the limsup unchanged almost surely. Exhaust spacetime by countably many independent finite-intensity pieces. The limsup event is independent of every finite prefix, by replacing that prefix with an independent copy. It therefore has probability zero or one. Taking all positive integer M proves the infinite limsup.

This argument concerns differences on growing windows. It does not predict a divergent instantaneous local clock rate. It does not apply to the coasting example with declining Γ in §3, where the same geometry can have agreeing clocks.

## 6. What is checked

[ClockOverlap.lean](ClockOverlap.lean) verifies the finite-depth integral inversion from a continuous radial intensity, including the three derivative formulas and the recovery from the stipulated phase law on a neighbourhood of one separation. It also proves the three-separation bracket by convexity, the intensity ambiguity and supporting identities. The formal integral uses an oriented extension beyond the physical interval. Only its interior values and derivatives are used. For an infinite past the formulas apply by convergent tails with locally continuous intensity and finite required moments.

[The Python checks](clock_overlap.py) differentiate independently assembled polynomial kernels using exact fractions. The results include 567 point reconstructions, 2,160 finite-spacing brackets, 60 comparisons against Poisson sums over sign configurations and 81 power-law comparisons using the proper emission time and two cap volumes. The last two checks use floating point. They do not test the almost-sure limits.

The reduction of null propagation to the integral, the Poisson and two-level readout laws and the stochastic proof in §5 are analytical. A dynamical law for Γ and the question of whether real fields implement this persistent memory remain open. No empirical inference about the expansion of our universe is claimed.
