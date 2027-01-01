# A collective phase can form before it is a useful clock

Relative clocks · Harmonic task · [Lean certificates](ClockAssembly.lean) · [Finite checks](clock_assembly.py)

Take N oscillators and M relays. No station is a leader. Each relay can change partners and can either reuse one binary setting on both legs or tune the legs separately. Put c=2M/N, the mean number of relay ends per site. Give reuse a dimensionless cost C, baseline probability q=1/(1+exp C), and give each leg contrast κ in (0,1).

**A macroscopic shared phase and a macroscopic increase in reuse appear together exactly when c q κ² > 4** in the equilibrium limit below. At equality the limiting pair correlation is zero. For c=16 and κ²=3/4 this permits a positive reuse cost up to, but excluding, log 2. That value depends on the parameters. It is unrelated to erasing a bit.

The same model gives a different scale for accuracy. With c=16, κ²=3/4 and C=0 the limiting pair cosine is 0.4543. Using that pair as the unreported phase difference in the 600-line feedback task recovers only **0.07074%** of the perfectly timed translation work. Recovering half via spontaneous alignment alone requires mean degree of order the square of the number of harmonics for this bank. A timing message would change the problem.

## 1. What each relay does

Angles θᵢ have independent uniform reference measure. Each labelled relay proposes an ordered pair of distinct stations uniformly, with replacement across relays. Its auxiliary phase φ is uniform. Its two physical signs s,t are independent and fair before coupling. In the shared wiring it uses s twice, leaving t idle. In the other wiring it uses s and t. Keeping the idle sign preserves the same state count. C includes any prior bias or installation price for the shared wiring.

On one leg the binary response x has weight (1+x cos(θᵢ−φ))/2. This law is physically available from the fixed-total-number pair in Relative clocks at L=2, with the two Fourier outcomes labelled ±1. Classical angle dependent sampling gives the same law. An incentive J s x in thermal units gives the relative weight exp(J s x)/cosh J=1+κ s x, with κ=tanh J. Summing the response yields 1+κ s cos(θᵢ−φ).

We put the response probabilities **inside** a joint partition sum. This is an explicit equilibrium model for adaptive choices. A device simply recording Born outcomes without this weighting does not implement the model. One static realisation uses an independent unit interval coordinate on each leg, with subinterval lengths given by the response probabilities and energy −J s x on each subinterval in thermal units. The interval coordinates and angles are annealed. The two legs have independent coordinates. No quantum entanglement is required.

Averaging separate signs gives one. Reusing s gives 1+κ² cos(θᵢ−φ)cos(θⱼ−φ). Integrating φ gives a shared weight 1+b cos(θᵢ−θⱼ), where b=κ²/2. Including both wirings gives 1+a cos(θᵢ−θⱼ), a=q b. The normalization removes constants common to the comparison, including the phase-independent partition sum of the two wiring options. Changes in C across experiments must restore this constant to compare absolute free energies.

## 2. Finite populations and formation

Let r be the magnitude of the mean unit phase vector. X=(Nr²−1)/(N−1) is the mean cosine between distinct sites. Averaging partner proposals gives W=1+aX. The relative partition sum is exactly

    Z_M = E₀ W^M,       E₀ over N independent uniform phases.
    Fraction reusing in expectation = 1 − (1−q) Z_{M−1}/Z_M.

The identity follows by forcing one distinguished relay to use separate signs. Given the angles, the reuse probability is q(1+bX)/(1+aX). Under the uncoupled measure E₀X=0 and E₀X²=1/[N(N−1)] by integrating each distinct unordered pair. Thus Z₁=1. For M≥2, expand W^M−W^(M−1) as aX+(aX)² Σ_{j=0}^{M−2} W^j. Its expectation is strictly positive. The finite excess above q can still vanish with increasing N.

There is a local process with this invariant law. Retain only angles, endpoints and shared/separate choices, with a factor 1+b cos δ for each shared relay and one for each separate one. Propose a fresh uniform phase for a site or a fresh endpoint pair and baseline wiring for a relay. Accept with the smaller of one and the ratio of new to old affected factors. Proposals are reversible for the independent prior. The minimum rule gives detailed balance for each update. No move reads r.

For any finite N,M a sweep over all relays followed by all sites can reach an independent prior draw with a probability density bounded below by u^(3M) relative to that prior, u=(1−b)/(1+b). Relay moves each cost at most one factor of u in the lower bound. Site moves together touch each installed edge twice. Restrict to the event of accepting every proposal. The resulting minorization implies total variation contraction by at most 1−u^(3M) per sweep, by splitting off the common prior component. Random scans give the same conclusion with an extra probability for this sequence. Thus the stationary law is reachable from unaligned states. This weak bound gives no useful fast equilibration guarantee. The update order is supplied. Detailed balance does not generate a thermodynamic arrow.

## 3. Where the two changes coincide

Take the equilibrium limit first, then N→∞ with M/N→m=c/2. The angular entropy cost at mean vector magnitude r is

    I(r) = sup_{h≥0} [hr−log I₀(h)],

where Iⱼ(h) is the uniform angular average of exp(h cos θ) cos(jθ). This follows by Cramér's theorem for independent unit vectors. See [Kirkpatrick and Nawaz on mean-field O(N) systems](https://arxiv.org/pdf/1602.03257#page=4) for the empirical measure formulation. The fixed relay count produces a logarithmic interaction here. Since W tends uniformly to 1+a r² and stays bounded away from zero, the Laplace principle gives

    lim log Z_M / N = max_{0≤r<1} [m log(1+a r²)−I(r)].

An exactly concentrated phase has infinite entropy cost. At given 0≤r<1, the entropy-minimizing distribution is the exponential tilt exp(h cos θ)/I₀(h) relative to a uniform angle, up to an overall rotation. Subtracting its log density from any competitor's gives the nonnegative relative entropy to this tilt. Its mean f(h)=I₁(h)/I₀(h) increases strictly from zero to one since f' is the cosine variance and the weights concentrate at zero angle as h grows.

Parametrize the objective by r=f(h). Its derivative has the sign, for h>0, of

    2ma f(h)/h − 1 − a f(h)².

The ratio f(h)/h is the weighted mean of 1/[2(j+1)] with weights (h²/4)^j/(j!)². It decreases strictly from 1/2 to zero. Pairing indices i<j at two fields gives nonnegative cross terms with a strictly positive (0,1) term. The positive series converge absolutely, preserving this strict comparison. The derivative sign thus decreases from ma−1 to a negative value. If ma≤1, only r=0 maximizes. Otherwise a unique positive radius maximizes, found from

    r = f(h),       h = c a r/(1+a r²).

The limiting radius tends continuously to zero at the transition. Above threshold the relative free-energy gain per site in thermal units is positive. The phase direction remains uniform in the rotation-invariant ensemble. The radius concentrates by the strict maximum. The limiting reuse probability is q(1+b r²)/(1+a r²), strictly above q precisely when r>0 for 0<q<1. Thus wiring and phase reinforce each other without a common external phase. A station chosen in isolation remains uniform in both regimes.

| Sites | Pair cosine for κ²=1/4 | At κ²=1/2 | For κ²=3/4 | Reuse at κ²=3/4 |
|---:|---:|---:|---:|---:|
| 8 | 0.11300 | 0.33404 | 0.55711 | 54.66% |
| 16 | 0.05864 | 0.23813 | 0.50441 | 54.28% |
| 32 | 0.03013 | 0.17026 | 0.47824 | 54.09% |
| 64 | 0.01532 | 0.12168 | 0.46614 | 54.01% |
| Limit | 0 | 0 | 0.45427 | 53.92% |

Here c=16 and q=1/2. Finite rows are exact rational phase integrations rounded for display. The nonzero limit uses numerical root finding. The model pays for a fixed number of links. It assumes arbitrary sites can meet, with no spatial distance cost. The threshold need not hold on a fixed graph.

## 4. When transport itself is selected

For this comparison condition on a finite directed multigraph. Each leg pair has a fixed phase bias Aₑ and frequency factor Dₑ>0 from i to j. For positive local carrier frequencies ω, write Rₑ=Dₑωᵢ/ωⱼ. This is the reciprocal of the marginal price ratio when gaps track local temperature. Suppose an independent unregistered offset on each link is Gaussian of standard deviation s>0 in *receiver radians*. The phase error is (Rₑ−1) times the offset. Integrating this error gives the factor

    1 + a vₑ cos(θᵢ−θⱼ−Aₑ),       vₑ = exp[−s²(Rₑ−1)²/2].

This is an assumption about relative phase uncertainty. Fixed absolute durations or a different transport law need a new calculation.

**The maximum partition sum is attained exactly when every edge on an undirected cycle matches frequency and the signed phase shift sums to zero modulo 2π around every cycle.** This compares with the fully calibrated system, holding the graph and all baseline weights fixed.

Expand each cosine as a pair of complex exponentials. Each selected edge carries a sign ±1. Angle integration retains exactly the choices with equal incoming and outgoing counts at each vertex after reversing the negative edges. Each surviving term has modulus at most its perfectly matched value, with equality in its real part only for unit visibility and zero total phase modulo 2π on its support. Every simple cycle contributes such a term with positive coefficient before transport. Every balanced choice decomposes into cycles. This proves both directions, including parallel edges. Bridges do not enter any term. A tree has partition sum one, although the angles along it can be correlated.

For a simple loop of L edges the sum is 1+2(a/2)^L (Π vₑ) cos(Σ ±Aₑ). A triangle with a π phase defect pays a penalty even if every frequency matches. A repeated pair already tests two links. The same maximum criterion applies after averaging over graphs with positive weights, restricted to cycles that can occur. With all directed choices available and M≥3, repeated pairs and triangles test every edge and all phase offsets.

Exact frequency tuning means ωⱼ=Dₑωᵢ. Such frequencies exist precisely when the signed products of D around every cycle equal one, using reciprocals on backward traversals. Choose one root frequency per component and propagate it along paths. This leaves a common scale undetermined. For stationary gravitational factors Dᵢⱼ=αᵢ/αⱼ, taking ωᵢ proportional to 1/αᵢ suffices. With two equally receding stations, both directions have D<1. Whatever frequencies they choose, the smaller R is at most D and at least one visibility is bounded by exp[−s²(1−D)²/2]. Directing the mismatch into one link may keep other links useful.

The partition comparison shows selection pressure on return routes **if** the transport parameters are available to vary at equal baseline cost. The preceding local sampler updates wiring and angles. It does not tune a gravitational metric. The clean threshold of section 3 assumes compatible, unbiased links.

## 5. How much precision comes for free?

Use the phase difference of two uniformly sampled distinct stations as the unreported delay δ of the harmonic bank in Timing cost. Supply no information about the realized graph, orientations or signs to the translation controller. The input is independent of these phases. At a given mean vector the tilt in section 3 uniquely minimizes entropy cost. The empirical phase distribution therefore concentrates on rotations of that tilt by the empirical-measure large deviation principle. Sampling two sites without replacement then gives

    E cos(ℓδ) → vℓ²,         vℓ = Iℓ(h)/I₀(h).

The common random rotation cancels. This is a random pair, rather than the endpoints of a relay selected for being active. For the n distinct positive labels of equal row weight, replace each cosine by its expectation in the optimal translation. The perfectly informed comparison uses the **same** delay distribution, so its mean work changes too. The recovered fraction becomes

    η = 2 Σ vℓ⁴ / (n + Σ v₂ℓ²).

For the 300 positive odds below 600 and their doubles, c=16, q=1/2 and κ²=3/4 give h≈1.863276 and η≈0.00070741. This is an efficiency for one feedback operation, independent of the cost of preparing the population.

**Necessary degree.** Integration by parts under the tilted angle law gives ℓ vℓ=h E[sin θ sin(ℓθ)] and r=h E sin² θ. Thus ℓ²vℓ²≤hr(1−v₂ℓ)/2≤h/2 by Cauchy–Schwarz and nonnegative Bessel coefficients. With u=√(h/2),

    Σ vℓ⁴ ≤ Σ_{j≥1} min(1,(u/j)⁴) ≤ ∫₀^∞ min(1,(u/x)⁴) dx = 4u/3.

This also holds at h=0. Half work requires h≥9n²/128. Since r/(1+a r²)≤1/(1+a) for 0≤r≤1 and a≤1,

    c ≥ (1+a)/a · 9n²/128.

At a=3/16 and n=600 this requires at least **160,312.5 relay ends per site on average**. It is a lower bound in the thermodynamic limit. The model admits parallel links.

**Matching order.** In the positive-series weights of section 3 the mean index is hr/2 by differentiating the series. Jensen's inequality gives r≥h/(hr+2), so h(1−r)≤1. For largest label L, the elementary inequality 1−cos(ℓθ)≤ℓ²(1−cos θ) yields vℓ≥7/8 whenever h≥8L². This suffices for η>1/2. Taking c≥16(1+a)L²/a guarantees that field. Indeed f(2)≥1/2 by the same Jensen bound, hence at h=2 the fixed-point right-hand side c a f(h)/(1+a f(h)²) exceeds 2. The positive solution has h>2 and r≥1/2, giving h≥ca/[2(1+a)]. For this family L<2n. Thus the quadratic order is necessary and sufficient at fixed positive a, taking the population limit before increasing the bank size. This exponent concerns spontaneous precision in a specified phase ensemble. It has no demonstrated link to matrix multiplication complexity.

## 6. Verification and scope

[ClockAssembly.lean](ClockAssembly.lean) contains 44 checked statements. They include the leg and sign eliminations, endpoint cosine sum, finite reuse comparison, slope test and maximum classification given the response assumptions, finite weighted-quotient comparison, update balance and contraction algebra, frequency and phase penalties, and the precision inequalities given the moment bounds. The ensemble construction, continuous integration, large deviation and special-function arguments, global cycle expansion, and derivation of the sampler minorization are on paper. The proofs do not derive spacetime, real-time entrainment, a preferred temporal direction or a universal degree bound.

[clock_assembly.py](clock_assembly.py) integrates moments using E|Σ exp(iθ)|^(2j)=(j!)² times the coefficient of z^j in (Σ z^k/(k!)²)^N. A second phasor recursion checks nine populations. The script also checks 96 raw phase grids, eight triangle and tree controls, 27 transport cases and 5,184 detailed balance transitions in a binary-angle control. The limiting estimates use floating point with a Bessel recurrence, angular quadrature and a truncation check. Captured output.

Run `lake env lean ClockAssembly.lean` in the Mathlib environment and `python3 -B clock_assembly.py` with Python's standard library.

Quantum rotor beat puts the collapsed weights into a reversible Hamiltonian with mobile relays. It gives a finite-population order bound and a moving relative signal at a specified angular momentum cost.
