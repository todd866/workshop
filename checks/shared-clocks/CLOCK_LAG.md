# Identical expansion histories followed by opposite accelerations

[Lean](ClockLag.lean) · [Independent evolutions](clock_lag.py) · Output · [Earlier finite-dimensional result](CLOCK_DEPTH.md)

**One fixed classical Einstein–scalar model admits pairs of universes with the same complete expansion history up to any prescribed time T and opposite signs of acceleration at any prescribed later time b.** The two expansion rates can stay arbitrarily close in relative terms for their entire expanding futures. Every occupied scalar frequency can exceed any specified lower bound.

The construction encodes the later difference in the initial distribution of energy across oscillators. There is no switch at T, change to the equations, extra forcing or difference in total initial energy. No two solutions with the same full matter data diverge. The geometry alone has lost information about the matter.

There is a cost. Large acceleration contrast can be brief. If all occupied masses exceed M ≥ 100 H₀, a continuous accelerating episode lasts at most 3.2/M. This mechanism by itself cannot sustain inflation or late cosmic acceleration in the fast regime. The example supplies proper time, a spatially flat metric and very specially prepared states. It gives no origin law or occurrence probability for those states.

[The quantum extension](CLOCK_SQUEEZE.md) tests a finite version with identical initial occupation probabilities. It bounds the source fluctuations and identifies a two-time stress correlation that distinguishes the quantum and classical oscillator laws.

## 1. Setup and precise claims

Use c=1 and κ=8πG>0. Take flat 3+1 FLRW with cosmic proper time t, a(0)=1, H=a'/a, H(0)=H₀>0 and B=a³. The only matter consists of canonical, minimally coupled, real homogeneous scalar fields with quadratic potentials. Use energy per physical volume, or take a flat spatial torus. There is no cosmological constant. For mass m write v=φ' and u=mφ. The equations are

    v' = −3Hv − mu,    u' = mv,
    ρ = Σ(v²+u²)/2,    p = Σ(v²−u²)/2,
    3H² = κρ,           H' = −κ(ρ+p)/2.

Scalar towers in cosmology have precedent. See [Cosmology with a Continuous Tower of Scalar Fields, eqs. 12–14](https://arxiv.org/pdf/1212.5266#page=5) and [Kaluza–Klein towers in the early universe](https://arxiv.org/abs/1612.08950). Here the masses are a prescribed countable set. They require no additional spatial coordinate. The calculation keeps the gravitational feedback of all modes. No claim of priority is made.

Assume φ_m(0)=0, w_m=v_m(0)² ≥ 0, Σw_m=P₀=6H₀²/κ and Σ(1+m)^k w_m finite for every nonnegative integer k. Degenerate masses can be grouped. All derivatives below exist. Let

    C(x) = Σ w_m cos(2mx).

The lag x has units of time. It labels a Fourier transform of the initial powers. The actual field motion is damped by expansion, so C(t) alone is generally not the later pressure.

* **History equivalence.** For two such preparations with the same H₀ and any T>0, the expansion histories a(t) agree for 0≤t≤T exactly when their C functions agree on this interval.
* **Sharp window on one mass ladder.** If m=nμ, n=0,1,2,… and μ>0, the shortest universal interval determining the future expansion is π/(2μ). This is one quarter of the free period of the fundamental massive mode. It holds even when that mode carries no energy.
* **No finite universal window on one fixed, gapped spectrum.** Take the union of masses μn/q over positive integers q and integers n>q². For each 0≤T<b there are two preparations in this same theory whose histories agree through T, disagree on every longer interval, and have opposite acceleration signs at b. For any tolerance, choose them so their Hubble rates agree to that relative tolerance at all times. Their normalized accelerations a''/(aH²) at b can approach −2 and +1 respectively. A different pair can be used for each T,b and tolerance.

The expansion scalar of the comoving congruence is 3H. The normalised acceleration uses the proper time of that congruence from the common initial slice. Its sign also fixes the opposite sign of Ricci focusing along comoving worldlines, Ric(U,U)=−3a''/a in the usual curvature convention. The comparisons do not use an arbitrary lapse. A value at matched proper time after divergence need not equal a comparison at matched redshift.

### Well-posedness

On the square-summable pairs (v,u), the free rotations at frequencies m form a strongly continuous isometric group. Write the integral equation with this group and the locally Lipschitz perturbation (−3Hv,0), evolving H by its displayed equation. A contraction on a sufficiently short interval gives local existence and uniqueness. Each mode energy obeys (v²+u²)'=−6Hv². As long as H is positive the initial powers bound the energies and all weighted sums. Differentiation is justified by these bounds. Conservation of 3H²−κρ and −3H²≤H'≤0 imply

    H₀/(1+3H₀t) ≤ H(t) ≤ H₀.

Thus the expanding solution continues for all finite future times. Repeated differentiation uses the assumed moments. Reversing v and H with time maps the law to itself, exchanging expansion with contraction. The choice of the expanding branch is an input.

## 2. The expansion retains exactly a segment of the power transform

For each mass define

    P_m=B(v²+u²),    r_m=B(v²−u²),    s_m=−2Bvu,    Z_m=r_m+i s_m.

Direct differentiation gives

    |Z_m|=P_m,      P_m'=−3H r_m,      Z_m'=−2im Z_m−3H P_m.

Set P(t,x)=ΣP_m cos(2mx) and R(t,x)=Σ[r_m cos(2mx)+s_m sin(2mx)]. Write P(t),R(t) without a lag for x=0. They are 2Bρ and 2Bp. In particular

    B'' = 3κ(P−R)/4,        H = √(κP/(6B)),        B' = √(3κBP/2).

At t=0 both functions of lag are C. Their exact evolution is

    P_t(t,x) = −3H(t) [R(t,x)+R(t,−x)]/2,
    R_t(t,x) = R_x(t,x) − 3H(t)P(t,x).

Integrate along the characteristics. If E_x means averaging the two signs of x, this gives

    P(t,x) = C(x)   − 3∫₀ᵗ H(u) E_x R(u,x) du,
    R(t,x) = C(x+t) − 3∫₀ᵗ H(u) P(u,x+t−u) du.

This lag coordinate is an auxiliary variable. The propagation at unit speed is an identity for the sums of products of oscillator amplitudes.

### A bound with both geometries evolving

Let Δ mean first solution minus second, D=ΔC, J(τ)=∫₀^τ |D(x)| dx and G=−4ΔB''/(3κ). On any fixed finite horizon T there is a constant K such that

    |G(t) − D(t)| ≤ K J(t),                  0≤t≤T.                    (1)

To prove it, fix 0≤τ≤T. In the region 0≤t≤τ, |x|≤τ−t set

    p*(t,x)=ΔP(t,x)−D(x),      r*(t,x)=ΔR(t,x)−D(x+t),
    E(t)=P₀|ΔB(t)| + sup_x |p*(t,x)| + sup_x |r*(t,x)|.

These suprema are continuous in t by rescaling their compact intervals to [−1,1]. Extend E by endpoint values outside the interval when using the scalar Lean lemmas. The equations stay inside this region along both paths of integration. On [0,T] the Friedmann bounds give uniform upper and strictly positive lower bounds for B,P(t,0). Also |P(t,x)| and |R(t,x)| are bounded by P(t,0). Since D(0)=0, the two square roots above give |ΔH|+|ΔB'|≤c E(t), with c independent of τ or the occupied masses.

Subtract the two characteristic equations. In the P equation, the free terms under the integral involve D(x+u) and D(−x+u). In the R equation they involve D(x+t−u). Each traverses a subinterval of [−τ,τ] at unit speed, so its absolute integral is at most 2J(τ) by evenness. All remaining integrands are bounded by a constant times E(u), including the differences in H. Thus for fixed nonnegative constants A,L on the horizon,

    E(t) ≤ A J(τ) + L∫₀ᵗ E(u) du.

The integrating factor gives E(τ)≤A exp(LT) J(τ). At the tip x=0, G−D=r*−p*, proving (1). This argument does not superpose solutions of the coupled equations.

Conversely (1) implies J'≤|G|+KJ and

    |D(t)| ≤ |G(t)| + K exp(Kt) ∫₀ᵗ |G(u)| du.                         (2)

The two zero histories are equivalent. Equal initial B and B' turn equality of B'' on the interval into equality of the two geometries, proving the first claim. The inverse uses acceleration and is not a stable estimate from noisy scale factors in the uniform norm alone.

### One ladder

For nμ the transform is even and π/μ-periodic. Its first half-period therefore determines all of it. Fourier orthogonality gives each total w_m, leaving signs and rotations in degenerate mass spaces unresolved. For a shorter interval choose a nonzero smooth even periodic function D supported away from the interval and its reflection. Its real cosine coefficients d_n decay faster than any inverse power. Since Σd_n=D(0)=0, the positive and negative parts have equal positive sums. Use these parts as the two weight lists and rescale together to P₀. This realizes a multiple of D with positive energies and proves sharpness. To omit the zero mode, differentiate the bump twice to remove its mean. To omit the fundamental as well, also apply (∂x²+4μ²) before splitting. This keeps the support gap and gives a nonzero result by uniqueness for the homogeneous constant-coefficient ODE. The same construction can remove any finite list of modes.

In finite dimension C is analytic. The same holds with a finite positive exponential moment in m, by absolute convergence in a strip. In these cases any initial interval of positive length fixes the future. The exact delay uses smooth data without this analytic regularity. With only finitely many fields, agreement of many derivatives can still conceal a large later difference.

## 3. A fixed spectrum with an arbitrarily late alignment

Take the mass set in the third claim. Its minimum is 2μ. It contains only finitely many masses below any finite cutoff since m≤M requires q<M/μ and n≤Mq/μ. The union gives access to arbitrarily fine frequency spacings at high masses. The action and κ stay fixed.

Choose an integer J≥3, a target mass floor M and times 0≤T<b. Put δ=b−T. Choose q large enough that the Fourier period L=πq/μ exceeds 2(J+1)b. Take N≥q² large enough that μ(N+1)/q≥M. The following construction takes place on a Fourier circle of length L, with ordinary integration over a period.

1. Choose a smooth real function ψ supported on [0,δ], positive inside, flat at the endpoints. Form

       h = ∏_{j=0}^N (∂x² + (2μj/q)²) ψ.

   The operator is local. It removes every Fourier index |n|≤N and leaves the support inside [0,δ]. The result is nonzero since otherwise ψ would be a trigonometric polynomial vanishing on an open interval. Write K(x)=∫h(y)h(y+x)dy, with K(0)>0. It vanishes outside |x|≤δ modulo L.
2. For σ=±1 form a sum of disjoint translates

       f_σ(x) = Σ_{j=0}^J σ^j h(x−jb).

   Use the normalized autocorrelation C_σ(x)=P₀∫f_σ(y)f_σ(y+x)dy / [(J+1)K(0)]. This is an admissible initial power transform. With Fourier coefficients f̂_n normalized by 1/L, use w_{μn/q}=2L P₀ |f̂_n|²/[(J+1)K(0)] for n>N and zero elsewhere. Parseval gives Σw=P₀. The auxiliary functions specify the initial velocities. No translated pulses are physically injected during the evolution.
3. For 0≤x≤T only self-pairs contribute. At x=b only successive neighbours contribute. There is no wraparound by the choice of L. Consequently

       C₊(x)=C₋(x)=P₀ K(x)/K(0)   for 0≤x≤T,
       C_σ(b)=σ P₀ J/(J+1).                                         (3)

   The complete early geometries agree by (1). For T=0 the initial geometry and its derivatives agree by flatness. For x just above T the difference is 2JP₀ K(x−b)/[(J+1)K(0)]. It cannot vanish on any right neighbourhood of T. Indeed K is the square of the even differential operator in step 1 applied to the autocorrelation of ψ, by periodic integration by parts. The latter is flat at −δ and strictly positive just inside its support. If K vanished on a right neighbourhood of −δ, uniqueness for a linear constant-coefficient ODE with zero initial jet would force that autocorrelation to vanish there. Equation (2) therefore excludes agreement throughout any longer initial interval. This is a claim about intervals, without a claim of strict separation at each point.

The autocorrelation is a way to construct positive energy distributions. No randomness or thermodynamic averaging is used. As J grows the two correlations at b approach their opposite extremal values. The high-pass step lets us raise M independently of J,T,b.

## 4. What survives gravitational feedback?

We need uniform control at b, since a perturbation estimate with a large time factor might erase the effect. In this section all occupied masses are at least M≥3H₀. Put e=3H₀/(2M)≤1/2 and

    A(t)=Σ s_m(t)/(2m),      S(t)=max_{0≤u≤t} P(u).

Then A(0)=0, A'=−R, P'=3HA' and |A|≤P/(2M). By parts and H'≤0,

    |P(t)−P₀| ≤ 3 [H(t)|A(t)|+∫₀ᵗ (−H')|A|] ≤ e S(t).

Taking the maximum yields S≤P₀/(1−e)≤2P₀. Thus |P−P₀|≤2eP₀ at every future time. Friedmann gives

    (√B)'=(3H₀/2)√(P/P₀),        H=H₀√(P/P₀)/√B.

In particular ∫₀ᵗ H²≤(2√2/3)H₀≤H₀ by comparison with the derivative of −1/√B. For e<1/2 the ratio of H to the dust rate H₀/(1+3H₀t/2) lies between √[(1−2e)/(1+2e)] and its reciprocal. The ratio of the two Hubble rates therefore tends to one uniformly in t as M grows.

For pressure solve Z_m'=−2imZ_m−3HP_m, then integrate the forcing by parts against the exponential. Since |P_m'|≤3H P_m,

    |R(t)−C(t)| ≤ Σ |Z_m(t)−w_m exp(−2imt)|
        ≤ 3/(2M) [ H₀ P₀ + H(t)P(t) + ∫₀ᵗ (−H'+3H²)P ]
        ≤ 3/(2M) [ H₀ P₀ + H₀ S(t) + 3 S(t)∫₀ᵗ H² ]
        ≤ 9e P₀.                                                      (4)

All sums converge absolutely by energy domination on finite intervals. The last bound is independent of the target time and number of fields.

At M≥100H₀, e≤3/200. By (3) and (4), J≥3 gives R₊>P₊/2 and R₋<−P₋/2 at b. Hence

    a''/(aH²)=−(1+3R/P)/2   is below −5/4 for + and above 1/4 for −.

Taking J and M arbitrarily large gives the limiting values −2 and +1. By continuity each strict sign holds on some interval. There is no fixed lower bound on its duration. Although the two matter preparations have the same total initial energy, their kinetic and potential shares at b can be nearly opposite. At fixed late b the absolute curvature scale is set by H(b)².

**Duration bound.** If a''≥0 on [x,y], then A'=−R≥P/3≥(1−2e)P₀/3 there. Meanwhile |A|≤(1+2e)P₀/(2M). Thus

    y−x ≤ 3(1+2e)/[(1−2e)M] ≤ 3.2/M       when M≥100H₀.

A short-lived alignment can change the sign of acceleration after a much longer shared history. The same argument limits how long that sign can persist. Neither secular accelerated expansion nor a stable shared clock follows.

## 5. Checks, limitations and use

[ClockLag.lean](ClockLag.lean) checks 38 statements. They include the per-mode derivative identities, characteristic segment estimates, scalar cone comparison, inversion and periodic window, the two finite overlap counts, the high-pass zero, bounds on the energy and pressure, opposite acceleration signs and the duration inequality. The passage from the infinite field equations to the cone envelope, existence, smooth Fourier realization, integration by parts on the full tower and the physical identification are analytic arguments here. The full cosmological statement is not a kernel-checked theorem.

[The checks](clock_lag.py) use two different systems for the finite power series. One evolves φ,v,H directly. The other evolves the pressure quadratures, comoving energy and B'' and derives H by division. With κ=6, H₀=μ=1, the contrast D(t)=2 sin(t)^(2N) gives the first difference in B at degree 2N+2 with coefficient −9/[(2N+1)(2N+2)]. Exact fractions agree through N=12, including 936 comparisons. Shifted arrays test the overlap counts independently. The saved output also includes two numerical controls.

* A smooth gap is approximated by truncated cosine series of exp(1+1/cos(2t)) where cos(2t)<0, zero elsewhere, with the constant adjusted for D(0)=0 and both sides normalized. Increasing the cutoff from 8 to 128 reduces the largest sampled |ΔH| through π/4 from about 0.00094 to 1.5×10⁻⁹. The later ΔH at π/2 tends numerically toward −0.09858.
* A finite packet on q=2, with masses from 104 to 136, uses D(t)=2 cos(240t) sin(t/2)^64. Its two positive distributions agree in 32 even moments. At t=π the two H values are about 0.17505855 and 0.17505880, with normalized accelerations −1.999998 and +0.999994. The largest sampled difference in H through π/2 was about 6×10⁻¹⁴. This is a numerical near-match. Exact interval equality uses the infinite construction.

The second example is not the truncation of the translated-pulse construction. It tests the fast-mode mechanism with finitely many occupied frequencies and tiny early differences. The code compares step sizes and independently checks the Friedmann constraint. Those are numerical controls, not rigorous error bars.

The zero-displacement assumption matters. For a single unit mass with κ=6, H₀=1, v(0)=4/5 and φ(0)=±3/5, H and H' initially match but the two H'' values differ by 144/25. A general initial state needs additional phase data.

**Scope for the clock programme.** An arbitrarily long common geometric history can coexist with a relationship encoded entirely in fast fields. The time at which that relationship matters depends on the arrangement of occupied frequencies. The high-frequency preparation requires fine control of infinitely many weights for exact silence. The construction does not explain how such control could arise by competition, how common it would be, or how a clock could arise before geometry exists. It involves classical correlations and supplies no evidence for quantum entanglement or a new gravitational interaction.
