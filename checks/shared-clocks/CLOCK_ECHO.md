# When radiation and a falling clock determine radial curvature

[Lean](ClockEcho.lean) · [Clock quench](CLOCK_QUENCH.md) · Earlier null field model

In an ideal two-dimensional field model a freely falling mirror carries a clock. A distant receiver knows the clock history and the outgoing vacuum energy flux. **A nonzero flux derivative at one event determines the missing release energy, hence the radial curvature along the observed trajectory.** Exactly steady thermal radiation permits two different geometries with identical clock history and identical outgoing derivative-field correlations. One reflected test signal distinguishes them.

## 1. Which interaction scales with redshift?

Use a static radial metric ds² = −F(x) du dv with x=(v−u)/2, F>0 and time normalised at infinity. Let v=P(u) be a timelike reflecting boundary. Put p=dτ/du and h=P′. Normalisation gives p²=Fh. For a free massless 1+1 scalar with Dirichlet reflection the outgoing field equals minus the incoming field at P(u). Its derivative satisfies

    j_out(u) = −h(u) j_in(P(u)).

The field itself has no factor h. A normalised temporal mode under change of variable acquires √h to preserve its squared norm. No universal coupling follows from redshift alone. For a radial timelike geodesic with conserved positive specific Killing energy E,

    2pE = F(1+h),    h = p/(2E−p),    F = p(2E−p).

Suppose a receiver drives the six weak bonds of the [clock square](CLOCK_QUENCH.md) with the returned coherent derivative signal. Bound each incident amplitude times its transducer gain by one in receiver units. The total weak interaction is bounded by ∫h du. This is a prescribed classical drive, omitting quantum noise, scattering and loading. It gives no general law of direct quantum exchange.

Use the earlier two profiles matched at p=1/10 and p′=−6561/400000, in the same reference mass units.

| Profile | One-way time ∫p du | Return interval ∫h du | Upper bound on absolute deviation from even odds at site 4 |
|---|---:|---:|---:|
| Schwarzschild infall, E=1 | 1084/2187 | ≤10840/41553 | 1.41 × 10⁻⁵ |
| Uniform proper acceleration in flat spacetime | infinite | 400/6561 | 2.29 × 10⁻⁹ |

For infall, h=p/(2−p)≤10p/19. For the rocket, F=1 gives h=p² and p=1/(10+6561u/4000). The last column uses (2/45)(∫h du)⁶ for a localised excitation with X-diagonal switches. The rocket can send indefinitely but only a finite interval of the original sender's signals can reach it and return.

## 2. What the vacuum field determines

Take a free conformal scalar with incoming vacuum, ℏ=c=1. At future null infinity the subtracted mean outgoing flux is −S/(24π). The outgoing derivative two-point function at separated points is −K/(4π), with the usual boundary prescription at coincidence.

    S = (h′/h)′ − (h′/h)²/2,
    K(u,s) = h(u)h(s)/(P(u)−P(s))².

Fractional-linear changes of P preserve both quantities. See [Good and Linder](https://arxiv.org/abs/2108.07451) and [Ford and Roman](https://arxiv.org/abs/gr-qc/0409093). The question here adds a marked geodesic boundary. [Relativistic positioning](https://arxiv.org/abs/gr-qc/0602015) gives classical context.

On an inward interval 0<p<E define a=p′/p, b=a′, c=a″, dr=F dx. Differentiating the metric and geodesic identities gives

    dr/du = p(p−E),   F_r = −2a,   R₂ = −F_rr = 2b/[p(p−E)].

R₂ is the curvature scalar of the radial metric, distinct from the four-dimensional Ricci scalar. Substituting h′=h(1+h)a gives

    S  = (1+h)b + (h²−1)a²/2,
    S′ = (1+h)D,     D = c − 3ab + a³ + 2aS.

At any event with S′≠0 we recover h=S′/D−1 and E=p(1+h)/(2h). Constant E carries this calibration along the same geodesic. An independently measured h or known E suffices too. At a turning point the formula for R₂ divides by zero. Arbitrary accelerated boundaries invalidate the conserved-energy hypothesis.

**Schwarzschild check.** Put M=1, E=1, z=√(2/r), p=1−z. Then z′=(1−z)z⁴/4, a=−z⁴/4 and R₂=4/r³. Substitution gives

    S  = −z⁷(4−3z²)/[8(1+z)²],
    S′ = −(1−z)² z¹⁰(21z²+48z+28)/[32(1+z)³].

The drift is nonzero for 0<z<1 but vanishes quadratically in p in the horizon limit. The inverse uses high derivatives and a ratio of small quantities. Exact identifiability gives no experimental precision guarantee.

## 3. An exact ambiguity with steady radiation

At a point with a≠0 the measured S gives a quadratic in h. There are at most two possibilities. If two distinct energies match throughout a connected interval, S′ must vanish throughout it. Subtraction gives 2b=−(h₁+h₂)a² and S=−(1+h₁)(1+h₂)a²/2, strictly negative wherever a≠0.

Here is a pair achieving the bound. Set w=exp(−u)/64 for u≥0. Use the same clock p=16w/(1+6w+w²) on both boundaries. Choose the advanced-time origins freely.

| Quantity | First geometry | Second geometry |
|---|---:|---:|
| E | 1 | 2 |
| P | −8w/(1−w) | −4w/(1+w) |
| h | 8w/(1−w)² | 4w/(1+w)² |
| R₂ | (3−p)/[4(1−p)] | (3−p)/[4(2−p)] |
| Limiting R₂ | 3/4 | 3/8 |

Indeed a=(w²−1)/(1+6w+w²), b=−p(3−p)/8 and S=−1/2 for both. Their kernels reduce to

    w(u)w(s)/(w(u)−w(s))² = 1/[4 sinh²((u−s)/2)].

This is the thermal outgoing derivative kernel at temperature 1/(2π) in natural units. Gaussianity gives equality of all outgoing derivative-field correlations on the interval. Incoming-outgoing cross correlations and responses to an injected probe lie outside this equivalence. The first mirror returns a larger derivative signal from the same constant incident derivative at every finite u.

**Existence of the metrics.** On each observed collar set F=p(2E−p) and integrate dr/dp=(E−p)/√[(2−p)(4−p)/8]. The positive smooth derivative makes p a good radial coordinate including at p=0. This gives dr/dτ=p−E and dt/dτ=E/F, the inward geodesic first integrals. Each F has a simple zero with F_r=2 at the horizon. In ingoing coordinates the metric −F dv²+2 dv dr is regular there. Past the observed outer end one can smoothly interpolate each positive F to 1. The two clocks have no earlier calibration at infinity.

These are classical geometries with a quantum test field. We supply the clock readout in a separate channel. Eternal flux would entail unlimited integrated energy with back reaction. The equality holds on finite subintervals too. No four-dimensional vacuum field equations are imposed.

## Verification

[ClockEcho.lean](ClockEcho.lean) imports [ClockQuench.lean](ClockQuench.lean). It checks the metric and derivative identities under the stated hypotheses, curvature uniqueness when flux changes, the two explicit gains, kernel and curvature comparison, Schwarzschild drift and both finite echo bounds. The conformal field law, exterior metric construction and physical transducer are analytical inputs.
