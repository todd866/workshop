# How much of the founding signal can the entire front still read?

[Lean lemmas](ClockShell.lean) · [Numerical checks](clock_shell.py) · Results · [Probe model](CLOCK_PRODUCT.md) · [Competition geometry](CLOCK_TERRITORY.md)

The previous contest assigns a permanent label on first arrival. It measures how much territory escapes rival proposals. Here we remove the permanent label and ask what the expanding front itself can still tell us about a sign encoded in the original field.

**A fixed sign becomes unreadable even if every late receiver can pool its data.** For the free scalar and coherent preparation below, the best possible single-copy success probability, with equal priors, is

    P* = 1/2 + 2√π |A| / √n + O(1/n).

Here n is the number of e-folds at which access starts. The amplitude A is that of the rescaled field χ, in units H=ℏ=c=1. The number of receivers grows as exp(2n). The shared vacuum fluctuations matter. For a fixed shape of the initial wave, keeping a fixed success probability strictly between 1/2 and 1 requires initial signal energy of order n. One suitably weighted array of signed readings attains the leading limit.

This statement concerns passive retention of a signal in a specified quantum field. No early readout is carried forward. A memory, a self-sustaining source or a change in the field dynamics could give a different answer.

## 1. Which information is available?

Use the minimally coupled scalar with m²/H²=2 on the expanding 3+1 de Sitter flat patch of [Clock Local](CLOCK_LOCAL.md). In conformal time η=−exp(−u), with a=exp u, the rescaled field χ=aφ obeys the ordinary massless wave equation. Use the flat vacuum for χ. Its Cauchy data extend through η=0 as auxiliary Minkowski data. This is a way to calculate the algebra available to the physical probes. No physical measurement at future infinity is assumed. For the conformal reduction see [Pérez-Nadal, Roura and Verdaguer](https://arxiv.org/pdf/0806.2634#page=6).

Encode the two signs by smooth, compactly supported coherent data on the auxiliary plane. In a fixed neighbourhood of the unit sphere, the mean χ is ±A and the mean χ′ is zero. Evolve back to one fixed finite preparation slice. This gives two finite-energy preparations and keeps the shape fixed as access is delayed. A spatially constant proper field φ at arbitrarily late times would be a different preparation.

Every [matched probe](CLOCK_TERRITORY.md) on layer j≥n has support within exp(−j)/32 of its centre in comoving coordinates. Its centre lies within exp(−j) of the unit sphere. Free propagation to η=0 enlarges that support by at most exp(−j). Thus **all** those field operators, at all those times, belong to the Cauchy algebra of

    Sₕ = {x : 1−h < |x| < 1+h},    h=3 exp(−n).

An experiment may use arbitrary joint effects, fresh ancillary systems, storage after the cut and adaptive processing confined to those field accesses. The induced effects are in the shell algebra. An unbounded sequence of contacts is covered by taking the von Neumann closure. The ancillas must initially be independent of the signal, or carry no further information beyond that accessible through this algebra. Granting global pooling is generous in an expanding universe. No claim is made that one observer can collect all the records.

**A symmetry check on the old readout.** If the only difference between two preparations is the sign reversal of F, then flipping F and every probe's position and momentum preserves each gate F G P (or F P). Here G is a separate controller unchanged by the reversal. The probe vacuum and vacuum versus nonvacuum tests are invariant. Their entire joint click history therefore has identical probabilities for both signs, even with earlier backaction. The old survival statistic can never, by itself, show transmission of this sign.

## 2. Exact optimum for a shell

First consider all equal-time measurements in a general annulus a<|x|<b with 0<a<b. Here a and b denote radii. Let Q(r) be r times the angular average of χ on the sphere of radius r. All expressions with sharp radii are kernels under radial smearing. Angular integration of the vacuum covariance 1/(4π²|x−y|²) gives

    Cov(Q(r),Q(s)) = log((r+s)/|r−s|)/(8π²).

The singularity on the diagonal is logarithmic. Different angular sites are correlated even when their supports are disjoint.

### A weight that sees all of the constant displacement

Define

    J(r) = 1/√((a²−r²)(b²−r²))                    for 0<r<a,
    λ = ∫₀ᵃ r² J(r) dr / ∫₀ᵃ J(r) dr,
    D = (a²+b²)/2 − λ,
    w(s) = (s²−λ)/√((b²−s²)(s²−a²))             for a<s<b,
    Z = ∫ₐᵇ s w(s) ds = πD/2,
    Y = ∫ₐᵇ w(s)Q(s) ds / Z.

The substitution s²=a²+(b²−a²) sin²θ gives Z. Since 0<λ<a² the radial weights s w(s)/Z are positive and integrate to one. The singularities at each edge are integrable. The logarithmic energy is finite, as seen after the same sine substitution. Cutting off the edges and smoothing gives convergence in the vacuum one-particle norm. Hence Y, through its spectral projections, is an allowed shell observable.

The key identity is

    ∫ₐᵇ log((r+s)/|r−s|) w(s) ds = πr,        a<r<b.

For a proof take the real part of the boundary value of the analytic integral with log(s+z)−log(s−z), approached from above. Differentiation off the cut and substitution x=s² give

    ∫_{a²}^{b²} (x−λ)/(x−z²) dx / √((b²−x)(x−a²))
      = π + π (z²−λ)/√((a²−z²)(b²−z²)).

Use the branch positive at zero, continued from there. For 0<z<a the arcsine resolvent on the right follows by the sine substitution and t=tan θ, giving the integral of 2/[(a²−z²)+(b²−z²)t²] over t>0. Analytic continuation gives the formula off the cuts. Integrate from 0, where the potential vanishes. The excess over π in the derivative integrates to zero up to a by the definition of λ. It is purely imaginary from a to b. The inverse square root at a is integrable. The real boundary value of the original integral is obtained by local integrability of the logarithm against the weight, proving the identity.

Consequently throughout the shell, in the distributional sense,

    Cov(χ(x),Y) = Var(Y) = V(a,b) = 1/(4π²D).

Every other linear field average with unit response has covariance V with Y. Its excess variance is the variance of its difference from Y. This proves minimal variance among those averages.

### Why the same weight controls arbitrary quantum measurements

Define the root affinity as the infimum over measurements of the classical overlap ∫√(p₊p₋). For the two coherent hypotheses on the annulus it is exactly

    F_root = exp(−A²/(2V)).

The Y measurement gives ordinary Gaussians N(±A,V) with this overlap. Conversely, write Y=√V (a_f+a_f†) in its normalised one-particle mode f. The global coherent states of amplitudes ±A/(2√V) in f have precisely the required shift inside the annulus. Indeed their mean field is ±A Cov(χ(x),Y)/V and the mean conjugate momentum is zero. They have the same covariance as the vacuum. They therefore agree with the two given states on every shell Weyl operator. Any measurement in the shell has overlap at least the absolute inner product of these two global extensions, by Cauchy–Schwarz applied to its effects. That inner product equals the displayed number. The argument uses no density matrix for an infinitesimal spatial region. See also [coherent states on CCR algebras](https://arxiv.org/abs/1901.02366) for related operator methods.

This optimises root affinity exactly. Minimum single-shot sign error is a separate optimisation.

## 3. What even an optimal sign reader can do

For this section take A≥0, h small, L=log(1/h). Write Vₕ=V(1−h,1+h). The bounds and their constants can be obtained without special functions. For a general annulus of centre radius c and half-width d, with a=c−d, b=c+d and d<c/2,

    log(a/d) / b² ≤ 8π² V(a,b) ≤ [log(b/d)+3/2] / c².

The lower bound averages the minimum logarithmic kernel against the positive normalised weights. The upper bound tests the uniform radial average of Q divided by c. The constant 3/2 is the mean of −log|x−y| for independent uniform points in [0,1]. Thus 8π² Vₕ=L+O(1).

A sharper check gives 8π² Vₕ=L+log 4+O(hL²). To see this set k=a/b and δ²=1−k². Substitution r=a sin θ gives D=b² E/K−(b²−a²)/2, where K and E are the complete elliptic integrals with modulus k. With tan θ=sinh t,

    K = ∫₀^∞ dt / √(1+δ² sinh²t),
    E = ∫₀^∞ √(1+δ² sinh²t) dt / cosh²t.

Replacing sinh t by exp(t)/2 in K changes the squared denominator by at most δ²/2, hence the integral by O(δ²K). The replacement integral is asinh(2/δ). Rationalising the numerator gives 0≤E−1≤δ²K. For a=1−h and b=1+h use δ=2√h/b in 2/D to get the expansion.

### An exterior measurement bounds the quantum advantage

Let Φ be the standard normal distribution function. Measuring Y and taking its sign gives success Φ(A/√Vₕ). A general measurement could do better. A useful upper bound comes from **outside** the measured shell.

Take the coherent extensions of §2 for the thicker shell |r−1|<3h, with variance V_w. Choose another optimal average Y_e in 1+2h<r<1+3h with variance V_e. This observable commutes with every effect in the original shell. Split the thick-shell extension into its component in the Y_e mode and its orthogonal remainder. The component has real amplitude ±A/(2√V_e), since the mean there is ±A and the equal-time covariance is real. The orthogonal coherent amplitude has squared norm

    y² = A² (1/V_w − 1/V_e)/4.

The spectral representation of the single exterior quadrature makes any commuting effect a family of effects on the remaining modes, indexed by the quadrature value. Granting the reader that value plus arbitrary access to those other modes can only improve success. Its classical contribution is bounded by the Gaussian sign test. The additional advantage is bounded by half the trace distance of the two pure residual states, by the triangle inequality for the resulting classical and quantum pair. In particular

    Φ(A/√Vₕ) ≤ P* ≤ Φ(A/√V_e) + ½√(1−exp(−4y²)).

There is also the simpler upper bound ½+½√(1−exp(−A²/Vₕ)) from the global extensions. The numerical table takes the better upper bound.

Both 8π²V_w and 8π²V_e are L+O(1). Their inverse-variance difference is O(1/L²), so the residual term is O(A/L). For L≥6 the elementary bounds above give 1/V_w ≤ 8π²(1+3h)²/(L−3) and 1/V_e ≥ 8π²/(L+3). Their difference is at most 160π²/(L−3)². The two useful regimes follow.

* With fixed A, P*=1/2+2√π A/√L+O(1/L).
* With A/√L→α finite, P*→Φ(√8 π α). For 90% success the limiting A²/L is [Φ⁻¹(0.9)]²/(8π²) ≈ 0.0208. This is a signal-amplitude coefficient. Its conversion to energy depends on the initial wave profile.

For A=0.05 the ideal shell gives the following illustrative probabilities. L measures inverse shell thickness. The causal upper shell from §1 uses L=n−log 3.

| L | Explicit measurement | Ceiling for any measurement |
|---:|---:|---:|
| 10 | 55.24% | 56.56% |
| 100 | 51.76% | 52.05% |
| 1,000 | 50.56% | 50.59% |

Entries are rounded numerical evaluations. No astronomical data are used.

## 4. Can a local array attain the leading term?

The shell algebra already bounds every late reader from above. For a matching lower bound, use the outer centres on a single second layer j=n+O(1) from the [existing array](CLOCK_LOCAL.md). Put q=exp(−j). They form a chord net of covering radius d=3 exp(1) q. Give each centre weight pᵢ equal to its spherical Voronoi area fraction. Then pᵢ≤d²/4 and Σ pᵢ²≤d²/4.

Read signed positions with the linear gate exp(−i√2 λ Fᵢ Pᵢ), λ fixed and nonzero. Divide each output by √2 λ q and sum with weights pᵢ. The result is the weighted sum of χ averages in balls of comoving radius rq (r=1/32), plus independent Gaussian noise of variance Σ pᵢ²/(4λ²q²)=O(1). The equal-time field averages commute. The signal means are exactly ±A at sufficiently late j by finite propagation from the constant auxiliary data.

To bound the field variance, draw two independent uniform directions. Replace each by its cell centre, then by a uniform point in the corresponding averaging ball. Their original chord distance s has density s/2 on [0,2]. The change in distance is at most B=2(d+rq).

* For s≤2B the probability is B². Every covariance between ball averages is bounded by the single-ball variance 9/(16π²r²q²). This part contributes O(1).
* For s>2B use 1/(s−B)²≤1/s²+8B/s³. Integration against s/2 gives ½ log(1/B)+2−2B. Multiplying by 1/(4π²) gives j/(8π²)+O(1).

Thus the actual signed array achieves variance at most n/(8π²)+O(1). With the shell upper bound this proves both leading success limits for the front. The bounded term can be very large for small probes or weak coupling. These limits are not estimates of convergence speed at realistic expansion factors. The construction uses fresh signed probes, without the older click-only rule.

## 5. A wider obstruction and its limits

For any two fixed normal states of this free field in the vacuum representation, the best discrimination advantage on the shrinking shells tends to zero, without a universal rate claimed here.

One way to see this is to remove a neighbourhood of the unit sphere from smooth Cauchy data at arbitrarily small cost in the one-particle norm. Its squared norm is proportional to the sum of the homogeneous Sobolev norms squared of order 1/2 for field data and −1/2 for momentum. For the field, extend into an auxiliary half-space with coordinate z≥0 and put ρ²=(|x|−1)²+z². Use a factor equal to one for ρ≤h, zero for ρ≥b₀<1 and log(b₀/ρ)/log(b₀/h) in between. Its Dirichlet energy in the half-space is O(1/log(b₀/h)) since the transverse area element is proportional to ρ dρ. Multiply by a fixed smooth extension of the data. The other gradient term vanishes by dominated convergence. The trace bound follows from the [half-Laplacian extension formula](https://arxiv.org/abs/math/0608640). For the momentum the removed piece goes to zero in L¹ and L², which controls its order −1/2 norm by a low and high momentum split. Smooth approximation away from the sphere gives the density claim.

Weyl operators with data supported away from the sphere therefore generate the full irreducible vacuum algebra. Any ultraweak cluster point of a family of effects on shrinking shells commutes with them all and must be scalar. If two fixed normal states stayed distinguishable by some fixed margin, take such a subnet of separating effects using ultraweak compactness of the unit ball. Normality preserves the margin at the limit, impossible for a scalar. This argument covers varying joint measurements. It does not cover inputs prepared afresh with increasing energy or external copies correlated with the sign.

The physical distinction is between keeping rivals out and preserving an accessible phase. A programme that claims a lasting clock from this free field needs to explain how a new readable copy is made before the original becomes inaccessible. The free-field argument does not rule out active recruitment or gravitational backreaction. The expansion, the three spatial dimensions and the two initial signs were supplied.

## Verification

[ClockShell.lean](ClockShell.lean) checks 27 lemmas covering localisation, the angular covariance integral, mass and resolvent calculations, normalisation, Gaussian affinity, variance and error comparisons, asymptotic estimates, cap integration and parity algebra. The analytic continuation, quantum representation, shell optimisation, extension and limiting operator arguments are written mathematics. Lean has not verified the end-to-end field theorem.

[The NumPy checks](clock_shell.py) integrate the potential independently at 35 interior points across five shells, compare its variance with direct discretised minimisation up to 512 radial cells, evaluate the finite success bounds and compare cross-correlations on arrays of up to 8,192 sites. The last control uses Fibonacci directions and equal weights, distinct from the Voronoi net in the argument. The diagonal is large for the selected smearing radius. The cross term isolates the logarithm. See recorded numerical results.

[Varying the mass](CLOCK_MASS_TRACE.md) puts this loss at the borderline for a spherical front. A lighter free field can retain a classical sign from a compact radial kick. The corresponding ring loses the sign for squared masses from 5/4 through 2 in Hubble units.
