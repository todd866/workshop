# How much territory can one clock keep?

[Lean lemmas](ClockTerritory.lean) · [Checks](clock_territory.py) · Output · [Local field](CLOCK_LOCAL.md) · [First arrival](CLOCK_CONTEST.md) · [Seed formation](CLOCK_SEED.md)

In one calibration the founding clock keeps **more than 99.9% of directions with probability above 99.8%**, while almost surely losing part of **every open angular patch**. The two statements describe the same experiment, even in the infinite limit. A rival can take a very small piece of a large patch. Infinitely many such incursions can leave most of its area untouched.

The [earlier Poisson model](CLOCK_CONTEST.md) has a related effect. Here one quantum field supplies correlated probe outcomes. The probes also disturb the field. The calculation includes the disturbance from every earlier probe and bounds its mean energy in any ball of one Hubble radius.

## 1. The competition

Keep the expanding geometry, matched pairs and instrument of [Clock Local, §§1–5](CLOCK_LOCAL.md). Set H=ℏ=c=1, a=exp u, η=−1/a. Use a free minimally coupled scalar on the flat slicing of 3+1 de Sitter with squared mass M in [2,3]. Minimal coupling specifies which stress tensor we use. Write q=exp(−1), T=1−q and r=1/32.

* For every even n≥2 take a maximal set of directions on the unit sphere with chord spacing 3 exp(−n). Its size mₙ is between 4 exp(2n)/9 and 16 exp(2n)/9.
* At direction ω put one probe at (1−T exp(−n))ω on layer n and another at ω on layer n+1. These are comoving coordinates. Each samples the normalised average F of the field in a proper ball of radius r.
* A fresh vacuum probe with momentum P interacts by exp(−i√(2sⱼ) F P) on layer j, where sⱼ=r³gⱼ, gⱼ=g₀ exp(−pj), g₀>0, p≥0. This is the linear interaction convention of [Clock Monitor](CLOCK_MONITOR.md). The apparatus supplies the pulses. All gates operate, including those on territory already claimed. There is no feedback from the records to the gates.
* Assign a rival to the centre y of each probe found outside its vacuum. The founder loses a direction ξ if some rival beats it somewhere along that ray. Equal propagation speeds and irreversible first assignment give the strict test |ξ−y|<exp(−j). A beaten rival can be discarded for purposes of assigning winners. Ties stay with the founder.

The surviving set S lies on the sphere of limiting directions. Its fraction A=area(S)/(4π) measures how much of the angular front the founder protects all the way out. The probability is the joint measurement law of the probes. Every finite prefix is consistent under tracing out later probes. We can therefore take decreasing limits of the finite survival events. This neither supplies the founder nor derives a pre-existing clock from a timeless substrate.

| Dilution p | Fate of the founder in this array |
|---|---|
| 0 | A=0 almost surely. This leaves open exceptional rays. |
| 0<p≤2 | S has empty interior almost surely. For a centred Gaussian with uniformly bounded free ball variance, E[A]>0 for every finite g₀. |
| p>2 | For that Gaussian input there is positive probability of retaining the entire sphere by [the summable array bound](CLOCK_LOCAL.md). |

## 2. Rivals enter every open patch

Choose a cap of chord radius D in (0,2]. Once 3 exp(−n)<D/2, the net centres inside the cap cover its half-cap with neighbourhoods of chord radius 3 exp(−n). A cap of chord radius ρ has area πρ². Thus at least D² exp(2n)/36 matched pairs are centred in the cap.

By the field commutator bound, the absolute scaled commutator of each such pair is at least k exp(−pn), with k=min(1,g₀r³ exp(−p/2)/2)>0. The selected pairs commute across distinct directions in this block. The probability that all selected probes in the block stay in vacuum, given any earlier outcomes of positive probability, is at most

    exp(−k D² exp((2−p)n)/72).

This follows from the two-layer operator norm bound and asinh(x)≥x/2 on [0,1]. For this marginal move each unselected first-layer gate before the selected first layer, using equal-time commutativity. Absorb its unconditional channel into the input. The unselected second-layer gates can run last and be traced out. No independence of the field in the different regions is needed.

For p≤2 the conditional ceiling is bounded strictly below one, even at the endpoint. Apply it successively to disjoint blocks. Almost surely each fixed patch has incursions in arbitrarily late blocks, since either member of a pair can defeat the founder along its own direction. Use a countable basis of caps. The lost set is open by the strict distance test. Hence S is closed and nowhere dense almost surely. Later proposals need not establish new independent domains if an earlier rival has already won.

### At fixed strength almost all area is lost

Around each net direction draw a smaller cap of radius q exp(−n)/2. Both probes endanger every ray in that cap since T+q/2<1. The small caps in each block are disjoint. In any fixed cap of radius D, use the centres in the cap of radius D/2. For large n there are at least D² exp(2n)/144 such centres. Their small caps lie inside the original cap and occupy at least q²/576 of its area.

The union over any tail of blocks therefore has full spherical area. Otherwise its complement would have a density point, contradicting this uniform fraction in every cap about the point. Intersect the countably many tails. Almost every fixed ray falls in infinitely many of the small caps. At p=0 each encounter has conditional probability ≤exp(−k/2) of silence in the corresponding pair. Thus almost every ray has zero survival probability. Integrating over directions gives E[A]=0, and A=0 almost surely.

## 3. Why decreasing strength changes the area result

The area estimate depends on two counts. A whole layer grows like exp(2j), but at most **one probe per layer** can endanger a given ray. Likewise, at most one probe per earlier layer can affect a particular later ball of unit proper radius. At time u≥j the backward light cone from that ball, enlarged by the source radius, reaches comoving distance

    (exp(−j)−exp(−u)) + exp(−u) + r exp(−j) = (1+r) exp(−j).

In units of exp(−j), first-layer centre spacing is at least 3(1−T exp(−n))>2(1+r) for n≥2. Second-layer spacing is even larger. This argument includes the entire support of a later probe.

Assume the unperturbed field has uncentred second moments ≤V for all these averages. The free commutator cᵢⱼ=[Fᵢ,Fⱼ]/i is scalar and satisfies |cᵢⱼ|²≤4V² by Cauchy–Schwarz. Before gate i, conjugation by the earlier gates shifts Fᵢ by a sum of terms ±√(2sⱼ)cᵢⱼPⱼ. Here j labels the relevant earlier sites, at most one on each layer by microcausality. The incoming probe momenta are independent with zero mean and variance 1/2, so unconditionally

    B = Σⱼ≥₂ sⱼ = r³g₀ exp(−2p)/(1−exp(−p))    for p>0,
    ⟨Fᵢ,before²⟩ ≤ V + 4V²B.

The outgoing mean occupation hᵢ=sᵢ⟨Fᵢ,before²⟩ bounds the probability of any excitation of probe i. Sum only over sites capable of beating a fixed ray. A union bound, followed by area averaging, gives

    E[1−A] ≤ L = z(1+4z),    z=VB.

This bound needs no Gaussian assumption. For centred Gaussian inputs one can also prove E[A]≥exp(−L)>0, even at large L. Monitor the dangerous sites for the ray and trace out the others. The conditional variance qᵢ of √sᵢ Fᵢ just before each monitored interaction, given earlier monitored vacua, satisfies qᵢ≤hᵢ. Indeed the unmonitored update adds the whole conjugate kick covariance. The vacuum-conditioned update adds half that kick and subtracts a positive semidefinite term, preserving the comparison inductively by [the Gaussian update](CLOCK_MONITOR.md). Each conditional probability (1+2qᵢ)^(−1/2) is at least exp(−hᵢ). Multiply on finite prefixes and take limits. This proves a positive expectation. It does not guarantee positive area on every realisation.

### Example at the endpoint

Use M=2 and the conformal vacuum of χ=aφ, which here solves the flat massless wave equation. Its equal-time covariance for φ in proper coordinates is 1/(4π²|x−y|²), from the Fourier covariance 1/(2|k|) of χ. For two uniform points in a ball the separation density is 3x²/r³ times 1−3x/(4r)+x³/(16r³) on [0,2r], by the ball overlap volume. Integrating gives

    V = 9/(16π²r²) < 59.

With g₀=1/20 and p=2 we have B/r³<0.0011 and L≈1.88634×10⁻⁶. The coarser inequalities alone give L<2×10⁻⁶. Markov's inequality yields Pr(A>0.999)>0.998. The small number comes from the chosen field state, starting layer, smearing radius and coupling. It is an upper bound on loss in this model, with no observational calibration.

## 4. Energy deposited in the field

For a top-hat average with profile f=1/Vol(Bᵣ) inside the proper ball and zero outside, the interaction shifts the normal velocity of φ by ±√(2sⱼ) f Pⱼ. It leaves φ unchanged at the instant of the pulse. The canonical kinetic term and vacuum momentum variance give the mean work deposited in the scalar per site

    εⱼ = sⱼ/(2 Vol(Bᵣ)) = 3gⱼ/(8π).

The discontinuous kick has finite L² norm. Its subsequent displacement evolves as a classical free solution multiplied by the incoming probe momentum. When computing the unconditional difference in mean energy with and without these gates, all cross terms with the initial field or other kicks vanish. This is a finite excitation energy on each finite slice. It excludes energy retained by the apparatus and excludes conditioning on outcomes.

The mean work injected in the two layers of block n is

    3mₙ g₀ exp(−pn)(1+exp(−p))/(8π).

At p=2 it stays bounded above and away from zero. The sum of historic injections diverges. This sum is different from the energy present on any one slice in an expanding geometry.

### A bound uniform in the ball centre

Consider one displacement with initial energy Eⱼ. Put w=a δφ, use primes for conformal time, and set U=(M−2)a². Then

    w″−Δw+Uw=0,    wⱼ=0,    w′ⱼ=aⱼ² δφ̇ⱼ,    ‖w′ⱼ‖²₂=2aⱼ Eⱼ.

In the spatial Fourier transform write K=|k|²>0 and D=K+U. For each real or imaginary mode,

    (|ŵ|²+|ŵ′|²/D)′ = −D′ |ŵ′|²/D² ≤ 0.

Here D is nondecreasing. Its initial value is at least K. Multiply this bound by K and split w′ into v₁,v₂ using the multipliers K/D and U/D. Set b=‖v₁‖₂, c=‖∇v₂‖₂/√U (zero if U=0) and d=‖∇w‖₂. The squared multipliers obey (K/D)²+(K/U)(U/D)²=K/D for U>0. Plancherel gives

    b²+c²+d² ≤ ‖w′ⱼ‖²₂ = F.

The zero Fourier point has measure zero on ℝ³. For any ball of comoving radius R we have ‖f‖²_ball ≤ R² ‖∇f‖²₂/2. For smooth compactly supported f, integrate its derivative out along each ray from the centre. Cauchy–Schwarz gives |f(s)|²≤(1/s)∫ₛ^∞ t²|∂ₜf|²dt. Integrate against s²ds up to R and then over directions. Approximation gives the finite-energy version.

Use R=1/a. On this ball ‖w′−aw‖ ≤ b+√((M−2)/2)c+d/√2. Thus

    2a E_ball = ∫_ball [(w′−aw)²+|∇w|²+Ma²w²] d³x
              ≤ (b+√((M−2)/2)c+d/√2)² + (1+M/2)d²
              ≤ (M+3/2) F.

Only one site from each layer can contribute. Sum the expected energies of the individual kicks, including a pulse at u=j on the post-pulse slice. Uniformly over comoving centres y,

    sup_y Δ⟨E_ball(u,y)⟩ ≤ 3(M+3/2)/(8π) Σ_{2≤j≤u} gⱼ exp(j−u)
                        ≤ 3(M+3/2)/(8π) g₀ floor(u) exp(−min(p,1)u).

For p>0 the upper bound tends to zero. At p=0 the first sum is bounded by g₀/(1−exp(−1)). This estimates the supremum of the mean excess energy. It gives no pathwise bound on the largest fluctuation in a realised field. The argument does not cover a nonminimal stress tensor or rapid gravitational response. A self-consistent Einstein source would need the apparatus and a conserved total stress tensor.

## 5. Verification and open questions

[Lean](ClockTerritory.lean) checks 23 lemmas covering separation and cap arithmetic, the finite sums bounding fluctuations and ray losses, Gaussian probability comparison, the variance integral and calibration, kick normalisation, the mode derivative and monotonicity, Fourier split algebra and local energy inequalities. The field representation, packing, continuous probability arguments, spatial estimates and their application to the continuum are analytical arguments. These lemmas are not a formalisation of quantum field theory.

[Python checks](clock_territory.py) compare sequential conditioning with the joint probe covariance in 384 finite oscillator examples. A separate radial wave solver follows a displaced unit ball out to scale factor 16 for M=2, 2.5 and 3. At M=2 it compares the energy with direct quadrature of the exact outgoing pulse. The maximum relative energy error over five sample times fell from 3.37% to 1.68% to 0.84% on successive refinements. Individual time samples can converge unevenly. These are checks on implementation, independent of the inequalities.

The open question about the origin of time is sharper here. Can an initial interaction recruit neighbours and suppress new rival formation as the domain expands, using only the material in the substrate? The array imposes both the spreading rule and the weakening of new couplings. The [finite seed argument](CLOCK_SEED.md) allows arbitrarily rare recurrence under a supplied reversible law. Neither calculation derives a primordial clock or explains the Big Bang.

[Product-controlled probes](CLOCK_PRODUCT.md) replace the time-dependent gate strength with a fixed coupling to a shared oscillator. This gives inverse-area scaling of the mean work per site. Admitting even a weak local field can destroy that protection.
