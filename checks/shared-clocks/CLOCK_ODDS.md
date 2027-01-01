# How much does a growing clock say about expansion?

[Lean](ClockOdds.lean) · [Numerical checks](clock_odds.py) · Output · [Classical core](CLOCK_CORE.md) · [Founders](CLOCK_SEED.md)

On the free scalar branch, a comoving sphere grows while its expansion signal weakens. Their product, area times the dimensionless expansion signal, stays constant. A quantum measurement of the signal has a sign distribution that stays constant too. In a specific quantisation its log odds per dilation mode have the same coefficient as the apparent-horizon area law. A change of detector exposes how conditional this correspondence is.

The calculation begins with an expanding, homogeneous region. It leaves open how that region was prepared and whether one clock can recruit others. A longer interval of scalar evolution alone yields no sequence of independent experiments.

## Which sphere crosses in time?

Use the spatially flat homogeneous comparison solution in [the finite core](CLOCK_CORE.md). Take c=1, κ=8πG, α=√(κ/6). At entry to the zero-potential plateau x=1 the remaining comoving radius beyond which a disturbance could already have arrived is ρ=R−η★>0. For displacement X=x−1≥0 define E=exp(2αX), B=ρa★H★. Assume H★>0 and field velocity v>0. Then

    a = a★ √E,     H = H★ E^(−3/2),     η−η★ = (E−1)/(2a★H★).

Choose a fixed sphere of comoving radius r=sρ, 0<s≤1. Its area A and expansion signal Z obey

    A = 4πr²a² = A★ E,    Z = r a H = sB/E,     AZ = A★ sB.

Z refers to this fixed sphere. In CLOCK_CORE the radius used in the signal shrinks with the inward light cone. That distinction matters here. The entire fixed ball remains inside the homogeneous domain if r+η−η★<ρ, or E<1+2(1−s)B. The centre alone is protected for E<1+2B.

In a flat FLRW geometry the apparent horizon has physical radius 1/H. See [Cai and Kim](https://arxiv.org/abs/hep-th/0501055). This is a cosmological apparent horizon. A signal from the shell follows the separate null-ray condition above. There is a strictly future crossing Z=1 before any possible shell influence on the ball exactly when

    1 < sB,     (3s−2)B < 1.

Thus **two thirds of the remaining comoving radius** is the largest fraction for which every strictly future crossing is protected. That fraction encloses 8/27 of the remaining volume. For any s>2/3 choose B=2/(3s−2) to violate protection. At s=2/3 the margin in X tends to zero as B grows. These are statements about the comparison solution, with the sharpness taken over positive budgets B. Losing protection only ends the causal guarantee. At a protected crossing the conserved product AZ equals the actual crossing area A×.

## Canonical normalisation

Use a single homogeneous gravitational degree of freedom and a homogeneous scalar, with comoving integration volume W>0 and unit lapse. This reduced system omits gradients, boundary degrees of freedom, the taper and the gravitational field outside. The gravitational and scalar momenta and Hamiltonian constraint are

    pₐ = −6Wa²H/κ,     pₓ = Wa³v,
    C = −κpₐ²/(12Wa) + pₓ²/(2Wa³) = 0.

The scalar serves as relational time on a monotone branch, a familiar choice in [quantum cosmology](https://arxiv.org/abs/gr-qc/0604013). We use ordinary Schrödinger quantisation of the reduced variables here. Write f=(4πr³/3)/W, β=κf, and P_A=a pₐ/(2A). Then

    Z = −β P_A,     {A,Z} = −β,
    pₓ = −α a pₐ = −2α A P_A,    AZ = 3α f pₓ.

The second line selects H=αv. For positive v this gives expansion. Simultaneously reversing v and H also satisfies this branch equation.

The area coordinate is special for this particular signal. A point transformation Q(A) has P_Q=P_A/Q′(A), so Z is a constant times P_Q precisely for constant nonzero Q′. Fixing W to the ball's comoving volume makes f=1. That is a modelling choice. A rescaling of comoving coordinates scales W and r³ together and leaves f unchanged. Varying the volume assigned to a homogeneous quantum degree of freedom actually changes the prescription.

## Two different sign questions

On L²((0,∞),dA) let P_A denote the formal expression −iℏ∂_A. Use the symmetric generator D=(AP_A+P_AA)/2 and K=−D/ℏ. The unitary change to q=log(A/A₀), χ(q)=√A ψ(A) takes K to i∂_q, with its self-adjoint domain on the real line. Solve the selected first-order constraint pₓ+2αD=0,

    iℏ∂_X ψ = 2αDψ,      ψ_X(A) = E^(−1/2) ψ₀(A/E).

For χ(q)=∫ c(k) exp(−ikq) dk/√(2π), the charge pₓ is 2αℏk. Restricting to k>0 selects increasing field and expanding classical orientation. A spectral measurement of K has positive sign with certainty there.

A second measurement reads Z as the Fourier momentum of area. Momentum on a half-line needs a measurement prescription. Use the [half-line momentum POVM](https://arxiv.org/abs/0710.1724) obtained by extending the wave by zero on A<0 and measuring full-line momentum with the sign convention

    ψ̂(z) = (2πβℏ)^(−1/2) ∫₀^∞ exp(+izA/(βℏ)) ψ(A) dA.

Thus ψ̂_X(z)=√E ψ̂₀(Ez). The probability of a positive sign is unchanged at every X. For a fixed b>0 the chance of exceeding b equals the initial chance of exceeding Eb and tends to zero. A sign and a signal above a finite threshold carry different information. These are alternative measurements on identically prepared states. They do not describe successive invasive observations of one system.

## Sign probabilities

The half-line sign projection is known. See [Kiukas and Werner, Eq. 27](https://arxiv.org/pdf/0912.3740#page=9), with a different normalisation of the dilation coordinate. For completeness, a log mode gives a power A^(−1/2−ik). Using an exponential convergence factor exp(−δA) in the Fourier integral gives Γ(u)(δ−iz/(βℏ))^(−u), with u=1/2−ik. On the two signs of z, changing to log |z| and taking the boundary values gives the multipliers, up to phases of unit modulus,

    m±(k) = Γ(1/2−ik) exp(±iπ/4 ±πk/2)/√(2π).

The mode calculation represents the L² operator identity. One may first use smooth c of compact support, taking δ down to zero on compact z intervals away from zero and using L² convergence of the damped transform. Plancherel on log |z| and density then extend the identity to packets. Since |Γ(1/2−ik)|²=π/cosh(πk), the negative effect has multiplier

    w₋(k) = 1/(1+exp(2πk)),     Pr(Z<0) = ∫ |c(k)|² w₋(k) dk.

Negative readings occur even in the positive spectral subspace. They represent the statistics of this particular measurement. There is no transition to a contracting universe in the solution.

The classical A×=AZ corresponds by symmetric ordering to −βD=βℏK. As an operator this is a conserved charge. Calling it a crossing area requires the classical trajectory and causal checks above. We have not constructed a quantum event at which A and Z take simultaneous sharp values. With this qualification the **mode** identity is

    log(w₊/w₋) = 2πk = A×/(4Gℏ f).

For a matched cell (f=1) the coefficient equals the usual [apparent-horizon entropy coefficient](https://arxiv.org/abs/hep-th/0501055) in units of k_B. Its origin here is a product of 2π from a half-line Fourier projection and 1/(8πG) from the canonical normalisation. The calculated quantity is log odds. No heat bath, entropy count or quantum gravity theory follows from equality of these coefficients.

## Packets and controls

Individual dilation modes are generalised eigenfunctions. A normalised packet averages probabilities. On x≥0 the error 1/(1+exp x) is convex. Thus for a positive-k packet of finite mean with negative-sign probability at most ε∈(0,1/2),

    ⟨βℏK⟩ ≥ 4Gℏ f log((1−ε)/ε).

This follows by integrating the supporting tangent at the mean. Lean verifies the tangent and the finite weighted bound. The continuum application uses the spectral calculation above. The bound concerns a single readout of expansion. The [weak-kick limit](CLOCK_CORE.md) concerns distinguishing two opposite initial scalar kicks, which can have identical expanding geometries.

Two controls test the calibration.

* Multiplying a wave by (A/A₀)^(±iu) with equal probabilities shifts the mode coordinate by ∓u. The average error can only increase on k≥0. For r=exp(2πk) and t=exp(2πu), twice the increase is r(r−1)(t−1)²/((1+r)(1+rt)(t+r)).
* An increasing Q proportional to A^γ, γ>0, preserves the classical momentum sign. Reading the sign of −P_Q with its own half-line Fourier measurement scales the mode coordinate to k/γ, since log Q=γ log A+constant. The choice γ=3/2 corresponds to volume. Changing the observable this way differs from merely rewriting the same measurement in another coordinate.

For a packet uniform in spectral probability on k∈[0.4,0.6], the negative-sign probabilities are 4.384445% for area, 11.186807% for volume and 25.099415% for area with equal shifts ±0.5. [The script](clock_odds.py) checks the band formula against the Fourier sign kernel. For a band of centre m and half-width d, the autocorrelation in log area gives

    Pr(Z<0) = 1/2 − (1/(2π)) ∫₀^∞ sin(mt) sinc(dt) / sinh(t/2) dt,

where sinc(y)=sin(y)/y. Symmetric shifts insert cos(ut). A second check uses waves √2 exp(−A) A^(−im) in dimensionless units with both signs of k. Their Fourier intensity is proportional to exp(2m arctan z)/(1+z²) and the k density is 1/cosh(π(k−m)). The tests compare the negative Fourier half to spectral averaging. The reported gaps are numerical checks, without interval error certification.

## Scope of the checks

[ClockOdds.lean](ClockOdds.lean) checks the classical crossing and its sharp uniform fraction given the scaling formulas, canonical identities, scalar log odds, convexity and finite packet bound, symmetric shift inequality and coordinate comparison. The GR reduction, quantisation, Fourier operator identity, continuous packet argument and physical interpretation lie outside those formal proofs. No quantum state is supplied by the seed mechanism. The sign distribution cannot by itself give the probability of a successful clock origin.
