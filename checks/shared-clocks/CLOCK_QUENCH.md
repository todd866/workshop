# Which clock relationships can actually form?

[Equilibrium square](CLOCK_LOOPS.md) · [Lean](ClockQuench.lean) · [Certificate](clock_quench.py) · Output

The four-station square has an equilibrium with **99.76% even parity**. Starting with four fully random, independent switches, the closed dynamics of exactly the same Hamiltonian keep even parity between **49.73% and 50.27% at every time**, for any independently prepared matter state in the one-excitation sector.

One can supply a different resource. A three-switch correlation, invisible in every pair of switches, can bias the four-switch outcome in either direction. Even in that case, strong redshift can limit how much of the relationship can form. A bound in terms of accumulated interaction strength makes this last statement precise.

## 1. What is being compared?

Use section 2 of [Clock loops](CLOCK_LOOPS.md) with one mobile excitation, four quantum switches and twelve matter sites. Set ℏ=1. Clock rates around the square are α = (1,p,3/4,p/2). At edge k the three sites numbered 3k, 3k+1, 3k+2 are the outgoing port, relay and incoming port. Their energies are 2(αₖ−1), 1 and 2(αₖ₊₁−1). The hopping terms to the next site are the negatives of αₖ, αₖ₊₁, αₖ₊₁, respectively, read cyclically. Multiply the hopping on bonds 0,4,6,10 by Z₀,Z₁,Z₂,Z₃, respectively. Include −Γ Σ Xₖ.

Read the four signs Zₖ together. W = Z₀Z₁Z₂Z₃ is their product, r its expectation, q=(1+r)/2 the probability of even parity. The Hamiltonian has no term proportional to W. We examine the freely evolving state, with no bath, measurement or feedback during the run. The previous Gibbs comparison used β=2²⁰. All numerical comparisons here use p=1/4 and Γ=2⁻²⁰ unless stated otherwise.

### The same low-order inputs can yield different collective outcomes

Start the excitation at relay 4. All the switch preparations below give all 16 Z patterns with equal probability initially. All have mean energy 1. Time 587500 was selected after exploring the dynamics. The final column averages over arbitrarily long times.

| Switch preparation | Even at 587500 | Mean even |
|---|---:|---:|
| Fully mixed I/16 | 49.99982% | 49.99993% |
| Uniform given X₀X₂X₃ = +1 | 45.894% | 47.869% |
| Uniform given X₀X₂X₃ = −1 | 54.106% | 52.131% |
| Pure X signs (+,−,−,+) | 89.773% | 70.743% |
| Pure X signs (−,+,+,−) | 10.226% | 29.257% |

The middle two preparations are (I ± X₀X₂X₃)/16. They agree on **every one- and two-switch density matrix**, and both have entropy three bits. They are mixtures of product states. Their difference is one three-body relationship. The last two preparations have stronger effects but a single X reading can distinguish them.

For all rows, every proper subset of the Z readings stays uniform. The complete distribution at time t is

    Pr(s) = [1 + r(t) ∏ₖ sₖ] / 16.

Hence the Z outcome entropy is 3 + h₂(q) bits, where h₂ is binary entropy. The entropy of the whole quantum state is constant. There is no erasure in this calculation. Neither a durable record nor a direction of time follows from parity bias alone.

## 2. Why the square takes six weak hops

In the X basis let a negative eigenvalue be bit 1. A signed hop flips the appropriate bit. The cumulative flip masks before sites 0 through 11 are

    f = (0,1,1,1,1,3,3,7,7,7,7,15).

For basis state (j,m) set c=m XOR fⱼ. If c<8, take ring c and position j. Otherwise take ring (c XOR 15) and position j+12. A forward step stays in the same ring, advancing by one modulo 24. The matrix is real symmetric. The full product W acts by the half-turn j ↦ j+12. Every nonempty proper product of Z operators sends a ring to a different ring. Thus a state diagonal across rings gives the stated Z distribution. This includes a localised excitation and any X-diagonal switch mixture.

Let p(s) ≥ 0 bound the strengths of all six slow hops per circuit, and put

    A(t) = ∫₀ᵗ p(s) ds.

Here p is expressed in the reference hopping units. We allow continuous variation of the couplings, arbitrary on-site energies and arbitrary speeds inside the components below, preserving the ring structure. With a single occupied starting site and X-diagonal switches, for t ≥ 0,

    |r(t)| ≤ min(1, (8/45) A(t)⁶).

For the starting relay 4 the constant improves to **4/45**. The estimate holds for each pure X string separately.

**Proof.** Delete the weak bonds 1,2,3,7,8,9 and their copies on the second lap. The doubled ring becomes a cycle of 12 components connected by the deleted links. Let P_d project onto components at distance d from the starting component, d=0,…,6. The half-turn exchanges layers d and 6−d.

For d≥1, restrict the evolution to the tail of layers d through 6. It starts empty. Its internal Hamiltonian is Hermitian. Duhamel's formula bounds its norm by the integral of the incoming norm from layer d−1. Across the interior cuts the two bonds have disjoint endpoints, giving operator norm at most p(s). At the first and last cuts the bonds can share an endpoint, giving at most √2 p(s). If the starting component contains at least two sites, so does the opposite one, and the bound is p(s) throughout. This holds for site 4, in the component with sites 4 through 7.

Induction, integrating p(s) A(s)ⁿ/n! at each step, gives

    ‖P_d ψ(t)‖ ≤ b_d A(t)^d / d!,
    b = (1,√2,√2,√2,√2,√2,2) or (1,1,1,1,1,1,1).

Sum the products of opposite layer norms. The coefficient is at most max_d(b_d b_{6−d}) times 2⁶/6!. Convexity extends the estimate to mixtures. In particular A≤1/2 implies |q−1/2|≤1/1440 at site 4, even when the internal frequencies are arbitrarily large.

### The sixth power can actually occur

For a fully mixed switch input at site 4, constant p and Γ=2⁻²⁰, direct differentiation at t=0 gives

    r⁽ᵏ⁾(0) = 0 for 0≤k<16,       r⁽¹⁶⁾(0) = 743013 p⁶ / 2⁴⁸.

The script evaluates the commutator expansion with exact fractions. For each initial basis vector v, the even derivative k sums (−1)^(k/2+j) binom(k,j) ⟨Hʲv, W H^(k−j)v⟩ over j. Average all 16 inputs. Odd derivatives vanish by real symmetry. As the matrix is affine in p, 17 rational evaluations determine every polynomial through degree 16. At Γ=1/4 changing the starting site from 4 to 0 even reverses the initial sign.

For fixed t the finite matrix exponential is analytic in p. The bound above kills all powers below six, and the sixteenth derivative shows that the p⁶ coefficient is nonzero for all sufficiently small fixed positive t. The sixth power thus appears both here and in [equilibrium](CLOCK_LOOPS.md), with a common path-counting explanation. The time powers and coefficients differ. This exponent depends on the graph.

## 3. A falling emitter and a receding rocket

A clock can slow indefinitely relative to another while still contributing unlimited proper time. Compare two one-way signals. Use G=c=1, measure receiver time s in units of a mass M, write p=dτ_emit/du_receive, and choose the reception origin so p(0)=1/10.

* For **radial free fall from rest at infinity** in Schwarzschild, outgoing light has constant retarded time u=t−r*. With z=√(2M/r), dr/dτ=−z, dt/dτ=1/(1−z²), and dr*/dr=1/(1−z²). Thus p=1−z, and dp/ds=−p(1−p)⁴/4. Integration gives

      ∫₀ˢ p(v) dv = R(p(0)) − R(p(s)),    R(x) = (4/3)[(1−x)⁻³−1].

  At the horizon limit the integral approaches **1084/2187**, the remaining exterior proper time in units of M. The infaller crosses in finite proper time. See [Hirata, Lecture XVIII, section II](https://hirata10.github.io/ph6820/lec18_horizon.pdf).

* For **constant proper acceleration away from a resting receiver** in flat spacetime, the return light ray reaches the origin at u=t+x. With rapidity η, du/dτ=exp(η) and dη/dτ=a/M, where a is dimensionless. Take exp(η₀)=10 and a=6561/4000. Then

      p(s) = 1/(10+a s),          ∫₀ˢ p(v) dv = log(1+a s/10)/a.

  This integral grows without bound. See [the constant-acceleration worldline](https://math.ucr.edu/home/baez/physics/Relativity/SR/Rocket/rocket.html).

Both received frequencies tend to zero. Even their **initial slopes agree**, at −6561/400000. The difference lies in how much source proper time can still contribute to reception. A stationary exterior source at a fixed nonzero lapse would also provide unbounded accumulated time.

**Conditional bridge.** Suppose the network starts at site 4 at reception time zero, with X-diagonal switches. Suppose the six slow hopping strengths in receiver units are bounded by λp(s), with λM=1 in physical units. Then A≤1084/2187<1/2 for the infall profile and the even probability stays within 1/1440 of one half forever. For the rocket the corresponding upper budget diverges, so this particular obstruction disappears. No positive bias follows from that divergence.

The weak-link prescription is an extra physical hypothesis. A received frequency ratio alone does not determine exchange strength. We have used the two profiles to drive bounds on a finite Hamiltonian. We have not derived a two-way, instantaneous exchange law between separated worldlines from relativity. Field propagation, other couplings, bath preparation and back reaction could change the result. Uniform rescaling of the entire Hamiltonian merely changes the evolution parameter. Selectively weakening links changes the comparison. The calculation assumes spacetime and an evolution parameter throughout.

## 4. Why waiting forever can fail even at constant rates

Now fix p=1/4 again. With any initial matter state ρ in the one-excitation space and independent switches I/16, the expectation is Tr(ρ K(t)), where

    K_ab(t) = (1/16) Σ_m ⟨a,m| U† W U |b,m⟩.

Here U=exp(−iHt). This Hermitian matrix vanishes entrywise whenever fₐ XOR f_b is neither 0 nor 15, by sector orthogonality. Otherwise let b′=b for 0 and b′=b+12 for 15. In sector k let v_{ai} denote the real component at position a of normalised eigenvector i and Eᵢ its eigenvalue. Write Mᵢⱼ=Σ_l v_{li} v_{l+12,j}, with positions modulo 24. For each k the two complementary starts give the coefficient

    Cᵢⱼ = (v_{ai} v_{b′j} + v_{a+12,i} v_{b′+12,j}) Mᵢⱼ / 16

of exp(i(Eᵢ−Eⱼ)t). Combine the two terms **before** taking absolute values. For each entry use |Σ_{k,i} Cᵢᵢ| + Σ_{k,i≠j} |Cᵢⱼ|. This estimate allows all off-diagonal phases to align at once. No extrapolation from sampled times is involved.

The largest resulting diagonal bound is below 0.000013. This covers all incoherent site mixtures. The largest absolute row sum bound is below 0.0054. By Hermiticity this covers even coherent superpositions and all their mixtures. Thus the cold equilibrium parity is inaccessible from this entire family under the closed Hamiltonian. This argument does not exclude other preparations, controls or reservoirs.

### How much information would an alternative preparation need?

Let σ be any joint input, with matter marginal ρ and switch system S. Compare σ to ρ ⊗ I/16 under the same unitary and binary W measurement. In bits, [data processing for quantum relative entropy](https://arxiv.org/abs/1512.06117) gives

    4 − S(S | matter) = D(σ ‖ ρ ⊗ I/16) ≥ D_binary(q ‖ q₀),

where q₀ is the probability starting from the comparison state. At q≥0.9976 and q₀≤0.5027, monotonicity in the two arguments gives a lower bound of D_binary(0.9976 ‖ 0.5027) ≈ **0.968 bits**. This counts initial switch purity and correlations with matter. It is a necessary condition for reproducing one statistic, with no claim of sufficiency or a universal heat cost.

## 5. Certificate and verification boundary

Run `python3 clock_quench.py` with Python 3.10 or later. No third-party dependencies. Printed decimals are rounded for readability. All comparisons in the checks use integers or exact fractions.

1. Decimal Jacobi sweeps propose eigenpairs of each 24-site ring. At scale 10⁴⁰ the program checks that H is represented exactly, the squared column norms differ from one by at most 10⁻³⁰, each residual norm is ≤10⁻³⁰, and proposed eigenvalues within a ring differ by ≥10⁻⁸.
2. By the spectral theorem each proposed eigenvalue lies within 2×10⁻³⁰ of an actual eigenvalue. The 24 intervals are disjoint, so every eigenvalue is accounted for and the true gap in each ring exceeds 9×10⁻⁹. The norm in all other eigendirections is at most 10⁻³⁰/(9×10⁻⁹). After choosing the sign, the proposed vector differs from its exact counterpart by less than 10⁻²⁰ in norm.
3. A product of four components has error ≤32×10⁻²⁰ by telescoping with component magnitudes ≤2. For the point value, reduce the cosine argument by 2²⁴, evaluate through degree 30, then double 24 times with clipping. The arithmetic and Taylor error is bounded by 4²⁴(1/32! + 40/10⁴⁰). Including eigenvalue uncertainty of at most 4×10⁻³⁰ times 587500 in the argument, the total stays below 10⁻¹⁹. The 24³ quartic terms have total error below 10⁻¹². Averaging over inputs preserves that budget. The all-time estimate uses no approximate frequencies.
4. In a single sector the infinite-time mean keeps just the diagonal terms. With initial spectral amplitudes cᵢ, Σᵢⱼ |cᵢ cⱼ Mᵢⱼ| ≤ (Σᵢ |cᵢ|)² ≤24. Averaging each off-diagonal phase over any interval of length T costs at most 2/(9×10⁻⁹ T). For the two pure preparations the favoured sign has probability above 70% averaged over **every** interval of length ≥10¹². This is a time average, with recurrences allowed. For the shorter interval 587500±1500, the favoured sign has probability above 89% throughout, since only the four X terms fail to commute with W and |r′|≤8Γ.

[Lean](ClockQuench.lean) checks the finite mask rules and pair counts, phase and row bounds, the integrated scalar step and six-layer sum, residual and error inequalities, probability estimates, and the two redshift integrals given their rate laws. The layer projection argument, the spectral expansion and its connection to the independent integer checks, the physical worldlines and the relative entropy application are written mathematics. The numerical certificate is external to Lean.

[Clock echoes](CLOCK_ECHO.md) derives a return-signal gain for an ideal field channel. The accelerating rocket's unbounded one-way time coexists with a finite return interval.
