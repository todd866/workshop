# How finely can a quantum preparation resolve the gravitational clock?

[Pulse model](CLOCK_PULSES.md) · [Lean](ClockResolution.lean) · [Exact controls](clock_resolution.py) · Output

[Quantum clock fluctuations](CLOCK_QUANTUM_RATE.md) treats geometric increments themselves as reduced operators and compares their spatial mean with individual harmonics.

The earlier calculation assigns a gravitational clock to **classical** pulse data, and a translation-invariant quantum state to the same preparation. Here are two ways of recovering properties of that classical solution from a single quantum state. They are alternatives on separately prepared copies.

1. A binary test detects whether the two pulses have different internal directions. Close to the collinear boundary it succeeds with vanishing error precisely on the scale A |sin θ| → ∞. A matching lower bound applies to any single-copy measurement, even if given the two possible input states.
2. A measurement of a growing number of modes estimates the weakest rate of the clock uniformly over all future areas. It needs no knowledge of the relative angle or bump shapes. It does use the specified wave law, the known initial displacement of zero, and a bound on the omitted modes for a numerical confidence interval.

These are statements about a reduced quantum preparation and a classical solution computed from the corresponding input. They do not assign a light cone to an operator-valued metric or demonstrate that measurement creates time.

## 1. The boundary

Fix a=1, L=2π and the [two pulse families](CLOCK_PULSES.md#2-the-initial-data-and-result). The classical comparison uses unit strength. If both physical velocities are multiplied by a constant, divide the null rates by that constant squared. Write

    J(t) = min_{z,±} [C_t ± C_z],       δ = 1−(v·w)² = sin² θ.

The pulse estimate gives m²δ ≤ J(t) ≤ M²δ for all sufficiently late t. The constants and starting area are uniform over the relative orientation. Thus testing δ=0 tests a genuine boundary for the gravitational time function in this family. C has a timelike gradient everywhere on every sufficiently late slice exactly for δ>0.

In the quantum model A multiplies the coherent amplitude in fixed oscillator units. Equivalently one can hold the classical input fixed and decrease the effective action quantum as A⁻². This is an asymptotic comparison of preparations. It does not assume that the physical Planck constant changes. Set βᵣ=|bᵣ|² and λᵣ=A²βᵣ. The [momentum weights](CLOCK_PULSES.md#6-a-quantum-measurement-of-the-same-orientation-parameter) Zⱼ obey 0<Zⱼ≤Z₀ and Z₀≥const/A at large A. We use one projected state P₀|α⟩/√Z₀ per trial.

## 2. One bit can test the boundary

Take the two travelling momenta k=2 and l=−1, and the antisymmetric contraction

    D = aₖ₁ aₗ₂ − aₖ₂ aₗ₁.

Measure whether D†D is strictly positive. The observable preserves total momentum, both selected occupation counts and common real rotations of the field axes. The outcome is always zero for collinear pulses. This choice exchanges which class gives no signal compared with the [symmetric contraction](CLOCK_PULSES.md#7-exact-probability-of-a-missed-distinction). It uses the same two modes.

### Exact law in an occupation block

Condition on n quanta at k and m at l. The species state in that block is v raised to the symmetric tensor power n times w raised to power m. Momentum projection changes the occupation probabilities but is scalar on this species space once all counts are fixed. Orthogonal spectator occupations can therefore be summed without changing the conditional law.

The kernel of D consists of the fully symmetric tensors on all n+m species slots. To see this, contraction of one chosen slot from each group with the antisymmetric two-index tensor gives D up to the factor √(nm). In two species the antisymmetric subspace of two slots has dimension one. A zero contraction means symmetry under that cross swap. Together with the two within-group permutation symmetries this generates every permutation. With an empty group the conclusion holds directly.

The orthogonal projector onto that subspace averages all permutations. A permutation exchanging h of the n slots with h of the m slots has matrix element (1−δ)ʰ on the input. Thus

    Pr(zero | n,m) = Σₕ binom(n,h) binom(m,h) (1−δ)ʰ / binom(n+m,n).   (1)

For example with n=m=5 it is 1 for collinear input and 1/252 for perpendicular input. Another bound follows by testing symmetry of only min(n,m) disjoint pairs. Full symmetry implies all those symmetries, so

    Pr(zero | n,m) ≤ (1−δ/2)^min(n,m).

### Conditioning cannot remove the separation

Let β=min(βₖ,βₗ)>0. Before momentum projection either count falls below half its mean with probability at most exp(−λ/8) for its own λ. Apply Markov's inequality to exp(−N) for a Poisson count N. For the union after conditioning, divide the sum of these bounds by Z₀. On the complementary event the disjoint-pair estimate gives

    Pr(miss | δ>0, P₀) ≤ exp(−β A² δ/4) + 2 exp(−β A²/8)/Z₀.            (2)

The test does not need δ as input. Its false-positive probability is exactly zero for the stated ideal preparations. In particular the error tends to zero uniformly for alternatives δ≥d(A) if A²d(A) tends to infinity.

### The transition at finite A²δ

The weights in (1) give a hypergeometric variable H counting exchanged slots. Conditional on the counts, its mean is nm/(n+m) and its variance for n+m>1 is n²m²/[(n+m)²(n+m−1)]. Use zero when both groups are empty. The two counts divided by A² converge in probability to βₖ and βₗ even after projection. For each fixed tolerance Chebyshev gives an unconditioned error O(A⁻²), and dividing by Z₀ still gives a vanishing bound. On count ranges of order A² the conditional variance of H/A² is O(A⁻²). Therefore

    H/A² → βₖ βₗ/(βₖ+βₗ)    in probability.

If A²δ tends to a finite d, (1) and bounded convergence in probability give

    Pr(zero | P₀) → exp[−d βₖ βₗ/(βₖ+βₗ)].                            (3)

This is the response curve of this test. It does not assert that the test minimises the error at a fixed finite d. For a check at fixed counts n=m=N and δ=2/N the limit is exp(−1). The [exact sector controls](clock_resolution.py) give 0.367610 at N=1,024. The exponential comes from the number of exchanged pairs in this preparation.

## 3. A lower bound for any measurement

Compare one aligned preparation to one with the even vector unchanged and the odd vector rotated by a small angle θ. Use 0≤δ≤1/2 and c=cos θ>0. The overlap of the two normalised projected pure states is exactly

    ρ = E[c^Nodd | total momentum 0].

Here Nodd counts all particles in odd momentum modes. This follows directly by decomposing into orthogonal occupation sectors. In sector r the conditional mean occupation is λᵣ Z₋ᵣ/Z₀ by shifting the Poisson count. It is at most λᵣ since the Fourier density used in Z is positive. With Bodd=Σ_{r odd}βᵣ, Jensen's inequality and √(1−δ)≥exp(−δ) give

    ρ ≥ c^(A² Bodd) ≥ exp(−A² Bodd δ).

For equal prior probabilities the optimal error for distinguishing two pure states is (1−√(1−ρ²))/2. This follows by diagonalising the difference of the two rank-one projectors in their span and taking the positive eigenspace. Thus every test has average error at least

    exp(−2 A² Bodd δ)/4.                                              (4)

In particular bounded A²δ precludes vanishing error, and when A²δ→0 the optimal error tends to one half. For the minimax question this single pair suffices. Combined with (2) the order of the boundary is sharp. In the unit-strength classical comparison this means J of order A⁻² at late area. No bound on the efficiency of arbitrary physical computers follows.

## 4. Recovering a continuous rate instead of a binary answer

Let g be the real two-component velocity profile at unit strength, with zero mean. The following argument only needs absolutely summable Fourier coefficients, and Σ h²|bₕ|² finite for the stated momentum bound. Define

    X±(g,t,z) = √t (Y_t ± Y_z),       J(g,t)^(1/2) = min_{z,±} |X±(g,t,z)|.

Both velocities and the reconstructed clock transform covariantly under spatial translation. The minimum is translation invariant.

For the hth Fourier coefficient of w=√t Y, h≠0, the equation is w″+(h²+1/(4t²))w=0. The derivative of |w′|²+(h²+1/(4t²))|w|² equals −|w|²/(2t³). Its initial value is |ĝ(h)|². Since t≥1 and |h|≥1,

    |w′−w/(2t) ± ihw| ≤ (5/2)|ĝ(h)|.

Apply this to a difference of inputs. The triangle inequality and taking the two minima in opposite orders yield

    sup_{t≥1} |√J(g,t)−√J(f,t)| ≤ 5 Σ_{h≥1} |ĝ(h)−f̂(h)|.            (5)

One may translate f first. No constant grows with the evolution interval. In particular this controls the limiting floor as well. Formula (4) of the [pulse derivation](CLOCK_PULSES.md#3-why-there-is-a-signal-even-in-the-gaps) makes its limit explicit by taking each moving profile's spatial minimum. The minimum over the full circle removes the characteristic shifts.

### A measurement on the constrained space

Read both species at the K positive modes h=1,…,K with the coherent-state POVM, using only the outcome modulo common spatial translation. The one-mode effects are |z⟩⟨z| d²z/π. On coherent input α the density is exp(−|z−α|²)/π by the coherent overlap formula. This is an ideal [heterodyne measurement](https://doi.org/10.1140/epjqt/s40507-015-0030-4). The translation action rotates the hth amplitude by exp(ihθ). The effects of invariant outcome sets commute with total momentum and restrict to a POVM on P₀. There is no absolute origin in its output.

Let the measured complex vector be zₕ. Form the estimated positive coefficients

    ĝ_est(h) = −i √(h/π) zₕ/A     for 1≤h≤K,

put all higher and zero modes to zero, and use the complex conjugates for negative momenta. This uses the initial condition of zero displacement. Every reconstructed profile has zero integrated spatial momentum at the starting surface. Use (1) of the pulse model to compute J_est. This is a prediction for the unmeasured classical evolution, with no assertion of nondisturbance of the quantum state.

Let a bad event mean that there is **no** common translation putting every measured complex component within distance u of its true coherent amplitude. Before projection its probability is at most 2K exp(−u²) by a union bound. To control it after projection, average the initial coherent density matrix over translations. The resulting positive operator Σⱼ Pⱼ|α⟩⟨α|Pⱼ dominates P₀|α⟩⟨α|P₀. The event is invariant, so averaging did not change its unprojected probability. Taking the trace against the event effect proves the conditional bound 2K exp(−u²)/Z₀. This step does not assume Gaussian errors in the projected state.

Outside that event, use the successful translation in (5). Uniformly over **every future area** we have

    |√J_est − √J| ≤ ε = 5 [ √(2/π) K^(3/2) u/A + Σ_{h>K}|ĝ(h)| ].
    max(0,√J_est−ε)² ≤ J ≤ (√J_est+ε)².                               (6)

Choose K=floor(A^(1/3)), u=2√log A for A>1. The tail tends to zero for each fixed profile, the first term decreases as O(√(log A)/√A) and failure probability is O(A^(−8/3)). For a class of profiles a uniform statement needs a common tail bound and a common bound on B₂. For example a known bound on Σ h²|ĝ(h)|² controls the omitted sum by Cauchy–Schwarz with Σ_{h>K}h⁻²≤1/K. The general estimator need not achieve the specialised angular resolution in §§2–3.

## 5. Verification and limits

[ClockResolution.lean](ClockResolution.lean) checks the modal bound given the energy estimate, stability of minima, conditioning and interval algebra, the disjoint-pair exponential inequality, Poisson tail arithmetic, the Fourier maximum, the limiting error comparison, the overlap and binary decision inequalities and the deterministic squeeze behind (3). The Fock-space representation, symmetric subspace argument, probability limits, quantum testing and construction of the POVM are analytical work outside Lean.

[The Python checks](clock_resolution.py) compare the permutation formula to a second exact calculation. When the first mode occupies axis one, the other group has j particles in axis two with probability binom(m,j)δʲ(1−δ)^(m−j). Its squared projection onto the completely symmetric state at that j is binom(m,j)/binom(n+m,j). The script checks 3,179 rational cases and the disjoint-pair bound. A separate finite population with four modes and total occupation at most 16 checks projected overlaps and miss bounds for 21 angles represented by their cosines. The results also include the fixed-count crossover example. The checks do not simulate the full infinite-mode measurement.

The measurement extracts a geometric prediction conditional on the correspondence between classical and quantum preparations. The full metric is absent from the quantum state space here. A genuinely quantum law for the focusing variable, including its own fluctuations and back-reaction under repeated readout, remains open.
