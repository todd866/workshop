# Can a reversible oscillator supply the rival clocks?

[Lean](ClockMonitor.lean) · [Numerical checks](clock_monitor.py) · Output · [Geometry of the contest](CLOCK_CONTEST.md)

**Scope update.** The [local field calculation](CLOCK_LOCAL.md) tests the same probe mechanism on many independent field directions. The mass threshold below is specific to the homogeneous truncation. At M=3 in three spatial dimensions, fixed local probe density and strength force the probability of an intact domain to zero in the expanding array.

The previous competition model specified a Poisson rate. Here one quantum oscillator interacts with successive groups of fresh probes. One excitation in a dangerous location proposes a rival clock. Repeated silence changes the oscillator. **At the critical mass, keeping the same oscillator changes exponential decay of the probability of an intact domain into inverse-square-root decay.** Every finite record still has a nonzero probability of silence.

The model also gives a dimension comparison at fixed effective mass in Hubble units. It is a calculation on a prescribed expanding geometry. We supply the probes, their spatial density and calibration, the interpretation of excitations as proposals, and the first-arrival rule. The scalar is a spectator. Its quantum backaction from the probes is included. Its gravitational effect is omitted.

## 1. A two-probe test of the mechanism

Let R=(Q,P)ᵀ with [Q,P]=i. Use the oscillator vacuum, with covariance I/2. A probe has its own vacuum pair (q,p). For a real vector v write X=vᵀR. The joint interaction exp(−i√2 X p) translates the probe position by √2 X. The amplitude operator for finding the probe in vacuum again is

    K(v) = ⟨0|exp(−i√2 X p)|0⟩ = exp(−X²/2).

The joint gate is reversible. Both outputs can be stored and measured at the end. All probabilities below include the chance of the specified outcomes, with no free postselection.

For two successive probes v,w put a=‖v‖², b=‖w‖², L=det(v,w). Let P(v,w) denote the probability of two vacuum results. The calculation in section 5 gives

    P(v,w)⁻² = 1+a+b+(2+a)L²,
    P(v,w)⁻² − P(w,v)⁻² = (a−b)L².

Thus order matters exactly when the couplings have different strengths and sample different phase-space directions. The second probe can be affected even when the first leaves no excitation. For Q followed by 2P the probability is 1/√18 ≈ 23.57%. Reversal gives 1/√30 ≈ 18.26%. A wavefunction calculation in a Hermite basis reproduces both to absolute error below 10⁻¹⁰. This is a prediction for a specified sequential measurement. The order of interactions was supplied. No arrow of time has been derived.

## 2. Put the oscillator on an expanding background

Take d≥2 spatial dimensions and constant H>0, with u=log a=Ht. A homogeneous Klein–Gordon mode obeys

    φ″+dφ′+Mφ=0,    M=m²/H²+ξd(d+1).

Primes are u derivatives. M denotes the dimensionless **squared** effective mass. For conventions see [Saharian, section 2](https://arxiv.org/pdf/0808.3803#page=2). Use a finite comoving normalisation volume and absorb its constant and ℏ into the field units so that [φ(0),φ′(0)]=i. This single mode does not obey the locality properties of a full field. The commutator with its velocity decreases as exp(−du), as required by conservation of the canonical commutator with the momentum proportional to a^d φ′.

For the limiting de Sitter target in [Clock Contest](CLOCK_CONTEST.md), the dangerous shell at layer n has radii exp(n)±1 in Hubble units. The layer index counts e-folds, starting at n=0. Outputs are modelled as spatially resolved excitation counts. A nonzero count gives a rival at that position. Its dimensionless volume apart from the unit ball factor is Wₙ=(exp n+1)^d−(exp n−1)^d. The founder wins everywhere if no proposal falls in any of these shells.

Use constant squared coupling per unit physical volume in each layer. All probes see the same free field quadrature in the interaction picture. For disjoint volumes their vacuum amplitudes multiply. Equivalently, a uniform displacement profile couples just one collective probe mode to the field. A subset of volume fraction r gets squared coupling fraction r, and the complement 1−r. This admits arbitrary spatial partitions with consistent vacuum probabilities. We apply every interaction even at territory that has already committed. A veto there concerns only the subsequent assignment of winners. Turning off contacts at committed sites would change the backaction.

Define

    χ(u) = exp((d−1)u/2) φ(u),    δ = M−(d²−1)/4,
    χ″+χ′+δχ=0,    R=(χ(0), χ′(0))ᵀ,    χ(u)=b(u)ᵀR,
    vₙ = √(g wₙ) b(n),    wₙ = exp(−(d−1)n) Wₙ.

Here g>0 includes the unit ball volume, density, field normalisation and probe calibration. The shell estimate in [ClockContest.lean](ClockContest.lean) bounds wₙ above and away from zero. In three dimensions wₙ=6+2 exp(−2n). The equation for χ results from weighting the **amplitude** by the square root of the area growth. This is why the margin δ occurs without fitting a proposal exponent.

For a classical solution the energy identity is

    [(χ+χ′)²+δχ²]′ = −2δχ².

For δ>0 both characteristic roots have negative real part, and the integrated square equals the initial bracket divided by 2δ. For δ≤0 one can tune classical data to the decaying root and remove the constant or growing component. The quantum question is whether any state can protect that tuning indefinitely.

## 3. Silent probes and the fate of the founder

Let P_N be the probability of silence through layers 0 to N−1. The following statements concern the infinite sequence of layers in this model.

| Condition | Fate of the entire expanding domain |
|---|---|
| δ>0 | Every fixed nonzero normalised state has strictly positive limiting probability of silence. There is no positive uniform lower bound over all preparations. |
| δ=0 | Even the best preparation at each N gives at most O(N^(−1/2)). The initial vacuum attains this order. |
| δ<0 | With s=(√(1−4δ)−1)/2, even the best preparation gives at most O(exp(−sN)). The vacuum attains this order. |

The result concerns one oscillator subjected to a growing sequence of joint measurements. The upper bounds allow the initial state to depend on N. The density of records in space and the cadence of probes are substantive assumptions. The proof below keeps the conjugate disturbance of every measured quadrature.

### Conditional covariance

Take a centred Gaussian input with covariance V. Write J=[[0,1],[−1,0]], q=vᵀVv, and let r be the monitored fraction of the layer. Ignore all outcomes outside that fraction. For one layer the silence probability and the conditional covariance are

    p = (1+2rq)^(−1/2),
    V′ = V − 2r VvvᵀV/(1+2rq) + (Jv)(Jv)ᵀ/2.

For example rotate v onto Q. A Gaussian position marginal is reweighted by exp(−r‖v‖²Q²). Multiplication of the density kernel on both sides by the vacuum amplitude also spreads momentum. Tracing the remaining probes adds their share of the spread, giving the last term with the **full** v. The same result follows by conditioning the joint Gaussian on a vacuum projection, as in [Brask, section on Gaussian measurements](https://arxiv.org/pdf/2102.05748#page=6). The determinant becomes (det V+q/2)/(1+2rq). A pure Gaussian stays pure at r=1.

Set Uₙ=tr V₀+½Σⱼ<ₙ ‖vⱼ‖². The trace is at most Uₙ. Uncertainty implies 4Uₙ qₙ≥‖vₙ‖². For rₙ≥1/k with k a positive integer, Bernoulli's inequality gives

    P_N^(2k) U_N ≤ U₀.

This proves vanishing probability for every fixed positive fraction if the squared couplings sum to infinity. For a centred Gaussian, the elementary lower bound P_N≥exp(−Σ rₙ qₙ) proves positivity if the squared couplings are summable. Both comparisons have scalar Lean proofs.

### An upper bound over arbitrary input states

Let E_N be the positive effect for the monitored vacuum outcomes on the initial oscillator. Define G=Σⱼ<ₙ rⱼ vⱼ vⱼᵀ. For det G>0,

    Pr(silence) ≤ ‖E_N‖ ≤ Tr E_N ≤ 1/(2√det G).

To prove this, start with a thermal Gaussian V₀=tI, t>1/2. Omitting the positive conjugate disturbance from the covariance recursion gives (I/t+2G)⁻¹ at the end. This is a lower comparison at every step since V↦(V⁻¹+2rvvᵀ)⁻¹ preserves matrix order. Therefore the true silence probability is bounded above by the product for that comparison, which telescopes by the determinant lemma to det(I+2tG)^(−1/2).

For H₀=(Q²+P²)/2 and t=½ coth(β/2), the partition function is √(t²−1/4). Multiply by it to bound Tr(exp(−βH₀) E_N) and take β down to zero. Monotone convergence in the number basis proves the trace bound, with no assumption that the input of interest is Gaussian.

The Gram determinant equals the sum of squared two-row determinants over unordered pairs of weighted vectors √rⱼ vⱼ. Keep just pairs with the initial row b(0)=(1,0). At δ=0 the second component of b(n) is 1−exp(−n). At δ<0 it is

    [exp(sn)−exp(−(1+s)n)]/(1+2s).

For r bounded below by a positive constant this yields det G at least of order N or exp(2sN), respectively. No amount of tuning a normalised state defeats these bounds. The thermal argument grew out of a partial independent review. The derivation here is analytical.

### Strict positivity for every fixed state above threshold

For δ>0 the sum of ‖vₙ‖² is finite by exponential decay, including the repeated-root case. Here r=1. To extend the positive limit from Gaussian to arbitrary inputs, choose a tail starting at m with Σₙ≥ₘ ‖vₙ‖²<1/64. The initial finite product of vacuum filters is injective because each is a strictly positive function of a quadrature. Pick a coherent test vector with nonzero overlap with the resulting state. Coherent vectors span a dense space.

Propagate the test vector along the tail by the inverse filters exp(+X²/2) in chronological order. These are unbounded operators. To check domains, write V and μ for the current normalised pure Gaussian covariance and mean. When q=vᵀVv<1/2 the squared norm multiplier and updated moments follow by completing the square in the position wavefunction after a quadrature rotation,

    (1−2q)^(−1/2) exp((vᵀμ)²/(1−2q)),
    V′ = V + 2VvvᵀV/(1−2q) − (Jv)(Jv)ᵀ/2,
    μ′ = μ + 2Vvvᵀμ/(1−2q).

While tr V≤2, q≤2‖v‖² and the trace increases by at most 16‖v‖². Starting at trace 1 closes the bound by induction. The mean norm grows by at most a factor 1+8‖v‖² per step. The sum of the log norm multipliers is therefore finite. The test vector stays bounded in norm. Its overlap with the forward filtered state is constant since the inverse cancels the filter at each step. Cauchy–Schwarz gives a strictly positive lower bound on the forward norm. A density matrix follows by its spectral decomposition. A uniform bound over all states fails already at the first probe by translating a wavepacket far along its measured quadrature.

## 4. A fixed direction versus an open patch

For δ≤0 the trace bound applies to any fixed angular cap, since its fraction of the shell is positive at every layer. A proposal inside the dangerous shell with direction in the cap rules out a founder win everywhere in that cap, even if an earlier rival beats the proposal itself. The countable-basis argument in [Clock Contest](CLOCK_CONTEST.md) then excludes every intact open patch almost surely.

A specified limiting tip samples a ball of physical radius one in Hubble units. Its fraction is 1/Wₙ. At δ=0 and for initial vacuum the covariance without conditioning bounds the true conditional covariance from above,

    qₙ ≤ ‖vₙ‖²/2 + ½ Σⱼ<ₙ det(vₙ,vⱼ)².

Here the rows b(n)=(1,1−exp(−n)) are bounded, and for j<n their absolute determinant is at most exp(−j). Thus qₙ is bounded. The sum of qₙ/Wₙ converges for d≥2. Each fixed tip has a positive probability of remaining intact, even with all the unobserved interactions. A union of any fixed finite number of tip cones has the same conclusion by the volume bound. These events apply to one common collection of output probes. Repeating the argument with unrelated experiments for each cap would not suffice.

## 5. Why memory changes the scaling

For full monitoring and an initial vacuum let Tₙ=Pₙ⁻² and Bₙ=TₙVₙ. Since det Vₙ=1/4, the covariance recursion gives

    T₀=1,   B₀=I/2,
    Tₙ₊₁−Tₙ = 2vₙᵀBₙvₙ
             = ‖vₙ‖² + Σⱼ<ₙ (Tⱼ+Tⱼ₊₁) det(vₙ,vⱼ)²,
    Bₙ₊₁−Bₙ = (Tₙ+Tₙ₊₁)(Jvₙ)(Jvₙ)ᵀ/2.

Only squared areas between sampled phase-space directions enter the memory term. These formulas give the two-probe result above.

Here is the matching lower bound on P_N when δ≤0. Put s=0 at equality. From the two exponential solutions and the bounds on w, ‖vₙ‖ is bounded above and below by positive constants times exp(sn), and |det(vₙ,vⱼ)|≤K exp(sn−(1+s)j) for j<n. The recurrence first gives T_N≥c U(N), where U(N)=1+Σ_{0≤n<N} exp(2sn). For the reverse bound sum the increment inequality, divide by U(N), and set zₖ=Tₖ₊₁/U(k+1). Since T is increasing,

    zₖ ≤ C₁ + C₂ Σⱼ<ₖ exp(−2(1+s)j) U(j+1) zⱼ.

The weights are bounded by a constant times (j+2)exp(−2j). Discrete Gronwall gives a uniform bound. Thus the vacuum achieves the stated orders. With fresh independent copies of the initial vacuum for each row, the probability instead equals ∏_{0≤n<N} (1+‖vₙ‖²)^(−1/2). At criticality each factor tends to a constant below one. The control preserves every single-probe marginal in isolation. It supplies a new oscillator each time. A shared classical Gaussian variable can also give algebraic decay, so that exponent alone cannot identify quantum mechanics.

## 6. What this implies for dimension

For minimal coupling with fixed M=m²/H², three is the largest integer dimension with positive full survival when 2<M≤15/4. Below three also passes in this interval. At M=3 the vacuum calculation in three dimensions gives approximately 0.729905 after 64 and 256 layers for g=0.05. In four dimensions at the same M and g, the upper bound for **any** state is below 2.61×10⁻⁷ after 32 layers. These are comparisons of separately normalised models. No competition dynamically chose M or d.

The threshold is the conformal mass, distinct from the onset of oscillatory roots at M=d²/4. For curvature coupling ξ=(d−1)/(4d), δ=m²/H² in every d. A positive bare squared mass then admits every d and a massless field is critical in all of them. Fixing ξ=1/6 across dimensions instead gives δ=m²/H²−(d−3)(d+1)/12. These alternatives expose the need for a physical coupling law. In d=3 the repeated-root value 9/4 is a scalar damping discriminant, with no established relation to a matrix multiplication exponent.

## 7. Checks and scope

[The script](clock_monitor.py) checks a Hermite-basis propagation, thermal comparisons on 3,200 random layers, the area recurrence and the dimension example. At criticality in d=3 with g=0.05, 2,048 shared layers give P≈0.02279 for the whole shell and P≈0.96990 for one tip. The independent-copy control gives log₁₀P≈−208.95. These are numerical model checks. See output.

[Lean](ClockMonitor.lean) checks the scalar transformation and balance, mass comparisons, covariance identities, uncertainty and trace bounds, conditional finite and limiting comparisons, determinant identities, weighted recurrence step, Gronwall estimate and the two-pulse order criterion. The operator model, continuum spatial interpretation, thermal trace argument, Gaussian inverse-domain argument and assembly of the asymptotic estimates remain analytical. A partial Gemini review suggested the thermal argument and timed out before completing its review.

An expanding domain here sees an unlimited supply of fresh probe modes. The underlying geometry and event order are given. A decisive next control is whether a spatially local field with finite resources retains the same distinction when records can feed back on the geometry.
