# A relative phase changes expansion without an initial absolute phase

[Lean](ClockRoot.lean) · [Independent checks](clock_root.py) · Output · [Mean-field comparison](CLOCK_SQUEEZE.md) · [Clock seeds](CLOCK_SEED.md)

[Retaining both directions](CLOCK_SHEETS.md) changes the order of the first nonproduct amplitude and gives a pair test after the volume labels are discarded.

Take any finite number n ≥ 2 of homogeneous quantum fields. There are two preparations with all of the following properties.

* The fields start separable. Every proper subset has exactly the same product state in both preparations.
* Even the complete joint occupation probabilities agree. Both states are invariant under the frozen initial total energy evolution.
* The initial expansion distributions agree. As functions of log volume, the means of squared expansion agree through derivative three and differ at derivative four.

The distinction is a relative phase correlated with the rest of the population. The square root in a particular reduced gravitational Hamiltonian converts it into a difference in mean expansion. The same square root can also **create** entanglement starting from an independent product, in a separate preparation. Even a product of oscillator ground states develops genuine multipartite entanglement in this model. See [the ground-state calculation](#5-start-with-no-correlations-at-all).

This comparison starts on an expanding branch. It takes volume as a clock and asks what that clock can couple to. The [founder problem](CLOCK_SEED.md) asks how such a branch could arise. Invariance under one frozen Hamiltonian makes the phase comparison internal. It supplies neither a distribution over founding events nor a mechanism for a first event.

## 1. What has been quantised?

Set c=1, κ=8πG. Use the whole flat three-torus of reference volume V₀, homogeneous real massive scalars with positive masses mⱼ and zero cosmological constant. Distinguish the species by their labels even at equal mass. Choose B=a³ and x=log B. A dot denotes differentiation with respect to a coordinate with lapse N during **classical** reduction. The Hubble expansion is H=ẋ/(3N).

    gravitational kinetic Lagrangian = −V₀ B ẋ²/(3κN)
    pₓ = −2V₀ B ẋ/(3κN)
    Uⱼ = mⱼ √B φⱼ,     Vⱼ = πⱼ/(V₀ √B),     [φⱼ,πₖ] = iℏ δⱼₖ after quantisation
    P = Σ(Uⱼ² + Vⱼ²) = 2Bρ
    C = −3κ pₓ²/(4V₀ B) + V₀ P/2 = 0.

On the expanding sheet pₓ=−K. Solve the constraint first, then quantise the remaining fields. Choose the positive spectral root, the unsubtracted finite-oscillator energy and the same constraint prescription for the relational expansion observable.

    L = V₀ √(2/(3κ)),       α=L/ℏ
    K(x) = L exp(x/2) √P(x),      iℏ dψ/dx = K(x) ψ
    H²(x) = κ exp(−x) P(x)/6.

Volume time and reduced square-root Hamiltonians have precedents in [Husain and Qureshi](https://arxiv.org/abs/1508.07664) and [Kaya](https://arxiv.org/abs/1901.00199). The model here keeps finitely many scalar species. Other clock choices and quantisation orders deserve separate treatment. See [Gielen and Menéndez-Pidal](https://arxiv.org/abs/2109.02660) for an example of clock dependence. Squaring the evolution equation introduces a term proportional to iℏK′. One cannot identify the result with a chosen second-order constraint equation without checking that term.

Use the instantaneous number basis. At x=0, put νⱼ=ℏmⱼ/V₀ and aⱼ=(Uⱼ+iVⱼ)/√(2νⱼ). Write P₀=P(0). Its eigenvalues are p=Σνⱼ(2nⱼ+1). The dilation W=exp(ixΣ(φⱼπⱼ+πⱼφⱼ)/(4ℏ)) gives P(x)=W P₀ W†. Hence c=W†ψ satisfies

    c′ = G c − i α exp(x/2) √P₀ c,
    G = Σ(aⱼ†² − aⱼ²)/4.

This change of basis is local to each species. Dropping G would remove the expansion effect below.

All derivatives below start from finite number support. A local justification is to remove the diagonal phases and iterate the remaining integral equation. Conjugating G by the diagonal phases preserves the occupation cutoff bound. On total occupation ≤M its norm into occupation ≤M+2 is at most n(M+2)/2 by the ladder coefficients. Starting at M≤4, term r has norm bounded by (n|x|)^r (r+1)(r+2)/2. Any fixed larger initial M gives another polynomial factor. Multiplication by any fixed power of total occupation preserves local convergence for n|x|<1. The equation on this domain preserves norms by skew symmetry. This suffices both for derivatives at zero and for the two-field interval below.

## 2. A preparation with no preferred common phase

Let the first two masses agree with ν₁=ν₂=ν. Use levels |0⟩ and |2⟩. For spectators j≥3 independently draw uniform bits bⱼ and prepare level |2bⱼ⟩. For the label σ=±1 put η=σ(−1)^Σb. Independently draw z uniformly from {1,i,−1,−i}. Prepare

    (|0⟩ + z|2⟩)/√2  ⊗  (|0⟩ + ηz|2⟩)/√2.

After averaging z, the conditional pair state is

    (I₄ + η (|02⟩⟨20| + |20⟩⟨02|))/4.

This is an explicit mixture of products. Its sole off-diagonal entries join equal energies. It commutes with P₀, K(0) and every spectral function of P₀. It need not commute with G. Discarding either member of the pair kills the cross term. Discarding any spectator cancels it by averaging its sign. All proper reductions are maximally mixed on the selected local levels. The complete joint number distribution is uniform.

The two states encode a relation in their preparation. A measurement of a suitable joint observable in the degenerate subspace can distinguish them statistically at entry. Dephasing between different total energies preserves the relation. Independent dephasing of the two species destroys it.

## 3. Why the first difference is fourth order

For operators in the moving basis define

    A(O) = [O,G],     D(O) = iα[√P₀,O].
    d⟨O⟩/dx = ⟨O′ + A(O) + exp(x/2)D(O)⟩.

Here A(P₀)=Σνⱼ(aⱼ² + aⱼ†²), A²(P₀)=P₀ and D(P₀)=0. Fix a spectator string. Only the real part of the matrix element between u=|02,b⟩ and v=|20,b⟩ enters the plus-minus contrast. At any order an outer D vanishes there because u and v are degenerate. Pure A terms stay sums of single-field operators. An odd number of D factors gives an imaginary matrix element in this real basis. At least two A factors are needed, one at either end of a contributing word. Therefore through order four the only surviving word is **A D² A(P₀)**, with coefficient one. Derivatives of exp(x/2) would leave fewer than four factors.

Let p=Σνⱼ+Σⱼ≥₃4νⱼbⱼ and d=4ν. The only common neighbours of u,v under G are |00,b⟩ and |22,b⟩ with energies in P₀ units of p and p+2d. For each neighbour w the product Gᵤw Gᵥw is 1/8. The desired matrix element is

    2α² Σw (p+d−p_w)(√(p+d)−√p_w)² Gᵤw Gᵥw
      = α² ν J_d(p),
    gap_d(p) = √(p+d) − √p,
    J_d(p) = gap_d(p)² − gap_d(p+d)².

The two off-diagonal entries, the plus-minus subtraction and the factor 1/4 leave one copy of this expression, times spectator parity. Define Δₑ f(p)=f(p)−f(p+e), p₀=Σνⱼ and let δ mean the σ=+1 value less the σ=−1 value. At x=0,

    δ⟨H²⟩⁽⁴⁾ = (κ/6) α² ν 2^(2−n) (Δ₄ν₃ … Δ₄νₙ J_d)(p₀) > 0.

Lower derivatives cancel, including every lower-order term from exp(−x). Thus at the same sufficiently small positive x, the difference in mean squared expansion is positive, with leading coefficient the expression above divided by 24. This involves a derivative of a relational observable. It does not assert a difference of mean scale factors at a common proper time.

### Why every finite order survives

All iterated positive-step differences of gap_d are strictly positive on p>0. For a direct proof, integrate (1/2)(p+t)^(−1/2) from 0 to d. A positive-step difference of a negative power is an integral of a positive multiple of the next negative power. Products inherit the property from

    Δₑ(fg)(p) = f(p) Δₑg(p) + Δₑf(p) g(p+e).

Now J_d = Δ_d(gap_d²), which proves the sign for arbitrary positive spectator masses. The Lean proof uses derivative monotonicity and the same product identity.

At fixed α and ν, each additional spectator **more than halves** the contrast. It increases p₀, introduces one further positive difference smaller than its unshifted input, and contributes a factor 1/2. For α=νⱼ=1 the fourth derivative of the contrast in ⟨P⟩ drops from about 0.564 for two species to 1.87 × 10⁻⁹ for sixteen. The fourth derivative alone supplies no uniform bound on the whole trajectory.

An affine function of P₀ in place of its square root gives equal adjacent gaps. In fact this control evolves by separate local unitaries, giving equal mean P at every volume. In the [classical metric driven by mean matter](CLOCK_SQUEEZE.md), all single-field states agree and source the same mean solution given a common initial metric and uniqueness. The contrast separates these particular prescriptions. A different joint interaction could also produce a contrast.

### What an absolute phase would buy

For comparison let only field 1 be special. Draw the other n−1 bits uniformly, and prepare (|0⟩+iσ(−1)^Σb|2⟩)/√2 on field 1. All proper reductions still agree, but the coherence now connects unequal total energies. D A(P₀) already contributes at order two. With d=4ν₁,

    δ⟨P⟩″(0) = 2√2 ν₁ α 2^(1−n) (Δ₄ν₂ … Δ₄νₙ gap_d)(p₀) > 0.

The matrix element of A(P₀) between levels 0 and 2 is √2 ν₁. Averaging over the initial total-energy phase eliminates this second-order example while preserving the fourth-order one.

## 4. The same coefficient can generate entanglement

Take just the two equal-mass species. Their levels 00,02,20,22 have P₀ eigenvalues 2ν times 1,3,3,5. Define

    λ = α√(2ν),       τ(x) = 2(exp(x/2)−1),
    q = 2√3 − 1 − √5 ≈ 0.22803364.

Then J_d(2ν)=2ν q(√5−1). The same q is the joint phase per unit λτ for a different preparation, the product (|0⟩+|2⟩)⊗(|0⟩+|2⟩)/2. Ignore G only for a comparison trajectory y(x). Its four amplitudes are one half times the phases exp(−iλτ times 1,√3,√3,√5). The argument of the product of amplitudes 00 and 22 divided by the product of 02 and 20 is θ=λτq modulo 2π. At θ=π this is a maximally entangled pair up to local phases.

Retain G in the actual evolution. Write a,b,c,d for the four unit phases of y in order. The squared norm of Gy is

    3/4 + (|a−d|²+|b+c|²)/16 ≤ 5/4.

The first term comes from transitions to level 4, and the other terms from transitions within the chosen levels. For the exact state v, the derivative of ‖v−y‖² is 2 Re⟨v−y,Gy⟩, since the common generator is skew. Integrating, or regularising the norm at zero, yields ‖v−y‖≤x√5/2. No postselection or upper energy cutoff enters this bound.

Choose B=441/400, so h=2 log(21/20)<0.1 and τ(h)=0.1. The state error is below 0.112. For s=λτ(h), choose the calibrated Bell target with phases

    exp(−is),  exp(−i√3 s),  exp(−i√3 s),  −exp(−i(2√3−1)s),

each with amplitude 1/2. Every product state has squared overlap at most 1/2 by the Schmidt coefficients. Convexity gives the same limit for every separable state, including leakage outside the two levels.

* **Calibrated target.** For 43π ≤ λ ≤ 45π, |θ−π|≤0.1. Changing only the last amplitude costs at most 0.05 in norm. Total distance is ≤0.162, so the squared overlap is at least (1−0.162²/2)² > 0.97.
* **One fixed target.** Fix the target at s₀=π/q. Allow |s−s₀|≤s₀/10 with unchanged basis and preparation. Remove the global phase at the middle level. Using |exp(iu)−1|≤|u|, the diagonal trajectory changes in norm by at most |s−s₀|√(((√3−1)²+(√5−√3)²)/4) ≤ 0.45 × 1.4. Total distance is ≤0.742, giving squared overlap >0.52 even without recalibrating.

The comparison uses a chosen physical split into species, phase references for state preparation and readout, a finite torus and a tunable dimensionless ratio λ. An arbitrary rotation among exactly degenerate fields can change what counts as a product. The second protocol needs phase coherence across energies. The first protocol survives loss of that reference.

A common classical drive acting by local unitaries, even mixed over a shared random variable, cannot produce entanglement from this product. Here the reduced square root already acts jointly on both fields. There is no independent metric subsystem in this calculation, so this result cannot certify a quantum mediator or determine the microscopic nature of spacetime. For a different mechanism involving separated clocks see [Castro-Ruiz, Giacomini and Brukner](https://arxiv.org/abs/1507.01955).

## 5. Start with no correlations at all

Can the expansion law itself generate a relationship? Start every species in its instantaneous ground state at x=0. This product is an eigenstate of P₀. It has vacuum fluctuations, **no interspecies correlations** and no phase between distinct energies. For any finite n≥2 with positive masses, the exact pure state becomes genuinely multipartite entangled for all sufficiently small x>0. The size of this interval can depend on the model and on n.

### A witness for every partition

Let c₀ be the all-ground amplitude, cᵢ the amplitude with only field i at level 2, and cᵢⱼ the amplitude with i,j at level 2 and the rest in their ground states. Form the minor

    Rᵢⱼ = c₀ cᵢⱼ − cᵢ cⱼ.

For any pure product across any partition separating i and j, this determinant must be zero. Each factor of the product contributes one row or one column. Checking these amplitudes gives a necessary condition on the full state without discarding or conditioning any experimental runs.

Put r=√2/4, p=Σνₖ and dᵢ=4νᵢ. The moving basis equation gives cᵢ=r x+O(x²), cᵢⱼ=r² x²+O(x³) and c₀=1+O(x). A state requiring k ladder steps has amplitude O(xᵏ). The part of G within the two selected levels of i and j acts by traceless row and column operations and cancels from R′. Leakage into the derivative from a level 4 or a spectator excitation contributes O(x³) or smaller. For example a spectator contribution to c₀′ is O(x) multiplied by cᵢⱼ=O(x²). All other such terms cost at least three steps in the two factors together. The remaining diagonal phases give

    Qᵢⱼ = √(p+dᵢ) + √(p+dⱼ) − √p − √(p+dᵢ+dⱼ) > 0,
    Rᵢⱼ′ = i α Qᵢⱼ r² x² + O(x³),
    Rᵢⱼ  = i α Qᵢⱼ x³/24 + O(x⁴).

Strict concavity gives the sign. Every pair therefore has a nonzero minor simultaneously on a common short interval for finite n. Every nontrivial split separates some pair, excluding every pure product cut. This proves genuine entanglement for the pure joint state. It does not imply that all reduced pairs are entangled. Replacing √P₀ by an affine function makes every minor vanish exactly, since the generator then separates. Freezing the basis by omitting G also leaves the initial vacuum a product.

### A finite interval for two equal fields

For two equal species αQ₁₂=λq. A conservative estimate valid without a numerical cutoff is

    0 < x ≤ min(1/10, λ/8000, 1/(2λ))   implies   |R₁₂| ≥ λ x³/250.

Here is the error calculation. Remove the diagonal phases and call the resulting amplitudes u. Put a=√3−1, b=√5−√3, q=a−b. In exp(iλ(1+√5)τ(x)) R₁₂, the first two-step term, including the product of two one-step amplitudes, is

    2r² ∫_{0<s<t<x} exp(iA) (1 − exp(−iδ)) ds dt,
    A = λ(aτ(s)+bτ(t)),     δ = λq(τ(x)−τ(t)).

Indeed the first raise at s has phase λaτ(s) and the second at t has phase λbτ(t). The product of independent one-step amplitudes has both frequencies a with the extra final relative phase −λqτ(x). For the indicated x, 1≤τ′(t)≤20/19 by exp(−t/2)≥1−t/2. Thus 0≤A≤(√5−1)10/19<2/3 and 0≤δ≤10q/19<2/3. The imaginary part of the integrand is sin A−sin(A−δ) ≥ 3δ/4 since cos ≥ 3/4 on this interval. Also δ≥λq(x−t). Integrating gives a lower bound λq x³/32 on the imaginary part of the two-step term.

Starting from the vacuum the ordered integral of degree k has norm ≤(2x)ᵏ by the cutoff bound in §1. Each ladder operation changes total half-occupation by one, so for each amplitude the omitted orders advance by two. Put Tₖ=(2x)ᵏ/(1−4x²). For u₀, the two single excitations and the double excitation, the errors after their first nonzero terms are bounded by T₂, T₃ and T₄ respectively. Using |u₀|≤1, leading single amplitude ≤rx and leading double amplitude ≤r²x², the determinant error is at most

    T₄ + r²x² T₂ + 2rx T₃ + T₃² ≤ 25 x⁴.

Subtract this from the imaginary-part bound, use q≥0.228 and x≤λ/8000, and obtain the stated result. For λ=64 and x=1/128 the lower bound is 1.2207 × 10⁻⁷. The independent integration gives 2.8851 × 10⁻⁷. The minor magnitude witnesses a failure of factorisation.

The oscillator ground state here is defined at a chosen starting volume. The expanding branch, vacuum fluctuations and a joint Hamiltonian are all physical inputs. This is a mechanism for growth of relational structure **after** an expanding clock is available. It does not select an origin of expansion or show that an empty substrate must nucleate one.

## 6. Verification and open physics

[ClockRoot.lean](ClockRoot.lean) checks 41 scalar results, including the all-order sign, the affine difference control, the link between coefficients, phase intervals and fidelity implications given the norm estimates. It also checks the product-minor obstruction, its cubic coefficient sign, and the scalar estimates in the finite vacuum bound. The gravitational reduction, basis change, operator identities, partial traces and dynamical norm argument above are analytic work outside Lean.

[The script](clock_root.py) checks the discrete mixtures and all one-field deletions for 2–10 species. It differentiates ket columns without a level cutoff for 2–5 species and tests an affine control. Integer square-root enclosures check selected equal-weight contrasts through 64 species. An interaction-picture integration of the two-species dynamics compares total occupation cutoffs 16 and 24 while doubling the step count. At nominal tuning the numerical squared overlap is about 0.999891. The rigorous bounds above stand independently of that numerical estimate. A separate vacuum check differentiates all 56 pair minors for populations of 2–7 species, tests their affine controls and integrates the finite example.

The two calculations show how one specified gravitational constraint can read and generate relations. They leave open whether a clock forms, whether the selected states occur naturally, whether the effect survives an inhomogeneous constraint or another choice of clock, and whether the effect is accessible in our universe.
