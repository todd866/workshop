# What changes when clock probes couple to a local field?

[Lean](ClockLocal.lean) · [Numerical checks](clock_local.py) · Output · [Shared oscillator](CLOCK_MONITOR.md) · [Competition geometry](CLOCK_CONTEST.md)

The mass threshold from the homogeneous model fails a locality test. In three spatial dimensions, at squared effective mass M=3 in Hubble units, the [single-mode calculation](clock_monitor.py) gives a probability of 0.72990669 for no rival proposals through layers 0–11. An array of spatially local probes of the free field gives an upper bound below 10⁻⁷⁰ already from layers 10 and 11. That bound holds for every initial field state in a regular representation, including entangled states.

The comparison fixes the expansion, the layer spacing, the dimensionless mass and a coupling convention per unit physical volume. It changes which field degrees of freedom can excite the probes. A fixed density of fresh probes on an exponentially growing surface is expensive. The numerical bound uses over 215 million pairs. It is a mathematical comparison of idealised models, with no apparatus or observation of the universe behind the number.

## 1. A quantum limit on two silent records

Use the vacuum probe and reversible interaction of [Clock Monitor](CLOCK_MONITOR.md). In units ℏ=1 a real linear field observable X, including its coupling, gives a vacuum amplitude K(X)=exp(−X²/2). A silent record means projecting the outgoing probe on its initial vacuum. A joint probability includes the cost in probability of all such projections, whether the records are read immediately or together at the end. For background on linear detector interactions with free fields see [Tjoa](https://arxiv.org/abs/2207.01141).

Take two Weyl observables X,Y with [X,Y]=icI. In a regular representation with a=|c|>0 the optimal probability that both probes remain in vacuum is

    ‖K(Y)K(X)‖² = √(1+a²) − a = exp(−asinh a).

The finite-dimensional Weyl representation theorem reduces the nondegenerate pair to √a Q and ±√a P, tensored with a spectator space. The squared norm is the norm of K(X) exp(−Y²) K(X). In position coordinates its kernel is

    B(x,y) = exp(−a(x²+y²)/2 − (x−y)²/(4a)) / √(4πa).

Write t=√(1+a²)−a and f(x)=exp(−(a+t)x²/2). Completing the square gives

    B(x,y) f(y)/f(x) = exp(−(y−t²x)²/(4at²))/√(4πa).

Each row integrates to t. For any real amplitudes u,v, twice B(x,y)|uv| is bounded by B(x,y) times u² f(y)/f(x)+v² f(x)/f(y). Integrate and use symmetry to bound the quadratic form on any complex wave by t times its squared norm. The Gaussian f attains equality. At c=0 the upper bound is 1. Commuting observables need not have a common zero in a general representation.

This bound concerns a pair of specified instruments. It is not a universal minimum disturbance for every possible detector.

## 2. How spatial organisation enters the bound

Consider two consecutive layers, with fields Xᵢ mutually commuting within the first and Yⱼ mutually commuting within the second. Define Cᵢⱼ=[Xᵢ,Yⱼ]/i as a real matrix of scalar commutators. Orthogonal basis changes within each layer preserve the sum of squares and hence the all-silent operator. A singular value decomposition reduces the interactions to independent canonical pairs with commutators given by the nonzero singular values σⱼ. Distinct pairs commute in the Weyl sense. Consequently

    Pr(both layers silent) ≤ exp(−Σⱼ asinh σⱼ).

For a square full-rank commutator matrix this upper bound is attained on a tensor product of squeezed states in the transformed coordinates. Additional commuting directions contribute contractions. The proof uses the tensor representation of the operators, with no statistical independence assumption about the incoming state.

A single shared mode gives a matrix of rank at most one when all probes at each time couple to the same quadrature. Spacelike separated pairs can instead give a diagonal matrix of arbitrarily large rank. This is a physical role for matrix structure. It makes no claim about the arithmetic complexity of multiplication.

For an upper bound it suffices to pick a subset in each of two consecutive layers. Move the other first-layer vacuum factors to the right and the other second-layer factors to the left. These outer factors are contractions. The same argument applies to earlier and later layers. For disjoint consecutive pairs of layers one can multiply the block bounds by submultiplicativity. This reasoning does not permit multiplying bounds for overlapping pairs. It assumes fresh probes and no additional interventions between the two layers.

## 3. A local field with a mass-uniform signal

Work on the flat slicing of 3+1 de Sitter space with H=1, conformal time η=−exp(−u), a=exp u, u the number of e-folds. Use the canonically normalised real scalar with dimensionless squared effective mass 2≤M≤3. The rescaled field χ=aφ obeys

    (∂η²−Δ+(M−2)/η²)χ=0.

Choose unit-normalised spatial averages of φ in proper balls of radius r=1/32. For two slices η=−1,−q with q=exp(−1) and T=1−q, the comoving radii are r and b=qr. Place their centres a comoving distance T apart. The two averages have absolute commutator coefficient greater than 1/2. Here is a bound independent of the choice of quantum state.

For χ the causal response between these slices is the retarded Green function, up to the convention for the sign of the commutator. For φ include the factor q from the two scale factors. Normalisation of each average cancels the spatial volume Jacobian. The massless flat direct kernel is δ(T−ρ)/(4πρ) at comoving separation ρ. For an endpoint at distance D=T+z from the first centre, |z|≤b, the area of its backward sphere inside the first ball is πT(r²−z²)/D. The radius density in the second ball is 3D(b²−z²)/(4Tb³). Thus the direct term of the averaged response is

    c₀ = q(r²−b²/5)/(4T Vol(Bᵣ)) = 6q(1−q²/5)/(π(1−q)).

The potential in the rescaled equation is bounded by q⁻² on this interval. In the retarded Duhamel series, the absolute value of each term is bounded by the convolution of positive flat kernels times the corresponding power of q⁻². Two such kernels convolve to 1/(8π) inside the forward cone and zero outside, by integration of the two spherical deltas. Each further convolution takes a uniform spatial bound F(t) to at most ∫₀ᵀ (T−t)F(t)dt, since the spatial mass of the direct kernel at time s is s. The summed interior correction, including the factor q, is therefore bounded by

    B = (1/(8πq)) Σₖ≥₀ (T/q)^(2k)/(2k)! = cosh(1/q−1)/(8πq).

This convergent majorant also justifies smearing the series. Numerically c₀≈1.081409 and B≈0.311185. Lean uses coarser bounds to prove c₀−B>1/2. The bound for the tail itself is an analytical input. Under the de Sitter dilation and a spatial translation the same proper-ball configuration at successive late layers has the same commutator. This conclusion uses the field equation and canonical commutation relations. The state need not be invariant.

These probes have finite spatial extent and instantaneous switching. The compact top-hat smear has finite free-field variance in an ordinary Hadamard state in three space dimensions. Each pulse idealises collective access to one ball. A causal microscopic device realising such a pulse and its energy supply have not been constructed.

## 4. Fit the probes into the clock contest

A limiting direction ω on the unit sphere in [Clock Contest](CLOCK_CONTEST.md) has a dangerous ball of comoving radius exp(−n) around ω at layer n. Its interior is the set of rival proposals that would beat the founder somewhere on that ray. Assign a proposal to an excited probe at its centre. For each selected ω use centres

    layer n       (1−T exp(−n)) ω,
    layer n+1     ω.

Both probe supports lie strictly inside the respective dangerous balls because T+r<1 and r<1. Their centre separation is null. The first centre lies ahead of the founder. The later centre is still unreached at finite n.

Choose a maximal set of directions with pairwise chord distance at least 3 exp(−n) for n≥1. In units of exp(−n), different pairs have cross-layer separation at least 3−T−(1+q)r>T between supports. Microcausality sets those commutators to zero. Same-layer averages commute. A cap of chord radius ρ≤2 on the unit two-sphere has area πρ², and the caps of radius 3 exp(−n) cover by maximality. Thus the number m of pairs satisfies

    4 exp(2n)/9 ≤ m ≤ 16 exp(2n)/9.

The upper bound uses the disjoint caps of half that radius. The selected cross-layer matrix is diagonal. Each pair samples field quadratures other pairs cannot use to remove its uncertainty.

To preserve the former squared coupling g per unit volume measured in unit-ball volumes, multiply each average by √(g r³). In particular, on a spatially constant field the sum of the squared couplings is exactly proportional to the volume sampled. With g=0.05 the absolute commutator of each scaled pair exceeds

    c_min = g r³/2 = 1/1310720.

At n=10, m≥215628975.73, so the probability that the founder keeps the *entire* region through layer 11 is at most exp(−m asinh c_min)<10⁻⁷⁰. The Lean version uses √(1+c²)−c ≤ exp(−c+c²/2). The [old calculation](clock_monitor.py) uses path(3,3.,12,1.) for the initial vacuum on one mode. That finite oscillator and the full local field do not share a unique vacuum normalisation. The comparison is conditional on the stated calibration.

The all-silent event is exceptionally strict. One rival at one site counts as failure even if the rest of the domain stays aligned. The calculation does not estimate what fraction of directions a macroscopic observer would regard as sharing a clock.

[Clock Territory](CLOCK_TERRITORY.md) estimates that fraction for the same local array. At the critical dilution p=2 one calibration retains over 99.9% of the angular area with probability above 99.8%, even though every open patch almost surely contains losses. It also bounds the mean energy deposited in a Hubble ball.

## 5. The resource assumption that changes the result

Take disjoint blocks n,n+1 for n=2,4,6,… with the above packing. Give the probes on layer j squared coupling gⱼ r³, where gⱼ=g₀ exp(−pj) and g₀>0. For p≤2 the absolute commutator of a matched pair is bounded below by k exp(−2n), with k=min(1,g₀r³ exp(−p/2)/2). The packing then gives a block probability at most exp(−2k/9)<1. Multiplying these bounds forces the probability of indefinite silence to zero for every initial state. This is true even with a constant total squared coupling budget per layer at p=2.

For p>2 consider exactly the selected array, with no extra probes. Start from a centred Gaussian state with uniformly bounded variance for the unscaled proper-ball averages, for example the de Sitter invariant massive free vacuum. The upper packing bound implies that the sum C of all unconditioned *initial* variances bᵢ of the scaled free observables Xᵢ is finite. With the previous Gaussian update, at each silent outcome conditioning subtracts a positive semidefinite term while the conjugate disturbance adds a positive term. Consequently the conditional variance satisfies

    qᵢ ≤ bᵢ + ½ Σⱼ<ᵢ |[Xᵢ,Xⱼ]/i|² ≤ bᵢ (1+2 Σⱼ<ᵢ bⱼ).

The second inequality is the initial-state uncertainty bound. These comparisons apply on each finite list of observables, so they require no covariance trace for the infinite field. The product of the centred vacuum probabilities (1+2qᵢ)^(−1/2) is bounded below by exp(−C(1+2C))>0.

For this local array and the stated Gaussian input, the dividing line is therefore **p=2 for the probe strength per unit volume** throughout 2≤M≤3. The earlier exponent for a classical Poisson proposal rate and this exponent refer to different physical inputs. The mass threshold for a single homogeneous mode does not survive this change of field model. No rule in this calculation enforces any specific probe budget.

## 6. Scope and independent checks

[ClockLocal.lean](ClockLocal.lean) proves the Gaussian kernel bound by integration on the real plane, its saturating Gaussian, the cap polynomial moment, the signal inequality conditional on the tail bound, separation and area arithmetic, the numerical ceiling and the fading-coupling comparisons. The Weyl reduction, field commutator, spherical packing construction, singular-value reduction and application of the Gaussian covariance law to a field are analytical work.

[The numerical checks](clock_local.py) diagonalise the Gaussian kernel, compare dense rotated pairs with the singular-value formula, and evaluate the averaged commutator in two ways.

* The direct Green function calculation integrates against the volume of overlap of two balls. The interior kernel for φ is −(M−2)/(8π) times ₂F₁(3/2+ν,3/2−ν;2;z), with ν²=9/4−M and z=(ρ²−T²)/(4q). This is the four-dimensional case of [Chu, Eq. 62](https://arxiv.org/pdf/1310.2939#page=15), after differentiating the Legendre expression. The script uses the direct delta separately.
* A radial finite-difference solver evolves the impulse using the time-dependent potential and integrates over the receiving ball. It uses neither the Green function formula nor the tail majorant. At M=3 the two values are 1.06220099 and 1.06220371 on the finest grid.

The readings include vacuum fluctuations. Counting those as potential clock proposals is a modelling choice. The model continues to impose expanding spacetime, external pulses, fresh vacuum probes and irreversible first-arrival assignments. Backreaction on geometry and the formation of durable records by the field itself remain open.
