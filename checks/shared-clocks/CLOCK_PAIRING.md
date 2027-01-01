# Which clocks gain by linking across a frequency difference?

Rotors · Redshift and clock cost · [Lean](ClockPairing.lean) · [Finite checks](clock_pairing.py) · Output

Consider two equally large groups of quantum clocks. Within each group the clocks have identical energy gaps. Each clock can form one exchange link. At thermal equilibrium, do fast clocks preferentially bind to slow ones, or does the population separate by frequency?

The supply of excitations changes the answer even with the same coupling and the same two frequencies.

* **One excitation in the whole population.** Like frequencies pair more often than under uniform random matching. This preference becomes small in large populations.
* **Half of the clocks excited.** Unlike frequencies preferentially pair. The excess over random pairing stays positive in the large-population limit for fixed nonzero coupling and mismatch.
* **A reservoir calibrated to the faster clock.** For the chosen coupling there is a unique positive frequency mismatch where the sign changes. This is a comparison of the thermal weights of two ways to wire the same clocks. Both configurations still occur.

There is a second effect. Two unlike pairs can carry a stationary four-clock phase correlation, even when neither pair carries its own stationary exchange signal. Any three clocks miss that particular distinction.

These results concern the thermodynamics of relationships in an engineered equilibrium model. No global ticking signal drives the links. The model supplies a common energy convention, a bath or preparation constraint, an exchange Hamiltonian and the set of possible wirings. Pair selection alone establishes neither entrainment of a whole network nor the origin of chronology.

## 1. Two levels inside a much larger system

Use two identical copies of the quantum rotor population per station. In that model each cluster has N sites, total momentum P, kinetic energy u Σ nᵢ² and interactions invariant under common rotations. The integer boost Uₖ multiplies a wavefunction by exp(ik Σ θᵢ). In the same dimensionless energy units,

    Uₖ† H Uₖ = H + 2ukP + Nu k².

Take arbitrary internal states ξ in the P=+1 sector and η in the P=−1 sector. Encode two logical levels by the isometries

    +  ↦  Uₖ ξ ⊗ U₋ₖ η
    −  ↦  Uₖ η ⊗ U₋ₖ ξ.

In both branches the two clusters have exactly zero total momentum together. The branches are orthogonal by the individual cluster momenta. In this encoding the Hamiltonian is a sum of the common hidden Hamiltonian H₊ ⊗ I + I ⊗ H₋ + 2Nu k² and the logical term 4uk Z, with Z eigenvalues ±1. The physical operation that flips the logical level swaps the rest sectors between the two boosts. Using the same internal labels on both sides makes the hidden Gibbs factors independent of wiring. This construction chooses a sector and supplies a collective coupling that acts within it. It gives no spontaneous preparation theorem.

Use one reference energy unit throughout, with inverse temperature absorbed into energies. Write a>b>0 for the fast and slow **half** gaps. For instance integer boosts 5 and 1 with u=1/4 give a=5 and b=1. Alternatively an imposed stationary lapse can scale one entire station's energy relative to the reference. That interpretation needs extra physics for the bath and exchange links.

## 2. Exact competition between two wirings

Give each of n labelled high and n labelled low stations one partner, with n≥2. All perfect matchings have the same baseline price. For an edge with half gaps p,q take

    H(p,q) = p Z₁ + q Z₂ − j (|+−⟩⟨−+| + |−+⟩⟨+−|),    j > 0.

Count the + level as one excitation. The one-excitation block has diagonal p−q, q−p and off-diagonal −j. Its square is ((p−q)²+j²)I. The exact trace with fugacity z for excitations is

    Z(p,q;z) = exp(p+q) + 2z cosh √((p−q)²+j²) + z² exp(−p−q).

For background on the thermal spin pair see [Ríos, Rossignoli and Canosa](https://arxiv.org/abs/1612.02539). Here the wiring itself is sampled. A matching's weight at fixed total excitation K is the coefficient of zᴷ in the product of its traces. With an excitation reservoir it is the value of the product at z=exp μ, where μ is the chemical potential in thermal units. Equilibrium across matchings and redistribution within the whole K sector are assumptions. Isolated disjoint edges by themselves conserve each edge's excitation count.

Compare two mixed links HL, HL with one HH and one LL. Put

    S=a+b,   x=a−b,   r=√(x²+j²),   X=cosh x,   J=cosh j,   R=cosh r,
    A=XJ−R,  B=R²−J²−X²+1.

For x,j>0 we have A>0 and B>2A. Indeed sinh t/t and t coth t are strictly increasing for t>0. Differentiating R−X and R/X with respect to x gives opposite strict signs. From the values at zero this gives R+1>X+J and R<XJ. Now B−2A=(1+R)²−(X+J)².

Subtracting the two products of traces gives

    Z(a,b;z)² − Z(a,a;z) Z(b,b;z)
      = 4z² [ B − 2A cosh(S−μ) ]        for z=exp μ.

Thus an open interval |μ−S|<arcosh(B/(2A)) favours mixed links. Outside its closure like pairs win. This exact window already rules out a selection rule based only on the clock frequencies.

## 3. When the slow clock falls out of step

Hold the reservoir at μ=2a, the fast clock's full gap. The sign of the weight difference is now that of

    D(x) = B−2AX = (R+X)² − (J+1)(J+2X²−1).

For j=4, Lean proves a unique positive threshold c in (3,4). D is positive on (0,c) and negative above c. The degenerate case x=0 is a tie. With a=5 and b=5α, numerical bisection gives c≈3.19037455 and α*≈0.36192509. The threshold is accessible only if the available mismatch reaches it.

| Slow / fast gap α | Two mixed links / one HH and one LL, by thermal weight |
|---:|---:|
| 0.40 | 1.095547 |
| ≈0.36192509 | ≈1 |
| 0.20 | 0.676060 |

These ratios compare individual wirings. An unbiased random wiring of four labelled clocks already has two mixed options and only one same-type option. At α=0.20 the relative preference has reversed, although the two mixed options together still have more than half the probability.

### Why there is a single crossing

For x>0 put h(x)=sinh x/x. Then

    D′(x)/(2 X sinh x) = (1+R/X)(1+h(r)/h(x)) − 2(J+1).

Both factors of the product decrease strictly. For the second, the logarithmic derivative of h(r)/h(x) is x[φ(r)−φ(x)], with φ(t)=(t coth t−1)/t². The negative derivative of φ has numerator t²+t sinh t cosh t−2 sinh²t over the positive denominator t³ sinh²t. This numerator and its first derivative vanish at zero, and its second derivative is 4 sinh t (t cosh t−sinh t)>0.

Hence once D(x)≤0 for a positive x, the mean value theorem from D(0)=0 gives a nonpositive derivative somewhere in (0,x). The normalized derivative then stays strictly negative beyond x. Lean brackets the crossing using D(3)>0 and D(x)<0 for x≥4 when j=4. The decimal value comes from the separate numerical checks.

The same argument extends analytically to every fixed j>0. As x tends to zero the normalized derivative tends to (1+J)(h(j)−1)>0. As x grows without bound, r−x=j²/(r+x) tends to zero, both ratios tend to one and D(x)/X² tends to 2−2J<0. Continuity and the no-return argument give a unique positive root on the unrestricted mismatch axis. The endpoint limits in this generalization are pen-and-paper steps.

### What a gravitational interpretation would require

A possible assignment for identical local gaps is α=α_slow/α_fast, the ratio of the norms of a common stationary timelike Killing field. The temperature here is in a common reference convention. In [Tolman equilibrium](https://arxiv.org/abs/1005.2985) the local temperature varies inversely with this norm. The dimensionless j and μ in the reference frame have been held fixed as the gap changes. Whether actual transport and exchange can realize those conditions is a separate problem. If μ tracks a+b, the sign stays positive at every nonzero mismatch.

The model supplies neither the lapse nor an event horizon. No static observer on a horizon or rest frame for light is needed. A receding signal can have a similar frequency ratio, but a received Doppler shift does not by itself implement this stationary Hamiltonian. The crossing is a property of the specified ensemble. No critical black-hole radius, speed limit for coordination, cosmological initial state or failure of local time follows.

## 4. Fix the total excitation and count all partners

Put z=exp(S)w with S=a+b, and write Q(v)=w⁻¹+2v+w. After division of each edge trace by w exp(p+q), a mixed edge contributes Q(R). One HH and one LL together contribute Q(cosh(j+x)) Q(cosh(j−x)), as follows by expanding their product. Every matching has equal HH and LL counts. All have the common prefactor wⁿ exp(nS), so compare Laurent coefficients at K−n. A switch HH,LL → HL,HL changes the two-edge factor by

    Q(R)² − Q(cosh(j+x)) Q(cosh(j−x)) = 4[B−A(w+w⁻¹)].

Let cᵢ be the Laurent coefficients of the remaining n−2 factors. They are nonnegative, symmetric and nonincreasing away from a positive center. Multiplication by Q(v) with v≥1 preserves these properties by the recursion c′ᵢ=cᵢ₋₁+2v cᵢ+cᵢ₊₁. Each outermost coefficient is one.

* At K=1 or K=2n−1 the change in scaled weight is −4A.
* At K=n it is 4(B c₀−2A c₁)>0. The old weight is at most 4(X+J)²c₀ by replacing each coefficient by c₀. The new/old ratio is therefore at least t², where t=(1+R)/(X+J)>1.
* At K=0 and K=2n every wiring ties.

Write k for the number of mixed edges, m for its weighted mean and v for its variance. The number of matchings at k is

    n!² / [k! 4ᵘ (u!)²],     u=(n−k)/2 a nonnegative integer.

Choose k members from each type, match the chosen members across types, then pair each remaining group internally. Each matching admits (n−k)²/2 switches up by two mixed edges and k(k−1)/2 switches down. Every up-switch has one reverse. Summing the weight bound over these switches at half filling gives

    E[k(k−1)] ≥ t² E[(n−k)²],
    m²−m ≥ t²(n−m)² + (t²−1)v,
    m/n > max{ n/(2n−1), t/(1+t) }.

At one excitation the first inequality reverses strictly with factor one. Consequently m/n < n/(2n−1), the uniform matching baseline. The same comparisons to the uniform baseline hold for the reservoir on opposite sides of its threshold, since the remaining edges cancel from each ratio.

At half filling m/n tends to t/(1+t). To see this, evaluating the centered product at w=1 gives its coefficient sum, proportional to tᵏ. The largest coefficient, the center, lies between that sum divided by 2n+1 and the sum itself. After including matching counts, the ratio of successive comparison weights is t²(n−k)²/((k+1)(k+2)). It decreases through one near k/n=t/(1+t). Outside any fixed band around this fraction, comparison with the band of half that width gives geometrically small tails over a number of steps proportional to n. The polynomial factor 2n+1 cannot prevent concentration.

At one excitation the scaled weight is proportional to nJX−Ak. Under the uniform law the mean and variance are m₀=n²/(2n−1) and v₀=2n²(n−1)²/((2n−1)²(2n−3)). These follow by counting one or two specified high clocks with low partners. Reweighting gives m=m₀−A v₀/(nJX−A m₀). The fractional effect tends to zero.

| Clocks of each type, j=x=4 | One excitation | Uniform | Half filling |
|---:|---:|---:|---:|
| 2 | 27.74% | 66.67% | 96.49% |
| 8 | 48.58% | 53.33% | 83.52% |
| 64 | 49.86% | 50.39% | 73.63% |
| Limit | 50% | 50% | 72.52% |

## 5. A stationary distinction carried by four clocks

Prepare the exchange Gibbs state at fixed K. Examine the logical observables invariant under the **uncoupled** Hamiltonian H₀. Equivalently, for those observables replace ρ by

    D₀(ρ) = Σ_E Π_E ρ Π_E,

where Π_E projects onto the full bare energy eigenspace E. This is an algebraic restriction of the available observables. Switching off a physical interaction may require work. This calculation assumes a sudden release preserving the state, and assigning D₀ does not describe an instantaneous physical erasure. For related stationary relational constructions see [Favalli and Smerzi](https://arxiv.org/abs/2003.09042) and the constrained probe example.

On a mixed edge the one-excitation thermal block has unnormalized off-diagonal element f=j sinh(r)/r. The two basis states differ in bare energy by 2x. The exchange signal of one mixed pair therefore vanishes under D₀. On two mixed edges, in H,L,H,L order, the exchanges can cancel one another's energy changes. The two paths

    |p⟩ = |+−−+⟩,      |q⟩ = |−++−⟩

have equal bare energy. The norm-one observable O=|p⟩⟨q|+|q⟩⟨p| commutes with H₀. For four clocks at K=2,

    Tr[O D₀(ρ)] = 2 f²/(4R²+2).

The two off-diagonal entries connecting p and q are the only difference between D₀(ρ) and the state with the same populations and all coherences removed. Tracing out any one clock kills both entries because p and q differ at every site. At j=x=4 the contrast is about 0.249982. This certifies a joint observable, with no claim of genuine four-party entanglement.

For any half-filled matching containing two specified mixed edges the rest contributes the same centered coefficients as above. The contrast obeys

    2 f² c₀ / [2c₂ + 8R c₁ + (4R²+2)c₀] ≥ f²/[2(1+R)²].

When j=x=4 the right side is (R−1)/[4(R+1)]>0.246. At these parameters the bound on the mean mixed fraction exceeds 0.72 for every n≥2. For two distinct uniformly sampled edges the probability of two mixed edges is (m²−m+v)/[n(n−1)]>0.3168. With the wiring and types known, apply O on two mixed edges and assign zero otherwise. The expected contrast exceeds 0.077 uniformly in population size.

This exact invariance needs matched **differences**. If the two edges have mismatches x and y, the selected commutator matrix element is 2(x−y) times the corresponding entry. Any nonzero detuning removes this term from D₀. In free evolution it can still vary slowly. The frequency choice sets a stationary phase relation, without assigning a sequence of comparison events or a direction of time.

## 6. Verification boundary

* [ClockPairing.lean](ClockPairing.lean) contains 59 checked declarations with axiom reports. They cover the scalar boost identities, the exchange block square, the thermal gap inequalities, the centered coefficient induction, local swap bounds, the moment comparisons given the switch inequality, and the four-clock correction and contrast bounds. The last section proves the unique crossing for j=4 at μ=2a in the variable x. The two numerical endpoints 3 and 4 are rigorous bounds.
* The Hilbert-space embedding, trace interpretation, matching enumeration and double counting, large-n limits, and general-j endpoint limits above are analytical arguments. The formalization does not construct a bath, derive detailed balance from microscopic dynamics, prove the interacting system forms a cosmic clock, or derive general relativity.
* [clock_pairing.py](clock_pairing.py) independently evaluates the uncentered partition functions for all 1,068 labelled matchings at n=2 through 5 at one parameter pair. It compares every excitation coefficient, runs 304 population and 80 reservoir cases, bisects the crossing and exponentiates the six-state Hamiltonian at K=2 for 16 parameter choices. It checks the support of the difference against all 15 proper subsets of the four sites and includes a detuning control. These are floating-point checks. Captured results.

Run `python3 -B clock_pairing.py` and `lake env lean ClockPairing.lean` in a Mathlib environment.

[Follow-up with a physical relay](CLOCK_RELAY.md) changes the interaction as the slow gap redshifts. The same lapse can give opposite wiring preferences when only the relay energy changes. The 36.19% crossing above relies on fixed direct exchange.
