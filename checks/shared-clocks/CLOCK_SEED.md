# Can a rare clock spread?

[Lean](ClockSeed.lean) · [Finite checks](clock_seed.py) · Output · [The closed square](CLOCK_QUENCH.md) · [Competing clocks](CLOCK_CONTEST.md)

[One origin or many?](CLOCK_ORIGIN.md) computes the chance of a single origin across a finite region and proves a limit on infinite territories under a homogeneous law.

[A first reading inside a domain](CLOCK_TRANSFER.md) distinguishes a first occurrence in a stationary past from fresh opportunities in a future sequence. It gives a sharp preparation count for disjoint readers.

[Infinite past and finite memory](CLOCK_COMMON_PAST.md) separates a constant physical region from a fixed population carried apart by expansion. The latter has a deadline even under perpetual emissions.

[Noisy handoffs](CLOCK_SATURATION.md) give an example where countably many candidate chains each have zero chance of eventual perfect alternation under a bounded average energy allowance. A growing allowance can support an enduring signal.

[Collective phase choice](CLOCK_RECRUITMENT.md) starts with one receiver and no founder pulse. An all-ready rule increases the expected number of slots logarithmically. The row order and a preference for alternation are supplied.

Three different questions arise about a possible origin of shared time.

1. Does an origin event ever occur along the allowed reversible configurations?
2. Can it recruit an unbounded population?
3. Can the recruited population retain a phase relationship with the founder?

In the model below the answers can be yes, yes and no. There is also a resource distinction. A substrate with no message in it might be blank, or it might be at maximum entropy. The difference matters even if every microscopic update is reversible.

## 1. Rare recurrence without a random tape

Take a section through one local oscillator. Label its successive windings by an integer m, with no duration attached. Other rotors have distinct odd prime periods in these units. A rotor of period p is in its designated position when p divides 2m+1. This comes from an offset and a reversible modular advance by 2. For the first n such rotors the coincidence condition is P dividing 2m+1, where P is their product.

The first coincidence from m=0 is (P−1)/2. It repeats every P windings, with density 1/P. For periods 3,5,7,11,13 the first two hits are 7507 and 22522. The finite rule generates arbitrarily rare coincidences deterministically. Pairwise coprimality suffices.

No finite winding aligns the entire infinite family, since 2m+1 cannot be zero for integer m and arbitrarily large products cannot divide it. The same construction works in both directions with no first hit over the entire history. The starting section and recurrence law are inputs. This is a possible ordering of unregistered changes, with no derivation of chronology.

The example separates a **finite nucleus** from simultaneous universal coordination. Infinite opportunity by itself does not guarantee reachability. Reversibly incrementing only the first coordinate of a pair while leaving the second fixed at zero never reaches a target with the second set to one.

## 2. Reversible recruitment

Take an active seed carrying one of two phases S=±1 with equal prior weight. Think of the sign as the phase relative to a local convention, after compensating propagation lag. The model transmits a phase bit. Sustaining an oscillator, transmitting a frequency and generating a metric are additional physical problems.

Each active site has two potential children. Each link is open independently with probability q. Use disjoint branches to avoid specifying how two founders would settle a conflict. Depth orders dependencies in the graph. Independent branches can update in either order. The model assumes an available network and a direction of recruitment.

An open child has n−1 independent fair signs with product M and an independent ready sign Z of mean θ, 0≤θ≤1. It retains its masks. When the parent has phase S, replace Z by SMZ. The same operation undoes the update if the parent is retained. The child's n signs have product SZ. Given the child's parity every allowed word is equally likely. All proper subsets are uniform. Every descendant can use its parent's whole parity, with no need to reconstruct the other signs separately.

An initially inactive flag can be toggled reversibly conditional on an active parent and an open link. Use each edge once in a forward pass and reverse in reverse dependency order. This presupposes ready flags and ports. The initial masks and noise are an ensemble of substrate states, with no fresh random number needed by the local gate. Keeping the full state preserves information. The founder phase itself is supplied as one of two symmetry-related initial conditions.

## 3. The two thresholds

Let s_d be the probability of reaching depth d from an open root. Then

    s₀ = 1,       s_{d+1} = 1 − (1−q s_d)².

The events are nested. The limiting probability is the largest fixed point in [0,1]. It is zero when 2q≤1 and (2q−1)/q² otherwise. Finite branching implies a surviving infinite path on the event of reaching every depth.

For phase memory let x_d be the mean square of the posterior mean of S given only the open tree and the words at depth d. This tests a property of the joint distribution of the founder and an entire generation. Ancestors and the original ready signs are excluded. By the parity encoding the terminal words carry exactly as much founder information as their parities. Write k=qθ². Then

    x₀ = 1,       2k x_d / (1+k x_d) ≤ x_{d+1} ≤ 2k x_d − (k x_d)².

* At 2k<1 we have x_d ≤ (2k)^d.
* At 2k=1 we have 2/(d+2) ≤ x_d ≤ 4/(d+4).
* At 2k>1 we have x_d ≥ (2k−1)/k at every depth.

The optimal guessing probability lies between (1+x_d)/2 and (1+√x_d)/2 since the posterior mean lies in [−1,1]. Thus positive survival requires 2q>1 while persistent phase information requires **2qθ²>1**. This is a version of the classical binary tree reconstruction threshold. See [Evans, Kenyon, Peres and Schulman](https://www.cs.ubc.ca/~will/papers/noisytrees.pdf). The result here puts that threshold beside a reversible parity code and a separate resource bound.

**Example.** At q=3/4, survival has probability 8/9 in both cases. At θ=4/5 even the whole remote generation loses the founder phase in the limit. At θ=9/10 it retains x_d≥86/243, hence a guessing probability of at least 329/486, about 67.7%, including extinct runs. These are statements about infinitely distant generations. Any failed run can leave the original phase intact locally.

### Derivation of the memory bounds

Under the product of the two unconditional branch laws let X,Y be their individual posterior means for S. A closed edge contributes zero. An open edge multiplies the child posterior by θ. The laws are sign symmetric and each second moment is m=k x_d. Conditional independence given S gives a joint density 1+XY relative to the product law. The combined posterior mean is (X+Y)/(1+XY). Zero-weight outcomes can be assigned mean zero.

Average over the two signs of Y. The contribution to x_{d+1} is at most X²+Y²−X²Y². For |XY|<1 subtracting the contribution from that bound gives X²Y²(1−X²)(1−Y²)/(1−X²Y²). The endpoint follows directly. Taking expectations gives the upper recurrence. For the lower one use the linear estimator (X+Y)/(1+m) under the actual joint law. Its mean square and its correlation with S are both 2m/(1+m). Conditional expectation minimises squared error. The Lean proof uses the corresponding nonnegative squares and includes the endpoints.

## 4. Binding energy can separate expansion from phase inheritance

We can derive both channel parameters from the same local interaction. Consider a finite, initially prepared reservoir on each potential child. The parent acts as a control. Each local product state has the same total energy. The counts below refer to a unit baseline multiplicity, with any common factor cancelled.

| Product | Binding energy | Reservoir energy gain | Number of microstates |
|---|---:|---:|---:|
| Unlinked, either sign | 0 | 0 | 2 |
| Linked, opposite sign | 0 | 0 | 1 |
| Linked, same sign | −Δ | Δ | w |

There are w+3 equally likely initial states in a separate ready sector at the same total energy. For each parent phase, pair them bijectively with the products and swap each pair. The resulting involution conserves energy on this shell. No parent is erased. The encoding into n signs uses the masks above with the phase stored as parity. Reservoir labels, earlier stages and unlinked orientations are outside the terminal phase readout.

Independent ready sectors give the same branching experiment as before, now with

    q = (w+1)/(w+3),    θ = (w−1)/(w+1).

Thus 2q−1=(w−1)/(w+3) while 2qθ²−1=(w²−8w−1)/[(w+1)(w+3)]. There are two distinct thresholds.

* **Growth** requires w>1.
* **Persistent phase memory** requires w>4+√17 ≈ 8.1231.

| w | Chance of indefinite growth | 2qθ² | Information about the seed at depth d |
|---:|---:|---:|---|
| 8 | 77/81 ≈ 95.06% | 98/99 | x_d ≤ (98/99)^d → 0 |
| 9 | 24/25 = 96% | 16/15 | x_d ≥ 1/8 at every depth |

A ninth reservoir state changes the infinite-depth phase result while barely changing survival. The same fixed branching factor, channel multiplicities and independence assumptions are essential. The integers eight and nine have no universal status.

For a large bath with entropy change Δ/T over the transfer, w=exp(Δ/(k_B T)). This extra approximation gives the critical binding release Δ/(k_B T)=ln(4+√17)≈2.095. The exact finite statement concerns multiplicities. Actual transition rates need a dynamical model. Here we specified a uniform ready ensemble and a reversible swap to realise the weights. The binding interaction is an input, and every additional region already has a fresh ready sector. The mechanism uses the energy release to favour aligned ways of binding. It does not create the supply of fresh regions.

## 5. What can the initial fluctuation pay for?

Suppose a finite reversible ensemble has N equally likely states. In the reference ensemble a retained founder sign and d designated phase records are independent fair signs. A reversible permutation preserves the count of configurations where all d records equal the founder, exactly N/2^d. Hence if a seed event of probability 1/P guarantees all these copies at a specified observation stage,

    2^d ≤ P.

For the five-rotor event P=15015 this permits at most **13 additional perfect records**. This is a ceiling, with no assertion that all 13 can be produced. It applies only when the coincidence is the sole conditioning and the reference state has the stated independent signs. The winding density gives this seed probability for a uniformly sampled section. Choosing the first successful time adaptively can introduce additional conditioning. The bound does not constrain a single travelling bit that leaves no copies behind.

More generally, let C be the initial entropy deficit in bits relative to the uniform ensemble of a finite reversible system, including any conditioning on seed occurrence. At a common later stage suppose disjoint records independently addressable by fixed coordinates each predict the fair retained founder bit with error ≤ε≤1/2. Include all unused coordinates in a remainder. The chain rule and subadditivity of entropy conditional on the founder give

    C ≥ Σᵢ I(S,recordᵢ) ≥ d [1−h₂(ε)].

The second inequality is the binary error bound. No conditional independence of actual copies is needed. For a nonuniform equilibrium reference this counting argument needs modification. For degenerate bits the free-energy excess over uniform equilibrium at temperature T is C k_B T ln 2. This is a preparation resource, with no per-update dissipation implied. See [Parrondo, Horowitz and Sagawa](https://www.nature.com/articles/nphys3230).

The tree can exceed the finite seed ceiling precisely because it supplies ready resources at successive locations. Each biased sign carries 1−h₂((1+θ)/2) bits of entropy deficit relative to a fair sign, in addition to the flag preparation. A blank sign carries one bit of this resource. An independent fair sign carries none. The expected number of recruited children through depth d is Σ_{j=1}^d (2q)^j. An infinite reservoir of ready states can have a short description, such as “all blank”, and an extensive thermodynamic resource.

## 6. What infinite opportunity buys

With N independent candidate regions, each with a uniformly sampled winding phase and an independent recruitment tree, the chance that no seed establishes is (1−s∞/P)^N. It tends to zero when s∞>0. The same argument applied after any finite set yields infinitely many successful founders almost surely. A global phase winner needs a competition or compatibility law. Waiting along one trajectory with a fixed environment need not supply independent trials.

### One history with dependent opportunities

Choose a reference configuration and enumerate candidate events forward from it. The index counts opportunities, with no duration specified. Let hⱼ be the chance of **establishment** at opportunity j conditional on no earlier establishment in that enumeration. A momentary alignment that dies out does not count. Let Sₙ be the probability of no success in the first n opportunities. Conditional probability alone gives

    S₀ = 1,    Sⱼ₊₁ = Sⱼ (1−hⱼ),    Sₙ ≤ exp(−Σⱼ<ₙ hⱼ).

One can set h arbitrarily in [0,1] after S reaches zero. A divergent cumulative conditional chance guarantees eventual establishment almost surely. No independence is required. A small positive constant lower bound suffices, however small it is. For j starting at zero, two examples show why the cumulative condition matters.

| Conditional chance hⱼ | Chance Sₙ of still waiting | Limit |
|---|---|---|
| 1/(j+2) | 1/(n+1) | 0 |
| 1/(j+2)² | (n+2)/(2(n+1)) | 1/2 |

Both give infinitely many candidate events with positive conditional chances. In the second, failure forever has probability one half. A physical theory would need to derive the conditional chances from a distribution over reversible histories and a recruitment law.

### Does the entire substrate have a first clock?

Consider the stronger hypothesis of a history extending both ways, indexed by all integers, whose statistics have no preferred origin. If a first successful founder exists, it has some index j. The events “first at j” are disjoint and stationarity gives them equal probability. Their common probability must be zero. Their countable union also has probability zero. The result also holds for continuous histories if first events can be assigned measurably to integer bins with translation-invariant probabilities.

The [opportunity proofs](ClockOpportunity.lean) verify the conditional bound, the two finite survival formulas, the limit under divergence and the probability-zero result given measurable first events of equal mass. This is an elementary stationarity argument. Reversibility alone does not imply stationarity. A history prepared in a special blank state, or a history with a lower endpoint, supplies additional structure.

A particular growing domain can still have a founder. Its records can have a first entry even if there is no first entry across the entire substrate. The remaining question is whether the interaction prepares the next region without a preselected ready sector. A mechanism selecting one persistent domain also needs a rule for what happens where two domains meet. No origin of spacetime has been derived.

## Checks

[ClockSeed.lean](ClockSeed.lean) verifies the finite-product coincidence arithmetic, gate inversion, fixed-point and survival bounds, pointwise posterior estimates and their finite averaging, propagation thresholds, finite uniform copy bound, independent-candidate limit, reversible sector exchange and the two binding thresholds. Its entropy lemma sums a supplied information budget. The entropy and probability interpretations, independence and physical preparation law are analytical assumptions or derivations. [Exact checks](clock_seed.py) compare the posterior recursion with an independent enumeration of labelled trees through depth two and test the inequalities through depth four, including critical and degenerate cases. They also exercise 100 finite binding shells for both founder phases.

[Collective alignment](CLOCK_RISE.md) removes the supply of ready child registers for a different task. An autonomous population of mutually coupled rotors amplifies a small phase seed using cold collective motion. The result concerns transient alignment and leaves local recruitment and persistent copying open.
