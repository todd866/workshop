# A shared gap in a periodic signal from six-oscillator interactions

[Lean](ClockNotch.lean) · [Reproducible checks](clock_notch.py) · Bounds · [Earlier recruitment model](CLOCK_TRIPLES.md)

[Reversible preparation and a lower bound on communication depth](CLOCK_THERMAL.md)

**If every phase can recruit everyone, the output is constant.** The previous success criterion could erase the very timing information we wanted to recover. Here the observable is one missing pulse per period. A local equilibrium interaction can make different sites agree on that pulse after travel delays, although any five input oscillators together have exactly their uncoupled distribution.

At period 961, with the parameters below, the probability of a unique gap at the local collective phase is at least **96.9759%** after 93,481 layers of support. At zero interaction the probability of a unique gap anywhere is below **3.129%** at every depth. These are bounds over random preparations including the choices of thresholds. The outputs of a fixed preparation repeat.

The periodic inputs, a tree, a one-slot transmission lag and the recruitment rule are supplied. No absolute phase is chosen. The result explains how a collective phase can become a local signal. It does not explain why the underlying period, the interaction or a direction of time exists.

## 1. Phase relations in equilibrium

Use a rooted ternary tree, P=L² slots per cycle for odd L≥3 and offsets hᵥ in the cyclic group modulo P. At each internal site v use its three children's offsets X,Y,Z to define

    Hᵥ = X + Y − Z + 1.

For each edge v→w between internal sites, charge energy J>0 if H_w ≠ Hᵥ−1 and zero otherwise. This is a six-site term on the original offsets. A common shift of all offsets shifts every H by the same amount and leaves every energy unchanged. The −1 encodes compatibility with a one-slot delay. The orientation of the tree and this preferred lag are assumptions.

Take a free-boundary Gibbs law at inverse temperature β. Put b=P−1 and W=exp(βJ). The following sampling rule is exact on any finite tree.

1. Pick H at the root uniformly. Along each edge use H_w=Hᵥ−1 with probability W/(W+b). Each one of the other b values has probability 1/(W+b).
2. Independently choose two uniform offsets in every sibling group. Complete the third by Z=X+Y+1−Hᵥ. Give the root an independent uniform offset.

The change of variables is bijective since every nonroot offset belongs to exactly one sibling group. The conditional weights sum to the same W+b at each edge, giving the claimed product law. Adding depth preserves all previous internal marginals. After adding depth to H modulo P the interaction is the usual ferromagnetic Potts model on a tree. See [Sly on tree broadcasting and the Potts model](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-4/Reconstruction-for-the-Potts-model/10.1214/10-AOP584.pdf).

**Where the information lives.** Any two entries within a triple are independent uniform even given the entire H field. A selection of at most five offsets contains at most one complete triple. That triple is uniform too after averaging its single uniform H. Thus every such selection has product law. Six entries on adjacent triples can distinguish the preparations by testing one edge. The statement extends to input pulse histories under rigid periodic rotation, without assuming it holds under arbitrary thermal dynamics.

There is a direct quantum realisation. On P-level registers take the Hamiltonian diagonal in the offset basis with these same energies. Every reduced Gibbs state on at most five registers is maximally mixed, at every β. The global state is a separable mixture. Its entropy deficit from the uniform state, in nats per internal edge, is

    log P + [W/(W+b)] log W − log(W+b).

This follows by the chain rule, since the two free offsets per triple and the root offset keep their full entropy. At the coupling used below the deficit approaches log P per edge. The organised state therefore carries a substantial preparation cost in entropy, even when small regions show no change. No Landauer charge per pulse follows from this count.

## 2. Delayed recruitment

One input pulse occurs at j=hᵥ modulo P. With no descendant support the output equals this pulse. With n+1 layers, a site outputs one at j if it has its own pulse or enough of its three children output one at j−1 with n layers. A site needs one input with probability r=(1−3s)/(3(1−s)), s=1/L, otherwise two. Draw these thresholds independently once and keep them fixed.

The rule can be read statically as a constraint on P-component words. A streaming implementation needs causal propagation, one layer per slot. The depth-n result at j uses data no earlier than j−n. From a blank start allow n layers to fill and then observe a full cycle. A finite reversible implementation retains the inputs and XORs each computed bit into a fresh target. It can copy the output and undo the intermediate gates. The output map alone is many-to-one. Continuous reuse of finite storage without a reset mechanism has not been shown.

Set p=1/P, a=1/b, ε=b/(W+b), δ=1/(W+b). Let Mₙ and Bₙ be (1+s) times the conditional probability of a zero output when Hᵥ=j and Hᵥ≠j respectively. All nonmatching labels give the same result. Initially M₀=B₀=(1+s)(1−p). Define f_c(u)=2u²−(1+c)u³. Then

    Mₙ₊₁ = f_{−a²}((1−ε)Mₙ + εBₙ),
    Bₙ₊₁ = f_{ a³}((1−δ)Bₙ + δMₙ).                           (1)

To derive this, condition on Hᵥ. The child offsets at j−1 are pairwise independent. Their triple pulse probability t is p² on a match and zero otherwise, since two pulses force the third precisely when Hᵥ=j. The child H labels are conditionally independent, and independent of these offsets given Hᵥ. Each child has probability 1−ε or δ of having its own H match j−1, according to the parent case. Its descendants see only its H, so its failure probability q, averaged over that label, is the corresponding mixture in (1) divided by 1+s.

Two children fail with probability q². Three fail with probability (1−3p+3p²−t)(q/(1−p))³, since an immediate pulse cannot fail. Insert these in the [threshold calculation](CLOCK_TRIPLES.md#3-the-exact-boundary). The resulting cubic has c=(p³−t)/(1−p)³. This proves (1) by induction, including the equality among nonmatching cases.

Let Gₙ be the event that exactly one output is zero and it occurs at Hᵥ. Let Uₙ allow the unique zero anywhere. The union bound and the expected number of ones give

    Pr(Gₙ) ≥ (Mₙ−b Bₙ)/(1+s),
    Pr(Uₙ) ≤ [P−(Mₙ+b Bₙ)/(1+s)]/b.                         (2)

No independence across slots is used. At W=1 the offsets are independent, so the unconditional rescaled failure follows f₀, starting above one and decreasing to one. Thus Pr(Uₙ) ≤ P s/[b(1+s)] at every depth.

## 3. How long the input history must be

Take W≥64b³. This is a sufficient coupling, with no assertion of optimality. Write c=a³. Then ε≤a²/64 and δ≤c/64. The rescaled probabilities lie in [0,1+s]. We have Mₙ≥1 throughout. Indeed if Mₙ≥1 its mixture is at least 1−a²/64 and at most 4/3. On this interval

    f_{−a²}(x)−1 = (x−1)(1+x−x²)+a²x³ ≥ 0,

using 0≤1+x−x²≤2 and x≥1/2. The start satisfies the bound.

Let T be the first depth at which Bₙ≤1/8. For x=Bₙ≥1/8 the step satisfies

    x−Bₙ₊₁ ≥ [(x−1)²+c]/16.

Indeed x−f_c(x)=x(x−1)²+cx³. Mixing changes the output by at most 2δ|Mₙ−x|≤3c/64 by the derivative bound on [0,4/3]. Split at x=1/2 to obtain the inequality. This gives a finite T. For x≤1/8, (1) gives Bₙ₊₁≤2(x+4δ/3)²≤x/2+8δ², preserving that interval. Hence

    B_{T+k} ≤ 2^(−k)/8 + 16δ².

Taking k=⌈6 log₂ P⌉ makes b B_{T+k} tend to zero. Equation (2) then gives a unique gap at Hᵥ with probability tending to one.

**Passage time.** In this family T/(P−1)^(3/2) → π. The exponent follows from the familiar [inverse square root delay near a saddle-node](https://arxiv.org/abs/0807.1546). Here the small parameter is c=(P−1)⁻³. The following estimate checks that the coupled recursion preserves the constant.

Fix a small η>0 and take L large so s≤η. Until the first exit below 1−η, write x=Bₙ, D=(x−1)²+c. The unmixed drop divided by D is a convex combination of x and x³. The mixing error is at most 4δη=O(cη). Hence the drop Δ satisfies Δ/D=1+O(η) uniformly. For ξ between x−Δ and x,

    |(ξ−1)²−(x−1)²| ≤ Δ(2η+Δ) = O(η)D.

The mean value theorem now gives a decrease of √c (1+O(η)) per step in arctan((x−1)/√c). The starting angle tends to π/2 because (B₀−1)/√c tends to infinity. The exit angle tends to −π/2. After exit at most 16/η² more steps are needed to cross 1/8 by the drop bound. First send L to infinity and then η to zero.

In particular for any fixed 0<α<π, at depth floor(α b^(3/2)) the probability of exactly one gap tends to zero. The same passage estimate holds for the first crossing of any fixed level between 1/8 and one, since the remaining depth is bounded independently of L. Thus Bₙ tends to one at that earlier depth and the upper bound in (2) tends to zero. For α>π the lower bound tends to one. The timescale refers to the depth of the local rule. The full ternary tree has exponentially many vertices in that depth, so a short description of the recurrence does not imply an efficient physical construction.

## 4. Agreement over distance

For sites at graph distance D, compensate each label by adding its depth. The probability that these two corrected H labels agree is exactly

    1/P + (1−1/P)(1−ε−δ)^D.

The corrected edge channel is symmetric. It has probability 1−ε of keeping a label and δ of any specified replacement. Starting at agreement, the chance z of agreement after one more edge is (1−ε)z+δ(1−z), giving the formula. The uniform marginal permits traversal in either direction. The probability that both readouts give unique gaps and that these agree after compensation is at least this expression less the two individual error bounds. Independence between readouts is unnecessary.

At W=64b³ the characteristic path length for the excess agreement to decay by a factor of e is −1/log(1−ε−δ), asymptotic to 64b². At P=961 and D=961²=923,521, the simpler bound 1−Dε−2(1−0.969759) exceeds **92.386%**, assuming both sites have 93,481 layers available for their readout. This uses a specified pair of sites, with no claim that an entire infinite network agrees. At fixed finite W the latent agreement tends to chance at large distance.

## 5. Checks and interpretation

At W=64b³ the [integer interval calculation](clock_notch.py) encloses both coordinates at every step on a grid of spacing 10⁻³², rounding down and up separately. Both cubics are increasing on [0,5/4], checked in Lean. Every computed enclosure stays in that interval. Crossing depths require both endpoints to cross together. The early column bounds the chance of exactly one gap at depth P, and the late column bounds Pr(Gₙ) from below at the stated final depth.

| P | T | T/b^(3/2) | Final depth | Early upper | Late lower |
|---:|---:|---:|---:|---:|---:|
| 9 | 69 | 3.049398 | 89 | 0.231819 | 0.856616 |
| 81 | 2,243 | 3.134688 | 2,282 | 0.091738 | 0.911333 |
| 961 | 93,421 | 3.140781 | 93,481 | 0.030313 | 0.969759 |
| 2,601 | 416,452 | 3.141268 | 416,521 | 0.018870 | 0.981146 |

The script also checks all 354,294 assignments with one slot traced out of a six-site bond at P=9 and 2,075 exact conditional recursions by direct counting. Lean checks 29 scalar and algebraic results including the two regimes of the step, interval monotonicity, propagation of the lower bound and agreement along a path. The Gibbs law, probability interpretation, analytic limit and quantum interpretation are arguments on paper.

The law can be sampled without privileging an absolute phase. Its relative phase alignment is paid for explicitly by the interaction energy. The periodic readout exposes that order. A Gibbs ensemble under a rigid common shift remains stationary, and the single-cycle signal belongs to a particular preparation. The calculation does not establish spontaneous oscillation of an equilibrium expectation, dynamical cooling, an origin for the preferred lag, a unique founder or cosmological time.
