# How rare must a clock be to spread before another starts?

[Lean](ClockOrigin.lean) · [Exact checks](clock_origin.py) · Output · [Reversible seeds](CLOCK_SEED.md) · [Competition after expansion](CLOCK_CONTEST.md)

[Many starts, one measure of change](CLOCK_MERGER.md) gives a reversible alternative to permanent first ownership. Independent arrivals add together and late elapsed readings agree up to an error tending to zero.

A rare event can be likely somewhere and still have very little chance of recruiting a whole region. On a network with independent phases, the relevant comparison is between the recurrence period and **the sum of the propagation delays to all the sites**. The longest individual delay can be a poor guide.

In a ring of 1,000 sites with one unit of delay per edge, the farthest site is 500 units away. If a seed can form once every 10,000 units at each site, the probability that one origin wins the ring is below one in a hundred billion. With period 1,000,000 it exceeds 77.8%. Both figures assume a blank start. Correlations in the initial phases can change the first probability to at least 90% while keeping every single-site recurrence law identical.

## 1. From an alignment to a rule for propagation

Use a finite transitive metric space with N ≥ 2 sites and delay d. A finite joint alignment such as the one in [Clock Seed §1](CLOCK_SEED.md) recurs every P units. Give each site an independent uniform initial displacement around that cycle. Its first opportunity after a chosen cut is Tₓ uniform on [0,P). The continuous offset is an extra assumption. Equally spaced integer opportunities require a tie rule.

A seed sends its label over the network. Each site keeps the first arrival, including its own opportunity, so its owner is the minimiser of Tₓ+d(x,y) over x. A suppressed seed cannot improve on the signal which reached it, by the triangle inequality. Repeated attempts by the same source are later. The label records ancestry. Several origins can agree on a rule or orientation.

This is a version of [Johnson–Mehl growth](https://arxiv.org/abs/math/0610716) on a network, with one initial phase per site. No embedding dimension is needed. The reversible phase evolution, the reference cut with no prior claims, the common units for comparing delays with winding, reliable propagation and permanent retention are distinct inputs. The rule assigns territories. It supplies neither the dynamics of a reversible recorder nor an absolute first event. If an infinite periodic past is included without a cut, there is no earliest arrival.

## 2. Exact finite law and sharp limit

For site x to win everywhere it must reach every other site y before y starts. This is also sufficient, since Tₓ+d(x,y)<Tᵧ implies Tₓ+d(x,z)<Tᵧ+d(y,z) for every z. Distinct origins cannot both win. Let

    D = Σᵧ d(x,y),     R = maxᵧ d(x,y),     L = D/P,     r = R/P.

These numbers are independent of x. Conditional on Tₓ/P=u, the other sites have independent offsets. The probability Q of a single origin is exactly

    Q = N ∫₀¹ ∏ᵧ≠ₓ [1−u−d(x,y)/P]₊ du.

If P≤R the probability is zero. For P>R put A=∏ᵧ≠ₓ(1−d(x,y)/P). Then

    (1−r) exp(−L/(1−r)) ≤ (1−r) A ≤ Q ≤ A ≤ exp(−L).

For the upper bound take a=d(x,y)/P. Each factor is at most (1−a)(1−u). For the lower bound integrate only to 1−r and set u=(1−r)v. Each factor is then at least (1−a)(1−v). Both integrals reduce to N∫₀¹(1−v)^(N−1)dv=1, with the lower one gaining a Jacobian of 1−r. The exponential bounds follow from −a/(1−r) ≤ log(1−a) ≤ −a.

Sum the triangle inequality over the intermediate vertex of a diametral pair. It gives NR≤2D. As N grows, if D/P tends to a finite θ then R/P tends to zero and

    Q → exp(−θ).

If D/P diverges then Q tends to zero. This gives the full crossover for this family. On an even sided periodic grid of side m in d dimensions, N=mᵈ and D=dNm/4 in link units. The scale for a single founder is therefore N^(1+1/d), including N^(4/3) on a cubic grid. Geometry is an input. The exponent describes how rare the seeds have to be under this rule.

## 3. Holding the local law fixed

For the ring, D=250,000. These bounds use A directly. Endpoints have been rounded outwards.

| P | D/P | Probability of a single origin |
|---:|---:|---:|
| 10,000 | 25 | 8.60 × 10⁻¹² to 9.06 × 10⁻¹² |
| 250,000 | 1 | 36.68% to 36.77% |
| 1,000,000 | 0.25 | 77.83% to 77.88% |

Now choose a uniform centre c and an independent uniform U on [0,P). Set Tₓ=(U+2d(c,x)) mod P. Every site still has a uniform phase and the same period. On U<P−2R there is no wrap, so the centre reaches every rival before it fires. Thus Q≥1−2R/P. Conversely if all offsets equal U, every site claims itself and Q=0. The first control supplies a coordinated spatial pattern. Its advantage cannot be attributed to the ability to create organisation from blank records. The three ensembles expose how much the joint preparation matters.

## 4. Infinite substrate, possibly dependent origins

There is a stronger obstruction which needs no growth speed or independent opportunities. Suppose the sites form a countable group G. In a final assignment every x has exactly one originating site A(x) in G. Assume only measurable ownership events and

    Pr(A(x)=y) = Pr(A(1)=x⁻¹y).

This homogeneity concerns the possible locations of an origin. It makes no stationarity assumption along a meta timeline. For each fixed a,

    E[number owned by a] = Σₓ Pr(A(x)=a)
                           = Σₓ Pr(A(1)=x⁻¹a) = 1.

Hence each territory is finite almost surely, simultaneously for all a by countability. This is a direct use of the [mass-transport principle](https://rdlyons.pages.iu.edu/pdf/urn.pdf#page=10). Even infinite-range dependence cannot give a particular origin infinite territory under these assumptions. For finite P the earlier metric model gives the more elementary bound d(a,x)<P at every site owned by a, enough on a locally finite graph with unit edges.

An infinite shared **convention** is a different claim. The theorem allows compatible domains to join while every site retains a different local ancestry. It also allows unbounded growth from a privileged seed when the law is centred on that seed, a region whose sites are created during growth, or continuing competition with no final owner. Those cases change a premise. To model the Big Bang as the first record of one domain, a natural next target is a reversible interaction that makes independent domains agree on how to compare their cycles when they meet.

## 5. Audit

[ClockOrigin.lean](ClockOrigin.lean) proves the first-arrival equivalence, domain and diameter inequalities, finite product bounds, rescaling inequalities, limiting squeeze given its envelopes, unwrapped correlated control and the countable-group theorem including the almost-sure conclusion. The conditioning and integration argument, stochastic preparation and physical interpretation are outside Lean. [The checks](clock_origin.py) evaluate the integral exactly on 504 finite cases, repeat 77 by a second expansion and compare 3,900 discrete cases including ties against direct assignment. The 1,000-site rows evaluate the two product bounds in floating point.
