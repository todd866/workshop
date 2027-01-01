# Can one clock recruit an entire region?

[Lean proofs](ClockContest.lean) · [Checks](clock_contest.py) · Results · [Origin events](CLOCK_SEED.md) · [Gravitating core](CLOCK_CORE.md) · [Quantum oscillator source](CLOCK_MONITOR.md)

[Merging histories](CLOCK_OVERLAP.md) keeps all arrivals and compares an accumulating phase record across two expanding past cones.

A founder can retain almost every direction in expectation while losing part of **every open angular patch**. This occurs in a model where rival signals compete to reach uncommitted sites first. The model separates a shared time reading at finitely many sites from a single origin for a continuous region.

The physical input is substantial. We supply an expanding geometry, a founder, a population of possible rivals, a propagation law and permanent commitment on first arrival. The labels can represent incompatible choices of phase or clock orientation. We do not derive these labels from the scalar field, change the stress tensor when they meet, or let competing records merge. A clock here assigns its label throughout its territory. This tests the spread of an existing convention.

## 1. What an incompatible seed has to reach

Take a spatially flat expanding metric with comoving coordinates, scale factor a(t), a(0)=1, light speed 1 and conformal distance s=η(t)=∫₀ᵗ dt′/a(t′). Put a founder at the origin at s=0. A rival proposed at position y and conformal distance s would reach position x at s+|x−y|. The founder would arrive at |x|. The earlier arrival wins. A tie goes to the founder. The model can be expressed entirely in terms of these distance inequalities once the metric is given.

Propose rivals by a spatially uniform Poisson process with intensity Γ(t) per proper volume per proper time. Discard proposals on already committed territory. This suppression leaves the winner unchanged at each site. If A has already reached B's birthplace, the triangle inequality makes A at least as early as B everywhere. In any finite cone with finitely many proposals we can iterate this argument. It requires common propagation speeds. First arrival also protects the winning radial segment, since any earlier interception would beat the winner at its destination.

This geometry has precedent in cosmological bubble nucleation. [Mégevand and Membiela](https://arxiv.org/abs/2008.01873) analyse uncollided points and their correlations on expanding bubble walls. In particular, a point can be protected when other parts of the surface have collided. Here the comparison is between a finite panel of directions and an entire continuum during a long clock preparation.

Fix a target radius D=η(T). A rival can win a particular tip x of norm D exactly when |x−y|<D−s. It can win **somewhere** in the closed ball exactly when

    s < |y| < 2D−s.

Necessity uses the two triangle inequalities. For sufficiency take x on the surface along the direction of y. This proves the equivalence between winning every surface point and winning the entire ball. Opposite tips have disjoint open cones. In a finite homogeneous core of initial radius R, require 2D<R so the full calculation lies within the region unaffected by the exterior. The central reading alone only needs D<R.

## 2. Exact separation into a pair and an area term

Write d(t)=a(t)(D−s), the physical radius of one tip's backward cone, and A(t)=4π(a(t)D)², the area of the target comoving sphere on that slice. The latter is evaluated at the final comoving radius D even on earlier slices. Let I₁ and Iₐ be the expected numbers of *proposals* that would beat the founder at a fixed tip or anywhere respectively. The Poisson zero-count rule gives

    I₁ = (4π/3) ∫₀ᵀ Γ d³ dt,
    Iₐ = (4π/3) ∫₀ᵀ Γ a³ [(2D−s)³−s³] dt
       = 2 I₁ + 2 ∫₀ᵀ Γ A d dt,

    P₁ = exp(−I₁),    Pₐ = P₁² exp(−2 ∫₀ᵀ Γ A d dt).

The square accounts for the two independent antipodal tips. The extra term is the cost in probability of excluding rivals everywhere else. It follows by expanding (aD+d)³−(aD−d)³. This is a geometric volume identity. The [quantum expansion readout](CLOCK_ODDS.md) has a different area coefficient and a different observable. Neither calculation identifies the two quantities.

## 3. An expanding limit with a sharp threshold

First take a(t)=exp(ht), h>0, a supplied de Sitter background. Let u=log a be the expansion in e-folds. Use Γ=Γ₀ a^(−p), Γ₀>0 and C=4πΓ₀/(3h⁴). This is a family of assumptions about how quickly rival formation declines. The eventual radius is D∞=1/h. A surviving direction means the founder wins all sites along that ray strictly inside D∞. No front reaches the limiting sphere at finite t.

At D∞ the tip radius d=1/h is constant. The dangerous shell has physical radial limits (exp u ± 1)/h. Up to a proposal cutoff u=N the exposures are exactly

    J(q,N) = C ∫₀ᴺ exp(−qu) du,
    I₁(N) = J(p,N),    Iₐ(N) = 2 J(p,N) + 6 J(p−2,N).

The cutoff restricts proposal times for the limiting target. A target reached at finite N has a smaller radius, handled below. In the limit the founder's survival probabilities are

| Rival dilution | One specified direction | Entire open ball |
|---|---|---|
| p≤0 | 0 | 0 |
| 0<p≤2 | exp(−C/p) | 0 |
| p>2 | exp(−C/p) | exp(−2C/p−6C/(p−2)) |

The radial criterion is strict. Any proposal strictly inside the limiting shell pre-empts some finite part of its own outgoing ray. For any angular cap of solid-angle fraction r>0, the subset of dangerous births whose own direction lies in the cap has exposure r Iₐ. Thus the probability that the whole cap survives is at most exp(−r Iₐ). A countable basis of caps suffices. When p≤2, with probability one the set of surviving directions has empty interior. Strict defeat is an open condition in direction, so the surviving set is closed.

For 0<p≤2 two further facts hold.

* The union of any n fixed tip cones has exposure at most nC/p. The chance all n rays survive is at least exp(−nC/p)>0. No independence across those rays is needed.
* The expected fraction of directions lost is 1−exp(−C/p) by integration over directions. For p=1 and C=10⁻⁶, Markov's inequality gives probability greater than 99.9% that more than 99.9% of directions survive, yet almost surely no open angular patch stays perfectly intact.

This last conclusion requires arbitrarily fine spatial resolution and an unbounded expansion interval. A detector of finite angular resolution and a rule allowing small defects pose other questions. The result for p≤0 at one specified direction also does not settle the existence of exceptional random directions.

**Why two?** In d spatial dimensions the volume factor is (a+1)^d−(a−1)^d. For a≥1 it lies between 2a^(d−1) and 2d(a+1)^(d−1). Thus the same de Sitter calculation gives p>d−1 for positive probability of complete survival. For instance p=3 admits d=3 and excludes d=4. That comparison holds p fixed. If the rate instead tracks conserved particles per physical volume, p=d and every dimension passes. Dimensional selection requires an independent law for the creation of rivals.

## 4. Does the threshold survive a finite gravitating seed?

Use the exact expanding homogeneous comparison from [Clock Core](CLOCK_CORE.md), start the founder at the initial kick and stop at field x=1. Write T=t★, N=log a★, D=η★. Fix hR>2. As the kick g tends to zero, T and N diverge, D→1/h and 2D<R eventually. Every fixed nonzero g has a finite interval. For finite intensity all outcomes considered here then have strictly positive void probabilities.

The small-kick estimates in Clock Core give constants 0<m≤H≤M independent of small g up to entry, and ∫₀ᴺ |H−h| du = O(1). For the latter, H−h=O(Y²) throughout the long near-maximum segment with ∫Y dt bounded, and the remaining segment has bounded duration. In e-folds,

    d(u) = ∫ᵤᴺ exp(u−v)/H(v) dv,
    (1−exp(u−N))/M ≤ d(u) ≤ (1−exp(u−N))/m,

    I₁/C = h⁴ ∫₀ᴺ exp(−pu) d(u)³/H(u) du,
    (Iₐ−2I₁)/C = 6h⁴ D² ∫₀ᴺ exp((2−p)u) d(u)/H(u) du.

At fixed u the background tends to H=h by continuous dependence, and the exponential tail gives d→1/h. In each integrable regime dominated convergence recovers the finite entries of the table. In the divergent regimes the displayed bounds, using u≤N−1 for lower bounds, show divergence. For p<2 the additional exposure is bounded above and below by positive constants times exp((2−p)N).

At the critical exponents one can also identify the slope. Integrating the convolution bound gives ∫₀ᴺ |d−1/h| du = O(1) from ∫₀ᴺ |1/H−1/h| du = O(1) and the missing exponential tail. Therefore I₁/C=N+O(1) for p=0, and Iₐ/C=6N+o(N) for p=2. This proves the same probability limits for the family of finite cores. It does not assert an infinite nowhere-dense pattern at finite g, or almost sure convergence across different preparations.

[Two-step-size integration](clock_contest.py) at h=0.5, hR=3 and p=1 gives the following values. The probabilities use the illustrative choice C=10⁻⁶.

| Kick g | I₁/C | Iₐ/C | Chance of intact ball |
|---|---:|---:|---:|
| 10⁻² | 1.1145 | 6.267 × 10³ | about 99.38% |
| 10⁻⁴ | 1.0020 | 6.248 × 10⁵ | about 53.54% |
| 10⁻⁸ | 1.0000 | 6.247 × 10⁹ | below 10⁻²⁷⁰⁰ |

At the last kick the fixed tip survives with probability about 99.9999%. The tiny probability in the last column is evaluated via its logarithm. A smaller kick buys the centre more isolated phase in the original core calculation. It can simultaneously make the first founder's territory much more fragmented.

## 5. Control with a different expansion law

Restart the competition at plateau entry with no pre-existing rivals, constant Γ and a new founder. Write L=2a★H★D where D now measures comoving distance since entry. Then L=exp(2αX)−1. For remaining radius ρ, full isolation requires L<ρa★H★. The volume element in dimensionless conformal distance u=2a★H★(η−η★) has weight (1+u)². Let K=πΓ/(720 H★⁴). Direct integration gives

    I₁ = K L⁴ (L²+6L+15),
    Iₐ = K L⁴ (32L²+132L+210).

The ratio increases strictly from 14 to 32 as the distance increases over the unbounded homogeneous comparison. A finite core may only realise a portion of this range. The factor is bounded here. The large disparity in section 4 comes from the earlier, nearly exponential expansion.

## 6. Evidence and assumptions

[ClockContest.lean](ClockContest.lean) verifies the first-arrival geometry in a real normed space, the area factorisation, the limiting shell integral, decay and convergence lemmas, the zero probability of any clean basis patch given the cap bounds, the dimensional shell bounds, the plateau integrals and the ratio comparison. It takes the stochastic void bounds as inputs. The Poisson construction, identification of the FLRW geometry, the weak-kick asymptotics, angular integration and the interpretation of an inherited label remain analytical arguments or assumptions.

Checks include 11,685 collinear first-arrival cases, 199 exact polynomial comparisons, 20 finite-time de Sitter quadratures and six finite Einstein–scalar cores. The numerical calculations integrate exposure on a supplied geometry. They do not evolve a network of interacting fields. An actual competing order parameter may merge with the founder, displace it, or change the metric. Deriving that collision law and the supply of rival nuclei from a reversible system remains open.
