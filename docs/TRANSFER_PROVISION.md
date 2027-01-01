# Can one local comparison determine how many sources a population builds?

A family draws two resource connections. Do they lead to the same source? In this model, seeing that one distinction lets families build roughly √(2N) sources from N separate decisions. At the same price, families that know the total number of sources but cannot recognise a duplicate stop at two.

## What each family can do

Keep the [founder budget](TRANSFER_UPKEEP.md) and its two conditional offspring slots. Change access and payment. Each generation begins with an empty pool. Families act once in sequence. Each can open at most one fresh independent source, paying fraction c of its own recruitment budget. The first family must open one to reproduce. Later families draw twice uniformly with replacement from the pool. An opened source also becomes available to later families. Each family keeps only the connections it drew or opened.

Every source independently works with probability 3/4. Outcomes are revealed after decisions. One working connection suffices to fund both slots. A purchase multiplies the buyer's conditional slot probabilities by 1−c. The objective is expected immediate offspring. All class factors cancel from the comparison.

| Draw | Funding without purchase | Funding with purchase | Buy when |
|---|---:|---:|---:|
| Same source twice | 3/4 | 15/16 | c < 1/5 |
| Two distinct sources | 15/16 | 63/64 | c < 1/21 |

Thus for 1/21 < c < 1/5 the family buys precisely on a duplicate. Neither N nor a target pool size enters its decision.

## A control with more global information

At c = 1/8 hide the comparison, keep both draws and tell the family the current source count k. The probability of a duplicate is 1/k. Multiplying the expected payoffs by k, the family buys if

    (k−1)15/16 + 3/4 < (7/8)[(k−1)63/64 + 15/16],

equivalently 13k < 25. Only k = 1 qualifies. Every generation has at most two sources, giving at least a 1/16 chance of total failure. Extinction follows almost surely.

## How the pool grows with the comparison

Given k sources, the next family increments the count with probability 1/k. Starting with one, write K for the count after N families. The conditional increment of the square is 2+1/k, so E[K²] = 2(N−1)+E[K] ≤ 3N. At 100 families exact enumeration gives E[K] ≈ 14.43.

The number of additional families needed to reach k+1 sources is a sum of independent geometric waiting times with success probabilities 1/j for j = 1,…,k. Its mean is k(k+1)/2 and variance k(k+1)(k−1)/3. Chebyshev's inequality at k near (1±ε)√(2N) gives K/√(2N) → 1 in probability.

## Why a single founder has a chance

Condition on the initial classes and the graph of connections before source outcomes. The N−K nonbuyers have two distinct sources. Even the less productive class averages more than 1.05 offspring on these draws. If K ≤ N/100, the conditional expected total exceeds 1.03N. The probability that K exceeds this cutoff is at most 30000/N.

Two families with disjoint connections have independent offspring counts conditional on the graph. Each earlier family uses at most two sources. With k sources available, the next family's chance of overlapping any particular earlier family is at most 4/k. Its new purchase cannot overlap. Summing over pairs, the expected number of overlapping pairs is at most 4N(E[K]−1), since 1/k is also the opening probability.

Individual counts lie between zero and two. Bounding each conditional variance and each overlapping covariance by four gives expected conditional variance at most 4N + 32N E[K]. Hence the chance of fewer than 1.02N offspring is bounded by

    30000/N + (4N + 32N√(3N))/(0.01N)².

This is a loose bound for large N. Starting sufficiently large, its sum along 2% growth is below one. A first-failure union bound gives positive probability of growing forever. One founder can reach any required finite starting scale by a finite run of complete funding and successful slots. The proof gives no practical estimate of that probability.

The [recognition budget](TRANSFER_RECOGNITION.md) charges for consultation and alarms and allows mistakes.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferProvision.lean) checks the two purchase thresholds, hidden-label comparison, moment and waiting-time algebra, overlap count and growth margins. [Exact checks](../checks/verify_transfer_provision.py) enumerate source outcomes, pool distributions through 100 families and probe overlaps through 50 sources. Run python3 checks/verify_transfer_provision.py and, under lean/mathlib, lake build Unification.Signalling.TransferProvision. The probability limits and survival argument are on paper.

**Thesis.** A local signal can be valuable because it reveals a shared vulnerability. The comparison assumes free recognition, free probes, no congestion, fresh independent sources and immediate optimisation. It leaves the origin and maintenance of recognition open.
