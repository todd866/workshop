# Can a receiver finish without a shared clock?

The [ring protocol](TRANSFER_REACH.md) uses ideal priorities and a common stopping round. A different implementation generates the same symmetric repair law using finite messages and a variable number of fair bits. Its fastest exact sampler reveals something by finishing early. Making the bit count independent of the result costs about 0.91 extra bits on average.

## Sample the pattern directly

There are M = binom(115,57) ordinary patterns, each with 57 cheap bills. Each has probability 115/(116M). The all-cheap pattern has probability 1/116. These are the [symmetric coverage probabilities](TRANSFER_MUTUAL.md). A fixed budget of k fair bits cannot produce them exactly, even with early stopping. Padding to depth k would make the all-cheap probability an integer multiple of 1/2ᵏ. The factor 29 in 116 rules that out.

The sampler uses the classical Knuth–Yao binary probability tree, described by [Saad and colleagues](https://proceedings.mlr.press/v108/saad20a/saad20a.pdf#page=3). The application here concerns which distinctions have to be sampled and what the stopping time reveals.

At bit depth k there are L = 2ᵏ equally likely prefixes. For an outcome of probability p, at most floor(Lp) prefixes may already resolve to that outcome. Double the previous assignments and give each outcome its next binary digit in new leaves. This meets every quota simultaneously. Only the count of unresolved prefixes and the current prefix index are needed, since all ordinary labels have equal probability. The unfinished fraction is exactly

    [L − M floor(115L/(116M)) − floor(L/116)] / L.

The remaining mass tends to zero, so each label receives its full probability. Before bit 112 every completed output must be all-cheap. A deadline that discards unfinished draws can therefore distort the apparent repair law.

## Hide the outcome from the bit count

Here 115 divides M, so each ordinary label has probability 1/D with D = 116M/115. For the event of finishing by depth k to be independent of the output, the number of completed prefixes must be a multiple of D. Otherwise even one ordinary label could not receive its exact conditional share.

Double the unresolved interval on each new bit. Whenever at least D choices are present, resolve a block of D, one choice per ordinary pattern and M/115 choices for all-cheap. Recycle the remainder. The unfinished fraction is (L mod D)/L, meeting the independence bound at every depth. Stopping at any particular depth also preserves the law, by differencing successive completed counts.

| Exact draw | Mean fair bits | First depth with at least 99.9% complete |
|---|---:|---:|
| Full uniform ordering of 116 priorities | 633.272 | 643 |
| Repair pattern only | 111.787 | 120 |
| Pattern with independent stopping depth | 112.694 | 120 |

Means sum the unfinished probabilities through depth 800. The omitted tail is bounded by the number of labels or the block size divided by 2⁸⁰⁰, below 10⁻¹⁰ bits. These are random input bits. They do not count transmitted bits, erasures, energy or elapsed time.

## Completion by message arrival

One marker starts the draw and sends the result around the directed ring. It can draw locally, or collect one bit per returned request. For an ordinary label, the packet contains a rank, the number of sites left and the remaining cheap count. With l sites and v cheap bills left, the first binom(l−1,v) ranks assign the current site a dear bill. Otherwise subtract that block and decrement v. Pass the reduced state to the next site. An all-cheap flag can travel along the same path. Packet return acknowledges completion. The model requires reliable delivery, an agreed population size, a designated marker and finite integer arithmetic. It has no common tick and no fixed worst-case bit deadline.

The marker makes a central choice. This implementation replaces distributed comparisons with a shared draw. Independence of the number of random bits does not conceal packet contents or implementation-dependent delays.

The [minimum repertoire](TRANSFER_PATTERNS.md) relaxes symmetry among recipients and reduces fresh randomness.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferDeadline.lean) checks the fair-bit obstruction, prefix quota, digit and frontier arithmetic, fairness equation and independence bound. The tree and routing arguments are on paper. The [exact check](../checks/verify_transfer_deadline.py) enumerates both trees through depth 24 for five small populations, checks ordinary ranks and computes the 115-family tails.

    python3 -B checks/verify_transfer_deadline.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferDeadline.lean

**Thesis.** A completed pattern and the time at which it becomes available can carry different information. An observer who sees only completed events can infer a different organisation from one who also tracks unfinished work.
