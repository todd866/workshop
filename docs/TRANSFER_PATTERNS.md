# How many repair patterns does the population need?

The [deadline calculation](TRANSFER_DEADLINE.md) required every set of 57 families to be equally likely to receive the cheaper bills in an ordinary round. Drop that symmetry and 116 possible patterns suffice. They preserve every individual and pair distribution and [pay every bill](TRANSFER_MUTUAL.md). No smaller repertoire is possible.

| Property | Uniform choice among ordinary subsets | Minimum repertoire |
|---|---:|---:|
| Possible patterns | 1 + binom(115,57) | 116 |
| Mean fair bits for the specified sampler | 111.787 | 7.436 |
| Smallest number of differing signs | 2 | 58 |
| Mean product over triples | 1/113 | 1/113 |
| Root mean square of triple expectations | 1/113 | 1/√113 |

## Why the minimum is 116

This uses the classical connection between pairwise independence and Hadamard matrices. See [Gavinsky and Pudlák on joint entropy](https://arxiv.org/abs/1503.08154). Fix any sign pattern y and write S = Σᵢ yᵢXᵢ for its overlap with a random pattern. Fairness and pair independence imply E[S] = 0 and E[S²] = 115. Hence E[(1+S)²] = 116. A full match contributes 116², so its probability cannot exceed 1/116.

At exactly 116 outcomes each therefore has probability 1/116. Every other outcome must have overlap −1 with the reference. This means 58 disagreements. With the required all-cheap outcome present, each other row has exactly 57 cheap bills. The set of allowed rows protects a recorded pattern against up to 28 sign errors by unique nearest decoding. That requires access to the pattern set and a decoder. It cannot undo a repair shortfall that has already occurred.

## A reproducible construction

Use four symmetric circulant blocks of order 29 in the [Williamson construction](https://www.cs.ox.ac.uk/teaching/courses/projects/sample/3rdYear/Implementing%20Hadamard%20Matrices%20in%20SageMath.pdf#page=24). The [check](../checks/verify_transfer_patterns.py) includes four integer witnesses from a search over symmetric sign rows. It checks every nonzero cyclic lag, assembles the signed blocks, and flips row and column signs to make the first row and column positive. Remove the constant column. Choose one row uniformly.

The resulting 115 columns are balanced and orthogonal. Each pair takes each sign combination 29 times. The new assumption is that participants retain distinct column assignments. A uniform row index needs log₂(116) ≈ 6.86 bits of entropy. Drawing it by recycling incomplete blocks of 116 as in the deadline calculation takes 7.436 fair bits on average and finishes by bit 17 with probability above 99.9%. This counts fresh randomness. Storage, distribution, decoding and assignment costs remain outside the calculation.

## A distinction a triple can reveal

Let cᵢⱼₖ = E[XᵢXⱼXₖ]. For a minimum repertoire the constant column and the 115 sign columns form an orthonormal basis under uniform averaging. For each pair i,j the pointwise product XᵢXⱼ has squared norm one and is orthogonal to the constant and both factors. Expanding it in the remaining columns gives

    Σ over k distinct from i,j of cᵢⱼₖ² = 1.

Thus the mean square over triples is 1/113. The earlier coverage theorem fixes the mean at 1/113. In the symmetric law every triple has that same expectation. In the compact law the expectations must vary. In the constructed example they range from −108/116 to 60/116. A measurement of the spread of triple expectations can therefore distinguish organisations that agree on every pair and on the average triple product.

The [queue model](TRANSFER_QUEUE.md) derives role separation from the cost of waiting for service.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferPatterns.lean) checks the overlap bound for empirical laws with the stated moments, equality conditions and distance arithmetic. The basis argument is on paper. Exact checks cover all 116 rows, 6,555 pair tables, 6,670 distances and 246,905 triple expectations.

    python3 -B checks/verify_transfer_patterns.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferPatterns.lean

**Thesis.** A population can substitute persistent differences in how its members interpret a short common signal for much of the randomness needed to allocate repairs. The same pair statistics can hide very different demands on memory and communication.
