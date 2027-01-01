# Where can two independent phases get their first agreement?

A shared random input can correlate two initially independent phases while each remains exactly uniform. The example uses a local reversible swap with a biased auxiliary bit. A common permutation acting on the phases alone leaves independent uniform phases unchanged.

## A local mechanism

Start two registers independently uniform on five labels. Each kick supplies the same ordered pair of distinct labels (i,j) to both sites, drawn uniformly from 20 choices. Each site also receives its own independent fresh bit, true with probability p. If the phase is i or j, swap its binary identity within the pair with the incoming bit. True selects i. Otherwise leave both values alone. Retain the outgoing bit. Applying the same swap again with that bit restores the input.

Neither site reads the other. The common address is external coordination. The fresh bits supply local order when biased. With independent addresses, the two initially independent sites stay independent by symmetry. With a common address but fair bits, the full uniform distribution is invariant. With biased bits the two conditional phase distributions become concentrated on the same preferred label. Averaging over addresses restores uniform individual marginals.

This is a discrete model motivated by [common-impulse synchronisation](https://journals.aps.org/pre/abstract/10.1103/PhysRevE.72.026220). Labels alone have no angular metric here. The model assumes no particular cellular oscillator or molecule.

## How much agreement accumulates?

Write u = (1+4b)/5 for the probability of agreement, c = p²+(1−p)² for the probability the two incoming bits agree and L = (2p−1)². Simultaneous relabelling symmetry makes the joint law uniform within the equal and unequal cases. An equal pair is addressed with probability 2/5. For an unequal pair, both labels must be addressed, with probability 1/10. Thus

    10u′ = u(6+4c) + (1−u)c
    b′ = [2L + (15+3L)b]/20.

Starting at zero, after n kicks the bias is [2L/(5−3L)] times [1−((15+3L)/20)ⁿ]. For [reference votes](ECHO_REFERENCE.md) with retention 0.8, the seed must exceed (3−√5)/8 ≈ 0.09549 to approach the upper fixed point. Independent trees need independent address sequences across pairs, even though the two sites of each pair share an address.

| Probability p | Limiting bias | Kicks to clear threshold | Fresh bits per pair | Input relative entropy in nats at crossing |
|---:|---:|---:|---:|---:|
| 1/2 | 0 | Never | — | — |
| 2/3 | 0.04762 | Never | — | — |
| 3/4 | 0.11765 | 7 | 14 | 1.8314 |
| 7/8 | 0.33962 | 2 | 4 | 1.2655 |
| 1 | 1 | 1 | 2 | 1.3863 |

The last column counts 2n[p ln(2p)+(1−p) ln(2(1−p))] relative to independent fair bits. This measures order supplied. It is not a heat measurement. The address source, stored outgoing bits, noise and control operations also belong in a physical budget.

## Spend the same supply on time or population size

For a budget of M kicks compare balanced trees of depth d with 3ᵈ independent pairs and floor(M/3ᵈ) kicks per pair. Use vote retention 0.8. This holds the kick budget fixed. It ignores additional voting costs and differences in elapsed time.

| p | Budget | Bias on one pair | Best bias | Pairs at optimum |
|---:|---:|---:|---:|---:|
| 0.75 | 21 | 0.11687 | 0.11687 | 1 |
| 0.75 | 243 | 0.11765 | 0.11928 | 9 |
| 0.875 | 21 | 0.33204 | 0.33204 | 1 |
| 0.875 | 243 | 0.33962 | 0.37119 | 9 |
| 1 | 243 | ≈1 | ≈1 | 1 |

Clearing the threshold alone can mean very little at finite size. At p = 0.75, seven kicks give bias 0.095550. Even twenty voting levels starting there produce only 0.095606 and require over 48 billion fresh bits. These are recurrence evaluations, not a simulation of billions of registers.

**Thesis.** A shared disturbance can give independent systems a common reference if each can draw on local resources. Large populations help only in some regimes of this model. The initial source of biased bits and the common addressing mechanism remain external.

[Lean](../lean/mathlib/Unification/Signalling/EchoDrive.lean) checks swap inversion, the agreement update algebra and the link to the vote. The symmetry argument and iteration are on paper. The [replay](../checks/verify_echo_drive.py) uses rational enumeration of phases, addresses and auxiliary inputs for the transition checks, followed by floating-point budget comparisons.

    (cd lean/mathlib && lake build Unification.Signalling.EchoDrive)
    python3 -B checks/verify_echo_drive.py
