# Can a small neighbourhood protect contributors from an unattached rival?

Yes, in a population with many small patches. A separated noncontributor may find no other separated family nearby. In one example a rare noncontributor declines with four resident families in each patch and spreads with five. The contributor can enter a population of noncontributors in both cases.

## What is finite?

Keep the [paid tethers and two routes](ATTACHMENT_ENTRY.md). Before movement, randomly group families of the same parental parity into patches of N+1 sibling pairs. Separate each pair independently. All separated individuals in a patch rematch uniformly in pairs, including the possibility of reunion with their own sibling. Intact siblings continue to exchange with each other. Histories are independent given parity. Reproduction competes across patches and the next generation forms fresh patches.

Take a rare focal family among N resident families. The population contains many patches, so an additional rare family is negligible at the invasion boundary. This is a local encounter limit. It does not estimate fixation or extinction in a finite population.

## How many partners are available?

Conditional on focal separation and k separated resident pairs, each focal sibling has 2k+1 possible partners. Exactly one is its own sibling. The chance of meeting a resident is therefore f(k) = 2k/(2k+1). Write H(N,p) for the mean of f(k) when k is binomial with N trials and separation probability p.

Let a = 2^(−n−1) be the separation probability of a contributing pair with n tethers, and b = 1/2 that of an unattached pair.

* A rare noncontributor receives a gift with probability b H(N,a).
* A rare contributor misses an otherwise available gift with probability a H(N,b).

For one resident family both expressions equal 2ab/3. As N grows, H increases strictly for positive p since one more separated family increases f(k). For fixed positive p, H approaches one. The unlimited-pool approximation therefore depends on the number of *separated* families. At fixed N and increasing tether count, b H(N,a) instead tends to zero.

## Where the invasion test changes sign

Use the [same growth comparison](SHARING_ENTRY.md) at reproductive gain 1/8000. A contributor resident has matrix P−nD. A rare noncontributor has matrix S+b H(N,a)T, with T positive. Its growth factor increases with N. The reverse comparison uses P−nD−a H(N,b)T against S. Every listed contributor already passes the more demanding unlimited-pool test and can therefore enter for every finite N.

| Four-slot failure law | Price per tether | Tethers | First N allowing noncontributor invasion |
| --- | ---: | ---: | ---: |
| Original | 0.000001 | 22 | 6 |
| Original | 0.000001 | 25 | 39 |
| Original | 0.000001 | 26 | 75 |
| Adjusted | 0.0000025 | 24 | 4 |
| Adjusted | 0.0000025 | 25 | 5 |

N excludes the focal family. Below each cutoff contributors resist this rival. At and above it, both strategies invade from rarity. Their interior dynamics remain undetermined. In a patch with just one resident family the resistance result even survives requiring the two families to exchange whenever both split.

## Checks and interpretation

[Lean](../lean/mathlib/Unification/Signalling/FiniteRematch.lean) verifies the increasing expectation recurrence for any strictly increasing partner probability, the cross-multiplied increment for f and the one-resident identity. The [exact replay](../checks/verify_finite_rematch.py) evaluates the binomial sums on both sides of each threshold. It also certifies the same signs with just the one-separated-family event as a lower bound and f(k) ≤ 2k/3 as an upper bound. The limits and growth argument are analytic.

    (cd lean/mathlib && lake build Unification.Signalling.FiniteRematch)
    python3 -B checks/verify_finite_rematch.py

[Koschwanez, Foster and Murray (2011)](https://doi.org/10.1371/journal.pbio.1001122) found a growth advantage for clumped budding yeast under low sucrose. Their system concerns local access to products of extracellular digestion. The pair model asks a different question about access after separation. A useful biological observation would record how often a detached individual actually encounters an unrelated resource producer before the opportunity to exchange ends. Counting the cells in a clump alone cannot supply that probability.
