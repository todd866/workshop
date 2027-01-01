# Can separately circulating components assemble a useful copier?

Three complementary parts can meet by chance and still fail to leave a growing lineage. In this example, changing which parts are lost together changes the sign of long-run relative growth while every part keeps the same individual retention probability.

## One round of assembly

Randomly partition n = 3m distinguishable parts into m triples without replacement. Counts a, b and c supply three distinct roles. The rest are inert. One of each role completes the [three-contact loop](ECHO_LOOP.md). A missing role leaves the copier incomplete. This assumes compatible parts and a way to connect them on contact. It does not explain how they arose.

Let K count complete triples. A specified slot is complete with probability 6abc/[n(n−1)(n−2)]. Conditional on success, the remaining counts each fall by one. For n ≥ 6,

    M = E[K] = 2abc/[(n−1)(n−2)]
    E[K(K−1)] = M × 2(a−1)(b−1)(c−1)/[(n−4)(n−5)].

When M > 0 the probability of at least one complete triple is at least M²/E[K²] by the nonnegative mean square of E[K²] times the success indicator minus M K. For the exact probability, sum the alternating inclusion-exclusion terms E[choose(K,j)] starting with j = 1. The checker obtains each term by removing one successful triple from the inventory.

| Role counts among 3,000 parts | Mean complete | Lower bound | Chance of at least one |
|---|---:|---:|---:|
| 200, 200, 200 | 1.780 | 64.55% | 83.48% |
| 20, 290, 290 | 0.374 | 27.63% | 31.48% |
| 0, 300, 300 | 0 | 0 | 0 |

All three inventories contain 600 active parts. This route uses standing variation, a different initial condition from [small changes to one copying mode](TRANSFER_CROSSING.md).

## After outside supply stops

An intact parent can reproduce each role locally. A missing part ends that descendant's contribution to the complete lineage. With all three roles present, each copies its own switch with independent error 5%. This retains q = 0.9³ = 0.729 of the three-way contrast. Keep the [fidelity comparison](TRANSFER_FIDELITY.md) with environmental persistence 75%, funding contrast s = 1/7 and overhead C = 1+0.012q including the base cost. Loss events are independent of the switches, environment and funding. For intact transmission probability H the effective cost factor is C/H.

* **Joint transmission.** All three roles survive or all three are lost. With H = 0.999 the effective overhead is 0.976%. The prior positive growth bound at 1% applies.
* **Independent transmission.** Each role survives with probability 0.999 independently. Now H = 0.999³ and the effective overhead is 1.178%. By the [mean contrast bound](TRANSFER_CROSSING.md), Z = (q/2)s/[1−(q/2)(1−s²)] bounds the expected contrast from a balanced start. Even sZ is only 1.157%. Jensen's inequality gives negative long-run log growth relative to reset.

The comparison uses the same recruitment costs for both arrangements and charges failed copies. Any extra cost of holding the parts together must be counted separately. The probability of assembly is finite and exact. The subsequent comparison concerns relative growth in a divisible population. It gives no probability of establishment from a single founder.

The [founder calculation](TRANSFER_FOUNDER.md) adds a demographic model for descendants of a single complete group.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferAssembly.lean) checks the moment cancellations, coverage inequality from the square, contrast and two cost comparisons. [Exact checks](../checks/verify_transfer_assembly.py) compare inclusion-exclusion and both moments against exhaustive enumeration of 304 inventories at sizes six and nine, then evaluate the larger cases. Run python3 checks/verify_transfer_assembly.py and, under lean/mathlib, lake build Unification.Signalling.TransferAssembly. Counting, probability limits and the interpretation of the growth bounds are on paper.

**Thesis.** A shared fate can protect the operation of a relationship without improving the reliability of any single component. The model leaves the origin and cost of shared transmission open.
