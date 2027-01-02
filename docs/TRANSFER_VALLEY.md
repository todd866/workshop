# What must a population lose to acquire its first profitable reader?

In both [six-slot schedules](TRANSFER_SLOTS.md), the smallest unavoidable drop from a blind rule to any profitable reader is **7.00795 score units**. The same reader can be worth keeping and hard to acquire. This conclusion depends on which changes are available in a single step.

## Local changes

A plan is a binary decision tree. An edit can flip a terminal answer, replace a terminal answer with a probe and any two answers, or reverse that replacement. The edit can occur anywhere. Each probe costs five units. Use the same neutral mean fee, net scores and independent member sampling as before.

Every edit changes maximum depth by at most one. Every plan through depth two has nonpositive gross advantage in the exact comparison. At depth exactly two it must pay for a first probe and a second on at least one outcome. The rarer first outcome is empty, with probability p ≈ 0.401590. Every path from no sensing to positive net advantage therefore visits a score at most −5(1+p). This argument also covers paths to deeper readers.

One path attains that bound. Start by sharing. Add a probe but still share on either outcome. Add another probe after an empty slot, again always sharing. Finally probe after two empties and refuse only after a third. The intermediate scores are −5 and −7.00795. The final scores are +4.06966 and +4.25478. The first two changes consume resources while leaving the visible decision unchanged.

## Waiting under reversible selection

Suppose a discrete chain on plans uses these local moves and holds, with detailed balance weights exp(λ S) for net score S and λ positive. This is the [symmetric proposal model](TRANSFER_ENVELOPE.md) with the score conversion absorbed into λ. Start at a blind plan of score zero. For each depth-two plan j and step t, reversing paths gives

    Pᵗ(start,j) = exp(λ S(j)) Pᵗ(j,start) ≤ exp(−λ 5(1+p)).

There are 32 depth-two plans. By a union bound the chance of reaching any profitable plan by T steps is at most min(1, 32 T exp(−λ 5(1+p))). The bound can be loose. Stronger selection can suppress discovery even when it favours a completed reader. Installing a whole subtree in one step can bypass the barrier.

The [foraging model](TRANSFER_FORAGING.md) tests a second use for the first probes.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferValley.lean) proves the depth crossing and conditional score bound for finite edit paths. The [exact checker](../checks/verify_transfer_valley.py) checks the gross scores and costs, the attaining path and connectivity with and without the threshold. With two leaves and the recurrence N(d+1) = 2 + N(d)² there are 2, 6, 38 and 1446 plans through successive depths. Only three through depth three earn positive scores in each schedule. After fee shuffling none do. The waiting bound is on paper.

    python3 -B checks/verify_transfer_valley.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferValley

**Thesis.** Selection can preserve a reader whose construction required spending on observations before they affected behaviour. The edit model leaves open whether other uses of those observations can finance the intermediate steps.
