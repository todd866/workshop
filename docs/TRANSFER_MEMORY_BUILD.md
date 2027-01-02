# When can an empty reserve build and maintain a receiver?

At the same mean income, smaller and more frequent deposits can either help or hurt. The direction changes with the cost of keeping the receiver operating.

## Starting from zero

Start with an empty store of capacity 12 and no operating receiver. Convert the second pair's [surplus](TRANSFER_MEMORY_CARRY.md) into whole units of 12 ticks, dropping the remainder each round. Independent fresh draws deposit 0, 2, 5 or 12 units with probabilities approximately 0.65003, 0.01157, 0.15935 and 0.17905. The control replaces these deposits by 3 with probability mean/3 and 0 otherwise. Both means are 2.96846 units per round.

Before seeing the current draw, either wait or operate. Waiting costs nothing and loses any existing assembly. Operating costs R plus B if the previous round was idle. Pay before receiving the deposit and clip the new reserve at 12. No borrowing or partial builds are allowed. An operating receiver can use the earlier vote rule. Its expected access gain is the earlier G because today's encounter is independent of the decision to operate. The control changes only the input to storage, leaving the encounters unchanged.

## Optimal long-run expected fraction of rounds operating

| Build B | Upkeep R | Exchange surplus | Smaller deposits |
|---:|---:|---:|---:|
| 8 | 1 | 98.55% | >99.99% |
| 8 | 2 | 74.82% | >99.99% |
| 8 | 3 | 44.70% | 95.92% |
| 8 | 4 | 33.27% | 24.74% |

At R = 4 even the largest control deposit falls short of one round's upkeep. After starting at 12 the store empties immediately before the next deposit, so an uninterrupted second round is impossible under the control. A large exchange surplus can instead fund another round. At R = 3 a control deposit can replace the entire running cost.

Operating whenever affordable attains the optimum for both columns. With exchange income the same policy is optimal in all 42 cases with R from 1 through 4 and B from 1 through 13−R. A first payment above capacity precludes assembly. Even a high operating fraction permits loss and rebuilding. Runs of zero deposits can exhaust any continuously operating receiver here.

## Verification and scope

For each of 26 states i the [exact checker](../checks/verify_transfer_memory_build.py) solves for a rate g and a bounded potential h with h(empty, off) = 0. It checks every affordable action a, with a = 1 for operating and 0 for waiting.

    a + E[h(next) | i,a] ≤ g + h(i)

The selected action attains equality. Averaging over any history-dependent policy that cannot see future deposits and summing leaves an endpoint difference bounded independently of the horizon. Dividing by the horizon gives the bound on long-run expected service and equality for the selected policy. [Lean](../lean/mathlib/Unification/Signalling/TransferMemoryBuild.lean) checks the finite summation after clearing denominators, the capacity obstruction and the vote ranking under positive service. The transition probabilities and numerical certificates are checked in Python.

    python3 -B checks/verify_transfer_memory_build.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferMemoryBuild

**Thesis.** Running costs can reverse which supply pattern sustains more activity at equal mean supply. Here assembly is a priced transition. The store, conversion rule and ability to build a working sensor are assumptions. The result concerns availability and does not derive molecular construction or evolutionary selection.
