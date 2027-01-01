# Can a full reserve remember when it was replenished?

The [first transaction](TRANSFER_TRIAL.md) assumed a record of the outcome. Here a different, simpler record arises from recovery itself. A stock can be equally full after two different histories while its capacity to respond still carries information about age.

## Biological motivation

In a [1999 Neuron study of a calyx-type synapse](https://pubmed.ncbi.nlm.nih.gov/10482247/), recently replenished vesicles had a seven- to eightfold lower release probability than vesicles resident for more than 30 seconds. [Later work on the rat calyx of Held](https://pubmed.ncbi.nlm.nih.gov/18450780/) considered several interacting processes during recovery. These observations motivate separating availability from release readiness. Neither paper establishes the particular dynamics below.

## Two equally likely histories

All units were replaced together either one interval ago or two. Both stocks are full. Fresh units mature irreversibly, each remaining fresh with probability q per interval conditional on still being fresh. The fresh probabilities at the probe are q and q². A mature unit releases with probability m and a fresh one with probability l < m. The older stock's release advantage per unit is

    (m − l) q(1 − q).

This peaks at q = 1/2. If maturation is immediate or never occurs, age information disappears. A one-unit reader guesses older on release and recent otherwise. Its accuracy is half plus half the release advantage. With a fee c per release relative to a correct decision worth one, the interior optimum for that reader shifts to q = (1+c)/(2(1−c)) when 0 ≤ c < 1/3. Declining to probe remains an option.

## Independent and shared maturation

For illustration take m = 1/2 and l = 1/16. These are synthetic probabilities. With independent maturation and independent release conditional on maturity, the count is binomial under each history. A single comparison of the count with a cutoff gives the more likely history.

| Units read at q = 1/2 | Guess older from this many releases | Accuracy | Mean units consumed |
|---:|---:|---:|---:|
| 1 | 1 | 55.47% | 0.336 |
| 16 | 6 | 68.14% | 5.375 |
| 64 | 22 | 82.48% | 21.5 |
| 128 | 43 | 90.59% | 43 |

Now let every unit share one maturation state. The release probability of any one unit under each history is unchanged. Even a perfect observation of the shared state gives at most (1 + q − q²)/2, hence **62.5%**. This bound applies to any readout whose distribution given that state is independent of age. The 128-unit count at q = 1/2 nearly reaches it. More releases can clarify the common state but cannot add independent samples of maturation.

## When reading consumes the resource

The table maximises accuracy minus c times mean releases, allowing no probe, 1 to 128 independently maturing units and q from 0 to 1 in steps of 1/64.

| Fee c | Units | q | Net reward |
|---:|---:|---:|---:|
| 0 | 128 | 36/64 | 0.908 |
| 0.001 | 128 | 38/64 | 0.869 |
| 0.01 | 43 | 44/64 | 0.660 |
| 0.1 | 1 | 39/64 | 0.524 |
| 1 | 0 | — | 0.500 |

These are grid optima. Hardware, refilling and the cost of retaining a decision are outside this calculation. A release is charged once. The reward is a decision score, with no conversion to metabolic energy.

The [spending trace](TRANSFER_WRITE.md) connects release readiness to a decision about repeating an exchange.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferAge.lean) checks the release gap, its upper bound, the one-unit decision and price shift, and the bound for any reader of a single shared maturity state. The [exact calculation](../checks/verify_transfer_age.py) compares count likelihoods, checks the cutoff and evaluates both models at 8,320 settings. Run `python3 -B checks/verify_transfer_age.py` at the root and `lake env lean Unification/Signalling/TransferAge.lean` in `lean/mathlib` with the import built.

**Thesis.** A resource can retain history in the distribution of readiness across its parts. That may support a simple decision even when the total stock reveals nothing. This example records age. It leaves open how the sign of an exchange could be written into such a distribution.
