# Can a profitable exchange shorten a receiver’s working life?

Yes, in a finite-reserve example. The effect survives a rule requiring the receiver to cover even the worst possible debit. Paying almost the same amount each time reverses the comparison.

## A signed payment

Keep the [reserve model](TRANSFER_SOLVENCY.md) with fresh independent inventories. Start at the capacity of 270 ticks. Authorise up to three probes when the balance is at least 198, otherwise one when affordable. Below 45 the receiver shuts down. A probe costs 45 ticks. The first full slot pays 117, 78 or 52 ticks according to its position. A three-probe authorisation only declines exchange after three misses.

Assume an external account settles a fraction of the conditional expected exchange advantage. This is a new payment contract. It requires a settlement process that can check stock after the decision. The receiver sees only the probes. For a refusal at stock x the contract pays the floor of

    9 × 22 h(x) / (8.98 × Pr(x) × divisor)

in ticks, where h is the prior-weighted rare-member coefficient. At divisor 100 the two possible stocks after three misses pay +96 at two and −63 at three. The mean payment per authorisation, including zero payments, is +0.898 ticks. Three probes and the largest debit together cost 198.

## Same mean, different exposure

| Settlement on each authorisation | Expected authorisations over 100 encounters | Shutdown by 100 |
|---|---:|---:|
| None | 51.13 | 61.07% |
| Conditional on the outcome | 48.21 | 69.64% |
| Independent draw from the same payment distribution | 50.43 | 62.17% |
| Same mean paid in zero or one tick | 51.47 | 60.50% |

All four policies use the same 198-tick threshold and incur no unpaid debt. The independent draw preserves both signs and their probabilities. It breaks the link between the debit and a search that has already spent 135 ticks without a hit. The last row assumes an outside party bears the variability. Equal means apply per authorisation before capacity clipping. The number of authorisations itself changes.

## A limit to the comparison

At the less conservative threshold of 135, conditional payments still increase shutdown relative to no settlement (73.05% versus 71.40%). Now the conditional policy makes slightly more full searches than the independent draw, despite a higher shutdown probability. At divisors 20 and 10 the conditional policies have identical balance trajectories for the same draws. Either positive payment fills even an empty account and either negative payment exhausts even a full one. Larger amounts affect overflow and unpaid losses. This comparison keeps the controller fixed and allows default.

The [insurance model](TRANSFER_INSURANCE.md) combines two finite reserves.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSettlement.lean) proves the finite-path balance identity including overflow and unpaid losses, and the one-step overflow inequality for assigning a credit to a lower balance. The [exact checker](../checks/verify_transfer_settlement.py) propagates integer probability weights, verifies matched payment laws and checks the aggregate balance identity. The numerical comparison is outside Lean. No physical conversion from selection score to spendable resources has been established.

    python3 -B checks/verify_transfer_settlement.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferSettlement

**Thesis.** A useful distinction can be expensive to preserve when its mistakes come due precisely when stocks run low. Sharing the risk could support sensing, provided someone can afford to carry that risk.
