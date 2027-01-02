# When can two receivers insure each other?

Two [receivers with signed exchange payments](TRANSFER_SETTLEMENT.md) can keep sensing longer by pooling reserves. The size of the gain depends on whether their shortages coincide. With identical encounters and no overhead the gain is exactly zero on every path.

## A common budget

Start two separate receivers with 270 ticks each or one pool with 540 ticks. Keep the divisor 100 settlement contract. A separate receiver authorises three probes at 198 ticks, one at 45 through 197 and stops below 45. A pool authorises the same cutoff for both members using twice those thresholds. Both stop if the pool cannot cover two single probes. The pool combines receipts and losses before clipping to capacity. Each member interacts with a separate background of unconditional sharers.

In each round draw one complete outcome for both members with probability ρ. Otherwise draw twice independently. This preserves each member’s outcome law at a given cutoff. Fresh rounds are independent. A full authorisation allows up to three probes even if the first succeeds.

| Arrangement with no overhead | Expected full authorisations per member | Per-member shutdown by round 100 |
|---|---:|---:|
| Separate accounts, any ρ | 48.21 | 69.64% |
| Pool, independent | 88.90 | 6.29% |
| Pool, ρ = 0.25 | 77.66 | 23.81% |
| Pool, ρ = 0.50 | 66.80 | 41.25% |
| Pool, ρ = 0.90 | 51.56 | 64.80% |
| Pool, identical | 48.21 | 69.64% |

For independent accounts with independent draws the probability of losing both is 48.50%. For the pool both always stop together. The table compares fixed policies. It changes both the way balances combine and who can continue alone.

## The price of coordination

Charge one fee per active pair per round, requiring the fee in addition to the thresholds and deducting it before clipping. At ρ = 0.90 a one-tick fee still improves shutdown risk (65.53%), while four ticks make it worse than separate accounts (73.05%). With independent draws even sixteen ticks leave shutdown at 23.94%. At ρ = 0.50 and sixteen ticks the pool lowers shutdown to 67.63% yet authorises slightly fewer full searches than separate accounts (48.08). These are tested points, with no assumption of monotonicity.

The [exit comparison](TRANSFER_EXIT.md) allows either member to refuse renewal.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferInsurance.lean) proves pathwise equality under doubled balances, thresholds, capacity and identical increments. For nonnegative balances before clipping it also proves the one-step resource saving equals the smaller of one member’s excess and the other’s spare capacity when they straddle the cap, and zero otherwise. This identity alone does not determine long-run survival.

The [exact checker](../checks/verify_transfer_insurance.py) propagates the paired sums with integer weights and verifies total probability, balance changes including fees and overflow, the common-draw endpoint and the expected increments. The numerical comparisons are outside Lean.

    python3 -B checks/verify_transfer_insurance.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferInsurance

**Thesis.** Distinct exposure to the environment can help maintain a shared capacity to sense. The calculation assumes a binding agreement to pool. Whether each participant would choose to keep contributing remains open.
