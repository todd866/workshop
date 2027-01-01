# When is it worth changing several contacts at once?

In the [maintenance queue](TRANSFER_MAINTENANCE.md), one contact changes when renewal is delayed. Letting every delayed contact try can make protection more likely even when failed attempts cost resources. The result depends on what happens when two contacts try to occupy the same route.

## Competing for vacancies

Keep the nine distinct connections, four sources and 225 credits of nonrenewing backup. The working store starts empty. Start uniformly among the 216 unprotected networks. Success means reaching one of the four networks that can maintain all contacts in every supply assignment before backup fails.

Shuffle service order uniformly each round. This changes the earlier cyclic queue while preserving its uniform first waiting contact. If d credits must come from backup, exactly min(9,d) contacts are waiting. In the settings below d is a multiple of three, so three, six or nine contacts may try. Each independently chooses one of the same four endpoint edits as before. Only the three routes vacant at the start can be occupied. An unsuccessful contact retains its route.

* **One attempt** lets only the first waiting contact try.
* **Reject ties** leaves a contested route vacant.
* **Lottery** assigns each contested route uniformly to one of its claimants.

The first attempt is included in renewal. Charge each further attempt a fee taken from backup before editing, even when rejected. An unaffordable round stops the process. Fees do not generate additional waiting contacts.

## What changes

Probability of protection with no additional fee, rounded to percentage points with two decimals.

| Working capacity | One attempt | Reject ties | Lottery |
|---:|---:|---:|---:|
| 0 | 5.63% | 11.80% | 18.53% |
| 6 | 8.22% | 19.79% | 24.99% |
| 9 | 6.12% | 13.73% | 20.53% |
| 15 | 8.44% | 20.41% | 26.17% |

The drop from six to nine survives both alternatives. At six credits the lottery raises success from 8.22% to 9.19% even at a three-credit fee. At four credits it falls to 7.53%. The largest whole-credit fees that improve on a single attempt are

| Working capacity | Reject ties | Lottery |
|---:|---:|---:|
| 6 | 2 | 3 |
| 9 | 1 | 3 |

Fix the sequence of assignments and random choices. Until backup runs out the fee changes only the bill, so raising it cannot turn failure into success. This permits checking adjacent prices at each boundary.

## Does the lottery favour protective networks on its own?

Begin uniformly over all 220 networks, ignore the queue and force exactly nine attempts once. The protected share falls from 1.82% to 1.34% with the lottery and 1.04% with rejection. Forcing three or six also lowers it. One attempt preserves the uniform distribution. This control concerns a single round. It shows why the earlier symmetric single-edit transition law cannot simply be reused for simultaneous moves. In the queue, a protected group no longer needs to edit.

The [turnover comparison](TRANSFER_TURNOVER.md) keeps contacts changing even after the group reaches protection.

## Verification

The [checker](../checks/verify_transfer_concurrent.py) enumerates waiting subsets and proposals for representatives under relabelling of the four sources. It checks that relabelling preserves neighbourhoods and return laws. Occupied targets are collapsed into a failed attempt with their multiplicity. Each vacancy has at most four possible claimants, so twelve equally likely tickets split any tie exactly. The single-attempt counts agree with the earlier graph.

Reuse the exact distribution of the first backup claim after an empty start. For each claim size use the corresponding concurrent transition law. The store is empty again and the remaining backup strictly decreases. Outward rounding bounds probability errors below 10⁻¹⁴ before display rounding. Run python3 checks/verify_transfer_concurrent.py and, in lean/mathlib, lake build Unification.Signalling.TransferConcurrent.

[Lean](../lean/mathlib/Unification/Signalling/TransferConcurrent.lean) verifies the number waiting, the cumulative cost and its monotonicity for a fixed history, the ticket arithmetic and the single-vacancy count. The full network results come from enumeration.

**Thesis.** A common shortage can expose several relationships to change at once. Whether this helps the group depends on the price of trying and the resolution of competing claims. The model assumes delayed contacts become mobile and that protected contacts remain fixed.
