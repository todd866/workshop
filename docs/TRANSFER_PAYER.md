# Who would pay to keep a partner?

The reader with a surplus gains personally from keeping its partner when the surplus would otherwise be discarded. At a positive price the choice can depend on how many other readers pay. Two different policies can each be a best response to themselves in one round. The next round can remove that choice.

## The private return

Use the [local surplus model](TRANSFER_BOND.md) in a large population with fresh independent sign changes in each block. One reader can maintain contact by spending one spare half-unit. Only stock above four can be spent. The opportunity price c is measured in whole resource units and may be below 1/2 if spare stock would spoil. Compare the payer's expected intake in the next block with what it would receive from a random unattached partner. A single reader has negligible influence on that pool. No value is assigned to later blocks.

All eight signal paths and nine ordered schedule pairs give just two possibilities for an eligible payer. Five half-units imply the partner got three and will read in the middle. Six imply the partner got two and will read late. Spending leaves the payer early in either case.

Let f be the flip probability, p = 1−2f in [0,1), and e,m,l the early, middle and late shares in the unattached pool. Counting individual receipts with an early reader gives the following gross gains over rematching.

    B5 = f [(3−p)e − 2p l] / 4
    B6 = f [(3+p)e + 2p m] / 4
    B6 − B5 = fp/2

The [released-pool inequalities](TRANSFER_BOND.md) m ≤ 2e and l ≤ e survive any subset of eligible pairs declining contact. Every additional released pair contributes one early and one other reader. Thus e ≥ 1/4 and

    3f²/8 ≤ B5 ≤ B6 ≤ f(3+p)/4 ≤ 3/8.

For c below the lower bound every eligible reader strictly prefers to pay, regardless of what others do. At full opportunity price no eligible reader should pay. The model assumes an outlet for surplus and a right to maintain contact. It derives the incentive under those conditions and leaves the origin of that outlet open.

## Two self-consistent choices at one price

Start with independent uniform schedule draws and f = 1/4. Let q and r be the fractions of five and six earners paying. In units of 1/1152 of all endpoints, the unattached counts are

    early   740 − 92q − 36r
    middle  276 − 92q
    late    136 − 36r.

At c = 25/256, six earners strictly prefer paying for every q,r. Set r = 1 and write N = 1080−184q for the remaining mass in these units. Then

    256 N (B5 − c) = 40 (23q − 11).

If fewer than 11/23 of five earners pay, each prefers to leave. Above that fraction each prefers to stay. At equality they are indifferent. Both endpoint policies are strict one-round equilibria. More generally both are strict for every price between 83/864 and 715/7168. The price in this example was chosen within that interval.

## Does the choice last?

Check the same price and flip rate on all 171 positive initial share triples in twentieths with independent pairing. Both policies are strict equilibria in 39 cases. In the other 132 only the policy where six earners alone pay survives among those two candidates. These counts describe a grid and carry no probability interpretation.

Now let either policy act once from the uniform start. Retained pairs stay together and the remaining readers mix at random. Recompute incentives using that new distribution of pairs in the next earning block.

| First policy | B5 if only six earners now pay | B5 if all eligible now pay |
|---|---:|---:|
| Six only | 0.091854 | 0.093828 |
| Five and six | 0.093536 | 0.096050 |

All four gains fall below the price 0.09765625. Six earners still prefer paying in each comparison. The initial coexistence of two strict choices disappears after one update. This rules out inferring a durable convention from the first comparison alone.

The [repeated comparison](TRANSFER_CONVENTION.md) checks when the incentives survive changes in available partners.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferPayer.lean) checks partner inference, pool inequalities, individual path counts, scaled gain ordering and lower bound, endpoint totals and the exact price comparison. The expected-return interpretation is on paper. The [checker](../checks/verify_transfer_payer.py) independently sums individual receipts for 1,800 exact comparisons, tests the initial-share grid and verifies the first update with fractions. Later printed trajectories use floating point. Run `python3 -B checks/verify_transfer_payer.py` at the root and `lake env lean Unification/Signalling/TransferPayer.lean` in lean/mathlib with imports built.

**Thesis.** A single resource transfer can tell a reader what its partner is likely to do and supply the means to stay together. Whether that choice lasts depends on how it changes the alternatives available to everyone else.
