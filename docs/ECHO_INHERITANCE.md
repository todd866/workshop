# Can repeated exchange select which outcome leaves a mark?

In a population starting with no marks, single changes to a four-entry table can discover both [profitable conventions](ECHO_RECEIPT.md). The two have equal expected income per exchange. Yet changing how long an account must survive before reproduction reverses their ranking. The reversal depends on the credit rule.

## The account supplies the selection pressure

Each generation starts with empty accounts. In each independent round a unit moves in a fair random direction and returns. A missed route costs 10, an attempted mark costs 1, and each account receives 11 units from an external supply. The mark survives to the return with probability 3/4, then clears. There is no upper storage limit. A negative settled balance closes the account immediately. Only accounts still open after h rounds contribute offspring, in proportion to their final balances.

Each table says whether to write on a match, write on a miss, change route on a blank, and change route on a mark, in that order. Every table follows the same accounting. Each offspring independently flips one uniformly chosen entry with probability μ and otherwise copies the table. We calculate deterministic frequencies in an infinite population, using expected offspring mass. The model assumes inheritance and proportional reproduction. No score for memory or survival is added.

Start at 0000. A change to 0001 has no effect because no mark is ever written. A second change can expose the useful response, giving 1001, the match code. The miss code 0110 is also two flips away. Thus a decoder can spread by mutation before its input occurs.

## Short and long generations

| Rounds | Highest expected final balance | Match share | Miss share |
|---:|---|---:|---:|
| 2 | Miss | <0.01% | 98.13% |
| 4 | Miss | 29.60% | 68.93% |
| 5 | Match | 94.60% | 4.05% |
| 10 | Match | 98.78% | <0.01% |

Shares are after 100 generations at μ = 0.01. The same code has a majority at μ = 0.1 at these four horizons. The table reports finite iterations. No convergence theorem is assumed.

The match code earns 10, 0 or 1 with probabilities 3/8, 1/8 and 1/2. It never fails. The miss code earns 11, 0 or −10 with probabilities 4/8, 3/8 and 1/8. Both average 17/4. Closing a failed account removes its negative balance from the population total. This favours risky returns early. It also removes all its future earning opportunities. At four rounds the miss code earns 69672/4096 versus 17 for the match code. At five it earns 670036/32768 versus 85/4.

With unlimited credit and signed terminal accounting, both expect 17h/4. That control compares balances only, since negative offspring weights would be meaningless. Varying miss costs over 4, 6, 8, 10 and 12 and mark survival over 1/2, 3/4 and 9/10 moves the first strict match advantage between rounds four and six. The checker follows those comparisons through round 32.

The [paired exchange model](ECHO_POOL.md) allows a surviving account to claim its failed partner’s future allocation.

## Why the match code stays ahead in the main example

For the miss code let P(n,b) be expected payout from balance b multiplied by 8ⁿ. A negative branch contributes zero. The recursion adds four copies at b+11, three at b and one at b−10 if affordable. Induction bounds P(n,b)/8ⁿ by b+10+17n/4. After the first round only seven of eight branches remain. Applying the bound to them gives strict defeat by the match code for every horizon at least 20. Exact enumeration checks horizons 5 through 19.

The other fourteen codes earn at most one per live round by the receipt classification. Add ten to each live balance and assign zero to closed accounts. A single loss is at most ten, so closing an account cannot increase this adjusted balance relative to keeping the signed balance plus ten. Expected adjusted balance is at most 10+h, below 17h/4 from four rounds onward.

[Lean](../lean/mathlib/Unification/Signalling/EchoInheritance.lean) checks the miss recursion bounds and four- and five-round comparisons, the adjustment and accumulation inequalities, and the two-mutation identity. The mapping of settlement probabilities to the recursion and expected population argument is on paper. The [checker](../checks/verify_echo_inheritance.py) independently enumerates balances and iterates mutation and selection with integer weights.

**Thesis.** A population can acquire a convention through ordinary changes in what leaves a trace and how that trace is read. The length of time between resource collection and reproduction can change which convention persists. This abstract model has no empirical estimate of the generation length, credit rule or mutation rate.

```sh
python3 -B checks/verify_echo_inheritance.py
cd lean/mathlib
lake build Unification.Signalling.EchoInheritance
```
