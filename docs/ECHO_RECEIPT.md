# Which transaction outcome should leave a mark?

Two ways of encoding an exchange can earn exactly the same expected return and require different reserves. In the [out-and-back model](ECHO_RESERVE.md), a limited balance can leave just one profitable code safe to use.

The [stock comparison](TRANSFER_CUE.md) allows the receiver to inspect its remaining balance.

## What the receiver can do

One unit moves in a fair random direction and then returns. Before each transfer the receiver prepares a route. Each miss costs L. The first route is fixed and its success or failure is available immediately. The receiver may spend c to write a mark after either outcome. Until the return, only the mark carries information about that outcome. A written mark survives with probability p, independently of the first direction. An unwritten mark stays blank.

The receiver may change routes or repeat its route for either reading. That gives four writing rules and four reading rules. Any costs of knowing the first action, detecting the outcome and clearing the mark are assumed negligible or included in the write price. The reserve settles after both events with L+1 units of replenishment, as before. The receiver cannot inspect a pending debit as a second memory.

## Two profitable codes

Let a and b indicate writing after a match and a miss. Let o and z indicate changing route after a mark and a blank. Twice the expected saving over repeating the first route is

    L p (a−b)(o−z) − c(a+b).

Changing route saves L after a first match and costs L after a first miss. With c positive, strict savings require Lp > c and exactly one of the following codes.

| Write after | Mark means | Blank means | Minimum starting balance |
|---|---|---|---:|
| Match | Change | Repeat | c−1 |
| Miss | Repeat | Change | L+c−1 |

Both save (Lp−c)/2 per round in expectation before clipping. The balance column assumes positive integer costs, 0 < p < 1 and a requirement to cover every possible outcome of this round. When a match mark vanishes the receiver repeats its first choice and incurs one miss. When a miss mark vanishes it changes route and incurs a second miss. **At balances from c−1 through L+c−2 only the match code can both save on average and guarantee settlement.**

For L = 10, c = 2 and independent survival of 3/4 per delay step, the codes need 1 and 11 reserve units. After five steps each still saves 191/1024 per round. After six each loses 451/4096. When c = 1 the match code can operate even from zero and never overdraw under the assumed replenishment.

## Where the selection disappears

If the mark never decays, the double miss is absent. If a blank can spontaneously become a mark with probability h, the same two policies save (L(p−h)−c)/2. For 0 < h < p < 1 a false mark after a miss can now make the match code miss twice. Its required balance rises to max(c−1,L−1). The advantage depends on the physical asymmetry of the memory channel and the settlement rule. The calculation ranks feasible policies. The [population model](ECHO_INHERITANCE.md) adds mutation and reproduction from settled balances.

The [paid storage model](ECHO_STOCK.md) starts with no site and allows occupancy to steer the return.

**Thesis.** A transaction can leave a usable distinction before a separate signalling system exists. Even when the meanings assigned to two physical states appear interchangeable, the cost of losing one state can favour a particular convention.

[Lean](../lean/mathlib/Unification/Signalling/EchoReceipt.lean) checks route accounting, expected savings algebra, the profitable code classification, the two settlement thresholds, uniqueness in the intermediate range and loss of profitability under further decay. The [checker](../checks/verify_echo_receipt.py) independently enumerates 8,640 code and parameter combinations, tests false marks and checks perfect retention.

```sh
python3 -B checks/verify_echo_receipt.py
cd lean/mathlib
lake build Unification.Signalling.EchoReceipt
```
