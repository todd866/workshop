# Can a simpler activity pay for the first reader?

Two activities can leave identical reserves and differ in what can evolve next. In this example the difference is whether equipment paid for by the earlier activity can be used again.

## One account

Start with 2.2 units, no installed inputs and a decision table that always stays. Installing an input costs 0.2 once and keeping it costs 2 each round, including the first. Pay both before collecting receipts. A round allows one new input for the earlier activity, a change to one entry of the [response table](READER_ACQUISITION.md) with its necessary inputs, or waiting. A change must return strictly more that round than keeping the old arrangement. Waiting remains possible if funded.

The earlier activity asks for one of two independent fair bits, chosen uniformly. A correct answer pays 12. A blind guess earns 6 on average, which covers unrelated baseline consumption. Knowing either bit raises expected receipts by 3, so each input pays for its own installation and upkeep. The later task pays for responding to an audience as in the [feedback calculation](AUDIENCE_FEEDBACK.md). It has four profitable entries, each earning 4.46075 after the switching charge. We treat the expected surpluses from both tasks as deterministic flows into the same reserve, with one unit of score converted into one unit of supply. Each installed input is charged once per round, however often used.

## Why overlap matters

Any first response needs four inputs. With s of them already paid for, the best first change improves on waiting exactly when

    (4 − s) × 2.2 < 4.46075.

One shared input is insufficient. Two work. The distinction holds for any combined installation and first upkeep price from 4.46075/3 inclusive to 4.46075/2 exclusive. Extra funds alone cannot make a losing change pass this selection test. If the old activity uses different sensors, even a large reserve fails to start this path. The same conclusion need not hold under drift or selection over multiple rounds.

## Earliest funded path with two shared inputs

| Round | Opening reserve | Action | Prepayment | Receipts | Closing reserve |
| ---: | ---: | --- | ---: | ---: | ---: |
| 1 | 2.2 | Install one | 2.2 | 3 | 3 |
| 2 | 3 | Wait | 2 | 3 | 4 |
| 3 | 4 | Wait | 2 | 3 | 5 |
| 4 | 5 | Install second | 4.2 | 6 | 6.8 |
| 5 | 6.8 | Wait | 4 | 6 | 8.8 |
| 6 | 8.8 | Add first response and two missing inputs | 8.4 | 10.46075 | 10.86075 |

Withdraw all earlier receipts after round six. Staying at one response for even one more round leaves 7.3215, below the next prepayment of 8. Adding a second response immediately earns 8.9215, leaving a surplus of 0.9215 per round thereafter while both responses keep paying. All 24 orders of adding the four profitable responses can finish when an improving change is available each round.

An extra round of saving **before** the first response adds 2 to the reserve. Each round of delay **after** withdrawal consumes 3.53925. The timing constraint follows from the ledger. It is not a prediction of how quickly mutations occur.

## Scope and checks

The model assumes a seed reserve, available sensors, common units of supply, free reuse of readings across tasks and an available repertoire of edits. The earlier task continues during entry. A first change may install several inputs at once. The example leaves the production of the sensors and the chemistry of the first trace open.

[Lean](../lean/mathlib/Unification/Signalling/SharedReserve.lean) uses the previous row value to check the overlap comparison, a feasible schedule, the delay bound and continuing renewal. [Python](../checks/verify_shared_reserve.py) derives the earlier receipts, checks all first edits and finds the earliest entry by retaining the largest attainable balance for each installed set at each round. A smaller balance cannot unlock an earlier action. It then enumerates improving paths after withdrawal.

```sh
(cd lean/mathlib && lake build Unification.Signalling.SharedReserve)
python3 -B checks/verify_shared_reserve.py
```
