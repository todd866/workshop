# Can selection build a reader one change at a time?

A rule worth keeping can be too expensive to acquire. Whether this happens depends on when the reader pays for its inputs.

Use the [two-encounter task](AUDIENCE_FEEDBACK.md) with a persistent audience and a switching price of 149. Start with a chooser that never switches. A mutation changes the action on one of sixteen possible raw observations. Keep only strictly profitable changes. This supplies the space of possible responses and a mutation rule. The search scores every response table without naming a preferred one.

Charge a per input on which the table depends and b per input actually read, per encounter pair. For the second charge allow the reader to stop as soon as its answer is determined. The decision tree is optimised anew after each edit. We omit the cost of constructing that tree.

| Installed price | Read price | Best policy | From never switching |
| ---: | ---: | --- | --- |
| 2 | 0 | Four-row rule | Stuck |
| 0 | 2 | Four-row rule | All 24 improving paths reach it |
| 0 | 3 | Four-row rule | Stuck |
| 0 | 6 | Never switch | Stuck even if starting at the four-row rule |

At the last price the full rule resists every one-row change despite losing to the original policy. This is a local trap under the stated edits. Larger changes, drift or a different representation could remove it.

## What produces the gap?

Four individual rows each gain 4.46075 before reader costs. All other rows lose. Any policy with positive gross gain needs all four inputs. Each useful first row costs 1.875 reads on average since many observations can be ruled out early. The full policy uses three reads on average. Thus

* Entry requires 4a + 1.875b < 4.46075.
* The full rule beats never switching when 4a + 3b < 17.843.

Every subsequent addition of a useful row costs at most 0.875 additional expected reads. If entry pays, each such addition pays. At equality selection with strict improvement cannot take the tied step.

To bound all rival tables, scale gains and expected reads by 40,000. For each positive gross gain g and read count r, enumeration gives g ≤ 713720 and 120000g ≤ 713720r. The latter says that no rival earns more per read. Combined with the common installed cost, these bounds put every policy below or level with the better of the full rule and never switching.

## Checks

[Python](../checks/verify_reader_acquisition.py) computes minimum expected reads by trying every possible next input on each unresolved branch. It checks all 65,536 policies and all improving paths from the initial policy at the tabulated prices. [Lean](../lean/mathlib/Unification/Signalling/ReaderAcquisition.lean) checks the price comparisons and the implication of the enumerated bounds, importing the earlier payoff. Neither calculation models the physical production of a sensor.

```sh
(cd lean/mathlib && lake build Unification.Signalling.ReaderAcquisition)
python3 -B checks/verify_reader_acquisition.py
```
