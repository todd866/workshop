# Can a silent reader become useful one change at a time?

Start a three-level counter at the bottom. It holds on all sixteen training words and answers every test triple by majority at every level. The population already has the counter hardware. An edit changes either the step for one training word or the answer to one test triple at one level.

At a 2% chance of environmental change per trial, **no sequence of six edits can improve on majority** in the stationary [shared pool](READER_COST.md) with a price of 0.001 per move. A seventh edit can. A process accepting only strict improvements cannot even start.

## How the seventh change matters

1. Change 0001, 0010, 0100 and 0111 to downward steps. The reader stays at the bottom.
2. At the unused top level, answer 001 and 010 with 1. Both changes are silent.
3. Make 0011 an upward step. The reader can now reach the altered answers. In competition with the starting reader it earns more at every population share, after movement costs.

The first six changes are neutral because outward attempts, storage and unused entries cost nothing here. Even a small charge per altered entry makes that path initially costly. The example assumes the ability to retain neutral changes. It gives neither their probability nor a waiting time.

| Environment switch probability | Fewest entries changed to earn more when rare | Neutral then favourable edits on one path to maximum rare return |
| ---: | ---: | ---: |
| 0 | 4 | 5 then 8 |
| 0.02 | 7 | 7 then 9 |
| 0.05 | 13 | 12 then 3 |

The shortest path to any improvement need not be the path to the best reader. At 2%, one successful route first adds six downward steps on odd-parity words and one unused top answer on a split triple. It adds an upward step on 0011, changes the other five split answers at the top, adds another upward step from the same probability class and adds the last two odd-parity downward steps. Each of those nine edits improves return against its immediate predecessor at all mixture proportions. The search tests possible endpoints before checking paths to the maximisers. It supplies the counter architecture, allowed edits and resource model.

[Hayden, Ferrada and Wagner (2011)](https://www.nature.com/articles/nature10083) studied cryptic variation in an RNA enzyme exposed to a new environment. Here a change in the reader itself exposes previously silent differences while the environmental statistics remain fixed. The analogy concerns the accessibility of useful variation. The table describes a synthetic model.

## Verification

[Lean](../lean/mathlib/Unification/CellBio/Origins/ReaderAccess.lean) checks bottom-state silence, the witness rates, two changed outputs, six stationary balance equations and the strict advantage across all mixtures. [Exact Python enumeration](../checks/verify_reader_access.py) checks minimality and the paths. The 7,560 grouped step assignments cover all step tables. One-direction tables eventually occupy a single state, which cannot improve on majority. For each active table, changing output entries has additive effects on accuracy and leaves movement unchanged. Sorting the 24 effects therefore gives the best possible gain at each useful edit count. No reader is given a free change of decoder.

Run from the root with Lean 4.36.0 and Python 3.10+.

```sh
(cd lean/mathlib && export LEAN_PATH="$PWD" && for m in Triple Memory Changing ReaderCost ReaderAccess
do
  f=Unification/CellBio/Origins/$m
  lean -o "$f.olean" "$f.lean" || exit 1
done)
python3 -B checks/verify_reader_access.py
```
