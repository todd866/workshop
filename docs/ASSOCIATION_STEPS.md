# Can a learner build memory one distinction at a time?

A reader already knows how many of four demonstrations gave a positive answer. It can add a binary distinction to its record at each step. The distinction can depend on the entire demonstration pattern, but the reader must preserve the previous record. How should it begin?

**The first bit that gives the best immediate accuracy can block a later improvement.** At a price of 10% of average supply per extra bit, an alternative first bit gives up two correct answers in 64. It permits a useful second bit and then a third. The population can reach perfect performance along that path. A different, cheaper reader can subsequently displace it.

## The task

Use the [affine convention](COURTSHIP_TRANSFER.md) with four informative demonstrations. Their answers form one of sixteen equiprobable four-bit words. Each new question asks for the parity of three of the four answers, with each omitted position equally likely. Given the total count, predicting the parity is equivalent to predicting the omitted answer. There are 64 equally likely decisions. The test position is revealed after encoding.

Each additional bit splits each existing group of words in at most two. In each group, for each possible omission, use the more frequent answer. The number of errors is the sum of the four minority counts. We optimise the decoder separately at each step. The model charges for retained bits, leaving construction, the common count and decoder complexity outside the price.

| Encoding constraint | Count alone | One bit | Two bits | Three bits |
| --- | ---: | ---: | ---: | ---: |
| Best immediate first bit, then refine to perfection | 44 | 52 | 56 | 64 |
| Largest sustainable step price on a nested path | 44 | 50 | 56 | 64 |
| Free redesign at every size | 44 | 52 | 61 | 64 |

All entries are correct decisions out of 64. There are 40 distinct score sequences ending in perfect recovery under the refinement constraint. Every such sequence beginning at 52 after one bit passes through 56. Even if we drop the demand for eventual perfection, refining a 52-score first bit cannot beat 56 at the second step.

## Which changes pay?

Divide a pool of one unit per member in proportion to long-run accuracy, then charge c per added bit as in the [ecological model](ECOLOGICAL_ENTRY.md). For an increase from a to b at population mean score M, the extra return is (b−a)/M − c. Assume positive net receipts. For a strict advantage even at the all-new endpoint, c must be below (b−a)/b.

At c = 0.10, the change from 52 to 56 loses even when rare because 4/52 is below 0.10. Along 44 → 50 → 56 → 64, the three limits are 6/50, 6/56 and 8/64. Each exceeds 0.10. The smallest is 3/28, the best possible limiting price.

To see the upper bound, every record at depth two must contain at most two words if one more bit is to separate them. Two words of the same weight differ in an even number of positions. Each pair therefore contributes an even loss, making the two-bit score even. No integer first score and even second score can make all three strict gains pay at 3/28.

## A rival outside the path

Redesigning the two-bit record can yield 61. Give separate records to all words of weight zero, one, three or four within their count. At weight two, group 1100, 1010 and 1001 together and keep the remaining three words separate. This costs three errors, but one more bit cannot separate the triple. At a perfect resident population the rival saves 0.10 and loses only 3/64 of the gross return. It can invade. Full learning is therefore accessible along one path and vulnerable to a change in representation.

This is an existence and competition result. Nothing here makes selection choose the less accurate first bit in anticipation of future gains. The question for biology is which constraints on how memory changes could protect that path.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/AssociationSteps.lean) checks the baseline, score and price inequalities, the parity arithmetic, the conditional ceiling and the rival comparison. [Python](../checks/verify_association_steps.py) enumerates refinements within each count, retaining one witness for each score sequence. It replays all retained witnesses on the actual omitted-position questions and checks the unconstrained optima separately. From the root with Lean 4.36.0 and Python 3.10+ run

```sh
(cd lean/mathlib && export LEAN_PATH="$PWD" && \
 lean -o Unification/Signalling/CourtshipTransfer.olean Unification/Signalling/CourtshipTransfer.lean && \
 lean Unification/Signalling/AssociationSteps.lean)
python3 -B checks/verify_association_steps.py
```
