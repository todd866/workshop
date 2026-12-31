# How much timing information lets a reader learn two conventions?

Two initially blank oscillators receive the same four kicks. They can retain two arbitrary sign conventions and use them on fresh inputs after the kicks stop. Whether the conventions repay the cost of two sensors depends on what the reader knows about the start of the signal.

## What contact writes

One mode turns a quarter turn per tick and the other turns half a turn. With scalar drive f, update

    (x,y,z) ↦ (f−y, x, f−z).

For known f this map has an inverse. Choose independent signs a and d for the two conventions. A third sign b sets an unused component. One calibration block with offset c is

    c+a+d,  c+b−d,  c−a+d,  c−b−d.

Starting at zero, after n aligned blocks the state is (−2nb, −2na, −4nd), even when c varies between blocks. With the drive off it returns to that state every four ticks. For fresh signs u and v supplied in coded form au and dv, multiply by −y and −z respectively. The products are 2nu and 4nv. Their signs recover both answers after one or more blocks. The signs of the conventions were never built into the receiver.

This is ideal phase memory. The state keeps moving between reads. No damping, drift or saturation is included. The forcing supplies energy. Invertibility given the drive says nothing about the cost of producing the drive or resetting the modes.

## What if the start is uncertain?

Take one calibration block with c = 0. Draw all five signs independently and uniformly, and start at a uniformly random cyclic offset. A timing label can depend only on that offset. Give a comparison reader the entire rotated block, both fresh coded inputs and the label. For each possible observation it takes the more frequent answer to each question. This bounds what a restricted receiver can achieve from the same information.

| Distinct timing labels | Partitions checked | Best mean accuracy | Best surplus before costs |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1/2 | 0 |
| 2 | 7 | 3/4 | 3 |
| 3 | 6 | 7/8 | 4.5 |
| 4 | 1 | 1 | 6 |

The two questions are equally likely. Use the [shared reserve](SHARED_RESERVE.md) price of 2.2 to build and operate each sensor in its first round. As before, a sensor of accuracy q earns 6(q−1/2) above guessing. Charge each sensor separately for its own answer. Assume installing one leaves the other's accuracy unchanged and the timing label is fixed. The table prices optimal decoding with no extra charge for processing.

Three labels necessarily merge two offsets. The resulting best accuracies are either (3/4, 1) or (7/8, 3/4). In either case one sensor earns only 1.5. Together they earn 4.5 against a cost of 4.4. A joint purchase would also require enough initial reserve to prepay both. The earlier one-at-a-time selection rule cannot buy both, even with the full waveform. One shared sensor alone cannot fund the first four-input response under the earlier prices.

Four labels allow the block to be aligned before driving the modes and each sensor earns 3. This recovers the earlier income schedule if calibration fits inside the existing price and takes place before the first paid query. Reusing both sensors on a later task also requires compatible inputs. The model supplies the modes, the form of the signal, a phase reference and a multiplication readout. It derives calibration of existing machinery and leaves the origin of that machinery open.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/ResonantInput.lean) checks inversion, accumulation, free return, decoding, price comparisons conditional on the score bounds and the link to the earlier entry condition. [Python](../checks/verify_resonant_input.py) tests the dynamics and enumerates the 128 cases for each of the 15 phase partitions. The four-label construction and the full-observation bounds refer to the specified family. They are not a universal minimum clock size.

```sh
(cd lean/mathlib && lake build Unification.Signalling.ResonantInput)
python3 -B checks/verify_resonant_input.py
```
