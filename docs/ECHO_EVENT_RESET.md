# When should a receiver reset its memory?

A receiver can use the arrival of resources to decide **when to forget**. In one stationary exchange, the best one-bit rule keeps the oscillator running until both units end a transfer at a particular site. Then it resets the phase. This rule wins even when every write is free.

## What competes?

Keep the [shared bit model](ECHO_SHARED_BIT.md). Each of two resource positions flips independently with probability q during the gap. During transfer each flips with probability 7/8 per tick for one or two equally likely ticks. A fresh fair direction is observed through a trace reversed at one start position chosen from the initial bit. The bit toggles every tick. The reader sees that final phase Y, the trace and a flag U for end position 00.

After deciding direction, every deterministic binary function of U and Y can write the next initial bit. For each flag value a write either permutes the phase or sends both phases to a single value. Charge p per use of the second kind, even if the value happens to stay unchanged. A mistake costs ten units. Other costs are common. This is a price for operating a reset, with no claim about heat or optimal physical implementation.

## Which rule pays?

For each row, move from left to right as p rises. Adjacent choices tie at each listed threshold. Results group rules related by exchanging the labels of the bit.

| Gap probability | Optimal writes in order | Reset prices at switches |
|---|---|---|
| 3/8 | Copy the flag, then reset on the flag and keep phase otherwise, then use only permutations | 0.05489 and 1.05253 |
| 13/32 | Reset on the flag and keep phase otherwise, then use only permutations | 0.82298 |
| 47/100 | Always reset to a constant, then reset on the flag and invert phase otherwise, then use only permutations | 0.13003 and 0.38628 |
| 1/2 | Always reset to a constant, then use only permutations | 795/4096 |

At 13/32 one winner resets to zero on the flag. It chooses reversing position 11 from zero and 00 from one. Its error is 0.1824283 against 0.1826303 for copying the flag. That small advantage grows with the reset price because the flag occurs only a quarter of the time. A fully reversible boundary write has error 0.2030029. It catches up when p equals 40 times the difference in error, exactly 42601232553/51764341760.

At complete mixing (q = 1/2) all four reset frequencies tie at one price. Selective resetting never wins strictly there. These are four exact slices, with no interpolation assumed.

## How to check

The [exact checker](../checks/verify_echo_event_reset.py) solves the eight-state stationary law of initial bit and previous end position separately for each write. Every transition row has the same positive support, so the recurrent class is unique. It checks the stationary equations, normalisation and uniform positions. For each of 16 writes it evaluates 16 route pairs and 16 follow-or-reverse tables. A constant guess cannot improve on those tables because the direction is fair and independent of the reversal event. Write indices store the output at bit 2U + Y.

For each reset frequency k/4, four times the best loss is 40 times its minimum error plus kp. Intersecting the linear inequalities gives the full nonnegative price range. [Lean](../lean/mathlib/Unification/Signalling/EchoEventReset.lean) verifies the binary write dichotomy, phase composition, price comparisons and the 13/32 threshold given the scaled minima. The stationary calculations are in Python.

Run `python3 -B checks/verify_echo_event_reset.py` from the repository root and `lake build Unification.Signalling.EchoEventReset` from `lean/mathlib`.

The [one-entry invasion test](ECHO_RESET_INVASION.md) starts the variant in the resident state.

**Thesis.** Resource movement can give a particular event value as a timing reference. The comparison assumes access to the flag and the phase. It leaves open how a population acquires the detector, whether the same strategy spreads from rarity and whether a cheaper external clock could replace it.
