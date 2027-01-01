# Can one bit of memory replace a third signal?

For a fixed decision, a sender can report one bit per observation and preserve the exact verdict of a three-symbol stream. It needs one bit of state and the parity of the decision threshold at the start. The receiver counts pulses. This does not preserve the original stream.

## What has to survive?

Use the [shared noise comparison](ECHO_SHARED_NOISE.md) with three members in phase A and two in B. The apparatus samples from this same frozen panel each time. Copying proposes A and B in proportions 0.6 and 0.4. A vote of three distinct members proposes them in proportions 0.7 and 0.3. Actual observations use copying, direct sensing rate 0.1 and survival 0.8.

Subtracting the two candidate scores leaves a positive multiple of the observed frequency of A minus that of B minus 18/125. All three other phases have the same weight. Give A value 2, B value 0 and any other reading value 1. For n reports, choose voting exactly when the sum reaches

    K = floor(143n/125) + 1.

For 220 reports K is 252. Any deterministic memoryless binary encoder must merge two of the three values at a position. Fix the other 219 values to total 251 if the smaller merged value is zero, or 250 if it is one. Those histories produce identical messages but opposite decisions. This argument permits a different encoding at each position and an arbitrary decoder.

## A single carry bit

Start the carry at K modulo 2. Add each value to the carry, emit the integer quotient on division by two and retain the remainder. The emitted quotient and the new carry are each zero or one. Neutral readings alternate their contribution. For every history,

    2 × emitted ones + final carry = initial carry + sum of values.

The receiver chooses voting when the count of ones reaches ceil(K/2). The initial carry makes the shifted threshold even, so the unsent remainder cannot change the verdict. At 220 readings a counter saturating at 126 needs seven bits. Timing, the fixed observation window, the phase classifier and setup are supplied separately.

This is a discrete instance of the accumulated error principle in [first-order sigma-delta conversion](https://cims.nyu.edu/~gunturk/DDGV.pdf#page=6). The relevant feature here is exact preservation of one chosen comparison. A changed threshold of the other parity may need the last carry.

## What does forgetting cost?

A memoryless alternative sends one for A, zero for B and a fair coin for every neutral reading. On the centred scale −1, 0, 1 it is unbiased. Any two decoded values l and h supporting these three conditional means must span [−1,1]. At mean x the conditional variance is (x−l)(h−x), at least 1−x². The fair-coin scheme attains this bound. This is a variance comparison among unbiased per-reading decoders.

For a fixed target equally likely to be A or B, exact integer propagation gives the first observation window reaching 90% average decision accuracy for this decision rule.

| Report | One independent draw per round | Five independent draws per round |
|---|---:|---:|
| Three symbols | 220 rounds | 44 rounds |
| One bit with carry | 220 rounds | 44 rounds |
| One bit with independent neutral coins | 251 rounds | 51 rounds |

The five draws are serialised through one encoder. If five readers repeat a single common draw, counting that draw once gives the first column. The stream identity holds even with dependence. The accuracy numbers assume independent draws across samples and a fixed target. They are not optimal sample bounds over all decision rules. No heat or metabolic saving follows from the message length alone.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoContrast.lean) proves the score subtraction, binary collision, variance identity and bound, carry invariant and exact decision for every finite word and natural threshold. The fixed-window impossibility construction is on paper.

The [check](../checks/verify_echo_contrast.py) exhausts words through length eight and thresholds through one above the attainable sum. It evaluates both observation laws up to 500 draws without Monte Carlo sampling. Run `python3 -B checks/verify_echo_contrast.py` from the repository root and `lake build Unification.Signalling.EchoContrast` from `lean/mathlib`.
