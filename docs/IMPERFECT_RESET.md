# Can a reader afford to reset imperfectly?

At one timing slip in 22 rounds, [sorting partners by contact](PAID_CONTACT.md) breaks even. A pair that stays together and remembers which port fired can do better. In this example three thermal contacts per round lose resources and four leave a small surplus. The difference comes from how many mistakes the reader carries into the next round.

## A reusable bit

Assume independent slips. An external pilot supplies the true port bit each round. XOR it into a register with residual error probability x. Use that estimate to decode both answers after the slip. XOR the next true port into the register to expose the discrepancy. Keep that pilot available for encoding the next estimate after reset. The probability of a wrong answer is

    y = (1−x)/22 + 21x/22.

Raise the energy of state one by b units of kBT ln 2, with b a nonnegative integer. A fresh thermal bit with the same gap has excitation probability g = 1/(1+2^b). Swap the two bits with probability r independent of their values and of b. Lower the gap again, recovering the work on any remaining excitation. The new residual probability and expected heat transferred to the bath are

    x′ = (1−r)y + rg
    Q = b(y−x′).

The net gap work equals this heat. Charge it once. This task allows errors, unlike the [ideal reset](CONTACT_MEMORY.md). For background on the distinction between reset time, error and energy see [Zhen et al.](https://pubmed.ncbi.nlm.nih.gov/34797137/).

## Why an intermediate gap wins

The update multiplies differences by (1−r)10/11, so every initial mixture approaches the same fixed point. Price one thermal bit at one supply unit. Using the previous receipts, upkeep and packet price, stationary surplus S satisfies

    S = 1−12y−b(y−x)
    2(1+10r)(S+5) = r(120−b)(2^b−1)/(2^b+1).

Increasing the gap suppresses residual errors but makes each removed excitation more expensive. For any fixed r > 0 the unique best integer gap is seven. At that gap a surplus requires r > 1290/1451. With k independent half-swaps at the raised gap, r = 1−2^(−k) and the heats telescope. Three give −0.00810 units per round, four give +0.02627. A charge of 0.007 per contact would erase the four-contact gain.

This is a model of operating costs. It assumes a reader, a second port, fresh thermal bits and external pilot access. It leaves construction, switching, pilot storage and control costs open. The contact count gives no duration in seconds.

[Lean](../lean/mathlib/Unification/Signalling/ImperfectReset.lean) checks the difference and stationary identities, the integer coefficient comparison, the threshold and the two contact inequalities. The [exact transition test](../checks/verify_imperfect_reset.py) enumerates slips, swaps and bath states for 130 gaps and six refresh probabilities. Run from the repository root.

    (cd lean/mathlib && lake build Unification.Signalling.ImperfectReset)
    python3 -B checks/verify_imperfect_reset.py
