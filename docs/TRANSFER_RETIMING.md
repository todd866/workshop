# Can a depletion alarm organise contact times?

With 116 families and 256 slots, independent random timing narrowly fails to pay for the [depletion reader](TRANSFER_DEPLETION.md). Keeping a slot and occasionally changing it after an alarm turns the expected margin positive within 64 updates. No family needs to count its neighbours or find an empty slot.

## The rule and the bill

Draw initial slots independently and uniformly. Keep them across rounds. Each round draw fresh contacts and returns as before. All subscribers act on their own alarms. After the round one family chosen uniformly and independently gets an opportunity to change timing. If it heard an alarm it redraws uniformly, possibly returning to its old slot. Otherwise it stays. A redraw unrelated to alarms preserves the initial independent law and its loss.

Keep the standby bill at 1/4 and the loss on fee receipts at 1/4. Each family pays 1/348 per round. The first bill has already been funded. Families evaluate 256 rounds before seeing their slots and use additive expected recruitment. Count each margin in the [same score units](TRANSFER_HUB.md) as the free score 430.08. Additional timing costs below are in those units, separate from the fee. The comparison is with taking the free action every round.

## Why crowding falls

With j rivals in the same slot, let a = 1−0.7ʲ and b = 1−0.8ʲ. The depletion model gives

    alarm probability H(j) = 0.26 + 0.42a + 0.32b,
    gross gain G(j) = 3.9 − 11.952a − 13.452b.

An isolated family hears an alarm with probability 0.26. Any crowded family hears one with probability at least 0.45. Write P for the number of unordered pairs sharing slots. A redraw removes j pairs and creates c = 115/256 pairs in expectation. The expected change given j is therefore (c−j)H(j). For d = 0.45−0.19c,

    (c−j)H(j) ≤ 0.26c − dj,
    G(j) ≥ 3.9 − 6.276j.

The first inequality is exact at zero and one rival. The second follows by bounding each interference probability by the sum over rivals.

Every pair counts twice in the sum of rival counts. Thus mₜ = E[Pₜ]/58 is the expected number of rivals of the selected family. Averaging the inequalities gives

    m₀ = c,
    mₜ₊₁ ≤ mₜ + (0.26c − d mₜ)/58.

No independence between families after the first update is needed. Symmetry gives the same unconditional expected score for each family. The bound mₜ ≤ c−0.00055t holds through t = 64. Its endpoint remains an upper bound thereafter.

## Paying for the adjustment

For mean gross gain g, the expected margin after fees is (347g−430.08)/348. The first 64 margins each exceed −0.16. Each of the next 192 exceeds 0.06. Even these loose bounds leave a positive total with extra timing costs averaging up to 0.005 per family per round. Direct rational iteration gives a stronger lower bound of 0.24698 before timing costs. The independent timing margin is about −0.00345.

This is an expected return under advance commitment. It gives no guarantee that every realised family gains or that a family can profitably start by subscribing for one round. The mechanism assumes shared slot boundaries, memory of a slot, a uniform opportunity to move and an alarm response. It neither assigns positions nor derives the response rule. Contact times can still coincide.

The [rare response comparison](TRANSFER_CHOICE.md) tests all four binary timing rules in one family.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRetiming.lean) checks the alarm identity, interference bounds, local inequalities, iteration from the stated drift, persistence of the bound and payoff arithmetic. The conditional expectation argument is on paper. The [exact check](../checks/verify_transfer_retiming.py) enumerates transitions from 81 small states, checks all 116 rival counts, and iterates the bound for 256 rounds.

    python3 -B checks/verify_transfer_retiming.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferRetiming.lean

**Thesis.** A cue about resource use can also regulate when the next interaction happens. Its mistakes can help organise the population because more false alarms occur where the cue is hardest to interpret.
