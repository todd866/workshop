# Can the channel survive after the code is lost?

A pair can keep meeting reliably while its response rules drift. Even the first change of rule can be misleading. In this example a receiver can change from OR to XOR and keep 99.9978% of the original improvement in choice accuracy. The two rules disagree only when both flags are raised, an event that contributes little to discrimination here.

## Three questions for the same pair

Start closed in the [four-slot pulse model](READER_PULSE.md). Allow 20 revisions with an extra parcel available 5% of the time, then 100 revisions without it. The opening price is 0.01. At each revision choose either role with equal probability and let it redraw its duration and table together, including the option of no change.

The tolerance model samples uniformly among options within ε of that role's best expected payoff. The smooth alternative gives an option with shortfall d weight (ε/(ε+d))². Both apply to expected payoff in parcel units. They describe imperfect decisions even when the alternatives are known.

Each column below gives a probability at the final revision. Contact means that the widths guarantee overlap at every relative phase. Exact code also requires active positive reporting and OR. Useful code requires guaranteed contact and at least 90% of OR's gain over the private reader before charges. Among all 64 pairs of tables, only active positive reporting with OR or XOR qualifies. The gain itself is about 1.56 × 10⁻¹² in correct choice probability.

| Revision law | ε | Contact | Exact code | Useful code |
| --- | ---: | ---: | ---: | ---: |
| Tolerance | 10⁻¹⁶ | >99.99% | 50.00% | >99.99% |
| Smooth | 10⁻¹⁶ | >99.99% | 59.35% | 99.994% |
| Tolerance | 10⁻¹⁰ | >99.99% | 3.125% | 6.25% |
| Smooth | 10⁻¹⁰ | >99.99% | 3.23% | 6.45% |
| Tolerance | 10⁻⁶ | >99.99% | 1.5625% | 3.125% |
| Smooth | 10⁻⁶ | >99.99% | 1.58% | 3.16% |

The no-pulse control starts closed for all 120 revisions. At ε = 10⁻⁶ its probability of guaranteed contact stays below 0.001% under both rules. At ε = 10⁻³ the smooth rule brings it to about 49.2% even without a pulse. Noise itself can open a route. These are endpoint probabilities, not continuous survival or equilibrium estimates.

## When the table is effectively random

At tolerance 10⁻⁶ after the pulse, the replay checks that each role has one eligible width and every one of its tables is eligible against every opposing state. Condition on the schedule of updates. Once both roles have revised, the last draw of each table gives the target pair probability 1/64. The chance a role has never revised in 100 steps is 2⁻⁹⁹ for either omission combined. Thus the exact code with contact has probability at most 1/64 + 2⁻⁹⁹. This argument does not assume independent past states.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/ReaderNoise.lean) checks the rare-input difference, conditional product and exceptional-event bounds, and the missing-mass inequality. The schedule argument is on paper. The [replay](../checks/verify_reader_noise.py) propagates all 1,600 state probabilities without sampling. For a given updating role it combines states with the same opponent before redistributing their mass. It rounds weights down in units of 10⁻²², bounds the normalising sum from above and rounds transitions and transfers down. Each output is a lower bound. At each reported endpoint the total omitted probability is below 10⁻¹², which also bounds the absolute error in any event.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderNoise)
    python3 -B checks/verify_reader_noise.py
