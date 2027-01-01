# Can a three-way relationship pay for a shared gate?

A reader resets on exactly half the encounters whether anyone pays or not. Every pair of raw movements also has the same distribution in both settings. Yet paying changes **which encounters** receive a reset. That turns a loss into a gain. If the arrangement lasts for three uses, a contributor can recover the fee even against the best unfunded reader.

This is a constructed extension of the [joint passage control](ECHO_COUPLING.md). It keeps the old two-resource scoring law, adds a third movement and changes the gate mechanism. The earlier population-size bounds do not transfer automatically.

## Same pairs, different alignment

Let X and Y be the two resource movements that determine the [conditional saving from resetting](ECHO_TARIFF.md). Z is another binary movement. It can toggle a contact, but has no term in the score. Each column below counts outcomes out of 16, ordered by the value of X + 2Y within each Z slice.

| X | Y | Unfunded Z=0 | Unfunded Z=1 | Funded Z=0 | Funded Z=1 |
|---|---|---:|---:|---:|---:|
| 0 | 0 | 1 | 6 | 0 | 7 |
| 1 | 0 | 0 | 4 | 1 | 3 |
| 0 | 1 | 3 | 1 | 4 | 0 |
| 1 | 1 | 1 | 0 | 0 | 1 |

Summing over any one column variable X, Y or Z erases the difference between laws. Both resource movement rates are 5/16 and Z moves with probability 11/16. This is the [three-observation problem](THREE_OBSERVATIONS.md) with a different joint law.

Each reader chooses a subset of the three contacts. Each movement at a chosen contact toggles a latch initially at zero. Two entries choose copy or reset at latch zero and one. Charge 500 million units per contact per use and another 500 million per use if the entries differ. One unit is 2⁻⁴⁴ of a correct decision. A use consists of the original two decisions with the same chosen table. Each use starts afresh. Since the XY law is fixed, a constant copier has the same baseline score in both settings.

Among all 32 wirings, the best unfunded readers reset on stillness of X alone or Y alone. They gain 947,205,046.25 units per use relative to copying after contact and switching costs, under either law. The best funded wiring resets when X and Z disagree. Its gains before the funding fee are

| Outcome | Unfunded | Funded |
|---|---:|---:|
| Resets out of 16 | 8 | 8 |
| Resets with neither X nor Y moving | 6 | 7 |
| Resets with both X and Y moving | 1 | 0 |
| Net gain per use | −56,392,723.50 | 1,312,148,716.50 |

The reader cannot distinguish funding from X and Z alone. Its action is more useful because its alignment with the unobserved Y changes. Recording the action together with Y would expose the change. The equal-pair statement concerns raw movements.

## What reuse buys

Both participants commit before the encounter. Either payment supplies the funded law for all n uses. Each payer spends 900 million units once. At zero contributor frequency, the best payer's margin against the best abstainer is

    n × 364943670.25 − 900000000.

Three uses yield 194,831,010.75 units of surplus. This requires the funded law to persist across uses without another fee. The two-contact response and payment can enter together. The comparison does not supply an improving path of single edits.

The [checker](../checks/verify_echo_threeway.py) tests all 896 ordered changes on the specified grid. It fixes the two resource rates at 5/16 and allows any Z rate, with identical pair laws before and after funding. The XY counts must be (6+a, 5−a, 5−a, a). In the Z=1 slice, matching XZ and YZ forces the difference to be (t,−t,−t,t). Enumerate both directions and all feasible integer counts. The displayed gain is the largest increase in optimised score. Thus one and two uses cannot fund entry anywhere on this grid against the best abstainer at zero contributor frequency.

## Who pays once the arrangement spreads?

With random matching, a nonpayer encounters the funded law with probability x, the contributor fraction. At three uses the best paying response beats both single-contact rules at every x. All remaining rules except the XZ response lie below those single-contact rules at both endpoints. Against a nonpayer using the XZ response, the contributor advantage is

    3 × 1368541440 × (1−x) − 900000000.

The symmetric equilibrium has x = 278266/356391, about 78.08%. Both roles use the same two-contact response. This is an equilibrium calculation. No finite-population persistence or physical cost of sustaining the three-way law has been established.

[Lean](../lean/mathlib/Unification/Signalling/EchoThreeWay.lean) verifies pair equality, reset counts, the full wiring comparison for the displayed laws and the payment thresholds. Python checks the grid maximum independently.

Run `python3 -B checks/verify_echo_threeway.py` at the root and `lake build Unification.Signalling.EchoThreeWay` in `lean/mathlib`.

The [six-edit model](ECHO_ENTRY.md) tests whether individual changes can assemble the response.

The [phase windows](ECHO_PHASE_WINDOW.md) recover both laws from a prepared oscillator relationship and a fixed background.

**Thesis.** A population can have an incentive to maintain a relationship invisible in every raw pair. Its return depends on the reader, the third resource and how often the arrangement is reused. The construction assumes that funding can change that relationship.
