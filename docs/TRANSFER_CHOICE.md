# Can a timing response pay when only one family uses it?

A single family can gain by changing its timing after a depletion alarm. Its neighbours can gain too. In a narrow cost interval the family improves its own return while falling behind the neighbours it helps.

## Choosing among four responses

Keep the [contact timing model](TRANSFER_RETIMING.md) for two rounds. All families subscribe in advance, buy a backup on alarm, and start at independent uniform slots. One family carries a new response. If offered a chance to move after round one, it can redraw uniformly after an alarm, after silence, after both or after neither. The other families keep their slots. Contacts and probe returns refresh each round. A redraw costs c score units even if it returns to the same slot.

Fix the positions of the other families. With j neighbours, let H(j) be the alarm probability and G(j) the gross gain from listening. Each additional neighbour increases H and decreases G. Consider the current and candidate slots with neighbour counts i and j. Both orientations have equal probability before the alarm. Adding the two expected gains from moving on alarm gives

    H(i)[G(j)−G(i)] + H(j)[G(i)−G(j)]
      = [H(j)−H(i)][G(i)−G(j)].

This is positive whenever counts differ. Average over ordered pairs, dividing the paired expression by two, and multiply by the fraction remaining after subscription. Call the result v. Write p for the alarm probability. With identical loads everywhere v is zero. If all neighbours redraw independently before round two, the current slot loses its predictive value and v is again zero.

| Response | Expected improvement given an opportunity |
|---|---:|
| Stay | 0 |
| Always redraw | −c |
| Redraw after silence | −v−(1−p)c |
| Redraw after alarm | v−pc |

Thus moving on alarm alone is uniquely best if v > pc. Otherwise staying is optimal, allowing ties. The comparison derives the preferred response within this menu. It assumes a working reader and the capacity to remember and change timing.

## Who else benefits?

If the focal family leaves j neighbours, their combined gain before fees is W(j) = j[G(j−1)−G(j)] for positive j and zero otherwise. Joining k neighbours costs them W(k). Average H(j)[W(j)−W(k)] over current and candidate slots, apply the fee factor and divide by the number of residents. Call this per-resident change w. The responsive family gains relative to the average resident precisely when v−pc > w. Any positive probability of offering it the opportunity scales both changes equally.

For 256 slots and a renewal fee of 1/(3n), the exact calculation gives the following rounded values in score units. The baseline is the per-round margin over declining service. The remaining columns condition on the responsive family receiving the opportunity.

| Families | Baseline | v | w | Private cost ceiling | Relative cost ceiling |
|---:|---:|---:|---:|---:|---:|
| 115 | 0.007579 | 0.425047 | 0.003362 | 1.250764 | 1.240870 |
| 116 | −0.003447 | 0.427969 | 0.003353 | 1.256926 | 1.247079 |

At 115 families the existing service pays. A redraw cost of one gives the responsive family a relative advantage. At 1.245 it still gains, but each resident gains more on average. At 116 families even the full per-resident benefit fails to cover two rounds of baseline losses. A lone responsive family cannot justify universal subscription there.

The [inheritance model](TRANSFER_SPREAD.md) follows the response through proportional replacement.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferChoice.lean) checks the paired identity, strict ordering from interference, policy comparison and relative threshold. The averaging and neighbour accounting are on paper. The [exact check](../checks/verify_transfer_choice.py) uses the binomial current load and the joint multinomial loads of two distinct slots, including the chance of redrawing the original slot. It also runs the previous timing checks.

    python3 -B checks/verify_transfer_choice.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferChoice.lean

**Thesis.** A resource trace can favour a response in a single carrier before others use the same rule. The comparison is between expected two-round scores. Inheritance, population replacement and eventual spread remain open.
