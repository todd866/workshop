# How much can ten readers have in common?

Ten readers can live through the same environmental changes and still benefit from changing their responses one by one. They lose that advantage when too many encounters give them identical evidence.

Take the [group decision model](READER_GROUPS.md) at 100 transfers, switching probability 0.04 and retention 10,130.496. Within each group the entire environmental path is shared. In a fraction c of encounters, members also share the sequence of four-slot observations and memory clears. Otherwise observations and clears are independent given the path. Draw the copying mode independently per group. Groups retain independent histories conditional on the current law when matched. Candidate groups use the original rule.

## What pays for another adopter?

Each member receives one unit for a correct decision. The adopter pays 8 × 10⁻¹² units per encounter. In the second column of results each member also pays 10⁻¹⁰ per raised flag sent at the end, including flags redundant with another member's report. The edit increases the probability of sending by about 0.009697 regardless of copying.

| Adopter | Last profitable copied fraction, no message charge | With message charge |
| ---: | ---: | ---: |
| First | 0.502439 | 0.423609 |
| Second | 0.246237 | 0.198809 |
| Tenth | 0.174832 | 0.123182 |

Each threshold lies strictly between the displayed fraction and the next millionth. All ten thresholds decrease in adoption order. With one fifth of encounters copied, seven changes pay without the charge and only one pays with it. These are marginal incentives at a given composition. They do not establish that the population reaches that composition.

**Fixed prize control.** If the group divides a single unit equally, none of the ten changes pays even with private observations and free messages. The model needs a benefit that each member can use. The charge is in decision units. Converting it to energy requires a physical model of the signal and a value for a correct choice.

## How the calculation works

For each current law track the probability that a specified subset containing original and edited flags in counts a and b are all empty. Initialise every probability to one. In the private-draw case, condition on how many flags survive clearing in each class. The counts are independent binomials with retention probability 1 − 1/L. Average the previous subset probabilities over those counts and the previous law, then multiply by the probability that all current draws miss. The symmetric chain starts at stationarity, so its backward switch probability is 0.04. This preserves correlations from the common path.

In the copied case every original hit is also an edited hit. One edited member suffices to make the group report identical to that member's flag. Later adopters add nothing in these encounters.

Let a,b now denote the original candidate group's contrasts in private and copied encounters. Write d,e for the corresponding increases in the choosing group's contrast from one additional adopter. Its gain before charges is

    G(c) = ((1−c)a + cb) ((1−c)d + ce) / 4.

[Lean](../lean/mathlib/Unification/Signalling/ReaderOverlap.lean) proves strict decrease throughout the interval given a negative derivative at zero and a nonpositive derivative at one, using a polynomial difference identity. The [replay](../checks/verify_reader_overlap.py) checks these signs at every step, brackets the crossings and verifies the fixed prize control. It rounds each subset probability down in units of 10⁻²⁶. Since the update weights sum to at most one, the error is at most 100 units per probability. The singleton rows reproduce the founder calculation.

## Biological comparison

[Ellison and colleagues](https://pubmed.ncbi.nlm.nih.gov/26792522/) observed collective detection of shallow gradients in mammary epithelium. [Mugler and colleagues](https://arxiv.org/abs/1505.04346) analysed how noisy communication limits the useful range of sensing. Here communication is reliable and redundancy arises at the input. Neither study measures the copied fraction or prices in this example.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderOverlap)
    python3 -B checks/verify_reader_overlap.py
