# Can a group afford a rule that one member cannot?

Ten readers can each gain enough from a shared decision to pay for a change that a lone reader would reject. With 100 readers, the same decision is most accurate when only three change. The group reports a hit if anyone sees one. Too many sensitive readers make a hit commonplace in both environments.

## What each member gains

Use the [fresh encounter](READER_FOUNDER.md) with switching probability 0.04 and mean retention 10,130.496. Each reader starts empty and receives 100 transfers. The original rule detects 1111. The edit also detects 0011. The two environments differ only in the joint law of all four slots. Members have independent histories conditional on the current environment. Each candidate group has the same size as the choosing group.

Each member benefits equally from the group's correct partner choice. Hold both candidate groups at the original rule. Charge the member changing its rule the full price in expected correct decisions per encounter. The [integer replay](../checks/verify_reader_groups.py) bounds the gain before this charge.

| Readers | Change | Gain in units of 10⁻¹² |
| ---: | --- | ---: |
| 1 | Only member | Below 2 |
| 10 | Every successive adopter | Above 10 |
| 50 | Last adopter | Below 8 |

At a price of 8 × 10⁻¹² all ten steps pay, even though the lone reader loses. The last step in a group of fifty also loses. These are tiny effects. They establish a price interval in a model with a shared benefit. Splitting one fixed prize ten ways would divide the gain per member by ten. The cost of communication, the origin of pooling and the chance of establishment remain open.

## Where sensitivity stops helping

Let x,y be the empty probabilities of an original reader under the two laws and u,v those of an edited reader. With j adopters among g members the difference in empty probabilities is

    D(j) = x^(g-j) u^j − y^(g-j) v^j.

Against candidates with contrast D(0), the [partner score](READER_PATHS.md) is 1/2 + D(0) D(j)/4. All contrasts checked here are positive. The table gives the unique best composition before costs.

| Transfers | Group size | Adopters |
| ---: | ---: | ---: |
| 100 | 10 | 10 |
| 100 | 50 | 50 |
| 100 | 100 | 3 |
| 100 | 200 | 0 |
| 10,000 | 1 | 1 |
| 10,000 | 2 | 0 |

For the other members' empty probabilities A,B, the next change adds (y−v)B − (x−u)A to the contrast. When x > u, v x < u y and all probabilities are positive, replacing another original member reduces the positive term by a larger fraction than the negative term. Once the gain is nonpositive every subsequent gain is strictly negative.

Choose one member uniformly to speak instead and the contrast changes by ((u−v)−(x−y))/g at every step. This stays positive in both encounters. The mixed optimum depends on how reports are combined.

[Lean](../lean/mathlib/Unification/Signalling/ReaderGroups.lean) verifies the replacement and score identities, the sign implication for adjacent changes and the spokesperson identity. The probability model uses conditional independence. The replay carries the founder rounding bounds through outward-rounded powers and checks every composition at each listed size.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderGroups)
    python3 -B checks/verify_reader_groups.py
