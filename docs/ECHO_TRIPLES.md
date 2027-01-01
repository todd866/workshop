# Can a three-way relationship make hidden repair worth supporting?

For one synthetic channel, independent outcomes need 811 observations. With the same single and pair laws, **15 observations in five known triples suffice**. Pooling those same 15 observations into one total removes the advantage. A reader which keeps one particular yes-or-no distinction retains enough evidence.

This is a best case over specified joint laws. We choose the dependence, retain the grouping and charge nothing for producing or reading it. The result establishes a possibility and its limits. It does not derive the dependence from biological dynamics.

## Hold each pair fixed

Use [voluntary support](ECHO_SUPPORT.md) with continuation 0.9. The probabilities of a successful forecast with repair and without are S = 0.8351067411416554 and H = 0.8115825274744592. Treat these numerical inputs from the earlier model as exact decimals for the comparison. Set G = S−H and D = (1−S)/4−G. The test for some strictly acceptable payment is

    9 Σ max(0, (G−D)Pᵢ − GQᵢ) > D,

where P and Q are the distributions of the recorded outcome with and without repair.

For each condition separately, put f equal to its failure rate and t equal to the probability of three failures. Require every pair of flags to be independent in that condition. Subtracting the triple probability from each two-failure marginal and continuing by subtraction forces this distribution.

| Failures | Probability per particular word | Number of words |
|---:|---:|---:|
| 0 | 1−3f+3f²−t | 1 |
| 1 | f−2f²+t | 3 |
| 2 | f²−t | 3 |
| 3 | t | 1 |

At both rates the allowed interval is 0 ≤ t ≤ f². Independent flags give t = f³. Distinct blocks are independent conditional on the repair choice. The individual rates differ between conditions, just as in the earlier model. Only the three-way term changes relative to that baseline.

## The one-bit record

Choose t = 0 with repair and t = f² without it. Ask whether **any triple has exactly two failures**. Without repair that event is impossible. With repair its probability across five triples is

    1 − (1−3(1−S)²)⁵ ≈ 0.34652.

That alone passes the payment test. Losing a fixed member of each triple leaves ten independent observations, which fail. Even retaining all fifteen and recording only the total number of failures gives zero positive score in the test. The total can still contain information. No total clears this incentive threshold.

## Why fourteen cannot suffice in this class

Allow distinct laws for each block and condition. For any fixed payment fractions the score is affine in each block parameter separately. Its maximum therefore occurs at endpoints. Equivalently, any interior design mixes endpoint experiments and cannot beat their best score. Up to reordering, there are 35 endpoint combinations for four triples. Adding two independent flags covers all fourteen-observation designs with disjoint blocks of size at most three, since independent flags can be grouped into independent triples. The best left side divided by D is about 0.855. With five triples the best ratio is 1.026. Fewer flags cannot do better than fourteen because a reader can ignore additional independent flags.

A 1% mixture of the independent law into each chosen triple, separately in both conditions, defeats even the best reader of those five blocks. The simple one-bit rule succeeds again with six triples at 1% dilution and with ten at 5%. Those are sufficient counts. This comparison keeps the original grouping available.

**Thesis.** A receiver can benefit from preserving which events belong together. [Cayco-Gajic and colleagues](https://arxiv.org/abs/1412.0363) studied stimulus discrimination under matched single and pair statistics. Here the criterion is voluntary exchange with hidden effort. A biological application would need a mechanism that creates condition-dependent triples and a way to price recognition of the groups.

[Lean](../lean/mathlib/Unification/Signalling/EchoTriples.lean) checks pair marginals, algebraic reconstruction, the marker and score linearity. The endpoint reduction is a written argument. The [integer replay](../checks/verify_echo_triples.py) checks the independent boundary, all endpoint combinations at fourteen and fifteen observations, pooling and dilution. The displayed ratios are rounded.

    (cd lean/mathlib && lake build Unification.Signalling.EchoTriples)
    python3 -B checks/verify_echo_triples.py
