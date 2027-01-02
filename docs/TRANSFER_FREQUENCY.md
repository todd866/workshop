# Can the order of sharing reverse selection?

Two schedules give identical readings under full sharing and identical incentives to a lone [private reader](TRANSFER_INVASION.md). At 43% reader frequency, one schedule selects against that reader and the other favours it. The difference comes from how several refusals interact.

## The comparison

Redraw groups of 22 independently each generation. Each member has probability p of carrying the same inherited rule, independently of the initial stock assignment. Keep the previous stock prior, price 5000, interim weight 1/45 and global competition with positive fitness affine in pooled score. Pool 62% of returns. Residents always share. A reader seeing six half-units declines the clockwise contact in round four. Both endpoints keep their thirds. Everyone follows the schedule otherwise.

| Contact distances in order | Reader frequency at the tie | Selection at 43% |
|---|---:|---|
| 1, 3, 7, 5, 9 | 47.6022% | Decreases |
| 1, 3, 7, 9, 5 | 38.1678% | Increases |

Below the interior tie the reader declines towards zero. Above it the reader spreads towards fixation. At the tie its frequency is unchanged. The rule refers to a round, so swapping the last two rounds also changes which physical edge is refused. The comparison holds the decision rule fixed.

## Why the frequency effect is linear

Compare placing a reader or a resident at position zero with exactly the same other members. Each potential refusal has a distinct initiating endpoint because all readers use the same direction. All decisions use initial stocks. Other refusals therefore change neither the focal trigger nor the size of the focal transfer.

Write x for an imbalance under full sharing, y for the combined change from others and u for the change from the focal refusal. At each affected position,

    (x+y+u)² − (x+y)² = (x+u)² − x² + 2uy.

The first difference is already in the rare comparison. The remaining term is linear in other refusals. Conditional on the stocks, each other potential initiator carries the rule with probability p. Summing expectations gives the exact score difference

    D(p) = (1−r)(v + p a) + r(g + p b),

where r is the pooled fraction, v is the rare private gain and g the rare group gain **per member**. The two slopes a and b come from the cross terms. For the six-only rule v ≈ 7.77308, g ≈ −5.86427 and a ≈ 3.38725. The schedules above give b ≈ 0.23502 and 0.80628 respectively. Full-sharing averages commute. The changed edges break that symmetry.

The search checks all 60 prefix-optimal orders for each of three rules separately. Each rule gives two pairs of slopes, each realised by 30 orders. Both slopes are positive in every case. With a rule triggered by either extreme, the first schedule selects against it throughout the interior at 62% pooling. The second favours it only above about 95.86%.

Under proportional reproduction the frequency update is p f / (p f + (1−p) h), with f and h the two positive expected fitnesses. The sign of the change is the sign of D in the interior. Since D increases strictly, each nonstationary trajectory moves monotonically away from any interior tie. Its limit must be a fixed point by continuity, leaving only the corresponding endpoint.

## Reproducing the slopes

Standardise stocks by the initial population standard deviation after centring. For a refused edge from j to j+k, subtract the two unnormalised three-round path rows to get a contrast. Its dot product with the standardised stocks moves in opposite directions at the endpoints, divided by 81. Apply the final three-way sum to this change and divide by another three. The cross term in the loss has factors 378/5 at round four and 378 at round five when using these integer rows.

To average two contrasts, weight the matrix of stock products by the indicator that both initiating stocks trigger. Exchangeability leaves five entries. Compute the trigger diagonal A and trigger pair B by sampling two stocks without replacement. With joint trigger probability Q, the remaining entries follow from zero row sums and trace 22Q.

    trigger to other   C = −(A+B)/20
    other diagonal     D = (22Q−2A)/20
    distinct others    E = −(2C+D)/19

[Lean](../lean/mathlib/Unification/Signalling/TransferFrequency.lean) checks the cross term, matrix contraction, pooled linearity, crossing comparison, direction of proportional selection and persistence of a positive gain at higher frequency. [Exact arithmetic](../checks/verify_transfer_frequency.py) evaluates the moments and thresholds. A separate forward calculation enumerates all 21 possible second trigger positions conditional on a focal six in a synthetic group with two sixes and twenty threes. It checks both slopes in both schedules. The expectation and limit arguments are on paper.

    python3 checks/verify_transfer_frequency.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferFrequency

**Thesis.** The order of resource transfers can carry consequences invisible in an intact collective reading. These thresholds compare two fixed rules at a time. Mixed orientations, responsive partners, correlated inheritance and competing alternative cues could change them. The frequencies are model predictions.

The [repertoire comparison](TRANSFER_REPERTOIRE.md) tests all 32 stock trigger sets together.
