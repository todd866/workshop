# Can a temporary price difference leave a durable partnership convention?

Yes, under a particular expectation rule. Start the [payer model](TRANSFER_PAYER.md) with independent uniform schedules and flip probability 1/4. Charge 0.09 for keeping a partner in one population and 0.10 in another for the first block only. Then charge both 0.095. Two different distributions persist even though every pair that separates draws new partners from the local pool.

| First price | Who pays thereafter | Pairs kept at equilibrium | Gross intake | Intake after fees |
|---:|---|---:|---:|---:|
| 0.10 | Six earners | 7.05% | 3.62118 | 3.61449 |
| 0.09 | Five and six earners | 21.11% | 3.64056 | 3.62051 |

Intake is per pair out of four units per block. Earnings labels count half-units. Only spare stock can fund contact. Fees measure its opportunity cost. The net difference is about 0.006 units per pair. The larger effect is on who stays together.

## What readers must know

A reader maximises its own next-block intake less the current fee. It forecasts the rematching pool using the current pair distribution and the previous convention. Initially the two prices force different strict replies whatever fractions of eligible readers are expected to pay. After that, each convention is a strict reply to itself along its own trajectory. This gives two self-consistent histories and assumes a way to estimate the pool. A reader learning from its own receipts alone remains an open problem.

Write B for the five earner's gain over rematching before fees. A six earner gains B + 1/16. At a stationary distribution under the narrow policy B lies between 0.092500 and 0.092502. Under the broad policy it lies between 0.096482 and 0.096484. Thus the same ongoing price can support either convention. The [earlier price](TRANSFER_PAYER.md) of 25/256 exceeds both values. There two one-round choices did not ensure lasting coexistence.

## How to check the long run

For each policy, track the six unordered pair frequencies. For an input pair i enumerate all eight signal paths to obtain a vector R_i of retained pairs and a vector L_i of released endpoint mass. Each released pair contributes half to each endpoint. For population X, take the corresponding averages R and L. Put u = sum L and x = L/u. The next distribution is R plus u times the distribution of two independent draws from x, identifying opposite orders.

For two populations with released shares x,y and masses u,v, the difference between the random parts before identifying orders is

    u x⊗x − v y⊗y = (ux−vy)⊗y + x⊗(ux−vy) − (u−v) x⊗y.

The right side is linear in the input difference at fixed x,y. A difference of populations is a mixture of differences of two pure inputs scaled by their total variation distance. Each x,y is itself a convex combination of the six normalised released rows. The expression is affine separately in x and y. It therefore suffices to bound the half sum of absolute output differences for 15 input differences and 36 ordered choices of released rows per policy.

The exact maxima in this bound are 268299/774400 and 4797/12800. Both are below 3/8. Each fixed policy contracts total variation on the closed simplex and hence has a unique attracting distribution. The residual at iterate seven divided by one minus the coefficient bounds the distance to that distribution. The expected net intake error is at most 2.095 times that distance since capture lies in [2,4] and at most one fee is paid.

## Will a reader still choose the policy?

The fixed-policy argument alone cannot establish this. Direct checks cover the first price and the next two decisions. Use each distribution after three updates as a centre. They are more than 0.061 apart in total variation. At either centre one further update moves at most 0.00061. A radius of 1/500 around each centre suffices for all subsequent decisions.

Allow up to h = 1/6000 of total pair mass to switch the hold or release decision each block, among eligible pairs. This moves the retained vector and released vector by at most h each in absolute sum. The identity above bounds the resulting output error by 2h in total variation. Thus the next distance from the centre is at most

    (3/8)(1/500) + 2/6000 + 0.00061 < 1/500.

Released mass is at least 5/8 even under broad retention. B is the mean of scores (5,0,−2)/32 in the released pool. Changing the input by distance d changes this mean by at most (7/20)d. To see this, subtract the old mean from each score before taking the new weighted sum. The three centred scores span 7/32 and bracket zero, so weighting each row by its released fraction cannot enlarge that span. Divide by the new released mass. Changed decisions add at most (7/20)h by the same centring argument.

At the centres B is respectively about 0.092493 and 0.096481. The error bound (7/20)(1/500+1/6000) keeps the two replies strict throughout the common price interval [0.094,0.0955]. Six earners still pay in both. With ongoing disturbances the neighbourhoods persist. After disturbances cease, contraction returns each population to its own limit.

The [receipt estimator](TRANSFER_RECEIPTS.md) tests whether local histories suffice to maintain each convention.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferConvention.lean) checks the rematching identity, coefficient comparisons, perturbation arithmetic, strict margins and induction for invariant neighbourhoods in scaled arithmetic. [Exact Python checks](../checks/verify_transfer_convention.py) provide the finite row comparisons, entry steps and residual enclosures. The convexity, total variation and fixed-point arguments are on paper. Run `python3 -B checks/verify_transfer_convention.py` at the root and `lake env lean Unification/Signalling/TransferConvention.lean` in lean/mathlib with imports built.

**Thesis.** A temporary difference in resource prices can leave a persistent difference in how a population interprets the same receipt. Here the memory resides jointly in the pair distribution and the expectation of continued behaviour. This example leaves the acquisition of that expectation unexplained.
