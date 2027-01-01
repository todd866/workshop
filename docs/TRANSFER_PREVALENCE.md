# Can a profitable refusal spread until everyone earns less?

Yes in this model. A reader can pay to keep its partner after a profitable encounter. At a fee of 0.0945, paying only after earning six half-units beats paying after five or six at every stationary mixture of the two rules. Yet replacing the broad rule throughout the population costs more than 0.006 whole resource units per pair per block, as the [endpoint comparison](TRANSFER_HORIZON.md) shows.

The economic event does two jobs. Taking five tells the recipient that the other reader got three and will next read in the middle. That information comes with the resource itself. The choice is whether to spend some of the surplus to act on it.

## Who is available for another encounter?

Use the [same paths and recharge rules](TRANSFER_HORIZON.md), fresh independent paths each block, flip probability 1/4 and random matching among released readers. Let q be the narrow fraction among released readers and uₜ the distribution of early, middle and late schedules for released readers of type t. An absent type is evaluated as a rare entrant.

For each ordered pair of types and starting schedules, follow the partnership to release. The no-flip path of probability 27/64 always releases both, so expected duration lies between 1 and 64/27 blocks. With K the nine-state transition matrix restricted to retention, solve (I−K)A = B. The five columns of B give immediate exit probabilities by focal schedule, one block and expected net intake. A gives eventual exit probabilities P, duration D and cumulative net intake R.

Average each row over independent starts with focal law uₜ and partner law (q u₀, (1−q) u₁). Write Φₜ for the averaged exit law. At stationarity Φₜ = uₜ. Use the same averages for Dₜ and Rₜ. The return per block is Rₜ/Dₜ. Counting occupied blocks gives the narrow census share

    x = q D₀ / (q D₀ + (1−q) D₁).

These equations also construct a stationary population. Inject newly formed pairs in the indicated proportions every block and sum surviving cohorts over all ages. Their exits reproduce the inputs. Normalising by total occupancy gives the stated census.

## Why the check covers every mixture

Use maximum total variation over the two schedule laws. On three outcomes total variation equals the largest absolute coordinate difference. Vary the focal draw and then the partner draw. For each draw the change in an expectation is bounded by the range over that draw times its total variation. Adding the two worst row ranges for P gives L below 0.737. Thus Φ has a unique fixed point for each q. It varies continuously with q by uniform contraction. The census formula is continuous and reaches both endpoints, so it covers every census share even without assuming uniqueness of q given x.

For a proposed pair of laws at the centre of an interval of radius r, bound the residual in each exit coordinate by its absolute centre residual plus r times its absolute slope in q. Divide the maximum by 1−L to bound the distance δ to any corresponding fixed point. Choose c halfway between the two trial rates. Apply the same slope bound to R−cD, adding δ times the sum of the two row ranges, bounded using R−2D and |2−c|D. The [exact checker](../checks/verify_transfer_prevalence.py) bisects until the narrow surplus and broad deficit each exceed 0.00001 per association. All 512 intervals pass. Floating point only proposes trial laws.

Under proportional reproduction after equilibration, narrow odds multiply by the ratio of the two rates. The rate gap exceeds 2 × 0.00001 × 27/64 and both rates are positive and at most three. Hence the multiplier is uniformly above one and narrow frequency tends to one from every interior mixture without mutation. Contraction here concerns the equation for released schedules. Convergence of the actual block dynamics before reproduction remains open.

The [passive contact model](TRANSFER_OVERFLOW.md) replaces the specified payment decision with independent trials on surplus.

## Verification and scope

Run `python3 -B checks/verify_transfer_prevalence.py` from the root. In lean/mathlib with imports built run `lake env lean Unification/Signalling/TransferPrevalence.lean`. [Lean](../lean/mathlib/Unification/Signalling/TransferPrevalence.lean) checks the duration and residual inequalities, rate ordering and proportional share increase after clearing denominators. Python checks the rational bounds. The stationary construction and limiting argument are on paper.

**Thesis.** Resource allocation can supply a cue before a separate signalling apparatus exists. The receiver and its two candidate responses are specified here. Their origin and any claim of historical necessity remain open.
