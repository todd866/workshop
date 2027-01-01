# Can one paying reader found a majority?

In the [finite three-use game](ECHO_LINEAGE.md), a single founder has **over 5,000 times the neutral chance** of reaching 55% when later rediscovery is blocked. This is a comparison of bounds. The absolute lower bound from one founder is small.

Start with 40 billion readers and any mix of competitors. Draw offspring independently in proportion to expected earnings. Each offspring attempts one uniformly chosen bit flip with probability 1/100,000. In the control that blocks rediscovery, an edit into type 53 leaves the parent type unchanged. All other edits proceed, including exits from 53. Thus every 53 in this control descends by faithful copies from the initial carriers.

| Initial type 53 count | Chance of reaching 55% within 500 million generations |
|---|---|
| One | Above 1 in 4.1 million |
| 4 million (0.01%) | Above 49.9% |
| 400 million (1%) | Above 99% |

The lower bounds hold **both** with ordinary mutation and with rediscovery blocked. Only the latter attributes success to the starting lineage. For uniform reproduction with rediscovery blocked, the expected next share is at most the current share. Stop at the first 55% crossing or the deadline. From one carrier the crossing probability is at most 1/(0.55 N), or one in 22 billion.

Combined with [first appearance](ECHO_LINEAGE.md), an all-X-reader population (type 9) under ordinary mutation has probability above 0.99 / 4,100,000 of reaching 55% by generation 500,003,000. Condition on the first birth by generation 3,000 and apply the uniform bound to the resulting mixture. The first crossing need not satisfy the 63 separate limits for [long retention](ECHO_SHELTER.md).

## Why track a weighted population?

Some competitors earn nearly as much as the target but lose more through their own descendants. Assign each type a positive weight wᵢ at most one from the [table](../lean/mathlib/Unification/Signalling/EchoEstablishment.lean), divided by 10⁸. These numbers enter only the proof. Parent choice and editing never see them.

Let y be the share of 53, x the share of payers, U the population mean weight, and m mean fitness. Write P for target fitness, H for the largest fitness, q = 0.99999 for faithful copying and A = qP/m. Use the earlier fitness scale multiplied by 16. Below 55% we have

    E[y′] ≥ Ay,       E[U′] ≤ AU − 4/10⁷.

Here and below expectations condition on the current population. The first inequality counts faithful copies. For the second, let Lᵢ be qP wᵢ minus parent fitness times expected offspring weight. In units of 16 million, the checked rows bound Lᵢ below by

* −40 for type 53,
* 341 for every other payer,
* 98 for each nonpayer, evaluating type 21 at x = 0.55.

The rows use H for all incoming edit terms and the larger possible offspring weight for edits into 53. Only the faithful part of type 21 needs correction. If x exceeds 0.55 its extra contribution to the weighted offspring total is bounded by 243(x−0.55), because its frequency is at most 0.45 and the score is affine. The other payers supply an extra 243(x−y), enough to cover this. Thus the average L is at least 98(1−y)−40y ≥ 22. Divide by m ≤ H to obtain the stated margin.

## A changing denominator pays for sampling error

Set c initially to 1/10000 and double it linearly over each block of ten million generations. Thus c′/c ≤ 1+10⁻⁷. Track R = y/(y+cU). Until crossing, its conditional expected next value is at least its current value.

To prove this, let p = E[y′]. If p is zero the claim is immediate. Otherwise single out one offspring. By exchangeability E[R′] equals p times the expected reciprocal of y′+c′U′ conditional on this offspring being 53. The other offspring remain independent. The chosen one adds (1+0.1c′)/N to the denominator. Convexity of the reciprocal gives

    E[R′] ≥ p / (p + c′ E[U′] + (1+0.1c′)/N).

Dividing the last two terms by c gives at most E[U′] + 10⁻⁷ + 10001/N ≤ AU, since U′ ≤ 1. Now use p ≥ Ay.

Stop R on first reaching 55%. Its expectation at the deadline is at least its initial value by finite iteration. On success R is at most one. Otherwise U ≥ 0.1y, so R ≤ 100000/2⁵⁰. For k initial carriers the crossing probability is therefore at least

    k/(k+4,000,000) − 100000/2⁵⁰.

## Verification

Run `python3 -B checks/verify_echo_establishment.py` from the root and `lake build Unification.Signalling.EchoEstablishment` from `lean/mathlib`. Lean checks the 64 row inequalities, margins and block schedule. Python checks both mutation conventions and the three numerical bounds with rational arithmetic. The population averaging, conditional expectation and stopping arguments above remain on paper.

The [return bound](ECHO_RETURN_BAND.md) follows this first crossing through a billion more generations.

**Thesis.** Recovering resources through a shared response can increase the chance that a rare reader becomes common, even when other readers exploit the arrangement. This example assumes an editable reader and a specified link between earnings and reproduction. It does not estimate a natural population size or an origin date.
