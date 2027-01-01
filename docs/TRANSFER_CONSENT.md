# Can voluntary sharing undermine a profitable pool?

In a two-group model, offering to share only after seeing one's own claim can displace advance commitment. Once advance commitment disappears, the remaining requests may be too costly to support each other. The population can then return to private reserves even though universal advance sharing still pays more.

## What each party knows

Use the [finite settlement rule](TRANSFER_RATION.md) with independent claims and equal private reserves b. Both parties must offer to pool. Otherwise both keep their own reserves. In a pool, serve the two requests in fair random order, skipping any unaffordable request. Funding one claim gives one unit of reproductive output. Making an offer costs c units of expected output, even if declined. This is a cost of maintaining access to exchange, separate from the reserve itself. Assume positive expected outputs for the population calculation.

Compare three inherited rules.

* **Private** never offers.
* **Early** offers before the claim is known, with commitment binding if accepted.
* **Selective** sees its own claim and offers precisely when the claim exceeds b but fits 2b.

Without an offer cost, the selective action weakly maximises the focal party's funding chance for every pair of claims and every partner decision. A small claim can already be funded privately. An oversized claim cannot be funded either way. Only a middle claim can gain. This pointwise comparison does not imply selective behaviour is always profitable after paying c.

## Exact payoffs

Let s and m be the probabilities of small and middle claims. Let R be the probability that the focal claim is small, the partner's is middle and they fit together. Define

    H = m²/2
    L = (sm−R)/2
    G = H + m(1−s−m) + R.

H counts the expected gain when both claims are middle and only one can be paid. L counts the chance of displacing a small claim by giving the middle claim priority. G is the per-party gross gain from universal advance sharing. The following entries give additions to s before offer costs.

| Focal rule | Private partner | Early partner | Selective partner | Expected cost |
|---|---:|---:|---:|---:|
| Private | 0 | 0 | 0 | 0 |
| Early | 0 | G | H−L | c |
| Selective | 0 | G+L | H | cm |

In random matching let t and f be the frequencies of early and selective rules. Against private holders alone each sharing rule needs a foothold. In the private–early contest early gains when tG > c. In the private–selective contest selective gains when fm/2 > c, for m positive. At zero cost even a small positive frequency can grow when the relevant gain is positive.

## A transient majority

Use the twelve-round season with one attempt per event and 36 credits per party. The exact claim distribution gives s ≈ 0.362459, m ≈ 0.441807, G ≈ 0.247455 and L ≈ 0.048378. This creates an open interval m/2 < c < G. Choose c = 0.23 inside it. These are model units. The price is chosen to illustrate the interval.

Universal early sharing gives expected output 0.379914 per party, private reserves give 0.362459 and universal selective sharing gives 0.358440. In a deterministic population multiply each rule's frequency by its expected output and renormalise each generation. No mutations or changes in price occur. The following percentages are rounded.

| Generation | Private | Early | Selective |
|---:|---:|---:|---:|
| 0 | 1.00 | 98.00 | 1.00 |
| 10 | 0.69 | 64.08 | 35.22 |
| 30 | 0.79 | <0.01 | 99.21 |
| 100 | 2.19 | <0.01 | 97.81 |
| 200 | 59.96 | <0.01 | 40.04 |
| 400 | >99.99 | <0.01 | <0.01 |

With only early and private rules, 98% early lies above the 92.95% threshold and grows. With both selective and private rules present, private eventually takes over from any mixture at this price. The selective output exceeds early by (t+f)L+c(1−m), greater than 0.128. Outputs are positive and at most one, so the early-to-selective ratio contracts by a factor at most 0.872 each generation. Hence t eventually stays below 0.01. Selective output minus private output is at most H−cm+t(G+L−H), then below −0.002. The selective-to-private ratio now contracts as well.

The mechanism depends on the cost of an unreciprocated offer. If offers are free and only selective and private rules remain, the advantage of selective sharing is fH. The displacement of early sharing alone does not force a return to private reserves.

The [continuing contact](TRANSFER_CONTACT.md) gives a condition for repeated voluntary offers to resist withdrawal.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/TransferConsent.lean) proves the individual funding comparison, middle-claim tie, payoff difference, selective onset, payoff bound and ratio contraction step. The [checker](../checks/verify_transfer_consent.py) enumerates ordered claim pairs, checks the full payoff matrix at eight reserves and encloses 400 population updates with outward rounding. The limiting argument is on paper. Run python3 checks/verify_transfer_consent.py and, under lean/mathlib, lake build Unification.Signalling.TransferConsent.

**Thesis.** Knowing when to request a resource can benefit an individual while changing which partners remain available. A commitment that survives new information may sustain a pool. The model assumes that commitment is available and leaves its formation open.
