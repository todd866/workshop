# Can a receiver learn when to ask for the last bits?

At 125 pulses, a final exchange buys 0.01740 expected correct decisions in the [five-sender example](ECHO_RESIDUAL.md). Using a random observation from the same window to evaluate the exchange estimates only 0.00900. At a price of 0.01 this recommends the opposite action. A fresh observation corrects the bias but can make learning expensive.

## A decision and its audit

Retain the frozen panel, five independent senders, 44 observations each and two equally likely targets. Let P count pulses and C count the retained bits. Before asking, the baseline chooses B at P = 124 and A at P = 125. After asking it chooses A if 2P+C ≥ 252. Write D for the change in the indicator of choosing A. Let S be +1 for target A and −1 for B. The improvement in correctness is DS.

An observation X is +1 for phase A, −1 for B and zero otherwise. Under the [copy channel](ECHO_CONTRAST.md) its conditional mean is 18/125 + (2/25)S. Thus Z = (X−18/125)/(2/25) estimates S. For an independent new observation of the same target, DZ estimates the gain even after conditioning on the entire old history. The weaker requirement is that the conditional mean of Z given target and history still equals S.

If the observation is sampled uniformly from the original window, its conditional mean given the reports is (2P+C)/220 − 1. This quantity already helped determine D. The following gains are conditional on the pulse count.

| P | True gain | Audit by reuse | Audit with fresh draw | Use fresh draw directly instead of asking |
|---:|---:|---:|---:|---:|
| 124 | 0.005809 | 0.005176 | 0.005809 | 0 |
| 125 | 0.017401 | 0.008998 | 0.017401 | 0.017234 |

The last column chooses the more likely target given P and one new report. At 125 this nearly matches the exchange. The costs of a new observation and a query need separate accounting.

## What a known response law buys

Suppose the initial target frequency q = Pr(A) is unknown but stable across independent windows. Keep the baseline actions fixed even when varying q. Let μ_A and μ_B be the expected pulse counts under the two targets. For a particular count p let G_T equal the expectation of 1{P=p}(DS−price) given target T. These four constants can be calculated from the assumed channel and joint source law. For μ_A > μ_B,

    q = (E[P]−μ_B)/(μ_A−μ_B)
    net gain per window = G_B + q(G_A−G_B).

Replacing E[P] with the mean of ordinary windows gives an unbiased estimate of this net gain. No labels or exploratory queries are needed once those constants are supplied. With price 0.01, asking at 124 pays above q = 0.51113. Asking at 125 pays below q = 0.51973. These boundaries compare two fixed actions at each count. They do not reoptimise the baseline as q varies.

## A precision benchmark at equal target frequencies

| P | Fresh audits at that count | Ordinary windows with the known model |
|---:|---:|---:|
| 124 | 1,428,119 | 3,248 |
| 125 | 459,377 | 1,034 |

These are the first sample sizes with standard error smaller than the distance to break-even, calculated as one plus the floor of variance divided by squared margin. They are not confidence guarantees or lower bounds for other estimators. Each audit requires a queried window at the stated count, occurring about 2.56% of the time for each count, plus a fresh observation. The second method uses every window and assumes a much richer model. The same ordinary windows can serve both counts.

## A wrong model can reverse the recommendation

Give two senders one stream and three another independent stream. Every sender still has the same marginal law, so the expected total pulse count is unchanged. At P = 124 the exchange now buys 0.010554 conditional correct decisions, enough to pay 0.01. An estimate based on the independent model and the mean pulse count alone still recommends declining even with unlimited observations. Other features of the count distribution could distinguish these examples.

**Thesis.** A model of the environment can economise on direct feedback, but the model must represent which sources share information. This calculation supplies the response law and the competing actions. It does not explain acquisition of those laws or equate the decision price with heat.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/EchoAudit.lean) verifies the fresh-score, reuse, mixture and pooled-mean algebra. The conditional independence and sampling arguments are on paper. Run `lake build Unification.Signalling.EchoAudit` from `lean/mathlib`.

The [exact calculation](../checks/verify_echo_audit.py) reuses the joint pulse and carry distribution, checks the fresh-score expectation, evaluates reusing a random report, compares the fresh decision and computes both variance benchmarks. Run `python3 -B checks/verify_echo_audit.py` from the repository root.
