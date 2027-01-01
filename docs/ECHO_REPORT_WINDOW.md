# Can a boundary reuse reports from ordinary exchanges?

One two-exchange encounter per reader per generation suffices in this model. Keep the most recent seven generations of [local reports](ECHO_WITNESS.md). Admit two newcomers if any report appears in that window and six otherwise. The resulting lower bound is 4.414 combined carrier-generations per thousand generations, above the upper bound of 4.288 for every fixed balanced schedule tested.

## What the receiver needs

A payer reports when it writes zero after a blank. Within the four-type game only a combined reader can do so. Each generation supplies one sampled encounter per reader before the admission decision. Each encounter starts afresh with the same distribution as the encounter used to calculate payoffs. Reproductive weights still use expected payoffs. Conditional on current counts and the admission decision, offspring sampling is independent of the particular observations. The earlier expected-payoff model did not itself supply realised records. If individual reproductive success depends on that same realised encounter the argument needs revision.

The boundary starts with empty memory. A report restarts a countdown. A counter from zero to seven suffices. There is no need to identify a lineage or sample it repeatedly in one generation. Gathering reports and maintaining the countdown are assumed.

## Missed and stale evidence

Let D be the combined count and d its expected time average over the first T generations, T ≥ 20,000. Let Fₙ be the same average counting D only when the last n generations were silent. Read missing prehistory as silence. A specified combined reader stays silent with probability p = 27852993781/68719476736 per encounter. A silent population must include silence from this reader whenever one exists. Conversely the chance of any report is at most (1−p)D by a union bound.

Use the [continued population bound](ECHO_RESIDENCE.md) on expected next count, ρD + η, with at most 98 local births, ρ equal to 0.98 times the combined-to-minimum weight ratio and η = 98r/4 for mixing rate r. Conditioning first on the previous silent window and then on the current population gives

    F₁ ≤ p d
    Fₙ₊₁ ≤ p ρ Fₙ + p η.

The initial count is zero and dropping the final nonnegative term when shifting the time sum only enlarges the bound. The η term allows the combination to be newly born during silence. A report can restrict at most n decisions, so the expected fraction restricted is at most n(1−p)d. This charges for closures even after the last carrier disappears.

## Comparing policies

Use the lower potential of the [six-to-two comparison](ECHO_BOUNDARY.md) with weights u,v,w and lower reproductive ratio L. At each restriction, the change in expected next potential is at least AD − B, where

    A = 4w(1−r)L/100
    B = 4(u + 2v − 2 min(0,u−46v)).

The constant B matters even at D = 0. With g equal to the six-arrival lower drift less its endpoint allowance, summation gives

    d ≥ g + A(d−Fₙ) − B n(1−p)d.

| Generations remembered | Lower bound per thousand |
|---:|---:|
| 1 | 2.558 |
| 4 | 4.248 |
| 5 | 4.361 |
| 7 | 4.414 |
| 24 | 4.293 |
| 25 | 4.285 |

Windows from five through 24 beat the fixed upper bound by this test. Seven maximises this lower bound. A weaker bound at longer windows does not establish inferior performance. Before the first combined birth no report can occur, so the first wait is unchanged from six arrivals throughout.

Valuing each carrier-generation at one unit, seven still beats the fixed alternatives if the only charge is 0.0069 units per restrictive decision. That price follows from the upper bound on the fraction restricted. Continuous monitoring costs would have to come from the same surplus.

[Lean](../lean/mathlib/Unification/Signalling/EchoReportWindow.lean) verifies the window logic and the seven-step inequality with conservative rounded coefficients. The [rational checker](../checks/verify_echo_report_window.py) checks those coefficients, the window comparisons and the price. The probabilistic conditioning is given above.

Run `python3 -B checks/verify_echo_report_window.py` at the root and `lake build Unification.Signalling.EchoReportWindow` in `lean/mathlib`.

The [long retention comparison](ECHO_RIGIDITY.md) bounds the loss from keeping a report indefinitely.

The [paired contest](ECHO_PROCEEDS.md) lets the reported encounters also determine reproduction.

**Thesis.** A boundary can use the trace of an earlier transaction to protect an association it cannot reliably detect in the present. The same trace can restrict access after the association has gone.
