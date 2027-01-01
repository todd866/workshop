# When does an exchange leave information beyond the balance?

A receiver with 11 units might have gained one from 10 or lost one from 12. A gate that responds to current stock must act the same way in both cases. A mark of the last transfer can earn its upkeep if these histories favour opposite actions.

## Compare three receivers

The first transfer adds or removes one unit with equal probability. The next opportunity has the same sign with probability p after either outcome. Opening earns G on a gain and loses L on a loss, and closing earns zero. Everyone experiences the first transfer. Assume sufficient reserves to take either action, risk-neutral returns and no independent access to the starting balance. A receiver sees either nothing, its current balance, or its current balance and the first sign. Reading the balance is free.

Opening after a gain has expected return a = pG−(1−p)L. After a loss it has return b = (1−p)G−pL. Relative to the best fixed action, the gross value of seeing the sign is

    V = [max(a,0) + max(b,0) − max(a+b,0)] / 2.

V is half the smaller absolute return when the signs strictly differ and zero otherwise. A predictive signal can be worthless if both histories call for the same action. For G = L = 1, V = |p−1/2|. Reversal is as useful as repetition if the reader can adapt its rule.

Suppose starting stock independently takes M equally likely values spaced two units apart. There are two extreme final balances, each revealing the first sign, and M−1 interior balances, each reached equally often from opposite directions. Relative to the best stock rule, a perfect mark earns

    (M−1)V / M.

At p = 0.8 with unit stakes, a mark earns 0, 0.15 and 0.225 extra units for one, two and four starting levels. An upkeep charge of 0.2 per encounter pair pays at four levels and fails at two. At a single starting level, even perfect prediction adds nothing beyond stock. If the starting levels are far enough apart to avoid overlap, the same conclusion holds for arbitrarily many levels.

## General test

Group histories by readable balance. Within each group, sum the probability-weighted net returns from opening separately for the two first signs. Use those totals in the numerator of V without dividing by two again. Sum across groups. This accommodates unequal frequencies and balance-dependent returns. A separate mark pays exactly when the sum exceeds its additional expected cost, assuming the cost leaves both actions feasible. See [settlement constraints](ECHO_RECEIPT.md) for a case where feasibility matters.

[Lean](../lean/mathlib/Unification/Signalling/TransferCue.lean) uses integer totals after clearing a common denominator. The stock and marked theorems bound and attain the respective optima using the payoff pair as a lookup key. Equal pairs can share an action because their optima coincide. The premium, overlap and fair theorems check aggregation, the count of ambiguous bins and the unit-stake identity. The mapping from transfers to bins is given above. The [independent check](../checks/verify_transfer_cue.py) enumerates every action table directly from transfer histories over 704 settings.

Run python3 checks/verify_transfer_cue.py and, in lean/mathlib, lake build Unification.Signalling.TransferCue.

The [two-pool model](TRANSFER_FLOW.md) derives a readable mark from the transfer and mixing of the stock itself.

## Biological interpretation

[Lambert and Kussell (2014)](https://pubmed.ncbi.nlm.nih.gov/25255314/) studied bacterial memory during changes of carbon source. Inherited metabolic proteins can carry history and also help use a resource. The distinction here depends on what the baseline reader can access. A comparison at equal external nutrient concentration alone leaves internal stocks uncontrolled. The study does not establish this transfer model.

**Thesis.** A material exchange could reward a receiver before anyone pays to produce a dedicated message. A loss can inform the receiver even when the other party benefits from concealment. The model assigns the transfer statistics and the ability to retain a sign. An equally predictive cue with the same cost and access earns the same return. This leaves the historical order of communication mechanisms open.
