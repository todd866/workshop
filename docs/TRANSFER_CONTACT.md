# Can a continuing contact sustain voluntary sharing?

The [one-season game](TRANSFER_CONSENT.md) allows a selective participant to displace a committed partner. Here neither party is bound to offer. A refusal may cost future access to the shared reserve. In a model where either of two supports can preserve that access, making each support more reliable can eventually undermine the incentive to contribute.

## What is at risk?

Use fresh independent claims each season, the same 36 credits per party and the same offer cost c = 0.23. The receiver knows its own claim when choosing. It does not see the partner's claim or priority order. Inactive parties use separate reserves and have probability r of becoming linked next season. For a linked pair, mutual offers retain the link with probability h. A single offer retains it with probability v. Assume h ≥ v. Contact outcomes are independent of claims given the offers. Each party values the next season by a factor δ in [0,1).

Test whether always offering while linked is a best response to a partner doing the same. The test concerns stability. It supplies neither the formation of the link nor convergence from an initially private population.

Let s be private funding probability and S the expected gain from mutual offers after costs. The worst temptation T is the greatest immediate expected gain from refusal given one's own claim. At a claim exactly equal to the private reserve, joining risks displacement by any middle claim of the partner with probability one half. A smaller claim has less exposure. A larger claim cannot be funded alone. The reserve value occurs in this distribution. With m the middle-claim probability this gives

    S = G−c ≈ 0.017455,    T = c+m/2 ≈ 0.450903.

The [checker](../checks/verify_transfer_contact.py) enumerates all 70 supported own claims. Only 36 attains the maximum.

## The continuation test

With mutual offers let L and I denote the expected discounted outputs before learning the next claim, starting linked and inactive respectively. Then

    L = s+S + δ[hL+(1−h)I]
    I = s   + δ[rL+(1−r)I]
    L−I = S / [1−δ(h−r)].

The value sacrificed by refusing is δ(h−v)(L−I). Offering on every supported claim is optimal exactly when

    δ[(h−v)S+(h−r)T] ≥ T.

If the inequality fails, decline on the worst claim once and resume offering. If it holds, averaging the conditional inequalities at each history bounds any deviating policy's expected current output plus discounted continuation by the candidate value. Summing leaves only a bounded terminal value times δ raised to the horizon, which vanishes. The test therefore covers repeated, randomised and history-dependent deviations. It makes no claim of uniqueness.

If mutual offers always preserve the link and a single offer never does, the required discount factor is approximately 0.96273 with no reconnection. With a 2% reconnection chance it rises to 0.98163. At 5%, even arbitrarily patient parties cannot sustain universal offers. If h = v the future provides no incentive at all.

## Two independent supports

Suppose each offering party supplies one support that fails with probability q independently. One surviving support keeps the link active. Now h = 1−q² and v = 1−q. Before discounting the incentive is

    F(q) = (1−r)T + qS − q²(S+T).

Its maximum occurs at q = S/[2(S+T)]. Any displacement from this point loses exactly (S+T) times the squared displacement. At perfect reliability one party can withdraw without changing the link. At zero reliability neither party can preserve it.

At the given prices the most favourable individual reliability is **98.1366%**. With r = 0 even this requires δ ≥ 0.99963946 approximately. At δ = 0.9998 a grid spaced by 0.0001 accepts reliabilities from 96.90% through 99.38%. These are grid endpoints. A reconnection probability at or above S²/[4T(S+T)] ≈ 0.0361% per inactive season rules out universal offers for every δ below one. The narrow window is a consequence of the chosen claim law and cost. It is not an estimate of biological reliability.

The [formation condition](TRANSFER_FORMATION.md) adds voluntary search while the parties are separate.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferContact.lean) checks the worst-claim comparison, value gap, threshold equivalence, quadratic peak and discounted telescoping inequality. Python checks the finite distribution, exact thresholds and 10,001 reliability values. The interpretation of the value equations and infinite-horizon argument are on paper. Run python3 checks/verify_transfer_contact.py and, under lean/mathlib, lake build Unification.Signalling.TransferContact.

**Thesis.** A durable relationship can make a present sacrifice worthwhile. Redundancy may protect the relationship while removing each participant's reason to maintain it. The model assumes offers maintain the contact and excludes private benefits from maintaining a support.
