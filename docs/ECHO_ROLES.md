# Can the two sides of a signalling relationship specialise?

A partnership can benefit when only one side repairs a misunderstanding. We let both sides choose between the same two behaviours. No side has a prior advantage in repair.

## What makes a first correction worth trying?

Use the [contact model](ECHO_TRANSLATION.md) with reliable common feedback and a fresh fair orientation per partnership. A holder leaves its convention alone. A corrector reverses its own bit after every failure and pays k per attempted reversal, including after a final failure. One correct forecast is worth one unit to each participant.

Let H be mean accuracy when neither changes. Both changing also yields H because the reversals cancel. Let S be accuracy with one corrector, averaged over all trials including the first. Write G = S−H. The earlier gain identity gives the contribution to G from each pairing with accuracies u and v and continuation probability s:

    s (u−v)² / [2(1−s + s(2−u−v))].

The benefit of becoming a corrector therefore depends on whom one meets.

| Partner | Payoff change from switching to correction |
|---|---:|
| Holder | A = G − k(1−S) |
| Corrector | −B = −G − k(1−H) |

If G > 0 and S < 1, the first switch pays exactly when k < G/(1−S). The extra return comes from repairing mismatches. The model gives no bonus for being different.

## A finite population with no assigned roles

Each side contains N agents, with i and j correctors respectively. A uniformly selected agent revises its behaviour using expected payoffs against the opposite population. It chooses correction with probability 1/(1+exp(−βΔ)), where Δ = A−(A+B)j/N for the first side and the analogous expression for the second. Higher β makes choices more sensitive to payoff. The model supplies access to expected payoffs. It does not simulate agents learning those expectations.

This is asynchronous [logit revision in a potential game](https://www.mit.edu/~parrilo/pubs/files/CandoganOzdaglarParrilo-Dynamics%20in%20near-potential%20games.pdf). Define

    Φ(i,j) = A(i+j) − (A+B)ij/N.

A one-agent increment changes Φ by exactly Δ. The stationary weight of a count pair is proportional to

    choose(N,i) choose(N,j) exp(β Φ(i,j)).

Indeed, the ratio for increasing i is (N−i)/(i+1) times exp(βΔ), the ratio of forward and reverse transition probabilities. The same argument applies to j. Every move has positive probability at finite β and there are self-loops. Finite-state convergence follows from irreducibility and aperiodicity. This gives no bound on the time to reach stationarity.

For A,B positive, the two complementary corners uniquely maximise Φ as a pair because

    N [Φ(N,0)−Φ(i,j)] = A(N−i)(N−j) + Bij.

For A negative and B positive, each side prefers holding regardless of the other, and the maximum is all holders. At A = 0 every state with ij = 0 ties. The stationary distribution always treats the two sides symmetrically. A large difference within a draw can coexist with zero mean signed difference.

## An example where repair helps the pair but disappears

We reuse the 132 ordered pair scores per channel, with mean partnership duration ten and N = 32 per side. Every agent faces the same mixture of pair scores, independent of role. The private cost thresholds are 0.14266 for K = 3 and 0.42642 for K = 4. Combined payoff rises by 2G−k(1−S) when a single corrector replaces one of two holders. The joint threshold is twice the private one because both parties benefit, while only one pays.

At k = 0.25 on K = 3, one corrector raises combined payoff by 0.00583 per trial but loses 0.01770 personally. On K = 4 at the same cost the corrector gains 0.02348. Thus a common resource price can discourage repair in one environment and sustain specialisation in the other.

| Channel | β | Mean corrector fraction | Mean absolute difference between sides |
|---|---:|---:|---:|
| Either | 0 | 0.5000 | 0.0993 |
| 3 | 80 | 0.1272 | 0.0886 |
| 3 | 320 | 0.0033 | 0.0062 |
| 4 | 80 | 0.4335 | 0.8647 |
| 4 | 320 | 0.4997 | 0.9995 |

Conditioning on a fixed total of N correctors gives a different comparison. For even N, the weight ratio of (N/2+1,N/2−1) to the equal split is exp(β(A+B)/N)/(1+2/N)². Increasing k increases A+B = (2+k)G even while reducing A. Among fixed totals, sorting becomes more favourable as correction grows more expensive. The total itself can collapse.

**Thesis.** A population may fail to maintain a useful shared convention because the burden of translation falls on its most flexible members. The two populations and the available behaviours were supplied. The designation of which population adapts was left open. The example measures model payoffs, with no metabolic calibration.

[Lean](../lean/mathlib/Unification/Signalling/EchoRoles.lean) links the private invasion balance to the translation identity and checks the potential differences, symmetry and corner comparison. The stationary law and collective comparison are written arguments. The [numerical replay](../checks/verify_echo_roles.py) enumerates 1,089 count states for each of 30 conditions and checks adjacent weight ratios in log space.

    (cd lean/mathlib && lake build Unification.Signalling.EchoRoles)
    python3 -B checks/verify_echo_roles.py
