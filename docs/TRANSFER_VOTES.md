# Can renewal votes identify a partner’s rule?

A successful vote at indifference identifies a member willing to accept ties. Yet a policy that appears to use that information can behave exactly like a timer.

## What can be learned while a pair survives

Keep the [anonymous game](TRANSFER_ANONYMOUS.md). W accepts zero or positive estimated gain. S accepts only a positive gain. Both use public balances and a common continuation estimate. A veto ends the partnership. For each member, record its signed margins at successful renewals.

A history consisting entirely of positive margins fits either rule. A zero identifies W. No successful history can uniquely identify S. A veto on a tie would reveal S just as the partnership ends. These conclusions assume exact margins and fixed rules.

## Two ways to update

Start at the private benchmark. After a successful vote, switch permanently to the optimistic benchmark once either member has accepted a tie, or wait until both members have done so. Use the new estimate from the next encounter. The first policy extrapolates from incomplete evidence. The second requires evidence for each member separately.

Expected full search authorisations in 100 encounters, starting full. The first letter is the focal member.

| Update | WW | WS | SW | SS |
|---|---:|---:|---:|---:|
| Stay private | 48.45 | 48.21 | 48.27 | 48.21 |
| Wait for both | 75.00 | 48.21 | 48.27 | 48.21 |
| Switch on either | 78.65 | 54.84 | 54.90 | 48.21 |

Waiting for both cannot change a mixed pair. Switching on either gives W a positive expected advantage at every mixed composition for populations of at least three under [uniform partner choice](TRANSFER_MIXED_CONSENT.md). For three members the two margins are 3.29 and 11.84 authorisations. This compares W and S under a shared update convention. It does not compare the evolutionary success of different update conventions.

## The timer control

At every checked state, the private value of the proposed balance is at most the larger private alternative. Thus a successful renewal at that benchmark requires at least one zero margin. A pair reaches its second encounter if and only if its first renewal succeeds, conditional on a horizon of at least two and counting absorbing states as rounds. Every continuing pair has therefore switched under the either-member policy. Automatically switching after round one reproduces its decisions on every surviving path. The improved outcomes alone cannot establish learning.

The [memory comparison](TRANSFER_MEMORY_VALUE.md) holds time and balance fixed.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferVotes.lean) proves the identification criterion and the tie implication given the private-value bound. The [exact checker](../checks/verify_transfer_votes.py) verifies that bound across 541 balances and 100 horizons, checks both roles after one confirmation and computes the payoff comparisons. The timer equivalence follows from the implication and the absorbing exit rule.

    python3 -B checks/verify_transfer_votes.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferVotes

**Thesis.** An apparently informative event can duplicate the information already supplied by continued participation. A stronger test of recognition needs different histories at the same elapsed time and balance.
