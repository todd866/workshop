# Can a rule spread while losing to its own partner?

Yes. A receiver that accepts a tie gives its stricter partner a small advantage in their own pairing. Yet the stricter rule fares poorly when paired with itself. Under uniform partner choice the first rule can therefore do better at every mixed population composition.

## Mixed pairs

Keep the [voluntary exit model](TRANSFER_EXIT.md). W accepts continued sharing if its own expected future use of the full receiver is at least as high as on exit. S requires a strict gain. Each member knows both rules and observes both outcomes. Exit is permanent for this pairing. At renewal the two members have equal balances but can have different continuation values because the rules differ.

For a mixed pair, continue exactly when W’s continuation is at least its private alternative and S’s is strictly greater than its own. Backward induction starts from zero terminal values. With full initial balances and 100 encounters, expected full search authorisations for the focal member are

| Focal rule | Partner W | Partner S |
|---|---:|---:|
| W | 87.67679 | 87.57397 |
| S | 87.58474 | 48.20898 |

S receives 0.01077 more than W in their joint encounter sequence. Against a W partner, however, changing from S to W adds 0.09204. Against S it adds 39.36500.

## Finite population comparison

Each focal member draws one other member uniformly for the whole sequence. This compares expected outcomes without self-matching. It does not require simultaneous disjoint pairs. Write WW, WS, SW and SS for the four entries. Set aside a focal W and a focal S. If the remaining members comprise x of type W and y of type S, the expected W advantage multiplied by N−1 is

    x (WW − SW) + y (WS − SS) + WS − SW.

The least favourable composition puts all N−2 remaining members on the smaller coefficient. This gives an exact test for strict advantage at every mixed composition.

| Encounters per pairing | Smallest population passing the test |
|---|---:|
| 1 | None, equal outcomes |
| 2 | None, S has the advantage at every finite mixed composition |
| 3–7 | 4 |
| 8–100 | 3 |

At 100 encounters and N = 3 the smallest advantage is just 0.04064 authorisations per member. An extra cost of maintaining W could erase it. The cutoffs concern these two rules and this payoff criterion. They do not establish resistance to arbitrary strategies, fixation in finite populations or a result beyond the checked horizons.

The [anonymous comparison](TRANSFER_ANONYMOUS.md) removes knowledge of partner rules.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferMixedConsent.lean) proves the decomposition and the necessary and sufficient test for every composition with integer-scaled payoffs. The [exact checker](../checks/verify_transfer_mixed_consent.py) computes mixed continuation values across 541 balances, checks both same-type results against the exit model and evaluates the population cutoffs using integer arithmetic.

    python3 -B checks/verify_transfer_mixed_consent.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferMixedConsent

**Thesis.** A convention allowing costless help can spread even when its most immediate beneficiary is a participant that declines to reciprocate on ties. The model supplies both conventions and makes them recognisable to partners.
