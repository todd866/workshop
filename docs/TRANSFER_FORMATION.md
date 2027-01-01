# When will both parties seek contact and keep sharing?

Consider two parties with separate reserves. Each can pay to seek access to a common pool. A relationship that is easy to replace is worth seeking but may be cheap to abandon. The same model gives both limits.

## A shared reserve

Use the independent seasonal claims and random priority of [continuing contact](TRANSFER_CONTACT.md). Each inactive party gets expected private output s and chooses whether to pay k before seeing its claim. If both pay, a link opens next season with probability r. Otherwise they remain separate. Payment is lost even on failure. Once linked, each sees its own claim and chooses whether to offer its reserve. Two offers retain contact with probability h and one with probability v, where 0 ≤ v ≤ h ≤ 1. The discount factor δ lies strictly between zero and one.

Test the policy of always seeking while separate and always offering while linked against a partner following that policy. S is the expected net gain per linked season over private output. T is the largest immediate gain from refusing after seeing a claim. Assume S and T positive.

Linked and inactive values satisfy

    L = s + S + δ[hL + (1−h)I]
    I = s − k + δ[rL + (1−r)I]
    D = L − I = (S+k)/(1−δh+δr).

Seeking buys a chance at the difference D. Offering protects it. The two conditions k ≤ δrD and T ≤ δ(h−v)D give the exact interval

    k(1−δh)/(δS) ≤ r ≤ (h−v)(S+k)/T − (1−δh)/δ.

Intersect this interval with [0,1]. A failed condition gives a profitable one-season deviation at the corresponding decision. When both hold, the discounted bound in TransferContact applies to expected rewards under any unilateral history-dependent deviations. Bounded values make its terminal term vanish.

## What a cost can do

At δ = 0.97, h = 1, v = 0 and r = 0.015, each party has 36 credits and pays 0.23 per offer. S ≈ 0.017455 and T ≈ 0.450903. Margins compare following the policy with declining once and then resuming.

| Search cost | Seeking margin | Worst offering margin |
|---:|---:|---:|
| 0 | +0.00570 | −0.07086 |
| 0.004 | +0.00301 | +0.01624 |
| 0.010 | −0.00103 | +0.14688 |

Costly replacement can sustain offers by making separation worse. Raising k also reduces the value of starting from separation under the policy, since

    [(1−δ)I−s](1−δh+δr) = δrS−k(1−δh).

There is a hard limit. Willingness to seek implies D(1−δh) ≤ S. Consequently if T(1−δh) > δ(h−v)S, even permanent loss of access gives too little incentive, and no mutually acceptable search cost can fix that.

The [single receiver](TRANSFER_GATE.md) can benefit from reading an incidental flow before coordinated search begins.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferFormation.lean) checks the value gap, joint incentive equivalence, ceiling and starting value identity over rationals. The interval rearrangement and infinite-horizon interpretation are on paper. [Exact enumeration](../checks/verify_transfer_formation.py) checks 532 settings including feasible endpoints against 70 supported claims. Run python3 checks/verify_transfer_formation.py and, from lean/mathlib, lake build Unification.Signalling.TransferFormation.

**Thesis.** A prospective transfer can give a receiver a reason to participate before either party has a vocabulary. The model assumes each can already seek and offer. If neither seeks, paying alone buys nothing. This leaves the origin of coordinated participation open. The calculation also leaves open how a receiver distinguishes a contribution from a competing claim.
