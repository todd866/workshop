# Can resource competition change which families spread?

Yes, if families experience different shortages. In a [local contest](LOCAL_CONTEST.md) with four resident families, the first change lets a rare noncontributor spread. The second prevents a rare contributor from spreading. Between the two, either type can invade the other. A common shortage applied equally to everyone leaves the ranking unchanged.

## One resource law

Use the adjusted four-delivery failure law, 25 tethers at 0.0000025 each and the same encounters throughout. Keep the two inherited parental classes, odd and even. Use expected reproductive bids. Each unit of supply s refills toward one at rate 1−s and is consumed at rate kDs, where D is the mean bid on that supply and k ≥ 0 measures demand relative to replenishment. Assume the supply settles before reproduction. Each bid then yields a fraction 1/(1+kD) of its unconstrained output. No patch has an assigned quota.

Let v and u be the total bids of a focal family and a resident family of the same class before exchange. Transfers conserve total bids. For a rare family in a patch, D = (v+4u)/5. In a resident patch D = u. If supply is pooled across all patches of the same class, the rare family has negligible influence and both use D = u. Resident growth is recomputed under each rule.

| Supply shared within | Noncontributor starts invading | Contributor stops invading |
| --- | ---: | ---: |
| Patch | (0.000148, 0.000149) | (0.033560, 0.033561) |
| Parental class | (0.000117, 0.000118) | (0.026448, 0.026449) |

Each open interval brackets one crossing in k. At a crossing the corresponding rare and resident growth rates tie. With one population-wide supply, every entry of both matrices is multiplied by the same positive scalar. Their growth ratio stays fixed. This includes a scalar varying with k.

## Why there are no other crossings

For a positive offspring matrix with rows (a,b) and (c,d), divide its columns by 1+kx and 1+ky for their respective demands x and y. Its growth rate r is the larger root of

    [(1+kx)r−a][(1+ky)r−d] − bc = 0.

For each invasion direction write the rare and resident equations as Ar²+Br+C and Dr²+Er+F. A tie requires

    (AF−CD)² − (AE−BD)(BF−CE) = 0.

In all four comparisons the coefficients of this polynomial in k have signs (+,−,−,−,−) in ascending order. It decreases strictly for k ≥ 0. A zero could involve the smaller root, so the check also certifies opposite orderings of the larger roots at the two given endpoints. These roots vary continuously by the quadratic formula, with strictly positive discriminant because both off-diagonal entries are positive. Hence a tie occurs inside each bracket and there is no other tie in that comparison.

[Lean](../lean/mathlib/Unification/Signalling/ResourceWindow.lean) checks supply balance, the characteristic expansion, elimination of a common root, strict decrease and uniqueness under the coefficient signs. The [exact replay](../checks/verify_resource_window.py) builds the coefficients, checks their signs and certifies the larger-root comparisons with integer arithmetic. The continuity argument and the connection between the two checks are given here on paper.

    (cd lean/mathlib && lake build Unification.Signalling.ResourceWindow)
    python3 -B checks/verify_resource_window.py

## Biological interpretation

Under this model it matters which groups draw on the same resources. Measuring total supply alone would miss the difference between a common slowdown and a change in selection. The thresholds depend on the inherited classes, the chosen repair costs and the steady supply approximation. They concern relative growth from rarity. Both types could decline in absolute numbers. Whether mutual invasion leads to persistent coexistence requires the dynamics of mixed populations.
