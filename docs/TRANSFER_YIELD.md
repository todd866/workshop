# When does timing diversity improve collective capture?

Keep the [reserve model](TRANSFER_PRECHARGE.md). Each pair sees one trajectory and can collect one unit per tick for four ticks. Both read immediately, then each reads once more, early (E), middle (M) or late (L). Every reader has two reads. In the example with independent components flipping at 5% per tick, the stationary mixture produced by local intake loses to uniform middle timing at orders one through three and wins at every integer order from four onwards.

## Four comparisons

Expected units per pair out of four, rounded. The reserve column uses independent random pairing at the attracting distribution. The other columns are timing benchmarks. They assume the indicated schedules can be provided and exclude their implementation costs.

| Order | All middle | Reserve | Best random mix | Best pair |
|---:|---:|---:|---:|---:|
| 1 | 3.9000 | 3.8723 | 3.9266 | 3.9525 |
| 3 | 3.7290 | 3.7287 | 3.8091 | 3.8829 |
| 4 | 3.6561 | 3.6854 | 3.7623 | 3.8576 |
| 7 | 3.4783 | 3.6033 | 3.6574 | 3.8072 |
| 13 | 3.2542 | 3.5209 | 3.5456 | 3.7662 |
| 64 | 3.0012 | 3.4366 | 3.4504 | 3.7500 |

## What is missed?

Let f be the independent probability of a sign flip per tick and p = 1−2f, between zero and one. Enumerating the three transitions gives expected missed units per pair.

| Pair | EE or LL | MM | EM or EL | ML |
|---|---:|---:|---:|---:|
| Missed | f(2+p) | 2f | f(1−f) | f |

The early and late pair covers ticks one, two and four with fresh reads. Both miss tick three exactly when the first transition preserves the sign and the second flips it. The early and middle pair has the same loss on tick four.

For independent draws from shares e,m,l the gain over all middle is

    G = f [3em + (3+p)el + (2+p)ml − p(e+l)].

The first three terms value different mistakes. The final term charges for using the less accurate readers. With Z = 10+6p the optimum has shares

    (4+p−p², (1+p)(3+p), 3+p) / Z.

Moving away by (u,v,w) of sum zero loses exactly f [2u² + v² + (1+p)w²]. The maximum is unique for f > 0. At zero all schedules tie.

## Can the same readers do better immediately?

Hold the current reserves and schedules fixed. Write y for the three shares and a = (2,1,1+p). Compared with independent draws, the best matching gains

    f Σ a_i min(y_i,1−y_i)².

To see this, let C_i be the probability that both partners have schedule i. The missed-unit table gives capture as the mean individual hit count plus f Σ a_i (y_i−C_i). Each differing pair contributes the weights of both schedules to disagreement. The factor one half converting disagreement into extra coverage cancels the two possible orders of the partners.

Independent draws give C_i = y_i². Any pairing has C_i ≥ max(0,2y_i−1). Arrange the schedules in contiguous arcs of a circle and match opposite points. Each arc then attains its minimum overlap simultaneously. The gain is strictly positive for every mixed population with f > 0. This compares against independent draws in the large-population model. The matching changes future earnings, so the calculation applies to one block. Finding partners may also cost resources.

## How the order threshold was checked

For order n in the example, p = 0.9ⁿ. The source enters the calculation only through f. A single sign with the same transition law would give identical results. The order threshold depends on the chosen component rate and the recharge rule.

The [previous contraction](TRANSFER_PRECHARGE.md) is at most 5/8 in total variation. For a rational trial mixture at the centre of a flip-rate interval of radius r, compute its exact one-step residual R. Couple each transition by a common uniform draw. Changing f by at most r changes the three-transition path with probability at most 3r. The distance d to any stationary mixture within the interval satisfies d ≤ 5d/8 + R + 3r.

Two independent readers differ under this coupling with probability at most 2d for the pair. Capture lies in [2,4]. The change in the gain is therefore at most 4d + 12r, allowing 6r for each of the two schedules being compared. This gives the error bound (32R+132r)/3. Floating point only proposes trial shares. Rational arithmetic checks the bound. The first three orders have negative upper bounds. The 75 subintervals covering [(1−0.9⁴)/2,1/2] all have positive lower bounds. No assertion of a unique continuous crossover is needed.

The [local surplus model](TRANSFER_BOND.md) bounds what readers can gain by keeping a partner on the strength of their own earnings.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferYield.lean) checks the missed counts from the previous income function, scaled accounting and optimum identities, matching arithmetic and error-bound arithmetic. The probability and coupling arguments are on paper. The [exact checker](../checks/verify_transfer_yield.py) covers 3,366 share and rate combinations including opposite-point matches, then verifies the stationary comparison. Run `python3 -B checks/verify_transfer_yield.py` at the root and `lake env lean Unification/Signalling/TransferYield.lean` in lean/mathlib with imports built.

**Thesis.** Local resource histories can produce useful variation without selecting the best collective use of it. The remaining question is whether partners can achieve some of the gain using only their own encounter histories.
