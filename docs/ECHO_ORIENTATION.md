# How does a population choose between equivalent routes?

A transfer gives one party a gain and the other a loss. Each prepares for one of the two directions before the transfer. Neither direction has an intrinsic advantage. If both prepare to receive, exactly one prepares correctly. If one prepares to receive and the other to give, they succeed or fail together.

Use the four rounds and full pooling of [shared replenishment](ECHO_POOL.md). Hold the initial preparation fixed across rounds for each individual. Offspring inherit it with a symmetric flip probability u between 0 and 1/2. They inherit their memory table intact. Partners meet at random. Reproduction is proportional to expected terminal balances in an infinite population.

## Who gains from a common convention?

In units of 1/1024 the match writer earns a = 17408 against a match writer and b = 22974 against a miss writer. A miss writer earns c = 17418 against a match writer. Only a pair of miss writers cares about initial routes.

| Survivor's access | Same local route D | Opposite local routes E | Favoured among miss writers |
|---|---:|---:|---|
| Continues with both allocations | 22939 | 2717901/128 | More common route |
| Trade stops and balances freeze | 15253 | 1010427/64 | Rarer route |

With the same local route, a failed first preparation by one partner guarantees a successful one by the other. Continuing trade lets the survivor use the released resources. The comparison changes sign when access ends. Neither route label is privileged.

## How accurately must the route be inherited?

For continuing trade write r for twice the ratio of match to miss writers, z for the share of one route among miss writers, s = 2z−1 and t = 1−s². Put L = D−E. Weighting the two routes by reproductive success and then flipping the inherited route gives

    s' = (1−2u) s (cr+2D)/(cr+2D−Lt).

Equal returns of the two memory tables require (c−a)r = 2(b−D)+Lt. Substitution for a fixed point with s ≠ 0 gives

    u = (c−a)Lt / [2(H+cLt)],    H = 2c(b−D)+2(c−a)D.

This increases strictly with t because the cross product for v > t is 2(c−a)LH(v−t) > 0. Each rate below the endpoint admits two mirror choices of s, including unanimous routes at zero error. They meet at

    u* = 1091455/4016981758 ≈ 0.02717%.

Exact balance s = 0 is always invariant. At the balanced coexistence point the multiplier for a small route imbalance exceeds one below u* and falls below one above it, directly from the update. The match share r/(r+2) rises from 7/9 on the unanimous branch to 227251/229811 at balance. The calculation concerns equilibria with both tables present. It leaves global convergence open.

[Lean](../lean/mathlib/Unification/Signalling/EchoOrientation.lean) enumerates the opposite-route matrix and verifies the algebraic identities and endpoint arithmetic. The sign and fixed-point arguments above use positive denominators. The [exact checker](../checks/verify_echo_orientation.py) independently tests 201 branch points and the closure reversal. With continuing trade, all 28 other table and route combinations earn less than 17408 against either resident table in either orientation.

**Thesis.** A resource exchange can give an arbitrary distinction lasting value. This model supplies the routes, readers and inheritance. It explains a preference among alternatives and leaves the origin of the machinery open.

```sh
python3 -B checks/verify_echo_orientation.py
cd lean/mathlib
lake build Unification.Signalling.EchoOrientation
```
