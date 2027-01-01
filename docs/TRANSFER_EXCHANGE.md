# Can fewer unpaid bills select a three-way correlation?

Starting with 115 independent repair shocks, a sequence of 113 changes to their joint distribution eliminates shortfalls. Every change lowers both the probability and expected size of the shortfall. Every family and every pair retains the same statistics. The update uses which outcomes can pay the bill. It never scores correlation.

## What can change?

Keep the [mutual repair model](TRANSFER_MUTUAL.md). Let j count cheap bills among n odd families, n ≥ 3. The total signed shock is S = 2j−n. The first count able to pay is b = (n−1)/2 when total mean surplus lies strictly between one and three. For n = 115 this is 57. Conditional on j, choose the cheap families uniformly. This symmetry makes preserving the first two moments of j sufficient to preserve the individual and pair laws.

Consider changes to probabilities of counts, before any shocks are realised. Require the mass, mean and second moment to stay fixed. Three distinct counts or fewer give no freedom because the three moment equations have independent columns. Four distinct counts give one direction up to scale.

## A descent step

Choose any occupied failing count a < b. Take the lowest occupied c with b < c < n. Such a c exists. The identity E[(S+1)(n−S)] = 0 requires a positive term to offset the negative contribution at a. Set d = c+1.

Write V(x,y,z) = (y−x)(z−x)(z−y). Change the four probabilities in proportion to

| Count | Change |
|---|---:|
| a | −V(b,c,d) |
| b | +V(a,c,d) |
| c | −V(a,b,d) |
| d | +V(a,b,c) |

Increase the scale until the first donor is empty. Only a is below the payment threshold. The step strictly reduces shortfalls and keeps all probabilities nonnegative. Its change to the third raw moment of j per unit scale is V(a,b,c)(d−a)(d−b)(d−c) > 0. Because the lower moments stay fixed, the average product over distinct triples rises too.

No failing count is replenished. When c empties, all later interior donors have larger indices. There are at most b failing donors and n−b−1 interior donor indices. The final step exhausts both remaining sides, since the moment identity requires them to coexist. Hence at most n−2 steps suffice from any admissible law. The [previous result](TRANSFER_MUTUAL.md) then forces the final totals and their probabilities.

## What the construction needs

| Initial law at n = 115 | Updates to full coverage |
|---|---:|
| Independent signs, worst deficit first | 113 |
| Independent signs, smallest deficit first | 113 |
| One uniformly chosen sign flipped after coordination | 57 |
| Counts 55 and 69 with probabilities 23/28 and 5/28 | 46 |

The last law has signed totals −5 and 23, mean zero and second moment 115. It cannot make even one change confined to four consecutive counts. Both possible directions require two donors, and no such window contains both occupied counts. Correcting the distribution can require access to distant outcomes.

A second restriction concerns precision. The final all-cheap probability is 1/116. No deterministic mapping of a fixed finite number of independent fair bits can produce that exact probability, since 29 divides 116. Exact rational redistribution is more permissive than a fixed collection of equally weighted histories.

The [ring construction](TRANSFER_REACH.md) generates the final law through neighbour messages and bounds the required reach.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferExchange.lean) checks donor existence for rational empirical laws in signed coordinates, preservation of moments, the drop in failure mass and the increase in the cubic moment. The finite termination count and the symmetry argument are on paper. The [exact check](../checks/verify_transfer_exchange.py) tests both orders for odd populations from 3 to 115, the sparse obstruction and recovery after an error.

    python3 -B checks/verify_transfer_exchange.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferExchange.lean

**Thesis.** The pressure to cover repair can favour a higher-order relationship without rewarding correlation directly. The construction assumes control over outcome frequencies and access to the payment boundary. It does not show how individual cells acquire that control, or prevent a shortfall in an episode already under way.
