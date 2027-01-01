# Does the fastest supply schedule also keep the most combined readers?

No. Six arrivals per generation minimise the [wait for a first combined birth](ECHO_ARRIVALS.md). Two give the largest time average of the expected number carrying both traits. The second comparison holds for every window starting at generation zero and lasting at least 1,000 generations, within either batch policy and among even batch sizes 2 to 98.

## Keep counting after the first birth

Start with 100 passive copiers. Use the earlier fee, half the rare growth threshold and the same independent offspring sampling. Each generation k places go to incoming single carriers and M = 100−k to local births. The arrivals split evenly between the two traits or all carry the same trait chosen by a fresh fair coin. Continue the [four-type game](ECHO_LINKAGE.md) after assembly.

| Balanced arrivals | Mean wait for first birth | Expected combined carrier-generations per 1,000 generations, averaged over at least 20,000 |
|---:|---:|---:|
| 2 | 11,814–11,896 | 4.129–4.288 |
| 4 | 10,852–10,884 | 2.276–2.321 |
| 6 | 10,671–10,688 | 1.550–1.570 |

Count one carrier present for one generation as one carrier-generation. The totals include repeated assembly and descendants. They do not measure the survival of a particular lineage. In both regimes even the best schedule leaves the combined type rare.

For every even k from 4 to 98 balanced supply beats single-type batches on average over at least 20,000 generations. The bounds overlap at k = 2. The shorter 1,000-generation comparison between batch policies was inconclusive at k = 4.

## A bound that retains the correlation

Let X and Y count carriers of each trait, including those with both. Write S = X+Y, P = XY and D for the count with both. After selection let x,y be the two trait frequencies and d the joint frequency. With split probability r, conditional expectations of next counts satisfy

    E[D′] = M ((1−r)d + rxy)
    E[S′] = M (x+y) + k
    E[P′] = M(M−1)xy + E[D′] + Mk(x+y)/2 + J.

The diagonal term counts a single child carrying both traits. J is k²/4 with balanced arrivals and zero otherwise. We keep E[XY] intact because separate averages can miss the effect of joint arrivals.

Let L be the smallest reproductive weight divided by the largest in the payoff table. Substituting h times each unselected frequency gives lower bounds at h = L and upper bounds at h = 1/L. Put

    a = Mh/100, b = M(M−1)h²/10000, f = ka/2,
    e = (1−r)a, c = Mrh²/10000.

For the lower bound the three nonnegative residuals are the expectations of S′−aS−k, P′−D′−bP−fS−J and D′−eD−cP. For the upper bound their signs reverse. Choose positive weights u,v,w satisfying

    u(1−a) = vf, v(1−b) = wc, w−v−we = 1.

Their weighted sum is E[D + V′ − V] − uk − vJ with V = uS + vP + (w−v)D. Starting at V = 0, summing over T steps gives an upper average of uk + vJ using the upper weights. For the lower weights subtract an upper bound on E[V at T]/T from uk + vJ.

## How large can the endpoint be?

The selected double frequency d is bounded by the double type's weight divided by the minimum weight times D/100. Mixing adds at most r/4 since the product of the two single-type frequencies is at most 1/4. Hence E[D′] ≤ ρ E[D] + Mr/4 after averaging, with ρ equal to M/100 times that weight ratio. All tested schedules have ρ below one. Starting from zero gives E[D] ≤ Mr/(4(1−ρ)) at every fixed time. Together with S ≤ 200 and P ≤ 10000 this bounds the endpoint.

[Lean](../lean/mathlib/Unification/Signalling/EchoResidence.lean) verifies the mixing identity, cancellation and finite summation. The [rational checker](../checks/verify_echo_residence.py) checks the weight conditions, compares the intervals for all schedules and tests the moment formulas by direct enumeration on small examples.

Run `python3 -B checks/verify_echo_residence.py` at the root and `lake build Unification.Signalling.EchoResidence` in `lean/mathlib`.

The [one-bit boundary](ECHO_BOUNDARY.md) lets current presence determine the next batch size.

**Thesis.** A population can supply complementary traits often enough to accelerate discovery while leaving fewer places for their descendants. This effect depends on the fixed number of places and the assumed small reproductive advantage.
