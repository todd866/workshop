# Which phase setting survives when both cost the same?

Give every one of the [32 readers](ECHO_THREEWAY.md) three choices. It can abstain, pay to set sign zero or pay the same amount to set sign one. All 96 designs begin present. Each generation replaces their frequencies in proportion to expected earnings, with no mutation.

At exact alignment the fraction paying converges to **56.16%**. The rest use the same response without paying. Changing just the background route reverses both the surviving setting and the reader's response.

| Background | Surviving paid setting | Response of both surviving types |
|---|---|---|
| Original | One | Reset when X and Z disagree |
| Reverse Z on background encounters only | Zero | Reset when X and Z agree |

The [phase route](ECHO_PHASE_WINDOW.md) is identical in both cases. Its sign, taken alone, does not specify which response pays.

## How a pair resolves competing settings

Choose a random partner. If nobody pays, draw a fair sign. Otherwise choose uniformly among the payers' requests and reverse the chosen setting with probability e between zero and one half. Each payer spends C = 900 million even when its request loses. Use the resulting sign for three uses of the existing response menu. Add the same baseline 3 × 2⁴⁴ to each three-use score to get positive fitness. This uses expected scores. No assumption about which sign wins enters the contest.

The background in the original construction contributes counts [0,0,3,0,6,3,0,0]. Reverse Z there and leave the four parity cells untouched. The result is the original law at the opposite sign with Z reversed everywhere. Swapping the two response entries of readers that monitor Z restores their actions and preserves costs. This pairs all 96 designs across environments. In particular wiring 21 becomes wiring 13. The following calculations use the original background.

## Where the threshold comes from

Write p and q for all sign-one and sign-zero payers respectively. The probabilities of observing sign one are

* abstainer, (1 + (1−2e)(p−q))/2
* sign-one payer, 1−e−(1−2e)q/2
* sign-zero payer, e+(1−2e)p/2.

Let B be the fitness of abstaining reader 9 or 10. Reader 21 gains S = 4,105,624,320 across three uses when the sign changes from zero to one. Its perfect sign-one surplus over B before payment is G = 1,094,831,010.75. Put D = S(1−2e)/2.

By the full menu, every other wiring earns at most B before payment. The sign-zero payer with wiring 21 sees sign one at most half the time and also earns below B. Hence every payer except the sign-one payer with wiring 21 loses to B by at least C. Their shares decay geometrically relative to reader 9. Write P for the exceptional payer's fitness and A for the abstaining version of wiring 21. Subtracting gives

    P − B = G − C − Se − Dq
    P − A = D(1−p) − C.

Thus e* = (G−C)/S = 259774681/5474165760, about 4.7455%. This is the per-contest probability of a reversed setting. A phase offset is a different quantity. The separate-window error at 0.043 half turns gives the same expected payoffs as e = 0.003698 when there are no other errors.

| Setting error | Limiting fraction paying |
|---|---:|
| Zero | 200141/356391 ≈ 56.16% |
| 0.003698 | 55.83% |
| Approaching e* from below | 51.56% |
| Exactly e* | Depends on the initial mixture, at most 51.56% |
| Above e* | Zero |

The discontinuity is a limit over infinitely many generations. Near the threshold the fitness difference against B can be arbitrarily small.

## Why the population converges

Above e* the last payer also loses uniformly to B. Below e*, q decays to zero and P eventually beats B by a fixed margin. All types except the two versions of 21 then vanish relative to the exceptional payer.

At equality, P = B−Dq. Its abundance relative to reader 9 tends to a positive number since the product of the factors 1−Dq/B has summable deficits and all factors are positive. The same holds relative to reader 10. Every other type except abstaining 21 loses uniformly to B by the strict menu gaps.

For e ≤ e* write h for the ratio of abstaining 21 to paying 21 and b for all remaining individuals relative to paying 21. Thus b tends to a finite limit b∞, zero below the threshold. Put r = 1−C/D and y = 1/(1+h+b), the paying 21 share. Since p includes other payers, write p = y(1+u), where u is the ratio of other sign-one payers to paying 21 and tends to zero. From h′ = h A/P we obtain

    h′ = (1−α)h + α[(1+u)/r − 1 − b],     α = h y D r / P.

Here 0 < α < 1 since h y ≤ 1 and all fitnesses exceed S. The bracket tends to L = 1/r−1−b∞ and is bounded, so h stays bounded. If L > 0 the update eventually keeps h above a positive lower bound, making α bounded away from zero. The weighted averages then converge to L. If L ≤ 0, for any positive tolerance the bracket eventually lies below half that tolerance. While h exceeds the tolerance, α is bounded below and h decreases by a fixed amount. Once below it stays below. Hence h tends to max(0,L). The limiting payer share is min(r,1/(1+b∞)). At equality varying the initial ratios to readers 9 and 10 can change this limit.

## Upkeep and scope

At zero error an extra charge below 194,831,010.75 per payment still permits spread when rare among the best single-contact abstainers. Maintaining a majority requires the extra charge to be below 126,406,080, since r exceeds half exactly when the total charge is below S/4. These are score units. They do not determine the physical cost of sensing or forcing a phase.

Run `python3 -B checks/verify_echo_phase_choice.py` from the root and `lake build Unification.Signalling.EchoPhaseChoice` in `lean/mathlib`. Lean checks menu bounds, the background reversal, contest identities, thresholds and a ratio identity. Python enumerates all 96 choices on 231 partner mixtures at each of six errors. The asymptotic argument is on paper. This enlarged game replaces the earlier funding convention. The finite lineage bounds do not automatically transfer.

The [stationary mixture calculation](ECHO_PHASE_BRANCHES.md) allows seven ongoing edits near this threshold.

**Thesis.** The environment can select a setting together with the response that reads it. This construction assumes both settings can already be requested and inherited. The formation of that machinery is a separate question.
