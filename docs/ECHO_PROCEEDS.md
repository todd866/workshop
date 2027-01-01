# Can one exchange both inform a boundary and divide resources?

Yes in this finite game. Each pair splits a fixed reproductive budget using the very encounter that can trigger a restriction. Ten generations of reports beat every fixed balanced admission size tested, even with arbitrary pairing before each round. The margin is small. At a maximum split of 65–35 the lower and upper guarantees differ by about 0.014 combined carrier-generations per thousand generations.

| Maximum split | Ten-generation policy, lower bound | Best fixed policy, upper bound |
|---|---:|---:|
| 50–50 | 4.434 | 4.236 |
| 65–35 | 4.260 | 4.248 |
| 70–30 | 4.152 | 4.251 |

Bounds are rounded outwards per thousand generations for horizons of at least 20,000 from the passive start. The last row is inconclusive. Equal division still permits an advantage. The calculation concerns how often the combined reader occurs. It assigns no fitness value to that statistic.

## One resource budget

Pair the 100 readers before drawing fresh encounters, allowing the matching to depend on the past and current types. Each pair plays the [two-exchange game](ECHO_SPONSOR.md). Draw independently across pairs. Within a pair any shared noise preserving each reader's prescribed encounter law is allowed. Score each reader by the fraction of correct decisions less the fee c = 900000000 / 2⁴⁴ if paying. Either payment funds the wider gate. For scores s and t assign reproductive weights

    1 + Z, 1 − Z,     Z = a(s − t)/(1+c).

The transfer has magnitude at most a. Total weight is always 100. Payment enters the contest score, with no destruction of reproductive slots. Use a = 0.3 for the central comparison. Record the [local report](ECHO_WITNESS.md) from these same exchanges. Admit two single carriers if any report occurred in the last ten generations, six otherwise, split equally. Start with empty memory. Fill remaining places by independent draws conditional on all outcomes using the [same inheritance and mixing rule](ECHO_RESIDENCE.md). Keep its numerical mixing probability r fixed. Its old growth threshold need not apply here.

## Where the dependencies enter

Use the earlier notation X,Y for trait counts, D for their overlap, S = X+Y, P = XY. Write x,y,d for the corresponding frequencies after weighting. The pair payoff table gives ε = max |E Z| over all ordered type pairs. Set h = 1−ε and H = 1+ε. Conditional on the matching, each expected weight lies between h and H. The product needs an extra term.

    h² P − a² S/2 ≤ 10000 E[xy] ≤ H² P + a² D.

Indeed each pair contributes Var(Z) times the product of its two differences in trait indicators to the covariance of weighted counts. Opposite signs require two trait occurrences. Equal nonzero signs require a combined carrier. Independent pairs give no cross terms. This bound allows strong fluctuations even when ε is tiny.

For the fixed upper bound use the [residence weights](ECHO_RESIDENCE.md) at H. The coefficient of 10000 xy in expected next potential is v/H² by the weight equations. The extra term costs at most v a² D/H². Thus the upper average for fixed k is (uk + vk²/4)/(1 − v a²/H²). Check every even k from 2 to 98.

For the lower bound first evaluate six arrivals on every outcome, before conditioning on reports. Use weights at h and reduce u by v a²/[2h²(1−0.94h)] to absorb the negative covariance term. The resulting baseline including terminal correction is

    b = 6u + 9v − [200u + 10000v + (w−v)η/(1−0.98H)]/20000,

where η = 98r/4. The endpoint follows from the conditional mean bound 0.98HD + η before seeing the outcomes, using at most 98 births.

Now apply the [change in potential](ECHO_BOUNDARY.md) separately on every restricted outcome. It is at least 100 A d − B, with A = 4w(1−r)/100 and B = 4[u+2v−2 min(0,u−46v)]. To count weighted carriers on restricted outcomes, subtract the silent contribution from the unconditional mean. On a silent outcome 100d ≤ (1+a)D.

For mean count q and [silent-window averages](ECHO_REPORT_WINDOW.md) Fₙ, the miss probability p gives

    F₁ ≤ p q,    Fₙ₊₁ ≤ p [0.98(1+a) Fₙ + η].
    [1 − Ah + 10B(1−p)] q ≥ b − A(1+a) F₁₀.

The first line uses the largest realised weight after silence. Using the mean weight there would assume away the dependence under study. The second uses the union bound on restrictions. With a = 0.3 the inequalities give q > 0.004255 against a fixed upper bound below 0.004248.

[Lean](../lean/mathlib/Unification/Signalling/EchoProceeds.lean) checks transfer conservation, the centred product, indicator bounds, compensation and rounded ten-step comparison. The covariance summation and probabilistic drift argument are on this page. The [exact checker](../checks/verify_echo_proceeds.py) computes the coefficients and checks all 256 placements of four types in two pairs with independent extreme transfers.

Run `python3 -B checks/verify_echo_proceeds.py` at the root and `lake build Unification.Signalling.EchoProceeds` in `lean/mathlib`.

The [population score](ECHO_DIVIDEND.md) can rank admission rules differently from combined abundance.

**Thesis.** The same transaction can determine access to resources now and supply evidence for changing access later. A separate signalling encounter is unnecessary in this example. The contest rule, reporting machinery and admissions controller are supplied. Their origin, operating costs and selection remain open.
