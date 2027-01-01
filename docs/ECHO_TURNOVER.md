# Can molecular turnover replace a clock?

Independent loss of copies can retire a learned decision without measuring its age. More copies can help at first and then hurt even if they cost nothing. The effect depends on the speed of environmental change and whether the copies can fail independently.

## A record with no age counter

Use the [changing environment](ECHO_EXPIRY.md). At each disagreement, probability q = 2/25 per tick, replace the entire record with n copies of the new instruction. Each copy survives an interval independently with probability s, including the first interval after writing. Use the instruction while any copy remains and otherwise take the default. No copy is repaired. All surviving copies agree. Turnover here means detectable loss, not arbitrary substitution.

Write u = 1−q. A record of age j gives an accuracy gain g(j) = (75ρʲ−17)/5000 over default conditional on that age, where ρ is environmental retention. The probability of age j is q uʲ⁻¹. At least one copy survives with probability 1−(1−sʲ)ⁿ. Multiply the three terms and sum over j ≥ 1.

For one copy the sum is

    G(s) = qs [75ρ/(1−uρs) − 17/(1−us)] / 5000.

The slope has the sign of 75ρ[(1−us)/(1−uρs)]²−17. The ratio decreases for ρ < 1. Thus use zero survival if the slope starts nonpositive, full survival if it ends nonnegative, and the unique interior root otherwise. For n copies the exact gain is the alternating binomial sum of G(sᵏ) for k from 1 through n, weighted by choose(n,k) with the first sign positive.

## A finite optimum without a cost penalty

At ρ = 0.75 the previous result gives five useful ages. With s = 0.8:

| Copies | Accuracy gain in percentage points |
|---:|---:|
| 1 | 0.07829 |
| 2 | 0.09576 |
| 3 | 0.09734 |
| 16 | 0.05584 |
| Permanent record | −0.04968 |

Three is the global optimum at these parameters. The first three marginal gains are positive and the fourth is negative by exact arithmetic. Adding copy n+1 contributes at each age a term proportional to g(j) sʲ(1−sʲ)ⁿ. For the next increment each term is multiplied by 1−sʲ. This multiplier increases with age. The positive terms shrink at least as fast as the negative terms in magnitude, so a nonpositive total cannot become positive again. This argument uses the single sign change in g.

The third copy earns about 0.0001974 correct answers per refresh above two copies. Any larger charge per copy makes two preferable to three. With completely shared loss, extra copies give no benefit at all. The model assumes independent survival during each interval, a common refresh and an ability to use any survivor.

## Approximating a fixed expiry

For a desired last age L and integer m ≥ 2, choose s = 1/m² and n = m^(2L+1). At L the expected survivor count is m. The probability of losing all copies by then is at most exp(−m). At L+1 the expected count is 1/m, so the chance of any survivor is at most 1/m. Survival is monotone with age, giving a uniform approximation to timed expiry.

At L = 5 and ρ = 0.75, m = 2 uses 2,048 copies for about 97.8% of the timed gain. With just sixteen copies and s = 0.5, the gain is already about 93.0% of the timed value. The construction demonstrates a limit. It is not a minimum copy requirement.

## Biological reading and evidence

[Guan and colleagues](https://pmc.ncbi.nlm.nih.gov/articles/PMC3454879/) traced inherited stress resistance in yeast to long-lived catalase distributed to daughter cells. They also distinguished a transcriptional memory. The example motivates separating molecule persistence from continuing synthesis. It does not establish independent losses, a one-survivor threshold or an optimal copy count in yeast.

[Lean](../lean/mathlib/Unification/Signalling/EchoTurnover.lean) verifies balance and comparison identities, a scaled sign implication and survivor-count arithmetic. The infinite-sum, optimality and approximation arguments above are on paper. The [calculation](../checks/verify_echo_turnover.py) checks stationary probabilities independently, brackets the single-copy optimum and evaluates finite copy counts with rational arithmetic. Large-copy illustrations use numerical logarithms. Run `python3 -B checks/verify_echo_turnover.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoTurnover`.
