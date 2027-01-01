# Can selection preserve a response under random reproduction?

In the [phase game](ECHO_PHASE_CYCLE.md), take at least 200 trillion individuals. At every generation sample offspring independently given the current mixture, choosing parents in proportion to expected earnings and applying the same seven possible edits with weight 10⁻⁹ each relative to copying. Hold the setting error within 10⁻⁷ of 259774681/5474165760.

For each prepared mixture below the failure probability is less than one in a million over a billion generations.

* Start with 52% type 85 and 48% type 21. More than 98% keep using the disagreement response throughout.
* Start with 99.994% type 9 and 0.006% type 41. Fewer than 0.6% use it throughout.
* Choose parents uniformly instead. From any start, between 0.6% and 7% use it at the deadline with the same confidence.

Use integer counts satisfying the inner bounds below. The examples work at the stated size. This is a sufficient size. The result covers retention after preparation. Sampling during writing and randomness in realised contact payoffs remain open. At fixed settings finite memory eventually fades. Every individual can reach type 9 in six edits or copies. From any population the chance of steering every birth along such paths is at least (1/2000000000)^(6N), giving a common reset in the six-step transition law.

## Before sampling

Use the [cycle notation and fitness bounds](ECHO_PHASE_CYCLE.md). Denote the union of neighbours of types 9 and 10 by L. Each row bounds a ratio to Y in the high population or R in the low one. Start on the safe side of the inner value. Stop at any outer value or a denominator share below 0.4.

| Population | Numerator | Inner | Outer | Order k |
|---|---|---:|---:|---:|
| High | R | .020 | .035 | 72 |
| High | Z | .0011 | .0013 | 240 |
| High | L | .000022 | .000030 | 140 |
| High | 53 | .0000399 | .0000405 | 2600 |
| High | zero payers except 53 | .0000029 | .0000032 | 410 |
| High | A | .980 | .995 | 2700 |
| High | A | .890 | .884 | 6900 |
| Low | Y | .0016 | .004 | 42 |
| Low | A | .00001 | .00002 | 60 |
| Low | Z | .0011 | .0013 | 240 |
| Low | 41 and 42 | .00005 | .000043 | 260 |

Inside the outer bounds the denominator share exceeds .49 and the claimed response bounds follow by adding types 21, 53 and 85. Write t for a row ratio and t* for the ratio of next expected shares. Between inner s and outer b the inward drift is at least Δ = g/53000000. The [checker](../checks/verify_echo_phase_hold.py) gives each g by subtracting possible adverse edits from the fitness margin in million units. The divisor bounds denominator growth including edits.

For example, Y earns at least B−.0005−1865(.0000405+.0000032)/1.884 and gains at least .0525 × .884 from A per Y. Each R type can receive at most .053 × .000030 per Y. Only R and Z can feed L. The sign-one share is below .533, so 53 loses at least 2710 relative to B. Above .980 for A/Y that share falls below .507 and A loses at least 10 relative to Y. Below .890 it exceeds .519 and A gains at least 2. In the low population each R parent feeds the pair 41 and 42 by one edit. Their combined share forces q ≥ .000043/1.00532, depressing Y. These estimates use the same expected payoffs in both populations.

On the safe side of s the affine numerator bounds with fixed denominator bounds are increasing in t, so t* stays on that side. For high A allow .001 slack in either direction instead. The two faithful fitnesses relative to B lie between .9996 and 1.0001, and edits contribute at most 7 × .053 × 2.2 per Y to either. This bounds the absolute ratio change by .001.

## Sampling and first exit

Use the [factorial potential](ECHO_RETURN_BAND.md) for disjoint counts U,V, the falling product of k terms from U divided by the rising product of k terms from V+1. For upper exits use numerator and denominator counts respectively. For lower exits reverse them. Conditioning on the next combined count reduces to the binomial shift identity, so expected next potential is at most (t*)^k or (1/t*)^k respectively.

Put c = k/(.4N). When the denominator share is at least .4 the current potential root is at least (t−c)/(1+c) or (1−c)/(t+c). Since (1+max(s,b)+Δ)c < Δ, potential is a supermartingale in the intervening band. From any safe visit, stop at the next safe visit, any exit or the deadline. Divide the first-step bound using s with its slack by the exit bound using b, both raised to k. Each ratio is below 10⁻¹⁶. This counts exits with denominator share at least .4. Its conditional expected share exceeds .48 even counting only faithful copies, so Hoeffding bounds a drop below .4 by another 10⁻¹⁶. Sum over at most seven rows plus this tail and a billion possible last safe visits.

## Uniform parents

Each product of j nonempty wiring-bit agreement signs with target 21 has conditional population mean multiplied by λ = 1−2j/(10⁹+7). At the deadline λ raised to the number of generations differs from .135335^j by less than 10⁻⁶ by outward rounding. The match indicator averages all 32 products including the constant. Expanding the product gives expected match share between ((1±.135335)/2)^5 up to 10⁻⁶. The centred deviations for each product are sums of sampling innovations weighted by powers of λ. Conditional Hoeffding gives variance proxy at most 1/[N(1−λ²)] < 251000000/N. The chance any of 31 deviations exceeds .008 in magnitude is at most 62 exp(−25).

Run python3 checks/verify_echo_phase_hold.py and, under lean/mathlib, lake build Unification.Signalling.EchoPhaseHold. [Lean](../lean/mathlib/Unification/Signalling/EchoPhaseHold.lean) checks the algebraic corrections and selected numerical inequalities. The stochastic argument is on paper.

**Thesis.** A population can remember how to respond through the mixture of individuals whose interactions pay for that response. This example assigns the available actions and payoffs. It leaves open how a transfer of resources first becomes a readable cue.
