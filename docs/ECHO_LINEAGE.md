# Can equally successful readers have different futures?

Two populations start with the same earnings in every funding environment. One reads X, the other Y. In the [three-use game](ECHO_ENTRY.md), the paying reader responds to disagreement between X and Z. Starting from X keeps one useful contact in place. Starting from Y requires dropping that contact and adding X.

| Starting population | Single edits to type 53 | Chance of at least one birth of type 53 by generation 3,000 |
|---|---:|---:|
| All type 9 | 4 | Above 99% |
| All type 10 | 6 | Below 1% |

These are bounds for a constructed population of 40 billion, chosen to separate the two probabilities. They concern first appearance. A single carrier can die without descendants. The deterministic majority result does not settle finite establishment.

## Sampling law

Draw N offspring independently with replacement each generation. Choose a parent in proportion to expected fitness at the current payer fraction. Flip one uniformly selected bit with probability 1/100,000 and otherwise copy. Each fitness is affine in the payer fraction. Checking both endpoints puts every fitness divided by the population mean between r = 2499/2500 and 1/r. The same argument covers neutral reproduction.

## Bounds for a population with shared ancestors

Let d count differing bits from 53. Write M for the mutation operator on distance. Its weights toward the target, away and stationary are d, 6−d and 599994 divided by 600000. For both recursions set the target entry to one forever and initialise every other entry to zero. Let n count current individuals by distance.

* An upper bound on hitting within t generations is the sum of n[d] u[t,d]. Update positive distances by u' = M u / r. This follows by taking the expected sum over offspring. A population already containing the target has sum at least one.
* An upper bound on missing throughout t generations is exp(−sum of n[d] v[t,d]). Update positive distances by v' = r M g, where g[0] = 1 and g[d] = v[d] − v[d]²/2 elsewhere. To see this, give a target offspring survival factor zero and each other offspring factor exp(−v[d]). The expected product bounds the chance of missing by induction. Conditional independence makes it the Nth power of the mean factor. The mean loss per offspring is at least the sum of n[d] r (M g)[d] divided by N, since 1−exp(−v) ≥ v−v²/2. Apply 1−x ≤ exp(−x).

This uses independence only within a single draw of the next generation. The checker rounds u up and v down at resolution 10⁻³², checking v stays in [0,1] where the quadratic increases. It obtains N v[3000,4] above 7.29 and N u[3000,6] below 0.00172. Even exp(−5) is below 0.01.

## Reproduction and scope

Run `python3 -B checks/verify_echo_lineage.py` from the repository root and `lake build Unification.Signalling.EchoLineage` from `lean/mathlib`. Lean checks founder equality, distances, neighbour counts, fitness envelope and quadratic monotonicity. Python checks the numerical bounds by integer arithmetic. The probability induction above remains on paper.

The [retention calculation](ECHO_SHELTER.md) compares reproduction by earnings with neutral inheritance after establishment.

**Thesis.** A resource movement can both affect a budget and supply a cue for a later response. Two ways of reading it can pay equally today while leaving different routes to a new response. This depends on the permitted edits. Swapping X and Y in the target swaps the distance advantage. The example assumes existing contacts and reproduction. It cannot establish the historical origin of communication.
