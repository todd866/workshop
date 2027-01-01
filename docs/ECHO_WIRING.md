# Does the best receiver persist when its wiring must be inherited?

A five-site receiver saves slightly more resources than a three-site receiver when both work perfectly. Yet at one copying error per thousand offspring for each possible edit, over 88% of the population has three sites in the long run. Giving each size its best wiring for free puts over 85% at five sites under the same copying errors.

## What changes between generations?

Keep the [paid storage](ECHO_STOCK.md) budget, exchange and charges. Each individual inherits a site count from zero to six and seven binary responses, one per possible occupancy count. Responses for unreachable counts are silent. They become available when the receiver grows. This gives 896 types.

Each of nine edits has probability u. An offspring gains a site, loses a site or flips one of seven responses. An edit beyond a size boundary leaves size unchanged. The remaining probability 1−9u copies the parent. Each parent contributes in proportion to its expected remaining resources. The model has an infinite population, independent reproduction and no frequency dependence.

| Contents | Responses | u per edit | Certified equilibrium share |
|---|---|---:|---:|
| Independent given transfer direction | Inherited | 0.0001 | Five sites above 98% |
| Independent given transfer direction | Inherited | 0.001 | Three sites above 88% |
| Independent given transfer direction | Best for each size at no cost | 0.001 | Five sites above 85% |
| One common trace | Inherited | 0.001 | One site above 92% |

These are lower bounds. The first two rows bracket a change of majority without locating a unique crossover. The last two rows isolate the effects of wiring and shared errors.

## Why three can beat five

Measure the best remaining balances in units of 1/256. Three sites earn 4272 and five earn 4279. For either odd size all reachable responses are uniquely determined by the best decision. A three-site parent has four exposed responses and a five-site parent has six. Including both size edits, the expected weight that stays in each optimal group is therefore

    three sites    4272 (1−6u)
    five sites     4279 (1−8u).

Their order reverses between the two tested rates. These expressions omit inflow from other types, so their crossing alone cannot settle the population question. The mechanism is related to [Wilke et al. (2001)](https://pubmed.ncbi.nlm.nih.gov/11460163/) on mutational robustness in digital organisms. Here the extra vulnerable entries arise from the number of occupancy counts a receiver distinguishes.

## How to check the long run without waiting for it

For a test f on offspring let Tf(i) be the sum of f over offspring of parent i, weighted by that parent's balance and the edit probabilities. The checker scales all entries by 4096/u to use integers. Every parent has positive weight and a positive chance of copying exactly. Any type can reach any other by changing the site count and the seven responses. Hence the matrix is primitive. By the Perron–Frobenius theorem, normalising after each generation converges from every nonzero nonnegative start to one positive distribution. Its average E satisfies E(Tf) = λ E(f).

Let C indicate the best types of the target size. The least weight retained in C by a parent in C gives a lower bound L on λ by averaging TC ≥ LC. Let I indicate the entire target size and O its complement. The checker searches for nonnegative integer values h on all types and checks every parent separately for

    Lh − Th ≥ S O − P I.

Here S is positive and P nonnegative. The average left side is (L−λ) E(h) ≤ 0. Thus the target share is at least S/(S+P). A successful check needs no convergence assumption about the search for h.

[Lean](../lean/mathlib/Unification/Signalling/EchoWiring.lean) proves the averaging implication and the two retained-weight comparisons. The [integer checker](../checks/verify_echo_wiring.py) constructs the four matrices from the earlier exchange costs and verifies the inequalities. Primitivity and the application of Perron–Frobenius are paper arguments.

The [encoding comparison](ECHO_ENCODING.md) keeps the entire repertoire fixed and changes which actions mutate together.

**Thesis.** A lineage must reproduce the coordination that makes extra storage useful. A larger receiver can perform better in isolation and still lose its majority through errors in the responses it needs. A different encoding of those responses could change the outcome.

```sh
python3 -B checks/verify_echo_wiring.py
cd lean/mathlib
lake build Unification.Signalling.EchoWiring
```
