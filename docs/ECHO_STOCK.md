# Can an exchange pay for its own receiver?

Imagine a compartment that prepares to receive a transfer. The transfer might instead take material away. Some contents remain until the return journey. Can selection make the compartment pay to keep those traces and use them?

## What is given

Keep the fair outward movement and certain return of [the receipt model](ECHO_RECEIPT.md). The first preparation is always to receive. Each incorrect preparation costs 10. Each individual has 24 units per exchange for all costs together. A storage site costs 1/8 to maintain and another 1/4 if occupied. Even six full sites and two misses fit this budget. Reproduction is proportional to the expected unspent balance.

Conditional on the first transfer being inward, each site independently ends up full with probability 3/4. After an outward transfer the probability is 1/4. This is an assumed physical coupling. The contents are local traces and are not counted as extra units of transferred wealth. A reader sees only the number of full sites. Every assignment of repeat or change to these counts is allowed. There is no extra charge for implementing that assignment.

## How a reader appears

Start with no site and a rule that always repeats. Offspring inherit three switches controlling site construction, the action on empty and the action on full. Each generation 97% copy exactly and 1% flip each of the three switches separately. No offspring can change two switches at once.

The first site alone raises expected cost from 10 to 10.25. Changing the response to a full site alone has no effect because that input never occurs. Both changes together bring cost down to 7.75. A neutral intermediate therefore gives access to a useful receiver. The costly intermediate also contributes if it leaves descendants. Strict uphill steps alone cannot initiate this transition.

The [exact population calculation](../checks/verify_echo_stock.py) starts with all three switches off. The useful combination first appears at generation two. At generation 200 it accounts for 81.20% of the population. Replacing occupancy by a fair draw independent of direction preserves average filling costs and reduces the same combination to 7.75%. These are finite-generation frequencies in a deterministic population model. The control retains some construction through mutation.

## How much stock is worth maintaining?

With n sites and k full, the relative likelihoods of inward and outward transfer are 3^k and 3^(n−k). The cheaper action changes route when more than half are full. Either action works at a tie. The rule follows from comparing losses separately at each count.

| Sites | Best expected cost, independent traces | One shared trace copied to every site |
|---:|---:|---:|
| 0 | 10 | 10 |
| 1 | 7.75 | 7.75 |
| 2 | 8 | 8 |
| 3 | 7.3125 | 8.25 |
| 4 | 7.5625 | 8.5 |
| 5 | 7.28515625 | 8.75 |
| 6 | 7.53515625 | 9 |

Among these seven possibilities five independent sites are best. Starting at one, even the best two-site reader loses to its parent. Copying a shared trace preserves each site's accuracy but removes the gain from expansion. The population calculation allows zero or one site only. The larger table compares designs, leaving evolution across those intervening costs open.

[Lean](../lean/mathlib/Unification/Signalling/EchoStock.lean) checks the loss comparison, optimality over count rules, the cost ordering through six sites, the unused response and the two-path algebra. The checker enumerates all raw configurations and count rules, tests common errors and follows both populations using integer weights.

The [inherited wiring model](ECHO_WIRING.md) allows all seven sizes and derives long-run bounds with copying errors.

**Thesis.** A transaction can pay for retaining a trace of itself. The model explains selection for a receiver from available parts. It assumes the link between resource flow and occupancy, the possibility of wiring a response, and inheritance. How a material flow produces those parts remains open.

```sh
python3 -B checks/verify_echo_stock.py
cd lean/mathlib
lake build Unification.Signalling.EchoStock
```
