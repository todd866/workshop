# Can two equivalent codes select different receiver sizes?

Take two populations with exactly the same 128 response tables, the same balance for every table and the same probability of copying each physical bit incorrectly. At equilibrium one population has over 88% three-site receivers. The other has over 87% five-site receivers.

The difference is which responses change together when a bit flips.

## Two ways to store seven actions

Use the [inherited wiring model](ECHO_WIRING.md) with independent traces and probability 0.001 for each edit. The direct reader stores the action for each count k in bit k. The cumulative reader starts at count six with a default of repeat and works downwards. A set bit toggles the current action. Thus its action at k is the parity of bits k through six.

Every table has exactly one description in each code. To write the cumulative code, put a one wherever the desired action differs from the preceding action in descending order. For example, the rule that changes route at three or more full sites has direct bits 1111000 and cumulative bits 0001000, written from count six down to zero.

## A small receiver loses its protection

With direct storage, a three-site receiver never uses entries four through six. Those three mutations leave its behaviour unchanged. Five sites leave only entry six unused. With cumulative storage, flipping bit k changes the actions for all counts from zero through k. Even if k exceeds capacity, the action at zero changes. Under independent traces, zero has positive probability at every size.

For the best odd-size receivers every reachable decision is strict. Thus the cumulative code removes the small receiver's advantage in the number of harmless response edits. The [integer bounds](../checks/verify_echo_encoding.py) use the full population dynamics, including inflow from other types. With one shared trace instead of independent traces, the cumulative population has over 92% one-site receivers.

## Which population wins?

Let both encodings reproduce into a common pool, with no switching between encodings. Each uses the original single-bit errors. Given independent traces and equal overheads, the direct lineage displaces the cumulative lineage at both u = 0.001 and u = 0.0001 from any mixture containing both. At the first rate, the winner has the smaller typical receiver.

Use the [retained-weight lower bound](ECHO_WIRING.md) L for direct storage. The checker finds a strictly positive test h on all cumulative types with Th < Lh in every parent column, using the same scale for both populations. Averaging over the cumulative equilibrium gives λ E(h) < L E(h), hence λ < L. Each block is primitive. Before common normalisation the ratio of total cumulative to direct weight therefore tends to zero by Perron–Frobenius. The comparison assumes density-independent returns.

## When the difference disappears

To change just action k in the cumulative code, flip bit k and, when k is positive, bit k−1 as well. Assigning the original edit probability to each of these moves reproduces every direct transition after decoding. Size edits also commute with decoding. Starting from corresponding distributions, induction gives identical decoded populations at every generation.

[Lean](../lean/mathlib/Unification/Signalling/EchoEncoding.lean) proves both round trips on arbitrary finite lists and the effect of a flipped entry on the remaining actions. It also proves the strict growth bound from a positive test. The checker tests both edit conventions on all 896 directed bit edits of the 128 tables and applies the [equilibrium certificate](ECHO_WIRING.md) to 896 population types per setting.

The [mutable link model](ECHO_LINKS.md) lets each connection evolve separately.

**Thesis.** The code determines which functions a single physical error can disrupt together. An inventory of behaviours and their immediate payoffs can therefore miss a determinant of long-run complexity. This comparison fixes the code in each population and assumes equal decoding costs. It leaves the origin of the decoding machinery open.

```sh
python3 -B checks/verify_echo_encoding.py
cd lean/mathlib
lake build Unification.Signalling.EchoEncoding
```
