# When can copying a relationship spread from rarity?

A population can favour paying to keep three components together even though none of the components has an individual advantage. Reversing one external flow every generation can instead favour separating them, even when joint copying is free.

## Competition for recruitment

Use the [three-switch model](TRANSFER_INHERITANCE.md). A funded group contributes one unit to recruitment. An offspring costs one unit if assembled from three independent parents and 1+c if its lineage preserves some linkage, with c ≥ 0. Allocate common recruitment places in proportion to the offspring each lineage can afford. Within each lineage sample funded parents independently with replacement. Copying mode passes intact. Both lineages start with independent uniform switches.

Let u > v > 0 be the two funding probabilities and s = (u−v)/(u+v). For the linked lineage let q be the fraction of the three-way contrast retained after copying and mutation. For whole copying q = (1−2m)³ at independent mutation probability m ≤ 1/2. Mixing two parents divides this by four. The independent lineage always returns to equal proportions.

Track linked numbers relative to the independent lineage, divided by their initial odds. Write N for this ratio and D for the corresponding difference between the currently favoured and disfavoured counts. Initially N = 1 and D = 0. After selection and recruitment,

    (1+c) N′ = N + sD
    (1+c) D′ = r(D + sN).

Use r = q in a constant environment. If one external sign reverses each generation the two funding probabilities exchange places, giving r = −q. The first update reduces N whenever c is positive. A benefit must come from descendants.

## Long-run threshold

Define W = (1+c−r)N+sD. Substitution gives

    (1+c)(W′−W) = [r s² − c(1+c−r)] N.

In constant conditions **joint copying spreads exactly when q s² > c(1+c−q)**. With alternating signs and q positive it loses for every nonnegative cost.

To see why the sign suffices, |D| ≤ N and W ≤ (1+c−r+s)N. Thus a strictly positive bracket gives at least geometric growth of positive W and a negative one gives geometric decay. In alternating conditions W ≥ (1+c+q−s)N. In constant conditions D stays nonnegative, so W ≥ (1+c−q)N. The exceptional free perfect copier has W initially zero but W positive after one step, and the bracket is positive. At equality W stays constant and the ratio stays bounded above and away from zero. When u = v there is no selection on linkage beyond its cost.

## An initially rare copier

Start at 1% linked, against 99% independent. Use accurate readings, 5% switch mutation, and 1% extra recruitment cost. The funding probabilities are 1 and 3/4. After 200 generations the linked share in separate contests is

| Copying mode | Constant | Alternating |
|---|---:|---:|
| Whole group | 91.89% | 0.0244% |
| Two parents | 0.3375% | 0.0735% |

The [persistence test](TRANSFER_PERSISTENCE.md) compares growth across histories with growth in one shared environment.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferLinkage.lean) checks the first step, connection to the frequency recurrence, weight identity, bounds, reversal and geometric inequalities. The limiting argument is on paper. [Exact checks](../checks/verify_transfer_linkage.py) compare six generations of the full eight configurations with the recurrence and check the identity over 200 generations in 162 settings. Run python3 checks/verify_transfer_linkage.py and, from lean/mathlib, lake build Unification.Signalling.TransferLinkage.

**Thesis.** Selection can favour the means of preserving a useful relationship. The same means can propagate yesterday's disadvantage after a reversal. The calculation assumes heritable copying modes, within-lineage mixing and deterministic recruitment. It leaves the origin of those modes, finite-population loss and the cost of filling all places open.
