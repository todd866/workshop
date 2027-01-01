# How much does a shared clock depend on who starts together?

Two producers arrive among 79,998 others. They can use a joint outlet that changes both of their packet counts by the same signed amount. Give them the same resources and the same rules in two trials. Change only their initial partners.

In this model, **starting together makes them more than 31,000 times as likely to establish shared counting**. With 90% of joint output keeping the partnership intact, the probability of reaching 4,000 joint pairs is at least 14.11% when the two start together and at most 0.000454% when they start apart. These are bounds from the finite model, independent of the simulations.

## Two experiments

| Question | Result | What is checked |
|---|---|---|
| [When can a rare strategy spread?](KIT_KIN.md) | In the deterministic model, keeping at least 62.5% but less than 100% of joint output paired lets isolated founders establish from arbitrarily small positive shares. At 100% they cannot find each other. | [14 Lean statements](KitKin.lean) on the update and equilibrium algebra, [2,057 exact pair tables](kit_kin.py) and a written convergence proof. |
| [What changes in a finite population?](KIT_SEED.md) | Replacing one pair at a time, isolated founders need order $\sqrt N$ for a nonvanishing chance when retention is strictly between 62.5% and 100%. At 62.5% the limiting chance is zero on that scale. | [16 Lean statements](KitSeed.lean) on drift, bounds and optimization, [200 exact finite cases](kit_seed.py), [4,000 simulated paths](kit_seed_paths.cpp) and a written probability argument. |

The first experiment tracks a population with no sampling noise. The second allows rare lineages to die out. The difference at the threshold matters. A pair can be easy to form and still have little chance of spreading.

## Assumptions and scope

The [four net outputs](KIT_KIN.md#how-output-chooses-partners) are input parameters. The reference to `KitBond.W` in a Lean comment explains their normalization. Both proof files import Mathlib only. Reproduction, mixing and a joint delivery route are supplied. Keeping a partnership preserves both parental types, including mixed pairs.

A shared clock here means two counts that record the same changes and can run backwards together. Different pairs need not agree. The results concern selection in these models. They leave open the origin of a joint outlet, global synchronization and any application to the origin of life or physical time.

## Reproduce the results

From this directory, with Python 3.11 or newer and a C++17 compiler, run

```sh
python3 -B kit_kin.py
python3 -B kit_seed.py
c++ -std=c++17 -O2 -Wall -Wextra -Werror kit_seed_paths.cpp -o /tmp/kit_seed_paths
/tmp/kit_seed_paths
```

The Python scripts use the standard library and require assertions enabled. The C++ program uses a fixed seed. The simulated rows estimate probabilities and do not prove the finite bounds.

For Lean use version 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run the following with `MATHLIB` pointing to a prepared checkout at that revision. Each audit file appends an axiom query for every theorem in the corresponding source.

```sh
set -eu
src="$PWD"
audit=$(mktemp -d)
cd "$MATHLIB"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
for name in KitKin KitSeed; do
    file="$audit/${name}Audit.lean"
    cp "$src/$name.lean" "$file"
    awk -v ns="$name" '/^theorem / {print "#print axioms " ns "." $2}' "$src/$name.lean" >> "$file"
    lake env lean -j1 -DwarningAsError=true "$file"
done
```

The 30 audited statements use only `propext`, `Classical.choice` and `Quot.sound`. The full convergence, stochastic-process and asymptotic arguments remain written proofs.
