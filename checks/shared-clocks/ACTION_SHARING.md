# Does sharing a reset select a universal action?

[Lean](ActionSharing.lean) · [Independent resets](ACTION_BAND.md) · [Energy ledger](ACTION_BUDGET.md)

A group forced to use one action across an octave can beat isolated specialists by sharing records. Give the specialists the same access to shared records and the ranking reverses. The winning property in this contest is access to a common bit.

## What can actually be shared?

Each mode is an aligned pair of oscillators. In one trial both inputs carry the same random sign. Simultaneously launched slow and fast pairs may receive the same sign from a common source. For instance the two amplitudes can be multiplied by the same random factor in $\{-1,1\}$ and read against their respective phase references. This leaves the useful energy fraction at one regardless of the two actions. Paired signs are identical and otherwise the signs are fresh independent fair bits. The source, timing and references are supplied. There is no deadline, so simultaneous launches can wait for both devices.

A reversible controlled XOR sends $(s,s)$ to $(s,0)$. After use, overwriting the remaining unknown bit costs $L$ in the [ideal reset model](https://www.nature.com/articles/nature10872). Assume the source and other side information are no longer accessible, degenerate memory states and no overhead for reversible operations. Split that cost equally between participants. Unpaired trials each pay $L$. A trial without enough energy to fund the relevant reset yields zero and skips registration. Joint registration needs both partners funded. Counting an unavailable discount as available only enlarges the upper bound below.

## The contest

Each frequency gets budget $B$ with $b=B/L$. Its trial uses energy $E=2\omega J$ and $x=L/E$. For $n$ trials of which $k$ share records, reproductive credit is

$$C(n,k,x)=k(1-x/2)_++(n-k)(1-x)_+,\qquad n\le bx.$$

The group needs both roles and receives the smaller credit. Parent group share is proportional to that score. These are fixed group strategies, with no simulation of the origin of coordination. Equal splitting and the bottleneck rule are premises.

At frequencies $\omega,2\omega$ a common $J$ gives costs $x,x/2$. For any counts $n\le bx$, $m\le bx/2$ and $0\le k\le\min(n,m)$, Lean proves

$$\min(C(n,k,x),C(m,k,x/2))\le 8b/25.$$

For $x\le4/5$ even fully discounted fast trials earn at most $bx(1-x/4)/2$. For $4/5<x\le1$ the slow side earns at most $bx(1-3x/4)$ because only $bx/2$ trials can share. Above one, slow singletons earn nothing and the slow side earns at most $b/4$. These bounds allow fractional counts. The following integer examples attain the respective optima at $B=10,L=1,\omega=1$.

| Strategy | Slow and fast actions | Trials | Shared records | Group score |
|---|---|---|---:|---:|
| Separate actions, isolated | 1 and 1/2 | 5 and 5 | 0 | 5/2 |
| Common action, sharing | 5/8 and 5/8 | 8 and 4 | 4 | 16/5 |
| Separate actions, sharing | 1/2 and 1/4 | 10 and 10 | 10 | 5 |

The first ceiling follows from [ActionBudget.ceiling](ActionBudget.lean) at unit useful fraction. The last follows by granting every trial the half-price reset and completing the square. Sharing with one action beats isolation by 28% and falls 36% short of sharing with independent actions. The proportional share inequalities hold for any two positive starting weights.

## What survives the quantum and gravitational comparisons?

On computational basis states the same gate is its own inverse. On the two-qubit subspace spanned by 00 and 11 it sends

$$a|00\rangle+b|11\rangle\ \longmapsto\ (a|0\rangle+b|1\rangle)|0\rangle.$$

Lean checks the amplitude identity and proves the input cannot be factored into two single-qubit amplitudes when both coefficients are nonzero. Either side can encode a coherent qubit in this subspace. The gate preserves that qubit and clears a redundant register. It does not turn an arbitrary unknown qubit into two independent copies. The scalar overlap check uses the [no-cloning argument](https://www.nature.com/articles/299802a0). The classical reset price above is **not** assigned to a known pure entangled state.

The ratio $x$ survives common redshift of reset and trial energies. So does $b$ when the budget scales with them, as in [the static equilibrium comparison](ACTION_BAND.md). This preserves the ranking given the same available overlaps. No spacetime metric, quantum dynamics of the source or universal action has been derived. A physical mechanism tying the availability of common records to the actions would change the competition.

Lean checks the upper bounds, witness scores, two-strategy selection signs, ratio identity and register algebra. The physical preparation, scheduling and thermodynamic accounting are assumptions. Reproduce from the Workshop root with Mathlib built

~~~sh
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Sharing}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionBudget.olean ActionBudget.lean; lean -j1 -DwarningAsError=true ActionSharing.lean' _ "$d"
~~~
