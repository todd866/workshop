# Can a finite reset budget select an action?

[Lean](ActionBudget.lean) · [Experiment](check_action_budget.py) · [Scale-free control](ACTION_SCALE.md)

At fixed angular frequency $\omega$, a cost $L$ per reset selects an action near $L/\omega$ in this contest. The selected action varies with both parameters. There is no action quantum or minimum allowed action in the model.

## Energy accounting

Each pair of harmonic modes has an independent energy allowance $B$ per generation. The [reversible mixer](ActionScale.lean) sends an input pair of total energy $E=\omega(J_i+J_j)$ to two ports. At relative phase $\delta$ the useful fraction is

$$g=\tfrac12+\frac{\sqrt{J_iJ_j}}{J_i+J_j}\cos\delta.$$

The other port retains the remaining energy. Equal actions and aligned phases give $g=1$. A trial draws fresh energy $E$. Neither port replenishes the trial budget. A usable result must finance one irreversible reset from its useful port. Unfunded trials leave no record. We assume an independent unbiased bit in a symmetric memory with no exploitable side information if using the ideal [Landauer limit](https://www.nature.com/articles/nature10872) $L=k_BT\ln 2$. The model charges overwriting that bit. It does not derive the need for a reset or assign a universal cost to observing a wave.

**The crucial choice is the unit of reproduction.** Pool the surplus as fractional credits for starting another pair of the same energy. With $n=\lfloor B/E\rfloor$, the score is

$$S=n\max(0,g-L/E).$$

The population uses credits as sampling weights for fixed numbers of sites. It assumes fresh substrate each generation, externally supported inheritance and no other costs. Only the mixer and rotations are reversible.

## Where the scale comes from

For funded trials Lean checks the exact identity

$$Bg^2-4LS=(B-nE)g^2+\frac{n}{E}(gE-2L)^2.$$

Both terms on the right are nonnegative. Thus $S\le B/(4L)$ for positive cost. When $B$ is a positive integer multiple of $2L$, aligned equal inputs with $E=2L$ attain the bound. Any maximiser must use the full useful fraction and that pair energy. Each oscillator then has $J=L/\omega$. Every pair in a group can attain this simultaneously.

For arbitrary $B>L$, the funded score obeys $BS\le n(B-nL)$ with equality for aligned equal inputs spending $E=B/n$. The best integer count is nearest to $B/(2L)$ by the quadratic comparison. At $B=9L$ both four and five attempts win. Their single-mode actions are $9L/(8\omega)$ and $9L/(10\omega)$. For $B\le L$ no pair earns positive credit.

Three controls delimit the claim.

* With free resets and $g=1$, setting $E=B/n$ earns $n$ credits without bound.
* Reward total useful surplus instead. For at least one funded attempt $n(gE-L)\le B-L$, attainable with one aligned trial of energy $B$. The interior optimum depends on how energy buys descendants.
* Scaling $B,L,E$ together preserves the count and score. Scaling frequency by a factor and actions by its reciprocal preserves both port energies. Even at fixed $B,L$, every positive frequency can attain the same maximum with adjusted actions. A universal nonzero action would need another mechanism linking the reset cost and the frequency.

## Finite populations

Each of 32 groups contains eight members. Split each of 28 pair scores equally between its participants. Sample parent groups in proportion to group totals and members by their credits within groups. With probability 0.1 each new member uses a uniformly chosen source group instead. Zero totals trigger uniform sampling. Children inherit log-base-two action with uniform noise of radius 0.12 and phase with a quarter turn plus uniform noise of radius 0.08 radians. Founders have uniform phases and uniform log actions on $[-5,5]$ before any shifts.

At generation 300, over seeds 0 through 7, the centre is two raised to the median of the eight within-run median log actions. Ranges are across run centres. Default $(B,L,\omega)=(32,1,1)$.

| Change | Ideal single action | Centre | Range |
|---|---:|---:|---:|
| Default | 1 | 0.984 | 0.874–1.388 |
| Double reset cost | 2 | 2.160 | 1.744–2.302 |
| Quadruple frequency | 0.25 | 0.253 | 0.232–0.284 |
| Double budget | 1 | 1.070 | 0.869–1.165 |
| Divide founder actions by four | 1 | 1.018 | 0.959–1.357 |
| Multiply founder actions by four | 1 | 1.012 | 0.927–1.136 |
| Members only | 1 | 1.105 | 0.899–1.557 |
| Groups only | 1 | 0.981 | 0.930–1.180 |
| Neutral | — | 11.101 | 0.178–69.020 |

Either level alone also approaches the scale in these runs. Without migration, the two proportional draws give marginal parent probability equal to individual credit divided by total credit. Group sampling still correlates siblings. These trials give no evidence that both levels are necessary.

Lean checks the score identities and inequalities, the integer comparison, a tie, the frequency obstruction and proportional selection algebra. The link from oscillator energy to fitness and the optimisation argument combining these lemmas are written above. Python checks the integer optima exactly for $L=1$ and integer budgets 2 through 100 and simulates selection in floating point. Neither establishes stochastic convergence or quantum mechanics.

From the Workshop root with Mathlib built

~~~sh
python3 -B checks/shared-clocks/check_action_budget.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionBudget.lean
~~~
