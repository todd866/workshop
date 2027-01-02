# Where does a gravitating clock register fastest?

[Lean](ActionShell.lean) · [Exact checks](check_action_shell.py) · [Oscillator contest](ACTION_PERIOD.md)

In a static spherical model, shrinking a receiver shortens the distance a signal travels. Gravitational redshift slows the same signal relative to infinity. The fastest radius depends on which mass competitors must hold fixed.

## Physical assumptions

Use $G=c=1$. Take a static, uncharged, outward-oriented thin shell of areal radius $R$, flat interior and Schwarzschild exterior of ADM mass $M$. Write $N$ for the lapse and $U$ for the shell's proper material energy. The standard junction conditions give

$$0<N<1,\qquad 2M=R(1-N^2),\qquad U=R(1-N).$$

See [Lemos and Luz, static thin shells](https://arxiv.org/abs/2103.15832), uncharged limit of the ordinary exterior branch, equations (23)–(24). The surface pressure to density ratio is $(1-N)/(4N)$. Both optima below satisfy the dominant energy condition $N\ge1/5$. Static support is assumed. Radial stability is untested.

In exterior time $t$ the interior radial metric is $-N^2dt^2+dr^2$. A centre-to-shell null signal takes $R/N$. Require one such crossing per response interval, in series, so the available phase rate obeys $wR\le N$. Local records, pipelining and parallel traffic need not obey this rule. The interval excludes travel from the shell to a distant telescope.

## Two constrained optima

With $a=\sqrt3$ Lean checks the exact gaps

$$R/N-3aM=\frac{R}{2N}(aN-1)^2(aN+2),\qquad R/N-4U=\frac R N(2N-1)^2.$$

| Fixed quantity | Fastest lapse | Radius | Minimum crossing time |
|---|---|---|---|
| Exterior mass $M$ | $1/\sqrt3$ | $3M$ | $3\sqrt3 M$ |
| Proper energy $U$ | $1/2$ | $2U=8M/3$ | $4U$ |

The first radius coincides with the Schwarzschild photon sphere. The signal travels radially through a flat interior. The second optimum shows why the first coincidence depends on the resource constraint. Neither shell has a black-hole horizon.

## Registration rate and action

Use ten response intervals per season, external energy $E$ per interval, and reset price $12E/25$, all referenced to infinity. The sensor and fractional reproduction score come from the [finite receiver model](ACTION_RESPONSE.md). Treat the traffic as a test process with negligible backreaction.

For either minimum crossing time $D$, **joint** proves the credit rate is at most $7/(25D)$. Equality requires all three conditions together. The member attempts five registrations per season, runs at the crossing limit and occupies the optimal radius. Credits measure the model's reproductive score per exterior time. They do not count transmitted bits. This compares best members and does not predict which heterogeneous group will fix.

For any productive count, even with a different positive fee $L$, **funded** gives $J>LR/N$. At fixed $M$ and fixed exterior fee this implies $J>3\sqrt3 ML$. With a fixed local fee $\ell$, $L=N\ell$ cancels the lapse and the bound becomes $J>\ell R$. The optimal credit rate and the weakest action bound are separate questions.

At the fixed-ADM optimum with $E=fM$, the winning per-mode action is

$$J_5=2E/w=6\sqrt3 fM^2,\qquad J_5/R^2=2f/\sqrt3.$$

Thus action scales with area when a fixed fraction of mass-energy is supplied each interval. This is **not** an entropy count. Scaling all lengths, masses and fees by $c_0>0$ and speeds of phase evolution by $1/c_0$ preserves the shell equations and every per-season credit. It multiplies action by $c_0^2$. Classical gravity plus this contest has no universal nonzero action floor across all scales.

Lean assumes the shell relations and serial crossing bound. It checks the optimisation, fee conversion, similarity and area ratio. It does not formalise Einstein's equations or derive the receiver rule. The rational grid tests both resource conventions. Lean handles the irrational optimum exactly.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_shell.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period,Shell}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod ActionShell; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
