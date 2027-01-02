# Does competition select persistence and prime-sized teams?

[Lean proof](ShellInherit.lean) · [Exact experiment](check_shell_inherit.py) · [Stride model](SHELL_STRIDE.md)

**Persistence spreads from zero. A prime can lead temporarily and lose to a composite.** Under the previous price-two rules, four leads first and seven takes the lead at generation 24. With sizes 2–10 available, nine takes over at generation 44. With sizes 2–12, eleven takes over at generation 27. The mutation rule and the rate calculation never ask whether the team size is prime.

## Two levels of competition

A team of size $k$ needs all its modes to secure distinct slots. They compete within one copy. At the second level, intact teams compete for a common pool of substrate. All sizes start with equal mass and zero stride persistence. Team size is inherited intact. Each copy starts a fresh walk with a uniform nonzero stride. The inherited trait $p$ is the probability of retaining the preceding stride on each subsequent accepted step. The stride itself is not inherited.

Use the [earlier receiver](SHELL_ADAPT.md) with full subtraction and retries. Let $P_k(p)$ be the probability of a complete walk from the stride model and $H$ the smallest feasible reset entropy, the least integer with $\binom{H+1}{4}\ge k$. The raw daughter yield is

$$G_{ki}=\frac{[k(k+1)-2H]_+ P_k(i/10)}{1+1/20+1/k+c(k-2)i/10}.$$

Baseline $c=0$ preserves the earlier effort bill. The sensitivity test charges $c$ per expected deliberate reuse over the $k-2$ nominal opportunities, including failed copies. This charge is a modelling choice.

At each birth $i$ steps up or down by one with probability 0.01 each and otherwise stays fixed. Outward steps at endpoints stay put. For the resulting transition matrix $M$, the next shares are

$$x'_{kj}=\frac{\sum_i x_{ki}G_{ki} M_{ij}}{\sum_{a,i}x_{ai}G_{ai}}.$$

Thus the common budget scales all births equally. Selection acts on heritable variation in the walk. It cannot create a new size or invent memory machinery. The model has no finite-founder sampling, and arbitrarily small fractions of a lineage survive. A rare seed can disappear in a finite population.

## What the checks establish

For the baseline, the single winning type is size nine or eleven respectively at $p=1$. At generation 610 the fractions at full persistence within those teams are 97.91% and 98.27% respectively. The integer experiment omits only common normalization factors. Decimal shares are rounded.

| Available sizes | Best rate $G_*$ | Largest other type relative to best |
|---|---:|---:|
| 2–10 | 10800/209 | 4180/5589 |
| 2–12 | 26840/251 | 67770/140239 |

Python checks all grid rates using exact fractions. It counts paths by visited set, tip and last stride, and compares with direct permutation counts through ten. For a path with $j$ equal adjacent strides there are $\binom{j}{r}$ ways to mark $r$ of them as deliberate reuses. Conditional on $r$, divide this count by $\binom{k-2}{r}(k-1)^{k-1-r}$ and sum over successful paths. Recombining with binomial weights recovers the previous formula. The checks bound even the conditional rates of rival sizes by three quarters of the best, so a continuous mixture of reuse probabilities cannot rescue those sizes under this bill. The bound on lesser persistence **within** the winning size uses the discrete grid.

Divide all raw yields by $G_*$ and omit common normalization. Let $X_{i,t}$ be mass at index $i$ of the winning size, $T_t=X_{10,t}$, and $B_t$ all other mass. Each type along the ten-step path grows by at least $10^{-4}$ in these units. Mutation transmits at least $10^{-6}$ per step along that path. Hence $T_{10}\ge10^{-60}$. Retention gives $T_{t+1}\ge0.99T_t$. All competing types together give

$$B_{t+1}\le 0.75 B_t + 0.01 T_t,\qquad
B_t\le T_t/24+12(3/4)^t.$$

Lean proves from the stated flux inequalities that **for every generation from 610 onward the winning size at full persistence accounts for over 95% of the whole population**. This is a conservative guarantee. Lean also checks the path expansion and normalization identity. The code supplies the exact finite rate certificates. The biological interpretation and the passage from the mutation rule to the inequalities are written arguments.

## Controls

Without mutation four remains ahead. Halving or doubling the baseline mutation step leaves the two winners unchanged at generation 150. Charging for memory gives these leaders at generation 150 on the original mesh.

| Cost per expected reuse | Sizes 2–10 | Sizes 2–12 |
|---|---:|---:|
| 0.1 | 9 | 11 |
| 1 | 7 | 11 |
| 4 | 4 | 4 |
| 10 | 4 | 4 |

A prime ring covers all phases for every fixed nonzero stride. Nine covers all phases for six of eight strides, enough to compensate through greater harvest compared with seven. Neither the charge nor the size limit was derived from substrate physics. At full persistence prime yields grow without bound as the available sizes increase under this harvest law. There is no universal finite optimum here.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_shell_inherit.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/ShellInherit.lean
~~~
