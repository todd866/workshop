# Can reversible oscillator competition select a common action scale?

[Lean](ActionScale.lean) · [Experiment](check_action_scale.py)

**A population can narrow its distribution of actions while different populations settle around very different values.** Scaling every founding action by 1,024 moved the population median by the same factor in all 16 paired runs. The model cannot fix a unique nonzero absolute scale across such worlds. The width of a timing window is a separate quantity.

## What is competing?

Use equal-frequency classical harmonic modes in canonical quadratures $u=(x,y)$ with action $J(u)=(x^2+y^2)/2$ and energy $E=\omega J$. A common quarter-turn takes $(x,y)$ to $(-y,x)$. A reversible two-port interaction sends

$$(u,v)\mapsto ((u+v)/\sqrt 2,(u-v)/\sqrt 2).$$

It is its own inverse and conserves total action. The first port is usable by a collector. The fraction of input delivered there is

$$g(u,v)=\frac{J((u+v)/\sqrt 2)}{J(u)+J(v)}
=\frac12+\frac{\sqrt{J_uJ_v}}{J_u+J_v}\cos(\phi_u-\phi_v).$$

The second port carries the remainder. For nonzero total input, perfect transmission occurs exactly when the two quadrature vectors agree. Equal actions alone do not suffice. A quarter-cycle phase offset gives half the input at any ratio. Counting both outputs equally gives constant total efficiency and no selection through this channel.

The model supplies equal frequencies, a phase-sensitive collector, an encounter schedule and a preference for efficient delivery. Each pair score describes a separate coupling trial. The simulation scores the input states without feeding the output modes forward. Reproduction, mutation and the allocation of a fixed number of sites are separate population rules. Only the mode rotation and mixer are reversible. This is not an autonomous reversible model of reproduction, a heat ledger or a derivation of quantum discreteness.

## The scale test

Multiplying quadratures by $s>0$ multiplies action by $s^2$ and leaves every pair fraction, member total and group total unchanged. Unlike a change of units, this comparison holds the action unit and frequency fixed and changes initial energies. The scarce substrate is the number of sites. No fixed energy budget competes with the rescaling.

Under a common sequence of random draws the parent lotteries therefore agree. Mutations multiply action by a random factor, so descendants retain the same scale ratio. Lean proves the pair and sum identities, the two-type share comparison, the trajectory implication for updates commuting with dilation, and the limit obstruction. If two corresponding action statistics satisfy $y_t=c x_t$ with $c\ne1$, any common finite limit must be zero. Applying the update premise to the sampling procedure is a written argument. The proof does not require convergence or assert that any particular run converges.

This rules out an initial-scale-independent positive action in this model. A common convention within a lineage remains possible. An actual analogue of the reduced Planck constant would also require a law relating energy differences to phase advance. Here phase advance is supplied, and $J$ labels an oscillator state. Neither a universal phase conversion nor a minimum action increment follows.

## Experiment

The population has 32 groups of eight. All unordered pairs within each group contribute their fractions to both members. Daughter groups sample source groups proportionally to their summed scores. For each site there is a 10% chance to resample the source group uniformly. Within the source group the donor is drawn proportionally to member score. Neutral controls use uniform sampling at the indicated levels. Copying introduces independent uniform phase jitter within 0.08 radians about a quarter-turn and additive uniform noise in $\log_2 J$ within 0.2, or 0.8 for the exploratory high-noise control. No action clipping is used. Founders have uniform phase and uniform log action from −8 to 8 in a chosen reference unit.

Spread is the population standard deviation of log action in octaves, reported as the median over seeds 0–15. The initial median was 4.656. Each run lasts 300 generations.

| Sampling rule | Final spread | Median first-port fraction |
|---|---:|---:|
| Member and group | 0.565 | 0.973 |
| Member only | 0.644 | 0.952 |
| Group only | 0.649 | 0.954 |
| Neutral at both levels | 0.631 | 0.951 |
| Member and group, high noise | 1.743 | 0.908 |
| Neutral, high noise | 2.524 | 0.851 |

At low noise the two-level spread was smaller than neutral in 10 of 16 seed pairs, at high noise in 14 of 16. Neutral copying also narrows the population substantially. With phase-only scoring the final spread was 0.839. These small comparisons do not show that both levels are necessary or that selection explains all of the agreement.

In the baseline the final log medians ranged from −8.636 to 9.745. The rescaling control shifts the initial log actions by ten and compares median, spread and mean yield at generations 0, 100 and 300 to tolerance $10^{-9}$ in the reported metrics. The scale symmetry is exact in the mathematical model.

From the Workshop root with Mathlib built

~~~sh
python3 -B checks/shared-clocks/check_action_scale.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionScale.lean
~~~
