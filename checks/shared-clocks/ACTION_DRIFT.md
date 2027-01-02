# Can joint reliability select equal action across unequal frequencies?

[Lean](ActionDrift.lean) · [Exact controls and simulation](check_action_drift.py) · [Independent reset contest](ACTION_BUDGET.md) · [Static lapse](ACTION_BAND.md)

A team needs both oscillators to stay in phase with their own ideal trajectories. Give the faster one twice as many independent disturbances per unit time. Under the noise law below, a team maximising its reliable lifetime spends twice as much energy on that oscillator. Both roles then have equal action. No reward compares their actions.

## What fixes the error rate?

At site $i$ let $N_i>0$ be the static lapse, $\omega_i>0$ the local angular frequency, $E_i>0$ the local oscillation energy and $J_i=E_i/\omega_i$. Compare lifetimes in a common static time $t$. Use conserved rates $u_i=N_i\omega_i$ and energy costs $N_i E_i=u_i J_i$.

Advance the angle freely and add independent fair signed angular kicks of magnitude $\sqrt{D_i/E_i}$, one per radian with a uniform random starting offset. Each translation is reversible given the sign and offset. Count unwrapped phase error. Conditional on the number of kicks, averaging the two signs adds $D_i/E_i$ to the second moment per kick. Averaging the initial offset gives mean count $u_i t$ since the integer part of a distance plus a uniform unit offset has that expectation. Take $D_i=D/N_i$ as a thermal noise assumption at [static equilibrium](ACTION_BAND.md). Then

$$\mathbb E[\delta_i(t)^2]=u_i t D_i/E_i=Dt/J_i.$$

The lifetime to unit mean square error is $J_i/D$. This is an ensemble threshold, distinct from first passage of one trajectory. The inverse energy kick variance and disturbances per radian are substantive hypotheses. The tape, time parameter and ideal trajectories are supplied. We do not derive thermal noise from reversible dynamics.

## Two levels of reward

Reserve one independent fair bit reset per role per contest at conserved cost $L$ each under the [ideal memory assumptions](ACTION_BUDGET.md). A finite conserved budget $B>nL$ leaves $C=B-nL$ for the oscillators. Ignore other costs. Within a team each role earns credit for its own reliable duration. A joint task earns credit only while all roles remain reliable. For joint weight $p$ in $[0,1]$ and private weights $q_i$ summing to one, multiply credits by $D$ to get

$$S=p\min_i J_i+(1-p)\sum_i q_iJ_i.$$

Teams inherit the allocation as a unit and compete for substrate in proportion to credit. This aggregates individual and collective returns. It assumes no independent competition for reproduction inside the team. The reset is paid once per role regardless of lifetime. Changing that accounting can change the optimum.

## Exact selection boundary

Let $U=\sum_i u_i$, $w_i=u_i/U$, $a=C/U$ and $m=\min_i J_i$. For any allocation spending the budget,

$$a-S=\sum_i (w_i-(1-p)q_i)(J_i-m).$$

Hence equal action $J_i=a$ wins uniquely if every coefficient is positive. Conversely for at least two roles, increase one action above a common floor by a small amount $d$ and choose the floor $a-w_i d$. A negative coefficient beats equality and a zero coefficient ties it. For equal private weights the strict condition becomes

$$p>1-\frac{n\min_i u_i}{U}.$$

For a 2:1 pair the boundary is one third. Above it equal action wins and the slower member receives one third of the energy. Below it the slower role benefits from taking more. At equality every allocation favouring the slow role in action ties. The two-role share update in Lean assumes a positive incumbent share below one, no mutation and a strictly less productive nonnegative rival.

## Controls

In 512 competing pairs the slow energy fraction starts uniform. Draw parents by credit for 300 generations with Gaussian mutation of standard deviation 0.008 reflected at the boundaries. Median final population medians over eight seeds were 0.962 at joint weight 0.1, 0.683 at the boundary, 0.359 at 0.6 and 0.341 at 1. At the boundary the run medians ranged from 0.544 to 0.914. Mutation and drift matter. The optimum is an analytical comparison, not a convergence theorem.

* Double the fast role's noise coefficient. At rates 1 and 2 and remaining budget 3, actions $(0.6,1.2)$ give joint duration 0.6 in slow noise units, beating 0.5 for $(1,1)$. With unequal noise the team equalises lifetimes.
* Charge no resets. The threshold stays the same. The fee changes the common value through the remaining budget.
* Multiply all rates by $c>0$ at fixed budget. The threshold stays fixed while the selected action divides by $c$. A shared classical action here is continuous and environment dependent. There is no quantum of action.
* A common kick rate per unit static time at equal lapse would instead reward equal energy. This identifies where the frequency dependence enters.

Lean checks the scalar reversal and variance identities, lapse cancellation, reliability, budget, two-role threshold comparisons, proportional growth, general weighted identity and strict bound, unequal-noise ordering and rate rescaling. The stochastic model, interpretation and general converse are written arguments. Python checks 21,762 exact allocation cases, all sign tapes through length nine and the unequal-noise example before the floating-point contest.

~~~bash
python3 -B checks/shared-clocks/check_action_drift.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionDrift.lean
~~~
