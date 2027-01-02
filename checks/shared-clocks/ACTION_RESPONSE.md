# Can finite registration time select a common action?

[Lean](ActionResponse.lean) · [Exact contest](check_action_response.py) · [Earlier rate symmetry](ACTION_FUSION.md) · [Reset assumptions](ACTION_BUDGET.md)

A slow receiver penalises fast oscillators. With a fixed energy allowance and deadline, a best individual can have a unique preferred action even when it can choose its own frequency. All selection probabilities survive a joint change of speed if the receiver and deadline can change too. This distinguishes a local optimum from a universal quantum.

## What supplies the time scale?

Take the earlier reversible pair at maximum alignment, with per-mode action $J$ and trial energy $E=2\omega J$. Add a dissipative receiver with steady sinusoidal response $(1+i\omega\tau)H=1$. Its power gain is $G(x)=1/(1+x^2)$ for $x=\omega\tau$. Lean checks the gain algebra. This transfer function and use of steady power as useful fraction are assumptions. The model omits start-up and switching transients.

Each member gets energy $B$ over duration $T$. Each attempt requires one radian of phase advance and a fresh draw of energy. Charge $L>0$ from useful output for an independent reset under the earlier memory assumptions. Score $n$ attempts by

$$n\max(0,G(\omega\tau)-L/E),\quad n\le\omega T,\quad nE\le B.$$

A reset price alone supplies no time. We introduce a response time and a deadline explicitly. There is no quantum commutator, discrete action spectrum or assumed action unit.

## Global optimum for one member

For positive parameters and count, spending the allowance and running at the slowest feasible rate gives $E=B/n$ and $\omega=n/T$. At positive score either slack strictly hurts. The resulting action is $BT/(2n^2)$. With $x=n\tau/T$ and $r=LT/(B\tau)$ the score becomes $(T/\tau)\max(0,V(x))$, where

$$V(x)=x/(1+x^2)-rx^2.$$

There is a root $0<x<1$ of $1-x^2=2rx(1+x^2)^2$. For every $y\ge0$ Lean checks

$$V(x)-V(y)=(y-x)^2\left(r+\frac{2x+y(1-x^2)}{(1+x^2)^2(1+y^2)}\right).$$

This proves a unique positive optimum in the continuous relaxation by comparison with zero and every rival. For integer counts the optimum may miss that root. With $(B,T,\tau,L)=(125,10,1,6)$ the root is $1/2$, attained at five attempts, score $14/5$, action 25. The theorem `integerWinner` compares against every other natural count.

## Two selection levels

Group members share the target count. Cross speed multipliers $1,5/4,2$ with energy-use fractions $1,3/4$. Draw groups by total score and then members by score inside the chosen group. Every member has the same separate allowance. Equal group size keeps total endowments equal. The following are one-generation rankings. No group descent or fixation is inferred.

| Change from baseline | Best individual count | Best group count | Best individual action |
|---|---:|---:|---:|
| None | 5 | 4 | 25 |
| Double response time | 3 | 2 | 625/9 |
| Instant receiver | 10 | 9 | 25/4 |
| Double budget and duration | 10 | 8 | 25 |
| Double budget alone | 6 | 5 | 625/18 |

Lean proves the individual and group reversal between four and five. Exact rational enumeration checks the group winners against all potentially productive counts since $n\ge B/L$ gives zero. The membership mix matters. With identical optimal members the reversal disappears. Two proportional draws still give marginal parent probability proportional to individual credit.

At zero response time faster rates tie at fixed count. The table reports the slowest feasible representative for that control.

## Static clocks versus physically faster receivers

* For the same static-time process at positive lapse $N$, take local durations $(NT,N\tau)$ and local energies $(B/N,L/N)$. Both $r,x$ and the preferred action at any fixed count stay invariant. This assumes the stated redshifts including the reset price. It does not apply to arbitrary independent baths.
* Speed up the entire process by $c>0$ at fixed energies, including the deadline and response time. Both $r,x$ stay invariant while the action divides by $c$. The exact checks compare both lotteries including the heterogeneous members.

At fixed power $P=B/T$ the relaxed optimum has $J=P\tau^2/(2x^2)$ with $r=L/(P\tau)$. This identifies what an independent physical theory would have to explain. Changing the receiver or its power supply can move the selected scale.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_response.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionBudget.olean ActionBudget.lean; lean -j1 -DwarningAsError=true ActionResponse.lean' _ "$d"
~~~
