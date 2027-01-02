# Can the oscillator supply its own action scale?

[Lean](ActionPeriod.lean) · [Exact tests](check_action_period.py) · [Receiver contest](ACTION_RESPONSE.md)

A population can keep exactly the same winning registration count while the associated action approaches zero. A constant action across an open operating interval requires a particular energy law in this model. That law already contains an action scale.

## Supply and response from one oscillator

Use the reversible motion $\dot I=0$, $\dot\theta=H'(I)=w>0$ in classical action-angle variables. Take available energy $E=H(I)$ measured from a specified ground. A constant offset matters for the resource account even though it leaves the motion unchanged.

Assume fresh energy $E$ each radian, receiver response time $1/w$, and a contest lasting $m$ radians. This ties power $Ew$ and receiver speed together. An external supply replenishes the energy. The reversible orbit alone cannot pay for repeated resets. The model assumes the provisioning rule and the phase coordinate.

With budget $B=mE$, duration $T=m/w$, reset fee $L=rE$ and $n$ registrations, use the [best feasible member](ACTION_RESPONSE.md) for each count. Its trial energy is $B/n$ and its trial angular frequency is $n/T$. Its score and per-mode action are

$$S_n=n\max\left(0,\frac{1}{1+(n/m)^2}-r\,n/m\right),\qquad
J_n=\frac{m^2}{2n^2}\frac{H(I)}{H'(I)}.$$

Lean proves the score identity for arbitrary counts. At $m=10,r=12/25$, five beats every other natural count for every positive $E,w$. The coefficient $C=m^2/(2n^2)$ is then 2. This is a ranking of members. Group compositions can change rankings as in the earlier contest. No evolutionary convergence is assumed.

## A necessary condition, including approximate agreement

Fix positive $m,n$. On $[a,b]$ assume continuous energy with positive derivative in the interior. If $J_n$ equals $J_0>0$ throughout the interior then

$$H(b)=H(a)\exp[C(b-a)/J_0].$$

This holds on every subinterval. Conversely, $H=A\exp(kI)$ gives $J_5=2/k$ for the five-count example. The inverse slope already has units of action.

Even a **lower bound** $J_n\ge J_0>0$ forces the same formula with $\le$ in place of equality. Lean uses the mean value theorem on $H(I)\exp(-CI/J_0)$. If $H(0)=0$ and $H(b)>0$, this is impossible. Somewhere inside the interval the selected action must fall below any proposed positive floor. This argument requires neither a derivative at the endpoint nor a power law. It does not say that the limit exists.

For $H=I^p$ the five-count winner has action $2I/p$. Exact checks cover 320 cases. Subtracting the offset from an exponential, $H=A(\exp(kI)-1)$, also loses the constant action near zero.

## What if a reset has a fixed absolute price?

The fractional-fee example lets the fee vanish with energy. At fixed $L>0$, any positive score instead requires $J_n>L/w$ by the Lean result **fundedFloor**. At $mE\le L$ no registration earns credit. A bound on receiver speed would now give a positive threshold for productive trials.

Without that speed limit, take $H(I)=wI$ at $I=25/w$, $L=12$ and $m=10$. The same five registrations win at every speed, with $J_5=50/w$. The checks span a speed ratio of $2^{64}$. This comparison changes oscillator families and the duration of the season.

For static redshift $E,w,L$ all divided by the same positive lapse, the score and action are unchanged. Physically speeding the oscillator at fixed energy is a different operation. The calculation assumes the redshift relation and supplies no gravitational field equations or quantum of action.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_period.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
