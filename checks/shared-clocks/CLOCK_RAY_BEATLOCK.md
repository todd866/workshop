# Can two different operating rates stay in step without a timer?

[Finite registers](CLOCK_RAY_DUTY.md) · [Storage proof](CLOCK_RAY_TETHER.md) · [Lean](RayBeatlock.lean) · [Checks](check_ray_beatlock.py) · [Index](README.md)

**Yes in a reduced Hamiltonian model.** Two links with different uncoupled periods keep taking turns indefinitely for an open set of initial states. With the same initial state and coupling removed there is a joint outage by the 112th pair of free flights. The price of the result is an explicit interaction favouring separation of the operating phases.

## Dynamics

Use the operating mode from RayDuty with $M=1025$ register states. Its 1024 spring intervals together take $B=\pi a$ with $a=512\sqrt2$. A free flight at speed gap $d>0$ takes $2\pi/d$. Set

$$T(d)=\pi(a+2/d),\qquad J(d)=\pi(ad^2/4+d),\qquad H(J(d))=d^2/4.$$

The variable $s$ counts turns, with zero at the centre of the free flight. The choice $dJ/dH=T$ gives $H'(J)=1/T$. This embeds the isolated period law in a canonical model. The new assumption is that the two operating phases interact through

$$\mathcal H=H(J_1)+H(J_2)+K[1+\cos(2\pi(s_1-s_2))],\qquad K=10^{-8}.$$

Equivalently the coupling energy is proportional to the squared sum of the two unit phase vectors. It is cheapest when the vectors oppose. The equations are $\dot s_i=1/T(d_i)$ and $\dot J_1=-\dot J_2=2\pi K\sin(2\pi(s_1-s_2))$. They conserve energy and total action. Replacing $s_i(t)$ by $-s_i(-t)$ and $J_i(t)$ by $J_i(-t)$ gives another solution. Neither link sets the other's rate.

This is a coupling of **operating cycles**. It assumes access to the phase within each cycle. It is a new model with the previous period and output laws as inputs. Deriving this interaction from the original local contacts is open.

## Confinement without attraction

Define $r$ by $2J(r)=J_1+J_2$. Direct cancellation gives

$$\mathcal H-2H(J(r))=\frac{(d_1-r)^2+(d_2-r)^2}{2(ar+2)}
+K[1+\cos(2\pi(s_1-s_2))].$$

Suppose $0.0099\le r\le0.0101$ and the conserved excess is less than $K/2$. Two consequences hold at every time.

1. Since $ar+2<10$, both gaps stay in $(0.009,0.011)$. The trajectory stays away from the boundary $J=0$ and the flow extends for all time.
2. Circular separation stays above $1/3$ turn. The lifted difference remains in one bounded interval. The two counts of completed cycles can therefore differ in their increments by only a bounded amount, even as both grow without limit.

For $d_1=0.0099,d_2=0.0101$ and starting phases $(1/2,0)$, $ar+2>9$ and each gap is within 0.0002 of $r$. The bound is strict, so nearby preparations work too. Equal instantaneous speeds are unnecessary. No attraction from arbitrary initial phases follows.

## Carrying the load through rate changes

Keep RayDuty's separate stores, power budgets and duplicated task. For clarity the following specifies the readout under changing action. In a turn centred on zero let $x\in[-1/2,1/2]$ be the phase relative to the nearest integer. Write $f=1/(ad+2)$. In $|x|\le f$ the relative angle is $\delta=\pi+(Bd+2\pi)x$. In $f\le x\le1/2$ use

$$\delta=2\pi+(d/\sqrt2)\sin(\sqrt2\,T(d)(x-f)).$$

On the negative half set $\delta(-x)=2\pi-\delta(x)$ for positive $x$. Add $2\pi$ per completed turn for a continuous lift. The formula joins at the endpoints because there are 1024 bound half-periods. Use the instantaneous $d$ in this formula. The two input angles are $1.3t\pm\delta/2$ with arbitrary common initial angle. The mean phase rotation is supplied, and can have a separate origin on each link.

When bound, each input stays within $0.011/(2\sqrt2)<0.0055$ radians of a reference rotating at 1.3, with a constant sign choice on that bound stretch. The linear filter of mean lag $\tau=1/\sqrt8$ forgets its initial discrepancy. Starting with filter norms at most one, after three consecutive bound time units its error from the steady reference is at most $0.0055+2e^{-3/\tau}<1/64$. This argument needs no derivative bound on the varying relative angle.

The three projection powers therefore differ from their references by at most $1/48$. The [32-unit refill argument](CLOCK_RAY_DUTY.md) now applies directly with constant reference rate 1.3. Each store fills during those 32 units and the interval deficit bound preserves service afterwards. Allow 35 units in total.

As $f<1/8$ and $T>2700$, a link currently free or free at some point in the past 35 units must lie within $1/8+35/2700$ turns of an integer. Twice that radius is below $1/3$. Both links cannot be in that region together. At every time after initial warm-up at least one link supplies all three loads. No controller schedules the handover. The model counts duplicated service and assumes zero handover cost.

## Same initial condition without coupling

Set $K=0$. The two free centres at $111.5T(0.0099)$ and $112T(0.0101)$ are about 47.14 time units apart. Substitution using $1.41421<\sqrt2<1.41422$ and $3.14159<\pi<3.14160$ bounds the gap below 50. Throughout a three-unit interval centred halfway between them, each link is within 26.5 units of opposition. The free inputs there have mean vector norm at most $26.5(0.0101)/2$. They have already been free for over 280 time units. Filter lag adds at most $\tau(0.0101)/2+2e^{-280/\tau}$ relative to the filtered common reference with the current relative angle held fixed. The useful vector norm is thus below 0.16 on each side. Even pooling all six full stores would give only $6(2/9)+6(0.16)^2<3(2/3)$ over the interval. The task must fail at least once.

The example starts at zero interaction potential, so removing the coupling leaves initial energy unchanged. Maintaining the physical device and powering its readout remain separate questions. Starting with identical phases and equal actions gives a stationary phase difference of zero even with the interaction present, another failure case.

## Verification

~~~sh
python3 -B check_ray_beatlock.py
file="$PWD/RayBeatlock.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Ten Lean lemmas cover the scaled action identity, energy algebra and scalar confinement and timing estimates. The canonical evolution, filter estimate and service proof are written. Python checks the uncoupled overlap and integrates the reduced equations over four million model time units with two step sizes, then reverses the steps. At step 20 the minimum circular separation is about 0.42527 turns and maximum relative excess-energy drift is below $4\times10^{-8}$. These traces check the reduced dynamics only. The all-time guarantee comes from the conserved excess.
