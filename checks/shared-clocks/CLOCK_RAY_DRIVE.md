# When does a shared rotation pay for itself continuously?

[One discharge](CLOCK_RAY_FORK.md) · [Lean](RayDrive.lean) · [Exact checks](clock_ray_drive.py) · [Index](README.md)

A one-time connection can drain almost all the energy of a speed difference and then disconnect. **A persistent mismatch between sources and loads changes the answer.** In this example any one-time connection loses its long-run advantage. A network that keeps exchanging torque recovers more power. Locking every moving part together loses useful power again.

Each station has two wheels. A differential exposes their average motion to neighbours. It also leaves the wheels free to move relative to each other. A connected path settles into one shared rotation in its average coordinates while every station can still deliver power from an independent oscillation.

| Five stations, same incident waves and local loads | Net power |
|---|---:|
| Independent stations with private oscillations | 4.96127 |
| Connected, both wheels locked together at each station | 4.99644 |
| Connected, private oscillations left free | **5.24895** |

The comparison counts useful output minus link charges. It gives no credit for synchrony. The common rotation arises from time-independent drives and passive couplings. The private frequencies are supplied by incident waves. This is an open, driven system with a time parameter.

## The mechanical model

Measure the power and energy of a pair as the mean over its two unit-inertia wheels. Use unwrapped angles and write their speeds as $v_i+r_i$ and $v_i-r_i$. Only $v_i$ is exposed to the shaft network. The relative speed $r_i$ is local. Each wheel has an incident wave of velocity

$$b_i\pm a_i\cos(\omega_i t+\phi_i),\qquad a_i,\omega_i>0.$$

For a line of unit impedance and incoming velocity $B$, a wheel of speed $s$ returns a wave of velocity $s-B$. The net power entering the wheel is $B^2-(s-B)^2=s(2B-s)$. A separate matched output line of impedance $g_i$ takes useful power $g_i s^2$. No reflected energy earns credit. The two input lines have the same bias and opposite fluctuations. The initial phases of the waves and the positions and speeds of the wheels can differ arbitrarily.

Choose $-1<d_i<1$ with $\sum_i d_i=0$ and set $g_i=1+d_i,\ b_i=1+d_i/4$. These are design assumptions. The unit of speed sets the mean drive to one. Multiplying the constant drives by a common positive factor scales the collective rate by that factor. There is no imposed phase, periodic drive at the collective port or designated first station.

With shaft torque $T_i$ and $h_i=2+d_i$, addition and subtraction give

$$\dot v_i=f_i(v_i)+T_i,\qquad f_i(v)=2+d_i/2-h_i v,\qquad
\dot r_i+h_i r_i=2a_i\cos(\omega_i t+\phi_i).$$

The output is $g_i(v_i^2+r_i^2)$. An ideal clamp can instead constrain $r_i=0$. The comparison keeps incident waves fixed, including those then reflected. If all outgoing waves were equally valuable this advantage would have to be reconsidered.

## Why a temporary clutch loses

Consider any passive network acting on the average shafts alone. Write $E$ for their kinetic energy plus nonnegative stored coupling energy, $M=\sum_i v_i$ for momentum, $J\ge0$ for discarded internal power and $P=\sum_i g_i v_i^2$ for useful shaft power. Require $\dot E+J=\sum_i v_i f_i(v_i)$ and $\dot M=\sum_i f_i(v_i)$. In particular contacts cannot inject work or exchange momentum with an uncounted support. For switching use absolutely continuous balances, or charge dissipative jumps to the loss account.

Expanding one quadratic at each site and summing gives

$$P+\sum_i(3+d_i)(v_i-1)^2+2J+\frac{d}{dt}(2E-M)=n.$$

Thus the time integral of useful shaft power plus the squared-speed penalty over $[0,t]$ is at most $nt+2E(0)-M(0)+n/4$, since $v^2-v\ge-1/4$. Reaching the limiting mean power $n$ requires vanishing time-averaged squared speed errors. This does not by itself force a fixed phase offset.

**A bound on how often a connection must work.** For a cut isolating $m$ stations write $D=\sum_{\rm inside}d_i$. Suppose total torque across the cut is bounded by $F$ when engaged and zero otherwise. Let $q_t$ be the fraction of elapsed time engaged and $L_t$ the time average of the entire squared-speed penalty. With $\Delta M_{\rm in}$ the change in momentum on that side,

$$\frac{|D|}{2}\le F q_t+\frac32\sqrt{m L_t}+\frac{|\Delta M_{\rm in}|}{t}.$$

Indeed $f_i(v_i)=-d_i/2-h_i(v_i-1)$ and $h_i^2/(3+d_i)\le9/4$. Integrate the cut momentum balance and apply Cauchy twice, over sites and time. With bounded speeds and optimal limiting power, the lower limit of $F q_t$ is at least $|D|/2$. If $D\ne0$, a bounded clutch that connects only for a finite total duration cannot match this. This allows intermittent contact and gives no such obstruction for a balanced cut. It bounds gross power. An intermittent design with a different maintenance tariff may still win on net power.

## Attaining the bound while retaining private motion

Take positive torsion springs between neighbouring average shafts, with potential half the stiffness times squared angular displacement from a fixed offset. For a connected component of size $m$, let $z$ be its mean $d_i$. Constant rotation at

$$V(z)=\frac{2+z/2}{2+z}$$

balances total torque. The remaining forces sum to zero, so the connected spring Laplacian has a static displacement solving the individual balances. Subtract the rotating solution. Error kinetic plus spring energy has derivative $-\sum_i h_i(v_i-V)^2$. Modulo a uniform angle the energy sublevels are compact. Every limit orbit has constant error energy, hence all velocity errors vanish, and only the zero relative displacement error is invariant there. This proves convergence of speeds and phase differences. The common rate is positive, so a marked mean shaft supplies recurring turns. The fitted offsets may differ across sites.

With $\theta_i=\omega_i t+\phi_i$, after an exponentially decaying transient,

$$r_i=\frac{2a_i(h_i\cos\theta_i+\omega_i\sin\theta_i)}{h_i^2+\omega_i^2},
\qquad \overline{g_i r_i^2}=\frac{2g_i a_i^2}{h_i^2+\omega_i^2}>0.$$

Every free relative mode therefore contributes positive power. Its phase can be varied independently without changing any average shaft trajectory. The steady pair $(r_i,\dot r_i)$ determines that phase modulo a turn at fixed nonzero amplitude and frequency. This gives an $n$-parameter family at fixed common motion. The phases are continually driven, not autonomous memories surviving removal of the inputs. No station needs to infer or transmit all of them.

## Which groups join?

For a component with mean offset $z$, the loss relative to its share of the power identity is $m\,\ell(z)$, where

$$\ell(z)=(3+z)(V(z)-1)^2
=\frac{(3+z)z^2}{4(2+z)^2}
=\frac{z-1}{4}+\frac{1}{(2+z)^2}.$$

The sum of these losses is the shortfall from $n$. Fix a path with $p$ low and $n-p$ high stations, $0<p<n$. Use $d_{\rm low}=p/n-1$ and $d_{\rm high}=p/n$. Each active edge costs $c$ per unit time. A block with $l$ low stations has $z=p/n-l/m$. Prices and signals are fixed during comparison. Private returns cancel across network choices.

**Local joining rule.** Allow neighbouring groups to add a spring if they can split the extra long-run power after paying for it so that both groups strictly gain. This assumes transferable output, an ability to compare returns and retention of accepted links. It does not require either group to know the size of the whole path or to compare phases.

For sizes $m,k$ with offsets $x,y$, joining reduces loss by at least

$$\frac{mk}{27(m+k)}(x-y)^2.$$

To see this, the affine part cancels. For $1<X,Y<3$ the remainder after subtracting the tangent of $1/X^2$ at $Y$ is $(X-Y)^2(2/(XY^3)+1/(X^2Y^2))\ge (X-Y)^2/27$. Apply this to $2+x,2+y$ at their weighted mean. Distinct low fractions differ by at least $1/(mk)$. The gain is then at least $4/(27n^3)$, since $4mk\le(m+k)^2$.

If $p,n$ are coprime, no proper block has the population fraction $p/n$. In any disconnected partition, some adjacent fractions must differ, since otherwise they would all equal the overall fraction. Thus for

$$0<c<4/(27n^3)$$

every maximal sequence of profitable joins connects the path in at most $n-1$ additions. With ideal redistribution each new surplus can be divided proportionally to membership after restoring previous credits. Initial mismatches between groups drive the sequence. The rule does not address bargaining failure, departure or measurement error.

**Global comparison.** In fact the whole path wins against every split for $c<4/(9n^3)$ under the same coprimality condition. Each proper block has $|nmz|\ge1$ and $\ell(z)\ge z^2/9$. A partition into $r\ge2$ blocks therefore loses at least

$$\sum_j\frac{1}{9n^2m_j}\ \ge\ \frac{r^2}{9n^3}\ \ge\ \frac{4(r-1)}{9n^3}.$$

It saves only $(r-1)c$. This wider sufficient range compares total returns. It does not prove that every local step can be funded there.

**Counterexamples.** When the counts have a common factor, a suitable ordering can repeat the reduced mixture in separate blocks. Each block runs at the same speed with no force restoring an inter-block phase offset. The cheaper disconnected design wins for positive link cost. Coprimality is a condition on counts in a calibrated two-load family. It says nothing about the need for prime frequencies. Also, changing the drives to $b_i=1+d_i/2$ lets every isolated station run at unit speed. Then coupling earns no steady shaft advantage even with coprime counts.

## A sharp price for a growing family

Take odd $n\ge11$, $p=2$, one low station at each end. Among all splits the first to tie the full path as the price rises consists of two almost equal blocks. Put $m_\pm=(n\pm1)/2$. The exact price is

$$c_*=\sum_{\sigma\in\{-,+\}} m_\sigma\,\ell(2/n-1/m_\sigma),
\qquad n^3c_*\longrightarrow 3/4.$$

Each block has $|nmz|=1$. By $\ell(z)\le z^2/2$ their combined loss is at most $2/(n(n^2-1))$. For any other two-block split with one low station on each side, both integer discrepancies are at least three, so loss is at least $4/n^3$. A block without a low station costs at least $4/(9n^2)$. For $r\ge3$ there are at least $r-2$ such blocks, giving more loss per saved edge than the proposed split when $n\ge11$. Finally $\ell(z)/z^2\to3/16$ and $1/m_-+1/m_+=4n/(n^2-1)$, giving the stated limit. This family changes the loads with $n$. The exponent is not a universal law of clock size.

## Checks and limits

The table uses two low stations followed by three high ones, $a_i=1/2$, squared frequencies $2,3,5,7,11$, and $c=1/1125$. Run Python 3.10+ with assertions enabled here and the Lean file from a Mathlib project using Lean 4.36.0.

```sh
python3 -B clock_ray_drive.py
lake env lean -j1 -DwarningAsError=true /path/to/RayDrive.lean
```

* [Python](clock_ray_drive.py) checks 5,120 five-site designs including placements, 34,656 arrangements and link patterns for local joins, and 83 partition optimisations with rational arithmetic. It checks the predicted break-even split through selected sizes up to 41.
* [Lean](RayDrive.lean) checks 26 statements. These include the power identity given the two balance laws, finite energy budget, cut inequalities, component losses, divisibility obstruction, price comparisons, tangent bound and private response algebra. The differential equations, convergence argument, time integration, assembly rule, global optimisation and asymptotic limit are written arguments.
* The power comparison uses sustained inputs. In a finite experiment one can restrict incoming waves to packets long enough to cover the comparison interval. For fixed initial conditions and a strict power gap, cumulative work eventually has the same ranking by convergence of averages. Indefinite operation requires replenishment. Lossless lines can carry the outgoing motion away. The preparation of the incoming waves and absence of returning waves supply directionality. No microscopic history is required to be deleted.

This establishes a benefit for sharing selected motion while leaving other motion productive within this family. It does not derive time itself, the choice of supply and load laws or the evolution of a sharing institution.
