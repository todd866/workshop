# Can local competition teach a ring which signal to follow?

[Calibration](CLOCK_RAY_SEEK.md) · [Fuel contest](CLOCK_RAY_FUEL.md) · [Lean certificates](RayColony.lean) · [Exact checks](check_ray_colony.py) · [Index](README.md)

Sixteen receivers share a store. Each listens to one of two outputs and can spend part of its receipts to spread its settings to a neighbour. No receiver compares the two outputs. The ring can learn to collect the stronger one even when every receiver starts on the weaker one.

**The best local competitor can prevent its group from transmitting.** Start all 16 on the brighter output, with one spending a quarter of its receipts on local influence and the others spending a thirty-second. Give every ring the same finite supply.

| Question about the mixed ring | Bound |
|---|---:|
| Initial share of high spenders | 6.25% |
| Probability they take every seat within 32,000 packets | Above 60% |
| Probability of any high spender remaining at firing, conditional on firing | Below 0.2% |

A separate finite recursion raises the takeover lower bound to 61.49%. In the control with only low spenders, even starting on the wrong output, the probability of failing to fire is below $10^{-12}$ under the packet assumptions below.

## Two outputs from one supply

Keep the 64 oscillators, matched arms $P,Q$, finite beam and calibrated delay from [RaySeek](CLOCK_RAY_SEEK.md). Replace the comparison and output switch with the ring. Both outputs of the first mixer get a delayed difference stage with the same delay. Write

$$s_\pm(t)=(e^{iP(t)}\pm e^{iQ(t)})/2,\qquad
J_\pm(t)=|s_\pm(t)-s_\pm(t-\tau)|^2/4.$$

Their powers sum to at most one by the splitter identity. After the 1024 startup units and one unit to fill the delays, 80895 units remain. The inherited parity fixes which output is bright throughout collection. In the [earlier power estimate](CLOCK_RAY_FUEL.md), the residual for a selected four-entry mask satisfies $|d|\le4(0.051+0.001)=0.208$ after calibration. The bright delayed amplitude has projection at least $\cos(0.104)\cos(0.1+15(0.208)/34)>0.974$. The dim input amplitude is at most $|\sin(d/2)|\le0.104$, and differencing two such inputs with factor one half preserves this bound. The powers therefore satisfy

$$0.94\le J_B\le1,\qquad 0\le J_D\le0.02.$$

The argument allows variation within those bounds. Calibration, local timing and simultaneous access to both outputs are assumed.

## Where the energy goes

Divide the remaining incident energy into packets of size $1/256$, giving $N=20{,}709{,}120$ encounters. Each packet addresses one uniformly random receiver with both outputs. Let $J$ be the average power of its chosen output over that packet. Addressing is independent of the powers. Each receiver holds an output choice and a spending fraction $r$ equal to $1/32$ or $1/4$.

* Before updating, credit $(1-r)J/256$ to the shared store. At 67584 units the ring can emit the earlier transfer pulse.
* With probability $m=1/3200$ the addressed receiver flips its own output choice, keeping its spending rule.
* Otherwise choose one of its two neighbours uniformly. With probability $rJ$ install both settings of the addressed receiver at that neighbour. Otherwise nothing changes.

One implementation spends $rJ/256$ against an independent threshold uniform on $[0,1/256]$. A flip can draw on the private fraction of both outputs, at least $0.94/(32\cdot256)$, assumed sufficient. All uncredited energy leaves the ledger. The packet scale, contact and threshold laws, and cost of changes are model inputs. Allowing many small decisions on a fixed supply matters.

Only output choices change spontaneously. The spending rule spreads by local copying. We consider hypothetical continuation through all packets for bounding failure even if the store could fire earlier.

## Learning from any start

Count a dim encounter when the addressed receiver currently listens to the weaker output. Let $D_t$ be the cumulative count, $d$ the current number of dim receivers and $2b$ the number of edges joining unlike outputs. Then $1\le b\le8$ for a mixed orientation and $b=0$ otherwise.

Use $z=16001/16000$, $\lambda=640001/640000$ and $V_d=(99+(3/2)^d)/100$. Put $U=V_{d+1}-V_d$ and $L=V_d-V_{d-1}$ with zero for an unavailable step. Conditional on the history, the next expected value of $z^{D_{t+1}-D_t}V_{d'}$ is at most

$$
(1+(z-1)d/16)V_d+
\frac{m}{16}((16-d)U-zdL)
+\frac{(1-m)b}{16}\left(\frac{zU}{200}-\frac{47L}{1600}\right).
$$

In each direction $2b$ of the 32 directed contacts cross a boundary. Dim sources copy with probability at most $0.02/4=1/200$ on a non-flip step. Bright sources copy with probability at least $0.94/32=47/1600$. A dim source contributes a factor $z$ even if it fails to copy. Thus more boundaries help recovery at fixed $d$.

The expression is at most $\lambda V_d$ for every allowed $d,b$. Lean checks the cleared integer inequality with potential scaled by $100\cdot2^{16}$ in **all_counts**. Python independently adds the local transition terms over all 65,536 binary rings and both directions at every site. The worst allowed spending at each boundary covers mixed spending histories too.

Since $1\le V_d<8$, iteration and Markov's inequality give

$$\Pr(D_N>N/20)\le8(\lambda^{20}/z)^{1{,}035{,}456}<10^{-12}.$$

Indeed $\lambda^{20}/z<1-1/33000$, so the bound is below $8e^{-31}$. This controls the fraction of encounters without requiring permanent agreement. If at most one eighth of addressed sources are high spenders and at most one twentieth are dim, the store receives at least

$$80895\cdot0.94\left(\frac{31}{32}\frac{19}{20}-\frac{7}{32}\frac18\right)=67902.504609375>67584.$$

This proves the all-low result even from unanimous error. Without spontaneous flips an all-dim ring stays dim and cannot pay.

## How a single competitor can stop the pulse

Start all bright with just one high spender. Until the first flip the high spenders occupy one contiguous interval. While its size $i$ is strictly between 0 and 16, conditional on no flip the probabilities of gaining and losing a site are $8J_B/512$ and $J_B/512$. The other contacts leave $i$ unchanged.

For a lower bound count the first flip as defeat and stop at either homogeneous spending state. Give defeated trajectories value zero. Use

$$F_i=\frac{(41/40)^i-(1/8)^i}{(41/40)^{16}}.$$

This lies between zero and one. Its expected value after one step is at least the current value. Indeed the $41/40$ term has multiplier

$$(1-m)\left[1+\frac{J_B}{512}\left(8(41/40-1)+(40/41-1)\right)\right]\ge1,$$

and the subtracted term has multiplier $1-m$. Initially $F_1>0.606$. At 32,000 packets the probability still unresolved without a flip is at most $(1-m)^{32000}<0.001$. Thus the probability of complete takeover by then exceeds 0.605. The independent recursion in Python rounds down, takes the worse endpoint of the allowed power interval in every state and gives a lower bound of 0.61498337.

Only 125 units of incident energy have passed by then. A high-spending ring keeps at most three quarters thereafter. Even $125+0.75(80895)$ falls short of the pulse price. Flipping outputs cannot undo takeover of the spending rule.

## Which rings transmit?

A separate argument covers trajectories interrupted by flips. Use the potential

$$H(d)=1200d+2000\,{\bf1}_{d=16}.$$

Until all receivers are bright, it falls in conditional expectation by at least one per packet. Bound the up probability by $m(16-d)/16+(1-m)b/(16\cdot200)$ and the down probability below by $md/16+(1-m)b\cdot47/(16\cdot1600)$. Multiply by the corresponding increments of $H$. The Lean theorem **to_bright** checks these inequalities, including $d=16$.

Summing the stopped drift bounds the expected wait by 21200 packets, so within 45000 the probability of hitting all bright exceeds one half. From that first hit the chance of no flips for 5000 packets exceeds one fifth. Under the no-flip law, before either spending rule takes over, at least two edges separate the spending rules. The high-spender count increases in expectation by at least $0.94\cdot7/512$ per packet. Summing the drift stopped at absorption or 5000 steps bounds the mean stopped time by $16/(0.94\cdot7/512)<1250$. Thus absorption within that window has probability at least three quarters.

Hence in every 50,000-packet block the conditional probability of a homogeneous spending rule by the end is at least $(1/2)(1/5)(3/4)$. Block independence is unnecessary. After 128 blocks the chance of still being mixed is at most $(37/40)^{128}<1/20000$. Only 25000 energy units have passed, too few to fire. A ring already all high cannot fire even with maximal remaining yield since $25000+0.75(80895-25000)<67584$. A ring all low cannot regain the high rule.

Finally the probability of firing exceeds $1/40$. During the first 32 packets while still in the starting configuration, the chance of no change is at least $0.98$ per packet and the chance a low spender replaces the sole high one is at least $1/550$. Summing over disjoint possible first changes gives at least $32(0.98)^{31}/550$. Once that happens at most 32 encounters can involve a high spender. Subtract the unconditional $10^{-12}$ bound on excess dim encounters to get the claim. Division gives

$$\Pr(\text{any high spender at firing}\mid\text{firing})<1/500.$$

Thus a strategy that often wins inside rings is rare among the rings that deliver a pulse. The pulse transmits the oscillator label in the [compatible phase model](CLOCK_RAY_COPY.md). Inheritance of the receivers' spending rules by a newly occupied site would require another mechanism. This result establishes differential transmission by the parent groups.

## Limits and reproduction

A receiver that can pool both outputs directly may bypass the contest. Fewer packets weaken the concentration bound. Copying a setting is an explicit interaction here. Packet order, fresh randomness, dissipative storage, initial calibration and underlying classical time remain supplied. The reduced receiver dynamics are not reversible.

Run here with Python 3.10+ and the Workshop Lean 4.36.0 environment.

~~~sh
python3 -B check_ray_colony.py
file="$PWD/RayColony.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

The 24 Lean lemmas check power margins, finite potential inequalities, scalar iteration and tails, takeover algebra and budget comparisons. The reduction from physical signals, stochastic conditioning, stopped drift and the interpretation of selection are written arguments. The Python checks use integers and rational arithmetic for the certificates and directed rounding for the finite takeover recursion.
