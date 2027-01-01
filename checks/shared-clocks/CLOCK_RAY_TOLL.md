# When does it pay to listen to a competitor?

[One harvest](CLOCK_RAY_PATCH.md) · [Mechanical funding](CLOCK_RAY_WRITE.md) · [Lean](RayToll.lean) · [Exact checks](clock_ray_toll.py) · [Index](README.md)

A site can report a single fact to a founder trying to use it. **Someone got here first.** The occupant need not send a message. Does it pay to build a receiver?

In this model both independent and paired founders can buy the same receiver. At either price it works on half of blocked attempts. Raising the fee changes the order of two payments, even though every founder still affords the same number of attempts. This switches the long-run winner from independent founders with receivers to paired founders without them.

| Extra cost per attempt | Order against the paired resident | Break-even response rate for a rare independent receiver | Long-run winner at 50% response |
|---|---|---:|---|
| 0.001 | Receiver pays second instalment first | 11.02% | Independent with receiver |
| 0.009 | Paired resident pays second instalment first | 62.31% | Paired without receiver |

The threshold is strict. Growth of a rare type and convergence from every positive starting share are separate claims. We prove convergence for the two prices at 50% response. Both winners must be present initially to compare the outcomes from the same start.

## Four inherited strategies

Keep the [three-site patches](CLOCK_RAY_PATCH.md). A site provides fresh energy and accepts the first claim only. Each founder uses two chains. B and S pool earnings independently. H and R use opposite catches, pay the joining fees, and require each end to earn its half from the shared vibration. H and R already possess a productive paired setting. The installation prices are 0.160 for independent founders and 0.236 for paired founders, before the receiver fee. A child inherits its founder's strategy.

| Strategy | Internal arrangement | Occupancy receiver | Attempts per harvest |
|---|---|---|---:|
| B | Independent | No | 2 |
| H | Shared vibration | No | 3 |
| S | Independent | Yes | 2 |
| R | Shared vibration | Yes | 3 |

S and R must fund the extra fee on **every** payment before probing, even on the first attempt or if the signal fails. Each attempt probes a uniformly chosen destination the founder has yet to pay for. If occupied and a timely response arrives, try one uniformly chosen **other** unpaid destination. Pay only at the final destination, even if blocked. Each such response is independent with probability $v$. There is no extra charge for the backup. Stop when all sites fill or payments run out.

This removes a feature of the previous model. No receiver needs a list of free sites. On its first attempt a founder faces at most one occupied site because both founders pay once before either pays twice. On the second attempt a blocked probe leaves only one other unpaid site. It must be free if the patch is still open. On a third attempt the only unpaid site is free or the patch has already closed. These facts make a single occupied bit sufficient in this particular geometry.

## Where the timing comes from

Use arbitrary initial phases in the earlier localized-mode preparation, slow time $s=\epsilon t$, drag $0<\epsilon\le 10^{-18}$ and independent starting offsets anywhere in $[0,0.001]$. Here are bounds on payment ages before the offset, in units of $10^{-5}$ of slow time. The check uses rational enclosures of the [funding law](clock_ray_write.py) and alternating exponential bounds.

| Founder and fee | First | Second | Third |
|---|---:|---:|---:|
| B | 40636–40643 | 110227–110241 | — |
| S, low | 40950–40957 | 111492–111506 | — |
| S, high | 43497–43504 | 122232–122247 | — |
| H | 50634–50727 | 113754–114088 | 325677–329844 |
| R, low | 50832–50926 | 114503–114840 | 335450–340075 |
| R, high | 52435–52533 | 120701–121071 | 507688–537961 |

Even with 100 units of offset the mixed orders are strict. For example, the closest first payments satisfy $50727+100<50832$. The only change in relative order between the two regimes occurs when S competes with either paired type. At the lower price S pays twice before the paired type makes its second payment. At the higher price S still pays first but has to wait until after both of the paired type's first two payments.

## Who gets a site?

Write $P_{ij}$ for the expected children of type $i$ against $j$. For identical founders split expected patch output equally for population accounting. At $v=1/2$ the rows are as follows. Where two numbers appear they give low then high fee.

| Focal / rival | B | H | S | R |
|---|---:|---:|---:|---:|
| B | 4/3 | 5/3 | 19/12 | 19/12 |
| H | 4/3 | 3/2 | 7/6 → 3/2 | 83/48 |
| S | 61/48 | 11/6 → 3/2 | 93/64 | 43/24 → 41/32 |
| R | 17/12 | 61/48 | 29/24 → 55/32 | 3/2 |

For example, H and R each have three attempts. H always moves first in each round. R wins its first attempt with probability $5/6$. Conditional on that success, H gets its second site either immediately with probability $1/2$ or after both second attempts miss with probability $(1/2)(1/4)$. Its conditional mean is $13/8$. If R misses its first attempt, H wins twice for sure and can win a third with probability $1/4$. This gives $(5/6)(13/8)+(1/6)(9/4)=83/48$. Dropping late attempts changes the answer.

## A rare receiver's break-even point

We supply assortment. With probability $\rho=3/5$ a founder meets another of the same type. Otherwise its partner is drawn from the current frequencies $x$. This gives symmetric pair frequencies, with marginal $x$ on each side. At vanishing frequency S still meets S through the first channel. The calculation concerns a rare lineage with access to such partners, not one isolated mutant.

From the previous vacancy calculation $P_{SS}=(3-\ell)/2$ with $\ell=(1-v)^2(4+v)/12$. Against H, S wins the first site. When S pays again early it misses with probability $(1-v)/3$, giving $P_{SH}=(5+v)/3$. When S pays late, H's two distinct blind payments have already filled both other sites with probability $1/3$. Otherwise S gets the remaining site with probability $(1+v)/2$. This gives $P_{SH}=(4+v)/3$.

The rare S advantage in an H population is $\rho P_{SS}+(1-\rho)P_{SH}-3/2$. Multiply by 120 to obtain

$$37v-6v^2-3v^3-C,\qquad C=4\ \text{(early)}\quad\text{or}\quad C=20\ \text{(late)}.$$

Each function increases strictly on $[0,1]$. Its unique zero lies in $(0.110185,0.110186)$ or $(0.623122,0.623123)$ respectively. At $v=1/2$ the early receiver can invade and the late one cannot. With the signal disconnected but the charge retained, S earns $1408/960$ or $1280/960$ against the resident baseline $1440/960$. Both lose. At perfect response even the costly receiver can invade. The fee alone never determines the outcome across all reliabilities.

## Many generations

Each generation pools children, preserves their type and forms fresh patches under the same matching rule. Let

$$W_i=\rho P_{ii}+(1-\rho)\sum_j x_jP_{ij},\qquad
x_i'=\frac{x_i W_i}{\sum_j x_j W_j}.$$

This is a deterministic frequency model. It assumes a new harvest and a new assortment step, with no mutation or finite-population sampling. A generation is a supplied bookkeeping boundary. There is no bonus for locking phases, buying information, or reaching a target frequency. Only occupied sites count.

For $v=1/2$ the following statements hold.

* **Low fee.** Whenever S is present its share tends to one. S always outperforms B. Once B is sufficiently rare, S outperforms R. Once both B and R are sufficiently rare, S outperforms H.
* **High fee.** Whenever H is present its share tends to one. H always outperforms B and S, then outperforms R once those two are rare.

For instance, at the high fee S and H **tie head to head**. HH patches fill every site. SS patches sometimes leave one vacant. This difference in pure patches lets the collective advantage matter even at the boundary where the mixed encounter gives no advantage.

In the proof, fitness is scaled by 960. The reference rows are $\rho P_{ii}+(1-\rho)P_{ij}$ times 960. In each elimination step the reference gap is at least 18 once each previously eliminated share falls below $1/10$. Even if each realized scaled fitness differs from its reference by up to 4, the gap is at least 10. With positive fitness bounded by 1600, the losing share divided by the winning share then contracts by a factor of at most $159/160$ each generation. The losing share tends to zero. This works even if $\rho$ varies arbitrarily each generation in $[0.59,0.61]$, because the endpoint perturbations are below 4 and the entries are affine in $\rho$.

From equal starting shares, direct numerical iteration at $\rho=0.6$ first passes 99% for S at generation 188 under the low fee and for H at generation 163 under the high fee. Those times depend on the starting mix. The limiting result does not need equal shares.

## Scope and verification

This shows selection **among supplied designs**. In particular a paired clock can win even when both designs have access to a receiver. The model leaves open the origin of the receiver, formation of like-type patches, physical storage of the inherited rule and synchronization between patches. Receivers are charged a specified resource price. No claim about the minimum thermodynamic cost of a bit follows. The oscillator preparation, physical time, dissipative collection and supply of fresh sites remain inputs.

* Run `python3 -B clock_ray_toll.py` from this directory with Python 3.10+ and assertions enabled. Keep the neighbouring Lean source and the Python files for [Patch](clock_ray_patch.py), [Race](clock_ray_race.py) and [Write](clock_ray_write.py). The program checks payment windows and enumerates all pairings using just a blocked bit and a random alternative. It compares the full count laws with the previous routing rule and checks pure-patch totals for every round order. Five rational values of $v$ suffice for the rare S formulas since at most four response trials are involved. It reads back the Lean rows and checks every coefficient. Only the illustrative iteration uses floating point.
* Run `lake env lean -DwarningAsError=true /absolute/path/to/RayToll.lean` in a Mathlib project using Lean 4.36.0. The 13 theorems include the exact trajectory construction and convergence from the same start, the robust elimination argument and the invasion polynomial with certified root brackets. The proof starts at the supplied fitness rows and surplus expression. Connecting those to mechanical delays and routing probabilities uses the written reasoning and rational checks above.
