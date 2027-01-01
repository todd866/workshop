# Can a three-site fuel relationship change which clock-building rule survives?

[Lean arguments](KitTanks.lean) · [Exact checker](kit_tanks.py) · [Local oscillator model](KIT_DRIVE.md) · [Contact implementation](kit_drive.py)

Take four sites in a line. Give each a private supply of fuel. Two ways of filling the tanks agree on **every single site, every pair of sites and even the distribution of total fuel**. The amount available to each of the four sites as an unordered list is identical in matched trials. Only the assignment changes.

One allocation lets a rare faithful copier regain ground against a population that sometimes changes a copy. The other drives that rare type towards extinction. In both cases the ability to change copies helps the population establish a shared count. No payment depends on achieving agreement.

With the two assignments held fixed, the difference in long-run copier frequency is small, **one part in 592**. A second experiment lets the assignment rule itself be inherited. **Starting with three independent fuel decisions, selection produces a three-way relationship that determines any one decision from the other two in the limit. Every pair stays independent.** The example was found by searching fuel allocations. The alternatives and the mechanism for inheriting them are supplied.

## What changed since the common deadline?

The [previous contest](KIT_DRIVE.md#what-does-selection-keep) paid every group up to one chosen time. Here each site pays until it cannot do any more work. Only local offers, vetoes and available fuel determine the stopping point. A group that loses every link cannot earn again. We count all receipts before that loss.

Use the same four local motor, shutter and price settings, initial eager contacts, and loads $(2,1),(3,1),(5,2)$ in path order. The 27 relative ternary phases are equally likely. The two interior sellers, sites 1 and 2, separately inherit either F (faithfully copy a gate) or A (allow a change to the remote copy in the third price quadrant). Neither heritable rule is a waiting gate. Changing a copy can introduce a waiting gate where there were none.

An accepted move at site $i$ spends one 32-unit mixer packet per previously occupied incident slot, plus $\rho$ packets per vacant one, $0\le\rho\le1$. With $\rho=1$ every wired port draws power even when no partner is present. The unused share leaves as waste. If the site cannot afford the complete move it skips the offer. A veto costs no packet. An idle rotor, a veto and the comparison itself have no running cost in the model. The moving site keeps the surplus of successful high payments after any purchases, exactly as before. That surplus is available to reproduction and cannot refill the tank.

The initial local settings generate the order of proposals. We still assume motion in physical time, fresh fuel at birth, ordered local actions and repeated opportunities at each site. The method removes the common income deadline. It does not derive an arrow of time.

## The two fuel distributions

Use $\rho=1$. Choose independent fair bits $u,v$ for the extra ten packets at sites 2 and 3. Exactly one of sites 0 and 1 gets an extra twenty. Site 1 gets it if $u\mathbin{\mathrm{xor}}v\mathbin{\mathrm{xor}}m=1$, where $m$ selects the rule for the allocation. Each row has probability one quarter under each law.

| $u,v$ | Even law, $m=0$ | Odd law, $m=1$ | Total |
|---|---|---|---:|
| 0,0 | 130, 110, 110, 110 | 110, 130, 110, 110 | 460 |
| 0,1 | 110, 130, 110, 120 | 130, 110, 110, 120 | 470 |
| 1,0 | 110, 130, 120, 110 | 130, 110, 120, 110 | 470 |
| 1,1 | 130, 110, 120, 120 | 110, 130, 120, 120 | 480 |

Given either $u$ or $v$ alone the site 1 bonus is fair. Its complement always goes to site 0. Thus every labelled pair of fuel amounts has the same distribution under the two laws. The triple at sites 1, 2 and 3 determines $m$ exactly. A pair plus the total is a richer observation than a pair alone. The checker and Lean compare the pair laws unconditionally.

The allocations require no net addition of fuel. One can implement the swap at sites 0 and 1 as a reversible conditional exchange given the two bits and $m$. This observation concerns the permutation of prepared resources. It does not account for routing the control bits or select the circuit.

## The competition

Sum after-purchase receipts over the 27 launches and the four equally weighted allocations. The common divisor 108 cancels. Interior returns appear in site order.

| Rules at 1, 2 | Even law | Odd law | Launches reaching a funded common count |
|---|---:|---:|---:|
| F, F | 3,344 and 576 | 3,344 and 576 | 0/108 |
| A, F | 3,344 and 576 | 3,344 and 576 | 0/108 |
| F, A | 43,528 and 26,580 | 43,672 and 26,700 | 60/108 |
| A, A | 27,916 and 16,144 | 28,048 and 16,264 | 60/108 |

The same 15 of the 27 phase arrangements mature in both successful rule pairs, regardless of the allocation. The fuel relationship changes how much work the groups finish after they coordinate. It does not change which initial configurations reach coordination.

For a general table denote FF and AF earnings by $(a,b)$, FA by $(c,d)$, and AA by $(g,h)$. Draw sellers independently with A frequency $p$. Draw the fuel law independently of the sellers. Pool all seller receipts as weights for faithful reproduction of the **rule**, then redraw fresh groups, fuel and starting phases. This is a deterministic infinite-population calculation. The endpoints earn but do not reproduce.

Write $D=(a+b)(1-p)+(c+d)p(1-p)+(g+h)p^2$. The A share next generation is given by $Dp'=(a+d)p(1-p)+(g+h)p^2$. Hence

$$
 D(p'-p)=p(1-p)\big[A(1-p)+Jp\big],\qquad
 A=d-b,\qquad J=g+h-c-b.
$$

Here the coefficient $A$ measures invasion of the change-permitting rule when rare. A negative $J$ means faithful copying can invade in turn. The within-group contribution to $D(p'-p)$ is $p(1-p)(d-c+a-b)/2$. It is negative under both allocations. This is an average within mixed groups, not a disadvantage in each separate role.

Let $t$ be the fraction of groups drawn from the odd law. Every individual and pairwise fuel distribution stays fixed throughout this mixture. The receipts give

$$
 A=26004+120t,\quad J=108t-44,\quad d-c+a-b=-14180-24t.
$$

For any interior initial frequency the outcomes are

| Odd fraction | Long-run A share |
|---|---:|
| $0$ | $591/592$ |
| $0<t<11/27$ | $(26004+120t)/(26048+12t)$ |
| $11/27\le t\le1$ | $1$ |

At the boundary $J=0$ the net advantage is still strictly positive for $0<p<1$. If $J\ge0$, monotone increase, continuity and the absence of an interior fixed point give convergence to one. If $J<0$, put $G=A-J=c+d-g-h$ and $z=A/G$. Then

$$
 p'-z=(p-z)\frac{W}{W+Gp(1-p)},\qquad W=(a+b)(1-p)+(g+h)p.
$$

The multiplier is positive and strictly below one. Iterates stay between the initial frequency and $z$, so the multiplier is uniformly below one there. Lean proves this contraction and convergence. The shared-count fraction in each fresh generation is $15p/27$. Its limiting difference between the two pure allocations is about 0.094 percentage points. The example distinguishes coexistence from fixation in the deterministic model. A finite population could lose such a rare type by chance.

## What if the allocation rule can also spread?

Give each unit of seller surplus one ticket carrying the seller’s own rule and its group’s allocation bit $m$. Draw from the two resulting marginal distributions independently to make the next generation. Each new group has one allocation bit and two independently drawn seller rules. This is free recombination. It uses the same receipts for both frequencies and adds no payment for coordination, parity or memory. Each group draws fresh fair bits $u,v$ and fresh ternary phases.

Write $D(p,t)$ for the mean seller receipts above. The advantage of odd over even at the same seller frequency is

$$
 D(p,1)-D(p,0)=264p(1-p)+252p^2=p(264-12p).
$$

The two terms come from FA and AA groups. Both allocation rules give identical earnings in the other two groups. Reweighting the allocation bit gives

$$
 D(p,t)(t'-t)=t(1-t)p(264-12p).
$$

For $t_0=1/2$ and $0<p_0\le1$, **both $p$ and $t$ converge to one**. In fact $t$ never decreases, so $J\ge10$ throughout. Also $3920\le D\le70372$. Both deficits $1-p$ and $1-t$ shrink by a factor at most $1-10p_0/70372$ at each generation. This conservative estimate gives convergence without assuming an eventual selection equilibrium. Lean checks the joint recurrence and this limit given the receipts. At $p_0=0$ neither trait changes and all groups lose their links.

Let $w$ be the bit giving the extra twenty packets to site 1. Initially $(w,u,v)$ is uniform on eight triples. Under the two rules $w=u\mathbin{\mathrm{xor}}v\mathbin{\mathrm{xor}}m$, so

$$
 \mathbb E[(-1)^{w+u+v}]=1-2t .
$$

This statistic goes from zero to $-1$. Each pair of these **three bits** remains uniform on four outcomes. The fourth site always gets the complement of $w$ and is therefore correlated with site 1 from the outset. All six labelled fuel-pair distributions and the total fuel distribution stay constant. These statements describe the newly assembled groups before work starts, not the distribution seen by sampling successful parents.

In the limit two freely varying bits remain per group. The third decision is determined by the other two. The payoff advantage therefore selects a specific relation while leaving all single-site and pair measurements unchanged. The advantage comes from how much work a coordinated group finishes. Conditional on the seller rules, both routing laws reach the same number of working paths. The effect disappears if $m$ is redrawn fairly every generation. An extra cost for the odd rule exceeding $p(264-12p)$ in the same table units would reverse its direct advantage. Neither the parity circuit nor its faithful transmission arises from the oscillators in this example.

## Why the final receipts do not need a common stopping time

The initial order matters. Replay the local drive only to the first time all contacts are empty or all are YY with active job balances. A cold YY tie can be served from either side, so the second condition really does require the balances. The 108 rule and phase combinations resolve within 579 offers. Across all sites the maximum startup bill is 52 packets at $\rho=0$ and 110 at $\rho=1$. Costs between those extremes are affine for each launch. No tank of at least 110 changes the startup sequence. The earlier rational enclosure of 900 offers is more than sufficient.

On a mature link exactly one endpoint is permitted. At mismatch the lagging end catches up. At a tie the two balances sum to $q-1$ while their obligations sum to $q$. Exactly one can lead. The next tie subtracts $k$ modulo $q$ from the left balance. Each active edge therefore has a cycle of $2q$ states. Its transition on that cycle is invertible. The shared count is the bounded separation of accepted local moves, not equal instantaneous phase. It lasts only as long as fuel permits.

Two different enabled sites cannot be adjacent. Nonadjacent moves touch disjoint contacts, tanks and receipts. Sales and price dials no longer affect these full paths. Both orders therefore reach exactly the same updated state. Every accepted move spends at least one packet. The resulting finite process has a unique terminal state including every seller’s receipts. Lean proves this implication from decrease and the local commutation property. The checker verifies the property on the $4\cdot6\cdot10=240$ mature contact states. A fair real drive eventually performs a permitted move whenever one remains. The terminal result does not require the motor or dial phases to repeat.

Increasing any mature tank can only increase or preserve each site's receipts. Replay the old accepted word and then finish. The original earnings remain and all extra payouts are nonnegative. This comparison concerns a fixed mature state. Startup changes at smaller budgets can invalidate it.

## A check for arbitrary common fuel budgets

A separate control gives all four sites the same integer tank $B$. At full idle cost and $B=110$, the pooled A share converges to $6156/6635$ from any interior start. At $B=116$ it goes to one. The complete boundary for $B\ge110$ is below. Coexistence requires an idle price **strictly above** the entry. At exact equality one last move remains affordable.

| $B$ | Critical idle price $\rho$ |
|---:|---:|
| 110 | $35/37$ |
| 111 | $71/74$ |
| 112 | $75/79$ |
| 113 | $76/79$ |
| 114 | $38/39$ |
| 115 | $77/78$ |
| 116 and above | No coexistence for $0\le\rho\le1$ |

For each launch let $c_i,f_i$ be the bills at the two extreme prices, and $d_i$ the degree. The mature move limit at site $i$ is

$$
 m_i=\left\lfloor\frac{B-c_i-\rho(f_i-c_i)}{d_i}\right\rfloor .
$$

The checker sweeps all price breakpoints including the isolated zero-price case. The table at a breakpoint agrees with the interval immediately to its left. A simultaneous drop at several sites is applied together. The previous common deadline plays no role.

To extend the finite sweep, adjacent counts can differ by at most two from a mature start, because each moves once per completed return to a tie, with at most one unmatched lead at each end of the word. A leaf with two more possible moves than its neighbour never limits the result. At $B\ge164$ each leaf has at least $B-80\ge B/2+2$ moves, while either interior site has at most $B/2$.

For each mature contact state the checker runs with 30 moves available per site. All four finish those moves, the contact state returns and earnings are $(180,420,336,144)$. Each of the three edges pays its high mover 12. The number of right leads is respectively 15, 10 and 12. Starting with 60 extra packets at every site, one can run this block first. Each interior site has now spent the extra 60, and the leaves’ remaining extra 30 cannot bind. Order independence allows this accounting even if the actual rotor drive interleaves the moves differently.

Thus from $B$ to $B+60$ for $B\ge164$, each successful rule pair adds $(6300,5040)$ to its seller totals over 15 successful starts. Failed paths earn no more. Both $A$ and $J$ increase by 5040 and the within-group coefficient $d-c+a-b$ decreases by 1260. The sweep of $110\le B\le223$ covers every initial case and a complete repeating set of increments. It has 84,132 fuel and price cases. The first coefficient stays positive and the within-group coefficient stays negative throughout.

**Control on what counts as success.** With free vacancies the leaf startup bound is 23, so the same repeat works from $B=52$. Separate role inheritance selects F at site 1 and A at site 2 because $c>g$ and $d,h>b$ throughout. Pooling selects AA in the limit. FA pays the sellers more except at $B=63,87,99$ and their repeats every 60. Yet AA pays **all four sites combined** more at every such budget $B\ge52$. The earlier common-deadline advantage of specialisation cannot be carried over as a universal efficiency claim. The absolute earnings difference repeats while total earnings grow, so the relative difference vanishes.

## Reproduction and limits

Run `python3 -B kit_tanks.py` beside `kit_drive.py` from commit `a382d204180b3f3e9a38524fd0b4ad0ed8f92683`. The checker compares 756 funded rotor trajectories at selected budgets and prices and all 864 trajectories for the two allocation laws against the order-independent calculation. It also tests the cold-tie obstruction, the mature cycles and every price interval used above. No random sampling is involved.

Run `lake env lean -j1 -DwarningAsError=true /path/to/KitTanks.lean` with Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 27 Lean theorems include terminal uniqueness and monotonicity under their stated conditions, permission at a tie, the repeat arithmetic, the selection decomposition, interior convergence, the two fuel laws’ pair and total comparisons, the triple distinction, the mixture threshold and the joint selection limit given the earnings. Python also recomputes the two marginal frequencies directly from weighted tickets at 1,089 rational frequency pairs. The contact graph, bills, earnings and finite price sweep use Python. Linking the local mechanics to the abstract lemmas and extending the sweep use the arguments above.

The possible allocation rules, initial drive settings, resources, copying rules and reproductive weights remain inputs. The invertible funded rotation does not make the whole process closed or reversible. Vacancies, purchases, spent packets and reproduction require a physical account of their histories. The missing step is a local physical process that originates and transmits the allocation rule without a supplied group bit.
