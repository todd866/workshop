# Can a clock lineage survive when it usually loses its copying rule?

[Lean](KitHeredity.lean) · [Exact checks](kit_heredity.py) · [Operating accounts](KIT_DESCENT.md) · Fluid and quantum histories

Two families compete for one vacant site. One keeps the local order of the jobs that paid for its offspring. The other shuffles that order. They have the same resources, job frequencies and shared clock. When they must produce a self-financing descendant **one to three generations** away, shuffling wins slightly more often. At **four to six generations**, preserving order wins. Forbidding the same receipt from being read twice moves the first win to generation six.

A child retains the parent's timing mark with probability only $1/27$. When every mark is scrambled, shuffling wins all six comparisons. There is no payoff for synchronising. Both families already have the capacity to form a shared clock.

## What a child receives

Use the [two paid offers](KIT_DESCENT.md) of a mixed group AB or BA. A and B are two different loads on local oscillators. The first account has 34 A and 33 B receipts, the next 37 A and 35 B. Order depends on which load takes the first physical port. At the specified initial charges AB and BA can each fund both offers. AA and BB cannot fund even one. Count a mixed child as viable. An unsuccessful line can keep moving after it stops reproducing.

Each founder has a fair orientation and a uniform relative phase $u\in[0,1)$. Pick a uniform starting receipt on a cyclic account of length $N$. Read its job label and the label $\lfloor Nu\rfloor$ places ahead to fill the child's two jobs. Use the **same** mark and independent starts on the two accounts. If both reads request the same label, pay from two different receipts of that type. There are enough of each. The other family independently shuffles each account before applying the same rule. In either family each position samples exactly the account's empirical job frequencies, even conditional on $u$.

A mixed child has a fair orientation conditional on its parent, mark and success. At any fixed offset the number of AB pairs equals that of BA pairs by counting A at each end and subtracting AA. Separate random starts and accounts give independent offers conditional on parent orientation and mark.

### Where $1/27$ enters

Use the [three contacts](KIT_FRONT.md) for the bridge to the child centre, followed by two attachments to that centre. Supply fresh independent uniform ternary markers conditional on the incumbent, jobs and mark. No refitting is needed precisely when all three match the incumbent, with probability $(1/3)^3$. Any incumbent label works. Failed fits use the same funded retries in both families.

A separate physical assumption links this event to copying. Add the parent's relative phase into a prepared zero difference modulo one. At each refit add a fresh uniform phase slip. Keep the source, slips and refit history. Each addition is invertible with that information retained. One slip makes the child mark uniform independently of its parent. Adding to an already uniform receiver without preparing a zero would lose the correlation even with no slip. The contact law alone does not imply this noise or supply the blank.

Thus with probability $r=1/27$ the child keeps the mark and otherwise draws afresh. A separate random switch with the same probability works equally well. Every uninterrupted chain of faithful copies dies out almost surely since the expected number at depth $h$ is at most $(2r)^h$. The family policy of preserving or shuffling order stays fixed.

## One site, two contenders

Give each founder a disjoint candidate tree of equal maximum size and the same installation prices. The prize is one additional vacant site. Qualify by producing at least one mixed descendant at depth $h$. Wait for both finite trials without a common deadline. Award the site to the sole qualifier, split a tie by a fair coin and leave it vacant if neither qualifies. For independent qualification probabilities $x,y$, the difference in chances of taking the site is $x(1-y/2)-y(1-x/2)=x-y$.

| Depth | In order | Shuffled | Advantage in order |
|---:|---:|---:|---:|
| 1 | 0.746011083 | 0.746233738 | −0.000222655 |
| 2 | 0.604923884 | 0.605069173 | −0.000145288 |
| 3 | 0.512263936 | 0.512264847 | −0.000000911 |
| 4 | 0.445896255 | 0.445748249 | +0.000148006 |
| 5 | 0.395672117 | 0.395386207 | +0.000285910 |
| 6 | 0.356172553 | 0.355762925 | +0.000409628 |

These are exact comparisons of probabilities, displayed rounded. The effects are small. The six comparisons do not settle all later depths. The contest imposes the depth requirement. Crowding and unequal exploration costs could change the result.

## Which information matters?

Divide the mark circle by the breakpoints of the two floors. There are 138 cells with probabilities $w_i$ equal to their lengths. The same calculation uses 4,824 equally spaced labels, so the mechanism needs no infinitely precise readout. For each cell and parent orientation let $p,q$ be the two chances of a mixed child. Put

$$m_i=\mathbb E_{\rm orientation}(p+q),\qquad c_i=\mathbb E_{\rm orientation}(pq),\qquad g_i(z)=m_i z-c_i z^2.$$

Average the product for the **same** orientation. Let $s_{n,i}$ be the probability of a viable descendant at depth $n$ from cell $i$, averaged over orientations. Write $S_n=\sum_i w_i s_{n,i}$. Then

$$s_{0,i}=1,\qquad s_{n+1,i}=g_i\big(r s_{n,i}+(1-r)S_n\big).$$

This counts success of at least one of the two offers. The initial mean number of mixed children is independent of ordering because a uniform offset together with a uniform start samples two independent positions.

$$\mu=\sum_i w_i m_i=\frac{2\cdot34\cdot33}{67^2}+\frac{2\cdot37\cdot35}{72^2}=\frac{11629703}{11635488}<1.$$

With no transfer, $S_{n+1}\le\mu S_n$ and both families die out. With transfer, the normalised expected counts of viable children in cell $i$ are $w_i(1-r+r m_i/\mu)$. Their mean reproductive output is $\mu+r\,\mathrm{Var}_w(m)/\mu$. Variation between timing marks benefits descendants even when neither job becomes more common at either draw.

## Survival at arbitrary depth

Write $E$ for the weighted average over cells. For $0<r<1/2$ define

$$F(r)=(1-r)E\left[\frac{m}{1-rm}\right],\qquad
(1-r)(F(r)-1)=\mu-1+r E\left[\frac{(m-1)^2}{1-rm}\right].$$

For the tables here the chance of reaching all depths is positive exactly when $F>1$. The right side of the identity increases strictly with $r$ because some $m_i\ne1$. A striking control is that **any** fixed account orders with these counts suffice at $1/27$ under the same fair-orientation law. For $u<1/72$ both offsets vanish. That sterile set contributes at least $r/72$ to the correction, and $\mu-1+1/1944>0$. Survival alone therefore cannot establish the benefit of preserving order.

For a direct proof put $L_i=m_i/(1-rm_i)$. Below threshold the nonnegative quantity $V_n=E[s_n/(1-rm)]$ drops by at least $(1-F)S_n$ per generation. Above threshold for $r\le1/3$, $0\le L_i\le6$ and $t=(F-1)/36>0$. The vector $t L$ lies below one and one step sends it to at least itself. In fact $h_i=r L_i+F\le6$, $m_i h_i=L_i+m_i(F-1)$ and $c_i t h_i^2\le m_i(F-1)$. Each $g_i$ is increasing on $[0,1]$ since $2c_i\le m_i$. Induction gives $S_n\ge t E[L]>0$ for every $n$. These are the two Lean bounds.

For the exact probability including the threshold case, iteration from one decreases to the greatest fixed point. The events of reaching successive depths are nested. Their limiting probability is $S$. Set $z_i=r s_i+(1-r)S$ and $a_i=1-rm_i>0$. At a positive fixed point $a_i z_i+r c_i z_i^2=(1-r)S$, and $E[z]=S$ gives

$$1=E\left[\frac{2(1-r)}{a_i+\sqrt{a_i^2+4r c_i(1-r)S}}\right].$$

Conversely the nonnegative root for each $z_i$ lies in $[0,1]$ when $S\in[0,1]$, since $g_i(1)\le1$. A positive solution of the displayed equation gives a fixed point via $s_i=g_i(z_i)$. The right side decreases strictly because some $c_i>0$. At zero it equals $1+r(F-1)$ and at one it is at most one. This proves the threshold including extinction at equality.

| Rule | Critical transfer | Survival at $r=1/27$ |
|---|---:|---:|
| In order | 1.16116% | 0.437638% |
| Shuffled | 3.46494% | 0.013517% |

Both outcomes are rare. At $r=1/81$ only the ordered family survives with positive probability (about 0.01248%). At $1/243$ neither does.

## Forbid repeated reads

Use $1+\lfloor(N-1)u\rfloor$ instead. This gives 136 cells and the same one-position frequencies. The first five contests favour shuffling. At depth six the ordered family qualifies with probability 0.377716994 against 0.377589905. Now the mean $173669/171252$ exceeds one even without mark transfer, so both can survive.

Under independent loss of each offer with probability $\ell$, replace $m,c$ by $(1-\ell)m,(1-\ell)^2c$. At $r=1/27$ the critical losses are 1.49871% in order and 1.39173% shuffled. For example at 1.45% loss only the ordered family has a positive survival probability. This separation survives the removal of repeated reads.

## Scope and reproduction

The fluid and quantum examples ask what can be predicted from a series of observations with matching individual distributions. Here two matching job marginals allow different chances of winning a site. These are separate mathematical constructions. This argument does not identify fluid phase choices with heritable marks, generate them from a singularity or derive a clock from a timeless state.

The model supplies local rotations, input packets, fresh neighbours, marker preparation, slip noise, sampling and a test of reproductive depth. The charges pay for transmission and installation. This comparison does not price the hardware for indexing or shuffling. Occupying a positive fraction of a growing frontier, spontaneous discovery of the policy and its spread in a crowded population remain open.

Run `python3 -B kit_heredity.py` beside [kit_descent.py](kit_descent.py) with Python 3.10+. The checks rebuild the accounts, enumerate offsets, compare six depths with rational arithmetic and bound the roots using integer square roots. Run `lean -j1 -DwarningAsError=true KitHeredity.lean` in Lean 4.36.0 with mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 16 Lean results include the score identity, the positive bound for three contacts given the mean and sterile mass, the potential drop below threshold and the lottery identity. The transition law, equality case and probability interpretation are written arguments. The numerical bounds and contest reversals use Python.
