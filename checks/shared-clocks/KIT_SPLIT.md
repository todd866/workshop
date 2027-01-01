# Can an unused response decide what a shared signal comes to mean?

[Lean](KitSplit.lean) · [Exact certificate](kit_split.py) · [Joint inheritance](KIT_ROUTING.md) · [Rotor dynamics](KIT_DRIVE.md)

Two populations begin with exactly the same activity. Nobody sends a pulse. Every supply pair gets the same fuel allocation in both populations. All phase starts, movements and earnings match. Only one inherited bit differs. It specifies what a short receiver would do **if it heard a pulse**.

**That unused response selects opposite meanings for the first communication system.** At prices one to four a population starting with every bit off comes to signal shortage. Starting with the single unused bit on, the pulse comes to mean abundance. Both conventions implement the same rule for who gets fuel. At price four both sites earn strictly more in the population that signals abundance.

The arithmetic describes selection among supplied local gates. No seller gets a reward for agreement. The cost falls on the sender and each side transmits its own decisions in proportion to its own surplus. The following comparison with [joint controller inheritance](KIT_ROUTING.md) uses the all-off start in both columns.

| Cost in fuel packets | Joint controller | Separate local inheritance |
|---|---|---|
| 1–2 | Pulse when well supplied | Pulse when short. The population does more shared work than any silent policy under the same seller sampling. |
| 3–4 | Pulse when well supplied | Pulse when short. The population earns less in total than a particular silent policy. |
| 5–6 | Pulse when well supplied | Silence, even though a signal could improve joint earnings. |
| 7–10 | Silence | Silence |

The entries describe high population shares under the stated rules. For separate inheritance, at prices 1–4 the shortage convention exceeds 98% from generation 160,250 onward. At prices 5–10 more than 99.98% of senders are silent on both inputs from generation 250 onward. These are conservative sufficient times for an infinite population. No convergence to a pure state is claimed.

## Why the less profitable convention can win

Each seller has an independent fair supply bit. A one means fifty extra packets. Site 2 sees its bit $v$ and may pay $k$ to send a pulse $m=s(v)$. Site 1 sees only $u,m$ and takes a twenty-packet bundle if $w=r(u,m)=1$. Otherwise it stays at site 2. The four fuel stores then contain

$$
(200,120+50u+20w,120+50v+20(1-w)-km,200).
$$

Write the six bits as $s(0),s(1),r(0,0),r(0,1),r(1,0),r(1,1)$. Word 20 (`010100`) sends when well supplied, and site 1 takes only when short and hearing a pulse. Word 40 (`101000`) sends when short, and site 1 takes only when short and hearing silence. Both choose $w=(1-u)v$. They spend the same **number** of pulses on average, but draw their cost from different tanks.

Use F for faithful gate copying and A for permission to change a copy in the designated price sector. The following are the individual surpluses summed over the four supply pairs and 27 phase starts when both sellers have A and a pulse costs four.

| Rule | Site 1, receiver | Site 2, sender | Total |
|---|---:|---:|---:|
| Silent, always leave bundle at site 2 | 43,312 | 28,612 | 71,924 |
| Signal abundance (20) | 43,732 | 28,696 | 72,428 |
| Signal shortage (40) | 43,324 | 28,480 | 71,804 |

**Both would gain by changing conventions together.** Starting at 40, any different receiver rule loses the receiver at least 852 if the sender stays put. Any different sender rule loses the sender at least 48 if the receiver stays put. Both codes are strict Nash equilibria in this AA game. The same is true at cost two. At costs six, eight and ten no pure equilibrium has a nonconstant sender. This comparison exhausts 4 sender rules and 16 receiver rules. It says nothing about mixed equilibria.

Why does a population starting from silence take the inferior route? With a silent sender in AA, a short receiver earns 36 more by taking the bundle on silence. With that change alone in place, adding a pulse when short pays the sender an extra 480 at price two or 48 at price four. Before the change it loses money. A pulse when well supplied remains costly on this path. The proof below bounds the entire changing population, including simultaneous mutations.

At price six, starting from silent word 4, switching to 20 gives the receiver 192 more and costs the sender 36. Joint receipts rise by 156. The gains accrue to the wrong party to sustain this signal under local selection.

## Population and resource accounting

Use the [four-site rotor, offers and gates](KIT_DRIVE.md) and the [existing receipt tables](KitRouting.lean) without changing any within-lifetime dynamics. The earlier [replay](kit_routing.py) checked these rows against individual offers. Each accepted seller move needs two packets, so an odd price gives the same outcomes as the next even price. All starts here have at least 110 packets per site. FA and AA activate the full path on the same 15 of 27 phase arrangements. FF and AF never do. Communication affects subsequent endurance. At fixed A frequency $p$ the activation probability is still $15p/27$.

The two F/A bits are drawn independently from the same pool with frequency $p$. For the controller draw all six bits independently with frequencies $y,z,a,b,c,d$ in the order above. Thus even within a single site the entries of its truth table are freely reassorted. The controller entries, seller draws, phase arrangement and fuel cues are independent at birth. Initially $p=y=z=a=b=c=d=0$.

Each seller contributes its own surplus to a common pool carrying its A or F bit. For each controller entry, only its owner's surplus weights copies of that bit. Reproduction is proportional within each pool. After selection, each marginal flips with probability $10^{-9}\le\mu\le10^{-8}$. Recombine independently at the next birth. Compared with joint inheritance this changes both who earns controller copies and how the entries travel together. The old mutation law allowed one flip per ticket. Only the per-bit marginal matters after complete reassortment. At zero mutation the all-zero start stays there.

Write the FF and AF receipts as $(3344,576)$, FA as $(C_1,C_2)$ and AA as $(H_1,H_2)$. Drop the common divisor 108 and average the entries over controllers. Set $C=C_1+C_2$, $H=H_1+H_2$. The [pooled seller calculation](KIT_ROUTING.md#from-silence-to-a-population-result) gives total ticket weight $D=3920(1-p)+Cp(1-p)+Hp^2$. Before mutation the A share increases by

$$
p(1-p)\frac{(C_2-576)(1-p)+(H-C_1-576)p}{D}.
$$

Every policy at each effective price has $C_2-576\ge31000$, $H-C_1-576\ge6900$, and $C_2+2768-C_1<0$. Thus the within-pair Price term $p(1-p)(C_2+2768-C_1)/2$ is negative in the interior even as A gains share. The between-pair term outweighs it.

### By generation 250

Use $D\le\min(95000,3920+95000p)$. From $p_1=\mu$ up to 0.1, the selected fraction is at least double. From 0.1 to 0.5 it is at least $1.1p$. Both bounds survive mutation since the mutation map is increasing and raises fractions below one half, and the pre-mutation bound in the second range is at least $1.15p$. From 0.5 to 0.999 the gap $1-p$ contracts by a factor at most 0.965 even after mutation, since $0.5(6900)/95000-10^{-8}/0.001>0.035$. A crossed threshold stays crossed by the increasing lower bound $p+p(1-p)/16-10^{-8}$ at all three thresholds. Allow 27 doublings, 18 factors of 1.1 and 180 contractions. Including the first mutation this takes at most 226 updates. In particular $p\ge0.999$ from generation 250.

### The six local decisions

For any one bit at frequency $q$, let $\Delta C,\Delta H$ be the changes in its **owner's** FA and AA scores on forcing the bit to one instead of zero. Average the other five independently. Set
$G=(1-p)\Delta C+p\Delta H$. The owner's mean income $W$ is $(1-p)W_0+p((1-p)C_i+pH_i)$, with $W_0=3344$ or $576$ according to site. The conditional difference in income is $pG$. Hence

$$
\beta=pG/W,\qquad q'=\mu+(1-2\mu)\left(q+\beta q(1-q)\right).
$$

This formula also works at zero and one. Before mutation the expression in parentheses is a probability, so each next bit has frequency at least $10^{-9}$. For the receiver $36000p\le W\le60000$. For the sender $22900p\le W\le40000$. At $p=0$ take $\beta=0$ directly.

Each payoff difference is affine in the other five frequencies. The certificate reconstructs the affine form from zero and singletons and checks all 64 Boolean inputs. Expectations therefore agree with evaluation at the marginal frequencies. In each box, fix either endpoint of $p$ and choose the endpoint of each frequency by the sign of its coefficient. Since $G$ is affine in $p$ at fixed frequencies this also covers the interior.

Let $R=0.0001$, $S=0.005$, $T=0.999$.

* **Start.** While all frequencies except $a$ are at most $R$, each of those five has $\beta\le1/47$, uniformly over $a,p$. Their maximum after $n$ rounds is at most $47\cdot10^{-8}[(48/47)^n-1]$. At generation 250 this is still below $R$, so induction validates the whole initial interval.
* **High price.** At $p\ge T$ and $y,z,c\le R$, for every $a,b,d$ we have $G_y,G_z\le-30$ and $G_c\le-40$. Thus each of $y,z,c$ has $\beta\le-1/2000$. They remain at most $R$. The probability that both sender entries are off is at least $(1-R)^2>0.9998$. No claim about every receiver entry is required for silence.
* **Low price.** At $p\ge T$, $z,c\le R$ and $b,d\le S$, we have $G_z\le-90$, $G_c\le-800$, $G_a\ge35$, $G_b\le0.09$, $G_d\le0$. When $a\ge T$ also $G_y\ge30$. When $a,y\ge T$ both $G_b,G_d\le-40$. The two frequencies $z,c$ therefore remain at most $R$. While $b,d\le S$, their increase is at most $3\cdot10^{-8}$ per birth since $\beta\le1/400000$. Over the next 160,000 updates they stay at most $R+0.0048<S$.

Whenever $\beta\le-1/2000$, the upper map $q-q(1-q)/2000+10^{-8}$ is increasing and preserves either cap $R,S$. For a favoured bit with $\beta\ge1/1800$, the lower map $(1-2\cdot10^{-8})(q+q(1-q)/1800)$ is increasing. Below $T$ this gives $q'\ge q+q(1-q)/2000$ and above $T$ it preserves the floor. Until hitting $T$, the odds multiply by at least $1+1/2000$ per update. They at least double every 2,000 updates. Forty such blocks suffice since $2^{40}10^{-9}>999$.

Use the first 80,000 updates after generation 250 for $a$ and the next 80,000 for $y$. Then $b,d$ also have $\beta\le-1/2000$. The whole region stays invariant and word 40 has probability at least $T^2(1-R)^2(1-S)^2>0.98$.

## Starting from an unused alternative

Change only $b=r(0,1)$ from zero to one in the founders. These are words 0 and 4. In both $m=w=0$ on all four supply pairs. At prices one through four **word 20 exceeds 99% by generation 85,250 and stays there**. This is a second basin under the same separate inheritance rule. The founders carry different responses to a counterfactual input. The two complete states are distinct.

Here are the bounds used to reach the second region. For $1-b$ replace $\beta_b$ by $-\beta_b$ in the same update.

1. For 250 steps control $y,c,d,1-b$ by $R$ using the same $1/47$ bound, now with $a\le S$ and arbitrary $z$. Here $G_z\ge0$, so $z_{250}\ge250\cdot10^{-9}(1-2\cdot10^{-8})^{250}>2.4\cdot10^{-7}$. The FA and AA differences for $a$ are at most 2796 and 37. To bound $a$ more closely use the recursion below.
2. For the next 5,000 steps use $J=0.0005$ as the cap on $y,c,d,1-b$ and keep $a\le S$. The four small directions have $\beta\le1/50000$. Thus each stays below $R+5000(10^{-8}+J/50000)<J$. Since $\beta_a\le0.0011$, even $(5\cdot10^{-6}+10^{-8}/0.0011)(1.0011)^{5000}<S$ bounds $a$. Throughout this box $G_z\ge80$ and $W_2\le29000$. Thus $\beta_z\ge0.0027$. Below 0.05, $z$ grows by at least a factor of 1.0025 per step. The same increasing lower map preserves 0.05 and $2.4\cdot10^{-7}(1.0025)^{5000}>0.05$.
3. Once $z\ge0.05$, the four small directions have $\beta\le-1/2500$ and $\beta_a\le-1/10000$. These preserve $J,S$ respectively even after mutation. The bound $\beta_z\ge0.0027$ still holds. The same 80,000-step argument gives $z\ge T$ permanently. Word 20 then has probability at least $T(1-J)^4(1-S)>0.99$.

For step 1 bound $p$ below by $P$ and $a$ above by $A$. Start both at zero. With $\epsilon=10^{-8}$ update simultaneously, rounding $P'$ down and $A'$ up to multiples of $10^{-15}$.

$$
P'=(1-2\epsilon)\left(P+\frac{6900P(1-P)}{3920+95000P}\right)+10^{-9},
\qquad
A'=A\left(1+\frac{2796(1-P)+37P}{36000}\right)+\epsilon .
$$

The map inside the parentheses for $P$ has derivative at least $1-6900/95000>0$. The multiplier for $A$ decreases with $P$. The exact rational check gives $A\le0.000004387825232$ through step 250, closing the simultaneous induction. The other bounds in steps 1–3 use the same affine endpoint method as before.

## Comparing the populations

All following expectations are multiplied by 108 to use the original receipt units.

**Both roles gain at price four.** Even allowing the two populations to have different $p\ge T$, the receiver in the abundance population earns over 170 more than its counterpart and the sender over 55 more, from generation 160,250 onward. For each role take its AA income at words 20 and 40 as $g,h$. Word 20 maximises that role's AA income among all 64 policies at this price. Use AA floor $l$ and FA ceiling $u$ from the table bounds. The abundance population earns at least $T^2(0.99g+0.01l)$ by discarding the other matches. The shortage population earns at most $0.001(W_0+u)+0.98h+0.02g$. Subtraction gives the stated margins. They compare the same role in two independently evolving populations. Neither population has been shown to invade the other in a mixed habitat.

**A silent benchmark.** Replace every controller in the shortage population by word 0 at the same seller frequency. Its AA gain is at least $71924-0.98(71804)-0.02(72428)=107.52$. In FA the loss is at most 14,000 since every FA total lies in $[81000,95000]$. FF and AF are unchanged. The total improvement therefore exceeds $T^2(107.52)-14>93$. This is an intervention, not an equilibrium claim.

**Work at price two.** Count the minimum number of moves across sites after full activation, zero on failure. Word 40 completes 2,091 such rounds in AA and every word completes at least 1,741. Discarding FA work still gives at least $T^2(0.98(2091)+0.02(1741))>2079$ rounds. Every silent mixture at any common seller frequency completes at most $2794p(1-p)+2054p^2\le2054$. If the two roles can specialise instead, silent FA with word 8 earns 2,794 rounds and defeats this comparison.

## Scope and reproduction

A shared count already has an operational meaning in the [drive model](KIT_DRIVE.md). The pulse is a one-time fuel decision at birth. It neither starts the count nor sets its pace. A receiver can use silence here because a prepared encounter defines the opportunity to send. Detecting silence without such an opportunity is a different problem.

The supplies, roles, asymmetric channel, gate repertoire, free reassortment, prepared blank registers, mutation range and population renewal are supplied. Local reversible logic does not make reproduction reversible. The two starts show history dependence without assuming that one convention always maximises group income. We still lack a derivation of the channel and renewal from a closed reversible substrate.

Run `python3 -B kit_split.py` with Python 3.10+ beside [KitRouting.lean](KitRouting.lean) at blob `485df45c5cb6b4af428ba42bbbe38d6c3b883da3`. The certificate checks 320 price-policy cases, 3,840 affine differences, the selection boxes, outward rounding and 20 direct marginal comparisons with exact rational arithmetic. Its inputs are the [earlier physical replay](KIT_ROUTING.md#reproduce) at `aea30d3665bbbe460bef956e15ba6b76dded288e`. No new rotor simulation is counted.

Run `lake env lean -j1 -DwarningAsError=true /path/to/KitSplit.lean` with Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 28 lemmas include local ticket balance, early growth, the two successive favourable sweeps, the invariant regions, controller shares and income bounds. See `split_selection`, `alternate_selection`, `quiet` and `both_gain` in namespace `KitSplit`. The passage from physical scores to the region hypotheses, the seller rise, and the first 5,250 updates of the unused-response case combine written arguments with Python certificates. Lean does not execute that bridge.
