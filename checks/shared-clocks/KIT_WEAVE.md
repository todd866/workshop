# Can a pair recruit a third oscillator without imposing a common pace?

[Lean lemmas](KitWeave.lean) · [Reproducible checks](kit_weave.py) · [Two unlike partners](KIT_FLEX.md) · [Acquiring a compatible contact](KIT_REGISTER.md)

Consider a working pair and an independent third member. Let them compete against two arrangements that admit the newcomer. One requires everybody to stay within one transfer of each other. The other lets anyone move arbitrarily far ahead. The only return is net delivery of packets, less a charge for maintaining contacts.

**The best arrangement changes twice as the available stock grows.** In this model, early on it pays to keep the outsider independent, then to impose a tight common pace, then to let the three keep a common count with flexible timing. At long budgets both incumbents lose privately by accepting the third member, even while the group wins. A share of the recruit's gain is enough to change both votes.

| Budget per member | Highest expected group return | Second | Third |
|---:|---|---|---|
| 1–2 | Pair and outsider | Strict trio | Flexible trio |
| 3–15 | Strict trio | Pair and outsider | Flexible trio |
| 16–19 | Strict trio | Flexible trio | Pair and outsider |
| 20–46 | Flexible trio | Strict trio | Pair and outsider |
| 47 and above | Flexible trio | Pair and outsider | Strict trio |

The table uses one contact price, $c=3/28$ per partner per budget unit. The split at 20 is a comparison between the two trios and is independent of their common contact price. The other splits depend on it. The proof combines rational interval calculations through 1,000 with analytical estimates valid from 1,000 onward. The specific numbers are properties of this example.

## What the devices can do

Give each member two packet stacks. A forward move transfers one top input packet to output, and a backward move does the reverse. Input packets have one possible label, output packets two. Each compatible pair of occupied output slots at the same depth has two possible joint labels. All labels have equal energy. An advance chooses the new labels. A retraction breaks the corresponding contacts. The full labelled graph permits every edge in reverse, including reinstating the old labels. For a fixed population each site starts with $M$ packets on each side. Use $M>nm$ for a group of size $n$ given $nm$ actual transfers. No boundary affects that comparison. A connected group here has a contact between **every pair**.

Write $x_i$ for net output at site $i$, starting from zero. With $h_i$ the number of strictly higher partners, the counts of microscopic neighbours in the two directions are

$$u_i=2\cdot2^{h_i},\qquad d_i=1.$$

Each higher neighbour has already occupied the slot being filled. This supplies one extra binary choice. The site can inspect that slot at each contact. It need not know its rank. At equal levels nothing is completed by advancing alone. The strict alternative discards every edge that would take the range above one. The flexible alternative retains them all. The pair in the baseline is flexible.

Each transfer turns a local rotor by $\omega_i$ or $-\omega_i$. Frequencies per move and initial phases can differ. At unit weights sample a uniform microscopic neighbour. More generally weight edges reciprocally in $[1-e,1+e]$, with no modulation for a singleton. For example on a move at $i$ use

$$1+\frac{e}{n-1}\sum_{j\ne i}\cos(\phi_i-\phi_j)$$

at the endpoint just before the forward move, also on reversal. A different choice is to sum only over completed contacts, retaining the same denominator. Thus phases can change future transition probabilities. Use exchangeable assignments of the phase hardware to members for the individual comparisons, for example a random permutation of different turns and independent uniform initial angles. At unit weights no such averaging is needed.

The weighted random walk is reversible with respect to weighted degree on finite labelled components. A sampled move is stochastic. We supply prepared stocks and an undirected interaction graph. The count of transfers is an external resource allowance. No member consults it to act. Net motion would vanish for a finite closed graph at equilibrium. Taking larger budgets here also supplies larger stacks. This comparison does not charge for wall time, rejected attempts, or the memory occupied by every joint label separately.

## Why the flexible group develops a usable count

Fix finite $n\ge2$. Write $V=\sum_i(x_i-\bar x)^2$. Let $b_i$ denote the weight of all forward edges at $i$ less the weight of its backward edge, with $Z$ the sum of all edge weights. A one-move expansion gives

$$
 \mathbb E[\Delta V\mid x,\text{labels and phases}]
 =1-1/n+\frac{2}{nZ}\sum_{i<j}(x_i-x_j)(b_i-b_j).
$$

If $x_i<x_j$, then $u_i\ge2u_j$ and $u_j\ge2$. Hence $b_i-b_j\ge (1-3e)u_j-2e\ge1$ for $e\le10^{-6}$. Tied pairs contribute zero. This yields a restoring drift even if one conditions on all the previous steps. In particular $Z\le n(2^n+1)(1+e)$ and $\sum_{i<j}|x_i-x_j|\ge\sqrt{nV}$. For $R=\sqrt V>0$, concavity gives $\mathbb E[\Delta R]\le\mathbb E[\Delta V]/(2R)$ conditionally. This is bounded above by a fixed negative number outside a sufficiently large ball. Also $|\Delta R|\le1$ by the triangle inequality on centred vectors.

Consequently $\sup_j\mathbb E\exp(\theta R_j)<\infty$ for some $\theta>0$ from each fixed start. Indeed, if the negative drift magnitude is at least $d$ outside the ball, use $e^{\theta v}\le1+\theta v+\theta^2 e^\theta/2$ for $|v|\le1$. Choose $\theta$ small enough to get contraction by $1-\theta d/2$ outside and add a fixed bound inside. Iterate. Thus at each fixed transfer the probability of a large discrepancy decays exponentially, uniformly in the transfer number. This does not assert a single finite lead bound for an entire infinite path.

Net output has uniformly positive conditional drift because the forward to backward weight ratio is at least $2(1-e)/(1+e)$. Bounded centred increments give sublinear fluctuations almost surely by the bounded martingale difference inequality. The exponential estimate and summability give $R_j/j\to0$ almost surely. In the unbounded interior model every site therefore advances at least linearly in the long run. The same drift calculation allows arbitrary finite initial height discrepancies.

A site can use a slot as a milestone when the last of its contacts at that depth is completed. The greatest currently filled depth common to all is the minimum height, up to the starting offset. It can retreat. A one-way record of first crossings requires a latch or a persistent observer. Different rotor angles need never agree at these crossings. Given the counts, offsets are recovered by subtracting the signed turns. For example independent uniform offsets remain independent even conditional on the height path at unit weights. The model preserves $n$ private phase coordinates while aligning one count. At nonzero modulation the path can carry information about those phases.

## Turning the transfer rules into returns

Let $S$ denote the expected sum of net outputs after $N$ transfers, with $H$ the sum over the preceding $N$ rows of the expected reciprocal **unweighted** row size. Use unit weights first. The three scores $p,t,h$ are $S/N$ for a flexible pair, a flexible trio and a strict trio, with $N=2m,3m,3m$ respectively. By exchangeability these are also expected member receipts divided by $m$. A singleton earns $1/3$ before charges.

For the pair put $G=\mathbb E|x_1-x_2|$ at the end. The unnormalised drift of the sum of outputs plus one quarter of the absolute gap is $7/2$ both at and off a tie. Thus $S=N-4H$, $S+G/4=(7/2)H$ and

$$15S=7N-2G.$$

For a flexible trio put $F=9\sum_i x_i+6\max_i x_i-4\min_i x_i$. Here are the sums of increments over all microscopic neighbours, before dividing by the row size.

| Heights | Forward edges | Sum drift | Maximum drift | Minimum drift | Drift of $F$ |
|---|---:|---:|---:|---:|---:|
| All differ | 14 | 11 | 1 | 7 | 77 |
| Two tied above | 12 | 9 | 4 | 7 | 77 |
| Two tied below | 10 | 7 | 1 | −2 | 77 |
| All equal | 6 | 3 | 6 | −3 | 75 |

Let $I$ indicate a full tie. Its unnormalised drift is $-9$ at a tie and at most 8 elsewhere. Only one site could restore a tie by one move. Thus $17F-2I$ has unnormalised drift at least 1,293. Put $D=\mathbb E[6(\max x-\bar x)+4(\bar x-\min x)]$ at the end. We have $\mathbb E F=29S/3+D$ and $S=N-6H$. Summing the bounds from equal heights gives

$$1293N-102D-12\le2279S,\qquad135S\le77N.$$

For a strict trio let the state be the number above the lowest level, in order $0,1,2$. Its forward probabilities are $2/3,8/9,4/5$ respectively. Forward steps cycle through the three states and backward steps reverse the cycle. Add the change of the state function $(0,20/67,32/335)$ to net output. Its conditional expected increment including output is exactly $189/335$ in every state. The state function starts at zero and stays nonnegative, so $h\le189/335$.


## How much uncertainty the comparison tolerates

For $e\le10^{-6}$ use $\eta=10^{-5}$. A move probability divided by its unit-weight value equals the edge factor divided by the row average factor, hence lies in $[1-\eta,1+\eta]$. Any increment bounded in absolute value by $L$ changes its conditional mean by at most $\eta L$. All expectations below use the actual path distribution, including in $H$.

For two designated members let $d$ be their absolute gap, $X=(4/3)^d$, $Y=1/X$ and $g=X+Y$. When $d>0$, write $A,B$ for counts of moves increasing and decreasing this gap and $Z_0$ for the unweighted row size. Enumerating ranks for the flexible pair and trio gives

$$
(A,B,Z_0)\in\{(3,5,8),(3,5,13),(3,9,15),(3,9,17),(3,5,17),(5,9,17)\}.
$$

The unit-weight drift of $g$ is $[(A/3-B/4)X+(B/3-A/4)Y]/Z_0$. Adding $\eta g$ for bias still gives at most $-g/80+1/8$ by substitution with $Y\le3/4$. At a tie the increase is at most $1/12$, which also suffices. Starting at 2 gives $\mathbb E g\le10$ by induction. Jensen's inequality and $(4/3)^9>10$ give $\mathbb E d<9$. Thus $G<9$ and $D<81$ since the sum of the three gaps is twice the range and the spread term is at most six times the range.

For the pair the errors in $S=N-4H$ and $S+G/4=(7/2)H$ are at most $\eta N$ and $5\eta N/4$. Therefore $|15S-(7N-2G)|\le17\eta N$. For the flexible trio the error in $S=N-6H$ is at most $\eta N$. The increments of $F$ and $17F-2I$ have magnitude at most 15 and 257. Substituting the resulting bounds gives

$$1293N-102D-12-2835\eta N\le2279S,\qquad135S\le77N+167\eta N.$$

The adjusted strict increment is at most $1+20/67$ in absolute value. Consequently, for every $m\ge1000$, using $G/N\le9/2000$ for the pair and $D/N\le81/3000$ for the trio,

$$
\frac7{15}-\frac1{1500}\le p\le\frac7{15}+\frac1{50000},\quad
\frac{1293}{2279}-\frac1{800}\le t\le\frac{77}{135}+\frac1{50000},\quad
h\le\frac{189}{335}+\frac1{50000}.
$$

## Who would agree to the change?

At $c=3/28$ and these long budgets, a pair already beats working alone, $p-c>1/3$. For each incumbent and the entrant respectively, the changes upon flexible admission are

$$a=t-p-c,\qquad b=t-1/3-2c.$$

The bounds give $a<0$ but $2a+b>0$. Replacing $t$ with $h$ makes the group change negative. With flexible admission a transfer of $1/120$ in normalised units from the entrant to each incumbent leaves all three ahead, since $a+1/120>0$ and $b-2/120>0$. These are ex ante comparisons. They need a way of settling claims on expected output.

Alternatively let pairs transmit one of two admission policies. Keep the two incumbent roles and one outsider role in both arrangements. Pool a fraction $r$ of receipts equally across the three roles in either arrangement, keeping the rest private. The incumbent advantage of admission is then

$$a+\frac r3(b-a)>0\quad\Longleftrightarrow\quad r>\frac{-3a}{b-a}.$$

Pooling 90% suffices throughout the bounds. For frequency $0<q<1$ of the admitting policy and positive expected incumbent receipts $w_+,w_-$, proportional copying gives $q'=qw_+/(qw_++(1-q)w_-)$. Thus $q'>q$ precisely when $w_+>w_-$. This assumes inheritance of the pair's policy, renewed stocks, and reproduction of the role structure. The graph mechanics alone do not implement these arrangements. Raising the price to $1/8$ leaves the pair profitable but gives $t-2c<1/3$. Even an independent entrant then declines. Two pairs resist unilateral switches between them.

## Checking startup without sampling

Sort heights and subtract the minimum. At unit weights the resulting state suffices to compute the law of the next state and signed reward. The check propagates lower probability masses in units of $10^{-24}$, rounding each transition mass down and discarding states of range above 48. It adds the signed reward on retained transitions. At **every** step it charges the entire missing mass in both directions because the true reward has magnitude one. This encloses the normalised expectation even if omitted paths return later.

| $m$ | Flexible group gain | Strict group gain |
|---:|---:|---:|
| 10 | −0.00731423 | +0.00696119 |
| 20 | +0.00332652 | +0.00314793 |
| 50 | +0.00901047 | −0.00018899 |
| 1,000 | +0.01235455 | −0.00257464 |

The displayed numbers are rounded midpoints. For every integer budget through 1,000 the two gain intervals and the comparison of the trios exclude zero by more than $0.000024$. The score and group gain intervals have width below $10^{-6}$. The analytical inequalities cover all larger budgets.

The whole table survives $e\le4\cdot10^{-10}$. Each conditional probability ratio then differs from one by at most $10^{-9}$. Telescope the path laws by changing one transition at a time. Their summed absolute difference is at most $N\,10^{-9}$, hence so is the error for a normalised score bounded by one. Through 1,000 the largest group comparison error is at most $(3\cdot3000+2\cdot2000)10^{-9}$, below the certified margin. Only the long-budget result was shown here for the wider modulation range.

## Does the preference for more partners extend beyond three?

With **free contacts, unit weights and flexible pacing**, the limiting normalised return $s_n$ strictly increases with every finite group size. Here is the probabilistic argument.

In the unbounded interior walk, relative heights return to a full tie in finite mean time. Indeed the negative drift of $R$ outside a finite set of relative states bounds the expected time to that set by stopping the drift sum at entry or a deterministic cutoff and then taking the limit. Inside, a bounded sequence of moves can reach equality with uniformly positive probability. Failed attempts end at bounded distance, so the expected time to retry is bounded. Translation invariance gives independent identically distributed return cycles from a tie. Cycle lengths have finite mean and rewards are bounded by length.

Compare sizes $n$ and $n+1$ using the same uniform proposals from $C=(n+1)(2^{n+1}+1)$ tickets. Each site has one down ticket and up tickets numbered from 0 through $2^{n+1}-1$. Accept an up ticket if its number is below $u_i$. Ignore proposals for an absent site. The accepted moves have exactly the desired law. Waiting for acceptance has bounded conditional mean, so the same regeneration argument applies. The proposal count is a proof device.

By the renewal law of large numbers let $v_n$ equal $C$ times the limiting gain of one member per proposal. All members gain equally in a return cycle. Each has one down ticket so the accepted fraction tends to $n(v_n+2)/C$. It follows that $s_n=v_n/(v_n+2)$, independently of the envelope. Bounded normalised returns give convergence of expectations too.

Let old heights be $x$ and expanded heights $y$. The minimum lead $\ell=\min_{i\le n}(y_i-x_i)$ cannot decrease. At a site with $y_i=x_i+\ell$, every old partner ahead remains ahead in the expanded system, so an old advance must also be an expanded advance. Down moves agree on shared sites.

At an expanded tie of height $k$, all old heights are at most $k-\ell$. Propose ticket 0 at the extra site, then ticket 2 at each old site once in order. All expanded sites advance because each old site has a higher partner when called. No old height can cross $k-\ell$ since a top site accepts only 0 and 1. The minimum lead gains at least one. Start disjoint attempts at expanded ties, waiting at least $n+1$ proposals and then for the next tie. These blocks have finite mean length and the specified word has probability $C^{-(n+1)}$ in each independent block. Hence the lead grows at least linearly almost surely, so $v_{n+1}>v_n$ and $s_{n+1}>s_n$.

If conventions define complete groups and anyone can adopt any other convention, switching from a group of size $i$ to one of size $j$ improves limiting return exactly when $j\ge i$. The sum over groups of the number of within-group pairs increases by $j-i+1$. In a finite population every sequence of strict improvements continued until none remain ends in a single group. This requires evaluation of future returns and no incumbent veto. With any positive fixed price, $s_n-c(n-1)$ eventually falls below the singleton return. Contact count itself grows quadratically.

## Control and scope

Two disconnected pairs with identical hardware and independent paths do not acquire a common tight count just because each is allowed $2m$ transfers. At even steps record only the within-pair signed gap. The two-step tie-to-tie loops occur with positive limiting density by regeneration. On each such loop both members can advance once or both can retreat once, with fixed positive probabilities. Conditional on the even-gap path these loop displacements are independent of one another and of the other displacements by translation invariance. Their sum has a shifted, rescaled binomial law whose largest atom tends to zero. Thus the difference between designated members in separate pairs escapes every fixed band in probability at unit weights.

The aligned variable is packet depth. A shared slot geometry, a stochastic sequence of moves and an initially prepared resource are supplied. The example leaves room for many private phases. It does not derive physical time, a preferred spatial dimension, spontaneous chemistry, or the origin of the available free energy.

## Reproduction and proof boundary

Run in this directory with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean search path, and Python 3 with its standard library.

```sh
lean -j1 -DwarningAsError=true KitWeave.lean
python3 -B kit_weave.py
```

The Lean file checks 28 statements on drift arithmetic, perturbation margins, selection, ticket ordering and switching. The Python check covers 3,905 height rows, 876,132 ticket inequalities, 1,685 gain batches and the finite-budget enclosures. The stochastic arguments, the identification of the labelled walk with the physical model, and the extension by regeneration are mathematical arguments here. They have not been formalised end to end.
